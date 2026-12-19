import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220407 : CertTree := (.conflictDup 0 3 7 10)
theorem t220407_ok : checkTreeNode 11 72 15 [1,2,14,11,7,6,10,5,4,8] [] [] t220407 = true := by
  decide +kernel
def t220406 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220406_ok : checkTreeNode 11 72 15 [1,2,0,11,7,6,10,5,4,8] [14] [] t220406 = true := by
  decide +kernel
def t207861 : CertTree := (.conflictDup 1 3 7 10)
theorem t207861_ok : checkTreeNode 11 72 14 [1,2,13,7,11,8,12,5,4,6] [] [] t207861 = true := by
  decide +kernel
def t207860 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t207860_ok : checkTreeNode 11 72 14 [1,2,0,7,11,8,12,5,4,6] [13] [] t207860 = true := by
  decide +kernel
def t207859 : CertTree := (.branch false t220406 [(2,t220407)])
theorem t207859_ok : checkTreeNode 11 72 14 [1,2,0,11,7,6,10,5,4,8] [] [] t207859 = true := by
  dsimp only [t207859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220406_ok,t220407_ok]
  decide +kernel
def t183845 : CertTree := (.conflictDup 3 5 6 9)
theorem t183845_ok : checkTreeNode 11 72 13 [1,2,0,8,12,7,11,5,4,6] [] [] t183845 = true := by
  decide +kernel
def t183844 : CertTree := (.conflictDup 0 3 7 10)
theorem t183844_ok : checkTreeNode 11 72 13 [1,2,12,8,0,7,11,5,4,6] [] [] t183844 = true := by
  decide +kernel
def t183843 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183843_ok : checkTreeNode 11 72 13 [1,2,0,8,0,7,11,5,4,6] [12] [] t183843 = true := by
  decide +kernel
def t183842 : CertTree := (.conflictDup 3 5 5 7)
theorem t183842_ok : checkTreeNode 11 72 13 [1,2,0,8,11,7,12,5,4,6] [] [] t183842 = true := by
  decide +kernel
def t183841 : CertTree := (.conflictDup 0 3 7 10)
theorem t183841_ok : checkTreeNode 11 72 13 [1,2,12,8,11,7,0,5,4,6] [] [] t183841 = true := by
  decide +kernel
def t183840 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183840_ok : checkTreeNode 11 72 13 [1,2,0,8,11,7,0,5,4,6] [12] [] t183840 = true := by
  decide +kernel
def t183839 : CertTree := (.conflictDup 4 6 6 10)
theorem t183839_ok : checkTreeNode 11 72 13 [1,2,0,7,12,11,8,5,4,6] [] [] t183839 = true := by
  decide +kernel
def t183838 : CertTree := (.conflictDup 0 3 7 10)
theorem t183838_ok : checkTreeNode 11 72 13 [1,2,12,7,0,11,8,5,4,6] [] [] t183838 = true := by
  decide +kernel
def t183837 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183837_ok : checkTreeNode 11 72 13 [1,2,0,7,0,11,8,5,4,6] [12] [] t183837 = true := by
  decide +kernel
def t183836 : CertTree := (.conflictDup 4 6 6 10)
theorem t183836_ok : checkTreeNode 11 72 13 [1,2,0,7,11,12,8,5,4,6] [] [] t183836 = true := by
  decide +kernel
def t183835 : CertTree := (.conflictDup 0 3 7 10)
theorem t183835_ok : checkTreeNode 11 72 13 [1,2,12,7,11,0,8,5,4,6] [] [] t183835 = true := by
  decide +kernel
def t183834 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183834_ok : checkTreeNode 11 72 13 [1,2,0,7,11,0,8,5,4,6] [12] [] t183834 = true := by
  decide +kernel
def t183833 : CertTree := (.conflictDup 4 6 6 9)
theorem t183833_ok : checkTreeNode 11 72 13 [1,2,0,7,12,8,11,5,4,6] [] [] t183833 = true := by
  decide +kernel
def t183832 : CertTree := (.conflictDup 0 3 7 10)
theorem t183832_ok : checkTreeNode 11 72 13 [1,2,12,7,0,8,11,5,4,6] [] [] t183832 = true := by
  decide +kernel
def t183831 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183831_ok : checkTreeNode 11 72 13 [1,2,0,7,0,8,11,5,4,6] [12] [] t183831 = true := by
  decide +kernel
def t183830 : CertTree := (.branch false t207860 [(2,t207861)])
theorem t183830_ok : checkTreeNode 11 72 13 [1,2,0,7,11,8,12,5,4,6] [] [] t183830 = true := by
  dsimp only [t183830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207860_ok,t207861_ok]
  decide +kernel
def t183829 : CertTree := (.conflictDup 0 3 7 10)
theorem t183829_ok : checkTreeNode 11 72 13 [1,2,12,7,11,8,0,5,4,6] [] [] t183829 = true := by
  decide +kernel
def t183828 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183828_ok : checkTreeNode 11 72 13 [1,2,0,7,11,8,0,5,4,6] [12] [] t183828 = true := by
  decide +kernel
def t183827 : CertTree := (.conflictDup 3 5 5 7)
theorem t183827_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,12,5,4,7] [] [] t183827 = true := by
  decide +kernel
def t183826 : CertTree := (.conflictDup 1 3 4 6)
theorem t183826_ok : checkTreeNode 11 72 13 [1,2,12,10,8,6,0,5,4,7] [] [] t183826 = true := by
  decide +kernel
def t183825 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183825_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,0,5,4,7] [12] [] t183825 = true := by
  decide +kernel
def t183824 : CertTree := (.advance 4 6 t207859)
theorem t183824_ok : checkTreeNode 11 72 13 [1,2,0,11,7,6,10,5,4,8] [] [] t183824 = true := by
  dsimp only [t183824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207859_ok]
  decide +kernel
def t183823 : CertTree := (.conflictDup 1 3 8 10)
theorem t183823_ok : checkTreeNode 11 72 13 [1,2,12,8,7,6,11,5,4,10] [] [] t183823 = true := by
  decide +kernel
def t183822 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183822_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,11,5,4,10] [12] [] t183822 = true := by
  decide +kernel
def t183821 : CertTree := (.conflictDup 3 6 6 10)
theorem t183821_ok : checkTreeNode 11 72 13 [1,2,0,12,6,8,10,5,4,7] [] [] t183821 = true := by
  decide +kernel
def t183820 : CertTree := (.conflictDup 0 3 6 8)
theorem t183820_ok : checkTreeNode 11 72 13 [1,2,12,0,6,8,10,5,4,7] [] [] t183820 = true := by
  decide +kernel
def t183819 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183819_ok : checkTreeNode 11 72 13 [1,2,0,0,6,8,10,5,4,7] [12] [] t183819 = true := by
  decide +kernel
def t183818 : CertTree := (.conflictDup 3 6 6 10)
theorem t183818_ok : checkTreeNode 11 72 13 [1,2,0,8,6,12,10,5,4,7] [] [] t183818 = true := by
  decide +kernel
def t183817 : CertTree := (.conflictDup 2 5 6 10)
theorem t183817_ok : checkTreeNode 11 72 13 [1,2,12,8,6,0,10,5,4,7] [] [] t183817 = true := by
  decide +kernel
def t183816 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183816_ok : checkTreeNode 11 72 13 [1,2,0,8,6,0,10,5,4,7] [12] [] t183816 = true := by
  decide +kernel
def t151684 : CertTree := (.branch false t183843 [(2,t183844),(4,t183845)])
theorem t151684_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,11,5,4,6] [] [] t151684 = true := by
  dsimp only [t151684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183843_ok,t183844_ok,t183845_ok]
  decide +kernel
def t151683 : CertTree := (.branch false t183840 [(2,t183841),(6,t183842)])
theorem t151683_ok : checkTreeNode 11 72 12 [1,2,0,8,11,7,0,5,4,6] [] [] t151683 = true := by
  dsimp only [t151683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183840_ok,t183841_ok,t183842_ok]
  decide +kernel
def t151682 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t151682_ok : checkTreeNode 11 72 12 [1,2,11,8,0,7,0,5,4,6] [] [] t151682 = true := by
  decide +kernel
def t151681 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t151681_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,0,5,4,6] [11] [] t151681 = true := by
  decide +kernel
def t151680 : CertTree := (.branch false t183837 [(2,t183838),(4,t183839)])
theorem t151680_ok : checkTreeNode 11 72 12 [1,2,0,7,0,11,8,5,4,6] [] [] t151680 = true := by
  dsimp only [t151680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183837_ok,t183838_ok,t183839_ok]
  decide +kernel
def t151679 : CertTree := (.branch false t183834 [(2,t183835),(5,t183836)])
theorem t151679_ok : checkTreeNode 11 72 12 [1,2,0,7,11,0,8,5,4,6] [] [] t151679 = true := by
  dsimp only [t151679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183834_ok,t183835_ok,t183836_ok]
  decide +kernel
def t151678 : CertTree := (.conflictDup 1 3 6 8)
theorem t151678_ok : checkTreeNode 11 72 12 [1,2,11,7,0,0,8,5,4,6] [] [] t151678 = true := by
  decide +kernel
def t151677 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151677_ok : checkTreeNode 11 72 12 [1,2,0,7,0,0,8,5,4,6] [11] [] t151677 = true := by
  decide +kernel
def t151676 : CertTree := (.branch false t183831 [(2,t183832),(4,t183833)])
theorem t151676_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,11,5,4,6] [] [] t151676 = true := by
  dsimp only [t151676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183831_ok,t183832_ok,t183833_ok]
  decide +kernel
def t151675 : CertTree := (.branch false t183828 [(2,t183829),(6,t183830)])
theorem t151675_ok : checkTreeNode 11 72 12 [1,2,0,7,11,8,0,5,4,6] [] [] t151675 = true := by
  dsimp only [t151675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183828_ok,t183829_ok,t183830_ok]
  decide +kernel
def t151674 : CertTree := (.dual 5 [(1,p 0x111ce61a2948),(2,p 0x739c294a)] [])
theorem t151674_ok : checkTreeNode 11 72 12 [1,2,11,7,0,8,0,5,4,6] [] [] t151674 = true := by
  decide +kernel
def t151673 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t151673_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,0,5,4,6] [11] [] t151673 = true := by
  decide +kernel
def t151672 : CertTree := (.branch false t183825 [(2,t183826),(6,t183827)])
theorem t151672_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,0,5,4,7] [] [] t151672 = true := by
  dsimp only [t151672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183825_ok,t183826_ok,t183827_ok]
  decide +kernel
def t151671 : CertTree := (.advance 8 10 t183824)
theorem t151671_ok : checkTreeNode 11 72 12 [1,2,0,11,7,6,10,5,4,8] [] [] t151671 = true := by
  dsimp only [t151671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183824_ok]
  decide +kernel
def t151670 : CertTree := (.conflictDup 1 3 4 6)
theorem t151670_ok : checkTreeNode 11 72 12 [1,2,11,0,7,6,10,5,4,8] [] [] t151670 = true := by
  decide +kernel
def t151669 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151669_ok : checkTreeNode 11 72 12 [1,2,0,0,7,6,10,5,4,8] [11] [] t151669 = true := by
  decide +kernel
def t151668 : CertTree := (.branch false t183822 [(2,t183823)])
theorem t151668_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,11,5,4,10] [] [] t151668 = true := by
  dsimp only [t151668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183822_ok,t183823_ok]
  decide +kernel
def t151667 : CertTree := (.conflictDup 0 3 8 10)
theorem t151667_ok : checkTreeNode 11 72 12 [1,2,11,8,7,6,0,5,4,10] [] [] t151667 = true := by
  decide +kernel
def t151666 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151666_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,0,5,4,10] [11] [] t151666 = true := by
  decide +kernel
def t151665 : CertTree := (.conflictDup 4 6 7 10)
theorem t151665_ok : checkTreeNode 11 72 12 [1,2,0,7,11,6,10,5,4,8] [] [] t151665 = true := by
  decide +kernel
def t151664 : CertTree := (.conflictDup 0 4 5 8)
theorem t151664_ok : checkTreeNode 11 72 12 [1,2,11,7,0,6,10,5,4,8] [] [] t151664 = true := by
  decide +kernel
def t151663 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151663_ok : checkTreeNode 11 72 12 [1,2,0,7,0,6,10,5,4,8] [11] [] t151663 = true := by
  decide +kernel
def t151662 : CertTree := (.branch false t183819 [(2,t183820),(3,t183821)])
theorem t151662_ok : checkTreeNode 11 72 12 [1,2,0,0,6,8,10,5,4,7] [] [] t151662 = true := by
  dsimp only [t151662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183819_ok,t183820_ok,t183821_ok]
  decide +kernel
def t151661 : CertTree := (.branch false t183816 [(2,t183817),(5,t183818)])
theorem t151661_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,10,5,4,7] [] [] t151661 = true := by
  dsimp only [t151661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183816_ok,t183817_ok,t183818_ok]
  decide +kernel
def t151660 : CertTree := (.conflictDup 3 5 6 8)
theorem t151660_ok : checkTreeNode 11 72 12 [1,2,0,10,6,7,11,5,4,8] [] [] t151660 = true := by
  decide +kernel
def t151659 : CertTree := (.conflictDup 1 3 4 6)
theorem t151659_ok : checkTreeNode 11 72 12 [1,2,11,10,6,7,0,5,4,8] [] [] t151659 = true := by
  decide +kernel
def t151658 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151658_ok : checkTreeNode 11 72 12 [1,2,0,10,6,7,0,5,4,8] [11] [] t151658 = true := by
  decide +kernel
def t151657 : CertTree := (.conflictDup 4 6 7 10)
theorem t151657_ok : checkTreeNode 11 72 12 [1,2,0,7,6,11,10,5,4,8] [] [] t151657 = true := by
  decide +kernel
def t151656 : CertTree := (.conflictDup 0 5 6 10)
theorem t151656_ok : checkTreeNode 11 72 12 [1,2,11,7,6,0,10,5,4,8] [] [] t151656 = true := by
  decide +kernel
def t151655 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151655_ok : checkTreeNode 11 72 12 [1,2,0,7,6,0,10,5,4,8] [11] [] t151655 = true := by
  decide +kernel
def t151654 : CertTree := (.conflictDup 4 6 6 8)
theorem t151654_ok : checkTreeNode 11 72 12 [1,2,0,7,6,10,11,5,4,8] [] [] t151654 = true := by
  decide +kernel
def t151653 : CertTree := (.conflictDup 1 3 3 5)
theorem t151653_ok : checkTreeNode 11 72 12 [1,2,11,7,6,10,0,5,4,8] [] [] t151653 = true := by
  decide +kernel
def t151652 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151652_ok : checkTreeNode 11 72 12 [1,2,0,7,6,10,0,5,4,8] [11] [] t151652 = true := by
  decide +kernel
def t113428 : CertTree := (.branch false t151681 [(2,t151682),(4,t151683),(6,t151684)])
theorem t113428_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,0,5,4,6] [] [] t113428 = true := by
  dsimp only [t113428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151681_ok,t151682_ok,t151683_ok,t151684_ok]
  decide +kernel
def t113427 : CertTree := (.branch false t151677 [(2,t151678),(4,t151679),(5,t151680)])
theorem t113427_ok : checkTreeNode 11 72 11 [1,2,0,7,0,0,8,5,4,6] [] [] t113427 = true := by
  dsimp only [t113427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151677_ok,t151678_ok,t151679_ok,t151680_ok]
  decide +kernel
def t113426 : CertTree := (.branch false t151673 [(2,t151674),(4,t151675),(6,t151676)])
theorem t113426_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,0,5,4,6] [] [] t113426 = true := by
  dsimp only [t113426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151673_ok,t151674_ok,t151675_ok,t151676_ok]
  decide +kernel
def t113425 : CertTree := (.conflictDup 5 7 7 10)
theorem t113425_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,10,5,4,7] [] [] t113425 = true := by
  decide +kernel
def t113424 : CertTree := (.advance 8 10 t151672)
theorem t113424_ok : checkTreeNode 11 72 11 [1,2,0,10,8,6,0,5,4,7] [] [] t113424 = true := by
  dsimp only [t113424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151672_ok]
  decide +kernel
def t113423 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t113423_ok : checkTreeNode 11 72 11 [1,2,10,0,8,6,0,5,4,7] [] [] t113423 = true := by
  decide +kernel
def t113422 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113422_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,0,5,4,7] [10] [] t113422 = true := by
  decide +kernel
def t113421 : CertTree := (.conflictDup 5 7 7 10)
theorem t113421_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,10,5,4,7] [] [] t113421 = true := by
  decide +kernel
def t113420 : CertTree := (.conflictDup 4 6 7 10)
theorem t113420_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,0,5,4,7] [] [] t113420 = true := by
  decide +kernel
def t113419 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t113419_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,0,5,4,7] [] [] t113419 = true := by
  decide +kernel
def t113418 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113418_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,0,5,4,7] [10] [] t113418 = true := by
  decide +kernel
def t113417 : CertTree := (.branch false t151669 [(2,t151670),(3,t151671)])
theorem t113417_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,10,5,4,8] [] [] t113417 = true := by
  dsimp only [t113417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151669_ok,t151670_ok,t151671_ok]
  decide +kernel
def t113416 : CertTree := (.conflictDup 3 5 7 10)
theorem t113416_ok : checkTreeNode 11 72 11 [1,2,0,10,7,6,0,5,4,8] [] [] t113416 = true := by
  decide +kernel
def t113415 : CertTree := (.conflictDup 1 3 8 10)
theorem t113415_ok : checkTreeNode 11 72 11 [1,2,10,0,7,6,0,5,4,8] [] [] t113415 = true := by
  decide +kernel
def t113414 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113414_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,0,5,4,8] [10] [] t113414 = true := by
  decide +kernel
def t113413 : CertTree := (.branch false t151666 [(2,t151667),(6,t151668)])
theorem t113413_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,0,5,4,10] [] [] t113413 = true := by
  dsimp only [t113413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151666_ok,t151667_ok,t151668_ok]
  decide +kernel
def t113412 : CertTree := (.conflictDup 3 5 6 8)
theorem t113412_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,10,5,4,0] [] [] t113412 = true := by
  decide +kernel
def t113411 : CertTree := (.conflictDup 0 3 4 6)
theorem t113411_ok : checkTreeNode 11 72 11 [1,2,10,8,7,6,0,5,4,0] [] [] t113411 = true := by
  decide +kernel
def t113410 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t113410_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,0,5,4,0] [10] [] t113410 = true := by
  decide +kernel
def t113409 : CertTree := (.branch false t151663 [(2,t151664),(4,t151665)])
theorem t113409_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,10,5,4,8] [] [] t113409 = true := by
  dsimp only [t113409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151663_ok,t151664_ok,t151665_ok]
  decide +kernel
def t113408 : CertTree := (.conflictDup 3 5 7 10)
theorem t113408_ok : checkTreeNode 11 72 11 [1,2,0,7,10,6,0,5,4,8] [] [] t113408 = true := by
  decide +kernel
def t113407 : CertTree := (.conflictDup 1 3 8 10)
theorem t113407_ok : checkTreeNode 11 72 11 [1,2,10,7,0,6,0,5,4,8] [] [] t113407 = true := by
  decide +kernel
def t113406 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113406_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,0,5,4,8] [10] [] t113406 = true := by
  decide +kernel
def t113405 : CertTree := (.conflictDup 4 6 8 10)
theorem t113405_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,0,5,4,10] [] [] t113405 = true := by
  decide +kernel
def t113404 : CertTree := (.conflictDup 3 5 6 8)
theorem t113404_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,10,5,4,0] [] [] t113404 = true := by
  decide +kernel
def t113403 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t113403_ok : checkTreeNode 11 72 11 [1,2,10,7,8,6,0,5,4,0] [] [] t113403 = true := by
  decide +kernel
def t113402 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t113402_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,0,5,4,0] [10] [] t113402 = true := by
  decide +kernel
def t113401 : CertTree := (.conflictDup 4 6 7 10)
theorem t113401_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,8,5,4,7] [] [] t113401 = true := by
  decide +kernel
def t113400 : CertTree := (.conflictDup 3 5 7 10)
theorem t113400_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,8,5,4,7] [] [] t113400 = true := by
  decide +kernel
def t113399 : CertTree := (.conflictDup 0 3 6 8)
theorem t113399_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,8,5,4,7] [] [] t113399 = true := by
  decide +kernel
def t113398 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113398_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,8,5,4,7] [10] [] t113398 = true := by
  decide +kernel
def t113397 : CertTree := (.advance 8 10 t151662)
theorem t113397_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,10,5,4,7] [] [] t113397 = true := by
  dsimp only [t113397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151662_ok]
  decide +kernel
def t113396 : CertTree := (.conflictDup 3 5 7 10)
theorem t113396_ok : checkTreeNode 11 72 11 [1,2,0,10,6,8,0,5,4,7] [] [] t113396 = true := by
  decide +kernel
def t113395 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t113395_ok : checkTreeNode 11 72 11 [1,2,10,0,6,8,0,5,4,7] [] [] t113395 = true := by
  decide +kernel
def t113394 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113394_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,0,5,4,7] [10] [] t113394 = true := by
  decide +kernel
def t113393 : CertTree := (.advance 8 10 t151661)
theorem t113393_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,10,5,4,7] [] [] t113393 = true := by
  dsimp only [t113393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151661_ok]
  decide +kernel
def t113392 : CertTree := (.conflictDup 4 6 7 10)
theorem t113392_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,0,5,4,7] [] [] t113392 = true := by
  decide +kernel
def t113391 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t113391_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,0,5,4,7] [] [] t113391 = true := by
  decide +kernel
def t113390 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113390_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,0,5,4,7] [10] [] t113390 = true := by
  decide +kernel
def t113389 : CertTree := (.conflictDup 3 5 8 10)
theorem t113389_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,7,5,4,10] [] [] t113389 = true := by
  decide +kernel
def t113388 : CertTree := (.conflictDup 4 6 6 9)
theorem t113388_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,7,5,4,0] [] [] t113388 = true := by
  decide +kernel
def t113387 : CertTree := (.conflictDup 1 3 6 8)
theorem t113387_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,7,5,4,0] [] [] t113387 = true := by
  decide +kernel
def t113386 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t113386_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,7,5,4,0] [10] [] t113386 = true := by
  decide +kernel
def t113385 : CertTree := (.conflictDup 5 7 7 10)
theorem t113385_ok : checkTreeNode 11 72 11 [1,2,0,0,6,7,10,5,4,8] [] [] t113385 = true := by
  decide +kernel
def t113384 : CertTree := (.branch false t151658 [(2,t151659),(6,t151660)])
theorem t113384_ok : checkTreeNode 11 72 11 [1,2,0,10,6,7,0,5,4,8] [] [] t113384 = true := by
  dsimp only [t113384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151658_ok,t151659_ok,t151660_ok]
  decide +kernel
def t113383 : CertTree := (.conflictDup 1 3 8 10)
theorem t113383_ok : checkTreeNode 11 72 11 [1,2,10,0,6,7,0,5,4,8] [] [] t113383 = true := by
  decide +kernel
def t113382 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113382_ok : checkTreeNode 11 72 11 [1,2,0,0,6,7,0,5,4,8] [10] [] t113382 = true := by
  decide +kernel
def t113381 : CertTree := (.conflictDup 3 5 8 10)
theorem t113381_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,0,5,4,10] [] [] t113381 = true := by
  decide +kernel
def t113380 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t113380_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,10,5,4,0] [] [] t113380 = true := by
  decide +kernel
def t113379 : CertTree := (.conflictDup 0 3 4 6)
theorem t113379_ok : checkTreeNode 11 72 11 [1,2,10,8,6,7,0,5,4,0] [] [] t113379 = true := by
  decide +kernel
def t113378 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t113378_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,0,5,4,0] [10] [] t113378 = true := by
  decide +kernel
def t113377 : CertTree := (.branch false t151655 [(2,t151656),(5,t151657)])
theorem t113377_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,10,5,4,8] [] [] t113377 = true := by
  dsimp only [t113377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151655_ok,t151656_ok,t151657_ok]
  decide +kernel
def t113376 : CertTree := (.branch false t151652 [(2,t151653),(6,t151654)])
theorem t113376_ok : checkTreeNode 11 72 11 [1,2,0,7,6,10,0,5,4,8] [] [] t113376 = true := by
  dsimp only [t113376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151652_ok,t151653_ok,t151654_ok]
  decide +kernel
def t113375 : CertTree := (.conflictDup 1 3 8 10)
theorem t113375_ok : checkTreeNode 11 72 11 [1,2,10,7,6,0,0,5,4,8] [] [] t113375 = true := by
  decide +kernel
def t113374 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113374_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,0,5,4,8] [10] [] t113374 = true := by
  decide +kernel
def t113373 : CertTree := (.conflictDup 4 6 8 10)
theorem t113373_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,0,5,4,10] [] [] t113373 = true := by
  decide +kernel
def t113372 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e2c518820c2),(666,p 0xa94a48a520528e2c418820c2),(4667,p 0x5294)] [])
theorem t113372_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,10,5,4,0] [] [] t113372 = true := by
  decide +kernel
def t113371 : CertTree := (.conflictDup 0 3 3 5)
theorem t113371_ok : checkTreeNode 11 72 11 [1,2,10,7,6,8,0,5,4,0] [] [] t113371 = true := by
  decide +kernel
def t113370 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t113370_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,0,5,4,0] [10] [] t113370 = true := by
  decide +kernel
def t74549 : CertTree := (.advance 8 10 t113428)
theorem t74549_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,0,5,4,6] [] [] t74549 = true := by
  dsimp only [t74549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113428_ok]
  decide +kernel
def t74548 : CertTree := (.advance 8 10 t113427)
theorem t74548_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,8,5,4,6] [] [] t74548 = true := by
  dsimp only [t74548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113427_ok]
  decide +kernel
def t74547 : CertTree := (.advance 8 10 t113426)
theorem t74547_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,0,5,4,6] [] [] t74547 = true := by
  dsimp only [t74547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113426_ok]
  decide +kernel
def t74546 : CertTree := (.branch false t113422 [(2,t113423),(3,t113424),(6,t113425)])
theorem t74546_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,0,5,4,7] [] [] t74546 = true := by
  dsimp only [t74546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113422_ok,t113423_ok,t113424_ok,t113425_ok]
  decide +kernel
def t74545 : CertTree := (.branch false t113418 [(2,t113419),(4,t113420),(6,t113421)])
theorem t74545_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,0,5,4,7] [] [] t74545 = true := by
  dsimp only [t74545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113418_ok,t113419_ok,t113420_ok,t113421_ok]
  decide +kernel
def t74544 : CertTree := (.branch false t113414 [(2,t113415),(3,t113416),(6,t113417)])
theorem t74544_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,0,5,4,8] [] [] t74544 = true := by
  dsimp only [t74544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113414_ok,t113415_ok,t113416_ok,t113417_ok]
  decide +kernel
def t74543 : CertTree := (.branch false t113410 [(2,t113411),(6,t113412),(9,t113413)])
theorem t74543_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,0,5,4,0] [] [] t74543 = true := by
  dsimp only [t74543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113410_ok,t113411_ok,t113412_ok,t113413_ok]
  decide +kernel
def t74542 : CertTree := (.branch false t113406 [(2,t113407),(4,t113408),(6,t113409)])
theorem t74542_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,0,5,4,8] [] [] t74542 = true := by
  dsimp only [t74542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113406_ok,t113407_ok,t113408_ok,t113409_ok]
  decide +kernel
def t74541 : CertTree := (.branch false t113402 [(2,t113403),(6,t113404),(9,t113405)])
theorem t74541_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,0,5,4,0] [] [] t74541 = true := by
  dsimp only [t74541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113402_ok,t113403_ok,t113404_ok,t113405_ok]
  decide +kernel
def t74540 : CertTree := (.branch false t113398 [(2,t113399),(3,t113400),(5,t113401)])
theorem t74540_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,8,5,4,7] [] [] t74540 = true := by
  dsimp only [t74540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113398_ok,t113399_ok,t113400_ok,t113401_ok]
  decide +kernel
def t74539 : CertTree := (.branch false t113394 [(2,t113395),(3,t113396),(6,t113397)])
theorem t74539_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,0,5,4,7] [] [] t74539 = true := by
  dsimp only [t74539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113394_ok,t113395_ok,t113396_ok,t113397_ok]
  decide +kernel
def t74538 : CertTree := (.branch false t113390 [(2,t113391),(5,t113392),(6,t113393)])
theorem t74538_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,0,5,4,7] [] [] t74538 = true := by
  dsimp only [t74538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113390_ok,t113391_ok,t113392_ok,t113393_ok]
  decide +kernel
def t74537 : CertTree := (.branch false t113386 [(2,t113387),(5,t113388),(9,t113389)])
theorem t74537_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,7,5,4,0] [] [] t74537 = true := by
  dsimp only [t74537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113386_ok,t113387_ok,t113388_ok,t113389_ok]
  decide +kernel
def t74536 : CertTree := (.branch false t113382 [(2,t113383),(3,t113384),(6,t113385)])
theorem t74536_ok : checkTreeNode 11 72 10 [1,2,0,0,6,7,0,5,4,8] [] [] t74536 = true := by
  dsimp only [t74536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113382_ok,t113383_ok,t113384_ok,t113385_ok]
  decide +kernel
def t74535 : CertTree := (.branch false t113378 [(2,t113379),(6,t113380),(9,t113381)])
theorem t74535_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,0,5,4,0] [] [] t74535 = true := by
  dsimp only [t74535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113378_ok,t113379_ok,t113380_ok,t113381_ok]
  decide +kernel
def t74534 : CertTree := (.branch false t113374 [(2,t113375),(5,t113376),(6,t113377)])
theorem t74534_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,0,5,4,8] [] [] t74534 = true := by
  dsimp only [t74534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113374_ok,t113375_ok,t113376_ok,t113377_ok]
  decide +kernel
def t74533 : CertTree := (.branch false t113370 [(2,t113371),(6,t113372),(9,t113373)])
theorem t74533_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,0,5,4,0] [] [] t74533 = true := by
  dsimp only [t74533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113370_ok,t113371_ok,t113372_ok,t113373_ok]
  decide +kernel
def t41903 : CertTree := (.conflictDup 5 7 7 10)
theorem t41903_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,8,5,4,6] [] [] t41903 = true := by
  decide +kernel
def t41902 : CertTree := (.conflictDup 4 6 7 10)
theorem t41902_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,0,5,4,6] [] [] t41902 = true := by
  decide +kernel
def t41901 : CertTree := (.advance 7 9 t74549)
theorem t41901_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,0,5,4,6] [] [] t41901 = true := by
  dsimp only [t41901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74549_ok]
  decide +kernel
def t41900 : CertTree := (.conflictDup 1 3 8 10)
theorem t41900_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,0,5,4,6] [] [] t41900 = true := by
  decide +kernel
def t41899 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41899_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,0,5,4,6] [8] [] t41899 = true := by
  decide +kernel
def t41898 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t41898_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,8,5,4,6] [] [] t41898 = true := by
  decide +kernel
def t41897 : CertTree := (.conflictDup 4 6 7 10)
theorem t41897_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,0,5,4,6] [] [] t41897 = true := by
  decide +kernel
def t41896 : CertTree := (.conflictDup 3 5 7 10)
theorem t41896_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,0,5,4,6] [] [] t41896 = true := by
  decide +kernel
def t41895 : CertTree := (.conflictDup 1 3 8 10)
theorem t41895_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,0,5,4,6] [] [] t41895 = true := by
  decide +kernel
def t41894 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41894_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,0,5,4,6] [8] [] t41894 = true := by
  decide +kernel
def t41893 : CertTree := (.advance 7 9 t74548)
theorem t41893_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,8,5,4,6] [] [] t41893 = true := by
  dsimp only [t41893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74548_ok]
  decide +kernel
def t41892 : CertTree := (.advance 7 9 t74547)
theorem t41892_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,0,5,4,6] [] [] t41892 = true := by
  dsimp only [t41892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74547_ok]
  decide +kernel
def t41891 : CertTree := (.conflictDup 3 5 7 10)
theorem t41891_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,0,5,4,6] [] [] t41891 = true := by
  decide +kernel
def t41890 : CertTree := (.conflictDup 1 3 8 10)
theorem t41890_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,0,5,4,6] [] [] t41890 = true := by
  decide +kernel
def t41889 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41889_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,0,5,4,6] [8] [] t41889 = true := by
  decide +kernel
def t41888 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t41888_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,5,4,8] [] [] t41888 = true := by
  decide +kernel
def t41887 : CertTree := (.conflictDup 4 6 6 9)
theorem t41887_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,6,5,4,0] [] [] t41887 = true := by
  decide +kernel
def t41886 : CertTree := (.conflictDup 3 5 6 9)
theorem t41886_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,6,5,4,0] [] [] t41886 = true := by
  decide +kernel
def t41885 : CertTree := (.conflictDup 0 3 6 8)
theorem t41885_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,6,5,4,0] [] [] t41885 = true := by
  decide +kernel
def t41884 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41884_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,5,4,0] [8] [] t41884 = true := by
  decide +kernel
def t41883 : CertTree := (.dual 10000 [(3333,p 0x79629481c318818c2),(3334,p 0x1a294a)] [])
theorem t41883_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,5,4,8] [] [] t41883 = true := by
  decide +kernel
def t41882 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t41882_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,6,5,4,0] [] [] t41882 = true := by
  decide +kernel
def t41881 : CertTree := (.conflictDup 3 5 6 9)
theorem t41881_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,6,5,4,0] [] [] t41881 = true := by
  decide +kernel
def t41880 : CertTree := (.conflictDup 2 4 6 9)
theorem t41880_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,6,5,4,0] [] [] t41880 = true := by
  decide +kernel
def t41879 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41879_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,5,4,0] [8] [] t41879 = true := by
  decide +kernel
def t41878 : CertTree := (.dual 3 [(1,p 0x34b1c318818c2)] [])
theorem t41878_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,8,5,4,7] [] [] t41878 = true := by
  decide +kernel
def t41877 : CertTree := (.advance 7 9 t74546)
theorem t41877_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,0,5,4,7] [] [] t41877 = true := by
  dsimp only [t41877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74546_ok]
  decide +kernel
def t41876 : CertTree := (.advance 7 9 t74545)
theorem t41876_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,0,5,4,7] [] [] t41876 = true := by
  dsimp only [t41876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74545_ok]
  decide +kernel
def t41875 : CertTree := (.conflictDup 0 3 8 10)
theorem t41875_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,0,5,4,7] [] [] t41875 = true := by
  decide +kernel
def t41874 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41874_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,0,5,4,7] [8] [] t41874 = true := by
  decide +kernel
def t41873 : CertTree := (.advance 7 9 t74544)
theorem t41873_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,5,4,8] [] [] t41873 = true := by
  dsimp only [t41873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74544_ok]
  decide +kernel
def t41872 : CertTree := (.conflictDup 4 6 6 8)
theorem t41872_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,8,5,4,0] [] [] t41872 = true := by
  decide +kernel
def t41871 : CertTree := (.advance 7 9 t74543)
theorem t41871_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,0,5,4,0] [] [] t41871 = true := by
  dsimp only [t41871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74543_ok]
  decide +kernel
def t41870 : CertTree := (.dual 5000 [(294,p 0xa94a48a520a94730839478c41852082902),(1765,p 0xa94a48739c2108)] [])
theorem t41870_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,0,5,4,0] [] [] t41870 = true := by
  decide +kernel
def t41869 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t41869_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,5,4,0] [8] [] t41869 = true := by
  decide +kernel
def t41868 : CertTree := (.advance 7 9 t74542)
theorem t41868_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,5,4,8] [] [] t41868 = true := by
  dsimp only [t41868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74542_ok]
  decide +kernel
def t41867 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41867_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,8,5,4,0] [] [] t41867 = true := by
  decide +kernel
def t41866 : CertTree := (.advance 7 9 t74541)
theorem t41866_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,0,5,4,0] [] [] t41866 = true := by
  dsimp only [t41866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74541_ok]
  decide +kernel
def t41865 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41865_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,0,5,4,0] [] [] t41865 = true := by
  decide +kernel
def t41864 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41864_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,5,4,0] [8] [] t41864 = true := by
  decide +kernel
def t41863 : CertTree := (.advance 7 9 t74540)
theorem t41863_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,8,5,4,7] [] [] t41863 = true := by
  dsimp only [t41863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74540_ok]
  decide +kernel
def t41862 : CertTree := (.advance 7 9 t74539)
theorem t41862_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,0,5,4,7] [] [] t41862 = true := by
  dsimp only [t41862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74539_ok]
  decide +kernel
def t41861 : CertTree := (.advance 7 9 t74538)
theorem t41861_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,0,5,4,7] [] [] t41861 = true := by
  dsimp only [t41861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74538_ok]
  decide +kernel
def t41860 : CertTree := (.conflictDup 0 3 8 10)
theorem t41860_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,0,5,4,7] [] [] t41860 = true := by
  decide +kernel
def t41859 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41859_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,0,5,4,7] [8] [] t41859 = true := by
  decide +kernel
def t41858 : CertTree := (.conflictDup 6 8 8 10)
theorem t41858_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,5,4,8] [] [] t41858 = true := by
  decide +kernel
def t41857 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41857_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,7,5,4,0] [] [] t41857 = true := by
  decide +kernel
def t41856 : CertTree := (.advance 7 9 t74537)
theorem t41856_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,7,5,4,0] [] [] t41856 = true := by
  dsimp only [t41856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74537_ok]
  decide +kernel
def t41855 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41855_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,7,5,4,0] [] [] t41855 = true := by
  decide +kernel
def t41854 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41854_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,5,4,0] [8] [] t41854 = true := by
  decide +kernel
def t41853 : CertTree := (.advance 7 9 t74536)
theorem t41853_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,5,4,8] [] [] t41853 = true := by
  dsimp only [t41853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74536_ok]
  decide +kernel
def t41852 : CertTree := (.conflictDup 4 6 6 8)
theorem t41852_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,8,5,4,0] [] [] t41852 = true := by
  decide +kernel
def t41851 : CertTree := (.advance 7 9 t74535)
theorem t41851_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,0,5,4,0] [] [] t41851 = true := by
  dsimp only [t41851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74535_ok]
  decide +kernel
def t41850 : CertTree := (.dual 5000 [(294,p 0xa94a48a520a94730839478c41852082902),(1765,p 0xa94a48739c2108)] [])
theorem t41850_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,0,5,4,0] [] [] t41850 = true := by
  decide +kernel
def t41849 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t41849_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,5,4,0] [8] [] t41849 = true := by
  decide +kernel
def t41848 : CertTree := (.advance 7 9 t74534)
theorem t41848_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,5,4,8] [] [] t41848 = true := by
  dsimp only [t41848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74534_ok]
  decide +kernel
def t41847 : CertTree := (.conflictDup 3 5 6 8)
theorem t41847_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,8,5,4,0] [] [] t41847 = true := by
  decide +kernel
def t41846 : CertTree := (.advance 7 9 t74533)
theorem t41846_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,0,5,4,0] [] [] t41846 = true := by
  dsimp only [t41846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74533_ok]
  decide +kernel
def t41845 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41845_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,0,5,4,0] [] [] t41845 = true := by
  decide +kernel
def t41844 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41844_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,5,4,0] [8] [] t41844 = true := by
  decide +kernel
def t20015 : CertTree := (.dual 10000 [(1667,p 0xf2cb1c318818c2),(1666,p 0xd2c91c318818c2),(5000,p 0x6962108)] [])
theorem t20015_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,7,5,4,6] [] [] t20015 = true := by
  decide +kernel
def t20014 : CertTree := (.branch false t41899 [(2,t41900),(3,t41901),(4,t41902),(6,t41903)])
theorem t20014_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,0,5,4,6] [] [] t20014 = true := by
  dsimp only [t20014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41899_ok,t41900_ok,t41901_ok,t41902_ok,t41903_ok]
  decide +kernel
def t20013 : CertTree := (.branch false t41894 [(2,t41895),(3,t41896),(5,t41897),(6,t41898)])
theorem t20013_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,0,5,4,6] [] [] t20013 = true := by
  dsimp only [t20013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41894_ok,t41895_ok,t41896_ok,t41897_ok,t41898_ok]
  decide +kernel
def t20012 : CertTree := (.branch false t41889 [(2,t41890),(4,t41891),(5,t41892),(6,t41893)])
theorem t20012_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,0,5,4,6] [] [] t20012 = true := by
  dsimp only [t20012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41889_ok,t41890_ok,t41891_ok,t41892_ok,t41893_ok]
  decide +kernel
def t20011 : CertTree := (.conflictDup 0 3 8 10)
theorem t20011_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,0,5,4,6] [] [] t20011 = true := by
  decide +kernel
def t20010 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t20010_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,0,5,4,6] [7] [] t20010 = true := by
  decide +kernel
def t20009 : CertTree := (.conflictDup 6 8 8 10)
theorem t20009_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,5,4,7] [] [] t20009 = true := by
  decide +kernel
def t20008 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t20008_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,6,5,4,0] [] [] t20008 = true := by
  decide +kernel
def t20007 : CertTree := (.branch false t41884 [(2,t41885),(3,t41886),(5,t41887),(9,t41888)])
theorem t20007_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,6,5,4,0] [] [] t20007 = true := by
  dsimp only [t20007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41884_ok,t41885_ok,t41886_ok,t41887_ok,t41888_ok]
  decide +kernel
def t20006 : CertTree := (.branch false t41879 [(2,t41880),(4,t41881),(5,t41882),(9,t41883)])
theorem t20006_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,6,5,4,0] [] [] t20006 = true := by
  dsimp only [t20006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41879_ok,t41880_ok,t41881_ok,t41882_ok,t41883_ok]
  decide +kernel
def t20005 : CertTree := (.conflictDup 1 3 7 9)
theorem t20005_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,6,5,4,0] [] [] t20005 = true := by
  decide +kernel
def t20004 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f34518828c2),(2,p 0x2a5292294814a3913cd2c418820c2),(2,p 0x15294914a40f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t20004_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,5,4,0] [7] [] t20004 = true := by
  decide +kernel
def t20003 : CertTree := (.branch false t41874 [(2,t41875),(3,t41876),(4,t41877),(6,t41878)])
theorem t20003_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,5,4,7] [] [] t20003 = true := by
  dsimp only [t20003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41874_ok,t41875_ok,t41876_ok,t41877_ok,t41878_ok]
  decide +kernel
def t20002 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t20002_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,7,5,4,0] [] [] t20002 = true := by
  decide +kernel
def t20001 : CertTree := (.branch false t41869 [(2,t41870),(3,t41871),(6,t41872),(9,t41873)])
theorem t20001_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,0,5,4,0] [] [] t20001 = true := by
  dsimp only [t20001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41869_ok,t41870_ok,t41871_ok,t41872_ok,t41873_ok]
  decide +kernel
def t20000 : CertTree := (.branch false t41864 [(2,t41865),(4,t41866),(6,t41867),(9,t41868)])
theorem t20000_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,0,5,4,0] [] [] t20000 = true := by
  dsimp only [t20000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41864_ok,t41865_ok,t41866_ok,t41867_ok,t41868_ok]
  decide +kernel
def t19999 : CertTree := (.conflictDup 1 3 7 9)
theorem t19999_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,0,5,4,0] [] [] t19999 = true := by
  decide +kernel
def t19998 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t19998_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,5,4,0] [7] [] t19998 = true := by
  decide +kernel
def t19997 : CertTree := (.branch false t41859 [(2,t41860),(3,t41861),(5,t41862),(6,t41863)])
theorem t19997_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,5,4,7] [] [] t19997 = true := by
  dsimp only [t19997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41859_ok,t41860_ok,t41861_ok,t41862_ok,t41863_ok]
  decide +kernel
def t19996 : CertTree := (.branch false t41854 [(2,t41855),(3,t41856),(5,t41857),(9,t41858)])
theorem t19996_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,7,5,4,0] [] [] t19996 = true := by
  dsimp only [t19996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41854_ok,t41855_ok,t41856_ok,t41857_ok,t41858_ok]
  decide +kernel
def t19995 : CertTree := (.branch false t41849 [(2,t41850),(3,t41851),(6,t41852),(9,t41853)])
theorem t19995_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,0,5,4,0] [] [] t19995 = true := by
  dsimp only [t19995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41849_ok,t41850_ok,t41851_ok,t41852_ok,t41853_ok]
  decide +kernel
def t19994 : CertTree := (.branch false t41844 [(2,t41845),(5,t41846),(6,t41847),(9,t41848)])
theorem t19994_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,0,5,4,0] [] [] t19994 = true := by
  dsimp only [t19994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41844_ok,t41845_ok,t41846_ok,t41847_ok,t41848_ok]
  decide +kernel
def t19993 : CertTree := (.conflictDup 1 3 7 9)
theorem t19993_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,0,5,4,0] [] [] t19993 = true := by
  decide +kernel
def t19992 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t19992_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,5,4,0] [7] [] t19992 = true := by
  decide +kernel
def t7165 : CertTree := (.conflictDup 0 3 8 10)
theorem t7165_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,0,0,4,5] [] [] t7165 = true := by
  decide +kernel
def t7164 : CertTree := (.dual 30 [(1,p 0x1555544f34518828c2),(2,p 0x155513cd2c418820c2),(2,p 0x153cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t7164_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,0,4,5] [6] [] t7164 = true := by
  decide +kernel
def t7163 : CertTree := (.branch false t20010 [(2,t20011),(3,t20012),(4,t20013),(5,t20014),(6,t20015)])
theorem t7163_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,5,4,6] [] [] t7163 = true := by
  dsimp only [t7163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20010_ok,t20011_ok,t20012_ok,t20013_ok,t20014_ok,t20015_ok]
  decide +kernel
def t7162 : CertTree := (.branch false t20004 [(2,t20005),(3,t20006),(4,t20007),(5,t20008),(9,t20009)])
theorem t7162_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,6,5,4,0] [] [] t7162 = true := by
  dsimp only [t7162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20004_ok,t20005_ok,t20006_ok,t20007_ok,t20008_ok,t20009_ok]
  decide +kernel
def t7161 : CertTree := (.branch false t19998 [(2,t19999),(3,t20000),(4,t20001),(6,t20002),(9,t20003)])
theorem t7161_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,0,5,4,0] [] [] t7161 = true := by
  dsimp only [t7161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19998_ok,t19999_ok,t20000_ok,t20001_ok,t20002_ok,t20003_ok]
  decide +kernel
def t7160 : CertTree := (.branch false t19992 [(2,t19993),(3,t19994),(5,t19995),(6,t19996),(9,t19997)])
theorem t7160_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,0,5,4,0] [] [] t7160 = true := by
  dsimp only [t7160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19992_ok,t19993_ok,t19994_ok,t19995_ok,t19996_ok,t19997_ok]
  decide +kernel
end Pure11L72
