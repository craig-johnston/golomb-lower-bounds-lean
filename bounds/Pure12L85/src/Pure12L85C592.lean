import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205444 : CertTree := (.conflictDup 3 6 7 11)
theorem t205444_ok : checkTreeNode 12 85 15 [1,4,0,10,14,3,8,12,6,7,2] [] [] t205444 = true := by
  decide +kernel
def t205443 : CertTree := (.conflictDup 1 3 7 9)
theorem t205443_ok : checkTreeNode 12 85 15 [1,4,14,10,0,3,8,12,6,7,2] [] [] t205443 = true := by
  decide +kernel
def t205442 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205442_ok : checkTreeNode 12 85 15 [1,4,0,10,0,3,8,12,6,7,2] [14] [] t205442 = true := by
  decide +kernel
def t205441 : CertTree := (.conflictDup 4 7 7 11)
theorem t205441_ok : checkTreeNode 12 85 15 [1,4,0,9,8,3,14,7,6,10,2] [] [] t205441 = true := by
  decide +kernel
def t205440 : CertTree := (.conflictDup 1 3 8 11)
theorem t205440_ok : checkTreeNode 12 85 15 [1,4,14,9,8,3,0,7,6,10,2] [] [] t205440 = true := by
  decide +kernel
def t205439 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205439_ok : checkTreeNode 12 85 15 [1,4,0,9,8,3,0,7,6,10,2] [14] [] t205439 = true := by
  decide +kernel
def t205438 : CertTree := (.conflictDup 0 4 7 10)
theorem t205438_ok : checkTreeNode 12 85 15 [1,4,14,8,13,3,7,12,6,9,2] [] [] t205438 = true := by
  decide +kernel
def t205437 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205437_ok : checkTreeNode 12 85 15 [1,4,0,8,13,3,7,12,6,9,2] [14] [] t205437 = true := by
  decide +kernel
def t195021 : CertTree := (.branch false t205442 [(2,t205443),(4,t205444)])
theorem t195021_ok : checkTreeNode 12 85 14 [1,4,0,10,0,3,8,12,6,7,2] [] [] t195021 = true := by
  dsimp only [t195021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205442_ok,t205443_ok,t205444_ok]
  decide +kernel
def t195020 : CertTree := (.branch false t205439 [(2,t205440),(6,t205441)])
theorem t195020_ok : checkTreeNode 12 85 14 [1,4,0,9,8,3,0,7,6,10,2] [] [] t195020 = true := by
  dsimp only [t195020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205439_ok,t205440_ok,t205441_ok]
  decide +kernel
def t195019 : CertTree := (.branch false t205437 [(2,t205438)])
theorem t195019_ok : checkTreeNode 12 85 14 [1,4,0,8,13,3,7,12,6,9,2] [] [] t195019 = true := by
  dsimp only [t195019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205437_ok,t205438_ok]
  decide +kernel
def t195018 : CertTree := (.conflictDup 1 3 8 11)
theorem t195018_ok : checkTreeNode 12 85 14 [1,4,13,8,0,3,7,12,6,9,2] [] [] t195018 = true := by
  decide +kernel
def t195017 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195017_ok : checkTreeNode 12 85 14 [1,4,0,8,0,3,7,12,6,9,2] [13] [] t195017 = true := by
  decide +kernel
def t195016 : CertTree := (.conflictDup 4 7 7 10)
theorem t195016_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,13,8,6,9,2] [] [] t195016 = true := by
  decide +kernel
def t195015 : CertTree := (.conflictDup 1 3 8 11)
theorem t195015_ok : checkTreeNode 12 85 14 [1,4,13,12,7,3,0,8,6,9,2] [] [] t195015 = true := by
  decide +kernel
def t195014 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195014_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,0,8,6,9,2] [13] [] t195014 = true := by
  decide +kernel
def t195013 : CertTree := (.conflictDup 4 6 8 11)
theorem t195013_ok : checkTreeNode 12 85 14 [1,4,0,7,13,3,9,11,6,8,2] [] [] t195013 = true := by
  decide +kernel
def t195012 : CertTree := (.conflictDup 0 4 7 10)
theorem t195012_ok : checkTreeNode 12 85 14 [1,4,13,7,0,3,9,11,6,8,2] [] [] t195012 = true := by
  decide +kernel
def t195011 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195011_ok : checkTreeNode 12 85 14 [1,4,0,7,0,3,9,11,6,8,2] [13] [] t195011 = true := by
  decide +kernel
def t173857 : CertTree := (.advance 8 10 t195021)
theorem t173857_ok : checkTreeNode 12 85 13 [1,4,0,10,0,3,8,12,6,7,2] [] [] t173857 = true := by
  dsimp only [t173857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195021_ok]
  decide +kernel
def t173856 : CertTree := (.conflictDup 4 6 8 11)
theorem t173856_ok : checkTreeNode 12 85 13 [1,4,0,10,12,3,8,0,6,7,2] [] [] t173856 = true := by
  decide +kernel
def t173855 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t173855_ok : checkTreeNode 12 85 13 [1,4,12,10,0,3,8,0,6,7,2] [] [] t173855 = true := by
  decide +kernel
def t173854 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t173854_ok : checkTreeNode 12 85 13 [1,4,0,10,0,3,8,0,6,7,2] [12] [] t173854 = true := by
  decide +kernel
def t173853 : CertTree := (.conflictDup 5 7 8 11)
theorem t173853_ok : checkTreeNode 12 85 13 [1,4,0,0,8,3,12,10,6,7,2] [] [] t173853 = true := by
  decide +kernel
def t173852 : CertTree := (.conflictDup 3 6 7 10)
theorem t173852_ok : checkTreeNode 12 85 13 [1,4,0,12,8,3,0,10,6,7,2] [] [] t173852 = true := by
  decide +kernel
def t173851 : CertTree := (.conflictDup 1 3 7 9)
theorem t173851_ok : checkTreeNode 12 85 13 [1,4,12,0,8,3,0,10,6,7,2] [] [] t173851 = true := by
  decide +kernel
def t173850 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173850_ok : checkTreeNode 12 85 13 [1,4,0,0,8,3,0,10,6,7,2] [12] [] t173850 = true := by
  decide +kernel
def t173849 : CertTree := (.conflictDup 3 5 7 9)
theorem t173849_ok : checkTreeNode 12 85 13 [1,4,0,10,8,3,0,12,6,7,2] [] [] t173849 = true := by
  decide +kernel
def t173848 : CertTree := (.conflictDup 5 7 8 11)
theorem t173848_ok : checkTreeNode 12 85 13 [1,4,0,10,8,3,12,0,6,7,2] [] [] t173848 = true := by
  decide +kernel
def t173847 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t173847_ok : checkTreeNode 12 85 13 [1,4,12,10,8,3,0,0,6,7,2] [] [] t173847 = true := by
  decide +kernel
def t173846 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t173846_ok : checkTreeNode 12 85 13 [1,4,0,10,8,3,0,0,6,7,2] [12] [] t173846 = true := by
  decide +kernel
def t173845 : CertTree := (.conflictDup 4 6 8 11)
theorem t173845_ok : checkTreeNode 12 85 13 [1,4,0,8,12,3,11,10,6,7,2] [] [] t173845 = true := by
  decide +kernel
def t173844 : CertTree := (.conflictDup 0 4 7 11)
theorem t173844_ok : checkTreeNode 12 85 13 [1,4,12,8,0,3,11,10,6,7,2] [] [] t173844 = true := by
  decide +kernel
def t173843 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173843_ok : checkTreeNode 12 85 13 [1,4,0,8,0,3,11,10,6,7,2] [12] [] t173843 = true := by
  decide +kernel
def t173842 : CertTree := (.conflictDup 5 7 8 11)
theorem t173842_ok : checkTreeNode 12 85 13 [1,4,0,8,11,3,12,10,6,7,2] [] [] t173842 = true := by
  decide +kernel
def t173841 : CertTree := (.conflictDup 0 4 7 11)
theorem t173841_ok : checkTreeNode 12 85 13 [1,4,12,8,11,3,0,10,6,7,2] [] [] t173841 = true := by
  decide +kernel
def t173840 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173840_ok : checkTreeNode 12 85 13 [1,4,0,8,11,3,0,10,6,7,2] [12] [] t173840 = true := by
  decide +kernel
def t173839 : CertTree := (.advance 7 9 t195020)
theorem t173839_ok : checkTreeNode 12 85 13 [1,4,0,9,8,3,0,7,6,10,2] [] [] t173839 = true := by
  dsimp only [t173839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195020_ok]
  decide +kernel
def t173838 : CertTree := (.conflictDup 3 6 8 11)
theorem t173838_ok : checkTreeNode 12 85 13 [1,4,0,9,8,3,7,0,6,12,2] [] [] t173838 = true := by
  decide +kernel
def t173837 : CertTree := (.conflictDup 4 7 7 9)
theorem t173837_ok : checkTreeNode 12 85 13 [1,4,0,9,8,3,7,12,6,0,2] [] [] t173837 = true := by
  decide +kernel
def t173836 : CertTree := (.conflictDup 0 3 3 5)
theorem t173836_ok : checkTreeNode 12 85 13 [1,4,12,9,8,3,7,0,6,0,2] [] [] t173836 = true := by
  decide +kernel
def t173835 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t173835_ok : checkTreeNode 12 85 13 [1,4,0,9,8,3,7,0,6,0,2] [12] [] t173835 = true := by
  decide +kernel
def t173834 : CertTree := (.conflictDup 0 3 9 11)
theorem t173834_ok : checkTreeNode 12 85 13 [1,4,9,0,8,3,7,0,6,12,2] [] [] t173834 = true := by
  decide +kernel
def t173833 : CertTree := (.conflictDup 4 7 7 9)
theorem t173833_ok : checkTreeNode 12 85 13 [1,4,9,0,8,3,7,12,6,0,2] [] [] t173833 = true := by
  decide +kernel
def t173832 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t173832_ok : checkTreeNode 12 85 13 [1,4,9,12,8,3,7,0,6,0,2] [] [] t173832 = true := by
  decide +kernel
def t173831 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t173831_ok : checkTreeNode 12 85 13 [1,4,9,0,8,3,7,0,6,0,2] [12] [] t173831 = true := by
  decide +kernel
def t173830 : CertTree := (.branch false t195017 [(2,t195018),(4,t195019)])
theorem t173830_ok : checkTreeNode 12 85 13 [1,4,0,8,0,3,7,12,6,9,2] [] [] t173830 = true := by
  dsimp only [t173830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195017_ok,t195018_ok,t195019_ok]
  decide +kernel
def t173829 : CertTree := (.conflictDup 4 6 8 10)
theorem t173829_ok : checkTreeNode 12 85 13 [1,4,0,8,12,3,7,0,6,9,2] [] [] t173829 = true := by
  decide +kernel
def t173828 : CertTree := (.conflictDup 0 3 8 11)
theorem t173828_ok : checkTreeNode 12 85 13 [1,4,12,8,0,3,7,0,6,9,2] [] [] t173828 = true := by
  decide +kernel
def t173827 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t173827_ok : checkTreeNode 12 85 13 [1,4,0,8,0,3,7,0,6,9,2] [12] [] t173827 = true := by
  decide +kernel
def t173826 : CertTree := (.conflictDup 5 7 8 10)
theorem t173826_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,12,8,6,9,2] [] [] t173826 = true := by
  decide +kernel
def t173825 : CertTree := (.branch false t195014 [(2,t195015),(6,t195016)])
theorem t173825_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,0,8,6,9,2] [] [] t173825 = true := by
  dsimp only [t173825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195014_ok,t195015_ok,t195016_ok]
  decide +kernel
def t173824 : CertTree := (.conflictDup 0 3 8 11)
theorem t173824_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,0,8,6,9,2] [] [] t173824 = true := by
  decide +kernel
def t173823 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173823_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,0,8,6,9,2] [12] [] t173823 = true := by
  decide +kernel
def t173822 : CertTree := (.conflictDup 4 7 8 10)
theorem t173822_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,8,0,6,12,2] [] [] t173822 = true := by
  decide +kernel
def t173821 : CertTree := (.conflictDup 4 7 7 9)
theorem t173821_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,8,12,6,0,2] [] [] t173821 = true := by
  decide +kernel
def t173820 : CertTree := (.conflictDup 1 3 3 5)
theorem t173820_ok : checkTreeNode 12 85 13 [1,4,12,9,7,3,8,0,6,0,2] [] [] t173820 = true := by
  decide +kernel
def t173819 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t173819_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,8,0,6,0,2] [12] [] t173819 = true := by
  decide +kernel
def t173818 : CertTree := (.conflictDup 0 3 9 11)
theorem t173818_ok : checkTreeNode 12 85 13 [1,4,9,0,7,3,8,0,6,12,2] [] [] t173818 = true := by
  decide +kernel
def t173817 : CertTree := (.conflictDup 4 7 7 9)
theorem t173817_ok : checkTreeNode 12 85 13 [1,4,9,0,7,3,8,12,6,0,2] [] [] t173817 = true := by
  decide +kernel
def t173816 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t173816_ok : checkTreeNode 12 85 13 [1,4,9,12,7,3,8,0,6,0,2] [] [] t173816 = true := by
  decide +kernel
def t173815 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t173815_ok : checkTreeNode 12 85 13 [1,4,9,0,7,3,8,0,6,0,2] [12] [] t173815 = true := by
  decide +kernel
def t173814 : CertTree := (.branch false t195011 [(2,t195012),(4,t195013)])
theorem t173814_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,9,11,6,8,2] [] [] t173814 = true := by
  dsimp only [t173814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195011_ok,t195012_ok,t195013_ok]
  decide +kernel
def t139766 : CertTree := (.conflictDup 5 7 7 9)
theorem t139766_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,11,8,6,7,2] [] [] t139766 = true := by
  decide +kernel
def t139765 : CertTree := (.conflictDup 3 5 7 10)
theorem t139765_ok : checkTreeNode 12 85 12 [1,4,0,10,11,3,0,8,6,7,2] [] [] t139765 = true := by
  decide +kernel
def t139764 : CertTree := (.conflictDup 1 3 8 11)
theorem t139764_ok : checkTreeNode 12 85 12 [1,4,11,10,0,3,0,8,6,7,2] [] [] t139764 = true := by
  decide +kernel
def t139763 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139763_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,0,8,6,7,2] [11] [] t139763 = true := by
  decide +kernel
def t139762 : CertTree := (.branch false t173854 [(2,t173855),(4,t173856),(7,t173857)])
theorem t139762_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,8,0,6,7,2] [] [] t139762 = true := by
  dsimp only [t139762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173854_ok,t173855_ok,t173856_ok,t173857_ok]
  decide +kernel
def t139761 : CertTree := (.branch false t173850 [(2,t173851),(3,t173852),(6,t173853)])
theorem t139761_ok : checkTreeNode 12 85 12 [1,4,0,0,8,3,0,10,6,7,2] [] [] t139761 = true := by
  dsimp only [t139761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173850_ok,t173851_ok,t173852_ok,t173853_ok]
  decide +kernel
def t139760 : CertTree := (.branch false t173846 [(2,t173847),(6,t173848),(7,t173849)])
theorem t139760_ok : checkTreeNode 12 85 12 [1,4,0,10,8,3,0,0,6,7,2] [] [] t139760 = true := by
  dsimp only [t139760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173846_ok,t173847_ok,t173848_ok,t173849_ok]
  decide +kernel
def t139759 : CertTree := (.branch false t173843 [(2,t173844),(4,t173845)])
theorem t139759_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,11,10,6,7,2] [] [] t139759 = true := by
  dsimp only [t139759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173843_ok,t173844_ok,t173845_ok]
  decide +kernel
def t139758 : CertTree := (.branch false t173840 [(2,t173841),(6,t173842)])
theorem t139758_ok : checkTreeNode 12 85 12 [1,4,0,8,11,3,0,10,6,7,2] [] [] t139758 = true := by
  dsimp only [t139758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173840_ok,t173841_ok,t173842_ok]
  decide +kernel
def t139757 : CertTree := (.conflictDup 1 3 8 11)
theorem t139757_ok : checkTreeNode 12 85 12 [1,4,11,8,0,3,0,10,6,7,2] [] [] t139757 = true := by
  decide +kernel
def t139756 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139756_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,0,10,6,7,2] [11] [] t139756 = true := by
  decide +kernel
def t139755 : CertTree := (.conflictDup 5 7 8 10)
theorem t139755_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,11,7,6,8,2] [] [] t139755 = true := by
  decide +kernel
def t139754 : CertTree := (.conflictDup 3 6 7 11)
theorem t139754_ok : checkTreeNode 12 85 12 [1,4,0,11,9,3,0,7,6,8,2] [] [] t139754 = true := by
  decide +kernel
def t139753 : CertTree := (.conflictDup 0 3 8 11)
theorem t139753_ok : checkTreeNode 12 85 12 [1,4,11,0,9,3,0,7,6,8,2] [] [] t139753 = true := by
  decide +kernel
def t139752 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139752_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,0,7,6,8,2] [11] [] t139752 = true := by
  decide +kernel
def t139751 : CertTree := (.conflictDup 5 7 8 10)
theorem t139751_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,11,7,6,8,2] [] [] t139751 = true := by
  decide +kernel
def t139750 : CertTree := (.conflictDup 4 6 8 10)
theorem t139750_ok : checkTreeNode 12 85 12 [1,4,0,9,11,3,0,7,6,8,2] [] [] t139750 = true := by
  decide +kernel
def t139749 : CertTree := (.conflictDup 0 3 8 11)
theorem t139749_ok : checkTreeNode 12 85 12 [1,4,11,9,0,3,0,7,6,8,2] [] [] t139749 = true := by
  decide +kernel
def t139748 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139748_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,0,7,6,8,2] [11] [] t139748 = true := by
  decide +kernel
def t139747 : CertTree := (.advance 9 11 t173839)
theorem t139747_ok : checkTreeNode 12 85 12 [1,4,0,9,8,3,0,7,6,10,2] [] [] t139747 = true := by
  dsimp only [t139747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173839_ok]
  decide +kernel
def t139746 : CertTree := (.branch false t173835 [(2,t173836),(7,t173837),(9,t173838)])
theorem t139746_ok : checkTreeNode 12 85 12 [1,4,0,9,8,3,7,0,6,0,2] [] [] t139746 = true := by
  dsimp only [t139746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173835_ok,t173836_ok,t173837_ok,t173838_ok]
  decide +kernel
def t139745 : CertTree := (.branch false t173831 [(3,t173832),(7,t173833),(9,t173834)])
theorem t139745_ok : checkTreeNode 12 85 12 [1,4,9,0,8,3,7,0,6,0,2] [] [] t139745 = true := by
  dsimp only [t139745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173831_ok,t173832_ok,t173833_ok,t173834_ok]
  decide +kernel
def t139744 : CertTree := (.branch false t173827 [(2,t173828),(4,t173829),(7,t173830)])
theorem t139744_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,7,0,6,9,2] [] [] t139744 = true := by
  dsimp only [t139744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173827_ok,t173828_ok,t173829_ok,t173830_ok]
  decide +kernel
def t139743 : CertTree := (.conflictDup 4 7 8 11)
theorem t139743_ok : checkTreeNode 12 85 12 [1,4,0,8,9,3,7,0,6,11,2] [] [] t139743 = true := by
  decide +kernel
def t139742 : CertTree := (.conflictDup 3 5 7 9)
theorem t139742_ok : checkTreeNode 12 85 12 [1,4,0,8,9,3,7,11,6,0,2] [] [] t139742 = true := by
  decide +kernel
def t139741 : CertTree := (.conflictDup 2 4 4 7)
theorem t139741_ok : checkTreeNode 12 85 12 [1,4,11,8,9,3,7,0,6,0,2] [] [] t139741 = true := by
  decide +kernel
def t139740 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139740_ok : checkTreeNode 12 85 12 [1,4,0,8,9,3,7,0,6,0,2] [11] [] t139740 = true := by
  decide +kernel
def t139739 : CertTree := (.conflictDup 1 3 9 11)
theorem t139739_ok : checkTreeNode 12 85 12 [1,4,9,8,0,3,7,0,6,11,2] [] [] t139739 = true := by
  decide +kernel
def t139738 : CertTree := (.conflictDup 2 4 7 9)
theorem t139738_ok : checkTreeNode 12 85 12 [1,4,9,8,0,3,7,11,6,0,2] [] [] t139738 = true := by
  decide +kernel
def t139737 : CertTree := (.conflictDup 1 4 4 7)
theorem t139737_ok : checkTreeNode 12 85 12 [1,4,9,8,11,3,7,0,6,0,2] [] [] t139737 = true := by
  decide +kernel
def t139736 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t139736_ok : checkTreeNode 12 85 12 [1,4,9,8,0,3,7,0,6,0,2] [11] [] t139736 = true := by
  decide +kernel
def t139735 : CertTree := (.branch false t173823 [(2,t173824),(3,t173825),(6,t173826)])
theorem t139735_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,0,8,6,9,2] [] [] t139735 = true := by
  dsimp only [t139735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173823_ok,t173824_ok,t173825_ok,t173826_ok]
  decide +kernel
def t139734 : CertTree := (.conflictDup 3 6 8 11)
theorem t139734_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,8,6,11,2] [] [] t139734 = true := by
  decide +kernel
def t139733 : CertTree := (.conflictDup 5 7 7 9)
theorem t139733_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,11,8,6,0,2] [] [] t139733 = true := by
  decide +kernel
def t139732 : CertTree := (.conflictDup 0 3 3 5)
theorem t139732_ok : checkTreeNode 12 85 12 [1,4,11,9,7,3,0,8,6,0,2] [] [] t139732 = true := by
  decide +kernel
def t139731 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t139731_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,8,6,0,2] [11] [] t139731 = true := by
  decide +kernel
def t139730 : CertTree := (.branch false t173819 [(2,t173820),(7,t173821),(9,t173822)])
theorem t139730_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,8,0,6,0,2] [] [] t139730 = true := by
  dsimp only [t139730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173819_ok,t173820_ok,t173821_ok,t173822_ok]
  decide +kernel
def t139729 : CertTree := (.branch false t173815 [(3,t173816),(7,t173817),(9,t173818)])
theorem t139729_ok : checkTreeNode 12 85 12 [1,4,9,0,7,3,8,0,6,0,2] [] [] t139729 = true := by
  dsimp only [t139729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173815_ok,t173816_ok,t173817_ok,t173818_ok]
  decide +kernel
def t139728 : CertTree := (.conflictDup 4 7 8 11)
theorem t139728_ok : checkTreeNode 12 85 12 [1,4,0,8,7,3,9,0,6,11,2] [] [] t139728 = true := by
  decide +kernel
def t139727 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t139727_ok : checkTreeNode 12 85 12 [1,4,0,8,7,3,9,11,6,0,2] [] [] t139727 = true := by
  decide +kernel
def t139726 : CertTree := (.conflictDup 2 4 4 7)
theorem t139726_ok : checkTreeNode 12 85 12 [1,4,11,8,7,3,9,0,6,0,2] [] [] t139726 = true := by
  decide +kernel
def t139725 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139725_ok : checkTreeNode 12 85 12 [1,4,0,8,7,3,9,0,6,0,2] [11] [] t139725 = true := by
  decide +kernel
def t139724 : CertTree := (.conflictDup 0 3 9 11)
theorem t139724_ok : checkTreeNode 12 85 12 [1,4,8,0,7,3,0,9,6,11,2] [] [] t139724 = true := by
  decide +kernel
def t139723 : CertTree := (.dual 20 [(1,p 0xb96a48b52078c41862083102),(7,p 0xb5282108)] [])
theorem t139723_ok : checkTreeNode 12 85 12 [1,4,8,0,7,3,11,9,6,0,2] [] [] t139723 = true := by
  decide +kernel
def t139722 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t139722_ok : checkTreeNode 12 85 12 [1,4,8,11,7,3,0,9,6,0,2] [] [] t139722 = true := by
  decide +kernel
def t139721 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139721_ok : checkTreeNode 12 85 12 [1,4,8,0,7,3,0,9,6,0,2] [11] [] t139721 = true := by
  decide +kernel
def t139720 : CertTree := (.conflictDup 5 7 8 10)
theorem t139720_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,11,9,6,8,2] [] [] t139720 = true := by
  decide +kernel
def t139719 : CertTree := (.conflictDup 4 6 8 10)
theorem t139719_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,0,9,6,8,2] [] [] t139719 = true := by
  decide +kernel
def t139718 : CertTree := (.conflictDup 0 3 8 11)
theorem t139718_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,0,9,6,8,2] [] [] t139718 = true := by
  decide +kernel
def t139717 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139717_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,0,9,6,8,2] [11] [] t139717 = true := by
  decide +kernel
def t139716 : CertTree := (.advance 5 7 t173814)
theorem t139716_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,11,6,8,2] [] [] t139716 = true := by
  dsimp only [t139716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173814_ok]
  decide +kernel
def t139715 : CertTree := (.conflictDup 4 6 8 10)
theorem t139715_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,9,0,6,8,2] [] [] t139715 = true := by
  decide +kernel
def t139714 : CertTree := (.conflictDup 0 3 8 11)
theorem t139714_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,9,0,6,8,2] [] [] t139714 = true := by
  decide +kernel
def t139713 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139713_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,0,6,8,2] [11] [] t139713 = true := by
  decide +kernel
def t100993 : CertTree := (.conflictDup 5 7 8 10)
theorem t100993_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,10,8,6,7,2] [] [] t100993 = true := by
  decide +kernel
def t100992 : CertTree := (.conflictDup 4 6 8 10)
theorem t100992_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,0,8,6,7,2] [] [] t100992 = true := by
  decide +kernel
def t100991 : CertTree := (.branch false t139763 [(2,t139764),(4,t139765),(6,t139766)])
theorem t100991_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,0,8,6,7,2] [] [] t100991 = true := by
  dsimp only [t100991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139763_ok,t139764_ok,t139765_ok,t139766_ok]
  decide +kernel
def t100990 : CertTree := (.conflictDup 0 3 8 11)
theorem t100990_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,0,8,6,7,2] [] [] t100990 = true := by
  decide +kernel
def t100989 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t100989_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,0,8,6,7,2] [10] [] t100989 = true := by
  decide +kernel
def t100988 : CertTree := (.dual 5 [(1,p 0x3cd24418818c2)] [])
theorem t100988_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,8,10,6,7,2] [] [] t100988 = true := by
  decide +kernel
def t100987 : CertTree := (.conflictDup 4 6 8 10)
theorem t100987_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,8,0,6,7,2] [] [] t100987 = true := by
  decide +kernel
def t100986 : CertTree := (.advance 5 7 t139762)
theorem t100986_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,8,0,6,7,2] [] [] t100986 = true := by
  dsimp only [t100986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139762_ok]
  decide +kernel
def t100985 : CertTree := (.conflictDup 0 3 8 11)
theorem t100985_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,8,0,6,7,2] [] [] t100985 = true := by
  decide +kernel
def t100984 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t100984_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,8,0,6,7,2] [10] [] t100984 = true := by
  decide +kernel
def t100983 : CertTree := (.advance 4 6 t139761)
theorem t100983_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,0,10,6,7,2] [] [] t100983 = true := by
  dsimp only [t100983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139761_ok]
  decide +kernel
def t100982 : CertTree := (.conflictDup 5 7 8 10)
theorem t100982_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,10,0,6,7,2] [] [] t100982 = true := by
  decide +kernel
def t100981 : CertTree := (.advance 4 6 t139760)
theorem t100981_ok : checkTreeNode 12 85 11 [1,4,0,10,8,3,0,0,6,7,2] [] [] t100981 = true := by
  dsimp only [t100981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139760_ok]
  decide +kernel
def t100980 : CertTree := (.conflictDup 0 3 8 11)
theorem t100980_ok : checkTreeNode 12 85 11 [1,4,10,0,8,3,0,0,6,7,2] [] [] t100980 = true := by
  decide +kernel
def t100979 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t100979_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,0,0,6,7,2] [10] [] t100979 = true := by
  decide +kernel
def t100978 : CertTree := (.branch false t139756 [(2,t139757),(4,t139758),(6,t139759)])
theorem t100978_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,0,10,6,7,2] [] [] t100978 = true := by
  dsimp only [t100978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139756_ok,t139757_ok,t139758_ok,t139759_ok]
  decide +kernel
def t100977 : CertTree := (.conflictDup 5 7 8 10)
theorem t100977_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,10,0,6,7,2] [] [] t100977 = true := by
  decide +kernel
def t100976 : CertTree := (.conflictDup 4 6 8 10)
theorem t100976_ok : checkTreeNode 12 85 11 [1,4,0,8,10,3,0,0,6,7,2] [] [] t100976 = true := by
  decide +kernel
def t100975 : CertTree := (.conflictDup 0 3 8 11)
theorem t100975_ok : checkTreeNode 12 85 11 [1,4,10,8,0,3,0,0,6,7,2] [] [] t100975 = true := by
  decide +kernel
def t100974 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t100974_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,0,0,6,7,2] [10] [] t100974 = true := by
  decide +kernel
def t100973 : CertTree := (.branch false t139752 [(2,t139753),(3,t139754),(6,t139755)])
theorem t100973_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,0,7,6,8,2] [] [] t100973 = true := by
  dsimp only [t100973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139752_ok,t139753_ok,t139754_ok,t139755_ok]
  decide +kernel
def t100972 : CertTree := (.branch false t139748 [(2,t139749),(4,t139750),(6,t139751)])
theorem t100972_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,0,7,6,8,2] [] [] t100972 = true := by
  dsimp only [t100972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139748_ok,t139749_ok,t139750_ok,t139751_ok]
  decide +kernel
def t100971 : CertTree := (.advance 4 6 t139747)
theorem t100971_ok : checkTreeNode 12 85 11 [1,4,0,9,8,3,0,7,6,10,2] [] [] t100971 = true := by
  dsimp only [t100971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139747_ok]
  decide +kernel
def t100970 : CertTree := (.conflictDup 5 7 7 9)
theorem t100970_ok : checkTreeNode 12 85 11 [1,4,0,9,8,3,10,7,6,0,2] [] [] t100970 = true := by
  decide +kernel
def t100969 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t100969_ok : checkTreeNode 12 85 11 [1,4,10,9,8,3,0,7,6,0,2] [] [] t100969 = true := by
  decide +kernel
def t100968 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100968_ok : checkTreeNode 12 85 11 [1,4,0,9,8,3,0,7,6,0,2] [10] [] t100968 = true := by
  decide +kernel
def t100967 : CertTree := (.conflictDup 6 8 8 11)
theorem t100967_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,10,7,6,9,2] [] [] t100967 = true := by
  decide +kernel
def t100966 : CertTree := (.conflictDup 4 6 7 9)
theorem t100966_ok : checkTreeNode 12 85 11 [1,4,0,8,10,3,0,7,6,9,2] [] [] t100966 = true := by
  decide +kernel
def t100965 : CertTree := (.conflictDup 0 3 8 10)
theorem t100965_ok : checkTreeNode 12 85 11 [1,4,10,8,0,3,0,7,6,9,2] [] [] t100965 = true := by
  decide +kernel
def t100964 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100964_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,0,7,6,9,2] [10] [] t100964 = true := by
  decide +kernel
def t100963 : CertTree := (.conflictDup 4 6 9 11)
theorem t100963_ok : checkTreeNode 12 85 11 [1,4,0,8,9,3,0,7,6,10,2] [] [] t100963 = true := by
  decide +kernel
def t100962 : CertTree := (.conflictDup 5 7 7 9)
theorem t100962_ok : checkTreeNode 12 85 11 [1,4,0,8,9,3,10,7,6,0,2] [] [] t100962 = true := by
  decide +kernel
def t100961 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t100961_ok : checkTreeNode 12 85 11 [1,4,10,8,9,3,0,7,6,0,2] [] [] t100961 = true := by
  decide +kernel
def t100960 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100960_ok : checkTreeNode 12 85 11 [1,4,0,8,9,3,0,7,6,0,2] [10] [] t100960 = true := by
  decide +kernel
def t100959 : CertTree := (.advance 4 6 t139746)
theorem t100959_ok : checkTreeNode 12 85 11 [1,4,0,9,8,3,7,0,6,0,2] [] [] t100959 = true := by
  dsimp only [t100959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139746_ok]
  decide +kernel
def t100958 : CertTree := (.advance 4 6 t139745)
theorem t100958_ok : checkTreeNode 12 85 11 [1,4,9,0,8,3,7,0,6,0,2] [] [] t100958 = true := by
  dsimp only [t100958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139745_ok]
  decide +kernel
def t100957 : CertTree := (.advance 9 11 t139744)
theorem t100957_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,7,0,6,9,2] [] [] t100957 = true := by
  dsimp only [t100957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139744_ok]
  decide +kernel
def t100956 : CertTree := (.branch false t139740 [(2,t139741),(7,t139742),(9,t139743)])
theorem t100956_ok : checkTreeNode 12 85 11 [1,4,0,8,9,3,7,0,6,0,2] [] [] t100956 = true := by
  dsimp only [t100956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139740_ok,t139741_ok,t139742_ok,t139743_ok]
  decide +kernel
def t100955 : CertTree := (.branch false t139736 [(4,t139737),(7,t139738),(9,t139739)])
theorem t100955_ok : checkTreeNode 12 85 11 [1,4,9,8,0,3,7,0,6,0,2] [] [] t100955 = true := by
  dsimp only [t100955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139736_ok,t139737_ok,t139738_ok,t139739_ok]
  decide +kernel
def t100954 : CertTree := (.advance 9 11 t139735)
theorem t100954_ok : checkTreeNode 12 85 11 [1,4,0,0,7,3,0,8,6,9,2] [] [] t100954 = true := by
  dsimp only [t100954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139735_ok]
  decide +kernel
def t100953 : CertTree := (.branch false t139731 [(2,t139732),(6,t139733),(9,t139734)])
theorem t100953_ok : checkTreeNode 12 85 11 [1,4,0,9,7,3,0,8,6,0,2] [] [] t100953 = true := by
  dsimp only [t100953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139731_ok,t139732_ok,t139733_ok,t139734_ok]
  decide +kernel
def t100952 : CertTree := (.advance 5 7 t139730)
theorem t100952_ok : checkTreeNode 12 85 11 [1,4,0,9,7,3,8,0,6,0,2] [] [] t100952 = true := by
  dsimp only [t100952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139730_ok]
  decide +kernel
def t100951 : CertTree := (.advance 5 7 t139729)
theorem t100951_ok : checkTreeNode 12 85 11 [1,4,9,0,7,3,8,0,6,0,2] [] [] t100951 = true := by
  dsimp only [t100951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139729_ok]
  decide +kernel
def t100950 : CertTree := (.branch false t139725 [(2,t139726),(7,t139727),(9,t139728)])
theorem t100950_ok : checkTreeNode 12 85 11 [1,4,0,8,7,3,9,0,6,0,2] [] [] t100950 = true := by
  dsimp only [t100950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139725_ok,t139726_ok,t139727_ok,t139728_ok]
  decide +kernel
def t100949 : CertTree := (.branch false t139721 [(3,t139722),(6,t139723),(9,t139724)])
theorem t100949_ok : checkTreeNode 12 85 11 [1,4,8,0,7,3,0,9,6,0,2] [] [] t100949 = true := by
  dsimp only [t100949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139721_ok,t139722_ok,t139723_ok,t139724_ok]
  decide +kernel
def t100948 : CertTree := (.branch false t139717 [(2,t139718),(4,t139719),(6,t139720)])
theorem t100948_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,9,6,8,2] [] [] t100948 = true := by
  dsimp only [t100948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139717_ok,t139718_ok,t139719_ok,t139720_ok]
  decide +kernel
def t100947 : CertTree := (.branch false t139713 [(2,t139714),(4,t139715),(7,t139716)])
theorem t100947_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,9,0,6,8,2] [] [] t100947 = true := by
  dsimp only [t100947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139713_ok,t139714_ok,t139715_ok,t139716_ok]
  decide +kernel
def t100946 : CertTree := (.dual 10002 [(153,p 0x2649483c618830c2),(229,p 0x2241482c418820c2),(1068,p 0x1e314824418820c2)] [])
theorem t100946_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,10,8,6,9,2] [] [] t100946 = true := by
  decide +kernel
def t100945 : CertTree := (.conflictDup 3 5 8 11)
theorem t100945_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,0,8,6,9,2] [] [] t100945 = true := by
  decide +kernel
def t100944 : CertTree := (.conflictDup 2 4 8 11)
theorem t100944_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,0,8,6,9,2] [] [] t100944 = true := by
  decide +kernel
def t100943 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100943_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,8,6,9,2] [10] [] t100943 = true := by
  decide +kernel
def t100942 : CertTree := (.conflictDup 4 6 9 11)
theorem t100942_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,8,6,10,2] [] [] t100942 = true := by
  decide +kernel
def t100941 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t100941_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,10,8,6,0,2] [] [] t100941 = true := by
  decide +kernel
def t100940 : CertTree := (.conflictDup 1 3 7 9)
theorem t100940_ok : checkTreeNode 12 85 11 [1,4,10,7,9,3,0,8,6,0,2] [] [] t100940 = true := by
  decide +kernel
def t100939 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100939_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,8,6,0,2] [10] [] t100939 = true := by
  decide +kernel
def t100938 : CertTree := (.conflictDup 4 6 9 11)
theorem t100938_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,8,0,6,10,2] [] [] t100938 = true := by
  decide +kernel
def t100937 : CertTree := (.conflictDup 3 5 7 9)
theorem t100937_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,8,10,6,0,2] [] [] t100937 = true := by
  decide +kernel
def t100936 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t100936_ok : checkTreeNode 12 85 11 [1,4,10,7,9,3,8,0,6,0,2] [] [] t100936 = true := by
  decide +kernel
def t100935 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t100935_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,8,0,6,0,2] [10] [] t100935 = true := by
  decide +kernel
def t100934 : CertTree := (.conflictDup 5 7 9 11)
theorem t100934_ok : checkTreeNode 12 85 11 [1,4,0,7,8,3,9,0,6,10,2] [] [] t100934 = true := by
  decide +kernel
def t100933 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t100933_ok : checkTreeNode 12 85 11 [1,4,0,7,8,3,9,10,6,0,2] [] [] t100933 = true := by
  decide +kernel
def t100932 : CertTree := (.conflictDup 0 3 3 5)
theorem t100932_ok : checkTreeNode 12 85 11 [1,4,10,7,8,3,9,0,6,0,2] [] [] t100932 = true := by
  decide +kernel
def t100931 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t100931_ok : checkTreeNode 12 85 11 [1,4,0,7,8,3,9,0,6,0,2] [10] [] t100931 = true := by
  decide +kernel
def t63073 : CertTree := (.branch false t100989 [(2,t100990),(3,t100991),(4,t100992),(6,t100993)])
theorem t63073_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,8,6,7,2] [] [] t63073 = true := by
  dsimp only [t63073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100989_ok,t100990_ok,t100991_ok,t100992_ok,t100993_ok]
  decide +kernel
def t63072 : CertTree := (.branch false t100984 [(2,t100985),(3,t100986),(4,t100987),(7,t100988)])
theorem t63072_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,8,0,6,7,2] [] [] t63072 = true := by
  dsimp only [t63072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100984_ok,t100985_ok,t100986_ok,t100987_ok,t100988_ok]
  decide +kernel
def t63071 : CertTree := (.branch false t100979 [(2,t100980),(3,t100981),(6,t100982),(7,t100983)])
theorem t63071_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,0,0,6,7,2] [] [] t63071 = true := by
  dsimp only [t63071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100979_ok,t100980_ok,t100981_ok,t100982_ok,t100983_ok]
  decide +kernel
def t63070 : CertTree := (.branch false t100974 [(2,t100975),(4,t100976),(6,t100977),(7,t100978)])
theorem t63070_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,0,0,6,7,2] [] [] t63070 = true := by
  dsimp only [t63070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100974_ok,t100975_ok,t100976_ok,t100977_ok,t100978_ok]
  decide +kernel
def t63069 : CertTree := (.conflictDup 6 8 8 11)
theorem t63069_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,9,7,6,8,2] [] [] t63069 = true := by
  decide +kernel
def t63068 : CertTree := (.advance 9 11 t100973)
theorem t63068_ok : checkTreeNode 12 85 10 [1,4,0,0,9,3,0,7,6,8,2] [] [] t63068 = true := by
  dsimp only [t63068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100973_ok]
  decide +kernel
def t63067 : CertTree := (.advance 9 11 t100972)
theorem t63067_ok : checkTreeNode 12 85 10 [1,4,0,9,0,3,0,7,6,8,2] [] [] t63067 = true := by
  dsimp only [t63067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100972_ok]
  decide +kernel
def t63066 : CertTree := (.conflictDup 0 3 8 10)
theorem t63066_ok : checkTreeNode 12 85 10 [1,4,9,0,0,3,0,7,6,8,2] [] [] t63066 = true := by
  decide +kernel
def t63065 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t63065_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,7,6,8,2] [9] [] t63065 = true := by
  decide +kernel
def t63064 : CertTree := (.conflictDup 4 6 9 11)
theorem t63064_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,0,7,6,9,2] [] [] t63064 = true := by
  decide +kernel
def t63063 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t63063_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,9,7,6,0,2] [] [] t63063 = true := by
  decide +kernel
def t63062 : CertTree := (.branch false t100968 [(2,t100969),(6,t100970),(9,t100971)])
theorem t63062_ok : checkTreeNode 12 85 10 [1,4,0,9,8,3,0,7,6,0,2] [] [] t63062 = true := by
  dsimp only [t63062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100968_ok,t100969_ok,t100970_ok,t100971_ok]
  decide +kernel
def t63061 : CertTree := (.conflictDup 1 3 7 9)
theorem t63061_ok : checkTreeNode 12 85 10 [1,4,9,0,8,3,0,7,6,0,2] [] [] t63061 = true := by
  decide +kernel
def t63060 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t63060_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,0,7,6,0,2] [9] [] t63060 = true := by
  decide +kernel
def t63059 : CertTree := (.branch false t100964 [(2,t100965),(4,t100966),(6,t100967)])
theorem t63059_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,0,7,6,9,2] [] [] t63059 = true := by
  dsimp only [t63059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100964_ok,t100965_ok,t100966_ok,t100967_ok]
  decide +kernel
def t63058 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t63058_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,9,7,6,0,2] [] [] t63058 = true := by
  decide +kernel
def t63057 : CertTree := (.branch false t100960 [(2,t100961),(6,t100962),(9,t100963)])
theorem t63057_ok : checkTreeNode 12 85 10 [1,4,0,8,9,3,0,7,6,0,2] [] [] t63057 = true := by
  dsimp only [t63057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100960_ok,t100961_ok,t100962_ok,t100963_ok]
  decide +kernel
def t63056 : CertTree := (.conflictDup 1 3 7 9)
theorem t63056_ok : checkTreeNode 12 85 10 [1,4,9,8,0,3,0,7,6,0,2] [] [] t63056 = true := by
  decide +kernel
def t63055 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63055_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,0,7,6,0,2] [9] [] t63055 = true := by
  decide +kernel
def t63054 : CertTree := (.conflictDup 4 6 9 11)
theorem t63054_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,7,0,6,9,2] [] [] t63054 = true := by
  decide +kernel
def t63053 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t63053_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,7,9,6,0,2] [] [] t63053 = true := by
  decide +kernel
def t63052 : CertTree := (.advance 5 7 t100959)
theorem t63052_ok : checkTreeNode 12 85 10 [1,4,0,9,8,3,7,0,6,0,2] [] [] t63052 = true := by
  dsimp only [t63052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100959_ok]
  decide +kernel
def t63051 : CertTree := (.advance 5 7 t100958)
theorem t63051_ok : checkTreeNode 12 85 10 [1,4,9,0,8,3,7,0,6,0,2] [] [] t63051 = true := by
  dsimp only [t63051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100958_ok]
  decide +kernel
def t63050 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t63050_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,7,0,6,0,2] [9] [] t63050 = true := by
  decide +kernel
def t63049 : CertTree := (.advance 5 7 t100957)
theorem t63049_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,7,0,6,9,2] [] [] t63049 = true := by
  dsimp only [t63049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100957_ok]
  decide +kernel
def t63048 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t63048_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,7,9,6,0,2] [] [] t63048 = true := by
  decide +kernel
def t63047 : CertTree := (.advance 5 7 t100956)
theorem t63047_ok : checkTreeNode 12 85 10 [1,4,0,8,9,3,7,0,6,0,2] [] [] t63047 = true := by
  dsimp only [t63047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100956_ok]
  decide +kernel
def t63046 : CertTree := (.advance 5 7 t100955)
theorem t63046_ok : checkTreeNode 12 85 10 [1,4,9,8,0,3,7,0,6,0,2] [] [] t63046 = true := by
  dsimp only [t63046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100955_ok]
  decide +kernel
def t63045 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63045_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,7,0,6,0,2] [9] [] t63045 = true := by
  decide +kernel
def t63044 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t63044_ok : checkTreeNode 12 85 10 [1,4,8,0,0,3,7,0,6,9,2] [] [] t63044 = true := by
  decide +kernel
def t63043 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t63043_ok : checkTreeNode 12 85 10 [1,4,8,0,0,3,7,9,6,0,2] [] [] t63043 = true := by
  decide +kernel
def t63042 : CertTree := (.conflictDup 1 3 4 6)
theorem t63042_ok : checkTreeNode 12 85 10 [1,4,8,0,9,3,7,0,6,0,2] [] [] t63042 = true := by
  decide +kernel
def t63041 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t63041_ok : checkTreeNode 12 85 10 [1,4,8,9,0,3,7,0,6,0,2] [] [] t63041 = true := by
  decide +kernel
def t63040 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t63040_ok : checkTreeNode 12 85 10 [1,4,8,0,0,3,7,0,6,0,2] [9] [] t63040 = true := by
  decide +kernel
def t63039 : CertTree := (.advance 4 6 t100954)
theorem t63039_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,8,6,9,2] [] [] t63039 = true := by
  dsimp only [t63039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100954_ok]
  decide +kernel
def t63038 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t63038_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,9,8,6,0,2] [] [] t63038 = true := by
  decide +kernel
def t63037 : CertTree := (.advance 4 6 t100953)
theorem t63037_ok : checkTreeNode 12 85 10 [1,4,0,9,7,3,0,8,6,0,2] [] [] t63037 = true := by
  dsimp only [t63037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100953_ok]
  decide +kernel
def t63036 : CertTree := (.conflictDup 0 3 7 9)
theorem t63036_ok : checkTreeNode 12 85 10 [1,4,9,0,7,3,0,8,6,0,2] [] [] t63036 = true := by
  decide +kernel
def t63035 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t63035_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,8,6,0,2] [9] [] t63035 = true := by
  decide +kernel
def t63034 : CertTree := (.conflictDup 5 7 9 11)
theorem t63034_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,8,0,6,9,2] [] [] t63034 = true := by
  decide +kernel
def t63033 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t63033_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,8,9,6,0,2] [] [] t63033 = true := by
  decide +kernel
def t63032 : CertTree := (.advance 4 6 t100952)
theorem t63032_ok : checkTreeNode 12 85 10 [1,4,0,9,7,3,8,0,6,0,2] [] [] t63032 = true := by
  dsimp only [t63032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100952_ok]
  decide +kernel
def t63031 : CertTree := (.advance 4 6 t100951)
theorem t63031_ok : checkTreeNode 12 85 10 [1,4,9,0,7,3,8,0,6,0,2] [] [] t63031 = true := by
  dsimp only [t63031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100951_ok]
  decide +kernel
def t63030 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t63030_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,8,0,6,0,2] [9] [] t63030 = true := by
  decide +kernel
def t63029 : CertTree := (.conflictDup 3 5 8 10)
theorem t63029_ok : checkTreeNode 12 85 10 [1,4,0,8,7,3,0,0,6,9,2] [] [] t63029 = true := by
  decide +kernel
def t63028 : CertTree := (.conflictDup 3 5 7 9)
theorem t63028_ok : checkTreeNode 12 85 10 [1,4,0,8,7,3,0,9,6,0,2] [] [] t63028 = true := by
  decide +kernel
def t63027 : CertTree := (.advance 4 6 t100950)
theorem t63027_ok : checkTreeNode 12 85 10 [1,4,0,8,7,3,9,0,6,0,2] [] [] t63027 = true := by
  dsimp only [t63027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100950_ok]
  decide +kernel
def t63026 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t63026_ok : checkTreeNode 12 85 10 [1,4,9,8,7,3,0,0,6,0,2] [] [] t63026 = true := by
  decide +kernel
def t63025 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t63025_ok : checkTreeNode 12 85 10 [1,4,0,8,7,3,0,0,6,0,2] [9] [] t63025 = true := by
  decide +kernel
def t63024 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t63024_ok : checkTreeNode 12 85 10 [1,4,8,0,7,3,0,0,6,9,2] [] [] t63024 = true := by
  decide +kernel
def t63023 : CertTree := (.advance 4 6 t100949)
theorem t63023_ok : checkTreeNode 12 85 10 [1,4,8,0,7,3,0,9,6,0,2] [] [] t63023 = true := by
  dsimp only [t63023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100949_ok]
  decide +kernel
def t63022 : CertTree := (.conflictDup 1 3 5 7)
theorem t63022_ok : checkTreeNode 12 85 10 [1,4,8,0,7,3,9,0,6,0,2] [] [] t63022 = true := by
  decide +kernel
def t63021 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t63021_ok : checkTreeNode 12 85 10 [1,4,8,9,7,3,0,0,6,0,2] [] [] t63021 = true := by
  decide +kernel
def t63020 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t63020_ok : checkTreeNode 12 85 10 [1,4,8,0,7,3,0,0,6,0,2] [9] [] t63020 = true := by
  decide +kernel
def t63019 : CertTree := (.advance 9 11 t100948)
theorem t63019_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,9,6,8,2] [] [] t63019 = true := by
  dsimp only [t63019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100948_ok]
  decide +kernel
def t63018 : CertTree := (.advance 9 11 t100947)
theorem t63018_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,9,0,6,8,2] [] [] t63018 = true := by
  dsimp only [t63018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100947_ok]
  decide +kernel
def t63017 : CertTree := (.conflictDup 3 5 8 11)
theorem t63017_ok : checkTreeNode 12 85 10 [1,4,0,7,9,3,0,0,6,8,2] [] [] t63017 = true := by
  decide +kernel
def t63016 : CertTree := (.conflictDup 2 4 8 11)
theorem t63016_ok : checkTreeNode 12 85 10 [1,4,9,7,0,3,0,0,6,8,2] [] [] t63016 = true := by
  decide +kernel
def t63015 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t63015_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,0,6,8,2] [9] [] t63015 = true := by
  decide +kernel
def t63014 : CertTree := (.branch false t100943 [(2,t100944),(4,t100945),(6,t100946)])
theorem t63014_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,8,6,9,2] [] [] t63014 = true := by
  dsimp only [t63014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100943_ok,t100944_ok,t100945_ok,t100946_ok]
  decide +kernel
def t63013 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t63013_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,9,8,6,0,2] [] [] t63013 = true := by
  decide +kernel
def t63012 : CertTree := (.branch false t100939 [(2,t100940),(6,t100941),(9,t100942)])
theorem t63012_ok : checkTreeNode 12 85 10 [1,4,0,7,9,3,0,8,6,0,2] [] [] t63012 = true := by
  dsimp only [t63012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100939_ok,t100940_ok,t100941_ok,t100942_ok]
  decide +kernel
def t63011 : CertTree := (.conflictDup 0 3 7 9)
theorem t63011_ok : checkTreeNode 12 85 10 [1,4,9,7,0,3,0,8,6,0,2] [] [] t63011 = true := by
  decide +kernel
def t63010 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63010_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,8,6,0,2] [9] [] t63010 = true := by
  decide +kernel
def t63009 : CertTree := (.conflictDup 5 7 9 11)
theorem t63009_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,8,0,6,9,2] [] [] t63009 = true := by
  decide +kernel
def t63008 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t63008_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,8,9,6,0,2] [] [] t63008 = true := by
  decide +kernel
def t63007 : CertTree := (.branch false t100935 [(2,t100936),(7,t100937),(9,t100938)])
theorem t63007_ok : checkTreeNode 12 85 10 [1,4,0,7,9,3,8,0,6,0,2] [] [] t63007 = true := by
  dsimp only [t63007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100935_ok,t100936_ok,t100937_ok,t100938_ok]
  decide +kernel
def t63006 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t63006_ok : checkTreeNode 12 85 10 [1,4,9,7,0,3,8,0,6,0,2] [] [] t63006 = true := by
  decide +kernel
def t63005 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63005_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,8,0,6,0,2] [9] [] t63005 = true := by
  decide +kernel
def t63004 : CertTree := (.conflictDup 4 6 9 11)
theorem t63004_ok : checkTreeNode 12 85 10 [1,4,0,7,8,3,0,0,6,9,2] [] [] t63004 = true := by
  decide +kernel
def t63003 : CertTree := (.conflictDup 3 5 7 9)
theorem t63003_ok : checkTreeNode 12 85 10 [1,4,0,7,8,3,0,9,6,0,2] [] [] t63003 = true := by
  decide +kernel
def t63002 : CertTree := (.branch false t100931 [(2,t100932),(7,t100933),(9,t100934)])
theorem t63002_ok : checkTreeNode 12 85 10 [1,4,0,7,8,3,9,0,6,0,2] [] [] t63002 = true := by
  dsimp only [t63002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100931_ok,t100932_ok,t100933_ok,t100934_ok]
  decide +kernel
def t63001 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t63001_ok : checkTreeNode 12 85 10 [1,4,9,7,8,3,0,0,6,0,2] [] [] t63001 = true := by
  decide +kernel
def t63000 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t63000_ok : checkTreeNode 12 85 10 [1,4,0,7,8,3,0,0,6,0,2] [9] [] t63000 = true := by
  decide +kernel
def t62999 : CertTree := (.conflictDup 1 3 9 11)
theorem t62999_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,8,6,9,2] [] [] t62999 = true := by
  decide +kernel
def t62998 : CertTree := (.conflictDup 0 3 5 7)
theorem t62998_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,9,8,6,0,2] [] [] t62998 = true := by
  decide +kernel
def t62997 : CertTree := (.conflictDup 0 3 4 6)
theorem t62997_ok : checkTreeNode 12 85 10 [1,4,7,0,9,3,0,8,6,0,2] [] [] t62997 = true := by
  decide +kernel
def t62996 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t62996_ok : checkTreeNode 12 85 10 [1,4,7,9,0,3,0,8,6,0,2] [] [] t62996 = true := by
  decide +kernel
def t62995 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t62995_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,8,6,0,2] [9] [] t62995 = true := by
  decide +kernel
def t33658 : CertTree := (.advance 9 11 t63073)
theorem t33658_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,8,6,7,2] [] [] t33658 = true := by
  dsimp only [t33658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63073_ok]
  decide +kernel
def t33657 : CertTree := (.advance 9 11 t63072)
theorem t33657_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,8,0,6,7,2] [] [] t33657 = true := by
  dsimp only [t33657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63072_ok]
  decide +kernel
def t33656 : CertTree := (.advance 9 11 t63071)
theorem t33656_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,0,0,6,7,2] [] [] t33656 = true := by
  dsimp only [t33656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63071_ok]
  decide +kernel
def t33655 : CertTree := (.advance 9 11 t63070)
theorem t33655_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,0,0,6,7,2] [] [] t33655 = true := by
  dsimp only [t33655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63070_ok]
  decide +kernel
def t33654 : CertTree := (.conflictDup 0 3 8 10)
theorem t33654_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,0,0,6,7,2] [] [] t33654 = true := by
  decide +kernel
def t33653 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t33653_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,0,6,7,2] [8] [] t33653 = true := by
  decide +kernel
def t33652 : CertTree := (.branch false t63065 [(2,t63066),(3,t63067),(4,t63068),(6,t63069)])
theorem t33652_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,7,6,8,2] [] [] t33652 = true := by
  dsimp only [t33652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63065_ok,t63066_ok,t63067_ok,t63068_ok,t63069_ok]
  decide +kernel
def t33651 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t33651_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,8,7,6,0,2] [] [] t33651 = true := by
  decide +kernel
def t33650 : CertTree := (.branch false t63060 [(2,t63061),(3,t63062),(6,t63063),(9,t63064)])
theorem t33650_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,0,7,6,0,2] [] [] t33650 = true := by
  dsimp only [t33650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63060_ok,t63061_ok,t63062_ok,t63063_ok,t63064_ok]
  decide +kernel
def t33649 : CertTree := (.branch false t63055 [(2,t63056),(4,t63057),(6,t63058),(9,t63059)])
theorem t33649_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,0,7,6,0,2] [] [] t33649 = true := by
  dsimp only [t33649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63055_ok,t63056_ok,t63057_ok,t63058_ok,t63059_ok]
  decide +kernel
def t33648 : CertTree := (.conflictDup 0 3 7 9)
theorem t33648_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,0,7,6,0,2] [] [] t33648 = true := by
  decide +kernel
def t33647 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t33647_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,7,6,0,2] [8] [] t33647 = true := by
  decide +kernel
def t33646 : CertTree := (.conflictDup 5 7 9 11)
theorem t33646_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,7,0,6,8,2] [] [] t33646 = true := by
  decide +kernel
def t33645 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t33645_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,7,8,6,0,2] [] [] t33645 = true := by
  decide +kernel
def t33644 : CertTree := (.branch false t63050 [(2,t63051),(3,t63052),(7,t63053),(9,t63054)])
theorem t33644_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,7,0,6,0,2] [] [] t33644 = true := by
  dsimp only [t33644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63050_ok,t63051_ok,t63052_ok,t63053_ok,t63054_ok]
  decide +kernel
def t33643 : CertTree := (.branch false t63045 [(2,t63046),(4,t63047),(7,t63048),(9,t63049)])
theorem t33643_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,7,0,6,0,2] [] [] t33643 = true := by
  dsimp only [t33643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63045_ok,t63046_ok,t63047_ok,t63048_ok,t63049_ok]
  decide +kernel
def t33642 : CertTree := (.branch false t63040 [(3,t63041),(4,t63042),(7,t63043),(9,t63044)])
theorem t33642_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,7,0,6,0,2] [] [] t33642 = true := by
  dsimp only [t33642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63040_ok,t63041_ok,t63042_ok,t63043_ok,t63044_ok]
  decide +kernel
def t33641 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t33641_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,7,0,6,0,2] [8] [] t33641 = true := by
  decide +kernel
def t33640 : CertTree := (.conflictDup 4 6 9 11)
theorem t33640_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,0,0,6,8,2] [] [] t33640 = true := by
  decide +kernel
def t33639 : CertTree := (.branch false t63035 [(2,t63036),(3,t63037),(6,t63038),(9,t63039)])
theorem t33639_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,0,8,6,0,2] [] [] t33639 = true := by
  dsimp only [t33639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63035_ok,t63036_ok,t63037_ok,t63038_ok,t63039_ok]
  decide +kernel
def t33638 : CertTree := (.branch false t63030 [(2,t63031),(3,t63032),(7,t63033),(9,t63034)])
theorem t33638_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,8,0,6,0,2] [] [] t33638 = true := by
  dsimp only [t33638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63030_ok,t63031_ok,t63032_ok,t63033_ok,t63034_ok]
  decide +kernel
def t33637 : CertTree := (.branch false t63025 [(2,t63026),(6,t63027),(7,t63028),(9,t63029)])
theorem t33637_ok : checkTreeNode 12 85 9 [1,4,0,8,7,3,0,0,6,0,2] [] [] t33637 = true := by
  dsimp only [t33637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63025_ok,t63026_ok,t63027_ok,t63028_ok,t63029_ok]
  decide +kernel
def t33636 : CertTree := (.branch false t63020 [(3,t63021),(6,t63022),(7,t63023),(9,t63024)])
theorem t33636_ok : checkTreeNode 12 85 9 [1,4,8,0,7,3,0,0,6,0,2] [] [] t33636 = true := by
  dsimp only [t33636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63020_ok,t63021_ok,t63022_ok,t63023_ok,t63024_ok]
  decide +kernel
def t33635 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t33635_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,0,0,6,0,2] [8] [] t33635 = true := by
  decide +kernel
def t33634 : CertTree := (.branch false t63015 [(2,t63016),(4,t63017),(6,t63018),(7,t63019)])
theorem t33634_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,0,0,6,8,2] [] [] t33634 = true := by
  dsimp only [t33634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63015_ok,t63016_ok,t63017_ok,t63018_ok,t63019_ok]
  decide +kernel
def t33633 : CertTree := (.branch false t63010 [(2,t63011),(4,t63012),(6,t63013),(9,t63014)])
theorem t33633_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,0,8,6,0,2] [] [] t33633 = true := by
  dsimp only [t33633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63010_ok,t63011_ok,t63012_ok,t63013_ok,t63014_ok]
  decide +kernel
def t33632 : CertTree := (.branch false t63005 [(2,t63006),(4,t63007),(7,t63008),(9,t63009)])
theorem t33632_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,8,0,6,0,2] [] [] t33632 = true := by
  dsimp only [t33632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63005_ok,t63006_ok,t63007_ok,t63008_ok,t63009_ok]
  decide +kernel
def t33631 : CertTree := (.branch false t63000 [(2,t63001),(6,t63002),(7,t63003),(9,t63004)])
theorem t33631_ok : checkTreeNode 12 85 9 [1,4,0,7,8,3,0,0,6,0,2] [] [] t33631 = true := by
  dsimp only [t33631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63000_ok,t63001_ok,t63002_ok,t63003_ok,t63004_ok]
  decide +kernel
def t33630 : CertTree := (.dual 10000 [(476,p 0x172d492e992730f18a40c51852882942),(476,p 0x2e5a924d320e61e3148),(596,p 0x2e5a924d120e61a2948),(119,p 0x2e5a924cf1ce61a2948),(595,p 0xb96a4933c7398314a)] [])
theorem t33630_ok : checkTreeNode 12 85 9 [1,4,8,7,0,3,0,0,6,0,2] [] [] t33630 = true := by
  decide +kernel
def t33629 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t33629_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,0,0,6,0,2] [8] [] t33629 = true := by
  decide +kernel
def t33628 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t33628_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,0,0,6,8,2] [] [] t33628 = true := by
  decide +kernel
def t33627 : CertTree := (.branch false t62995 [(3,t62996),(4,t62997),(6,t62998),(9,t62999)])
theorem t33627_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,0,8,6,0,2] [] [] t33627 = true := by
  dsimp only [t33627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62995_ok,t62996_ok,t62997_ok,t62998_ok,t62999_ok]
  decide +kernel
def t33626 : CertTree := (.conflictDup 1 3 5 7)
theorem t33626_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,8,0,6,0,2] [] [] t33626 = true := by
  decide +kernel
def t33625 : CertTree := (.conflictDup 1 3 4 6)
theorem t33625_ok : checkTreeNode 12 85 9 [1,4,7,0,8,3,0,0,6,0,2] [] [] t33625 = true := by
  decide +kernel
def t33624 : CertTree := (.dual 10000 [(476,p 0x172d492e992730f18a40c51852882942),(476,p 0x2e5a924d320e61e3148),(596,p 0x2e5a924d120e61a2948),(119,p 0x2e5a924cf1ce61a2948),(595,p 0xb96a4933c7398314a)] [])
theorem t33624_ok : checkTreeNode 12 85 9 [1,4,7,8,0,3,0,0,6,0,2] [] [] t33624 = true := by
  decide +kernel
def t33623 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t33623_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,0,0,6,0,2] [8] [] t33623 = true := by
  decide +kernel
def t16878 : CertTree := (.branch false t33653 [(2,t33654),(3,t33655),(4,t33656),(6,t33657),(7,t33658)])
theorem t16878_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,0,6,7,2] [] [] t16878 = true := by
  dsimp only [t16878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33653_ok,t33654_ok,t33655_ok,t33656_ok,t33657_ok,t33658_ok]
  decide +kernel
def t16877 : CertTree := (.branch false t33647 [(2,t33648),(3,t33649),(4,t33650),(6,t33651),(9,t33652)])
theorem t16877_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,7,6,0,2] [] [] t16877 = true := by
  dsimp only [t16877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33647_ok,t33648_ok,t33649_ok,t33650_ok,t33651_ok,t33652_ok]
  decide +kernel
def t16876 : CertTree := (.branch false t33641 [(2,t33642),(3,t33643),(4,t33644),(7,t33645),(9,t33646)])
theorem t16876_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,7,0,6,0,2] [] [] t16876 = true := by
  dsimp only [t16876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33641_ok,t33642_ok,t33643_ok,t33644_ok,t33645_ok,t33646_ok]
  decide +kernel
def t16875 : CertTree := (.branch false t33635 [(2,t33636),(3,t33637),(6,t33638),(7,t33639),(9,t33640)])
theorem t16875_ok : checkTreeNode 12 85 8 [1,4,0,0,7,3,0,0,6,0,2] [] [] t16875 = true := by
  dsimp only [t16875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33635_ok,t33636_ok,t33637_ok,t33638_ok,t33639_ok,t33640_ok]
  decide +kernel
def t16874 : CertTree := (.branch false t33629 [(2,t33630),(4,t33631),(6,t33632),(7,t33633),(9,t33634)])
theorem t16874_ok : checkTreeNode 12 85 8 [1,4,0,7,0,3,0,0,6,0,2] [] [] t16874 = true := by
  dsimp only [t16874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33629_ok,t33630_ok,t33631_ok,t33632_ok,t33633_ok,t33634_ok]
  decide +kernel
def t16873 : CertTree := (.branch false t33623 [(3,t33624),(4,t33625),(6,t33626),(7,t33627),(9,t33628)])
theorem t16873_ok : checkTreeNode 12 85 8 [1,4,7,0,0,3,0,0,6,0,2] [] [] t16873 = true := by
  dsimp only [t16873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33623_ok,t33624_ok,t33625_ok,t33626_ok,t33627_ok,t33628_ok]
  decide +kernel
def t16872 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t16872_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,0,6,0,2] [7] [] t16872 = true := by
  decide +kernel
def t8035 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t8035_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,3,0,0,0,2] [6] [] t8035 = true := by
  decide +kernel
def t7825 : CertTree := (.branch false t16872 [(2,t16873),(3,t16874),(4,t16875),(6,t16876),(7,t16877),(9,t16878)])
theorem t7825_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,0,6,0,2] [] [] t7825 = true := by
  dsimp only [t7825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16872_ok,t16873_ok,t16874_ok,t16875_ok,t16876_ok,t16877_ok,t16878_ok]
  decide +kernel
end Pure12L85
