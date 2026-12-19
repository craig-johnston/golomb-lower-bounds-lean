import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223873 : CertTree := (.conflictDup 1 3 8 10)
theorem t223873_ok : checkTreeNode 11 72 15 [2,1,14,4,7,5,8,10,9,6] [] [] t223873 = true := by
  decide +kernel
def t223872 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223872_ok : checkTreeNode 11 72 15 [2,1,0,4,7,5,8,10,9,6] [14] [] t223872 = true := by
  decide +kernel
def t215325 : CertTree := (.conflictDup 1 3 8 10)
theorem t215325_ok : checkTreeNode 11 72 14 [2,1,13,4,7,5,10,9,8,6] [] [] t215325 = true := by
  decide +kernel
def t215324 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215324_ok : checkTreeNode 11 72 14 [2,1,0,4,7,5,10,9,8,6] [13] [] t215324 = true := by
  decide +kernel
def t215323 : CertTree := (.branch false t223872 [(2,t223873)])
theorem t215323_ok : checkTreeNode 11 72 14 [2,1,0,4,7,5,8,10,9,6] [] [] t215323 = true := by
  dsimp only [t215323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223872_ok,t223873_ok]
  decide +kernel
def t197799 : CertTree := (.branch false t215324 [(2,t215325)])
theorem t197799_ok : checkTreeNode 11 72 13 [2,1,0,4,7,5,10,9,8,6] [] [] t197799 = true := by
  dsimp only [t197799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215324_ok,t215325_ok]
  decide +kernel
def t197798 : CertTree := (.advance 5 7 t215323)
theorem t197798_ok : checkTreeNode 11 72 13 [2,1,0,4,7,5,8,10,9,6] [] [] t197798 = true := by
  dsimp only [t197798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215323_ok]
  decide +kernel
def t169634 : CertTree := (.advance 4 6 t197799)
theorem t169634_ok : checkTreeNode 11 72 12 [2,1,0,4,7,5,10,9,8,6] [] [] t169634 = true := by
  dsimp only [t169634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197799_ok]
  decide +kernel
def t169633 : CertTree := (.advance 4 6 t197798)
theorem t169633_ok : checkTreeNode 11 72 12 [2,1,0,4,7,5,8,10,9,6] [] [] t169633 = true := by
  dsimp only [t169633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197798_ok]
  decide +kernel
def t132841 : CertTree := (.conflictDup 4 6 7 9)
theorem t132841_ok : checkTreeNode 11 72 11 [2,1,0,4,10,5,9,8,7,6] [] [] t132841 = true := by
  decide +kernel
def t132840 : CertTree := (.conflictDup 0 3 8 10)
theorem t132840_ok : checkTreeNode 11 72 11 [2,1,10,4,0,5,9,8,7,6] [] [] t132840 = true := by
  decide +kernel
def t132839 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132839_ok : checkTreeNode 11 72 11 [2,1,0,4,0,5,9,8,7,6] [10] [] t132839 = true := by
  decide +kernel
def t132838 : CertTree := (.conflictDup 5 7 8 10)
theorem t132838_ok : checkTreeNode 11 72 11 [2,1,0,4,8,5,10,7,9,6] [] [] t132838 = true := by
  decide +kernel
def t132837 : CertTree := (.conflictDup 1 4 8 10)
theorem t132837_ok : checkTreeNode 11 72 11 [2,1,10,4,8,5,0,7,9,6] [] [] t132837 = true := by
  decide +kernel
def t132836 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132836_ok : checkTreeNode 11 72 11 [2,1,0,4,8,5,0,7,9,6] [10] [] t132836 = true := by
  decide +kernel
def t132835 : CertTree := (.conflictDup 6 8 8 10)
theorem t132835_ok : checkTreeNode 11 72 11 [2,1,0,4,8,5,9,7,10,6] [] [] t132835 = true := by
  decide +kernel
def t132834 : CertTree := (.conflictDup 2 4 5 7)
theorem t132834_ok : checkTreeNode 11 72 11 [2,1,10,4,8,5,9,7,0,6] [] [] t132834 = true := by
  decide +kernel
def t132833 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t132833_ok : checkTreeNode 11 72 11 [2,1,0,4,8,5,9,7,0,6] [10] [] t132833 = true := by
  decide +kernel
def t132832 : CertTree := (.conflictDup 3 5 8 10)
theorem t132832_ok : checkTreeNode 11 72 11 [2,1,0,4,10,5,7,9,8,6] [] [] t132832 = true := by
  decide +kernel
def t132831 : CertTree := (.conflictDup 2 4 8 10)
theorem t132831_ok : checkTreeNode 11 72 11 [2,1,10,4,0,5,7,9,8,6] [] [] t132831 = true := by
  decide +kernel
def t132830 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132830_ok : checkTreeNode 11 72 11 [2,1,0,4,0,5,7,9,8,6] [10] [] t132830 = true := by
  decide +kernel
def t132829 : CertTree := (.conflictDup 3 6 7 9)
theorem t132829_ok : checkTreeNode 11 72 11 [2,1,0,4,9,5,7,8,10,6] [] [] t132829 = true := by
  decide +kernel
def t132828 : CertTree := (.conflictDup 1 4 6 8)
theorem t132828_ok : checkTreeNode 11 72 11 [2,1,10,4,9,5,7,8,0,6] [] [] t132828 = true := by
  decide +kernel
def t132827 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t132827_ok : checkTreeNode 11 72 11 [2,1,0,4,9,5,7,8,0,6] [10] [] t132827 = true := by
  decide +kernel
def t132826 : CertTree := (.advance 3 5 t169634)
theorem t132826_ok : checkTreeNode 11 72 11 [2,1,0,4,7,5,10,9,8,6] [] [] t132826 = true := by
  dsimp only [t132826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169634_ok]
  decide +kernel
def t132825 : CertTree := (.conflictDup 2 4 8 10)
theorem t132825_ok : checkTreeNode 11 72 11 [2,1,10,4,7,5,0,9,8,6] [] [] t132825 = true := by
  decide +kernel
def t132824 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132824_ok : checkTreeNode 11 72 11 [2,1,0,4,7,5,0,9,8,6] [10] [] t132824 = true := by
  decide +kernel
def t132823 : CertTree := (.conflictDup 5 7 8 10)
theorem t132823_ok : checkTreeNode 11 72 11 [2,1,0,4,7,5,10,8,9,6] [] [] t132823 = true := by
  decide +kernel
def t132822 : CertTree := (.conflictDup 1 4 8 10)
theorem t132822_ok : checkTreeNode 11 72 11 [2,1,10,4,7,5,0,8,9,6] [] [] t132822 = true := by
  decide +kernel
def t132821 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132821_ok : checkTreeNode 11 72 11 [2,1,0,4,7,5,0,8,9,6] [10] [] t132821 = true := by
  decide +kernel
def t132820 : CertTree := (.advance 3 5 t169633)
theorem t132820_ok : checkTreeNode 11 72 11 [2,1,0,4,7,5,8,10,9,6] [] [] t132820 = true := by
  dsimp only [t132820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169633_ok]
  decide +kernel
def t132819 : CertTree := (.conflictDup 1 4 8 10)
theorem t132819_ok : checkTreeNode 11 72 11 [2,1,10,4,7,5,8,0,9,6] [] [] t132819 = true := by
  decide +kernel
def t132818 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132818_ok : checkTreeNode 11 72 11 [2,1,0,4,7,5,8,0,9,6] [10] [] t132818 = true := by
  decide +kernel
def t132817 : CertTree := (.conflictDup 3 5 8 10)
theorem t132817_ok : checkTreeNode 11 72 11 [2,1,0,4,10,5,7,9,6,8] [] [] t132817 = true := by
  decide +kernel
def t132816 : CertTree := (.conflictDup 2 4 8 10)
theorem t132816_ok : checkTreeNode 11 72 11 [2,1,10,4,0,5,7,9,6,8] [] [] t132816 = true := by
  decide +kernel
def t132815 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132815_ok : checkTreeNode 11 72 11 [2,1,0,4,0,5,7,9,6,8] [10] [] t132815 = true := by
  decide +kernel
def t132814 : CertTree := (.conflictDup 5 7 7 9)
theorem t132814_ok : checkTreeNode 11 72 11 [2,1,0,4,7,5,10,9,6,8] [] [] t132814 = true := by
  decide +kernel
def t132813 : CertTree := (.conflictDup 2 4 8 10)
theorem t132813_ok : checkTreeNode 11 72 11 [2,1,10,4,7,5,0,9,6,8] [] [] t132813 = true := by
  decide +kernel
def t132812 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132812_ok : checkTreeNode 11 72 11 [2,1,0,4,7,5,0,9,6,8] [10] [] t132812 = true := by
  decide +kernel
def t132811 : CertTree := (.conflictDup 4 6 7 9)
theorem t132811_ok : checkTreeNode 11 72 11 [2,1,0,4,10,5,8,6,9,7] [] [] t132811 = true := by
  decide +kernel
def t132810 : CertTree := (.conflictDup 1 4 7 9)
theorem t132810_ok : checkTreeNode 11 72 11 [2,1,10,4,0,5,8,6,9,7] [] [] t132810 = true := by
  decide +kernel
def t132809 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132809_ok : checkTreeNode 11 72 11 [2,1,0,4,0,5,8,6,9,7] [10] [] t132809 = true := by
  decide +kernel
def t132808 : CertTree := (.conflictDup 6 8 8 10)
theorem t132808_ok : checkTreeNode 11 72 11 [2,1,0,4,8,5,10,6,9,7] [] [] t132808 = true := by
  decide +kernel
def t132807 : CertTree := (.conflictDup 2 5 7 10)
theorem t132807_ok : checkTreeNode 11 72 11 [2,1,10,4,8,5,0,6,9,7] [] [] t132807 = true := by
  decide +kernel
def t132806 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132806_ok : checkTreeNode 11 72 11 [2,1,0,4,8,5,0,6,9,7] [10] [] t132806 = true := by
  decide +kernel
def t132805 : CertTree := (.conflictDup 3 6 7 9)
theorem t132805_ok : checkTreeNode 11 72 11 [2,1,0,4,9,5,6,10,8,7] [] [] t132805 = true := by
  decide +kernel
def t132804 : CertTree := (.conflictDup 1 4 8 10)
theorem t132804_ok : checkTreeNode 11 72 11 [2,1,10,4,9,5,6,0,8,7] [] [] t132804 = true := by
  decide +kernel
def t132803 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132803_ok : checkTreeNode 11 72 11 [2,1,0,4,9,5,6,0,8,7] [10] [] t132803 = true := by
  decide +kernel
def t132802 : CertTree := (.conflictDup 3 5 6 8)
theorem t132802_ok : checkTreeNode 11 72 11 [2,1,0,4,10,5,6,8,9,7] [] [] t132802 = true := by
  decide +kernel
def t132801 : CertTree := (.conflictDup 0 4 7 9)
theorem t132801_ok : checkTreeNode 11 72 11 [2,1,10,4,0,5,6,8,9,7] [] [] t132801 = true := by
  decide +kernel
def t132800 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132800_ok : checkTreeNode 11 72 11 [2,1,0,4,0,5,6,8,9,7] [10] [] t132800 = true := by
  decide +kernel
def t93058 : CertTree := (.branch false t132839 [(2,t132840),(4,t132841)])
theorem t93058_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,9,8,7,6] [] [] t93058 = true := by
  dsimp only [t93058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132839_ok,t132840_ok,t132841_ok]
  decide +kernel
def t93057 : CertTree := (.conflictDup 3 5 8 10)
theorem t93057_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,0,8,7,6] [] [] t93057 = true := by
  decide +kernel
def t93056 : CertTree := (.conflictDup 2 4 8 10)
theorem t93056_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,0,8,7,6] [] [] t93056 = true := by
  decide +kernel
def t93055 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93055_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,0,8,7,6] [9] [] t93055 = true := by
  decide +kernel
def t93054 : CertTree := (.conflictDup 5 7 8 10)
theorem t93054_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,9,7,8,6] [] [] t93054 = true := by
  decide +kernel
def t93053 : CertTree := (.conflictDup 4 6 8 10)
theorem t93053_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,0,7,8,6] [] [] t93053 = true := by
  decide +kernel
def t93052 : CertTree := (.conflictDup 1 4 8 10)
theorem t93052_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,0,7,8,6] [] [] t93052 = true := by
  decide +kernel
def t93051 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93051_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,0,7,8,6] [9] [] t93051 = true := by
  decide +kernel
def t93050 : CertTree := (.conflictDup 6 8 8 10)
theorem t93050_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,8,7,9,6] [] [] t93050 = true := by
  decide +kernel
def t93049 : CertTree := (.conflictDup 3 5 5 7)
theorem t93049_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,8,7,0,6] [] [] t93049 = true := by
  decide +kernel
def t93048 : CertTree := (.conflictDup 2 4 5 7)
theorem t93048_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,8,7,0,6] [] [] t93048 = true := by
  decide +kernel
def t93047 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93047_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,8,7,0,6] [9] [] t93047 = true := by
  decide +kernel
def t93046 : CertTree := (.branch false t132836 [(2,t132837),(6,t132838)])
theorem t93046_ok : checkTreeNode 11 72 10 [2,1,0,4,8,5,0,7,9,6] [] [] t93046 = true := by
  dsimp only [t93046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132836_ok,t132837_ok,t132838_ok]
  decide +kernel
def t93045 : CertTree := (.branch false t132833 [(2,t132834),(8,t132835)])
theorem t93045_ok : checkTreeNode 11 72 10 [2,1,0,4,8,5,9,7,0,6] [] [] t93045 = true := by
  dsimp only [t93045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132833_ok,t132834_ok,t132835_ok]
  decide +kernel
def t93044 : CertTree := (.conflictDup 2 4 4 6)
theorem t93044_ok : checkTreeNode 11 72 10 [2,1,9,4,8,5,0,7,0,6] [] [] t93044 = true := by
  decide +kernel
def t93043 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93043_ok : checkTreeNode 11 72 10 [2,1,0,4,8,5,0,7,0,6] [9] [] t93043 = true := by
  decide +kernel
def t93042 : CertTree := (.branch false t132830 [(2,t132831),(4,t132832)])
theorem t93042_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,7,9,8,6] [] [] t93042 = true := by
  dsimp only [t93042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132830_ok,t132831_ok,t132832_ok]
  decide +kernel
def t93041 : CertTree := (.conflictDup 4 6 8 10)
theorem t93041_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,7,0,8,6] [] [] t93041 = true := by
  decide +kernel
def t93040 : CertTree := (.conflictDup 1 4 8 10)
theorem t93040_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,7,0,8,6] [] [] t93040 = true := by
  decide +kernel
def t93039 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93039_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,7,0,8,6] [9] [] t93039 = true := by
  decide +kernel
def t93038 : CertTree := (.conflictDup 6 8 8 10)
theorem t93038_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,7,8,9,6] [] [] t93038 = true := by
  decide +kernel
def t93037 : CertTree := (.branch false t132827 [(2,t132828),(8,t132829)])
theorem t93037_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,7,8,0,6] [] [] t93037 = true := by
  dsimp only [t93037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132827_ok,t132828_ok,t132829_ok]
  decide +kernel
def t93036 : CertTree := (.conflictDup 0 3 5 7)
theorem t93036_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,7,8,0,6] [] [] t93036 = true := by
  decide +kernel
def t93035 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93035_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,7,8,0,6] [9] [] t93035 = true := by
  decide +kernel
def t93034 : CertTree := (.branch false t132824 [(2,t132825),(6,t132826)])
theorem t93034_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,0,9,8,6] [] [] t93034 = true := by
  dsimp only [t93034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132824_ok,t132825_ok,t132826_ok]
  decide +kernel
def t93033 : CertTree := (.conflictDup 5 7 8 10)
theorem t93033_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,9,0,8,6] [] [] t93033 = true := by
  decide +kernel
def t93032 : CertTree := (.conflictDup 1 4 8 10)
theorem t93032_ok : checkTreeNode 11 72 10 [2,1,9,4,7,5,0,0,8,6] [] [] t93032 = true := by
  decide +kernel
def t93031 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93031_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,0,0,8,6] [9] [] t93031 = true := by
  decide +kernel
def t93030 : CertTree := (.branch false t132821 [(2,t132822),(6,t132823)])
theorem t93030_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,0,8,9,6] [] [] t93030 = true := by
  dsimp only [t93030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132821_ok,t132822_ok,t132823_ok]
  decide +kernel
def t93029 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t93029_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,9,8,0,6] [] [] t93029 = true := by
  decide +kernel
def t93028 : CertTree := (.conflictDup 0 3 4 6)
theorem t93028_ok : checkTreeNode 11 72 10 [2,1,9,4,7,5,0,8,0,6] [] [] t93028 = true := by
  decide +kernel
def t93027 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93027_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,0,8,0,6] [9] [] t93027 = true := by
  decide +kernel
def t93026 : CertTree := (.branch false t132818 [(2,t132819),(7,t132820)])
theorem t93026_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,8,0,9,6] [] [] t93026 = true := by
  dsimp only [t93026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132818_ok,t132819_ok,t132820_ok]
  decide +kernel
def t93025 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t93025_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,8,9,0,6] [] [] t93025 = true := by
  decide +kernel
def t93024 : CertTree := (.conflictDup 2 4 5 7)
theorem t93024_ok : checkTreeNode 11 72 10 [2,1,9,4,7,5,8,0,0,6] [] [] t93024 = true := by
  decide +kernel
def t93023 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93023_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,8,0,0,6] [9] [] t93023 = true := by
  decide +kernel
def t93022 : CertTree := (.conflictDup 5 7 7 9)
theorem t93022_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,9,8,6,7] [] [] t93022 = true := by
  decide +kernel
def t93021 : CertTree := (.conflictDup 3 5 8 10)
theorem t93021_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,0,8,6,7] [] [] t93021 = true := by
  decide +kernel
def t93020 : CertTree := (.conflictDup 2 4 8 10)
theorem t93020_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,0,8,6,7] [] [] t93020 = true := by
  decide +kernel
def t93019 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93019_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,0,8,6,7] [9] [] t93019 = true := by
  decide +kernel
def t93018 : CertTree := (.conflictDup 5 7 8 10)
theorem t93018_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,9,7,6,8] [] [] t93018 = true := by
  decide +kernel
def t93017 : CertTree := (.conflictDup 4 6 8 10)
theorem t93017_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,0,7,6,8] [] [] t93017 = true := by
  decide +kernel
def t93016 : CertTree := (.conflictDup 1 4 8 10)
theorem t93016_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,0,7,6,8] [] [] t93016 = true := by
  decide +kernel
def t93015 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93015_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,0,7,6,8] [9] [] t93015 = true := by
  decide +kernel
def t93014 : CertTree := (.branch false t132815 [(2,t132816),(4,t132817)])
theorem t93014_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,7,9,6,8] [] [] t93014 = true := by
  dsimp only [t93014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132815_ok,t132816_ok,t132817_ok]
  decide +kernel
def t93013 : CertTree := (.conflictDup 4 6 8 10)
theorem t93013_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,7,0,6,8] [] [] t93013 = true := by
  decide +kernel
def t93012 : CertTree := (.conflictDup 1 4 8 10)
theorem t93012_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,7,0,6,8] [] [] t93012 = true := by
  decide +kernel
def t93011 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93011_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,7,0,6,8] [9] [] t93011 = true := by
  decide +kernel
def t93010 : CertTree := (.branch false t132812 [(2,t132813),(6,t132814)])
theorem t93010_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,0,9,6,8] [] [] t93010 = true := by
  dsimp only [t93010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132812_ok,t132813_ok,t132814_ok]
  decide +kernel
def t93009 : CertTree := (.conflictDup 5 7 8 10)
theorem t93009_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,9,0,6,8] [] [] t93009 = true := by
  decide +kernel
def t93008 : CertTree := (.conflictDup 1 4 8 10)
theorem t93008_ok : checkTreeNode 11 72 10 [2,1,9,4,7,5,0,0,6,8] [] [] t93008 = true := by
  decide +kernel
def t93007 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93007_ok : checkTreeNode 11 72 10 [2,1,0,4,7,5,0,0,6,8] [9] [] t93007 = true := by
  decide +kernel
def t93006 : CertTree := (.conflictDup 6 8 8 10)
theorem t93006_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,9,6,8,7] [] [] t93006 = true := by
  decide +kernel
def t93005 : CertTree := (.conflictDup 4 6 7 9)
theorem t93005_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,0,6,8,7] [] [] t93005 = true := by
  decide +kernel
def t93004 : CertTree := (.conflictDup 1 4 7 9)
theorem t93004_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,0,6,8,7] [] [] t93004 = true := by
  decide +kernel
def t93003 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93003_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,0,6,8,7] [9] [] t93003 = true := by
  decide +kernel
def t93002 : CertTree := (.branch false t132809 [(2,t132810),(4,t132811)])
theorem t93002_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,8,6,9,7] [] [] t93002 = true := by
  dsimp only [t93002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132809_ok,t132810_ok,t132811_ok]
  decide +kernel
def t93001 : CertTree := (.conflictDup 4 6 6 8)
theorem t93001_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,8,6,0,7] [] [] t93001 = true := by
  decide +kernel
def t93000 : CertTree := (.conflictDup 1 4 6 8)
theorem t93000_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,8,6,0,7] [] [] t93000 = true := by
  decide +kernel
def t92999 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t92999_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,8,6,0,7] [9] [] t92999 = true := by
  decide +kernel
def t92998 : CertTree := (.branch false t132806 [(2,t132807),(6,t132808)])
theorem t92998_ok : checkTreeNode 11 72 10 [2,1,0,4,8,5,0,6,9,7] [] [] t92998 = true := by
  dsimp only [t92998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132806_ok,t132807_ok,t132808_ok]
  decide +kernel
def t92997 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t92997_ok : checkTreeNode 11 72 10 [2,1,0,4,8,5,9,6,0,7] [] [] t92997 = true := by
  decide +kernel
def t92996 : CertTree := (.conflictDup 2 4 4 6)
theorem t92996_ok : checkTreeNode 11 72 10 [2,1,9,4,8,5,0,6,0,7] [] [] t92996 = true := by
  decide +kernel
def t92995 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t92995_ok : checkTreeNode 11 72 10 [2,1,0,4,8,5,0,6,0,7] [9] [] t92995 = true := by
  decide +kernel
def t92994 : CertTree := (.conflictDup 6 8 8 10)
theorem t92994_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,9,6,7,8] [] [] t92994 = true := by
  decide +kernel
def t92993 : CertTree := (.conflictDup 3 5 7 9)
theorem t92993_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,0,6,7,8] [] [] t92993 = true := by
  decide +kernel
def t92992 : CertTree := (.conflictDup 2 4 7 9)
theorem t92992_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,0,6,7,8] [] [] t92992 = true := by
  decide +kernel
def t92991 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92991_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,0,6,7,8] [9] [] t92991 = true := by
  decide +kernel
def t92990 : CertTree := (.conflictDup 6 8 8 10)
theorem t92990_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,6,9,8,7] [] [] t92990 = true := by
  decide +kernel
def t92989 : CertTree := (.branch false t132803 [(2,t132804),(7,t132805)])
theorem t92989_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,6,0,8,7] [] [] t92989 = true := by
  dsimp only [t92989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132803_ok,t132804_ok,t132805_ok]
  decide +kernel
def t92988 : CertTree := (.dual 10001 [(1667,p 0x22420e21061e2948),(1666,p 0x44841c294a),(1667,p 0x8420294a)] [])
theorem t92988_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,6,0,8,7] [] [] t92988 = true := by
  decide +kernel
def t92987 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t92987_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,6,0,8,7] [9] [] t92987 = true := by
  decide +kernel
def t92986 : CertTree := (.branch false t132800 [(2,t132801),(4,t132802)])
theorem t92986_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,6,8,9,7] [] [] t92986 = true := by
  dsimp only [t92986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132800_ok,t132801_ok,t132802_ok]
  decide +kernel
def t92985 : CertTree := (.conflictDup 4 6 6 8)
theorem t92985_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,6,8,0,7] [] [] t92985 = true := by
  decide +kernel
def t92984 : CertTree := (.conflictDup 1 4 6 8)
theorem t92984_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,6,8,0,7] [] [] t92984 = true := by
  decide +kernel
def t92983 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t92983_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,6,8,0,7] [9] [] t92983 = true := by
  decide +kernel
def t92982 : CertTree := (.conflictDup 6 8 8 10)
theorem t92982_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,6,9,7,8] [] [] t92982 = true := by
  decide +kernel
def t92981 : CertTree := (.dual 12 [(1,p 0x152907148309414420834618830c2)] [])
theorem t92981_ok : checkTreeNode 11 72 10 [2,1,0,4,9,5,6,0,7,8] [] [] t92981 = true := by
  decide +kernel
def t92980 : CertTree := (.dual 10001 [(1667,p 0x22420e21061e2948),(1666,p 0x44841c294a),(1667,p 0x8420294a)] [])
theorem t92980_ok : checkTreeNode 11 72 10 [2,1,9,4,0,5,6,0,7,8] [] [] t92980 = true := by
  decide +kernel
def t92979 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t92979_ok : checkTreeNode 11 72 10 [2,1,0,4,0,5,6,0,7,8] [9] [] t92979 = true := by
  decide +kernel
def t56304 : CertTree := (.branch false t93055 [(2,t93056),(4,t93057),(6,t93058)])
theorem t56304_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,8,7,6] [] [] t56304 = true := by
  dsimp only [t56304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93055_ok,t93056_ok,t93057_ok,t93058_ok]
  decide +kernel
def t56303 : CertTree := (.conflictDup 5 7 8 10)
theorem t56303_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,8,0,7,6] [] [] t56303 = true := by
  decide +kernel
def t56302 : CertTree := (.conflictDup 4 6 8 10)
theorem t56302_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,0,0,7,6] [] [] t56302 = true := by
  decide +kernel
def t56301 : CertTree := (.conflictDup 1 4 8 10)
theorem t56301_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,0,0,7,6] [] [] t56301 = true := by
  decide +kernel
def t56300 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t56300_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,0,7,6] [8] [] t56300 = true := by
  decide +kernel
def t56299 : CertTree := (.branch false t93051 [(2,t93052),(4,t93053),(6,t93054)])
theorem t56299_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,7,8,6] [] [] t56299 = true := by
  dsimp only [t56299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93051_ok,t93052_ok,t93053_ok,t93054_ok]
  decide +kernel
def t56298 : CertTree := (.branch false t93047 [(2,t93048),(4,t93049),(8,t93050)])
theorem t56298_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,8,7,0,6] [] [] t56298 = true := by
  dsimp only [t56298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93047_ok,t93048_ok,t93049_ok,t93050_ok]
  decide +kernel
def t56297 : CertTree := (.branch false t93043 [(2,t93044),(6,t93045),(8,t93046)])
theorem t56297_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,0,7,0,6] [] [] t56297 = true := by
  dsimp only [t56297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93043_ok,t93044_ok,t93045_ok,t93046_ok]
  decide +kernel
def t56296 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t56296_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,0,7,0,6] [] [] t56296 = true := by
  decide +kernel
def t56295 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t56295_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,7,0,6] [8] [] t56295 = true := by
  decide +kernel
def t56294 : CertTree := (.branch false t93039 [(2,t93040),(4,t93041),(7,t93042)])
theorem t56294_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,7,0,8,6] [] [] t56294 = true := by
  dsimp only [t56294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93039_ok,t93040_ok,t93041_ok,t93042_ok]
  decide +kernel
def t56293 : CertTree := (.branch false t93035 [(2,t93036),(4,t93037),(8,t93038)])
theorem t56293_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,7,8,0,6] [] [] t56293 = true := by
  dsimp only [t56293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93035_ok,t93036_ok,t93037_ok,t93038_ok]
  decide +kernel
def t56292 : CertTree := (.conflictDup 3 5 5 7)
theorem t56292_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,7,0,0,6] [] [] t56292 = true := by
  decide +kernel
def t56291 : CertTree := (.conflictDup 2 4 5 7)
theorem t56291_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,7,0,0,6] [] [] t56291 = true := by
  decide +kernel
def t56290 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t56290_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,7,0,0,6] [8] [] t56290 = true := by
  decide +kernel
def t56289 : CertTree := (.branch false t93031 [(2,t93032),(6,t93033),(7,t93034)])
theorem t56289_ok : checkTreeNode 11 72 9 [2,1,0,4,7,5,0,0,8,6] [] [] t56289 = true := by
  dsimp only [t56289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93031_ok,t93032_ok,t93033_ok,t93034_ok]
  decide +kernel
def t56288 : CertTree := (.branch false t93027 [(2,t93028),(6,t93029),(8,t93030)])
theorem t56288_ok : checkTreeNode 11 72 9 [2,1,0,4,7,5,0,8,0,6] [] [] t56288 = true := by
  dsimp only [t56288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93027_ok,t93028_ok,t93029_ok,t93030_ok]
  decide +kernel
def t56287 : CertTree := (.branch false t93023 [(2,t93024),(7,t93025),(8,t93026)])
theorem t56287_ok : checkTreeNode 11 72 9 [2,1,0,4,7,5,8,0,0,6] [] [] t56287 = true := by
  dsimp only [t56287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93023_ok,t93024_ok,t93025_ok,t93026_ok]
  decide +kernel
def t56286 : CertTree := (.conflictDup 2 4 4 6)
theorem t56286_ok : checkTreeNode 11 72 9 [2,1,8,4,7,5,0,0,0,6] [] [] t56286 = true := by
  decide +kernel
def t56285 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t56285_ok : checkTreeNode 11 72 9 [2,1,0,4,7,5,0,0,0,6] [8] [] t56285 = true := by
  decide +kernel
def t56284 : CertTree := (.branch false t93019 [(2,t93020),(4,t93021),(6,t93022)])
theorem t56284_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,8,6,7] [] [] t56284 = true := by
  dsimp only [t56284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93019_ok,t93020_ok,t93021_ok,t93022_ok]
  decide +kernel
def t56283 : CertTree := (.conflictDup 5 7 8 10)
theorem t56283_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,8,0,6,7] [] [] t56283 = true := by
  decide +kernel
def t56282 : CertTree := (.conflictDup 4 6 8 10)
theorem t56282_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,0,0,6,7] [] [] t56282 = true := by
  decide +kernel
def t56281 : CertTree := (.conflictDup 1 4 8 10)
theorem t56281_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,0,0,6,7] [] [] t56281 = true := by
  decide +kernel
def t56280 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t56280_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,0,6,7] [8] [] t56280 = true := by
  decide +kernel
def t56279 : CertTree := (.branch false t93015 [(2,t93016),(4,t93017),(6,t93018)])
theorem t56279_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,7,6,8] [] [] t56279 = true := by
  dsimp only [t56279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93015_ok,t93016_ok,t93017_ok,t93018_ok]
  decide +kernel
def t56278 : CertTree := (.conflictDup 5 7 7 9)
theorem t56278_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,8,7,6,0] [] [] t56278 = true := by
  decide +kernel
def t56277 : CertTree := (.conflictDup 4 6 7 9)
theorem t56277_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,0,7,6,0] [] [] t56277 = true := by
  decide +kernel
def t56276 : CertTree := (.conflictDup 1 4 7 9)
theorem t56276_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,0,7,6,0] [] [] t56276 = true := by
  decide +kernel
def t56275 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t56275_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,7,6,0] [8] [] t56275 = true := by
  decide +kernel
def t56274 : CertTree := (.branch false t93011 [(2,t93012),(4,t93013),(7,t93014)])
theorem t56274_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,7,0,6,8] [] [] t56274 = true := by
  dsimp only [t56274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93011_ok,t93012_ok,t93013_ok,t93014_ok]
  decide +kernel
def t56273 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t56273_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,7,8,6,0] [] [] t56273 = true := by
  decide +kernel
def t56272 : CertTree := (.conflictDup 3 5 5 7)
theorem t56272_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,7,0,6,0] [] [] t56272 = true := by
  decide +kernel
def t56271 : CertTree := (.conflictDup 2 4 5 7)
theorem t56271_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,7,0,6,0] [] [] t56271 = true := by
  decide +kernel
def t56270 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t56270_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,7,0,6,0] [8] [] t56270 = true := by
  decide +kernel
def t56269 : CertTree := (.branch false t93007 [(2,t93008),(6,t93009),(7,t93010)])
theorem t56269_ok : checkTreeNode 11 72 9 [2,1,0,4,7,5,0,0,6,8] [] [] t56269 = true := by
  dsimp only [t56269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93007_ok,t93008_ok,t93009_ok,t93010_ok]
  decide +kernel
def t56268 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730839441c834618830c2)] [])
theorem t56268_ok : checkTreeNode 11 72 9 [2,1,0,4,7,5,0,8,6,0] [] [] t56268 = true := by
  decide +kernel
def t56267 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t56267_ok : checkTreeNode 11 72 9 [2,1,0,4,7,5,8,0,6,0] [] [] t56267 = true := by
  decide +kernel
def t56266 : CertTree := (.conflictDup 2 4 4 6)
theorem t56266_ok : checkTreeNode 11 72 9 [2,1,8,4,7,5,0,0,6,0] [] [] t56266 = true := by
  decide +kernel
def t56265 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t56265_ok : checkTreeNode 11 72 9 [2,1,0,4,7,5,0,0,6,0] [8] [] t56265 = true := by
  decide +kernel
def t56264 : CertTree := (.branch false t93003 [(2,t93004),(4,t93005),(6,t93006)])
theorem t56264_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,6,8,7] [] [] t56264 = true := by
  dsimp only [t56264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93003_ok,t93004_ok,t93005_ok,t93006_ok]
  decide +kernel
def t56263 : CertTree := (.branch false t92999 [(2,t93000),(4,t93001),(8,t93002)])
theorem t56263_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,8,6,0,7] [] [] t56263 = true := by
  dsimp only [t56263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92999_ok,t93000_ok,t93001_ok,t93002_ok]
  decide +kernel
def t56262 : CertTree := (.branch false t92995 [(2,t92996),(6,t92997),(8,t92998)])
theorem t56262_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,0,6,0,7] [] [] t56262 = true := by
  dsimp only [t56262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92995_ok,t92996_ok,t92997_ok,t92998_ok]
  decide +kernel
def t56261 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t56261_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,0,6,0,7] [] [] t56261 = true := by
  decide +kernel
def t56260 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t56260_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,6,0,7] [8] [] t56260 = true := by
  decide +kernel
def t56259 : CertTree := (.branch false t92991 [(2,t92992),(4,t92993),(6,t92994)])
theorem t56259_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,6,7,8] [] [] t56259 = true := by
  dsimp only [t56259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92991_ok,t92992_ok,t92993_ok,t92994_ok]
  decide +kernel
def t56258 : CertTree := (.conflictDup 5 7 7 9)
theorem t56258_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,8,6,7,0] [] [] t56258 = true := by
  decide +kernel
def t56257 : CertTree := (.conflictDup 4 6 7 9)
theorem t56257_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,0,6,7,0] [] [] t56257 = true := by
  decide +kernel
def t56256 : CertTree := (.conflictDup 1 4 7 9)
theorem t56256_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,0,6,7,0] [] [] t56256 = true := by
  decide +kernel
def t56255 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t56255_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,0,6,7,0] [8] [] t56255 = true := by
  decide +kernel
def t56254 : CertTree := (.branch false t92987 [(2,t92988),(4,t92989),(7,t92990)])
theorem t56254_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,6,0,8,7] [] [] t56254 = true := by
  dsimp only [t56254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92987_ok,t92988_ok,t92989_ok,t92990_ok]
  decide +kernel
def t56253 : CertTree := (.branch false t92983 [(2,t92984),(4,t92985),(8,t92986)])
theorem t56253_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,6,8,0,7] [] [] t56253 = true := by
  dsimp only [t56253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92983_ok,t92984_ok,t92985_ok,t92986_ok]
  decide +kernel
def t56252 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56252_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,6,0,0,7] [] [] t56252 = true := by
  decide +kernel
def t56251 : CertTree := (.conflictDup 0 3 5 7)
theorem t56251_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,6,0,0,7] [] [] t56251 = true := by
  decide +kernel
def t56250 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t56250_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,6,0,0,7] [8] [] t56250 = true := by
  decide +kernel
def t56249 : CertTree := (.branch false t92979 [(2,t92980),(4,t92981),(7,t92982)])
theorem t56249_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,6,0,7,8] [] [] t56249 = true := by
  dsimp only [t56249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92979_ok,t92980_ok,t92981_ok,t92982_ok]
  decide +kernel
def t56248 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t56248_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,6,8,7,0] [] [] t56248 = true := by
  decide +kernel
def t56247 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t56247_ok : checkTreeNode 11 72 9 [2,1,0,4,8,5,6,0,7,0] [] [] t56247 = true := by
  decide +kernel
def t56246 : CertTree := (.conflictDup 0 3 5 7)
theorem t56246_ok : checkTreeNode 11 72 9 [2,1,8,4,0,5,6,0,7,0] [] [] t56246 = true := by
  decide +kernel
def t56245 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t56245_ok : checkTreeNode 11 72 9 [2,1,0,4,0,5,6,0,7,0] [8] [] t56245 = true := by
  decide +kernel
def t29009 : CertTree := (.branch false t56300 [(2,t56301),(4,t56302),(6,t56303),(7,t56304)])
theorem t29009_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,0,7,6] [] [] t29009 = true := by
  dsimp only [t29009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56300_ok,t56301_ok,t56302_ok,t56303_ok,t56304_ok]
  decide +kernel
def t29008 : CertTree := (.branch false t56295 [(2,t56296),(4,t56297),(6,t56298),(8,t56299)])
theorem t29008_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,7,0,6] [] [] t29008 = true := by
  dsimp only [t29008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56295_ok,t56296_ok,t56297_ok,t56298_ok,t56299_ok]
  decide +kernel
def t29007 : CertTree := (.branch false t56290 [(2,t56291),(4,t56292),(7,t56293),(8,t56294)])
theorem t29007_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,7,0,0,6] [] [] t29007 = true := by
  dsimp only [t29007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56290_ok,t56291_ok,t56292_ok,t56293_ok,t56294_ok]
  decide +kernel
def t29006 : CertTree := (.branch false t56285 [(2,t56286),(6,t56287),(7,t56288),(8,t56289)])
theorem t29006_ok : checkTreeNode 11 72 8 [2,1,0,4,7,5,0,0,0,6] [] [] t29006 = true := by
  dsimp only [t29006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56285_ok,t56286_ok,t56287_ok,t56288_ok,t56289_ok]
  decide +kernel
def t29005 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t29005_ok : checkTreeNode 11 72 8 [2,1,7,4,0,5,0,0,0,6] [] [] t29005 = true := by
  decide +kernel
def t29004 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t29004_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,0,0,6] [7] [] t29004 = true := by
  decide +kernel
def t29003 : CertTree := (.branch false t56280 [(2,t56281),(4,t56282),(6,t56283),(7,t56284)])
theorem t29003_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,0,6,7] [] [] t29003 = true := by
  dsimp only [t29003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56280_ok,t56281_ok,t56282_ok,t56283_ok,t56284_ok]
  decide +kernel
def t29002 : CertTree := (.branch false t56275 [(2,t56276),(4,t56277),(6,t56278),(9,t56279)])
theorem t29002_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,7,6,0] [] [] t29002 = true := by
  dsimp only [t29002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56275_ok,t56276_ok,t56277_ok,t56278_ok,t56279_ok]
  decide +kernel
def t29001 : CertTree := (.branch false t56270 [(2,t56271),(4,t56272),(7,t56273),(9,t56274)])
theorem t29001_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,7,0,6,0] [] [] t29001 = true := by
  dsimp only [t29001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56270_ok,t56271_ok,t56272_ok,t56273_ok,t56274_ok]
  decide +kernel
def t29000 : CertTree := (.branch false t56265 [(2,t56266),(6,t56267),(7,t56268),(9,t56269)])
theorem t29000_ok : checkTreeNode 11 72 8 [2,1,0,4,7,5,0,0,6,0] [] [] t29000 = true := by
  dsimp only [t29000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56265_ok,t56266_ok,t56267_ok,t56268_ok,t56269_ok]
  decide +kernel
def t28999 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t28999_ok : checkTreeNode 11 72 8 [2,1,7,4,0,5,0,0,6,0] [] [] t28999 = true := by
  decide +kernel
def t28998 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t28998_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,0,6,0] [7] [] t28998 = true := by
  decide +kernel
def t28997 : CertTree := (.branch false t56260 [(2,t56261),(4,t56262),(6,t56263),(8,t56264)])
theorem t28997_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,6,0,7] [] [] t28997 = true := by
  dsimp only [t28997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56260_ok,t56261_ok,t56262_ok,t56263_ok,t56264_ok]
  decide +kernel
def t28996 : CertTree := (.branch false t56255 [(2,t56256),(4,t56257),(6,t56258),(9,t56259)])
theorem t28996_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,6,7,0] [] [] t28996 = true := by
  dsimp only [t28996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56255_ok,t56256_ok,t56257_ok,t56258_ok,t56259_ok]
  decide +kernel
def t28995 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t28995_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,7,6,0,0] [] [] t28995 = true := by
  decide +kernel
def t28994 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839441c834618830c2),(4167,p 0x2a4a52)] [])
theorem t28994_ok : checkTreeNode 11 72 8 [2,1,0,4,7,5,0,6,0,0] [] [] t28994 = true := by
  decide +kernel
def t28993 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t28993_ok : checkTreeNode 11 72 8 [2,1,7,4,0,5,0,6,0,0] [] [] t28993 = true := by
  decide +kernel
def t28992 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t28992_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,0,6,0,0] [7] [] t28992 = true := by
  decide +kernel
def t28991 : CertTree := (.branch false t56250 [(2,t56251),(4,t56252),(7,t56253),(8,t56254)])
theorem t28991_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,6,0,0,7] [] [] t28991 = true := by
  dsimp only [t28991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56250_ok,t56251_ok,t56252_ok,t56253_ok,t56254_ok]
  decide +kernel
def t28990 : CertTree := (.branch false t56245 [(2,t56246),(4,t56247),(7,t56248),(9,t56249)])
theorem t28990_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,6,0,7,0] [] [] t28990 = true := by
  dsimp only [t28990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56245_ok,t56246_ok,t56247_ok,t56248_ok,t56249_ok]
  decide +kernel
def t28989 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t28989_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,6,7,0,0] [] [] t28989 = true := by
  decide +kernel
def t28988 : CertTree := (.conflictDup 3 5 5 7)
theorem t28988_ok : checkTreeNode 11 72 8 [2,1,0,4,7,5,6,0,0,0] [] [] t28988 = true := by
  decide +kernel
def t28987 : CertTree := (.conflictDup 2 4 5 7)
theorem t28987_ok : checkTreeNode 11 72 8 [2,1,7,4,0,5,6,0,0,0] [] [] t28987 = true := by
  decide +kernel
def t28986 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t28986_ok : checkTreeNode 11 72 8 [2,1,0,4,0,5,6,0,0,0] [7] [] t28986 = true := by
  decide +kernel
def t12101 : CertTree := (.branch false t29004 [(2,t29005),(4,t29006),(6,t29007),(7,t29008),(8,t29009)])
theorem t12101_ok : checkTreeNode 11 72 7 [2,1,0,4,0,5,0,0,0,6] [] [] t12101 = true := by
  dsimp only [t12101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29004_ok,t29005_ok,t29006_ok,t29007_ok,t29008_ok,t29009_ok]
  decide +kernel
def t12100 : CertTree := (.branch false t28998 [(2,t28999),(4,t29000),(6,t29001),(7,t29002),(9,t29003)])
theorem t12100_ok : checkTreeNode 11 72 7 [2,1,0,4,0,5,0,0,6,0] [] [] t12100 = true := by
  dsimp only [t12100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28998_ok,t28999_ok,t29000_ok,t29001_ok,t29002_ok,t29003_ok]
  decide +kernel
def t12099 : CertTree := (.branch false t28992 [(2,t28993),(4,t28994),(6,t28995),(8,t28996),(9,t28997)])
theorem t12099_ok : checkTreeNode 11 72 7 [2,1,0,4,0,5,0,6,0,0] [] [] t12099 = true := by
  dsimp only [t12099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28992_ok,t28993_ok,t28994_ok,t28995_ok,t28996_ok,t28997_ok]
  decide +kernel
def t12098 : CertTree := (.branch false t28986 [(2,t28987),(4,t28988),(7,t28989),(8,t28990),(9,t28991)])
theorem t12098_ok : checkTreeNode 11 72 7 [2,1,0,4,0,5,6,0,0,0] [] [] t12098 = true := by
  dsimp only [t12098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28986_ok,t28987_ok,t28988_ok,t28989_ok,t28990_ok,t28991_ok]
  decide +kernel
def t12097 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12097_ok : checkTreeNode 11 72 7 [2,1,0,4,6,5,0,0,0,0] [] [] t12097 = true := by
  decide +kernel
def t12096 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12096_ok : checkTreeNode 11 72 7 [2,1,6,4,0,5,0,0,0,0] [] [] t12096 = true := by
  decide +kernel
def t12095 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12095_ok : checkTreeNode 11 72 7 [2,1,0,4,0,5,0,0,0,0] [6] [] t12095 = true := by
  decide +kernel
def t3805 : CertTree := (.branch false t12095 [(2,t12096),(4,t12097),(6,t12098),(7,t12099),(8,t12100),(9,t12101)])
theorem t3805_ok : checkTreeNode 11 72 6 [2,1,0,4,0,5,0,0,0,0] [] [] t3805 = true := by
  dsimp only [t3805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12095_ok,t12096_ok,t12097_ok,t12098_ok,t12099_ok,t12100_ok,t12101_ok]
  decide +kernel
end Pure11L72
