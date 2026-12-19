import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226729 : CertTree := (.conflictDup 4 7 7 9)
theorem t226729_ok : checkTreeNode 11 72 16 [1,8,13,12,7,4,6,15,2,3] [14] [] t226729 = true := by
  decide +kernel
def t226728 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226728_ok : checkTreeNode 11 72 16 [1,8,13,12,7,4,6,0,2,3] [15,14] [] t226728 = true := by
  decide +kernel
def t226727 : CertTree := (.conflictDup 1 3 7 10)
theorem t226727_ok : checkTreeNode 11 72 16 [1,8,12,13,6,4,7,15,2,3] [14] [] t226727 = true := by
  decide +kernel
def t226726 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226726_ok : checkTreeNode 11 72 16 [1,8,12,13,6,4,7,0,2,3] [15,14] [] t226726 = true := by
  decide +kernel
def t222331 : CertTree := (.conflictDup 3 5 7 10)
theorem t222331_ok : checkTreeNode 11 72 15 [1,8,13,12,7,4,6,14,2,3] [] [] t222331 = true := by
  decide +kernel
def t222330 : CertTree := (.branch false t226728 [(7,t226729)])
theorem t222330_ok : checkTreeNode 11 72 15 [1,8,13,12,7,4,6,0,2,3] [14] [] t222330 = true := by
  dsimp only [t222330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226728_ok,t226729_ok]
  decide +kernel
def t222329 : CertTree := (.conflictDup 0 3 7 9)
theorem t222329_ok : checkTreeNode 11 72 15 [1,8,7,11,13,4,6,14,2,3] [12] [] t222329 = true := by
  decide +kernel
def t222328 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222328_ok : checkTreeNode 11 72 15 [1,8,7,11,13,4,6,0,2,3] [14,12] [] t222328 = true := by
  decide +kernel
def t222327 : CertTree := (.conflictDup 0 3 7 10)
theorem t222327_ok : checkTreeNode 11 72 15 [1,7,11,9,12,4,6,14,2,3] [13] [] t222327 = true := by
  decide +kernel
def t222326 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222326_ok : checkTreeNode 11 72 15 [1,7,11,9,12,4,6,0,2,3] [14,13] [] t222326 = true := by
  decide +kernel
def t222325 : CertTree := (.conflictDup 1 3 7 9)
theorem t222325_ok : checkTreeNode 11 72 15 [1,7,9,13,11,4,6,14,2,3] [12] [] t222325 = true := by
  decide +kernel
def t222324 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222324_ok : checkTreeNode 11 72 15 [1,7,9,13,11,4,6,0,2,3] [14,12] [] t222324 = true := by
  decide +kernel
def t222323 : CertTree := (.conflictDup 3 5 7 10)
theorem t222323_ok : checkTreeNode 11 72 15 [1,8,12,13,6,4,7,14,2,3] [] [] t222323 = true := by
  decide +kernel
def t222322 : CertTree := (.branch false t226726 [(7,t226727)])
theorem t222322_ok : checkTreeNode 11 72 15 [1,8,12,13,6,4,7,0,2,3] [14] [] t222322 = true := by
  dsimp only [t222322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226726_ok,t226727_ok]
  decide +kernel
def t222321 : CertTree := (.conflictDup 1 3 7 10)
theorem t222321_ok : checkTreeNode 11 72 15 [1,8,11,7,6,4,12,14,2,3] [] [] t222321 = true := by
  decide +kernel
def t222320 : CertTree := (.dual 3 [(1,p 0x5210)] [])
theorem t222320_ok : checkTreeNode 11 72 15 [1,8,11,7,6,4,12,0,2,3] [14] [] t222320 = true := by
  decide +kernel
def t222319 : CertTree := (.conflictDup 3 5 7 10)
theorem t222319_ok : checkTreeNode 11 72 15 [1,7,9,13,6,4,11,14,2,3] [12] [] t222319 = true := by
  decide +kernel
def t222318 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222318_ok : checkTreeNode 11 72 15 [1,7,9,13,6,4,11,0,2,3] [14,12] [] t222318 = true := by
  decide +kernel
def t212125 : CertTree := (.conflictDup 3 5 6 8)
theorem t212125_ok : checkTreeNode 11 72 14 [1,8,0,12,7,4,6,13,2,3] [] [] t212125 = true := by
  decide +kernel
def t212124 : CertTree := (.branch false t222330 [(7,t222331)])
theorem t212124_ok : checkTreeNode 11 72 14 [1,8,13,12,7,4,6,0,2,3] [] [] t212124 = true := by
  dsimp only [t212124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222330_ok,t222331_ok]
  decide +kernel
def t212123 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t212123_ok : checkTreeNode 11 72 14 [1,8,0,12,7,4,6,0,2,3] [13] [] t212123 = true := by
  decide +kernel
def t212122 : CertTree := (.conflictDup 0 3 6 9)
theorem t212122_ok : checkTreeNode 11 72 14 [1,8,12,0,7,4,6,13,2,3] [] [] t212122 = true := by
  decide +kernel
def t212121 : CertTree := (.conflictDup 1 3 3 5)
theorem t212121_ok : checkTreeNode 11 72 14 [1,8,12,13,7,4,6,0,2,3] [] [] t212121 = true := by
  decide +kernel
def t212120 : CertTree := (.dual 8 [(1,p 0x2a520e25061a2106),(4,p 0x2108)] [])
theorem t212120_ok : checkTreeNode 11 72 14 [1,8,12,0,7,4,6,0,2,3] [13] [] t212120 = true := by
  decide +kernel
def t212119 : CertTree := (.conflictDup 2 4 7 10)
theorem t212119_ok : checkTreeNode 11 72 14 [1,8,7,11,0,4,6,13,2,3] [12] [] t212119 = true := by
  decide +kernel
def t212118 : CertTree := (.branch false t222328 [(7,t222329)])
theorem t212118_ok : checkTreeNode 11 72 14 [1,8,7,11,13,4,6,0,2,3] [12] [] t212118 = true := by
  dsimp only [t212118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222328_ok,t222329_ok]
  decide +kernel
def t212117 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212117_ok : checkTreeNode 11 72 14 [1,8,7,11,0,4,6,0,2,3] [13,12] [] t212117 = true := by
  decide +kernel
def t212116 : CertTree := (.conflictDup 1 3 7 10)
theorem t212116_ok : checkTreeNode 11 72 14 [1,7,11,9,12,4,6,13,2,3] [] [] t212116 = true := by
  decide +kernel
def t212115 : CertTree := (.branch false t222326 [(7,t222327)])
theorem t212115_ok : checkTreeNode 11 72 14 [1,7,11,9,12,4,6,0,2,3] [13] [] t212115 = true := by
  dsimp only [t212115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222326_ok,t222327_ok]
  decide +kernel
def t212114 : CertTree := (.conflictDup 4 6 7 9)
theorem t212114_ok : checkTreeNode 11 72 14 [1,7,9,0,11,4,6,13,2,3] [12] [] t212114 = true := by
  decide +kernel
def t212113 : CertTree := (.branch false t222324 [(7,t222325)])
theorem t212113_ok : checkTreeNode 11 72 14 [1,7,9,13,11,4,6,0,2,3] [12] [] t212113 = true := by
  dsimp only [t212113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222324_ok,t222325_ok]
  decide +kernel
def t212112 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t212112_ok : checkTreeNode 11 72 14 [1,7,9,0,11,4,6,0,2,3] [13,12] [] t212112 = true := by
  decide +kernel
def t212111 : CertTree := (.conflictDup 2 5 6 10)
theorem t212111_ok : checkTreeNode 11 72 14 [1,0,11,8,6,4,13,7,2,3] [] [] t212111 = true := by
  decide +kernel
def t212110 : CertTree := (.conflictDup 0 2 3 5)
theorem t212110_ok : checkTreeNode 11 72 14 [1,13,11,8,6,4,0,7,2,3] [] [] t212110 = true := by
  decide +kernel
def t212109 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t212109_ok : checkTreeNode 11 72 14 [1,0,11,8,6,4,0,7,2,3] [13] [] t212109 = true := by
  decide +kernel
def t212108 : CertTree := (.conflictDup 2 5 6 10)
theorem t212108_ok : checkTreeNode 11 72 14 [1,0,8,11,6,4,13,7,2,3] [] [] t212108 = true := by
  decide +kernel
def t212107 : CertTree := (.conflictDup 1 3 3 6)
theorem t212107_ok : checkTreeNode 11 72 14 [1,13,8,11,6,4,0,7,2,3] [] [] t212107 = true := by
  decide +kernel
def t212106 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t212106_ok : checkTreeNode 11 72 14 [1,0,8,11,6,4,0,7,2,3] [13] [] t212106 = true := by
  decide +kernel
def t212105 : CertTree := (.conflictDup 3 5 7 10)
theorem t212105_ok : checkTreeNode 11 72 14 [1,8,0,12,6,4,7,13,2,3] [] [] t212105 = true := by
  decide +kernel
def t212104 : CertTree := (.conflictDup 0 3 3 6)
theorem t212104_ok : checkTreeNode 11 72 14 [1,8,13,12,6,4,7,0,2,3] [] [] t212104 = true := by
  decide +kernel
def t212103 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t212103_ok : checkTreeNode 11 72 14 [1,8,0,12,6,4,7,0,2,3] [13] [] t212103 = true := by
  decide +kernel
def t212102 : CertTree := (.conflictDup 1 3 6 8)
theorem t212102_ok : checkTreeNode 11 72 14 [1,8,12,0,6,4,7,13,2,3] [] [] t212102 = true := by
  decide +kernel
def t212101 : CertTree := (.branch false t222322 [(7,t222323)])
theorem t212101_ok : checkTreeNode 11 72 14 [1,8,12,13,6,4,7,0,2,3] [] [] t212101 = true := by
  dsimp only [t212101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222322_ok,t222323_ok]
  decide +kernel
def t212100 : CertTree := (.dual 8 [(1,p 0x2a520e25061a2106),(4,p 0x2108)] [])
theorem t212100_ok : checkTreeNode 11 72 14 [1,8,12,0,6,4,7,0,2,3] [13] [] t212100 = true := by
  decide +kernel
def t212099 : CertTree := (.branch false t222320 [(7,t222321)])
theorem t212099_ok : checkTreeNode 11 72 14 [1,8,11,7,6,4,12,0,2,3] [] [] t212099 = true := by
  dsimp only [t212099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222320_ok,t222321_ok]
  decide +kernel
def t212098 : CertTree := (.conflictDup 5 7 7 9)
theorem t212098_ok : checkTreeNode 11 72 14 [1,7,9,0,6,4,11,13,2,3] [12] [] t212098 = true := by
  decide +kernel
def t212097 : CertTree := (.branch false t222318 [(7,t222319)])
theorem t212097_ok : checkTreeNode 11 72 14 [1,7,9,13,6,4,11,0,2,3] [12] [] t212097 = true := by
  dsimp only [t212097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222318_ok,t222319_ok]
  decide +kernel
def t212096 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t212096_ok : checkTreeNode 11 72 14 [1,7,9,0,6,4,11,0,2,3] [13,12] [] t212096 = true := by
  decide +kernel
def t191910 : CertTree := (.conflictDup 4 7 7 10)
theorem t191910_ok : checkTreeNode 11 72 13 [1,8,0,0,7,4,6,12,2,3] [] [] t191910 = true := by
  decide +kernel
def t191909 : CertTree := (.branch false t212123 [(2,t212124),(7,t212125)])
theorem t191909_ok : checkTreeNode 11 72 13 [1,8,0,12,7,4,6,0,2,3] [] [] t191909 = true := by
  dsimp only [t191909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212123_ok,t212124_ok,t212125_ok]
  decide +kernel
def t191908 : CertTree := (.branch false t212120 [(3,t212121),(7,t212122)])
theorem t191908_ok : checkTreeNode 11 72 13 [1,8,12,0,7,4,6,0,2,3] [] [] t191908 = true := by
  dsimp only [t191908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212120_ok,t212121_ok,t212122_ok]
  decide +kernel
def t191907 : CertTree := (.dual 2 [(1,p 0x25081218c6)] [])
theorem t191907_ok : checkTreeNode 11 72 13 [1,8,0,0,7,4,6,0,2,3] [12] [] t191907 = true := by
  decide +kernel
def t191906 : CertTree := (.conflictDup 4 6 7 10)
theorem t191906_ok : checkTreeNode 11 72 13 [1,8,0,7,12,4,6,11,2,3] [] [] t191906 = true := by
  decide +kernel
def t191905 : CertTree := (.conflictDup 2 4 6 9)
theorem t191905_ok : checkTreeNode 11 72 13 [1,8,12,7,0,4,6,11,2,3] [] [] t191905 = true := by
  decide +kernel
def t191904 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191904_ok : checkTreeNode 11 72 13 [1,8,0,7,0,4,6,11,2,3] [12] [] t191904 = true := by
  decide +kernel
def t191903 : CertTree := (.conflictDup 3 5 6 8)
theorem t191903_ok : checkTreeNode 11 72 13 [1,8,0,7,11,4,6,12,2,3] [] [] t191903 = true := by
  decide +kernel
def t191902 : CertTree := (.conflictDup 0 3 4 7)
theorem t191902_ok : checkTreeNode 11 72 13 [1,8,12,7,11,4,6,0,2,3] [] [] t191902 = true := by
  decide +kernel
def t191901 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t191901_ok : checkTreeNode 11 72 13 [1,8,0,7,11,4,6,0,2,3] [12] [] t191901 = true := by
  decide +kernel
def t191900 : CertTree := (.conflictDup 0 3 6 9)
theorem t191900_ok : checkTreeNode 11 72 13 [1,8,11,7,0,4,6,12,2,3] [] [] t191900 = true := by
  decide +kernel
def t191899 : CertTree := (.conflictDup 1 3 3 5)
theorem t191899_ok : checkTreeNode 11 72 13 [1,8,11,7,12,4,6,0,2,3] [] [] t191899 = true := by
  decide +kernel
def t191898 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t191898_ok : checkTreeNode 11 72 13 [1,8,11,7,0,4,6,0,2,3] [12] [] t191898 = true := by
  decide +kernel
def t191897 : CertTree := (.conflictDup 2 4 6 8)
theorem t191897_ok : checkTreeNode 11 72 13 [1,8,7,11,0,4,6,12,2,3] [] [] t191897 = true := by
  decide +kernel
def t191896 : CertTree := (.conflictDup 0 3 4 6)
theorem t191896_ok : checkTreeNode 11 72 13 [1,8,7,11,12,4,6,0,2,3] [] [] t191896 = true := by
  decide +kernel
def t191895 : CertTree := (.branch false t212117 [(4,t212118),(7,t212119)])
theorem t191895_ok : checkTreeNode 11 72 13 [1,8,7,11,0,4,6,0,2,3] [12] [] t191895 = true := by
  dsimp only [t191895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212117_ok,t212118_ok,t212119_ok]
  decide +kernel
def t191894 : CertTree := (.conflictDup 3 5 6 9)
theorem t191894_ok : checkTreeNode 11 72 13 [1,7,0,11,9,4,6,12,2,3] [] [] t191894 = true := by
  decide +kernel
def t191893 : CertTree := (.conflictDup 1 3 4 7)
theorem t191893_ok : checkTreeNode 11 72 13 [1,7,12,11,9,4,6,0,2,3] [] [] t191893 = true := by
  decide +kernel
def t191892 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t191892_ok : checkTreeNode 11 72 13 [1,7,0,11,9,4,6,0,2,3] [12] [] t191892 = true := by
  decide +kernel
def t191891 : CertTree := (.conflictDup 4 6 7 10)
theorem t191891_ok : checkTreeNode 11 72 13 [1,7,0,9,12,4,6,11,2,3] [] [] t191891 = true := by
  decide +kernel
def t191890 : CertTree := (.conflictDup 1 3 6 9)
theorem t191890_ok : checkTreeNode 11 72 13 [1,7,12,9,0,4,6,11,2,3] [] [] t191890 = true := by
  decide +kernel
def t191889 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191889_ok : checkTreeNode 11 72 13 [1,7,0,9,0,4,6,11,2,3] [12] [] t191889 = true := by
  decide +kernel
def t191888 : CertTree := (.conflictDup 3 5 6 9)
theorem t191888_ok : checkTreeNode 11 72 13 [1,7,0,9,11,4,6,12,2,3] [] [] t191888 = true := by
  decide +kernel
def t191887 : CertTree := (.conflictDup 2 4 4 7)
theorem t191887_ok : checkTreeNode 11 72 13 [1,7,12,9,11,4,6,0,2,3] [] [] t191887 = true := by
  decide +kernel
def t191886 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t191886_ok : checkTreeNode 11 72 13 [1,7,0,9,11,4,6,0,2,3] [12] [] t191886 = true := by
  decide +kernel
def t191885 : CertTree := (.conflictDup 2 4 6 9)
theorem t191885_ok : checkTreeNode 11 72 13 [1,7,11,9,0,4,6,12,2,3] [] [] t191885 = true := by
  decide +kernel
def t191884 : CertTree := (.branch false t212115 [(7,t212116)])
theorem t191884_ok : checkTreeNode 11 72 13 [1,7,11,9,12,4,6,0,2,3] [] [] t191884 = true := by
  dsimp only [t191884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212115_ok,t212116_ok]
  decide +kernel
def t191883 : CertTree := (.dual 9 [(1,p 0x2a520e29061e3148)] [])
theorem t191883_ok : checkTreeNode 11 72 13 [1,7,11,9,0,4,6,0,2,3] [12] [] t191883 = true := by
  decide +kernel
def t191882 : CertTree := (.conflictDup 0 3 7 10)
theorem t191882_ok : checkTreeNode 11 72 13 [1,7,9,0,11,4,6,12,2,3] [] [] t191882 = true := by
  decide +kernel
def t191881 : CertTree := (.conflictDup 2 4 4 7)
theorem t191881_ok : checkTreeNode 11 72 13 [1,7,9,12,11,4,6,0,2,3] [] [] t191881 = true := by
  decide +kernel
def t191880 : CertTree := (.branch false t212112 [(3,t212113),(7,t212114)])
theorem t191880_ok : checkTreeNode 11 72 13 [1,7,9,0,11,4,6,0,2,3] [12] [] t191880 = true := by
  dsimp only [t191880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212112_ok,t212113_ok,t212114_ok]
  decide +kernel
def t191879 : CertTree := (.conflictDup 0 3 7 10)
theorem t191879_ok : checkTreeNode 11 72 13 [1,7,9,11,0,4,6,12,2,3] [] [] t191879 = true := by
  decide +kernel
def t191878 : CertTree := (.conflictDup 1 3 4 6)
theorem t191878_ok : checkTreeNode 11 72 13 [1,7,9,11,12,4,6,0,2,3] [] [] t191878 = true := by
  decide +kernel
def t191877 : CertTree := (.dual 9 [(1,p 0x2a520e29061e3148)] [])
theorem t191877_ok : checkTreeNode 11 72 13 [1,7,9,11,0,4,6,0,2,3] [12] [] t191877 = true := by
  decide +kernel
def t191876 : CertTree := (.branch false t212109 [(1,t212110),(6,t212111)])
theorem t191876_ok : checkTreeNode 11 72 13 [1,0,11,8,6,4,0,7,2,3] [] [] t191876 = true := by
  dsimp only [t191876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212109_ok,t212110_ok,t212111_ok]
  decide +kernel
def t191875 : CertTree := (.branch false t212106 [(1,t212107),(6,t212108)])
theorem t191875_ok : checkTreeNode 11 72 13 [1,0,8,11,6,4,0,7,2,3] [] [] t191875 = true := by
  dsimp only [t191875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212106_ok,t212107_ok,t212108_ok]
  decide +kernel
def t191874 : CertTree := (.conflictDup 4 7 7 10)
theorem t191874_ok : checkTreeNode 11 72 13 [1,8,0,0,6,4,7,12,2,3] [] [] t191874 = true := by
  decide +kernel
def t191873 : CertTree := (.branch false t212103 [(2,t212104),(7,t212105)])
theorem t191873_ok : checkTreeNode 11 72 13 [1,8,0,12,6,4,7,0,2,3] [] [] t191873 = true := by
  dsimp only [t191873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212103_ok,t212104_ok,t212105_ok]
  decide +kernel
def t191872 : CertTree := (.branch false t212100 [(3,t212101),(7,t212102)])
theorem t191872_ok : checkTreeNode 11 72 13 [1,8,12,0,6,4,7,0,2,3] [] [] t191872 = true := by
  dsimp only [t191872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212100_ok,t212101_ok,t212102_ok]
  decide +kernel
def t191871 : CertTree := (.dual 2 [(1,p 0x25081218c6)] [])
theorem t191871_ok : checkTreeNode 11 72 13 [1,8,0,0,6,4,7,0,2,3] [12] [] t191871 = true := by
  decide +kernel
def t191870 : CertTree := (.conflictDup 2 5 6 8)
theorem t191870_ok : checkTreeNode 11 72 13 [1,0,8,7,6,4,12,9,2,3] [] [] t191870 = true := by
  decide +kernel
def t191869 : CertTree := (.conflictDup 0 2 3 5)
theorem t191869_ok : checkTreeNode 11 72 13 [1,12,8,7,6,4,0,9,2,3] [] [] t191869 = true := by
  decide +kernel
def t191868 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191868_ok : checkTreeNode 11 72 13 [1,0,8,7,6,4,0,9,2,3] [12] [] t191868 = true := by
  decide +kernel
def t191867 : CertTree := (.conflictDup 3 6 7 10)
theorem t191867_ok : checkTreeNode 11 72 13 [1,8,0,7,6,4,11,12,2,3] [] [] t191867 = true := by
  decide +kernel
def t191866 : CertTree := (.conflictDup 0 3 4 7)
theorem t191866_ok : checkTreeNode 11 72 13 [1,8,12,7,6,4,11,0,2,3] [] [] t191866 = true := by
  decide +kernel
def t191865 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t191865_ok : checkTreeNode 11 72 13 [1,8,0,7,6,4,11,0,2,3] [12] [] t191865 = true := by
  decide +kernel
def t191864 : CertTree := (.conflictDup 3 6 7 10)
theorem t191864_ok : checkTreeNode 11 72 13 [1,8,11,7,6,4,0,12,2,3] [] [] t191864 = true := by
  decide +kernel
def t191863 : CertTree := (.advance 3 5 t212099)
theorem t191863_ok : checkTreeNode 11 72 13 [1,8,11,7,6,4,12,0,2,3] [] [] t191863 = true := by
  dsimp only [t191863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212099_ok]
  decide +kernel
def t191862 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t191862_ok : checkTreeNode 11 72 13 [1,8,11,7,6,4,0,0,2,3] [12] [] t191862 = true := by
  decide +kernel
def t191861 : CertTree := (.conflictDup 3 5 7 10)
theorem t191861_ok : checkTreeNode 11 72 13 [1,8,7,11,6,4,0,12,2,3] [] [] t191861 = true := by
  decide +kernel
def t191860 : CertTree := (.conflictDup 0 3 5 7)
theorem t191860_ok : checkTreeNode 11 72 13 [1,8,7,11,6,4,12,0,2,3] [] [] t191860 = true := by
  decide +kernel
def t191859 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t191859_ok : checkTreeNode 11 72 13 [1,8,7,11,6,4,0,0,2,3] [12] [] t191859 = true := by
  decide +kernel
def t191858 : CertTree := (.conflictDup 3 5 7 10)
theorem t191858_ok : checkTreeNode 11 72 13 [1,7,0,11,6,4,9,12,2,3] [] [] t191858 = true := by
  decide +kernel
def t191857 : CertTree := (.conflictDup 1 3 4 7)
theorem t191857_ok : checkTreeNode 11 72 13 [1,7,12,11,6,4,9,0,2,3] [] [] t191857 = true := by
  decide +kernel
def t191856 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t191856_ok : checkTreeNode 11 72 13 [1,7,0,11,6,4,9,0,2,3] [12] [] t191856 = true := by
  decide +kernel
def t191855 : CertTree := (.conflictDup 5 7 7 10)
theorem t191855_ok : checkTreeNode 11 72 13 [1,7,0,9,6,4,12,11,2,3] [] [] t191855 = true := by
  decide +kernel
def t191854 : CertTree := (.conflictDup 1 3 3 6)
theorem t191854_ok : checkTreeNode 11 72 13 [1,7,12,9,6,4,0,11,2,3] [] [] t191854 = true := by
  decide +kernel
def t191853 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t191853_ok : checkTreeNode 11 72 13 [1,7,0,9,6,4,0,11,2,3] [12] [] t191853 = true := by
  decide +kernel
def t191852 : CertTree := (.conflictDup 0 3 7 10)
theorem t191852_ok : checkTreeNode 11 72 13 [1,7,9,0,6,4,11,12,2,3] [] [] t191852 = true := by
  decide +kernel
def t191851 : CertTree := (.conflictDup 2 4 4 7)
theorem t191851_ok : checkTreeNode 11 72 13 [1,7,9,12,6,4,11,0,2,3] [] [] t191851 = true := by
  decide +kernel
def t191850 : CertTree := (.branch false t212096 [(3,t212097),(7,t212098)])
theorem t191850_ok : checkTreeNode 11 72 13 [1,7,9,0,6,4,11,0,2,3] [12] [] t191850 = true := by
  dsimp only [t191850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212096_ok,t212097_ok,t212098_ok]
  decide +kernel
def t162539 : CertTree := (.branch false t191907 [(2,t191908),(3,t191909),(7,t191910)])
theorem t162539_ok : checkTreeNode 11 72 12 [1,8,0,0,7,4,6,0,2,3] [] [] t162539 = true := by
  dsimp only [t162539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191907_ok,t191908_ok,t191909_ok,t191910_ok]
  decide +kernel
def t162538 : CertTree := (.conflictDup 2 4 7 10)
theorem t162538_ok : checkTreeNode 11 72 12 [1,0,9,7,8,4,6,11,2,3] [] [] t162538 = true := by
  decide +kernel
def t162537 : CertTree := (.conflictDup 0 2 4 6)
theorem t162537_ok : checkTreeNode 11 72 12 [1,11,9,7,8,4,6,0,2,3] [] [] t162537 = true := by
  decide +kernel
def t162536 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162536_ok : checkTreeNode 11 72 12 [1,0,9,7,8,4,6,0,2,3] [11] [] t162536 = true := by
  decide +kernel
def t162535 : CertTree := (.conflictDup 3 5 7 10)
theorem t162535_ok : checkTreeNode 11 72 12 [1,0,8,7,9,4,6,11,2,3] [] [] t162535 = true := by
  decide +kernel
def t162534 : CertTree := (.conflictDup 1 3 4 7)
theorem t162534_ok : checkTreeNode 11 72 12 [1,11,8,7,9,4,6,0,2,3] [] [] t162534 = true := by
  decide +kernel
def t162533 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162533_ok : checkTreeNode 11 72 12 [1,0,8,7,9,4,6,0,2,3] [11] [] t162533 = true := by
  decide +kernel
def t162532 : CertTree := (.branch false t191904 [(2,t191905),(4,t191906)])
theorem t162532_ok : checkTreeNode 11 72 12 [1,8,0,7,0,4,6,11,2,3] [] [] t162532 = true := by
  dsimp only [t162532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191904_ok,t191905_ok,t191906_ok]
  decide +kernel
def t162531 : CertTree := (.branch false t191901 [(2,t191902),(7,t191903)])
theorem t162531_ok : checkTreeNode 11 72 12 [1,8,0,7,11,4,6,0,2,3] [] [] t162531 = true := by
  dsimp only [t162531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191901_ok,t191902_ok,t191903_ok]
  decide +kernel
def t162530 : CertTree := (.branch false t191898 [(4,t191899),(7,t191900)])
theorem t162530_ok : checkTreeNode 11 72 12 [1,8,11,7,0,4,6,0,2,3] [] [] t162530 = true := by
  dsimp only [t162530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191898_ok,t191899_ok,t191900_ok]
  decide +kernel
def t162529 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t162529_ok : checkTreeNode 11 72 12 [1,8,0,7,0,4,6,0,2,3] [11] [] t162529 = true := by
  decide +kernel
def t162528 : CertTree := (.conflictDup 2 4 7 10)
theorem t162528_ok : checkTreeNode 11 72 12 [1,0,7,9,8,4,6,11,2,3] [] [] t162528 = true := by
  decide +kernel
def t162527 : CertTree := (.conflictDup 1 3 4 7)
theorem t162527_ok : checkTreeNode 11 72 12 [1,11,7,9,8,4,6,0,2,3] [] [] t162527 = true := by
  decide +kernel
def t162526 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162526_ok : checkTreeNode 11 72 12 [1,0,7,9,8,4,6,0,2,3] [11] [] t162526 = true := by
  decide +kernel
def t162525 : CertTree := (.conflictDup 4 6 7 9)
theorem t162525_ok : checkTreeNode 11 72 12 [1,0,7,8,9,4,6,11,2,3] [] [] t162525 = true := by
  decide +kernel
def t162524 : CertTree := (.conflictDup 0 3 4 7)
theorem t162524_ok : checkTreeNode 11 72 12 [1,11,7,8,9,4,6,0,2,3] [] [] t162524 = true := by
  decide +kernel
def t162523 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162523_ok : checkTreeNode 11 72 12 [1,0,7,8,9,4,6,0,2,3] [11] [] t162523 = true := by
  decide +kernel
def t162522 : CertTree := (.conflictDup 0 3 7 10)
theorem t162522_ok : checkTreeNode 11 72 12 [1,8,7,0,0,4,6,11,2,3] [] [] t162522 = true := by
  decide +kernel
def t162521 : CertTree := (.conflictDup 1 3 4 6)
theorem t162521_ok : checkTreeNode 11 72 12 [1,8,7,0,11,4,6,0,2,3] [] [] t162521 = true := by
  decide +kernel
def t162520 : CertTree := (.branch false t191895 [(4,t191896),(7,t191897)])
theorem t162520_ok : checkTreeNode 11 72 12 [1,8,7,11,0,4,6,0,2,3] [] [] t162520 = true := by
  dsimp only [t162520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191895_ok,t191896_ok,t191897_ok]
  decide +kernel
def t162519 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t162519_ok : checkTreeNode 11 72 12 [1,8,7,0,0,4,6,0,2,3] [11] [] t162519 = true := by
  decide +kernel
def t162518 : CertTree := (.conflictDup 4 6 7 9)
theorem t162518_ok : checkTreeNode 11 72 12 [1,7,0,0,9,4,6,11,2,3] [] [] t162518 = true := by
  decide +kernel
def t162517 : CertTree := (.branch false t191892 [(2,t191893),(7,t191894)])
theorem t162517_ok : checkTreeNode 11 72 12 [1,7,0,11,9,4,6,0,2,3] [] [] t162517 = true := by
  dsimp only [t162517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191892_ok,t191893_ok,t191894_ok]
  decide +kernel
def t162516 : CertTree := (.conflictDup 0 3 4 7)
theorem t162516_ok : checkTreeNode 11 72 12 [1,7,11,0,9,4,6,0,2,3] [] [] t162516 = true := by
  decide +kernel
def t162515 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t162515_ok : checkTreeNode 11 72 12 [1,7,0,0,9,4,6,0,2,3] [11] [] t162515 = true := by
  decide +kernel
def t162514 : CertTree := (.branch false t191889 [(2,t191890),(4,t191891)])
theorem t162514_ok : checkTreeNode 11 72 12 [1,7,0,9,0,4,6,11,2,3] [] [] t162514 = true := by
  dsimp only [t162514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191889_ok,t191890_ok,t191891_ok]
  decide +kernel
def t162513 : CertTree := (.branch false t191886 [(2,t191887),(7,t191888)])
theorem t162513_ok : checkTreeNode 11 72 12 [1,7,0,9,11,4,6,0,2,3] [] [] t162513 = true := by
  dsimp only [t162513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191886_ok,t191887_ok,t191888_ok]
  decide +kernel
def t162512 : CertTree := (.branch false t191883 [(4,t191884),(7,t191885)])
theorem t162512_ok : checkTreeNode 11 72 12 [1,7,11,9,0,4,6,0,2,3] [] [] t162512 = true := by
  dsimp only [t162512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191883_ok,t191884_ok,t191885_ok]
  decide +kernel
def t162511 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t162511_ok : checkTreeNode 11 72 12 [1,7,0,9,0,4,6,0,2,3] [11] [] t162511 = true := by
  decide +kernel
def t162510 : CertTree := (.conflictDup 1 3 7 10)
theorem t162510_ok : checkTreeNode 11 72 12 [1,7,9,0,0,4,6,11,2,3] [] [] t162510 = true := by
  decide +kernel
def t162509 : CertTree := (.branch false t191880 [(3,t191881),(7,t191882)])
theorem t162509_ok : checkTreeNode 11 72 12 [1,7,9,0,11,4,6,0,2,3] [] [] t162509 = true := by
  dsimp only [t162509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191880_ok,t191881_ok,t191882_ok]
  decide +kernel
def t162508 : CertTree := (.branch false t191877 [(4,t191878),(7,t191879)])
theorem t162508_ok : checkTreeNode 11 72 12 [1,7,9,11,0,4,6,0,2,3] [] [] t162508 = true := by
  dsimp only [t162508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191877_ok,t191878_ok,t191879_ok]
  decide +kernel
def t162507 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t162507_ok : checkTreeNode 11 72 12 [1,7,9,0,0,4,6,0,2,3] [11] [] t162507 = true := by
  decide +kernel
def t162506 : CertTree := (.conflictDup 3 6 6 8)
theorem t162506_ok : checkTreeNode 11 72 12 [1,0,0,8,6,4,11,7,2,3] [] [] t162506 = true := by
  decide +kernel
def t162505 : CertTree := (.advance 7 10 t191876)
theorem t162505_ok : checkTreeNode 11 72 12 [1,0,11,8,6,4,0,7,2,3] [] [] t162505 = true := by
  dsimp only [t162505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191876_ok]
  decide +kernel
def t162504 : CertTree := (.conflictDup 0 2 7 10)
theorem t162504_ok : checkTreeNode 11 72 12 [1,11,0,8,6,4,0,7,2,3] [] [] t162504 = true := by
  decide +kernel
def t162503 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t162503_ok : checkTreeNode 11 72 12 [1,0,0,8,6,4,0,7,2,3] [11] [] t162503 = true := by
  decide +kernel
def t162502 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(1666,p 0x10840a1082)] [])
theorem t162502_ok : checkTreeNode 11 72 12 [1,0,8,0,6,4,11,7,2,3] [] [] t162502 = true := by
  decide +kernel
def t162501 : CertTree := (.advance 7 10 t191875)
theorem t162501_ok : checkTreeNode 11 72 12 [1,0,8,11,6,4,0,7,2,3] [] [] t162501 = true := by
  dsimp only [t162501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191875_ok]
  decide +kernel
def t162500 : CertTree := (.conflictDup 0 2 7 10)
theorem t162500_ok : checkTreeNode 11 72 12 [1,11,8,0,6,4,0,7,2,3] [] [] t162500 = true := by
  decide +kernel
def t162499 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t162499_ok : checkTreeNode 11 72 12 [1,0,8,0,6,4,0,7,2,3] [11] [] t162499 = true := by
  decide +kernel
def t162498 : CertTree := (.branch false t191871 [(2,t191872),(3,t191873),(7,t191874)])
theorem t162498_ok : checkTreeNode 11 72 12 [1,8,0,0,6,4,7,0,2,3] [] [] t162498 = true := by
  dsimp only [t162498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191871_ok,t191872_ok,t191873_ok,t191874_ok]
  decide +kernel
def t162497 : CertTree := (.conflictDup 2 4 7 10)
theorem t162497_ok : checkTreeNode 11 72 12 [1,0,9,7,6,4,8,11,2,3] [] [] t162497 = true := by
  decide +kernel
def t162496 : CertTree := (.conflictDup 0 2 5 7)
theorem t162496_ok : checkTreeNode 11 72 12 [1,11,9,7,6,4,8,0,2,3] [] [] t162496 = true := by
  decide +kernel
def t162495 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162495_ok : checkTreeNode 11 72 12 [1,0,9,7,6,4,8,0,2,3] [11] [] t162495 = true := by
  decide +kernel
def t162494 : CertTree := (.branch false t191868 [(1,t191869),(6,t191870)])
theorem t162494_ok : checkTreeNode 11 72 12 [1,0,8,7,6,4,0,9,2,3] [] [] t162494 = true := by
  dsimp only [t162494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191868_ok,t191869_ok,t191870_ok]
  decide +kernel
def t162493 : CertTree := (.conflictDup 3 5 7 9)
theorem t162493_ok : checkTreeNode 11 72 12 [1,8,0,7,6,4,0,11,2,3] [] [] t162493 = true := by
  decide +kernel
def t162492 : CertTree := (.branch false t191865 [(2,t191866),(7,t191867)])
theorem t162492_ok : checkTreeNode 11 72 12 [1,8,0,7,6,4,11,0,2,3] [] [] t162492 = true := by
  dsimp only [t162492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191865_ok,t191866_ok,t191867_ok]
  decide +kernel
def t162491 : CertTree := (.branch false t191862 [(6,t191863),(7,t191864)])
theorem t162491_ok : checkTreeNode 11 72 12 [1,8,11,7,6,4,0,0,2,3] [] [] t162491 = true := by
  dsimp only [t162491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191862_ok,t191863_ok,t191864_ok]
  decide +kernel
def t162490 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x133c739818c6)] [])
theorem t162490_ok : checkTreeNode 11 72 12 [1,8,0,7,6,4,0,0,2,3] [11] [] t162490 = true := by
  decide +kernel
def t162489 : CertTree := (.conflictDup 2 4 7 10)
theorem t162489_ok : checkTreeNode 11 72 12 [1,0,7,9,6,4,8,11,2,3] [] [] t162489 = true := by
  decide +kernel
def t162488 : CertTree := (.conflictDup 0 2 5 7)
theorem t162488_ok : checkTreeNode 11 72 12 [1,11,7,9,6,4,8,0,2,3] [] [] t162488 = true := by
  decide +kernel
def t162487 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162487_ok : checkTreeNode 11 72 12 [1,0,7,9,6,4,8,0,2,3] [11] [] t162487 = true := by
  decide +kernel
def t162486 : CertTree := (.conflictDup 5 7 7 9)
theorem t162486_ok : checkTreeNode 11 72 12 [1,0,7,8,6,4,9,11,2,3] [] [] t162486 = true := by
  decide +kernel
def t162485 : CertTree := (.conflictDup 0 3 4 7)
theorem t162485_ok : checkTreeNode 11 72 12 [1,11,7,8,6,4,9,0,2,3] [] [] t162485 = true := by
  decide +kernel
def t162484 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162484_ok : checkTreeNode 11 72 12 [1,0,7,8,6,4,9,0,2,3] [11] [] t162484 = true := by
  decide +kernel
def t162483 : CertTree := (.conflictDup 0 3 7 10)
theorem t162483_ok : checkTreeNode 11 72 12 [1,8,7,0,6,4,0,11,2,3] [] [] t162483 = true := by
  decide +kernel
def t162482 : CertTree := (.conflictDup 1 3 5 7)
theorem t162482_ok : checkTreeNode 11 72 12 [1,8,7,0,6,4,11,0,2,3] [] [] t162482 = true := by
  decide +kernel
def t162481 : CertTree := (.branch false t191859 [(6,t191860),(7,t191861)])
theorem t162481_ok : checkTreeNode 11 72 12 [1,8,7,11,6,4,0,0,2,3] [] [] t162481 = true := by
  dsimp only [t162481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191859_ok,t191860_ok,t191861_ok]
  decide +kernel
def t162480 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t162480_ok : checkTreeNode 11 72 12 [1,8,7,0,6,4,0,0,2,3] [11] [] t162480 = true := by
  decide +kernel
def t162479 : CertTree := (.conflictDup 5 7 7 9)
theorem t162479_ok : checkTreeNode 11 72 12 [1,7,0,0,6,4,9,11,2,3] [] [] t162479 = true := by
  decide +kernel
def t162478 : CertTree := (.branch false t191856 [(2,t191857),(7,t191858)])
theorem t162478_ok : checkTreeNode 11 72 12 [1,7,0,11,6,4,9,0,2,3] [] [] t162478 = true := by
  dsimp only [t162478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191856_ok,t191857_ok,t191858_ok]
  decide +kernel
def t162477 : CertTree := (.conflictDup 0 3 4 7)
theorem t162477_ok : checkTreeNode 11 72 12 [1,7,11,0,6,4,9,0,2,3] [] [] t162477 = true := by
  decide +kernel
def t162476 : CertTree := (.dual 5 [(1,p 0x14840b1c318818c2),(1,p 0x25081618c6),(1,p 0x1218c6)] [])
theorem t162476_ok : checkTreeNode 11 72 12 [1,7,0,0,6,4,9,0,2,3] [11] [] t162476 = true := by
  decide +kernel
def t162475 : CertTree := (.branch false t191853 [(2,t191854),(6,t191855)])
theorem t162475_ok : checkTreeNode 11 72 12 [1,7,0,9,6,4,0,11,2,3] [] [] t162475 = true := by
  dsimp only [t162475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191853_ok,t191854_ok,t191855_ok]
  decide +kernel
def t162474 : CertTree := (.conflictDup 3 5 5 7)
theorem t162474_ok : checkTreeNode 11 72 12 [1,7,0,9,6,4,11,0,2,3] [] [] t162474 = true := by
  decide +kernel
def t162473 : CertTree := (.conflictDup 0 3 3 6)
theorem t162473_ok : checkTreeNode 11 72 12 [1,7,11,9,6,4,0,0,2,3] [] [] t162473 = true := by
  decide +kernel
def t162472 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x133c739818c6)] [])
theorem t162472_ok : checkTreeNode 11 72 12 [1,7,0,9,6,4,0,0,2,3] [11] [] t162472 = true := by
  decide +kernel
def t162471 : CertTree := (.conflictDup 1 3 7 10)
theorem t162471_ok : checkTreeNode 11 72 12 [1,7,9,0,6,4,0,11,2,3] [] [] t162471 = true := by
  decide +kernel
def t162470 : CertTree := (.branch false t191850 [(3,t191851),(7,t191852)])
theorem t162470_ok : checkTreeNode 11 72 12 [1,7,9,0,6,4,11,0,2,3] [] [] t162470 = true := by
  dsimp only [t162470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191850_ok,t191851_ok,t191852_ok]
  decide +kernel
def t162469 : CertTree := (.conflictDup 0 3 3 5)
theorem t162469_ok : checkTreeNode 11 72 12 [1,7,9,11,6,4,0,0,2,3] [] [] t162469 = true := by
  decide +kernel
def t162468 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t162468_ok : checkTreeNode 11 72 12 [1,7,9,0,6,4,0,0,2,3] [11] [] t162468 = true := by
  decide +kernel
def t126098 : CertTree := (.advance 4 6 t162539)
theorem t126098_ok : checkTreeNode 11 72 11 [1,8,0,0,7,4,6,0,2,3] [] [] t126098 = true := by
  dsimp only [t126098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162539_ok]
  decide +kernel
def t126097 : CertTree := (.branch false t162536 [(1,t162537),(7,t162538)])
theorem t126097_ok : checkTreeNode 11 72 11 [1,0,9,7,8,4,6,0,2,3] [] [] t126097 = true := by
  dsimp only [t126097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162536_ok,t162537_ok,t162538_ok]
  decide +kernel
def t126096 : CertTree := (.branch false t162533 [(1,t162534),(7,t162535)])
theorem t126096_ok : checkTreeNode 11 72 11 [1,0,8,7,9,4,6,0,2,3] [] [] t126096 = true := by
  dsimp only [t126096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162533_ok,t162534_ok,t162535_ok]
  decide +kernel
def t126095 : CertTree := (.branch false t162529 [(2,t162530),(4,t162531),(7,t162532)])
theorem t126095_ok : checkTreeNode 11 72 11 [1,8,0,7,0,4,6,0,2,3] [] [] t126095 = true := by
  dsimp only [t126095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162529_ok,t162530_ok,t162531_ok,t162532_ok]
  decide +kernel
def t126094 : CertTree := (.branch false t162526 [(1,t162527),(7,t162528)])
theorem t126094_ok : checkTreeNode 11 72 11 [1,0,7,9,8,4,6,0,2,3] [] [] t126094 = true := by
  dsimp only [t126094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162526_ok,t162527_ok,t162528_ok]
  decide +kernel
def t126093 : CertTree := (.branch false t162523 [(1,t162524),(7,t162525)])
theorem t126093_ok : checkTreeNode 11 72 11 [1,0,7,8,9,4,6,0,2,3] [] [] t126093 = true := by
  dsimp only [t126093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162523_ok,t162524_ok,t162525_ok]
  decide +kernel
def t126092 : CertTree := (.branch false t162519 [(3,t162520),(4,t162521),(7,t162522)])
theorem t126092_ok : checkTreeNode 11 72 11 [1,8,7,0,0,4,6,0,2,3] [] [] t126092 = true := by
  dsimp only [t126092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162519_ok,t162520_ok,t162521_ok,t162522_ok]
  decide +kernel
def t126091 : CertTree := (.branch false t162515 [(2,t162516),(3,t162517),(7,t162518)])
theorem t126091_ok : checkTreeNode 11 72 11 [1,7,0,0,9,4,6,0,2,3] [] [] t126091 = true := by
  dsimp only [t126091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162515_ok,t162516_ok,t162517_ok,t162518_ok]
  decide +kernel
def t126090 : CertTree := (.branch false t162511 [(2,t162512),(4,t162513),(7,t162514)])
theorem t126090_ok : checkTreeNode 11 72 11 [1,7,0,9,0,4,6,0,2,3] [] [] t126090 = true := by
  dsimp only [t126090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162511_ok,t162512_ok,t162513_ok,t162514_ok]
  decide +kernel
def t126089 : CertTree := (.branch false t162507 [(3,t162508),(4,t162509),(7,t162510)])
theorem t126089_ok : checkTreeNode 11 72 11 [1,7,9,0,0,4,6,0,2,3] [] [] t126089 = true := by
  dsimp only [t126089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162507_ok,t162508_ok,t162509_ok,t162510_ok]
  decide +kernel
def t126088 : CertTree := (.branch false t162503 [(1,t162504),(2,t162505),(6,t162506)])
theorem t126088_ok : checkTreeNode 11 72 11 [1,0,0,8,6,4,0,7,2,3] [] [] t126088 = true := by
  dsimp only [t126088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162503_ok,t162504_ok,t162505_ok,t162506_ok]
  decide +kernel
def t126087 : CertTree := (.branch false t162499 [(1,t162500),(3,t162501),(6,t162502)])
theorem t126087_ok : checkTreeNode 11 72 11 [1,0,8,0,6,4,0,7,2,3] [] [] t126087 = true := by
  dsimp only [t126087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162499_ok,t162500_ok,t162501_ok,t162502_ok]
  decide +kernel
def t126086 : CertTree := (.advance 5 7 t162498)
theorem t126086_ok : checkTreeNode 11 72 11 [1,8,0,0,6,4,7,0,2,3] [] [] t126086 = true := by
  dsimp only [t126086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162498_ok]
  decide +kernel
def t126085 : CertTree := (.branch false t162495 [(1,t162496),(7,t162497)])
theorem t126085_ok : checkTreeNode 11 72 11 [1,0,9,7,6,4,8,0,2,3] [] [] t126085 = true := by
  dsimp only [t126085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162495_ok,t162496_ok,t162497_ok]
  decide +kernel
def t126084 : CertTree := (.advance 7 9 t162494)
theorem t126084_ok : checkTreeNode 11 72 11 [1,0,8,7,6,4,0,9,2,3] [] [] t126084 = true := by
  dsimp only [t126084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162494_ok]
  decide +kernel
def t126083 : CertTree := (.branch false t162490 [(2,t162491),(6,t162492),(7,t162493)])
theorem t126083_ok : checkTreeNode 11 72 11 [1,8,0,7,6,4,0,0,2,3] [] [] t126083 = true := by
  dsimp only [t126083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162490_ok,t162491_ok,t162492_ok,t162493_ok]
  decide +kernel
def t126082 : CertTree := (.branch false t162487 [(1,t162488),(7,t162489)])
theorem t126082_ok : checkTreeNode 11 72 11 [1,0,7,9,6,4,8,0,2,3] [] [] t126082 = true := by
  dsimp only [t126082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162487_ok,t162488_ok,t162489_ok]
  decide +kernel
def t126081 : CertTree := (.branch false t162484 [(1,t162485),(7,t162486)])
theorem t126081_ok : checkTreeNode 11 72 11 [1,0,7,8,6,4,9,0,2,3] [] [] t126081 = true := by
  dsimp only [t126081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162484_ok,t162485_ok,t162486_ok]
  decide +kernel
def t126080 : CertTree := (.branch false t162480 [(3,t162481),(6,t162482),(7,t162483)])
theorem t126080_ok : checkTreeNode 11 72 11 [1,8,7,0,6,4,0,0,2,3] [] [] t126080 = true := by
  dsimp only [t126080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162480_ok,t162481_ok,t162482_ok,t162483_ok]
  decide +kernel
def t126079 : CertTree := (.branch false t162476 [(2,t162477),(3,t162478),(7,t162479)])
theorem t126079_ok : checkTreeNode 11 72 11 [1,7,0,0,6,4,9,0,2,3] [] [] t126079 = true := by
  dsimp only [t126079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162476_ok,t162477_ok,t162478_ok,t162479_ok]
  decide +kernel
def t126078 : CertTree := (.branch false t162472 [(2,t162473),(6,t162474),(7,t162475)])
theorem t126078_ok : checkTreeNode 11 72 11 [1,7,0,9,6,4,0,0,2,3] [] [] t126078 = true := by
  dsimp only [t126078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162472_ok,t162473_ok,t162474_ok,t162475_ok]
  decide +kernel
def t126077 : CertTree := (.branch false t162468 [(3,t162469),(6,t162470),(7,t162471)])
theorem t126077_ok : checkTreeNode 11 72 11 [1,7,9,0,6,4,0,0,2,3] [] [] t126077 = true := by
  dsimp only [t126077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162468_ok,t162469_ok,t162470_ok,t162471_ok]
  decide +kernel
def t87088 : CertTree := (.conflictDup 4 6 7 9)
theorem t87088_ok : checkTreeNode 11 72 10 [1,0,0,8,7,4,6,9,2,3] [] [] t87088 = true := by
  decide +kernel
def t87087 : CertTree := (.conflictDup 2 4 4 7)
theorem t87087_ok : checkTreeNode 11 72 10 [1,0,9,8,7,4,6,0,2,3] [] [] t87087 = true := by
  decide +kernel
def t87086 : CertTree := (.conflictDup 0 2 5 7)
theorem t87086_ok : checkTreeNode 11 72 10 [1,9,0,8,7,4,6,0,2,3] [] [] t87086 = true := by
  decide +kernel
def t87085 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t87085_ok : checkTreeNode 11 72 10 [1,0,0,8,7,4,6,0,2,3] [9] [] t87085 = true := by
  decide +kernel
def t87084 : CertTree := (.conflictDup 4 6 7 9)
theorem t87084_ok : checkTreeNode 11 72 10 [1,0,8,0,7,4,6,9,2,3] [] [] t87084 = true := by
  decide +kernel
def t87083 : CertTree := (.conflictDup 2 4 4 7)
theorem t87083_ok : checkTreeNode 11 72 10 [1,0,8,9,7,4,6,0,2,3] [] [] t87083 = true := by
  decide +kernel
def t87082 : CertTree := (.conflictDup 0 2 5 7)
theorem t87082_ok : checkTreeNode 11 72 10 [1,9,8,0,7,4,6,0,2,3] [] [] t87082 = true := by
  decide +kernel
def t87081 : CertTree := (.dual 10000 [(769,p 0x2a520e290612828f1883122082),(385,p 0xa90838b10830e1882),(1923,p 0x10840a1082)] [])
theorem t87081_ok : checkTreeNode 11 72 10 [1,0,8,0,7,4,6,0,2,3] [9] [] t87081 = true := by
  decide +kernel
def t87080 : CertTree := (.advance 5 7 t126098)
theorem t87080_ok : checkTreeNode 11 72 10 [1,8,0,0,7,4,6,0,2,3] [] [] t87080 = true := by
  dsimp only [t87080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126098_ok]
  decide +kernel
def t87079 : CertTree := (.conflictDup 3 5 6 8)
theorem t87079_ok : checkTreeNode 11 72 10 [1,0,0,7,8,4,6,9,2,3] [] [] t87079 = true := by
  decide +kernel
def t87078 : CertTree := (.advance 5 7 t126097)
theorem t87078_ok : checkTreeNode 11 72 10 [1,0,9,7,8,4,6,0,2,3] [] [] t87078 = true := by
  dsimp only [t87078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126097_ok]
  decide +kernel
def t87077 : CertTree := (.conflictDup 0 2 5 7)
theorem t87077_ok : checkTreeNode 11 72 10 [1,9,0,7,8,4,6,0,2,3] [] [] t87077 = true := by
  decide +kernel
def t87076 : CertTree := (.dual 28 [(1,p 0x2a520e290614828941079e3882),(1,p 0x2a520e290614828941079a3082)] [])
theorem t87076_ok : checkTreeNode 11 72 10 [1,0,0,7,8,4,6,0,2,3] [9] [] t87076 = true := by
  decide +kernel
def t87075 : CertTree := (.conflictDup 2 4 6 8)
theorem t87075_ok : checkTreeNode 11 72 10 [1,0,8,7,0,4,6,9,2,3] [] [] t87075 = true := by
  decide +kernel
def t87074 : CertTree := (.advance 5 7 t126096)
theorem t87074_ok : checkTreeNode 11 72 10 [1,0,8,7,9,4,6,0,2,3] [] [] t87074 = true := by
  dsimp only [t87074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126096_ok]
  decide +kernel
def t87073 : CertTree := (.conflictDup 0 2 5 7)
theorem t87073_ok : checkTreeNode 11 72 10 [1,9,8,7,0,4,6,0,2,3] [] [] t87073 = true := by
  decide +kernel
def t87072 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t87072_ok : checkTreeNode 11 72 10 [1,0,8,7,0,4,6,0,2,3] [9] [] t87072 = true := by
  decide +kernel
def t87071 : CertTree := (.advance 5 7 t126095)
theorem t87071_ok : checkTreeNode 11 72 10 [1,8,0,7,0,4,6,0,2,3] [] [] t87071 = true := by
  dsimp only [t87071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126095_ok]
  decide +kernel
def t87070 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t87070_ok : checkTreeNode 11 72 10 [1,0,7,0,8,4,6,9,2,3] [] [] t87070 = true := by
  decide +kernel
def t87069 : CertTree := (.advance 5 7 t126094)
theorem t87069_ok : checkTreeNode 11 72 10 [1,0,7,9,8,4,6,0,2,3] [] [] t87069 = true := by
  dsimp only [t87069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126094_ok]
  decide +kernel
def t87068 : CertTree := (.conflictDup 0 2 5 7)
theorem t87068_ok : checkTreeNode 11 72 10 [1,9,7,0,8,4,6,0,2,3] [] [] t87068 = true := by
  decide +kernel
def t87067 : CertTree := (.dual 10000 [(769,p 0x2a520e290612828f1883122082),(385,p 0xa90838b10830e1882),(1923,p 0x10840a1082)] [])
theorem t87067_ok : checkTreeNode 11 72 10 [1,0,7,0,8,4,6,0,2,3] [9] [] t87067 = true := by
  decide +kernel
def t87066 : CertTree := (.conflictDup 2 4 6 8)
theorem t87066_ok : checkTreeNode 11 72 10 [1,0,7,8,0,4,6,9,2,3] [] [] t87066 = true := by
  decide +kernel
def t87065 : CertTree := (.advance 5 7 t126093)
theorem t87065_ok : checkTreeNode 11 72 10 [1,0,7,8,9,4,6,0,2,3] [] [] t87065 = true := by
  dsimp only [t87065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126093_ok]
  decide +kernel
def t87064 : CertTree := (.conflictDup 0 2 5 7)
theorem t87064_ok : checkTreeNode 11 72 10 [1,9,7,8,0,4,6,0,2,3] [] [] t87064 = true := by
  decide +kernel
def t87063 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t87063_ok : checkTreeNode 11 72 10 [1,0,7,8,0,4,6,0,2,3] [9] [] t87063 = true := by
  decide +kernel
def t87062 : CertTree := (.advance 5 7 t126092)
theorem t87062_ok : checkTreeNode 11 72 10 [1,8,7,0,0,4,6,0,2,3] [] [] t87062 = true := by
  dsimp only [t87062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126092_ok]
  decide +kernel
def t87061 : CertTree := (.dual 10000 [(909,p 0x3cd24418820c2),(909,p 0x69218c6),(3637,p 0x59218c6)] [])
theorem t87061_ok : checkTreeNode 11 72 10 [1,7,0,0,0,4,6,9,2,3] [] [] t87061 = true := by
  decide +kernel
def t87060 : CertTree := (.advance 5 7 t126091)
theorem t87060_ok : checkTreeNode 11 72 10 [1,7,0,0,9,4,6,0,2,3] [] [] t87060 = true := by
  dsimp only [t87060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126091_ok]
  decide +kernel
def t87059 : CertTree := (.advance 5 7 t126090)
theorem t87059_ok : checkTreeNode 11 72 10 [1,7,0,9,0,4,6,0,2,3] [] [] t87059 = true := by
  dsimp only [t87059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126090_ok]
  decide +kernel
def t87058 : CertTree := (.advance 5 7 t126089)
theorem t87058_ok : checkTreeNode 11 72 10 [1,7,9,0,0,4,6,0,2,3] [] [] t87058 = true := by
  dsimp only [t87058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126089_ok]
  decide +kernel
def t87057 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cd24418820c2),(909,p 0x942069218c6),(3637,p 0x59218c6)] [])
theorem t87057_ok : checkTreeNode 11 72 10 [1,7,0,0,0,4,6,0,2,3] [9] [] t87057 = true := by
  decide +kernel
def t87056 : CertTree := (.advance 4 6 t126088)
theorem t87056_ok : checkTreeNode 11 72 10 [1,0,0,8,6,4,0,7,2,3] [] [] t87056 = true := by
  dsimp only [t87056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126088_ok]
  decide +kernel
def t87055 : CertTree := (.advance 4 6 t126087)
theorem t87055_ok : checkTreeNode 11 72 10 [1,0,8,0,6,4,0,7,2,3] [] [] t87055 = true := by
  dsimp only [t87055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126087_ok]
  decide +kernel
def t87054 : CertTree := (.conflictDup 3 5 7 10)
theorem t87054_ok : checkTreeNode 11 72 10 [1,0,0,8,6,4,7,9,2,3] [] [] t87054 = true := by
  decide +kernel
def t87053 : CertTree := (.conflictDup 2 4 4 7)
theorem t87053_ok : checkTreeNode 11 72 10 [1,0,9,8,6,4,7,0,2,3] [] [] t87053 = true := by
  decide +kernel
def t87052 : CertTree := (.conflictDup 0 2 4 6)
theorem t87052_ok : checkTreeNode 11 72 10 [1,9,0,8,6,4,7,0,2,3] [] [] t87052 = true := by
  decide +kernel
def t87051 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t87051_ok : checkTreeNode 11 72 10 [1,0,0,8,6,4,7,0,2,3] [9] [] t87051 = true := by
  decide +kernel
def t87050 : CertTree := (.conflictDup 5 7 7 9)
theorem t87050_ok : checkTreeNode 11 72 10 [1,0,8,0,6,4,7,9,2,3] [] [] t87050 = true := by
  decide +kernel
def t87049 : CertTree := (.conflictDup 2 4 4 7)
theorem t87049_ok : checkTreeNode 11 72 10 [1,0,8,9,6,4,7,0,2,3] [] [] t87049 = true := by
  decide +kernel
def t87048 : CertTree := (.conflictDup 1 3 4 7)
theorem t87048_ok : checkTreeNode 11 72 10 [1,9,8,0,6,4,7,0,2,3] [] [] t87048 = true := by
  decide +kernel
def t87047 : CertTree := (.dual 10000 [(769,p 0x2a520e290612828f1883122082),(385,p 0xa90838b10830e1882),(1923,p 0x10840a1082)] [])
theorem t87047_ok : checkTreeNode 11 72 10 [1,0,8,0,6,4,7,0,2,3] [9] [] t87047 = true := by
  decide +kernel
def t87046 : CertTree := (.advance 4 6 t126086)
theorem t87046_ok : checkTreeNode 11 72 10 [1,8,0,0,6,4,7,0,2,3] [] [] t87046 = true := by
  dsimp only [t87046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126086_ok]
  decide +kernel
def t87045 : CertTree := (.conflictDup 3 6 6 8)
theorem t87045_ok : checkTreeNode 11 72 10 [1,0,0,7,6,4,8,9,2,3] [] [] t87045 = true := by
  decide +kernel
def t87044 : CertTree := (.advance 4 6 t126085)
theorem t87044_ok : checkTreeNode 11 72 10 [1,0,9,7,6,4,8,0,2,3] [] [] t87044 = true := by
  dsimp only [t87044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126085_ok]
  decide +kernel
def t87043 : CertTree := (.conflictDup 0 2 4 6)
theorem t87043_ok : checkTreeNode 11 72 10 [1,9,0,7,6,4,8,0,2,3] [] [] t87043 = true := by
  decide +kernel
def t87042 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t87042_ok : checkTreeNode 11 72 10 [1,0,0,7,6,4,8,0,2,3] [9] [] t87042 = true := by
  decide +kernel
def t87041 : CertTree := (.advance 4 6 t126084)
theorem t87041_ok : checkTreeNode 11 72 10 [1,0,8,7,6,4,0,9,2,3] [] [] t87041 = true := by
  dsimp only [t87041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126084_ok]
  decide +kernel
def t87040 : CertTree := (.conflictDup 3 5 5 7)
theorem t87040_ok : checkTreeNode 11 72 10 [1,0,8,7,6,4,9,0,2,3] [] [] t87040 = true := by
  decide +kernel
def t87039 : CertTree := (.conflictDup 0 2 4 6)
theorem t87039_ok : checkTreeNode 11 72 10 [1,9,8,7,6,4,0,0,2,3] [] [] t87039 = true := by
  decide +kernel
def t87038 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t87038_ok : checkTreeNode 11 72 10 [1,0,8,7,6,4,0,0,2,3] [9] [] t87038 = true := by
  decide +kernel
def t87037 : CertTree := (.advance 4 6 t126083)
theorem t87037_ok : checkTreeNode 11 72 10 [1,8,0,7,6,4,0,0,2,3] [] [] t87037 = true := by
  dsimp only [t87037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126083_ok]
  decide +kernel
def t87036 : CertTree := (.dual 5 [(1,p 0xd14830e1882)] [])
theorem t87036_ok : checkTreeNode 11 72 10 [1,0,7,0,6,4,8,9,2,3] [] [] t87036 = true := by
  decide +kernel
def t87035 : CertTree := (.advance 4 6 t126082)
theorem t87035_ok : checkTreeNode 11 72 10 [1,0,7,9,6,4,8,0,2,3] [] [] t87035 = true := by
  dsimp only [t87035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126082_ok]
  decide +kernel
def t87034 : CertTree := (.conflictDup 0 2 4 6)
theorem t87034_ok : checkTreeNode 11 72 10 [1,9,7,0,6,4,8,0,2,3] [] [] t87034 = true := by
  decide +kernel
def t87033 : CertTree := (.dual 10000 [(769,p 0x2a520e290612828f1883122082),(385,p 0xa90838b10830e1882),(1923,p 0x10840a1082)] [])
theorem t87033_ok : checkTreeNode 11 72 10 [1,0,7,0,6,4,8,0,2,3] [9] [] t87033 = true := by
  decide +kernel
def t87032 : CertTree := (.conflictDup 3 5 7 10)
theorem t87032_ok : checkTreeNode 11 72 10 [1,0,7,8,6,4,0,9,2,3] [] [] t87032 = true := by
  decide +kernel
def t87031 : CertTree := (.advance 4 6 t126081)
theorem t87031_ok : checkTreeNode 11 72 10 [1,0,7,8,6,4,9,0,2,3] [] [] t87031 = true := by
  dsimp only [t87031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126081_ok]
  decide +kernel
def t87030 : CertTree := (.conflictDup 0 2 4 6)
theorem t87030_ok : checkTreeNode 11 72 10 [1,9,7,8,6,4,0,0,2,3] [] [] t87030 = true := by
  decide +kernel
def t87029 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t87029_ok : checkTreeNode 11 72 10 [1,0,7,8,6,4,0,0,2,3] [9] [] t87029 = true := by
  decide +kernel
def t87028 : CertTree := (.advance 4 6 t126080)
theorem t87028_ok : checkTreeNode 11 72 10 [1,8,7,0,6,4,0,0,2,3] [] [] t87028 = true := by
  dsimp only [t87028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126080_ok]
  decide +kernel
def t87027 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t87027_ok : checkTreeNode 11 72 10 [1,7,0,0,6,4,0,9,2,3] [] [] t87027 = true := by
  decide +kernel
def t87026 : CertTree := (.advance 4 6 t126079)
theorem t87026_ok : checkTreeNode 11 72 10 [1,7,0,0,6,4,9,0,2,3] [] [] t87026 = true := by
  dsimp only [t87026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126079_ok]
  decide +kernel
def t87025 : CertTree := (.advance 4 6 t126078)
theorem t87025_ok : checkTreeNode 11 72 10 [1,7,0,9,6,4,0,0,2,3] [] [] t87025 = true := by
  dsimp only [t87025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126078_ok]
  decide +kernel
def t87024 : CertTree := (.advance 4 6 t126077)
theorem t87024_ok : checkTreeNode 11 72 10 [1,7,9,0,6,4,0,0,2,3] [] [] t87024 = true := by
  dsimp only [t87024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126077_ok]
  decide +kernel
def t87023 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t87023_ok : checkTreeNode 11 72 10 [1,7,0,0,6,4,0,0,2,3] [9] [] t87023 = true := by
  decide +kernel
def t52293 : CertTree := (.conflictDup 5 7 7 9)
theorem t52293_ok : checkTreeNode 11 72 9 [1,0,0,0,7,4,6,8,2,3] [] [] t52293 = true := by
  decide +kernel
def t52292 : CertTree := (.branch false t87085 [(1,t87086),(2,t87087),(7,t87088)])
theorem t52292_ok : checkTreeNode 11 72 9 [1,0,0,8,7,4,6,0,2,3] [] [] t52292 = true := by
  dsimp only [t52292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87085_ok,t87086_ok,t87087_ok,t87088_ok]
  decide +kernel
def t52291 : CertTree := (.branch false t87081 [(1,t87082),(3,t87083),(7,t87084)])
theorem t52291_ok : checkTreeNode 11 72 9 [1,0,8,0,7,4,6,0,2,3] [] [] t52291 = true := by
  dsimp only [t52291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87081_ok,t87082_ok,t87083_ok,t87084_ok]
  decide +kernel
def t52290 : CertTree := (.advance 0 2 t87080)
theorem t52290_ok : checkTreeNode 11 72 9 [1,8,0,0,7,4,6,0,2,3] [] [] t52290 = true := by
  dsimp only [t52290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87080_ok]
  decide +kernel
def t52289 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t52289_ok : checkTreeNode 11 72 9 [1,0,0,0,7,4,6,0,2,3] [8] [] t52289 = true := by
  decide +kernel
def t52288 : CertTree := (.conflictDup 5 7 7 9)
theorem t52288_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,6,8,2,3] [] [] t52288 = true := by
  decide +kernel
def t52287 : CertTree := (.branch false t87076 [(1,t87077),(2,t87078),(7,t87079)])
theorem t52287_ok : checkTreeNode 11 72 9 [1,0,0,7,8,4,6,0,2,3] [] [] t52287 = true := by
  dsimp only [t52287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87076_ok,t87077_ok,t87078_ok,t87079_ok]
  decide +kernel
def t52286 : CertTree := (.branch false t87072 [(1,t87073),(4,t87074),(7,t87075)])
theorem t52286_ok : checkTreeNode 11 72 9 [1,0,8,7,0,4,6,0,2,3] [] [] t52286 = true := by
  dsimp only [t52286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87072_ok,t87073_ok,t87074_ok,t87075_ok]
  decide +kernel
def t52285 : CertTree := (.advance 0 2 t87071)
theorem t52285_ok : checkTreeNode 11 72 9 [1,8,0,7,0,4,6,0,2,3] [] [] t52285 = true := by
  dsimp only [t52285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87071_ok]
  decide +kernel
def t52284 : CertTree := (.dual 10001 [(159,p 0x54a41c520c3c729079e3882),(952,p 0x54a41c520c3c72906922082),(1111,p 0xa1082)] [])
theorem t52284_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,6,0,2,3] [8] [] t52284 = true := by
  decide +kernel
def t52283 : CertTree := (.conflictDup 5 7 7 9)
theorem t52283_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,6,8,2,3] [] [] t52283 = true := by
  decide +kernel
def t52282 : CertTree := (.branch false t87067 [(1,t87068),(3,t87069),(7,t87070)])
theorem t52282_ok : checkTreeNode 11 72 9 [1,0,7,0,8,4,6,0,2,3] [] [] t52282 = true := by
  dsimp only [t52282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87067_ok,t87068_ok,t87069_ok,t87070_ok]
  decide +kernel
def t52281 : CertTree := (.branch false t87063 [(1,t87064),(4,t87065),(7,t87066)])
theorem t52281_ok : checkTreeNode 11 72 9 [1,0,7,8,0,4,6,0,2,3] [] [] t52281 = true := by
  dsimp only [t52281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87063_ok,t87064_ok,t87065_ok,t87066_ok]
  decide +kernel
def t52280 : CertTree := (.advance 0 2 t87062)
theorem t52280_ok : checkTreeNode 11 72 9 [1,8,7,0,0,4,6,0,2,3] [] [] t52280 = true := by
  dsimp only [t52280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87062_ok]
  decide +kernel
def t52279 : CertTree := (.dual 5000 [(347,p 0x54a41c520c44f1883122082),(139,p 0x54a41c520c3cd1483122082),(139,p 0x12840d10840e1882),(764,p 0xb10840a1082)] [])
theorem t52279_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,6,0,2,3] [8] [] t52279 = true := by
  decide +kernel
def t52278 : CertTree := (.branch false t87057 [(2,t87058),(3,t87059),(4,t87060),(7,t87061)])
theorem t52278_ok : checkTreeNode 11 72 9 [1,7,0,0,0,4,6,0,2,3] [] [] t52278 = true := by
  dsimp only [t52278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87057_ok,t87058_ok,t87059_ok,t87060_ok,t87061_ok]
  decide +kernel
def t52277 : CertTree := (.conflictDup 5 7 7 10)
theorem t52277_ok : checkTreeNode 11 72 9 [1,0,0,0,6,4,8,7,2,3] [] [] t52277 = true := by
  decide +kernel
def t52276 : CertTree := (.advance 7 9 t87056)
theorem t52276_ok : checkTreeNode 11 72 9 [1,0,0,8,6,4,0,7,2,3] [] [] t52276 = true := by
  dsimp only [t52276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87056_ok]
  decide +kernel
def t52275 : CertTree := (.advance 7 9 t87055)
theorem t52275_ok : checkTreeNode 11 72 9 [1,0,8,0,6,4,0,7,2,3] [] [] t52275 = true := by
  dsimp only [t52275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87055_ok]
  decide +kernel
def t52274 : CertTree := (.conflictDup 0 2 7 9)
theorem t52274_ok : checkTreeNode 11 72 9 [1,8,0,0,6,4,0,7,2,3] [] [] t52274 = true := by
  decide +kernel
def t52273 : CertTree := (.dual 2 [(1,p 0x20e71238a1082),(1,p 0x1218c6)] [])
theorem t52273_ok : checkTreeNode 11 72 9 [1,0,0,0,6,4,0,7,2,3] [8] [] t52273 = true := by
  decide +kernel
def t52272 : CertTree := (.conflictDup 4 6 7 9)
theorem t52272_ok : checkTreeNode 11 72 9 [1,0,0,0,6,4,7,8,2,3] [] [] t52272 = true := by
  decide +kernel
def t52271 : CertTree := (.branch false t87051 [(1,t87052),(2,t87053),(7,t87054)])
theorem t52271_ok : checkTreeNode 11 72 9 [1,0,0,8,6,4,7,0,2,3] [] [] t52271 = true := by
  dsimp only [t52271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87051_ok,t87052_ok,t87053_ok,t87054_ok]
  decide +kernel
def t52270 : CertTree := (.branch false t87047 [(1,t87048),(3,t87049),(7,t87050)])
theorem t52270_ok : checkTreeNode 11 72 9 [1,0,8,0,6,4,7,0,2,3] [] [] t52270 = true := by
  dsimp only [t52270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87047_ok,t87048_ok,t87049_ok,t87050_ok]
  decide +kernel
def t52269 : CertTree := (.advance 0 2 t87046)
theorem t52269_ok : checkTreeNode 11 72 9 [1,8,0,0,6,4,7,0,2,3] [] [] t52269 = true := by
  dsimp only [t52269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87046_ok]
  decide +kernel
def t52268 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t52268_ok : checkTreeNode 11 72 9 [1,0,0,0,6,4,7,0,2,3] [8] [] t52268 = true := by
  decide +kernel
def t52267 : CertTree := (.conflictDup 3 5 7 10)
theorem t52267_ok : checkTreeNode 11 72 9 [1,0,0,7,6,4,0,8,2,3] [] [] t52267 = true := by
  decide +kernel
def t52266 : CertTree := (.branch false t87042 [(1,t87043),(2,t87044),(7,t87045)])
theorem t52266_ok : checkTreeNode 11 72 9 [1,0,0,7,6,4,8,0,2,3] [] [] t52266 = true := by
  dsimp only [t52266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87042_ok,t87043_ok,t87044_ok,t87045_ok]
  decide +kernel
def t52265 : CertTree := (.branch false t87038 [(1,t87039),(6,t87040),(7,t87041)])
theorem t52265_ok : checkTreeNode 11 72 9 [1,0,8,7,6,4,0,0,2,3] [] [] t52265 = true := by
  dsimp only [t52265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87038_ok,t87039_ok,t87040_ok,t87041_ok]
  decide +kernel
def t52264 : CertTree := (.advance 0 2 t87037)
theorem t52264_ok : checkTreeNode 11 72 9 [1,8,0,7,6,4,0,0,2,3] [] [] t52264 = true := by
  dsimp only [t52264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87037_ok]
  decide +kernel
def t52263 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t52263_ok : checkTreeNode 11 72 9 [1,0,0,7,6,4,0,0,2,3] [8] [] t52263 = true := by
  decide +kernel
def t52262 : CertTree := (.conflictDup 4 6 7 9)
theorem t52262_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,0,8,2,3] [] [] t52262 = true := by
  decide +kernel
def t52261 : CertTree := (.branch false t87033 [(1,t87034),(3,t87035),(7,t87036)])
theorem t52261_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,8,0,2,3] [] [] t52261 = true := by
  dsimp only [t52261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87033_ok,t87034_ok,t87035_ok,t87036_ok]
  decide +kernel
def t52260 : CertTree := (.branch false t87029 [(1,t87030),(6,t87031),(7,t87032)])
theorem t52260_ok : checkTreeNode 11 72 9 [1,0,7,8,6,4,0,0,2,3] [] [] t52260 = true := by
  dsimp only [t52260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87029_ok,t87030_ok,t87031_ok,t87032_ok]
  decide +kernel
def t52259 : CertTree := (.advance 0 2 t87028)
theorem t52259_ok : checkTreeNode 11 72 9 [1,8,7,0,6,4,0,0,2,3] [] [] t52259 = true := by
  dsimp only [t52259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87028_ok]
  decide +kernel
def t52258 : CertTree := (.dual 10000 [(714,p 0x55524e60e728d1883122082),(1429,p 0x54f1ce60e728b10830e1882)] [])
theorem t52258_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,0,0,2,3] [8] [] t52258 = true := by
  decide +kernel
def t52257 : CertTree := (.branch false t87023 [(2,t87024),(3,t87025),(6,t87026),(7,t87027)])
theorem t52257_ok : checkTreeNode 11 72 9 [1,7,0,0,6,4,0,0,2,3] [] [] t52257 = true := by
  dsimp only [t52257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87023_ok,t87024_ok,t87025_ok,t87026_ok,t87027_ok]
  decide +kernel
def t26796 : CertTree := (.dual 8 [(1,p 0x79a5922082),(1,p 0x69238a1082)] [])
theorem t26796_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,6,7,2,3] [] [] t26796 = true := by
  decide +kernel
def t26795 : CertTree := (.branch false t52289 [(1,t52290),(2,t52291),(3,t52292),(7,t52293)])
theorem t26795_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,6,0,2,3] [] [] t26795 = true := by
  dsimp only [t26795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52289_ok,t52290_ok,t52291_ok,t52292_ok,t52293_ok]
  decide +kernel
def t26794 : CertTree := (.branch false t52284 [(1,t52285),(2,t52286),(4,t52287),(7,t52288)])
theorem t26794_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,6,0,2,3] [] [] t26794 = true := by
  dsimp only [t26794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52284_ok,t52285_ok,t52286_ok,t52287_ok,t52288_ok]
  decide +kernel
def t26793 : CertTree := (.branch false t52279 [(1,t52280),(3,t52281),(4,t52282),(7,t52283)])
theorem t26793_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,6,0,2,3] [] [] t26793 = true := by
  dsimp only [t26793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52279_ok,t52280_ok,t52281_ok,t52282_ok,t52283_ok]
  decide +kernel
def t26792 : CertTree := (.advance 0 2 t52278)
theorem t26792_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,6,0,2,3] [] [] t26792 = true := by
  dsimp only [t26792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52278_ok]
  decide +kernel
def t26791 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t26791_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,6,0,2,3] [7] [] t26791 = true := by
  decide +kernel
def t26790 : CertTree := (.branch false t52273 [(1,t52274),(2,t52275),(3,t52276),(6,t52277)])
theorem t26790_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,0,7,2,3] [] [] t26790 = true := by
  dsimp only [t26790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52273_ok,t52274_ok,t52275_ok,t52276_ok,t52277_ok]
  decide +kernel
def t26789 : CertTree := (.branch false t52268 [(1,t52269),(2,t52270),(3,t52271),(7,t52272)])
theorem t26789_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,7,0,2,3] [] [] t26789 = true := by
  dsimp only [t26789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52268_ok,t52269_ok,t52270_ok,t52271_ok,t52272_ok]
  decide +kernel
def t26788 : CertTree := (.branch false t52263 [(1,t52264),(2,t52265),(6,t52266),(7,t52267)])
theorem t26788_ok : checkTreeNode 11 72 8 [1,0,0,7,6,4,0,0,2,3] [] [] t26788 = true := by
  dsimp only [t26788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52263_ok,t52264_ok,t52265_ok,t52266_ok,t52267_ok]
  decide +kernel
def t26787 : CertTree := (.branch false t52258 [(1,t52259),(3,t52260),(6,t52261),(7,t52262)])
theorem t26787_ok : checkTreeNode 11 72 8 [1,0,7,0,6,4,0,0,2,3] [] [] t26787 = true := by
  dsimp only [t26787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52258_ok,t52259_ok,t52260_ok,t52261_ok,t52262_ok]
  decide +kernel
def t26786 : CertTree := (.advance 0 2 t52257)
theorem t26786_ok : checkTreeNode 11 72 8 [1,7,0,0,6,4,0,0,2,3] [] [] t26786 = true := by
  dsimp only [t26786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52257_ok]
  decide +kernel
def t26785 : CertTree := (.dual 10000 [(769,p 0xaa639cc1ce51a58e1882),(385,p 0xaa639cc1ce51a48e1882),(769,p 0xa9e39cc1ce51a48e1882),(385,p 0xa9e39cc1ce51638e1882),(384,p 0x4cf1ce61638a1082)] [])
theorem t26785_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,0,0,2,3] [7] [] t26785 = true := by
  decide +kernel
def t11041 : CertTree := (.branch false t26791 [(1,t26792),(2,t26793),(3,t26794),(4,t26795),(7,t26796)])
theorem t11041_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,6,0,2,3] [] [] t11041 = true := by
  dsimp only [t11041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26791_ok,t26792_ok,t26793_ok,t26794_ok,t26795_ok,t26796_ok]
  decide +kernel
def t11040 : CertTree := (.branch false t26785 [(1,t26786),(2,t26787),(3,t26788),(6,t26789),(7,t26790)])
theorem t11040_ok : checkTreeNode 11 72 7 [1,0,0,0,6,4,0,0,2,3] [] [] t11040 = true := by
  dsimp only [t11040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26785_ok,t26786_ok,t26787_ok,t26788_ok,t26789_ok,t26790_ok]
  decide +kernel
end Pure11L72
