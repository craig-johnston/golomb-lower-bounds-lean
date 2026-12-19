import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230456 : CertTree := (.conflictDup 3 5 8 10)
theorem t230456_ok : checkTreeNode 11 72 19 [1,4,10,12,8,3,6,7,18,2] [] [] t230456 = true := by
  decide +kernel
def t230455 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t230455_ok : checkTreeNode 11 72 19 [1,4,10,12,8,3,6,7,0,2] [18] [] t230455 = true := by
  decide +kernel
def t230089 : CertTree := (.branch false t230455 [(8,t230456)])
theorem t230089_ok : checkTreeNode 11 72 18 [1,4,10,12,8,3,6,7,0,2] [] [] t230089 = true := by
  dsimp only [t230089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230455_ok,t230456_ok]
  decide +kernel
def t229204 : CertTree := (.advance 4 7 t230089)
theorem t229204_ok : checkTreeNode 11 72 17 [1,4,10,12,8,3,6,7,0,2] [] [] t229204 = true := by
  dsimp only [t229204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230089_ok]
  decide +kernel
def t227113 : CertTree := (.advance 5 8 t229204)
theorem t227113_ok : checkTreeNode 11 72 16 [1,4,10,12,8,3,6,7,0,2] [] [] t227113 = true := by
  dsimp only [t227113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229204_ok]
  decide +kernel
def t227112 : CertTree := (.conflictDup 1 4 7 9)
theorem t227112_ok : checkTreeNode 11 72 16 [1,4,12,7,11,3,6,15,8,2] [13] [] t227112 = true := by
  decide +kernel
def t227111 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227111_ok : checkTreeNode 11 72 16 [1,4,12,7,11,3,6,0,8,2] [15,13] [] t227111 = true := by
  decide +kernel
def t227110 : CertTree := (.conflictDup 2 4 7 9)
theorem t227110_ok : checkTreeNode 11 72 16 [1,4,15,8,6,3,7,12,11,2] [] [] t227110 = true := by
  decide +kernel
def t227109 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t227109_ok : checkTreeNode 11 72 16 [1,4,0,8,6,3,7,12,11,2] [15] [] t227109 = true := by
  decide +kernel
def t227108 : CertTree := (.conflictDup 1 3 7 9)
theorem t227108_ok : checkTreeNode 11 72 16 [1,4,15,7,6,3,14,11,8,2] [12] [] t227108 = true := by
  decide +kernel
def t227107 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227107_ok : checkTreeNode 11 72 16 [1,4,0,7,6,3,14,11,8,2] [15,12] [] t227107 = true := by
  decide +kernel
def t227106 : CertTree := (.conflictDup 2 5 7 10)
theorem t227106_ok : checkTreeNode 11 72 16 [1,4,14,7,6,3,8,15,10,2] [] [] t227106 = true := by
  decide +kernel
def t227105 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t227105_ok : checkTreeNode 11 72 16 [1,4,14,7,6,3,8,0,10,2] [15] [] t227105 = true := by
  decide +kernel
def t227104 : CertTree := (.conflictDup 3 6 7 10)
theorem t227104_ok : checkTreeNode 11 72 16 [1,4,7,15,6,3,10,8,14,2] [] [] t227104 = true := by
  decide +kernel
def t227103 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t227103_ok : checkTreeNode 11 72 16 [1,4,7,0,6,3,10,8,14,2] [15] [] t227103 = true := by
  decide +kernel
def t223172 : CertTree := (.advance 0 3 t227113)
theorem t223172_ok : checkTreeNode 11 72 15 [1,4,10,12,8,3,6,7,0,2] [] [] t223172 = true := by
  dsimp only [t223172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227113_ok]
  decide +kernel
def t223171 : CertTree := (.conflictDup 4 7 8 10)
theorem t223171_ok : checkTreeNode 11 72 15 [1,4,8,11,7,3,6,0,14,2] [] [] t223171 = true := by
  decide +kernel
def t223170 : CertTree := (.conflictDup 1 4 5 8)
theorem t223170_ok : checkTreeNode 11 72 15 [1,4,8,11,7,3,6,14,0,2] [] [] t223170 = true := by
  decide +kernel
def t223169 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t223169_ok : checkTreeNode 11 72 15 [1,4,8,11,7,3,6,0,0,2] [14] [] t223169 = true := by
  decide +kernel
def t223168 : CertTree := (.branch false t227111 [(7,t227112)])
theorem t223168_ok : checkTreeNode 11 72 15 [1,4,12,7,11,3,6,0,8,2] [13] [] t223168 = true := by
  dsimp only [t223168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227111_ok,t227112_ok]
  decide +kernel
def t223167 : CertTree := (.conflictDup 1 4 7 10)
theorem t223167_ok : checkTreeNode 11 72 15 [1,4,13,7,12,3,6,14,8,2] [11] [] t223167 = true := by
  decide +kernel
def t223166 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223166_ok : checkTreeNode 11 72 15 [1,4,13,7,12,3,6,0,8,2] [14,11] [] t223166 = true := by
  decide +kernel
def t223165 : CertTree := (.conflictDup 1 4 7 10)
theorem t223165_ok : checkTreeNode 11 72 15 [1,4,14,7,8,3,6,13,10,2] [] [] t223165 = true := by
  decide +kernel
def t223164 : CertTree := (.dual 13 [(1,p 0x3c618830c2)] [])
theorem t223164_ok : checkTreeNode 11 72 15 [1,4,0,7,8,3,6,13,10,2] [14] [] t223164 = true := by
  decide +kernel
def t223163 : CertTree := (.branch false t227109 [(2,t227110)])
theorem t223163_ok : checkTreeNode 11 72 15 [1,4,0,8,6,3,7,12,11,2] [] [] t223163 = true := by
  dsimp only [t223163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227109_ok,t227110_ok]
  decide +kernel
def t223162 : CertTree := (.conflictDup 4 7 8 10)
theorem t223162_ok : checkTreeNode 11 72 15 [1,4,8,0,6,3,7,11,14,2] [] [] t223162 = true := by
  decide +kernel
def t223161 : CertTree := (.conflictDup 0 4 4 8)
theorem t223161_ok : checkTreeNode 11 72 15 [1,4,8,14,6,3,7,11,0,2] [] [] t223161 = true := by
  decide +kernel
def t223160 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t223160_ok : checkTreeNode 11 72 15 [1,4,8,0,6,3,7,11,0,2] [14] [] t223160 = true := by
  decide +kernel
def t223159 : CertTree := (.branch false t227107 [(2,t227108)])
theorem t223159_ok : checkTreeNode 11 72 15 [1,4,0,7,6,3,14,11,8,2] [12] [] t223159 = true := by
  dsimp only [t223159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227107_ok,t227108_ok]
  decide +kernel
def t223158 : CertTree := (.conflictDup 2 4 7 10)
theorem t223158_ok : checkTreeNode 11 72 15 [1,4,14,7,6,3,0,11,8,2] [12] [] t223158 = true := by
  decide +kernel
def t223157 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223157_ok : checkTreeNode 11 72 15 [1,4,0,7,6,3,0,11,8,2] [14,12] [] t223157 = true := by
  decide +kernel
def t223156 : CertTree := (.conflictDup 3 7 7 9)
theorem t223156_ok : checkTreeNode 11 72 15 [1,4,0,7,6,3,8,14,10,2] [] [] t223156 = true := by
  decide +kernel
def t223155 : CertTree := (.branch false t227105 [(7,t227106)])
theorem t223155_ok : checkTreeNode 11 72 15 [1,4,14,7,6,3,8,0,10,2] [] [] t223155 = true := by
  dsimp only [t223155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227105_ok,t227106_ok]
  decide +kernel
def t223154 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t223154_ok : checkTreeNode 11 72 15 [1,4,0,7,6,3,8,0,10,2] [14] [] t223154 = true := by
  decide +kernel
def t223153 : CertTree := (.branch false t227103 [(3,t227104)])
theorem t223153_ok : checkTreeNode 11 72 15 [1,4,7,0,6,3,10,8,14,2] [] [] t223153 = true := by
  dsimp only [t223153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227103_ok,t227104_ok]
  decide +kernel
def t223152 : CertTree := (.conflictDup 2 4 5 8)
theorem t223152_ok : checkTreeNode 11 72 15 [1,4,7,14,6,3,10,8,0,2] [] [] t223152 = true := by
  decide +kernel
def t223151 : CertTree := (.dual 14 [(1,p 0x2a5250292714930949478e41862083102)] [])
theorem t223151_ok : checkTreeNode 11 72 15 [1,4,7,0,6,3,10,8,0,2] [14] [] t223151 = true := by
  decide +kernel
def t213836 : CertTree := (.advance 1 3 t223172)
theorem t213836_ok : checkTreeNode 11 72 14 [1,4,10,12,8,3,6,7,0,2] [] [] t213836 = true := by
  dsimp only [t213836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223172_ok]
  decide +kernel
def t213835 : CertTree := (.conflictDup 1 4 7 10)
theorem t213835_ok : checkTreeNode 11 72 14 [1,4,13,8,7,3,6,11,12,2] [] [] t213835 = true := by
  decide +kernel
def t213834 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t213834_ok : checkTreeNode 11 72 14 [1,4,0,8,7,3,6,11,12,2] [13] [] t213834 = true := by
  decide +kernel
def t213833 : CertTree := (.branch false t223169 [(7,t223170),(8,t223171)])
theorem t213833_ok : checkTreeNode 11 72 14 [1,4,8,11,7,3,6,0,0,2] [] [] t213833 = true := by
  dsimp only [t213833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223169_ok,t223170_ok,t223171_ok]
  decide +kernel
def t213832 : CertTree := (.conflictDup 1 4 7 10)
theorem t213832_ok : checkTreeNode 11 72 14 [1,4,12,7,11,3,6,13,8,2] [] [] t213832 = true := by
  decide +kernel
def t213831 : CertTree := (.advance 4 6 t223168)
theorem t213831_ok : checkTreeNode 11 72 14 [1,4,12,7,11,3,6,0,8,2] [13] [] t213831 = true := by
  dsimp only [t213831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223168_ok]
  decide +kernel
def t213830 : CertTree := (.conflictDup 3 6 7 9)
theorem t213830_ok : checkTreeNode 11 72 14 [1,4,0,7,11,3,6,13,8,2] [12] [] t213830 = true := by
  decide +kernel
def t213829 : CertTree := (.conflictDup 2 4 4 7)
theorem t213829_ok : checkTreeNode 11 72 14 [1,4,13,7,11,3,6,0,8,2] [12] [] t213829 = true := by
  decide +kernel
def t213828 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213828_ok : checkTreeNode 11 72 14 [1,4,0,7,11,3,6,0,8,2] [13,12] [] t213828 = true := by
  decide +kernel
def t213827 : CertTree := (.conflictDup 0 4 7 10)
theorem t213827_ok : checkTreeNode 11 72 14 [1,4,11,7,0,3,6,13,8,2] [12] [] t213827 = true := by
  decide +kernel
def t213826 : CertTree := (.conflictDup 1 4 4 7)
theorem t213826_ok : checkTreeNode 11 72 14 [1,4,11,7,13,3,6,0,8,2] [12] [] t213826 = true := by
  decide +kernel
def t213825 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213825_ok : checkTreeNode 11 72 14 [1,4,11,7,0,3,6,0,8,2] [13,12] [] t213825 = true := by
  decide +kernel
def t213824 : CertTree := (.conflictDup 4 7 7 9)
theorem t213824_ok : checkTreeNode 11 72 14 [1,4,0,7,12,3,6,13,8,2] [11] [] t213824 = true := by
  decide +kernel
def t213823 : CertTree := (.branch false t223166 [(7,t223167)])
theorem t213823_ok : checkTreeNode 11 72 14 [1,4,13,7,12,3,6,0,8,2] [11] [] t213823 = true := by
  dsimp only [t213823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223166_ok,t223167_ok]
  decide +kernel
def t213822 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213822_ok : checkTreeNode 11 72 14 [1,4,0,7,12,3,6,0,8,2] [13,11] [] t213822 = true := by
  decide +kernel
def t213821 : CertTree := (.conflictDup 1 4 7 10)
theorem t213821_ok : checkTreeNode 11 72 14 [1,4,12,7,0,3,6,13,8,2] [11] [] t213821 = true := by
  decide +kernel
def t213820 : CertTree := (.conflictDup 1 3 4 6)
theorem t213820_ok : checkTreeNode 11 72 14 [1,4,12,7,13,3,6,0,8,2] [11] [] t213820 = true := by
  decide +kernel
def t213819 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213819_ok : checkTreeNode 11 72 14 [1,4,12,7,0,3,6,0,8,2] [13,11] [] t213819 = true := by
  decide +kernel
def t213818 : CertTree := (.branch false t223164 [(2,t223165)])
theorem t213818_ok : checkTreeNode 11 72 14 [1,4,0,7,8,3,6,13,10,2] [] [] t213818 = true := by
  dsimp only [t213818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223164_ok,t223165_ok]
  decide +kernel
def t213817 : CertTree := (.conflictDup 1 3 4 7)
theorem t213817_ok : checkTreeNode 11 72 14 [1,4,13,7,8,3,6,0,10,2] [] [] t213817 = true := by
  decide +kernel
def t213816 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213816_ok : checkTreeNode 11 72 14 [1,4,0,7,8,3,6,0,10,2] [13] [] t213816 = true := by
  decide +kernel
def t213815 : CertTree := (.advance 3 5 t223163)
theorem t213815_ok : checkTreeNode 11 72 14 [1,4,0,8,6,3,7,12,11,2] [] [] t213815 = true := by
  dsimp only [t213815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223163_ok]
  decide +kernel
def t213814 : CertTree := (.branch false t223160 [(3,t223161),(8,t223162)])
theorem t213814_ok : checkTreeNode 11 72 14 [1,4,8,0,6,3,7,11,0,2] [] [] t213814 = true := by
  dsimp only [t213814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223160_ok,t223161_ok,t223162_ok]
  decide +kernel
def t213813 : CertTree := (.branch false t223157 [(2,t223158),(6,t223159)])
theorem t213813_ok : checkTreeNode 11 72 14 [1,4,0,7,6,3,0,11,8,2] [12] [] t213813 = true := by
  dsimp only [t213813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223157_ok,t223158_ok,t223159_ok]
  decide +kernel
def t213812 : CertTree := (.branch false t223154 [(2,t223155),(7,t223156)])
theorem t213812_ok : checkTreeNode 11 72 14 [1,4,0,7,6,3,8,0,10,2] [] [] t213812 = true := by
  dsimp only [t213812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223154_ok,t223155_ok,t223156_ok]
  decide +kernel
def t213811 : CertTree := (.branch false t223151 [(3,t223152),(8,t223153)])
theorem t213811_ok : checkTreeNode 11 72 14 [1,4,7,0,6,3,10,8,0,2] [] [] t213811 = true := by
  dsimp only [t213811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223151_ok,t223152_ok,t223153_ok]
  decide +kernel
def t195209 : CertTree := (.conflictDup 4 6 7 9)
theorem t195209_ok : checkTreeNode 11 72 13 [1,4,0,11,12,3,6,7,8,2] [] [] t195209 = true := by
  decide +kernel
def t195208 : CertTree := (.conflictDup 0 3 7 10)
theorem t195208_ok : checkTreeNode 11 72 13 [1,4,12,11,0,3,6,7,8,2] [] [] t195208 = true := by
  decide +kernel
def t195207 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195207_ok : checkTreeNode 11 72 13 [1,4,0,11,0,3,6,7,8,2] [12] [] t195207 = true := by
  decide +kernel
def t195206 : CertTree := (.conflictDup 3 6 7 10)
theorem t195206_ok : checkTreeNode 11 72 13 [1,4,0,10,8,3,6,7,12,2] [] [] t195206 = true := by
  decide +kernel
def t195205 : CertTree := (.conflictDup 1 3 5 8)
theorem t195205_ok : checkTreeNode 11 72 13 [1,4,12,10,8,3,6,7,0,2] [] [] t195205 = true := by
  decide +kernel
def t195204 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195204_ok : checkTreeNode 11 72 13 [1,4,0,10,8,3,6,7,0,2] [12] [] t195204 = true := by
  decide +kernel
def t195203 : CertTree := (.conflictDup 1 3 8 10)
theorem t195203_ok : checkTreeNode 11 72 13 [1,4,10,0,8,3,6,7,12,2] [] [] t195203 = true := by
  decide +kernel
def t195202 : CertTree := (.advance 6 8 t213836)
theorem t195202_ok : checkTreeNode 11 72 13 [1,4,10,12,8,3,6,7,0,2] [] [] t195202 = true := by
  dsimp only [t195202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213836_ok]
  decide +kernel
def t195201 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t195201_ok : checkTreeNode 11 72 13 [1,4,10,0,8,3,6,7,0,2] [12] [] t195201 = true := by
  decide +kernel
def t195200 : CertTree := (.conflictDup 3 5 7 9)
theorem t195200_ok : checkTreeNode 11 72 13 [1,4,0,12,7,3,6,8,11,2] [] [] t195200 = true := by
  decide +kernel
def t195199 : CertTree := (.conflictDup 0 3 5 8)
theorem t195199_ok : checkTreeNode 11 72 13 [1,4,12,0,7,3,6,8,11,2] [] [] t195199 = true := by
  decide +kernel
def t195198 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t195198_ok : checkTreeNode 11 72 13 [1,4,0,0,7,3,6,8,11,2] [12] [] t195198 = true := by
  decide +kernel
def t195197 : CertTree := (.conflictDup 6 8 8 10)
theorem t195197_ok : checkTreeNode 11 72 13 [1,4,0,11,7,3,6,8,12,2] [] [] t195197 = true := by
  decide +kernel
def t195196 : CertTree := (.conflictDup 0 3 5 8)
theorem t195196_ok : checkTreeNode 11 72 13 [1,4,12,11,7,3,6,8,0,2] [] [] t195196 = true := by
  decide +kernel
def t195195 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195195_ok : checkTreeNode 11 72 13 [1,4,0,11,7,3,6,8,0,2] [12] [] t195195 = true := by
  decide +kernel
def t195194 : CertTree := (.conflictDup 3 6 6 8)
theorem t195194_ok : checkTreeNode 11 72 13 [1,4,0,8,7,3,6,12,11,2] [] [] t195194 = true := by
  decide +kernel
def t195193 : CertTree := (.conflictDup 1 3 4 7)
theorem t195193_ok : checkTreeNode 11 72 13 [1,4,12,8,7,3,6,0,11,2] [] [] t195193 = true := by
  decide +kernel
def t195192 : CertTree := (.dual 4 [(1,p 0x22420e1c318818c2),(1,p 0x44841c18c6)] [])
theorem t195192_ok : checkTreeNode 11 72 13 [1,4,0,8,7,3,6,0,11,2] [12] [] t195192 = true := by
  decide +kernel
def t195191 : CertTree := (.branch false t213834 [(2,t213835)])
theorem t195191_ok : checkTreeNode 11 72 13 [1,4,0,8,7,3,6,11,12,2] [] [] t195191 = true := by
  dsimp only [t195191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213834_ok,t213835_ok]
  decide +kernel
def t195190 : CertTree := (.conflictDup 0 3 6 8)
theorem t195190_ok : checkTreeNode 11 72 13 [1,4,12,8,7,3,6,11,0,2] [] [] t195190 = true := by
  decide +kernel
def t195189 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195189_ok : checkTreeNode 11 72 13 [1,4,0,8,7,3,6,11,0,2] [12] [] t195189 = true := by
  decide +kernel
def t195188 : CertTree := (.advance 0 3 t213833)
theorem t195188_ok : checkTreeNode 11 72 13 [1,4,8,11,7,3,6,0,0,2] [] [] t195188 = true := by
  dsimp only [t195188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213833_ok]
  decide +kernel
def t195187 : CertTree := (.conflictDup 4 7 7 10)
theorem t195187_ok : checkTreeNode 11 72 13 [1,4,0,7,12,3,6,11,8,2] [] [] t195187 = true := by
  decide +kernel
def t195186 : CertTree := (.conflictDup 2 4 7 9)
theorem t195186_ok : checkTreeNode 11 72 13 [1,4,12,7,0,3,6,11,8,2] [] [] t195186 = true := by
  decide +kernel
def t195185 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t195185_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,6,11,8,2] [12] [] t195185 = true := by
  decide +kernel
def t195184 : CertTree := (.conflictDup 4 7 7 9)
theorem t195184_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,6,12,8,2] [] [] t195184 = true := by
  decide +kernel
def t195183 : CertTree := (.branch false t213831 [(7,t213832)])
theorem t195183_ok : checkTreeNode 11 72 13 [1,4,12,7,11,3,6,0,8,2] [] [] t195183 = true := by
  dsimp only [t195183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213831_ok,t213832_ok]
  decide +kernel
def t195182 : CertTree := (.branch false t213828 [(2,t213829),(7,t213830)])
theorem t195182_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,6,0,8,2] [12] [] t195182 = true := by
  dsimp only [t195182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213828_ok,t213829_ok,t213830_ok]
  decide +kernel
def t195181 : CertTree := (.conflictDup 1 4 7 10)
theorem t195181_ok : checkTreeNode 11 72 13 [1,4,11,7,0,3,6,12,8,2] [] [] t195181 = true := by
  decide +kernel
def t195180 : CertTree := (.conflictDup 1 3 4 6)
theorem t195180_ok : checkTreeNode 11 72 13 [1,4,11,7,12,3,6,0,8,2] [] [] t195180 = true := by
  decide +kernel
def t195179 : CertTree := (.branch false t213825 [(4,t213826),(7,t213827)])
theorem t195179_ok : checkTreeNode 11 72 13 [1,4,11,7,0,3,6,0,8,2] [12] [] t195179 = true := by
  dsimp only [t195179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213825_ok,t213826_ok,t213827_ok]
  decide +kernel
def t195178 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t195178_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,6,12,8,2] [11] [] t195178 = true := by
  decide +kernel
def t195177 : CertTree := (.branch false t213822 [(2,t213823),(7,t213824)])
theorem t195177_ok : checkTreeNode 11 72 13 [1,4,0,7,12,3,6,0,8,2] [11] [] t195177 = true := by
  dsimp only [t195177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213822_ok,t213823_ok,t213824_ok]
  decide +kernel
def t195176 : CertTree := (.branch false t213819 [(4,t213820),(7,t213821)])
theorem t195176_ok : checkTreeNode 11 72 13 [1,4,12,7,0,3,6,0,8,2] [11] [] t195176 = true := by
  dsimp only [t195176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213819_ok,t213820_ok,t213821_ok]
  decide +kernel
def t195175 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t195175_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,6,0,8,2] [12,11] [] t195175 = true := by
  decide +kernel
def t195174 : CertTree := (.branch false t213816 [(2,t213817),(7,t213818)])
theorem t195174_ok : checkTreeNode 11 72 13 [1,4,0,7,8,3,6,0,10,2] [] [] t195174 = true := by
  dsimp only [t195174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213816_ok,t213817_ok,t213818_ok]
  decide +kernel
def t195173 : CertTree := (.conflictDup 3 7 7 10)
theorem t195173_ok : checkTreeNode 11 72 13 [1,4,0,7,8,3,6,10,12,2] [] [] t195173 = true := by
  decide +kernel
def t195172 : CertTree := (.conflictDup 1 3 6 8)
theorem t195172_ok : checkTreeNode 11 72 13 [1,4,12,7,8,3,6,10,0,2] [] [] t195172 = true := by
  decide +kernel
def t195171 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195171_ok : checkTreeNode 11 72 13 [1,4,0,7,8,3,6,10,0,2] [12] [] t195171 = true := by
  decide +kernel
def t195170 : CertTree := (.conflictDup 3 5 6 8)
theorem t195170_ok : checkTreeNode 11 72 13 [1,4,0,12,6,3,11,7,8,2] [] [] t195170 = true := by
  decide +kernel
def t195169 : CertTree := (.conflictDup 0 3 7 10)
theorem t195169_ok : checkTreeNode 11 72 13 [1,4,12,0,6,3,11,7,8,2] [] [] t195169 = true := by
  decide +kernel
def t195168 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t195168_ok : checkTreeNode 11 72 13 [1,4,0,0,6,3,11,7,8,2] [12] [] t195168 = true := by
  decide +kernel
def t195167 : CertTree := (.conflictDup 3 6 7 9)
theorem t195167_ok : checkTreeNode 11 72 13 [1,4,0,10,6,3,8,7,12,2] [] [] t195167 = true := by
  decide +kernel
def t195166 : CertTree := (.conflictDup 0 3 4 7)
theorem t195166_ok : checkTreeNode 11 72 13 [1,4,12,10,6,3,8,7,0,2] [] [] t195166 = true := by
  decide +kernel
def t195165 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195165_ok : checkTreeNode 11 72 13 [1,4,0,10,6,3,8,7,0,2] [12] [] t195165 = true := by
  decide +kernel
def t195164 : CertTree := (.conflictDup 3 6 7 10)
theorem t195164_ok : checkTreeNode 11 72 13 [1,4,0,12,6,3,7,8,11,2] [] [] t195164 = true := by
  decide +kernel
def t195163 : CertTree := (.conflictDup 1 3 4 7)
theorem t195163_ok : checkTreeNode 11 72 13 [1,4,12,0,6,3,7,8,11,2] [] [] t195163 = true := by
  decide +kernel
def t195162 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t195162_ok : checkTreeNode 11 72 13 [1,4,0,0,6,3,7,8,11,2] [12] [] t195162 = true := by
  decide +kernel
def t195161 : CertTree := (.conflictDup 3 6 7 9)
theorem t195161_ok : checkTreeNode 11 72 13 [1,4,0,11,6,3,7,8,12,2] [] [] t195161 = true := by
  decide +kernel
def t195160 : CertTree := (.conflictDup 1 3 4 7)
theorem t195160_ok : checkTreeNode 11 72 13 [1,4,12,11,6,3,7,8,0,2] [] [] t195160 = true := by
  decide +kernel
def t195159 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195159_ok : checkTreeNode 11 72 13 [1,4,0,11,6,3,7,8,0,2] [12] [] t195159 = true := by
  decide +kernel
def t195158 : CertTree := (.advance 8 10 t213815)
theorem t195158_ok : checkTreeNode 11 72 13 [1,4,0,8,6,3,7,12,11,2] [] [] t195158 = true := by
  dsimp only [t195158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213815_ok]
  decide +kernel
def t195157 : CertTree := (.conflictDup 1 3 4 7)
theorem t195157_ok : checkTreeNode 11 72 13 [1,4,12,8,6,3,7,0,11,2] [] [] t195157 = true := by
  decide +kernel
def t195156 : CertTree := (.dual 4 [(1,p 0x22420e1c318818c2),(1,p 0x44841c18c6)] [])
theorem t195156_ok : checkTreeNode 11 72 13 [1,4,0,8,6,3,7,0,11,2] [12] [] t195156 = true := by
  decide +kernel
def t195155 : CertTree := (.conflictDup 3 5 8 10)
theorem t195155_ok : checkTreeNode 11 72 13 [1,4,0,8,6,3,7,11,12,2] [] [] t195155 = true := by
  decide +kernel
def t195154 : CertTree := (.conflictDup 1 3 4 7)
theorem t195154_ok : checkTreeNode 11 72 13 [1,4,12,8,6,3,7,11,0,2] [] [] t195154 = true := by
  decide +kernel
def t195153 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195153_ok : checkTreeNode 11 72 13 [1,4,0,8,6,3,7,11,0,2] [12] [] t195153 = true := by
  decide +kernel
def t195152 : CertTree := (.advance 0 3 t213814)
theorem t195152_ok : checkTreeNode 11 72 13 [1,4,8,0,6,3,7,11,0,2] [] [] t195152 = true := by
  dsimp only [t195152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213814_ok]
  decide +kernel
def t195151 : CertTree := (.conflictDup 4 7 7 10)
theorem t195151_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,12,11,8,2] [] [] t195151 = true := by
  decide +kernel
def t195150 : CertTree := (.conflictDup 2 4 7 9)
theorem t195150_ok : checkTreeNode 11 72 13 [1,4,12,7,6,3,0,11,8,2] [] [] t195150 = true := by
  decide +kernel
def t195149 : CertTree := (.advance 3 5 t213813)
theorem t195149_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,0,11,8,2] [12] [] t195149 = true := by
  dsimp only [t195149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213813_ok]
  decide +kernel
def t195148 : CertTree := (.conflictDup 4 7 7 9)
theorem t195148_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,11,12,8,2] [] [] t195148 = true := by
  decide +kernel
def t195147 : CertTree := (.conflictDup 1 3 3 6)
theorem t195147_ok : checkTreeNode 11 72 13 [1,4,12,7,6,3,11,0,8,2] [] [] t195147 = true := by
  decide +kernel
def t195146 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t195146_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,11,0,8,2] [12] [] t195146 = true := by
  decide +kernel
def t195145 : CertTree := (.advance 3 5 t213812)
theorem t195145_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,8,0,10,2] [] [] t195145 = true := by
  dsimp only [t195145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213812_ok]
  decide +kernel
def t195144 : CertTree := (.conflictDup 3 7 7 10)
theorem t195144_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,8,10,12,2] [] [] t195144 = true := by
  decide +kernel
def t195143 : CertTree := (.conflictDup 0 3 4 7)
theorem t195143_ok : checkTreeNode 11 72 13 [1,4,12,7,6,3,8,10,0,2] [] [] t195143 = true := by
  decide +kernel
def t195142 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195142_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,8,10,0,2] [12] [] t195142 = true := by
  decide +kernel
def t195141 : CertTree := (.advance 5 7 t213811)
theorem t195141_ok : checkTreeNode 11 72 13 [1,4,7,0,6,3,10,8,0,2] [] [] t195141 = true := by
  dsimp only [t195141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213811_ok]
  decide +kernel
def t166427 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t166427_ok : checkTreeNode 11 72 12 [1,4,0,0,11,3,6,7,8,2] [] [] t166427 = true := by
  decide +kernel
def t166426 : CertTree := (.branch false t195207 [(2,t195208),(4,t195209)])
theorem t166426_ok : checkTreeNode 11 72 12 [1,4,0,11,0,3,6,7,8,2] [] [] t166426 = true := by
  dsimp only [t166426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195207_ok,t195208_ok,t195209_ok]
  decide +kernel
def t166425 : CertTree := (.conflictDup 1 3 7 9)
theorem t166425_ok : checkTreeNode 11 72 12 [1,4,11,0,0,3,6,7,8,2] [] [] t166425 = true := by
  decide +kernel
def t166424 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t166424_ok : checkTreeNode 11 72 12 [1,4,0,0,0,3,6,7,8,2] [11] [] t166424 = true := by
  decide +kernel
def t166423 : CertTree := (.branch false t195204 [(2,t195205),(8,t195206)])
theorem t166423_ok : checkTreeNode 11 72 12 [1,4,0,10,8,3,6,7,0,2] [] [] t166423 = true := by
  dsimp only [t166423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195204_ok,t195205_ok,t195206_ok]
  decide +kernel
def t166422 : CertTree := (.branch false t195201 [(3,t195202),(8,t195203)])
theorem t166422_ok : checkTreeNode 11 72 12 [1,4,10,0,8,3,6,7,0,2] [] [] t166422 = true := by
  dsimp only [t166422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195201_ok,t195202_ok,t195203_ok]
  decide +kernel
def t166421 : CertTree := (.conflictDup 3 5 7 10)
theorem t166421_ok : checkTreeNode 11 72 12 [1,4,0,8,11,3,6,7,10,2] [] [] t166421 = true := by
  decide +kernel
def t166420 : CertTree := (.conflictDup 2 4 7 10)
theorem t166420_ok : checkTreeNode 11 72 12 [1,4,11,8,0,3,6,7,10,2] [] [] t166420 = true := by
  decide +kernel
def t166419 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166419_ok : checkTreeNode 11 72 12 [1,4,0,8,0,3,6,7,10,2] [11] [] t166419 = true := by
  decide +kernel
def t166418 : CertTree := (.conflictDup 6 8 8 10)
theorem t166418_ok : checkTreeNode 11 72 12 [1,4,10,8,0,3,6,7,11,2] [] [] t166418 = true := by
  decide +kernel
def t166417 : CertTree := (.conflictDup 1 3 4 6)
theorem t166417_ok : checkTreeNode 11 72 12 [1,4,10,8,11,3,6,7,0,2] [] [] t166417 = true := by
  decide +kernel
def t166416 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t166416_ok : checkTreeNode 11 72 12 [1,4,10,8,0,3,6,7,0,2] [11] [] t166416 = true := by
  decide +kernel
def t166415 : CertTree := (.branch false t195198 [(2,t195199),(3,t195200)])
theorem t166415_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,6,8,11,2] [] [] t166415 = true := by
  dsimp only [t166415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195198_ok,t195199_ok,t195200_ok]
  decide +kernel
def t166414 : CertTree := (.branch false t195195 [(2,t195196),(8,t195197)])
theorem t166414_ok : checkTreeNode 11 72 12 [1,4,0,11,7,3,6,8,0,2] [] [] t166414 = true := by
  dsimp only [t166414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195195_ok,t195196_ok,t195197_ok]
  decide +kernel
def t166413 : CertTree := (.conflictDup 0 3 4 7)
theorem t166413_ok : checkTreeNode 11 72 12 [1,4,11,0,7,3,6,8,0,2] [] [] t166413 = true := by
  decide +kernel
def t166412 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t166412_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,6,8,0,2] [11] [] t166412 = true := by
  decide +kernel
def t166411 : CertTree := (.branch false t195192 [(2,t195193),(7,t195194)])
theorem t166411_ok : checkTreeNode 11 72 12 [1,4,0,8,7,3,6,0,11,2] [] [] t166411 = true := by
  dsimp only [t166411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195192_ok,t195193_ok,t195194_ok]
  decide +kernel
def t166410 : CertTree := (.branch false t195189 [(2,t195190),(8,t195191)])
theorem t166410_ok : checkTreeNode 11 72 12 [1,4,0,8,7,3,6,11,0,2] [] [] t166410 = true := by
  dsimp only [t166410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195189_ok,t195190_ok,t195191_ok]
  decide +kernel
def t166409 : CertTree := (.conflictDup 0 3 4 7)
theorem t166409_ok : checkTreeNode 11 72 12 [1,4,11,8,7,3,6,0,0,2] [] [] t166409 = true := by
  decide +kernel
def t166408 : CertTree := (.dual 8 [(1,p 0x1554a41c420c2c418820c2),(1,p 0x54842018c6)] [])
theorem t166408_ok : checkTreeNode 11 72 12 [1,4,0,8,7,3,6,0,0,2] [11] [] t166408 = true := by
  decide +kernel
def t166407 : CertTree := (.conflictDup 0 3 8 10)
theorem t166407_ok : checkTreeNode 11 72 12 [1,4,8,0,7,3,6,0,11,2] [] [] t166407 = true := by
  decide +kernel
def t166406 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t166406_ok : checkTreeNode 11 72 12 [1,4,8,0,7,3,6,11,0,2] [] [] t166406 = true := by
  decide +kernel
def t166405 : CertTree := (.advance 1 3 t195188)
theorem t166405_ok : checkTreeNode 11 72 12 [1,4,8,11,7,3,6,0,0,2] [] [] t166405 = true := by
  dsimp only [t166405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195188_ok]
  decide +kernel
def t166404 : CertTree := (.dual 8 [(1,p 0x2aa94838841868a41842082102),(1,p 0x5484202108)] [])
theorem t166404_ok : checkTreeNode 11 72 12 [1,4,8,0,7,3,6,0,0,2] [11] [] t166404 = true := by
  decide +kernel
def t166403 : CertTree := (.branch false t195185 [(2,t195186),(4,t195187)])
theorem t166403_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,6,11,8,2] [] [] t166403 = true := by
  dsimp only [t166403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195185_ok,t195186_ok,t195187_ok]
  decide +kernel
def t166402 : CertTree := (.branch false t195182 [(2,t195183),(7,t195184)])
theorem t166402_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,6,0,8,2] [] [] t166402 = true := by
  dsimp only [t166402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195182_ok,t195183_ok,t195184_ok]
  decide +kernel
def t166401 : CertTree := (.branch false t195179 [(4,t195180),(7,t195181)])
theorem t166401_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,6,0,8,2] [] [] t166401 = true := by
  dsimp only [t166401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195179_ok,t195180_ok,t195181_ok]
  decide +kernel
def t166400 : CertTree := (.branch false t195175 [(2,t195176),(4,t195177),(7,t195178)])
theorem t166400_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,6,0,8,2] [11] [] t166400 = true := by
  dsimp only [t166400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195175_ok,t195176_ok,t195177_ok,t195178_ok]
  decide +kernel
def t166399 : CertTree := (.conflictDup 4 7 7 10)
theorem t166399_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,6,8,10,2] [] [] t166399 = true := by
  decide +kernel
def t166398 : CertTree := (.conflictDup 2 4 7 9)
theorem t166398_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,6,8,10,2] [] [] t166398 = true := by
  decide +kernel
def t166397 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t166397_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,6,8,10,2] [11] [] t166397 = true := by
  decide +kernel
def t166396 : CertTree := (.advance 8 10 t195174)
theorem t166396_ok : checkTreeNode 11 72 12 [1,4,0,7,8,3,6,0,10,2] [] [] t166396 = true := by
  dsimp only [t166396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195174_ok]
  decide +kernel
def t166395 : CertTree := (.branch false t195171 [(2,t195172),(8,t195173)])
theorem t166395_ok : checkTreeNode 11 72 12 [1,4,0,7,8,3,6,10,0,2] [] [] t166395 = true := by
  dsimp only [t166395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195171_ok,t195172_ok,t195173_ok]
  decide +kernel
def t166394 : CertTree := (.branch false t195168 [(2,t195169),(3,t195170)])
theorem t166394_ok : checkTreeNode 11 72 12 [1,4,0,0,6,3,11,7,8,2] [] [] t166394 = true := by
  dsimp only [t166394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195168_ok,t195169_ok,t195170_ok]
  decide +kernel
def t166393 : CertTree := (.conflictDup 3 5 7 10)
theorem t166393_ok : checkTreeNode 11 72 12 [1,4,0,11,6,3,0,7,8,2] [] [] t166393 = true := by
  decide +kernel
def t166392 : CertTree := (.conflictDup 1 3 7 9)
theorem t166392_ok : checkTreeNode 11 72 12 [1,4,11,0,6,3,0,7,8,2] [] [] t166392 = true := by
  decide +kernel
def t166391 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t166391_ok : checkTreeNode 11 72 12 [1,4,0,0,6,3,0,7,8,2] [11] [] t166391 = true := by
  decide +kernel
def t166390 : CertTree := (.branch false t195165 [(2,t195166),(8,t195167)])
theorem t166390_ok : checkTreeNode 11 72 12 [1,4,0,10,6,3,8,7,0,2] [] [] t166390 = true := by
  dsimp only [t166390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195165_ok,t195166_ok,t195167_ok]
  decide +kernel
def t166389 : CertTree := (.conflictDup 0 3 8 10)
theorem t166389_ok : checkTreeNode 11 72 12 [1,4,8,10,6,3,0,7,11,2] [] [] t166389 = true := by
  decide +kernel
def t166388 : CertTree := (.conflictDup 2 4 6 8)
theorem t166388_ok : checkTreeNode 11 72 12 [1,4,8,10,6,3,11,7,0,2] [] [] t166388 = true := by
  decide +kernel
def t166387 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t166387_ok : checkTreeNode 11 72 12 [1,4,8,10,6,3,0,7,0,2] [11] [] t166387 = true := by
  decide +kernel
def t166386 : CertTree := (.branch false t195162 [(2,t195163),(3,t195164)])
theorem t166386_ok : checkTreeNode 11 72 12 [1,4,0,0,6,3,7,8,11,2] [] [] t166386 = true := by
  dsimp only [t166386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195162_ok,t195163_ok,t195164_ok]
  decide +kernel
def t166385 : CertTree := (.branch false t195159 [(2,t195160),(8,t195161)])
theorem t166385_ok : checkTreeNode 11 72 12 [1,4,0,11,6,3,7,8,0,2] [] [] t166385 = true := by
  dsimp only [t166385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195159_ok,t195160_ok,t195161_ok]
  decide +kernel
def t166384 : CertTree := (.conflictDup 1 3 6 8)
theorem t166384_ok : checkTreeNode 11 72 12 [1,4,11,0,6,3,7,8,0,2] [] [] t166384 = true := by
  decide +kernel
def t166383 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t166383_ok : checkTreeNode 11 72 12 [1,4,0,0,6,3,7,8,0,2] [11] [] t166383 = true := by
  decide +kernel
def t166382 : CertTree := (.branch false t195156 [(2,t195157),(7,t195158)])
theorem t166382_ok : checkTreeNode 11 72 12 [1,4,0,8,6,3,7,0,11,2] [] [] t166382 = true := by
  dsimp only [t166382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195156_ok,t195157_ok,t195158_ok]
  decide +kernel
def t166381 : CertTree := (.branch false t195153 [(2,t195154),(8,t195155)])
theorem t166381_ok : checkTreeNode 11 72 12 [1,4,0,8,6,3,7,11,0,2] [] [] t166381 = true := by
  dsimp only [t166381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195153_ok,t195154_ok,t195155_ok]
  decide +kernel
def t166380 : CertTree := (.conflictDup 0 3 4 7)
theorem t166380_ok : checkTreeNode 11 72 12 [1,4,11,8,6,3,7,0,0,2] [] [] t166380 = true := by
  decide +kernel
def t166379 : CertTree := (.dual 9998 [(571,p 0x2aa94838a418520a34618830c2),(858,p 0x2a52101c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t166379_ok : checkTreeNode 11 72 12 [1,4,0,8,6,3,7,0,0,2] [11] [] t166379 = true := by
  decide +kernel
def t166378 : CertTree := (.conflictDup 0 3 8 10)
theorem t166378_ok : checkTreeNode 11 72 12 [1,4,8,0,6,3,7,0,11,2] [] [] t166378 = true := by
  decide +kernel
def t166377 : CertTree := (.advance 1 3 t195152)
theorem t166377_ok : checkTreeNode 11 72 12 [1,4,8,0,6,3,7,11,0,2] [] [] t166377 = true := by
  dsimp only [t166377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195152_ok]
  decide +kernel
def t166376 : CertTree := (.dual 9 [(1,p 0x2aa928388418420a),(2,p 0x2a4210)] [])
theorem t166376_ok : checkTreeNode 11 72 12 [1,4,8,11,6,3,7,0,0,2] [] [] t166376 = true := by
  decide +kernel
def t166375 : CertTree := (.dual 9998 [(714,p 0x555290714830a41478e41862083102),(715,p 0x2a4a10)] [])
theorem t166375_ok : checkTreeNode 11 72 12 [1,4,8,0,6,3,7,0,0,2] [11] [] t166375 = true := by
  decide +kernel
def t166374 : CertTree := (.branch false t195149 [(2,t195150),(6,t195151)])
theorem t166374_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,0,11,8,2] [] [] t166374 = true := by
  dsimp only [t166374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195149_ok,t195150_ok,t195151_ok]
  decide +kernel
def t166373 : CertTree := (.branch false t195146 [(2,t195147),(7,t195148)])
theorem t166373_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,11,0,8,2] [] [] t166373 = true := by
  dsimp only [t166373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195146_ok,t195147_ok,t195148_ok]
  decide +kernel
def t166372 : CertTree := (.conflictDup 0 3 3 6)
theorem t166372_ok : checkTreeNode 11 72 12 [1,4,11,7,6,3,0,0,8,2] [] [] t166372 = true := by
  decide +kernel
def t166371 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t166371_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,0,0,8,2] [11] [] t166371 = true := by
  decide +kernel
def t166370 : CertTree := (.conflictDup 4 7 7 10)
theorem t166370_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,11,8,10,2] [] [] t166370 = true := by
  decide +kernel
def t166369 : CertTree := (.conflictDup 2 4 7 9)
theorem t166369_ok : checkTreeNode 11 72 12 [1,4,11,7,6,3,0,8,10,2] [] [] t166369 = true := by
  decide +kernel
def t166368 : CertTree := (.dual 12 [(1,p 0xa94730839441c834618830c2)] [])
theorem t166368_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,0,8,10,2] [11] [] t166368 = true := by
  decide +kernel
def t166367 : CertTree := (.conflictDup 3 5 8 10)
theorem t166367_ok : checkTreeNode 11 72 12 [1,4,10,7,6,3,0,8,11,2] [] [] t166367 = true := by
  decide +kernel
def t166366 : CertTree := (.conflictDup 0 4 5 8)
theorem t166366_ok : checkTreeNode 11 72 12 [1,4,10,7,6,3,11,8,0,2] [] [] t166366 = true := by
  decide +kernel
def t166365 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t166365_ok : checkTreeNode 11 72 12 [1,4,10,7,6,3,0,8,0,2] [11] [] t166365 = true := by
  decide +kernel
def t166364 : CertTree := (.advance 8 10 t195145)
theorem t166364_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,8,0,10,2] [] [] t166364 = true := by
  dsimp only [t166364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195145_ok]
  decide +kernel
def t166363 : CertTree := (.branch false t195142 [(2,t195143),(8,t195144)])
theorem t166363_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,8,10,0,2] [] [] t166363 = true := by
  dsimp only [t166363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195142_ok,t195143_ok,t195144_ok]
  decide +kernel
def t166362 : CertTree := (.advance 0 3 t195141)
theorem t166362_ok : checkTreeNode 11 72 12 [1,4,7,0,6,3,10,8,0,2] [] [] t166362 = true := by
  dsimp only [t166362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195141_ok]
  decide +kernel
def t129894 : CertTree := (.branch false t166424 [(2,t166425),(3,t166426),(4,t166427)])
theorem t129894_ok : checkTreeNode 11 72 11 [1,4,0,0,0,3,6,7,8,2] [] [] t129894 = true := by
  dsimp only [t129894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166424_ok,t166425_ok,t166426_ok,t166427_ok]
  decide +kernel
def t129893 : CertTree := (.conflictDup 4 7 7 9)
theorem t129893_ok : checkTreeNode 11 72 11 [1,4,0,0,8,3,6,7,10,2] [] [] t129893 = true := by
  decide +kernel
def t129892 : CertTree := (.advance 4 6 t166423)
theorem t129892_ok : checkTreeNode 11 72 11 [1,4,0,10,8,3,6,7,0,2] [] [] t129892 = true := by
  dsimp only [t129892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166423_ok]
  decide +kernel
def t129891 : CertTree := (.advance 4 6 t166422)
theorem t129891_ok : checkTreeNode 11 72 11 [1,4,10,0,8,3,6,7,0,2] [] [] t129891 = true := by
  dsimp only [t129891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166422_ok]
  decide +kernel
def t129890 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129890_ok : checkTreeNode 11 72 11 [1,4,0,0,8,3,6,7,0,2] [10] [] t129890 = true := by
  decide +kernel
def t129889 : CertTree := (.branch false t166419 [(2,t166420),(4,t166421)])
theorem t129889_ok : checkTreeNode 11 72 11 [1,4,0,8,0,3,6,7,10,2] [] [] t129889 = true := by
  dsimp only [t129889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166419_ok,t166420_ok,t166421_ok]
  decide +kernel
def t129888 : CertTree := (.conflictDup 4 6 6 8)
theorem t129888_ok : checkTreeNode 11 72 11 [1,4,0,8,10,3,6,7,0,2] [] [] t129888 = true := by
  decide +kernel
def t129887 : CertTree := (.branch false t166416 [(4,t166417),(8,t166418)])
theorem t129887_ok : checkTreeNode 11 72 11 [1,4,10,8,0,3,6,7,0,2] [] [] t129887 = true := by
  dsimp only [t129887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166416_ok,t166417_ok,t166418_ok]
  decide +kernel
def t129886 : CertTree := (.dual 5000 [(156,p 0x54a4a0524e292622394834518828c2),(469,p 0x54a4a0524e292622394824418820c2)] [])
theorem t129886_ok : checkTreeNode 11 72 11 [1,4,0,8,0,3,6,7,0,2] [10] [] t129886 = true := by
  decide +kernel
def t129885 : CertTree := (.branch false t166412 [(2,t166413),(3,t166414),(8,t166415)])
theorem t129885_ok : checkTreeNode 11 72 11 [1,4,0,0,7,3,6,8,0,2] [] [] t129885 = true := by
  dsimp only [t129885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166412_ok,t166413_ok,t166414_ok,t166415_ok]
  decide +kernel
def t129884 : CertTree := (.branch false t166408 [(2,t166409),(7,t166410),(8,t166411)])
theorem t129884_ok : checkTreeNode 11 72 11 [1,4,0,8,7,3,6,0,0,2] [] [] t129884 = true := by
  dsimp only [t129884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166408_ok,t166409_ok,t166410_ok,t166411_ok]
  decide +kernel
def t129883 : CertTree := (.branch false t166404 [(3,t166405),(7,t166406),(8,t166407)])
theorem t129883_ok : checkTreeNode 11 72 11 [1,4,8,0,7,3,6,0,0,2] [] [] t129883 = true := by
  dsimp only [t129883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166404_ok,t166405_ok,t166406_ok,t166407_ok]
  decide +kernel
def t129882 : CertTree := (.branch false t166400 [(2,t166401),(4,t166402),(7,t166403)])
theorem t129882_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,6,0,8,2] [] [] t129882 = true := by
  dsimp only [t129882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166400_ok,t166401_ok,t166402_ok,t166403_ok]
  decide +kernel
def t129881 : CertTree := (.branch false t166397 [(2,t166398),(4,t166399)])
theorem t129881_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,6,8,10,2] [] [] t129881 = true := by
  dsimp only [t129881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166397_ok,t166398_ok,t166399_ok]
  decide +kernel
def t129880 : CertTree := (.conflictDup 3 5 5 8)
theorem t129880_ok : checkTreeNode 11 72 11 [1,4,0,7,10,3,6,8,0,2] [] [] t129880 = true := by
  decide +kernel
def t129879 : CertTree := (.conflictDup 1 3 6 8)
theorem t129879_ok : checkTreeNode 11 72 11 [1,4,10,7,0,3,6,8,0,2] [] [] t129879 = true := by
  decide +kernel
def t129878 : CertTree := (.dual 5000 [(156,p 0x54a4a0524e292622394834518828c2),(469,p 0x54a4a0524e292622394824418820c2)] [])
theorem t129878_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,6,8,0,2] [10] [] t129878 = true := by
  decide +kernel
def t129877 : CertTree := (.advance 4 6 t166396)
theorem t129877_ok : checkTreeNode 11 72 11 [1,4,0,7,8,3,6,0,10,2] [] [] t129877 = true := by
  dsimp only [t129877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166396_ok]
  decide +kernel
def t129876 : CertTree := (.advance 4 6 t166395)
theorem t129876_ok : checkTreeNode 11 72 11 [1,4,0,7,8,3,6,10,0,2] [] [] t129876 = true := by
  dsimp only [t129876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166395_ok]
  decide +kernel
def t129875 : CertTree := (.conflictDup 2 4 4 7)
theorem t129875_ok : checkTreeNode 11 72 11 [1,4,10,7,8,3,6,0,0,2] [] [] t129875 = true := by
  decide +kernel
def t129874 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t129874_ok : checkTreeNode 11 72 11 [1,4,0,7,8,3,6,0,0,2] [10] [] t129874 = true := by
  decide +kernel
def t129873 : CertTree := (.conflictDup 1 3 8 10)
theorem t129873_ok : checkTreeNode 11 72 11 [1,4,8,7,0,3,6,0,10,2] [] [] t129873 = true := by
  decide +kernel
def t129872 : CertTree := (.conflictDup 1 4 5 8)
theorem t129872_ok : checkTreeNode 11 72 11 [1,4,8,7,0,3,6,10,0,2] [] [] t129872 = true := by
  decide +kernel
def t129871 : CertTree := (.conflictDup 1 4 4 7)
theorem t129871_ok : checkTreeNode 11 72 11 [1,4,8,7,10,3,6,0,0,2] [] [] t129871 = true := by
  decide +kernel
def t129870 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3c62902946),(1,p 0x548420314a)] [])
theorem t129870_ok : checkTreeNode 11 72 11 [1,4,8,7,0,3,6,0,0,2] [10] [] t129870 = true := by
  decide +kernel
def t129869 : CertTree := (.conflictDup 0 3 8 10)
theorem t129869_ok : checkTreeNode 11 72 11 [1,4,7,0,0,3,6,8,10,2] [] [] t129869 = true := by
  decide +kernel
def t129868 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t129868_ok : checkTreeNode 11 72 11 [1,4,7,0,10,3,6,8,0,2] [] [] t129868 = true := by
  decide +kernel
def t129867 : CertTree := (.conflictDup 2 4 5 8)
theorem t129867_ok : checkTreeNode 11 72 11 [1,4,7,10,0,3,6,8,0,2] [] [] t129867 = true := by
  decide +kernel
def t129866 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t129866_ok : checkTreeNode 11 72 11 [1,4,7,0,0,3,6,8,0,2] [10] [] t129866 = true := by
  decide +kernel
def t129865 : CertTree := (.conflictDup 0 3 8 10)
theorem t129865_ok : checkTreeNode 11 72 11 [1,4,7,8,0,3,6,0,10,2] [] [] t129865 = true := by
  decide +kernel
def t129864 : CertTree := (.conflictDup 1 4 5 8)
theorem t129864_ok : checkTreeNode 11 72 11 [1,4,7,8,0,3,6,10,0,2] [] [] t129864 = true := by
  decide +kernel
def t129863 : CertTree := (.conflictDup 1 4 4 7)
theorem t129863_ok : checkTreeNode 11 72 11 [1,4,7,8,10,3,6,0,0,2] [] [] t129863 = true := by
  decide +kernel
def t129862 : CertTree := (.dual 10005 [(556,p 0x2aa94838a41888e520728c3144),(1111,p 0x2a9908388418394a)] [])
theorem t129862_ok : checkTreeNode 11 72 11 [1,4,7,8,0,3,6,0,0,2] [10] [] t129862 = true := by
  decide +kernel
def t129861 : CertTree := (.branch false t166391 [(2,t166392),(3,t166393),(6,t166394)])
theorem t129861_ok : checkTreeNode 11 72 11 [1,4,0,0,6,3,0,7,8,2] [] [] t129861 = true := by
  dsimp only [t129861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166391_ok,t166392_ok,t166393_ok,t166394_ok]
  decide +kernel
def t129860 : CertTree := (.conflictDup 4 7 7 9)
theorem t129860_ok : checkTreeNode 11 72 11 [1,4,0,0,6,3,8,7,10,2] [] [] t129860 = true := by
  decide +kernel
def t129859 : CertTree := (.advance 5 7 t166390)
theorem t129859_ok : checkTreeNode 11 72 11 [1,4,0,10,6,3,8,7,0,2] [] [] t129859 = true := by
  dsimp only [t129859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166390_ok]
  decide +kernel
def t129858 : CertTree := (.conflictDup 0 3 6 8)
theorem t129858_ok : checkTreeNode 11 72 11 [1,4,10,0,6,3,8,7,0,2] [] [] t129858 = true := by
  decide +kernel
def t129857 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129857_ok : checkTreeNode 11 72 11 [1,4,0,0,6,3,8,7,0,2] [10] [] t129857 = true := by
  decide +kernel
def t129856 : CertTree := (.conflictDup 3 6 7 9)
theorem t129856_ok : checkTreeNode 11 72 11 [1,4,0,8,6,3,0,7,10,2] [] [] t129856 = true := by
  decide +kernel
def t129855 : CertTree := (.conflictDup 3 6 6 8)
theorem t129855_ok : checkTreeNode 11 72 11 [1,4,0,8,6,3,10,7,0,2] [] [] t129855 = true := by
  decide +kernel
def t129854 : CertTree := (.conflictDup 1 3 3 5)
theorem t129854_ok : checkTreeNode 11 72 11 [1,4,10,8,6,3,0,7,0,2] [] [] t129854 = true := by
  decide +kernel
def t129853 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t129853_ok : checkTreeNode 11 72 11 [1,4,0,8,6,3,0,7,0,2] [10] [] t129853 = true := by
  decide +kernel
def t129852 : CertTree := (.conflictDup 1 3 8 10)
theorem t129852_ok : checkTreeNode 11 72 11 [1,4,8,0,6,3,0,7,10,2] [] [] t129852 = true := by
  decide +kernel
def t129851 : CertTree := (.conflictDup 0 3 5 7)
theorem t129851_ok : checkTreeNode 11 72 11 [1,4,8,0,6,3,10,7,0,2] [] [] t129851 = true := by
  decide +kernel
def t129850 : CertTree := (.branch false t166387 [(6,t166388),(8,t166389)])
theorem t129850_ok : checkTreeNode 11 72 11 [1,4,8,10,6,3,0,7,0,2] [] [] t129850 = true := by
  dsimp only [t129850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166387_ok,t166388_ok,t166389_ok]
  decide +kernel
def t129849 : CertTree := (.dual 8 [(1,p 0x54a4a0890730739468841842082102),(1,p 0x52523c73982108),(1,p 0x14948739c2108)] [])
theorem t129849_ok : checkTreeNode 11 72 11 [1,4,8,0,6,3,0,7,0,2] [10] [] t129849 = true := by
  decide +kernel
def t129848 : CertTree := (.branch false t166383 [(2,t166384),(3,t166385),(8,t166386)])
theorem t129848_ok : checkTreeNode 11 72 11 [1,4,0,0,6,3,7,8,0,2] [] [] t129848 = true := by
  dsimp only [t129848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166383_ok,t166384_ok,t166385_ok,t166386_ok]
  decide +kernel
def t129847 : CertTree := (.branch false t166379 [(2,t166380),(7,t166381),(8,t166382)])
theorem t129847_ok : checkTreeNode 11 72 11 [1,4,0,8,6,3,7,0,0,2] [] [] t129847 = true := by
  dsimp only [t129847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166379_ok,t166380_ok,t166381_ok,t166382_ok]
  decide +kernel
def t129846 : CertTree := (.branch false t166375 [(3,t166376),(7,t166377),(8,t166378)])
theorem t129846_ok : checkTreeNode 11 72 11 [1,4,8,0,6,3,7,0,0,2] [] [] t129846 = true := by
  dsimp only [t129846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166375_ok,t166376_ok,t166377_ok,t166378_ok]
  decide +kernel
def t129845 : CertTree := (.branch false t166371 [(2,t166372),(6,t166373),(7,t166374)])
theorem t129845_ok : checkTreeNode 11 72 11 [1,4,0,7,6,3,0,0,8,2] [] [] t129845 = true := by
  dsimp only [t129845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166371_ok,t166372_ok,t166373_ok,t166374_ok]
  decide +kernel
def t129844 : CertTree := (.branch false t166368 [(2,t166369),(6,t166370)])
theorem t129844_ok : checkTreeNode 11 72 11 [1,4,0,7,6,3,0,8,10,2] [] [] t129844 = true := by
  dsimp only [t129844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166368_ok,t166369_ok,t166370_ok]
  decide +kernel
def t129843 : CertTree := (.conflictDup 3 5 5 7)
theorem t129843_ok : checkTreeNode 11 72 11 [1,4,0,7,6,3,10,8,0,2] [] [] t129843 = true := by
  decide +kernel
def t129842 : CertTree := (.branch false t166365 [(6,t166366),(8,t166367)])
theorem t129842_ok : checkTreeNode 11 72 11 [1,4,10,7,6,3,0,8,0,2] [] [] t129842 = true := by
  dsimp only [t129842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166365_ok,t166366_ok,t166367_ok]
  decide +kernel
def t129841 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t129841_ok : checkTreeNode 11 72 11 [1,4,0,7,6,3,0,8,0,2] [10] [] t129841 = true := by
  decide +kernel
def t129840 : CertTree := (.advance 5 7 t166364)
theorem t129840_ok : checkTreeNode 11 72 11 [1,4,0,7,6,3,8,0,10,2] [] [] t129840 = true := by
  dsimp only [t129840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166364_ok]
  decide +kernel
def t129839 : CertTree := (.advance 5 7 t166363)
theorem t129839_ok : checkTreeNode 11 72 11 [1,4,0,7,6,3,8,10,0,2] [] [] t129839 = true := by
  dsimp only [t129839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166363_ok]
  decide +kernel
def t129838 : CertTree := (.conflictDup 2 4 4 7)
theorem t129838_ok : checkTreeNode 11 72 11 [1,4,10,7,6,3,8,0,0,2] [] [] t129838 = true := by
  decide +kernel
def t129837 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t129837_ok : checkTreeNode 11 72 11 [1,4,0,7,6,3,8,0,0,2] [10] [] t129837 = true := by
  decide +kernel
def t129836 : CertTree := (.conflictDup 0 3 8 10)
theorem t129836_ok : checkTreeNode 11 72 11 [1,4,7,0,6,3,0,8,10,2] [] [] t129836 = true := by
  decide +kernel
def t129835 : CertTree := (.advance 1 3 t166362)
theorem t129835_ok : checkTreeNode 11 72 11 [1,4,7,0,6,3,10,8,0,2] [] [] t129835 = true := by
  dsimp only [t129835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166362_ok]
  decide +kernel
def t129834 : CertTree := (.dual 10 [(2,p 0x2a525044839839ca),(1,p 0x5252)] [])
theorem t129834_ok : checkTreeNode 11 72 11 [1,4,7,10,6,3,0,8,0,2] [] [] t129834 = true := by
  decide +kernel
def t129833 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2106),(1666,p 0x14948739c2908)] [])
theorem t129833_ok : checkTreeNode 11 72 11 [1,4,7,0,6,3,0,8,0,2] [10] [] t129833 = true := by
  decide +kernel
def t90284 : CertTree := (.advance 8 10 t129894)
theorem t90284_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,6,7,8,2] [] [] t90284 = true := by
  dsimp only [t90284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129894_ok]
  decide +kernel
def t90283 : CertTree := (.branch false t129890 [(2,t129891),(3,t129892),(8,t129893)])
theorem t90283_ok : checkTreeNode 11 72 10 [1,4,0,0,8,3,6,7,0,2] [] [] t90283 = true := by
  dsimp only [t90283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129890_ok,t129891_ok,t129892_ok,t129893_ok]
  decide +kernel
def t90282 : CertTree := (.branch false t129886 [(2,t129887),(4,t129888),(8,t129889)])
theorem t90282_ok : checkTreeNode 11 72 10 [1,4,0,8,0,3,6,7,0,2] [] [] t90282 = true := by
  dsimp only [t90282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129886_ok,t129887_ok,t129888_ok,t129889_ok]
  decide +kernel
def t90281 : CertTree := (.advance 4 6 t129885)
theorem t90281_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,6,8,0,2] [] [] t90281 = true := by
  dsimp only [t90281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129885_ok]
  decide +kernel
def t90280 : CertTree := (.advance 4 6 t129884)
theorem t90280_ok : checkTreeNode 11 72 10 [1,4,0,8,7,3,6,0,0,2] [] [] t90280 = true := by
  dsimp only [t90280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129884_ok]
  decide +kernel
def t90279 : CertTree := (.advance 4 6 t129883)
theorem t90279_ok : checkTreeNode 11 72 10 [1,4,8,0,7,3,6,0,0,2] [] [] t90279 = true := by
  dsimp only [t90279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129883_ok]
  decide +kernel
def t90278 : CertTree := (.advance 8 10 t129882)
theorem t90278_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,6,0,8,2] [] [] t90278 = true := by
  dsimp only [t90278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129882_ok]
  decide +kernel
def t90277 : CertTree := (.branch false t129878 [(2,t129879),(4,t129880),(8,t129881)])
theorem t90277_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,6,8,0,2] [] [] t90277 = true := by
  dsimp only [t90277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129878_ok,t129879_ok,t129880_ok,t129881_ok]
  decide +kernel
def t90276 : CertTree := (.branch false t129874 [(2,t129875),(7,t129876),(8,t129877)])
theorem t90276_ok : checkTreeNode 11 72 10 [1,4,0,7,8,3,6,0,0,2] [] [] t90276 = true := by
  dsimp only [t90276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129874_ok,t129875_ok,t129876_ok,t129877_ok]
  decide +kernel
def t90275 : CertTree := (.branch false t129870 [(4,t129871),(7,t129872),(8,t129873)])
theorem t90275_ok : checkTreeNode 11 72 10 [1,4,8,7,0,3,6,0,0,2] [] [] t90275 = true := by
  dsimp only [t90275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129870_ok,t129871_ok,t129872_ok,t129873_ok]
  decide +kernel
def t90274 : CertTree := (.branch false t129866 [(3,t129867),(4,t129868),(8,t129869)])
theorem t90274_ok : checkTreeNode 11 72 10 [1,4,7,0,0,3,6,8,0,2] [] [] t90274 = true := by
  dsimp only [t90274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129866_ok,t129867_ok,t129868_ok,t129869_ok]
  decide +kernel
def t90273 : CertTree := (.branch false t129862 [(4,t129863),(7,t129864),(8,t129865)])
theorem t90273_ok : checkTreeNode 11 72 10 [1,4,7,8,0,3,6,0,0,2] [] [] t90273 = true := by
  dsimp only [t90273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129862_ok,t129863_ok,t129864_ok,t129865_ok]
  decide +kernel
def t90272 : CertTree := (.advance 8 10 t129861)
theorem t90272_ok : checkTreeNode 11 72 10 [1,4,0,0,6,3,0,7,8,2] [] [] t90272 = true := by
  dsimp only [t90272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129861_ok]
  decide +kernel
def t90271 : CertTree := (.branch false t129857 [(2,t129858),(3,t129859),(8,t129860)])
theorem t90271_ok : checkTreeNode 11 72 10 [1,4,0,0,6,3,8,7,0,2] [] [] t90271 = true := by
  dsimp only [t90271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129857_ok,t129858_ok,t129859_ok,t129860_ok]
  decide +kernel
def t90270 : CertTree := (.branch false t129853 [(2,t129854),(6,t129855),(8,t129856)])
theorem t90270_ok : checkTreeNode 11 72 10 [1,4,0,8,6,3,0,7,0,2] [] [] t90270 = true := by
  dsimp only [t90270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129853_ok,t129854_ok,t129855_ok,t129856_ok]
  decide +kernel
def t90269 : CertTree := (.branch false t129849 [(3,t129850),(6,t129851),(8,t129852)])
theorem t90269_ok : checkTreeNode 11 72 10 [1,4,8,0,6,3,0,7,0,2] [] [] t90269 = true := by
  dsimp only [t90269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129849_ok,t129850_ok,t129851_ok,t129852_ok]
  decide +kernel
def t90268 : CertTree := (.advance 5 7 t129848)
theorem t90268_ok : checkTreeNode 11 72 10 [1,4,0,0,6,3,7,8,0,2] [] [] t90268 = true := by
  dsimp only [t90268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129848_ok]
  decide +kernel
def t90267 : CertTree := (.advance 5 7 t129847)
theorem t90267_ok : checkTreeNode 11 72 10 [1,4,0,8,6,3,7,0,0,2] [] [] t90267 = true := by
  dsimp only [t90267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129847_ok]
  decide +kernel
def t90266 : CertTree := (.advance 5 7 t129846)
theorem t90266_ok : checkTreeNode 11 72 10 [1,4,8,0,6,3,7,0,0,2] [] [] t90266 = true := by
  dsimp only [t90266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129846_ok]
  decide +kernel
def t90265 : CertTree := (.advance 8 10 t129845)
theorem t90265_ok : checkTreeNode 11 72 10 [1,4,0,7,6,3,0,0,8,2] [] [] t90265 = true := by
  dsimp only [t90265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129845_ok]
  decide +kernel
def t90264 : CertTree := (.branch false t129841 [(2,t129842),(6,t129843),(8,t129844)])
theorem t90264_ok : checkTreeNode 11 72 10 [1,4,0,7,6,3,0,8,0,2] [] [] t90264 = true := by
  dsimp only [t90264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129841_ok,t129842_ok,t129843_ok,t129844_ok]
  decide +kernel
def t90263 : CertTree := (.branch false t129837 [(2,t129838),(7,t129839),(8,t129840)])
theorem t90263_ok : checkTreeNode 11 72 10 [1,4,0,7,6,3,8,0,0,2] [] [] t90263 = true := by
  dsimp only [t90263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129837_ok,t129838_ok,t129839_ok,t129840_ok]
  decide +kernel
def t90262 : CertTree := (.branch false t129833 [(3,t129834),(6,t129835),(8,t129836)])
theorem t90262_ok : checkTreeNode 11 72 10 [1,4,7,0,6,3,0,8,0,2] [] [] t90262 = true := by
  dsimp only [t90262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129833_ok,t129834_ok,t129835_ok,t129836_ok]
  decide +kernel
def t54420 : CertTree := (.advance 5 7 t90284)
theorem t54420_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,6,7,8,2] [] [] t54420 = true := by
  dsimp only [t54420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90284_ok]
  decide +kernel
def t54419 : CertTree := (.advance 5 7 t90283)
theorem t54419_ok : checkTreeNode 11 72 9 [1,4,0,0,8,3,6,7,0,2] [] [] t54419 = true := by
  dsimp only [t54419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90283_ok]
  decide +kernel
def t54418 : CertTree := (.advance 5 7 t90282)
theorem t54418_ok : checkTreeNode 11 72 9 [1,4,0,8,0,3,6,7,0,2] [] [] t54418 = true := by
  dsimp only [t54418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90282_ok]
  decide +kernel
def t54417 : CertTree := (.conflictDup 0 3 6 8)
theorem t54417_ok : checkTreeNode 11 72 9 [1,4,8,0,0,3,6,7,0,2] [] [] t54417 = true := by
  decide +kernel
def t54416 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t54416_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,6,7,0,2] [8] [] t54416 = true := by
  decide +kernel
def t54415 : CertTree := (.conflictDup 4 6 8 10)
theorem t54415_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,6,0,8,2] [] [] t54415 = true := by
  decide +kernel
def t54414 : CertTree := (.advance 5 7 t90281)
theorem t54414_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,6,8,0,2] [] [] t54414 = true := by
  dsimp only [t54414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90281_ok]
  decide +kernel
def t54413 : CertTree := (.advance 5 7 t90280)
theorem t54413_ok : checkTreeNode 11 72 9 [1,4,0,8,7,3,6,0,0,2] [] [] t54413 = true := by
  dsimp only [t54413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90280_ok]
  decide +kernel
def t54412 : CertTree := (.advance 5 7 t90279)
theorem t54412_ok : checkTreeNode 11 72 9 [1,4,8,0,7,3,6,0,0,2] [] [] t54412 = true := by
  dsimp only [t54412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90279_ok]
  decide +kernel
def t54411 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t54411_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,6,0,0,2] [8] [] t54411 = true := by
  decide +kernel
def t54410 : CertTree := (.advance 5 7 t90278)
theorem t54410_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,6,0,8,2] [] [] t54410 = true := by
  dsimp only [t54410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90278_ok]
  decide +kernel
def t54409 : CertTree := (.advance 5 7 t90277)
theorem t54409_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,6,8,0,2] [] [] t54409 = true := by
  dsimp only [t54409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90277_ok]
  decide +kernel
def t54408 : CertTree := (.advance 5 7 t90276)
theorem t54408_ok : checkTreeNode 11 72 9 [1,4,0,7,8,3,6,0,0,2] [] [] t54408 = true := by
  dsimp only [t54408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90276_ok]
  decide +kernel
def t54407 : CertTree := (.advance 5 7 t90275)
theorem t54407_ok : checkTreeNode 11 72 9 [1,4,8,7,0,3,6,0,0,2] [] [] t54407 = true := by
  dsimp only [t54407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90275_ok]
  decide +kernel
def t54406 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t54406_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,6,0,0,2] [8] [] t54406 = true := by
  decide +kernel
def t54405 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t54405_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,6,0,8,2] [] [] t54405 = true := by
  decide +kernel
def t54404 : CertTree := (.advance 5 7 t90274)
theorem t54404_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,6,8,0,2] [] [] t54404 = true := by
  dsimp only [t54404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90274_ok]
  decide +kernel
def t54403 : CertTree := (.conflictDup 1 3 4 6)
theorem t54403_ok : checkTreeNode 11 72 9 [1,4,7,0,8,3,6,0,0,2] [] [] t54403 = true := by
  decide +kernel
def t54402 : CertTree := (.advance 5 7 t90273)
theorem t54402_ok : checkTreeNode 11 72 9 [1,4,7,8,0,3,6,0,0,2] [] [] t54402 = true := by
  dsimp only [t54402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90273_ok]
  decide +kernel
def t54401 : CertTree := (.dual 8 [(1,p 0xaaa520e21061e68a41842082102),(1,p 0x1521081a2108)] [])
theorem t54401_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,6,0,0,2] [8] [] t54401 = true := by
  decide +kernel
def t54400 : CertTree := (.advance 4 6 t90272)
theorem t54400_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,0,7,8,2] [] [] t54400 = true := by
  dsimp only [t54400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90272_ok]
  decide +kernel
def t54399 : CertTree := (.advance 4 6 t90271)
theorem t54399_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,8,7,0,2] [] [] t54399 = true := by
  dsimp only [t54399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90271_ok]
  decide +kernel
def t54398 : CertTree := (.advance 4 6 t90270)
theorem t54398_ok : checkTreeNode 11 72 9 [1,4,0,8,6,3,0,7,0,2] [] [] t54398 = true := by
  dsimp only [t54398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90270_ok]
  decide +kernel
def t54397 : CertTree := (.advance 4 6 t90269)
theorem t54397_ok : checkTreeNode 11 72 9 [1,4,8,0,6,3,0,7,0,2] [] [] t54397 = true := by
  dsimp only [t54397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90269_ok]
  decide +kernel
def t54396 : CertTree := (.dual 4 [(1,p 0xa9494111ce60e728d24318818c2)] [])
theorem t54396_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,0,7,0,2] [8] [] t54396 = true := by
  decide +kernel
def t54395 : CertTree := (.conflictDup 5 7 8 10)
theorem t54395_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,7,0,8,2] [] [] t54395 = true := by
  decide +kernel
def t54394 : CertTree := (.advance 4 6 t90268)
theorem t54394_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,7,8,0,2] [] [] t54394 = true := by
  dsimp only [t54394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90268_ok]
  decide +kernel
def t54393 : CertTree := (.advance 4 6 t90267)
theorem t54393_ok : checkTreeNode 11 72 9 [1,4,0,8,6,3,7,0,0,2] [] [] t54393 = true := by
  dsimp only [t54393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90267_ok]
  decide +kernel
def t54392 : CertTree := (.advance 4 6 t90266)
theorem t54392_ok : checkTreeNode 11 72 9 [1,4,8,0,6,3,7,0,0,2] [] [] t54392 = true := by
  dsimp only [t54392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90266_ok]
  decide +kernel
def t54391 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t54391_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,7,0,0,2] [8] [] t54391 = true := by
  decide +kernel
def t54390 : CertTree := (.advance 4 6 t90265)
theorem t54390_ok : checkTreeNode 11 72 9 [1,4,0,7,6,3,0,0,8,2] [] [] t54390 = true := by
  dsimp only [t54390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90265_ok]
  decide +kernel
def t54389 : CertTree := (.advance 4 6 t90264)
theorem t54389_ok : checkTreeNode 11 72 9 [1,4,0,7,6,3,0,8,0,2] [] [] t54389 = true := by
  dsimp only [t54389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90264_ok]
  decide +kernel
def t54388 : CertTree := (.advance 4 6 t90263)
theorem t54388_ok : checkTreeNode 11 72 9 [1,4,0,7,6,3,8,0,0,2] [] [] t54388 = true := by
  dsimp only [t54388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90263_ok]
  decide +kernel
def t54387 : CertTree := (.conflictDup 0 3 3 5)
theorem t54387_ok : checkTreeNode 11 72 9 [1,4,8,7,6,3,0,0,0,2] [] [] t54387 = true := by
  decide +kernel
def t54386 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t54386_ok : checkTreeNode 11 72 9 [1,4,0,7,6,3,0,0,0,2] [8] [] t54386 = true := by
  decide +kernel
def t54385 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t54385_ok : checkTreeNode 11 72 9 [1,4,7,0,6,3,0,0,8,2] [] [] t54385 = true := by
  decide +kernel
def t54384 : CertTree := (.advance 4 6 t90262)
theorem t54384_ok : checkTreeNode 11 72 9 [1,4,7,0,6,3,0,8,0,2] [] [] t54384 = true := by
  dsimp only [t54384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90262_ok]
  decide +kernel
def t54383 : CertTree := (.conflictDup 1 3 5 7)
theorem t54383_ok : checkTreeNode 11 72 9 [1,4,7,0,6,3,8,0,0,2] [] [] t54383 = true := by
  decide +kernel
def t54382 : CertTree := (.dual 10001 [(1667,p 0x55544839839ca),(1666,p 0xaa239ce)] [])
theorem t54382_ok : checkTreeNode 11 72 9 [1,4,7,8,6,3,0,0,0,2] [] [] t54382 = true := by
  decide +kernel
def t54381 : CertTree := (.dual 8 [(1,p 0x55544739858a41842082102),(1,p 0x154511ce6122106),(2,p 0x9a239ce)] [])
theorem t54381_ok : checkTreeNode 11 72 9 [1,4,7,0,6,3,0,0,0,2] [8] [] t54381 = true := by
  decide +kernel
def t27960 : CertTree := (.conflictDup 5 7 8 10)
theorem t27960_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,6,0,7,2] [] [] t27960 = true := by
  decide +kernel
def t27959 : CertTree := (.branch false t54416 [(2,t54417),(3,t54418),(4,t54419),(8,t54420)])
theorem t27959_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,6,7,0,2] [] [] t27959 = true := by
  dsimp only [t27959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54416_ok,t54417_ok,t54418_ok,t54419_ok,t54420_ok]
  decide +kernel
def t27958 : CertTree := (.branch false t54411 [(2,t54412),(3,t54413),(7,t54414),(8,t54415)])
theorem t27958_ok : checkTreeNode 11 72 8 [1,4,0,0,7,3,6,0,0,2] [] [] t27958 = true := by
  dsimp only [t27958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54411_ok,t54412_ok,t54413_ok,t54414_ok,t54415_ok]
  decide +kernel
def t27957 : CertTree := (.branch false t54406 [(2,t54407),(4,t54408),(7,t54409),(8,t54410)])
theorem t27957_ok : checkTreeNode 11 72 8 [1,4,0,7,0,3,6,0,0,2] [] [] t27957 = true := by
  dsimp only [t27957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54406_ok,t54407_ok,t54408_ok,t54409_ok,t54410_ok]
  decide +kernel
def t27956 : CertTree := (.branch false t54401 [(3,t54402),(4,t54403),(7,t54404),(8,t54405)])
theorem t27956_ok : checkTreeNode 11 72 8 [1,4,7,0,0,3,6,0,0,2] [] [] t27956 = true := by
  dsimp only [t27956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54401_ok,t54402_ok,t54403_ok,t54404_ok,t54405_ok]
  decide +kernel
def t27955 : CertTree := (.dual 10000 [(1154,p 0x1554a41c420c3cf24418820c2),(384,p 0xaa2420e3cb1c318818c2),(385,p 0x2a42103491c318818c2),(769,p 0x54842059218c6)] [])
theorem t27955_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,6,0,0,2] [7] [] t27955 = true := by
  decide +kernel
def t27954 : CertTree := (.conflictDup 4 6 8 10)
theorem t27954_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,0,7,2] [] [] t27954 = true := by
  decide +kernel
def t27953 : CertTree := (.branch false t54396 [(2,t54397),(3,t54398),(6,t54399),(8,t54400)])
theorem t27953_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,7,0,2] [] [] t27953 = true := by
  dsimp only [t27953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54396_ok,t54397_ok,t54398_ok,t54399_ok,t54400_ok]
  decide +kernel
def t27952 : CertTree := (.branch false t54391 [(2,t54392),(3,t54393),(7,t54394),(8,t54395)])
theorem t27952_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,7,0,0,2] [] [] t27952 = true := by
  dsimp only [t27952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54391_ok,t54392_ok,t54393_ok,t54394_ok,t54395_ok]
  decide +kernel
def t27951 : CertTree := (.branch false t54386 [(2,t54387),(6,t54388),(7,t54389),(8,t54390)])
theorem t27951_ok : checkTreeNode 11 72 8 [1,4,0,7,6,3,0,0,0,2] [] [] t27951 = true := by
  dsimp only [t27951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54386_ok,t54387_ok,t54388_ok,t54389_ok,t54390_ok]
  decide +kernel
def t27950 : CertTree := (.branch false t54381 [(3,t54382),(6,t54383),(7,t54384),(8,t54385)])
theorem t27950_ok : checkTreeNode 11 72 8 [1,4,7,0,6,3,0,0,0,2] [] [] t27950 = true := by
  dsimp only [t27950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54381_ok,t54382_ok,t54383_ok,t54384_ok,t54385_ok]
  decide +kernel
def t27949 : CertTree := (.dual 4 [(1,p 0x155511ce60e728d24318818c2)] [])
theorem t27949_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,0,0,2] [7] [] t27949 = true := by
  decide +kernel
def t11581 : CertTree := (.branch false t27955 [(2,t27956),(3,t27957),(4,t27958),(7,t27959),(8,t27960)])
theorem t11581_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,6,0,0,2] [] [] t11581 = true := by
  dsimp only [t11581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27955_ok,t27956_ok,t27957_ok,t27958_ok,t27959_ok,t27960_ok]
  decide +kernel
def t11580 : CertTree := (.branch false t27949 [(2,t27950),(3,t27951),(6,t27952),(7,t27953),(8,t27954)])
theorem t11580_ok : checkTreeNode 11 72 7 [1,4,0,0,6,3,0,0,0,2] [] [] t11580 = true := by
  dsimp only [t11580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27949_ok,t27950_ok,t27951_ok,t27952_ok,t27953_ok,t27954_ok]
  decide +kernel
end Pure11L72
