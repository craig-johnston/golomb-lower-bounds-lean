import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208895 : CertTree := (.conflictDup 3 7 7 11)
theorem t208895_ok : checkTreeNode 12 85 16 [1,0,6,7,10,8,4,15,9,2,3] [] [] t208895 = true := by
  decide +kernel
def t208894 : CertTree := (.conflictDup 0 3 4 7)
theorem t208894_ok : checkTreeNode 12 85 16 [1,15,6,7,10,8,4,0,9,2,3] [] [] t208894 = true := by
  decide +kernel
def t208893 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t208893_ok : checkTreeNode 12 85 16 [1,0,6,7,10,8,4,0,9,2,3] [15] [] t208893 = true := by
  decide +kernel
def t208884 : CertTree := (.conflictDup 5 8 8 10)
theorem t208884_ok : checkTreeNode 12 85 16 [1,8,10,14,12,4,7,6,15,2,3] [] [] t208884 = true := by
  decide +kernel
def t208883 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208883_ok : checkTreeNode 12 85 16 [1,8,10,14,12,4,7,6,0,2,3] [15] [] t208883 = true := by
  decide +kernel
def t203876 : CertTree := (.conflictDup 0 3 8 10)
theorem t203876_ok : checkTreeNode 12 85 15 [1,9,6,7,11,0,4,8,14,2,3] [] [] t203876 = true := by
  decide +kernel
def t203875 : CertTree := (.conflictDup 3 5 5 7)
theorem t203875_ok : checkTreeNode 12 85 15 [1,9,6,7,11,14,4,8,0,2,3] [] [] t203875 = true := by
  decide +kernel
def t203874 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203874_ok : checkTreeNode 12 85 15 [1,9,6,7,11,0,4,8,0,2,3] [14] [] t203874 = true := by
  decide +kernel
def t203873 : CertTree := (.branch false t208893 [(1,t208894),(7,t208895)])
theorem t203873_ok : checkTreeNode 12 85 15 [1,0,6,7,10,8,4,0,9,2,3] [] [] t203873 = true := by
  dsimp only [t203873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208893_ok,t208894_ok,t208895_ok]
  decide +kernel
def t203840 : CertTree := (.conflictDup 0 3 7 10)
theorem t203840_ok : checkTreeNode 12 85 15 [1,9,12,8,0,4,7,6,14,2,3] [] [] t203840 = true := by
  decide +kernel
def t203839 : CertTree := (.conflictDup 0 3 3 5)
theorem t203839_ok : checkTreeNode 12 85 15 [1,9,12,8,14,4,7,6,0,2,3] [] [] t203839 = true := by
  decide +kernel
def t203838 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203838_ok : checkTreeNode 12 85 15 [1,9,12,8,0,4,7,6,0,2,3] [14] [] t203838 = true := by
  decide +kernel
def t203837 : CertTree := (.conflictDup 2 4 7 10)
theorem t203837_ok : checkTreeNode 12 85 15 [1,8,12,10,0,4,7,6,14,2,3] [] [] t203837 = true := by
  decide +kernel
def t203836 : CertTree := (.conflictDup 0 4 4 8)
theorem t203836_ok : checkTreeNode 12 85 15 [1,8,12,10,14,4,7,6,0,2,3] [] [] t203836 = true := by
  decide +kernel
def t203835 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203835_ok : checkTreeNode 12 85 15 [1,8,12,10,0,4,7,6,0,2,3] [14] [] t203835 = true := by
  decide +kernel
def t203834 : CertTree := (.conflictDup 0 3 8 11)
theorem t203834_ok : checkTreeNode 12 85 15 [1,8,10,0,12,4,7,6,14,2,3] [] [] t203834 = true := by
  decide +kernel
def t203833 : CertTree := (.branch false t208883 [(8,t208884)])
theorem t203833_ok : checkTreeNode 12 85 15 [1,8,10,14,12,4,7,6,0,2,3] [] [] t203833 = true := by
  dsimp only [t203833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208883_ok,t208884_ok]
  decide +kernel
def t203832 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203832_ok : checkTreeNode 12 85 15 [1,8,10,0,12,4,7,6,0,2,3] [14] [] t203832 = true := by
  decide +kernel
def t203831 : CertTree := (.conflictDup 0 3 8 11)
theorem t203831_ok : checkTreeNode 12 85 15 [1,8,10,12,0,4,7,6,14,2,3] [] [] t203831 = true := by
  decide +kernel
def t203830 : CertTree := (.conflictDup 0 4 4 8)
theorem t203830_ok : checkTreeNode 12 85 15 [1,8,10,12,14,4,7,6,0,2,3] [] [] t203830 = true := by
  decide +kernel
def t203829 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203829_ok : checkTreeNode 12 85 15 [1,8,10,12,0,4,7,6,0,2,3] [14] [] t203829 = true := by
  decide +kernel
def t191767 : CertTree := (.branch false t203874 [(5,t203875),(8,t203876)])
theorem t191767_ok : checkTreeNode 12 85 14 [1,9,6,7,11,0,4,8,0,2,3] [] [] t191767 = true := by
  dsimp only [t191767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203874_ok,t203875_ok,t203876_ok]
  decide +kernel
def t191766 : CertTree := (.advance 8 11 t203873)
theorem t191766_ok : checkTreeNode 12 85 14 [1,0,6,7,10,8,4,0,9,2,3] [] [] t191766 = true := by
  dsimp only [t191766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203873_ok]
  decide +kernel
def t191666 : CertTree := (.branch false t203838 [(4,t203839),(8,t203840)])
theorem t191666_ok : checkTreeNode 12 85 14 [1,9,12,8,0,4,7,6,0,2,3] [] [] t191666 = true := by
  dsimp only [t191666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203838_ok,t203839_ok,t203840_ok]
  decide +kernel
def t191665 : CertTree := (.branch false t203835 [(4,t203836),(8,t203837)])
theorem t191665_ok : checkTreeNode 12 85 14 [1,8,12,10,0,4,7,6,0,2,3] [] [] t191665 = true := by
  dsimp only [t191665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203835_ok,t203836_ok,t203837_ok]
  decide +kernel
def t191664 : CertTree := (.branch false t203832 [(3,t203833),(8,t203834)])
theorem t191664_ok : checkTreeNode 12 85 14 [1,8,10,0,12,4,7,6,0,2,3] [] [] t191664 = true := by
  dsimp only [t191664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203832_ok,t203833_ok,t203834_ok]
  decide +kernel
def t191663 : CertTree := (.branch false t203829 [(4,t203830),(8,t203831)])
theorem t191663_ok : checkTreeNode 12 85 14 [1,8,10,12,0,4,7,6,0,2,3] [] [] t191663 = true := by
  dsimp only [t191663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203829_ok,t203830_ok,t203831_ok]
  decide +kernel
def t191662 : CertTree := (.conflictDup 5 7 8 11)
theorem t191662_ok : checkTreeNode 12 85 14 [1,9,0,8,7,4,13,6,12,2,3] [] [] t191662 = true := by
  decide +kernel
def t191661 : CertTree := (.conflictDup 0 3 7 11)
theorem t191661_ok : checkTreeNode 12 85 14 [1,9,13,8,7,4,0,6,12,2,3] [] [] t191661 = true := by
  decide +kernel
def t191660 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t191660_ok : checkTreeNode 12 85 14 [1,9,0,8,7,4,0,6,12,2,3] [13] [] t191660 = true := by
  decide +kernel
def t191659 : CertTree := (.conflictDup 6 8 8 11)
theorem t191659_ok : checkTreeNode 12 85 14 [1,9,0,8,7,4,12,6,13,2,3] [] [] t191659 = true := by
  decide +kernel
def t191658 : CertTree := (.conflictDup 1 3 5 8)
theorem t191658_ok : checkTreeNode 12 85 14 [1,9,13,8,7,4,12,6,0,2,3] [] [] t191658 = true := by
  decide +kernel
def t191657 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191657_ok : checkTreeNode 12 85 14 [1,9,0,8,7,4,12,6,0,2,3] [13] [] t191657 = true := by
  decide +kernel
def t191656 : CertTree := (.conflictDup 3 5 8 10)
theorem t191656_ok : checkTreeNode 12 85 14 [1,9,12,8,7,4,0,6,13,2,3] [] [] t191656 = true := by
  decide +kernel
def t191655 : CertTree := (.conflictDup 3 6 6 8)
theorem t191655_ok : checkTreeNode 12 85 14 [1,9,12,8,7,4,13,6,0,2,3] [] [] t191655 = true := by
  decide +kernel
def t191654 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191654_ok : checkTreeNode 12 85 14 [1,9,12,8,7,4,0,6,0,2,3] [13] [] t191654 = true := by
  decide +kernel
def t191653 : CertTree := (.conflictDup 0 3 8 11)
theorem t191653_ok : checkTreeNode 12 85 14 [1,9,8,12,7,4,0,6,13,2,3] [] [] t191653 = true := by
  decide +kernel
def t191652 : CertTree := (.conflictDup 3 5 6 8)
theorem t191652_ok : checkTreeNode 12 85 14 [1,9,8,12,7,4,13,6,0,2,3] [] [] t191652 = true := by
  decide +kernel
def t191651 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191651_ok : checkTreeNode 12 85 14 [1,9,8,12,7,4,0,6,0,2,3] [13] [] t191651 = true := by
  decide +kernel
def t191650 : CertTree := (.conflictDup 4 7 7 10)
theorem t191650_ok : checkTreeNode 12 85 14 [1,8,0,12,7,4,10,6,13,2,3] [] [] t191650 = true := by
  decide +kernel
def t191649 : CertTree := (.conflictDup 1 3 4 7)
theorem t191649_ok : checkTreeNode 12 85 14 [1,8,13,12,7,4,10,6,0,2,3] [] [] t191649 = true := by
  decide +kernel
def t191648 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191648_ok : checkTreeNode 12 85 14 [1,8,0,12,7,4,10,6,0,2,3] [13] [] t191648 = true := by
  decide +kernel
def t191647 : CertTree := (.conflictDup 6 8 8 11)
theorem t191647_ok : checkTreeNode 12 85 14 [1,8,0,10,7,4,12,6,13,2,3] [] [] t191647 = true := by
  decide +kernel
def t191646 : CertTree := (.conflictDup 0 3 5 8)
theorem t191646_ok : checkTreeNode 12 85 14 [1,8,13,10,7,4,12,6,0,2,3] [] [] t191646 = true := by
  decide +kernel
def t191645 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191645_ok : checkTreeNode 12 85 14 [1,8,0,10,7,4,12,6,0,2,3] [13] [] t191645 = true := by
  decide +kernel
def t191644 : CertTree := (.conflictDup 5 8 8 11)
theorem t191644_ok : checkTreeNode 12 85 14 [1,10,9,7,0,4,8,6,13,2,3] [] [] t191644 = true := by
  decide +kernel
def t191643 : CertTree := (.conflictDup 0 3 3 5)
theorem t191643_ok : checkTreeNode 12 85 14 [1,10,9,7,13,4,8,6,0,2,3] [] [] t191643 = true := by
  decide +kernel
def t191642 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191642_ok : checkTreeNode 12 85 14 [1,10,9,7,0,4,8,6,0,2,3] [13] [] t191642 = true := by
  decide +kernel
def t191641 : CertTree := (.conflictDup 2 4 8 11)
theorem t191641_ok : checkTreeNode 12 85 14 [1,9,11,7,8,4,0,6,13,2,3] [] [] t191641 = true := by
  decide +kernel
def t191640 : CertTree := (.conflictDup 3 6 6 8)
theorem t191640_ok : checkTreeNode 12 85 14 [1,9,11,7,8,4,13,6,0,2,3] [] [] t191640 = true := by
  decide +kernel
def t191639 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191639_ok : checkTreeNode 12 85 14 [1,9,11,7,8,4,0,6,0,2,3] [13] [] t191639 = true := by
  decide +kernel
def t167477 : CertTree := (.advance 2 4 t191767)
theorem t167477_ok : checkTreeNode 12 85 13 [1,9,6,7,11,0,4,8,0,2,3] [] [] t167477 = true := by
  dsimp only [t167477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191767_ok]
  decide +kernel
def t167476 : CertTree := (.advance 2 4 t191766)
theorem t167476_ok : checkTreeNode 12 85 13 [1,0,6,7,10,8,4,0,9,2,3] [] [] t167476 = true := by
  dsimp only [t167476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191766_ok]
  decide +kernel
def t167475 : CertTree := (.conflictDup 0 3 8 10)
theorem t167475_ok : checkTreeNode 12 85 13 [1,7,6,10,9,0,4,11,12,2,3] [] [] t167475 = true := by
  decide +kernel
def t167474 : CertTree := (.conflictDup 2 4 5 7)
theorem t167474_ok : checkTreeNode 12 85 13 [1,7,6,10,9,12,4,11,0,2,3] [] [] t167474 = true := by
  decide +kernel
def t167473 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167473_ok : checkTreeNode 12 85 13 [1,7,6,10,9,0,4,11,0,2,3] [12] [] t167473 = true := by
  decide +kernel
def t167346 : CertTree := (.conflictDup 5 8 8 11)
theorem t167346_ok : checkTreeNode 12 85 13 [1,9,0,8,0,4,7,6,12,2,3] [] [] t167346 = true := by
  decide +kernel
def t167345 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c34418820c2),(3334,p 0x18c6)] [])
theorem t167345_ok : checkTreeNode 12 85 13 [1,9,0,8,12,4,7,6,0,2,3] [] [] t167345 = true := by
  decide +kernel
def t167344 : CertTree := (.advance 6 8 t191666)
theorem t167344_ok : checkTreeNode 12 85 13 [1,9,12,8,0,4,7,6,0,2,3] [] [] t167344 = true := by
  dsimp only [t167344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191666_ok]
  decide +kernel
def t167343 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167343_ok : checkTreeNode 12 85 13 [1,9,0,8,0,4,7,6,0,2,3] [12] [] t167343 = true := by
  decide +kernel
def t167342 : CertTree := (.conflictDup 5 8 8 11)
theorem t167342_ok : checkTreeNode 12 85 13 [1,8,0,10,0,4,7,6,12,2,3] [] [] t167342 = true := by
  decide +kernel
def t167341 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c34418820c2),(3334,p 0x18c6)] [])
theorem t167341_ok : checkTreeNode 12 85 13 [1,8,0,10,12,4,7,6,0,2,3] [] [] t167341 = true := by
  decide +kernel
def t167340 : CertTree := (.advance 6 8 t191665)
theorem t167340_ok : checkTreeNode 12 85 13 [1,8,12,10,0,4,7,6,0,2,3] [] [] t167340 = true := by
  dsimp only [t167340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191665_ok]
  decide +kernel
def t167339 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167339_ok : checkTreeNode 12 85 13 [1,8,0,10,0,4,7,6,0,2,3] [12] [] t167339 = true := by
  decide +kernel
def t167338 : CertTree := (.conflictDup 5 8 8 11)
theorem t167338_ok : checkTreeNode 12 85 13 [1,8,10,0,0,4,7,6,12,2,3] [] [] t167338 = true := by
  decide +kernel
def t167337 : CertTree := (.advance 6 8 t191664)
theorem t167337_ok : checkTreeNode 12 85 13 [1,8,10,0,12,4,7,6,0,2,3] [] [] t167337 = true := by
  dsimp only [t167337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191664_ok]
  decide +kernel
def t167336 : CertTree := (.advance 6 8 t191663)
theorem t167336_ok : checkTreeNode 12 85 13 [1,8,10,12,0,4,7,6,0,2,3] [] [] t167336 = true := by
  dsimp only [t167336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191663_ok]
  decide +kernel
def t167335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t167335_ok : checkTreeNode 12 85 13 [1,8,10,0,0,4,7,6,0,2,3] [12] [] t167335 = true := by
  decide +kernel
def t167334 : CertTree := (.branch false t191660 [(2,t191661),(6,t191662)])
theorem t167334_ok : checkTreeNode 12 85 13 [1,9,0,8,7,4,0,6,12,2,3] [] [] t167334 = true := by
  dsimp only [t167334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191660_ok,t191661_ok,t191662_ok]
  decide +kernel
def t167333 : CertTree := (.branch false t191657 [(2,t191658),(8,t191659)])
theorem t167333_ok : checkTreeNode 12 85 13 [1,9,0,8,7,4,12,6,0,2,3] [] [] t167333 = true := by
  dsimp only [t167333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191657_ok,t191658_ok,t191659_ok]
  decide +kernel
def t167332 : CertTree := (.branch false t191654 [(6,t191655),(8,t191656)])
theorem t167332_ok : checkTreeNode 12 85 13 [1,9,12,8,7,4,0,6,0,2,3] [] [] t167332 = true := by
  dsimp only [t167332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191654_ok,t191655_ok,t191656_ok]
  decide +kernel
def t167331 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167331_ok : checkTreeNode 12 85 13 [1,9,0,8,7,4,0,6,0,2,3] [12] [] t167331 = true := by
  decide +kernel
def t167330 : CertTree := (.conflictDup 1 3 8 11)
theorem t167330_ok : checkTreeNode 12 85 13 [1,9,8,0,7,4,0,6,12,2,3] [] [] t167330 = true := by
  decide +kernel
def t167329 : CertTree := (.conflictDup 0 3 6 8)
theorem t167329_ok : checkTreeNode 12 85 13 [1,9,8,0,7,4,12,6,0,2,3] [] [] t167329 = true := by
  decide +kernel
def t167328 : CertTree := (.branch false t191651 [(6,t191652),(8,t191653)])
theorem t167328_ok : checkTreeNode 12 85 13 [1,9,8,12,7,4,0,6,0,2,3] [] [] t167328 = true := by
  dsimp only [t167328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191651_ok,t191652_ok,t191653_ok]
  decide +kernel
def t167327 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t167327_ok : checkTreeNode 12 85 13 [1,9,8,0,7,4,0,6,0,2,3] [12] [] t167327 = true := by
  decide +kernel
def t167326 : CertTree := (.conflictDup 5 7 8 10)
theorem t167326_ok : checkTreeNode 12 85 13 [1,8,0,0,7,4,10,6,12,2,3] [] [] t167326 = true := by
  decide +kernel
def t167325 : CertTree := (.branch false t191648 [(2,t191649),(8,t191650)])
theorem t167325_ok : checkTreeNode 12 85 13 [1,8,0,12,7,4,10,6,0,2,3] [] [] t167325 = true := by
  dsimp only [t167325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191648_ok,t191649_ok,t191650_ok]
  decide +kernel
def t167324 : CertTree := (.conflictDup 1 3 5 8)
theorem t167324_ok : checkTreeNode 12 85 13 [1,8,12,0,7,4,10,6,0,2,3] [] [] t167324 = true := by
  decide +kernel
def t167323 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167323_ok : checkTreeNode 12 85 13 [1,8,0,0,7,4,10,6,0,2,3] [12] [] t167323 = true := by
  decide +kernel
def t167322 : CertTree := (.conflictDup 3 5 8 11)
theorem t167322_ok : checkTreeNode 12 85 13 [1,8,0,10,7,4,0,6,12,2,3] [] [] t167322 = true := by
  decide +kernel
def t167321 : CertTree := (.branch false t191645 [(2,t191646),(8,t191647)])
theorem t167321_ok : checkTreeNode 12 85 13 [1,8,0,10,7,4,12,6,0,2,3] [] [] t167321 = true := by
  dsimp only [t167321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191645_ok,t191646_ok,t191647_ok]
  decide +kernel
def t167320 : CertTree := (.conflictDup 0 3 3 6)
theorem t167320_ok : checkTreeNode 12 85 13 [1,8,12,10,7,4,0,6,0,2,3] [] [] t167320 = true := by
  decide +kernel
def t167319 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167319_ok : checkTreeNode 12 85 13 [1,8,0,10,7,4,0,6,0,2,3] [12] [] t167319 = true := by
  decide +kernel
def t167318 : CertTree := (.conflictDup 1 3 7 9)
theorem t167318_ok : checkTreeNode 12 85 13 [1,8,10,0,7,4,0,6,12,2,3] [] [] t167318 = true := by
  decide +kernel
def t167317 : CertTree := (.conflictDup 1 3 6 8)
theorem t167317_ok : checkTreeNode 12 85 13 [1,8,10,0,7,4,12,6,0,2,3] [] [] t167317 = true := by
  decide +kernel
def t167316 : CertTree := (.conflictDup 0 3 3 5)
theorem t167316_ok : checkTreeNode 12 85 13 [1,8,10,12,7,4,0,6,0,2,3] [] [] t167316 = true := by
  decide +kernel
def t167315 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t167315_ok : checkTreeNode 12 85 13 [1,8,10,0,7,4,0,6,0,2,3] [12] [] t167315 = true := by
  decide +kernel
def t167314 : CertTree := (.branch false t191642 [(4,t191643),(8,t191644)])
theorem t167314_ok : checkTreeNode 12 85 13 [1,10,9,7,0,4,8,6,0,2,3] [] [] t167314 = true := by
  dsimp only [t167314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191642_ok,t191643_ok,t191644_ok]
  decide +kernel
def t167313 : CertTree := (.branch false t191639 [(6,t191640),(8,t191641)])
theorem t167313_ok : checkTreeNode 12 85 13 [1,9,11,7,8,4,0,6,0,2,3] [] [] t167313 = true := by
  dsimp only [t167313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191639_ok,t191640_ok,t191641_ok]
  decide +kernel
def t167312 : CertTree := (.conflictDup 5 7 8 10)
theorem t167312_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,10,6,12,2,3] [] [] t167312 = true := by
  decide +kernel
def t167311 : CertTree := (.conflictDup 1 3 5 8)
theorem t167311_ok : checkTreeNode 12 85 13 [1,8,12,7,11,4,10,6,0,2,3] [] [] t167311 = true := by
  decide +kernel
def t167310 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167310_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,10,6,0,2,3] [12] [] t167310 = true := by
  decide +kernel
def t167309 : CertTree := (.conflictDup 3 5 8 11)
theorem t167309_ok : checkTreeNode 12 85 13 [1,8,11,7,10,4,0,6,12,2,3] [] [] t167309 = true := by
  decide +kernel
def t167308 : CertTree := (.conflictDup 2 4 6 8)
theorem t167308_ok : checkTreeNode 12 85 13 [1,8,11,7,10,4,12,6,0,2,3] [] [] t167308 = true := by
  decide +kernel
def t167307 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167307_ok : checkTreeNode 12 85 13 [1,8,11,7,10,4,0,6,0,2,3] [12] [] t167307 = true := by
  decide +kernel
def t131844 : CertTree := (.conflictDup 0 3 8 11)
theorem t131844_ok : checkTreeNode 12 85 12 [1,9,6,7,0,0,4,8,11,2,3] [] [] t131844 = true := by
  decide +kernel
def t131843 : CertTree := (.conflictDup 0 4 5 8)
theorem t131843_ok : checkTreeNode 12 85 12 [1,9,6,7,0,11,4,8,0,2,3] [] [] t131843 = true := by
  decide +kernel
def t131842 : CertTree := (.advance 6 8 t167477)
theorem t131842_ok : checkTreeNode 12 85 12 [1,9,6,7,11,0,4,8,0,2,3] [] [] t131842 = true := by
  dsimp only [t131842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167477_ok]
  decide +kernel
def t131841 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131841_ok : checkTreeNode 12 85 12 [1,9,6,7,0,0,4,8,0,2,3] [11] [] t131841 = true := by
  decide +kernel
def t131840 : CertTree := (.advance 5 7 t167476)
theorem t131840_ok : checkTreeNode 12 85 12 [1,0,6,7,10,8,4,0,9,2,3] [] [] t131840 = true := by
  dsimp only [t131840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167476_ok]
  decide +kernel
def t131839 : CertTree := (.conflictDup 0 3 8 11)
theorem t131839_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,4,0,11,2,3] [] [] t131839 = true := by
  decide +kernel
def t131838 : CertTree := (.conflictDup 1 3 6 8)
theorem t131838_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,4,11,0,2,3] [] [] t131838 = true := by
  decide +kernel
def t131837 : CertTree := (.conflictDup 0 4 4 7)
theorem t131837_ok : checkTreeNode 12 85 12 [1,9,6,7,11,8,4,0,0,2,3] [] [] t131837 = true := by
  decide +kernel
def t131836 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131836_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,4,0,0,2,3] [11] [] t131836 = true := by
  decide +kernel
def t131835 : CertTree := (.conflictDup 2 4 8 11)
theorem t131835_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,4,0,11,2,3] [] [] t131835 = true := by
  decide +kernel
def t131834 : CertTree := (.branch false t167473 [(5,t167474),(8,t167475)])
theorem t131834_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,4,11,0,2,3] [] [] t131834 = true := by
  dsimp only [t131834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167473_ok,t167474_ok,t167475_ok]
  decide +kernel
def t131833 : CertTree := (.conflictDup 0 4 4 7)
theorem t131833_ok : checkTreeNode 12 85 12 [1,7,6,10,9,11,4,0,0,2,3] [] [] t131833 = true := by
  decide +kernel
def t131832 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131832_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,4,0,0,2,3] [11] [] t131832 = true := by
  decide +kernel
def t131831 : CertTree := (.conflictDup 1 3 8 10)
theorem t131831_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,4,0,11,2,3] [] [] t131831 = true := by
  decide +kernel
def t131830 : CertTree := (.conflictDup 2 4 6 8)
theorem t131830_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,4,11,0,2,3] [] [] t131830 = true := by
  decide +kernel
def t131829 : CertTree := (.conflictDup 2 4 5 7)
theorem t131829_ok : checkTreeNode 12 85 12 [1,7,6,9,10,11,4,0,0,2,3] [] [] t131829 = true := by
  decide +kernel
def t131828 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131828_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,4,0,0,2,3] [11] [] t131828 = true := by
  decide +kernel
def t131608 : CertTree := (.branch false t167343 [(2,t167344),(4,t167345),(8,t167346)])
theorem t131608_ok : checkTreeNode 12 85 12 [1,9,0,8,0,4,7,6,0,2,3] [] [] t131608 = true := by
  dsimp only [t131608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167343_ok,t167344_ok,t167345_ok,t167346_ok]
  decide +kernel
def t131607 : CertTree := (.branch false t167339 [(2,t167340),(4,t167341),(8,t167342)])
theorem t131607_ok : checkTreeNode 12 85 12 [1,8,0,10,0,4,7,6,0,2,3] [] [] t131607 = true := by
  dsimp only [t131607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167339_ok,t167340_ok,t167341_ok,t167342_ok]
  decide +kernel
def t131606 : CertTree := (.branch false t167335 [(3,t167336),(4,t167337),(8,t167338)])
theorem t131606_ok : checkTreeNode 12 85 12 [1,8,10,0,0,4,7,6,0,2,3] [] [] t131606 = true := by
  dsimp only [t131606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167335_ok,t167336_ok,t167337_ok,t167338_ok]
  decide +kernel
def t131605 : CertTree := (.branch false t167331 [(2,t167332),(6,t167333),(8,t167334)])
theorem t131605_ok : checkTreeNode 12 85 12 [1,9,0,8,7,4,0,6,0,2,3] [] [] t131605 = true := by
  dsimp only [t131605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167331_ok,t167332_ok,t167333_ok,t167334_ok]
  decide +kernel
def t131604 : CertTree := (.branch false t167327 [(3,t167328),(6,t167329),(8,t167330)])
theorem t131604_ok : checkTreeNode 12 85 12 [1,9,8,0,7,4,0,6,0,2,3] [] [] t131604 = true := by
  dsimp only [t131604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167327_ok,t167328_ok,t167329_ok,t167330_ok]
  decide +kernel
def t131603 : CertTree := (.branch false t167323 [(2,t167324),(3,t167325),(8,t167326)])
theorem t131603_ok : checkTreeNode 12 85 12 [1,8,0,0,7,4,10,6,0,2,3] [] [] t131603 = true := by
  dsimp only [t131603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167323_ok,t167324_ok,t167325_ok,t167326_ok]
  decide +kernel
def t131602 : CertTree := (.branch false t167319 [(2,t167320),(6,t167321),(8,t167322)])
theorem t131602_ok : checkTreeNode 12 85 12 [1,8,0,10,7,4,0,6,0,2,3] [] [] t131602 = true := by
  dsimp only [t131602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167319_ok,t167320_ok,t167321_ok,t167322_ok]
  decide +kernel
def t131601 : CertTree := (.branch false t167315 [(3,t167316),(6,t167317),(8,t167318)])
theorem t131601_ok : checkTreeNode 12 85 12 [1,8,10,0,7,4,0,6,0,2,3] [] [] t131601 = true := by
  dsimp only [t131601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167315_ok,t167316_ok,t167317_ok,t167318_ok]
  decide +kernel
def t131600 : CertTree := (.advance 5 7 t167314)
theorem t131600_ok : checkTreeNode 12 85 12 [1,10,9,7,0,4,8,6,0,2,3] [] [] t131600 = true := by
  dsimp only [t131600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167314_ok]
  decide +kernel
def t131599 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t131599_ok : checkTreeNode 12 85 12 [1,9,0,7,0,4,8,6,11,2,3] [] [] t131599 = true := by
  decide +kernel
def t131598 : CertTree := (.conflictDup 3 5 5 8)
theorem t131598_ok : checkTreeNode 12 85 12 [1,9,0,7,11,4,8,6,0,2,3] [] [] t131598 = true := by
  decide +kernel
def t131597 : CertTree := (.conflictDup 2 4 5 8)
theorem t131597_ok : checkTreeNode 12 85 12 [1,9,11,7,0,4,8,6,0,2,3] [] [] t131597 = true := by
  decide +kernel
def t131596 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131596_ok : checkTreeNode 12 85 12 [1,9,0,7,0,4,8,6,0,2,3] [11] [] t131596 = true := by
  decide +kernel
def t131595 : CertTree := (.conflictDup 3 6 7 10)
theorem t131595_ok : checkTreeNode 12 85 12 [1,9,0,7,8,4,0,6,11,2,3] [] [] t131595 = true := by
  decide +kernel
def t131594 : CertTree := (.conflictDup 3 5 5 7)
theorem t131594_ok : checkTreeNode 12 85 12 [1,9,0,7,8,4,11,6,0,2,3] [] [] t131594 = true := by
  decide +kernel
def t131593 : CertTree := (.advance 4 6 t167313)
theorem t131593_ok : checkTreeNode 12 85 12 [1,9,11,7,8,4,0,6,0,2,3] [] [] t131593 = true := by
  dsimp only [t131593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167313_ok]
  decide +kernel
def t131592 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131592_ok : checkTreeNode 12 85 12 [1,9,0,7,8,4,0,6,0,2,3] [11] [] t131592 = true := by
  decide +kernel
def t131591 : CertTree := (.conflictDup 1 3 7 9)
theorem t131591_ok : checkTreeNode 12 85 12 [1,9,8,7,0,4,0,6,11,2,3] [] [] t131591 = true := by
  decide +kernel
def t131590 : CertTree := (.conflictDup 1 3 6 8)
theorem t131590_ok : checkTreeNode 12 85 12 [1,9,8,7,0,4,11,6,0,2,3] [] [] t131590 = true := by
  decide +kernel
def t131589 : CertTree := (.conflictDup 2 4 4 6)
theorem t131589_ok : checkTreeNode 12 85 12 [1,9,8,7,11,4,0,6,0,2,3] [] [] t131589 = true := by
  decide +kernel
def t131588 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131588_ok : checkTreeNode 12 85 12 [1,9,8,7,0,4,0,6,0,2,3] [11] [] t131588 = true := by
  decide +kernel
def t131587 : CertTree := (.conflictDup 6 8 8 11)
theorem t131587_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,10,6,11,2,3] [] [] t131587 = true := by
  decide +kernel
def t131586 : CertTree := (.branch false t167310 [(2,t167311),(8,t167312)])
theorem t131586_ok : checkTreeNode 12 85 12 [1,8,0,7,11,4,10,6,0,2,3] [] [] t131586 = true := by
  dsimp only [t131586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167310_ok,t167311_ok,t167312_ok]
  decide +kernel
def t131585 : CertTree := (.conflictDup 0 3 5 8)
theorem t131585_ok : checkTreeNode 12 85 12 [1,8,11,7,0,4,10,6,0,2,3] [] [] t131585 = true := by
  decide +kernel
def t131584 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131584_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,10,6,0,2,3] [11] [] t131584 = true := by
  decide +kernel
def t131583 : CertTree := (.conflictDup 3 5 7 9)
theorem t131583_ok : checkTreeNode 12 85 12 [1,8,0,7,10,4,0,6,11,2,3] [] [] t131583 = true := by
  decide +kernel
def t131582 : CertTree := (.conflictDup 3 5 6 8)
theorem t131582_ok : checkTreeNode 12 85 12 [1,8,0,7,10,4,11,6,0,2,3] [] [] t131582 = true := by
  decide +kernel
def t131581 : CertTree := (.branch false t167307 [(6,t167308),(8,t167309)])
theorem t131581_ok : checkTreeNode 12 85 12 [1,8,11,7,10,4,0,6,0,2,3] [] [] t131581 = true := by
  dsimp only [t131581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167307_ok,t167308_ok,t167309_ok]
  decide +kernel
def t131580 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131580_ok : checkTreeNode 12 85 12 [1,8,0,7,10,4,0,6,0,2,3] [11] [] t131580 = true := by
  decide +kernel
def t131579 : CertTree := (.conflictDup 0 3 7 10)
theorem t131579_ok : checkTreeNode 12 85 12 [1,8,10,7,0,4,0,6,11,2,3] [] [] t131579 = true := by
  decide +kernel
def t131578 : CertTree := (.conflictDup 2 4 6 8)
theorem t131578_ok : checkTreeNode 12 85 12 [1,8,10,7,0,4,11,6,0,2,3] [] [] t131578 = true := by
  decide +kernel
def t131577 : CertTree := (.conflictDup 1 3 3 5)
theorem t131577_ok : checkTreeNode 12 85 12 [1,8,10,7,11,4,0,6,0,2,3] [] [] t131577 = true := by
  decide +kernel
def t131576 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131576_ok : checkTreeNode 12 85 12 [1,8,10,7,0,4,0,6,0,2,3] [11] [] t131576 = true := by
  decide +kernel
def t93601 : CertTree := (.branch false t131841 [(4,t131842),(5,t131843),(8,t131844)])
theorem t93601_ok : checkTreeNode 12 85 11 [1,9,6,7,0,0,4,8,0,2,3] [] [] t93601 = true := by
  dsimp only [t93601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131841_ok,t131842_ok,t131843_ok,t131844_ok]
  decide +kernel
def t93600 : CertTree := (.conflictDup 6 8 8 11)
theorem t93600_ok : checkTreeNode 12 85 11 [1,0,6,7,0,8,4,10,9,2,3] [] [] t93600 = true := by
  decide +kernel
def t93599 : CertTree := (.advance 8 10 t131840)
theorem t93599_ok : checkTreeNode 12 85 11 [1,0,6,7,10,8,4,0,9,2,3] [] [] t93599 = true := by
  dsimp only [t93599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131840_ok]
  decide +kernel
def t93598 : CertTree := (.conflictDup 0 2 8 10)
theorem t93598_ok : checkTreeNode 12 85 11 [1,10,6,7,0,8,4,0,9,2,3] [] [] t93598 = true := by
  decide +kernel
def t93597 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t93597_ok : checkTreeNode 12 85 11 [1,0,6,7,0,8,4,0,9,2,3] [10] [] t93597 = true := by
  decide +kernel
def t93596 : CertTree := (.branch false t131836 [(4,t131837),(7,t131838),(8,t131839)])
theorem t93596_ok : checkTreeNode 12 85 11 [1,9,6,7,0,8,4,0,0,2,3] [] [] t93596 = true := by
  dsimp only [t93596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131836_ok,t131837_ok,t131838_ok,t131839_ok]
  decide +kernel
def t93595 : CertTree := (.conflictDup 0 3 8 11)
theorem t93595_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,4,0,10,2,3] [] [] t93595 = true := by
  decide +kernel
def t93594 : CertTree := (.conflictDup 1 3 6 8)
theorem t93594_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,4,10,0,2,3] [] [] t93594 = true := by
  decide +kernel
def t93593 : CertTree := (.conflictDup 1 3 5 7)
theorem t93593_ok : checkTreeNode 12 85 11 [1,8,6,7,0,10,4,0,0,2,3] [] [] t93593 = true := by
  decide +kernel
def t93592 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t93592_ok : checkTreeNode 12 85 11 [1,8,6,7,10,0,4,0,0,2,3] [] [] t93592 = true := by
  decide +kernel
def t93591 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t93591_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,4,0,0,2,3] [10] [] t93591 = true := by
  decide +kernel
def t93590 : CertTree := (.dual 4 [(1,p 0x22420e1cc6162106),(1,p 0x89083873182108)] [])
theorem t93590_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,4,0,10,2,3] [] [] t93590 = true := by
  decide +kernel
def t93589 : CertTree := (.conflictDup 0 3 6 8)
theorem t93589_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,4,10,0,2,3] [] [] t93589 = true := by
  decide +kernel
def t93588 : CertTree := (.conflictDup 0 3 5 7)
theorem t93588_ok : checkTreeNode 12 85 11 [1,7,6,0,9,10,4,0,0,2,3] [] [] t93588 = true := by
  decide +kernel
def t93587 : CertTree := (.branch false t131832 [(5,t131833),(7,t131834),(8,t131835)])
theorem t93587_ok : checkTreeNode 12 85 11 [1,7,6,10,9,0,4,0,0,2,3] [] [] t93587 = true := by
  dsimp only [t93587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131832_ok,t131833_ok,t131834_ok,t131835_ok]
  decide +kernel
def t93586 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t93586_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,4,0,0,2,3] [10] [] t93586 = true := by
  decide +kernel
def t93585 : CertTree := (.conflictDup 2 4 8 11)
theorem t93585_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,4,0,10,2,3] [] [] t93585 = true := by
  decide +kernel
def t93584 : CertTree := (.conflictDup 0 3 6 8)
theorem t93584_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,4,10,0,2,3] [] [] t93584 = true := by
  decide +kernel
def t93583 : CertTree := (.conflictDup 0 3 5 7)
theorem t93583_ok : checkTreeNode 12 85 11 [1,7,6,9,0,10,4,0,0,2,3] [] [] t93583 = true := by
  decide +kernel
def t93582 : CertTree := (.branch false t131828 [(5,t131829),(7,t131830),(8,t131831)])
theorem t93582_ok : checkTreeNode 12 85 11 [1,7,6,9,10,0,4,0,0,2,3] [] [] t93582 = true := by
  dsimp only [t93582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131828_ok,t131829_ok,t131830_ok,t131831_ok]
  decide +kernel
def t93581 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t93581_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,4,0,0,2,3] [10] [] t93581 = true := by
  decide +kernel
def t93460 : CertTree := (.advance 5 7 t131608)
theorem t93460_ok : checkTreeNode 12 85 11 [1,9,0,8,0,4,7,6,0,2,3] [] [] t93460 = true := by
  dsimp only [t93460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131608_ok]
  decide +kernel
def t93459 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t93459_ok : checkTreeNode 12 85 11 [1,8,0,0,0,4,7,6,10,2,3] [] [] t93459 = true := by
  decide +kernel
def t93458 : CertTree := (.dual 10003 [(1429,p 0x172d2812938d24318818c2),(4285,p 0x1218c6)] [])
theorem t93458_ok : checkTreeNode 12 85 11 [1,8,0,0,10,4,7,6,0,2,3] [] [] t93458 = true := by
  decide +kernel
def t93457 : CertTree := (.advance 5 7 t131607)
theorem t93457_ok : checkTreeNode 12 85 11 [1,8,0,10,0,4,7,6,0,2,3] [] [] t93457 = true := by
  dsimp only [t93457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131607_ok]
  decide +kernel
def t93456 : CertTree := (.advance 5 7 t131606)
theorem t93456_ok : checkTreeNode 12 85 11 [1,8,10,0,0,4,7,6,0,2,3] [] [] t93456 = true := by
  dsimp only [t93456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131606_ok]
  decide +kernel
def t93455 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t93455_ok : checkTreeNode 12 85 11 [1,8,0,0,0,4,7,6,0,2,3] [10] [] t93455 = true := by
  decide +kernel
def t93454 : CertTree := (.advance 4 6 t131605)
theorem t93454_ok : checkTreeNode 12 85 11 [1,9,0,8,7,4,0,6,0,2,3] [] [] t93454 = true := by
  dsimp only [t93454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131605_ok]
  decide +kernel
def t93453 : CertTree := (.conflictDup 6 8 8 11)
theorem t93453_ok : checkTreeNode 12 85 11 [1,0,8,0,7,4,9,6,10,2,3] [] [] t93453 = true := by
  decide +kernel
def t93452 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93452_ok : checkTreeNode 12 85 11 [1,0,8,10,7,4,9,6,0,2,3] [] [] t93452 = true := by
  decide +kernel
def t93451 : CertTree := (.conflictDup 0 3 5 8)
theorem t93451_ok : checkTreeNode 12 85 11 [1,10,8,0,7,4,9,6,0,2,3] [] [] t93451 = true := by
  decide +kernel
def t93450 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93450_ok : checkTreeNode 12 85 11 [1,0,8,0,7,4,9,6,0,2,3] [10] [] t93450 = true := by
  decide +kernel
def t93449 : CertTree := (.advance 4 6 t131604)
theorem t93449_ok : checkTreeNode 12 85 11 [1,9,8,0,7,4,0,6,0,2,3] [] [] t93449 = true := by
  dsimp only [t93449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131604_ok]
  decide +kernel
def t93448 : CertTree := (.dual 3 [(1,p 0x88e730d1c318818c2)] [])
theorem t93448_ok : checkTreeNode 12 85 11 [1,8,0,0,7,4,0,6,10,2,3] [] [] t93448 = true := by
  decide +kernel
def t93447 : CertTree := (.advance 4 6 t131603)
theorem t93447_ok : checkTreeNode 12 85 11 [1,8,0,0,7,4,10,6,0,2,3] [] [] t93447 = true := by
  dsimp only [t93447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131603_ok]
  decide +kernel
def t93446 : CertTree := (.advance 4 6 t131602)
theorem t93446_ok : checkTreeNode 12 85 11 [1,8,0,10,7,4,0,6,0,2,3] [] [] t93446 = true := by
  dsimp only [t93446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131602_ok]
  decide +kernel
def t93445 : CertTree := (.advance 4 6 t131601)
theorem t93445_ok : checkTreeNode 12 85 11 [1,8,10,0,7,4,0,6,0,2,3] [] [] t93445 = true := by
  dsimp only [t93445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131601_ok]
  decide +kernel
def t93444 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93444_ok : checkTreeNode 12 85 11 [1,8,0,0,7,4,0,6,0,2,3] [10] [] t93444 = true := by
  decide +kernel
def t93443 : CertTree := (.conflictDup 5 7 8 10)
theorem t93443_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,8,6,10,2,3] [] [] t93443 = true := by
  decide +kernel
def t93442 : CertTree := (.conflictDup 4 6 6 8)
theorem t93442_ok : checkTreeNode 12 85 11 [1,0,9,7,10,4,8,6,0,2,3] [] [] t93442 = true := by
  decide +kernel
def t93441 : CertTree := (.advance 0 2 t131600)
theorem t93441_ok : checkTreeNode 12 85 11 [1,10,9,7,0,4,8,6,0,2,3] [] [] t93441 = true := by
  dsimp only [t93441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131600_ok]
  decide +kernel
def t93440 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93440_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,8,6,0,2,3] [10] [] t93440 = true := by
  decide +kernel
def t93439 : CertTree := (.branch false t131596 [(2,t131597),(4,t131598),(8,t131599)])
theorem t93439_ok : checkTreeNode 12 85 11 [1,9,0,7,0,4,8,6,0,2,3] [] [] t93439 = true := by
  dsimp only [t93439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131596_ok,t131597_ok,t131598_ok,t131599_ok]
  decide +kernel
def t93438 : CertTree := (.branch false t131592 [(2,t131593),(6,t131594),(8,t131595)])
theorem t93438_ok : checkTreeNode 12 85 11 [1,9,0,7,8,4,0,6,0,2,3] [] [] t93438 = true := by
  dsimp only [t93438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131592_ok,t131593_ok,t131594_ok,t131595_ok]
  decide +kernel
def t93437 : CertTree := (.branch false t131588 [(4,t131589),(6,t131590),(8,t131591)])
theorem t93437_ok : checkTreeNode 12 85 11 [1,9,8,7,0,4,0,6,0,2,3] [] [] t93437 = true := by
  dsimp only [t93437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131588_ok,t131589_ok,t131590_ok,t131591_ok]
  decide +kernel
def t93436 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t93436_ok : checkTreeNode 12 85 11 [1,8,0,7,0,4,0,6,10,2,3] [] [] t93436 = true := by
  decide +kernel
def t93435 : CertTree := (.branch false t131584 [(2,t131585),(4,t131586),(8,t131587)])
theorem t93435_ok : checkTreeNode 12 85 11 [1,8,0,7,0,4,10,6,0,2,3] [] [] t93435 = true := by
  dsimp only [t93435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131584_ok,t131585_ok,t131586_ok,t131587_ok]
  decide +kernel
def t93434 : CertTree := (.branch false t131580 [(2,t131581),(6,t131582),(8,t131583)])
theorem t93434_ok : checkTreeNode 12 85 11 [1,8,0,7,10,4,0,6,0,2,3] [] [] t93434 = true := by
  dsimp only [t93434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131580_ok,t131581_ok,t131582_ok,t131583_ok]
  decide +kernel
def t93433 : CertTree := (.branch false t131576 [(4,t131577),(6,t131578),(8,t131579)])
theorem t93433_ok : checkTreeNode 12 85 11 [1,8,10,7,0,4,0,6,0,2,3] [] [] t93433 = true := by
  dsimp only [t93433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131576_ok,t131577_ok,t131578_ok,t131579_ok]
  decide +kernel
def t93432 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93432_ok : checkTreeNode 12 85 11 [1,8,0,7,0,4,0,6,0,2,3] [10] [] t93432 = true := by
  decide +kernel
def t56869 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56869_ok : checkTreeNode 12 85 10 [1,0,6,7,0,0,4,8,9,2,3] [] [] t56869 = true := by
  decide +kernel
def t56868 : CertTree := (.conflictDup 2 4 5 7)
theorem t56868_ok : checkTreeNode 12 85 10 [1,0,6,7,0,9,4,8,0,2,3] [] [] t56868 = true := by
  decide +kernel
def t56867 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56867_ok : checkTreeNode 12 85 10 [1,0,6,7,9,0,4,8,0,2,3] [] [] t56867 = true := by
  decide +kernel
def t56866 : CertTree := (.advance 0 2 t93601)
theorem t56866_ok : checkTreeNode 12 85 10 [1,9,6,7,0,0,4,8,0,2,3] [] [] t56866 = true := by
  dsimp only [t56866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93601_ok]
  decide +kernel
def t56865 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56865_ok : checkTreeNode 12 85 10 [1,0,6,7,0,0,4,8,0,2,3] [9] [] t56865 = true := by
  decide +kernel
def t56864 : CertTree := (.branch false t93597 [(1,t93598),(4,t93599),(7,t93600)])
theorem t56864_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,4,0,9,2,3] [] [] t56864 = true := by
  dsimp only [t56864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93597_ok,t93598_ok,t93599_ok,t93600_ok]
  decide +kernel
def t56863 : CertTree := (.conflictDup 2 4 6 8)
theorem t56863_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,4,9,0,2,3] [] [] t56863 = true := by
  decide +kernel
def t56862 : CertTree := (.dual 10000 [(106,p 0x5d72d0716830b414420821031e3882),(639,p 0x175cb41c420c2105162882),(851,p 0x5d121070e1882),(106,p 0x25290a1082)] [])
theorem t56862_ok : checkTreeNode 12 85 10 [1,0,6,7,9,8,4,0,0,2,3] [] [] t56862 = true := by
  decide +kernel
def t56861 : CertTree := (.advance 0 2 t93596)
theorem t56861_ok : checkTreeNode 12 85 10 [1,9,6,7,0,8,4,0,0,2,3] [] [] t56861 = true := by
  dsimp only [t56861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93596_ok]
  decide +kernel
def t56860 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56860_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,4,0,0,2,3] [9] [] t56860 = true := by
  decide +kernel
def t56859 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t56859_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,4,0,9,2,3] [] [] t56859 = true := by
  decide +kernel
def t56858 : CertTree := (.conflictDup 2 4 6 8)
theorem t56858_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,4,9,0,2,3] [] [] t56858 = true := by
  decide +kernel
def t56857 : CertTree := (.conflictDup 2 4 5 7)
theorem t56857_ok : checkTreeNode 12 85 10 [1,0,6,7,8,9,4,0,0,2,3] [] [] t56857 = true := by
  decide +kernel
def t56856 : CertTree := (.conflictDup 1 3 3 5)
theorem t56856_ok : checkTreeNode 12 85 10 [1,9,6,7,8,0,4,0,0,2,3] [] [] t56856 = true := by
  decide +kernel
def t56855 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t56855_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,4,0,0,2,3] [9] [] t56855 = true := by
  decide +kernel
def t56854 : CertTree := (.branch false t93591 [(4,t93592),(5,t93593),(7,t93594),(8,t93595)])
theorem t56854_ok : checkTreeNode 12 85 10 [1,8,6,7,0,0,4,0,0,2,3] [] [] t56854 = true := by
  dsimp only [t56854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93591_ok,t93592_ok,t93593_ok,t93594_ok,t93595_ok]
  decide +kernel
def t56853 : CertTree := (.conflictDup 0 3 8 11)
theorem t56853_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,4,0,9,2,3] [] [] t56853 = true := by
  decide +kernel
def t56852 : CertTree := (.conflictDup 1 3 6 8)
theorem t56852_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,4,9,0,2,3] [] [] t56852 = true := by
  decide +kernel
def t56851 : CertTree := (.conflictDup 1 3 5 7)
theorem t56851_ok : checkTreeNode 12 85 10 [1,7,6,0,0,9,4,0,0,2,3] [] [] t56851 = true := by
  decide +kernel
def t56850 : CertTree := (.branch false t93586 [(3,t93587),(5,t93588),(7,t93589),(8,t93590)])
theorem t56850_ok : checkTreeNode 12 85 10 [1,7,6,0,9,0,4,0,0,2,3] [] [] t56850 = true := by
  dsimp only [t56850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93586_ok,t93587_ok,t93588_ok,t93589_ok,t93590_ok]
  decide +kernel
def t56849 : CertTree := (.branch false t93581 [(4,t93582),(5,t93583),(7,t93584),(8,t93585)])
theorem t56849_ok : checkTreeNode 12 85 10 [1,7,6,9,0,0,4,0,0,2,3] [] [] t56849 = true := by
  dsimp only [t56849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93581_ok,t93582_ok,t93583_ok,t93584_ok,t93585_ok]
  decide +kernel
def t56848 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t56848_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,4,0,0,2,3] [9] [] t56848 = true := by
  decide +kernel
def t56805 : CertTree := (.conflictDup 5 7 8 10)
theorem t56805_ok : checkTreeNode 12 85 10 [1,0,0,8,0,4,7,6,9,2,3] [] [] t56805 = true := by
  decide +kernel
def t56804 : CertTree := (.conflictDup 4 6 6 8)
theorem t56804_ok : checkTreeNode 12 85 10 [1,0,0,8,9,4,7,6,0,2,3] [] [] t56804 = true := by
  decide +kernel
def t56803 : CertTree := (.conflictDup 2 4 5 8)
theorem t56803_ok : checkTreeNode 12 85 10 [1,0,9,8,0,4,7,6,0,2,3] [] [] t56803 = true := by
  decide +kernel
def t56802 : CertTree := (.advance 0 2 t93460)
theorem t56802_ok : checkTreeNode 12 85 10 [1,9,0,8,0,4,7,6,0,2,3] [] [] t56802 = true := by
  dsimp only [t56802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93460_ok]
  decide +kernel
def t56801 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56801_ok : checkTreeNode 12 85 10 [1,0,0,8,0,4,7,6,0,2,3] [9] [] t56801 = true := by
  decide +kernel
def t56800 : CertTree := (.conflictDup 5 7 8 10)
theorem t56800_ok : checkTreeNode 12 85 10 [1,0,8,0,0,4,7,6,9,2,3] [] [] t56800 = true := by
  decide +kernel
def t56799 : CertTree := (.conflictDup 4 6 6 8)
theorem t56799_ok : checkTreeNode 12 85 10 [1,0,8,0,9,4,7,6,0,2,3] [] [] t56799 = true := by
  decide +kernel
def t56798 : CertTree := (.conflictDup 2 4 5 8)
theorem t56798_ok : checkTreeNode 12 85 10 [1,0,8,9,0,4,7,6,0,2,3] [] [] t56798 = true := by
  decide +kernel
def t56797 : CertTree := (.conflictDup 1 3 5 8)
theorem t56797_ok : checkTreeNode 12 85 10 [1,9,8,0,0,4,7,6,0,2,3] [] [] t56797 = true := by
  decide +kernel
def t56796 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t56796_ok : checkTreeNode 12 85 10 [1,0,8,0,0,4,7,6,0,2,3] [9] [] t56796 = true := by
  decide +kernel
def t56795 : CertTree := (.branch false t93455 [(2,t93456),(3,t93457),(4,t93458),(8,t93459)])
theorem t56795_ok : checkTreeNode 12 85 10 [1,8,0,0,0,4,7,6,0,2,3] [] [] t56795 = true := by
  dsimp only [t56795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93455_ok,t93456_ok,t93457_ok,t93458_ok,t93459_ok]
  decide +kernel
def t56794 : CertTree := (.conflictDup 4 6 8 10)
theorem t56794_ok : checkTreeNode 12 85 10 [1,0,0,8,7,4,0,6,9,2,3] [] [] t56794 = true := by
  decide +kernel
def t56793 : CertTree := (.conflictDup 3 5 6 8)
theorem t56793_ok : checkTreeNode 12 85 10 [1,0,0,8,7,4,9,6,0,2,3] [] [] t56793 = true := by
  decide +kernel
def t56792 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t56792_ok : checkTreeNode 12 85 10 [1,0,9,8,7,4,0,6,0,2,3] [] [] t56792 = true := by
  decide +kernel
def t56791 : CertTree := (.advance 0 2 t93454)
theorem t56791_ok : checkTreeNode 12 85 10 [1,9,0,8,7,4,0,6,0,2,3] [] [] t56791 = true := by
  dsimp only [t56791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93454_ok]
  decide +kernel
def t56790 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56790_ok : checkTreeNode 12 85 10 [1,0,0,8,7,4,0,6,0,2,3] [9] [] t56790 = true := by
  decide +kernel
def t56789 : CertTree := (.conflictDup 4 6 8 10)
theorem t56789_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,0,6,9,2,3] [] [] t56789 = true := by
  decide +kernel
def t56788 : CertTree := (.branch false t93450 [(1,t93451),(3,t93452),(8,t93453)])
theorem t56788_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,9,6,0,2,3] [] [] t56788 = true := by
  dsimp only [t56788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93450_ok,t93451_ok,t93452_ok,t93453_ok]
  decide +kernel
def t56787 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t56787_ok : checkTreeNode 12 85 10 [1,0,8,9,7,4,0,6,0,2,3] [] [] t56787 = true := by
  decide +kernel
def t56786 : CertTree := (.advance 0 2 t93449)
theorem t56786_ok : checkTreeNode 12 85 10 [1,9,8,0,7,4,0,6,0,2,3] [] [] t56786 = true := by
  dsimp only [t56786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93449_ok]
  decide +kernel
def t56785 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56785_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,0,6,0,2,3] [9] [] t56785 = true := by
  decide +kernel
def t56784 : CertTree := (.branch false t93444 [(2,t93445),(3,t93446),(6,t93447),(8,t93448)])
theorem t56784_ok : checkTreeNode 12 85 10 [1,8,0,0,7,4,0,6,0,2,3] [] [] t56784 = true := by
  dsimp only [t56784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93444_ok,t93445_ok,t93446_ok,t93447_ok,t93448_ok]
  decide +kernel
def t56783 : CertTree := (.conflictDup 6 8 8 11)
theorem t56783_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,8,6,9,2,3] [] [] t56783 = true := by
  decide +kernel
def t56782 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56782_ok : checkTreeNode 12 85 10 [1,0,0,7,9,4,8,6,0,2,3] [] [] t56782 = true := by
  decide +kernel
def t56781 : CertTree := (.branch false t93440 [(1,t93441),(4,t93442),(8,t93443)])
theorem t56781_ok : checkTreeNode 12 85 10 [1,0,9,7,0,4,8,6,0,2,3] [] [] t56781 = true := by
  dsimp only [t56781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93440_ok,t93441_ok,t93442_ok,t93443_ok]
  decide +kernel
def t56780 : CertTree := (.advance 0 2 t93439)
theorem t56780_ok : checkTreeNode 12 85 10 [1,9,0,7,0,4,8,6,0,2,3] [] [] t56780 = true := by
  dsimp only [t56780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93439_ok]
  decide +kernel
def t56779 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56779_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,8,6,0,2,3] [9] [] t56779 = true := by
  decide +kernel
def t56778 : CertTree := (.conflictDup 3 5 7 9)
theorem t56778_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,0,6,9,2,3] [] [] t56778 = true := by
  decide +kernel
def t56777 : CertTree := (.conflictDup 3 5 6 8)
theorem t56777_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,9,6,0,2,3] [] [] t56777 = true := by
  decide +kernel
def t56776 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56776_ok : checkTreeNode 12 85 10 [1,0,9,7,8,4,0,6,0,2,3] [] [] t56776 = true := by
  decide +kernel
def t56775 : CertTree := (.advance 0 2 t93438)
theorem t56775_ok : checkTreeNode 12 85 10 [1,9,0,7,8,4,0,6,0,2,3] [] [] t56775 = true := by
  dsimp only [t56775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93438_ok]
  decide +kernel
def t56774 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56774_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,0,6,0,2,3] [9] [] t56774 = true := by
  decide +kernel
def t56773 : CertTree := (.conflictDup 2 4 7 9)
theorem t56773_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,0,6,9,2,3] [] [] t56773 = true := by
  decide +kernel
def t56772 : CertTree := (.conflictDup 2 4 6 8)
theorem t56772_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,9,6,0,2,3] [] [] t56772 = true := by
  decide +kernel
def t56771 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56771_ok : checkTreeNode 12 85 10 [1,0,8,7,9,4,0,6,0,2,3] [] [] t56771 = true := by
  decide +kernel
def t56770 : CertTree := (.advance 0 2 t93437)
theorem t56770_ok : checkTreeNode 12 85 10 [1,9,8,7,0,4,0,6,0,2,3] [] [] t56770 = true := by
  dsimp only [t56770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93437_ok]
  decide +kernel
def t56769 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56769_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,0,6,0,2,3] [9] [] t56769 = true := by
  decide +kernel
def t56768 : CertTree := (.branch false t93432 [(2,t93433),(4,t93434),(6,t93435),(8,t93436)])
theorem t56768_ok : checkTreeNode 12 85 10 [1,8,0,7,0,4,0,6,0,2,3] [] [] t56768 = true := by
  dsimp only [t56768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93432_ok,t93433_ok,t93434_ok,t93435_ok,t93436_ok]
  decide +kernel
def t30385 : CertTree := (.conflictDup 2 4 8 11)
theorem t30385_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,4,0,8,2,3] [] [] t30385 = true := by
  decide +kernel
def t30384 : CertTree := (.branch false t56865 [(1,t56866),(4,t56867),(5,t56868),(8,t56869)])
theorem t30384_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,4,8,0,2,3] [] [] t30384 = true := by
  dsimp only [t30384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56865_ok,t56866_ok,t56867_ok,t56868_ok,t56869_ok]
  decide +kernel
def t30383 : CertTree := (.branch false t56860 [(1,t56861),(4,t56862),(7,t56863),(8,t56864)])
theorem t30383_ok : checkTreeNode 12 85 9 [1,0,6,7,0,8,4,0,0,2,3] [] [] t30383 = true := by
  dsimp only [t30383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56860_ok,t56861_ok,t56862_ok,t56863_ok,t56864_ok]
  decide +kernel
def t30382 : CertTree := (.branch false t56855 [(1,t56856),(5,t56857),(7,t56858),(8,t56859)])
theorem t30382_ok : checkTreeNode 12 85 9 [1,0,6,7,8,0,4,0,0,2,3] [] [] t30382 = true := by
  dsimp only [t30382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56855_ok,t56856_ok,t56857_ok,t56858_ok,t56859_ok]
  decide +kernel
def t30381 : CertTree := (.advance 0 2 t56854)
theorem t30381_ok : checkTreeNode 12 85 9 [1,8,6,7,0,0,4,0,0,2,3] [] [] t30381 = true := by
  dsimp only [t30381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56854_ok]
  decide +kernel
def t30380 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t30380_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,4,0,0,2,3] [8] [] t30380 = true := by
  decide +kernel
def t30379 : CertTree := (.branch false t56848 [(3,t56849),(4,t56850),(5,t56851),(7,t56852),(8,t56853)])
theorem t30379_ok : checkTreeNode 12 85 9 [1,7,6,0,0,0,4,0,0,2,3] [] [] t30379 = true := by
  dsimp only [t30379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56848_ok,t56849_ok,t56850_ok,t56851_ok,t56852_ok,t56853_ok]
  decide +kernel
def t30369 : CertTree := (.conflictDup 6 8 8 11)
theorem t30369_ok : checkTreeNode 12 85 9 [1,0,0,0,0,4,7,6,8,2,3] [] [] t30369 = true := by
  decide +kernel
def t30368 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30368_ok : checkTreeNode 12 85 9 [1,0,0,0,8,4,7,6,0,2,3] [] [] t30368 = true := by
  decide +kernel
def t30367 : CertTree := (.branch false t56801 [(1,t56802),(2,t56803),(4,t56804),(8,t56805)])
theorem t30367_ok : checkTreeNode 12 85 9 [1,0,0,8,0,4,7,6,0,2,3] [] [] t30367 = true := by
  dsimp only [t30367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56801_ok,t56802_ok,t56803_ok,t56804_ok,t56805_ok]
  decide +kernel
def t30366 : CertTree := (.branch false t56796 [(1,t56797),(3,t56798),(4,t56799),(8,t56800)])
theorem t30366_ok : checkTreeNode 12 85 9 [1,0,8,0,0,4,7,6,0,2,3] [] [] t30366 = true := by
  dsimp only [t30366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56796_ok,t56797_ok,t56798_ok,t56799_ok,t56800_ok]
  decide +kernel
def t30365 : CertTree := (.advance 0 2 t56795)
theorem t30365_ok : checkTreeNode 12 85 9 [1,8,0,0,0,4,7,6,0,2,3] [] [] t30365 = true := by
  dsimp only [t30365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56795_ok]
  decide +kernel
def t30364 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t30364_ok : checkTreeNode 12 85 9 [1,0,0,0,0,4,7,6,0,2,3] [8] [] t30364 = true := by
  decide +kernel
def t30363 : CertTree := (.dual 10001 [(234,p 0x2e59cc1ce51e6922082),(351,p 0x2a39cc1ce51a5922082),(351,p 0x2639cc1ce51a58e1882),(204,p 0x2639cc1ce51a48e1882),(410,p 0xf1ce61648e1882),(146,p 0xf1ce61648a1082),(29,p 0xf1ce61638a1082),(1140,p 0x1ce71238a1082)] [])
theorem t30363_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,0,6,8,2,3] [] [] t30363 = true := by
  decide +kernel
def t30362 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30362_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,8,6,0,2,3] [] [] t30362 = true := by
  decide +kernel
def t30361 : CertTree := (.branch false t56790 [(1,t56791),(2,t56792),(6,t56793),(8,t56794)])
theorem t30361_ok : checkTreeNode 12 85 9 [1,0,0,8,7,4,0,6,0,2,3] [] [] t30361 = true := by
  dsimp only [t30361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56790_ok,t56791_ok,t56792_ok,t56793_ok,t56794_ok]
  decide +kernel
def t30360 : CertTree := (.branch false t56785 [(1,t56786),(3,t56787),(6,t56788),(8,t56789)])
theorem t30360_ok : checkTreeNode 12 85 9 [1,0,8,0,7,4,0,6,0,2,3] [] [] t30360 = true := by
  dsimp only [t30360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56785_ok,t56786_ok,t56787_ok,t56788_ok,t56789_ok]
  decide +kernel
def t30359 : CertTree := (.advance 0 2 t56784)
theorem t30359_ok : checkTreeNode 12 85 9 [1,8,0,0,7,4,0,6,0,2,3] [] [] t30359 = true := by
  dsimp only [t30359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56784_ok]
  decide +kernel
def t30358 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t30358_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,0,6,0,2,3] [8] [] t30358 = true := by
  decide +kernel
def t30357 : CertTree := (.dual 10000 [(556,p 0x2641cc3c62904922082),(555,p 0x2241cc3c62904922082),(556,p 0x2241cc34629048e1882),(555,p 0x2239cc34629048a1082)] [])
theorem t30357_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,0,6,8,2,3] [] [] t30357 = true := by
  decide +kernel
def t30356 : CertTree := (.branch false t56779 [(1,t56780),(2,t56781),(4,t56782),(8,t56783)])
theorem t30356_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,8,6,0,2,3] [] [] t30356 = true := by
  dsimp only [t30356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56779_ok,t56780_ok,t56781_ok,t56782_ok,t56783_ok]
  decide +kernel
def t30355 : CertTree := (.branch false t56774 [(1,t56775),(2,t56776),(6,t56777),(8,t56778)])
theorem t30355_ok : checkTreeNode 12 85 9 [1,0,0,7,8,4,0,6,0,2,3] [] [] t30355 = true := by
  dsimp only [t30355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56774_ok,t56775_ok,t56776_ok,t56777_ok,t56778_ok]
  decide +kernel
def t30354 : CertTree := (.branch false t56769 [(1,t56770),(4,t56771),(6,t56772),(8,t56773)])
theorem t30354_ok : checkTreeNode 12 85 9 [1,0,8,7,0,4,0,6,0,2,3] [] [] t30354 = true := by
  dsimp only [t30354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56769_ok,t56770_ok,t56771_ok,t56772_ok,t56773_ok]
  decide +kernel
def t30353 : CertTree := (.advance 0 2 t56768)
theorem t30353_ok : checkTreeNode 12 85 9 [1,8,0,7,0,4,0,6,0,2,3] [] [] t30353 = true := by
  dsimp only [t30353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56768_ok]
  decide +kernel
def t30352 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t30352_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,0,6,0,2,3] [8] [] t30352 = true := by
  decide +kernel
def t15338 : CertTree := (.branch false t30380 [(1,t30381),(4,t30382),(5,t30383),(7,t30384),(8,t30385)])
theorem t15338_ok : checkTreeNode 12 85 8 [1,0,6,7,0,0,4,0,0,2,3] [] [] t15338 = true := by
  dsimp only [t15338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30380_ok,t30381_ok,t30382_ok,t30383_ok,t30384_ok,t30385_ok]
  decide +kernel
def t15337 : CertTree := (.advance 0 2 t30379)
theorem t15337_ok : checkTreeNode 12 85 8 [1,7,6,0,0,0,4,0,0,2,3] [] [] t15337 = true := by
  dsimp only [t15337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30379_ok]
  decide +kernel
def t15336 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t15336_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,4,0,0,2,3] [7] [] t15336 = true := by
  decide +kernel
def t15327 : CertTree := (.dual 10001 [(234,p 0x5cb39879e6922082),(351,p 0x54739879a5922082),(351,p 0x4c739879a58e1882),(204,p 0x4c739879a48e1882),(410,p 0x3c739869648e1882),(146,p 0x3c739869648a1082),(29,p 0x3c739869638a1082),(1140,p 0x739c59238a1082)] [])
theorem t15327_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,0,6,7,2,3] [] [] t15327 = true := by
  decide +kernel
def t15326 : CertTree := (.branch false t30364 [(1,t30365),(2,t30366),(3,t30367),(4,t30368),(8,t30369)])
theorem t15326_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,7,6,0,2,3] [] [] t15326 = true := by
  dsimp only [t15326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30364_ok,t30365_ok,t30366_ok,t30367_ok,t30368_ok,t30369_ok]
  decide +kernel
def t15325 : CertTree := (.branch false t30358 [(1,t30359),(2,t30360),(3,t30361),(6,t30362),(8,t30363)])
theorem t15325_ok : checkTreeNode 12 85 8 [1,0,0,0,7,4,0,6,0,2,3] [] [] t15325 = true := by
  dsimp only [t15325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30358_ok,t30359_ok,t30360_ok,t30361_ok,t30362_ok,t30363_ok]
  decide +kernel
def t15324 : CertTree := (.branch false t30352 [(1,t30353),(2,t30354),(4,t30355),(6,t30356),(8,t30357)])
theorem t15324_ok : checkTreeNode 12 85 8 [1,0,0,7,0,4,0,6,0,2,3] [] [] t15324 = true := by
  dsimp only [t15324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30352_ok,t30353_ok,t30354_ok,t30355_ok,t30356_ok,t30357_ok]
  decide +kernel
end Pure12L85
