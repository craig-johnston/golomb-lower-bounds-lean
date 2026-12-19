import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210973 : CertTree := (.conflictDup 1 4 8 11)
theorem t210973_ok : checkTreeNode 12 85 18 [1,4,10,11,13,7,9,3,17,2,6] [] [] t210973 = true := by
  decide +kernel
def t210972 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210972_ok : checkTreeNode 12 85 18 [1,4,10,11,13,7,9,3,0,2,6] [17] [] t210972 = true := by
  decide +kernel
def t210393 : CertTree := (.branch false t210972 [(8,t210973)])
theorem t210393_ok : checkTreeNode 12 85 17 [1,4,10,11,13,7,9,3,0,2,6] [] [] t210393 = true := by
  dsimp only [t210393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210972_ok,t210973_ok]
  decide +kernel
def t210392 : CertTree := (.conflictDup 1 4 8 11)
theorem t210392_ok : checkTreeNode 12 85 17 [1,4,9,11,10,7,12,3,16,2,6] [] [] t210392 = true := by
  decide +kernel
def t210391 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210391_ok : checkTreeNode 12 85 17 [1,4,9,11,10,7,12,3,0,2,6] [16] [] t210391 = true := by
  decide +kernel
def t208811 : CertTree := (.advance 5 7 t210393)
theorem t208811_ok : checkTreeNode 12 85 16 [1,4,10,11,13,7,9,3,0,2,6] [] [] t208811 = true := by
  dsimp only [t208811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210393_ok]
  decide +kernel
def t208810 : CertTree := (.branch false t210391 [(8,t210392)])
theorem t208810_ok : checkTreeNode 12 85 16 [1,4,9,11,10,7,12,3,0,2,6] [] [] t208810 = true := by
  dsimp only [t208810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210391_ok,t210392_ok]
  decide +kernel
def t203481 : CertTree := (.advance 0 3 t208811)
theorem t203481_ok : checkTreeNode 12 85 15 [1,4,10,11,13,7,9,3,0,2,6] [] [] t203481 = true := by
  dsimp only [t203481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208811_ok]
  decide +kernel
def t203480 : CertTree := (.advance 6 8 t208810)
theorem t203480_ok : checkTreeNode 12 85 15 [1,4,9,11,10,7,12,3,0,2,6] [] [] t203480 = true := by
  dsimp only [t203480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208810_ok]
  decide +kernel
def t190886 : CertTree := (.conflictDup 3 5 8 11)
theorem t190886_ok : checkTreeNode 12 85 14 [1,4,0,11,10,7,9,3,13,2,6] [] [] t190886 = true := by
  decide +kernel
def t190885 : CertTree := (.conflictDup 0 4 4 8)
theorem t190885_ok : checkTreeNode 12 85 14 [1,4,13,11,10,7,9,3,0,2,6] [] [] t190885 = true := by
  decide +kernel
def t190884 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190884_ok : checkTreeNode 12 85 14 [1,4,0,11,10,7,9,3,0,2,6] [13] [] t190884 = true := by
  decide +kernel
def t190883 : CertTree := (.conflictDup 3 5 8 11)
theorem t190883_ok : checkTreeNode 12 85 14 [1,4,0,10,11,7,9,3,13,2,6] [] [] t190883 = true := by
  decide +kernel
def t190882 : CertTree := (.conflictDup 1 4 4 7)
theorem t190882_ok : checkTreeNode 12 85 14 [1,4,13,10,11,7,9,3,0,2,6] [] [] t190882 = true := by
  decide +kernel
def t190881 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190881_ok : checkTreeNode 12 85 14 [1,4,0,10,11,7,9,3,0,2,6] [13] [] t190881 = true := by
  decide +kernel
def t190880 : CertTree := (.conflictDup 0 3 8 10)
theorem t190880_ok : checkTreeNode 12 85 14 [1,4,10,0,11,7,9,3,13,2,6] [] [] t190880 = true := by
  decide +kernel
def t190879 : CertTree := (.conflictDup 1 4 4 7)
theorem t190879_ok : checkTreeNode 12 85 14 [1,4,10,13,11,7,9,3,0,2,6] [] [] t190879 = true := by
  decide +kernel
def t190878 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190878_ok : checkTreeNode 12 85 14 [1,4,10,0,11,7,9,3,0,2,6] [13] [] t190878 = true := by
  decide +kernel
def t190877 : CertTree := (.conflictDup 2 4 8 11)
theorem t190877_ok : checkTreeNode 12 85 14 [1,4,10,11,0,7,9,3,13,2,6] [] [] t190877 = true := by
  decide +kernel
def t190876 : CertTree := (.advance 1 3 t203481)
theorem t190876_ok : checkTreeNode 12 85 14 [1,4,10,11,13,7,9,3,0,2,6] [] [] t190876 = true := by
  dsimp only [t190876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203481_ok]
  decide +kernel
def t190875 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190875_ok : checkTreeNode 12 85 14 [1,4,10,11,0,7,9,3,0,2,6] [13] [] t190875 = true := by
  decide +kernel
def t190874 : CertTree := (.advance 0 3 t203480)
theorem t190874_ok : checkTreeNode 12 85 14 [1,4,9,11,10,7,12,3,0,2,6] [] [] t190874 = true := by
  dsimp only [t190874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203480_ok]
  decide +kernel
def t190873 : CertTree := (.conflictDup 3 5 7 10)
theorem t190873_ok : checkTreeNode 12 85 14 [1,4,0,11,7,10,9,3,13,2,6] [] [] t190873 = true := by
  decide +kernel
def t190872 : CertTree := (.conflictDup 0 4 4 8)
theorem t190872_ok : checkTreeNode 12 85 14 [1,4,13,11,7,10,9,3,0,2,6] [] [] t190872 = true := by
  decide +kernel
def t190871 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190871_ok : checkTreeNode 12 85 14 [1,4,0,11,7,10,9,3,0,2,6] [13] [] t190871 = true := by
  decide +kernel
def t190870 : CertTree := (.conflictDup 1 3 8 10)
theorem t190870_ok : checkTreeNode 12 85 14 [1,4,11,0,7,10,9,3,13,2,6] [] [] t190870 = true := by
  decide +kernel
def t190869 : CertTree := (.conflictDup 0 4 4 8)
theorem t190869_ok : checkTreeNode 12 85 14 [1,4,11,13,7,10,9,3,0,2,6] [] [] t190869 = true := by
  decide +kernel
def t190868 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190868_ok : checkTreeNode 12 85 14 [1,4,11,0,7,10,9,3,0,2,6] [13] [] t190868 = true := by
  decide +kernel
def t190867 : CertTree := (.conflictDup 0 3 8 10)
theorem t190867_ok : checkTreeNode 12 85 14 [1,4,10,0,7,11,9,3,13,2,6] [] [] t190867 = true := by
  decide +kernel
def t190866 : CertTree := (.conflictDup 2 4 5 8)
theorem t190866_ok : checkTreeNode 12 85 14 [1,4,10,13,7,11,9,3,0,2,6] [] [] t190866 = true := by
  decide +kernel
def t190865 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190865_ok : checkTreeNode 12 85 14 [1,4,10,0,7,11,9,3,0,2,6] [13] [] t190865 = true := by
  decide +kernel
def t190864 : CertTree := (.conflictDup 4 6 8 11)
theorem t190864_ok : checkTreeNode 12 85 14 [1,4,0,7,11,10,9,3,13,2,6] [] [] t190864 = true := by
  decide +kernel
def t190863 : CertTree := (.conflictDup 0 3 3 5)
theorem t190863_ok : checkTreeNode 12 85 14 [1,4,13,7,11,10,9,3,0,2,6] [] [] t190863 = true := by
  decide +kernel
def t190862 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190862_ok : checkTreeNode 12 85 14 [1,4,0,7,11,10,9,3,0,2,6] [13] [] t190862 = true := by
  decide +kernel
def t165902 : CertTree := (.branch false t190884 [(2,t190885),(8,t190886)])
theorem t165902_ok : checkTreeNode 12 85 13 [1,4,0,11,10,7,9,3,0,2,6] [] [] t165902 = true := by
  dsimp only [t165902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190884_ok,t190885_ok,t190886_ok]
  decide +kernel
def t165901 : CertTree := (.branch false t190881 [(2,t190882),(8,t190883)])
theorem t165901_ok : checkTreeNode 12 85 13 [1,4,0,10,11,7,9,3,0,2,6] [] [] t165901 = true := by
  dsimp only [t165901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190881_ok,t190882_ok,t190883_ok]
  decide +kernel
def t165900 : CertTree := (.branch false t190878 [(3,t190879),(8,t190880)])
theorem t165900_ok : checkTreeNode 12 85 13 [1,4,10,0,11,7,9,3,0,2,6] [] [] t165900 = true := by
  dsimp only [t165900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190878_ok,t190879_ok,t190880_ok]
  decide +kernel
def t165899 : CertTree := (.branch false t190875 [(4,t190876),(8,t190877)])
theorem t165899_ok : checkTreeNode 12 85 13 [1,4,10,11,0,7,9,3,0,2,6] [] [] t165899 = true := by
  dsimp only [t165899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190875_ok,t190876_ok,t190877_ok]
  decide +kernel
def t165898 : CertTree := (.conflictDup 6 8 8 10)
theorem t165898_ok : checkTreeNode 12 85 13 [1,4,0,10,9,7,11,3,12,2,6] [] [] t165898 = true := by
  decide +kernel
def t165897 : CertTree := (.conflictDup 0 4 4 7)
theorem t165897_ok : checkTreeNode 12 85 13 [1,4,12,10,9,7,11,3,0,2,6] [] [] t165897 = true := by
  decide +kernel
def t165896 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165896_ok : checkTreeNode 12 85 13 [1,4,0,10,9,7,11,3,0,2,6] [12] [] t165896 = true := by
  decide +kernel
def t165895 : CertTree := (.conflictDup 3 5 8 11)
theorem t165895_ok : checkTreeNode 12 85 13 [1,4,10,11,9,7,0,3,12,2,6] [] [] t165895 = true := by
  decide +kernel
def t165894 : CertTree := (.conflictDup 0 3 6 8)
theorem t165894_ok : checkTreeNode 12 85 13 [1,4,10,11,9,7,12,3,0,2,6] [] [] t165894 = true := by
  decide +kernel
def t165893 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165893_ok : checkTreeNode 12 85 13 [1,4,10,11,9,7,0,3,0,2,6] [12] [] t165893 = true := by
  decide +kernel
def t165892 : CertTree := (.conflictDup 6 8 8 10)
theorem t165892_ok : checkTreeNode 12 85 13 [1,4,0,9,10,7,11,3,12,2,6] [] [] t165892 = true := by
  decide +kernel
def t165891 : CertTree := (.conflictDup 2 4 5 8)
theorem t165891_ok : checkTreeNode 12 85 13 [1,4,12,9,10,7,11,3,0,2,6] [] [] t165891 = true := by
  decide +kernel
def t165890 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165890_ok : checkTreeNode 12 85 13 [1,4,0,9,10,7,11,3,0,2,6] [12] [] t165890 = true := by
  decide +kernel
def t165889 : CertTree := (.conflictDup 2 4 8 11)
theorem t165889_ok : checkTreeNode 12 85 13 [1,4,11,9,10,7,0,3,12,2,6] [] [] t165889 = true := by
  decide +kernel
def t165888 : CertTree := (.conflictDup 1 3 6 8)
theorem t165888_ok : checkTreeNode 12 85 13 [1,4,11,9,10,7,12,3,0,2,6] [] [] t165888 = true := by
  decide +kernel
def t165887 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165887_ok : checkTreeNode 12 85 13 [1,4,11,9,10,7,0,3,0,2,6] [12] [] t165887 = true := by
  decide +kernel
def t165886 : CertTree := (.conflictDup 3 5 8 11)
theorem t165886_ok : checkTreeNode 12 85 13 [1,4,10,9,11,7,0,3,12,2,6] [] [] t165886 = true := by
  decide +kernel
def t165885 : CertTree := (.conflictDup 0 3 6 8)
theorem t165885_ok : checkTreeNode 12 85 13 [1,4,10,9,11,7,12,3,0,2,6] [] [] t165885 = true := by
  decide +kernel
def t165884 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165884_ok : checkTreeNode 12 85 13 [1,4,10,9,11,7,0,3,0,2,6] [12] [] t165884 = true := by
  decide +kernel
def t165883 : CertTree := (.conflictDup 2 4 8 11)
theorem t165883_ok : checkTreeNode 12 85 13 [1,4,9,11,10,7,0,3,12,2,6] [] [] t165883 = true := by
  decide +kernel
def t165882 : CertTree := (.advance 1 3 t190874)
theorem t165882_ok : checkTreeNode 12 85 13 [1,4,9,11,10,7,12,3,0,2,6] [] [] t165882 = true := by
  dsimp only [t165882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190874_ok]
  decide +kernel
def t165881 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165881_ok : checkTreeNode 12 85 13 [1,4,9,11,10,7,0,3,0,2,6] [12] [] t165881 = true := by
  decide +kernel
def t165880 : CertTree := (.conflictDup 0 3 8 10)
theorem t165880_ok : checkTreeNode 12 85 13 [1,4,9,10,11,7,0,3,12,2,6] [] [] t165880 = true := by
  decide +kernel
def t165879 : CertTree := (.conflictDup 2 4 5 7)
theorem t165879_ok : checkTreeNode 12 85 13 [1,4,9,10,11,7,12,3,0,2,6] [] [] t165879 = true := by
  decide +kernel
def t165878 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165878_ok : checkTreeNode 12 85 13 [1,4,9,10,11,7,0,3,0,2,6] [12] [] t165878 = true := by
  decide +kernel
def t165877 : CertTree := (.branch false t190871 [(2,t190872),(8,t190873)])
theorem t165877_ok : checkTreeNode 12 85 13 [1,4,0,11,7,10,9,3,0,2,6] [] [] t165877 = true := by
  dsimp only [t165877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190871_ok,t190872_ok,t190873_ok]
  decide +kernel
def t165876 : CertTree := (.branch false t190868 [(3,t190869),(8,t190870)])
theorem t165876_ok : checkTreeNode 12 85 13 [1,4,11,0,7,10,9,3,0,2,6] [] [] t165876 = true := by
  dsimp only [t165876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190868_ok,t190869_ok,t190870_ok]
  decide +kernel
def t165875 : CertTree := (.branch false t190865 [(3,t190866),(8,t190867)])
theorem t165875_ok : checkTreeNode 12 85 13 [1,4,10,0,7,11,9,3,0,2,6] [] [] t165875 = true := by
  dsimp only [t165875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190865_ok,t190866_ok,t190867_ok]
  decide +kernel
def t165874 : CertTree := (.conflictDup 3 6 6 10)
theorem t165874_ok : checkTreeNode 12 85 13 [1,4,0,11,7,9,10,3,12,2,6] [] [] t165874 = true := by
  decide +kernel
def t165873 : CertTree := (.conflictDup 1 3 4 6)
theorem t165873_ok : checkTreeNode 12 85 13 [1,4,12,11,7,9,10,3,0,2,6] [] [] t165873 = true := by
  decide +kernel
def t165872 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165872_ok : checkTreeNode 12 85 13 [1,4,0,11,7,9,10,3,0,2,6] [12] [] t165872 = true := by
  decide +kernel
def t165871 : CertTree := (.conflictDup 5 7 8 11)
theorem t165871_ok : checkTreeNode 12 85 13 [1,4,0,10,7,9,11,3,12,2,6] [] [] t165871 = true := by
  decide +kernel
def t165870 : CertTree := (.conflictDup 0 4 4 7)
theorem t165870_ok : checkTreeNode 12 85 13 [1,4,12,10,7,9,11,3,0,2,6] [] [] t165870 = true := by
  decide +kernel
def t165869 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165869_ok : checkTreeNode 12 85 13 [1,4,0,10,7,9,11,3,0,2,6] [12] [] t165869 = true := by
  decide +kernel
def t165868 : CertTree := (.conflictDup 6 8 8 10)
theorem t165868_ok : checkTreeNode 12 85 13 [1,4,0,9,7,10,11,3,12,2,6] [] [] t165868 = true := by
  decide +kernel
def t165867 : CertTree := (.conflictDup 2 4 5 7)
theorem t165867_ok : checkTreeNode 12 85 13 [1,4,12,9,7,10,11,3,0,2,6] [] [] t165867 = true := by
  decide +kernel
def t165866 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165866_ok : checkTreeNode 12 85 13 [1,4,0,9,7,10,11,3,0,2,6] [12] [] t165866 = true := by
  decide +kernel
def t165865 : CertTree := (.branch false t190862 [(2,t190863),(8,t190864)])
theorem t165865_ok : checkTreeNode 12 85 13 [1,4,0,7,11,10,9,3,0,2,6] [] [] t165865 = true := by
  dsimp only [t165865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190862_ok,t190863_ok,t190864_ok]
  decide +kernel
def t165864 : CertTree := (.conflictDup 4 6 8 11)
theorem t165864_ok : checkTreeNode 12 85 13 [1,4,0,7,11,9,10,3,12,2,6] [] [] t165864 = true := by
  decide +kernel
def t165863 : CertTree := (.conflictDup 2 4 5 7)
theorem t165863_ok : checkTreeNode 12 85 13 [1,4,12,7,11,9,10,3,0,2,6] [] [] t165863 = true := by
  decide +kernel
def t165862 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165862_ok : checkTreeNode 12 85 13 [1,4,0,7,11,9,10,3,0,2,6] [12] [] t165862 = true := by
  decide +kernel
def t165861 : CertTree := (.conflictDup 5 7 8 11)
theorem t165861_ok : checkTreeNode 12 85 13 [1,4,0,7,10,9,11,3,12,2,6] [] [] t165861 = true := by
  decide +kernel
def t165860 : CertTree := (.conflictDup 1 4 5 8)
theorem t165860_ok : checkTreeNode 12 85 13 [1,4,12,7,10,9,11,3,0,2,6] [] [] t165860 = true := by
  decide +kernel
def t165859 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165859_ok : checkTreeNode 12 85 13 [1,4,0,7,10,9,11,3,0,2,6] [12] [] t165859 = true := by
  decide +kernel
def t165858 : CertTree := (.conflictDup 6 8 8 10)
theorem t165858_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,11,3,12,2,6] [] [] t165858 = true := by
  decide +kernel
def t165857 : CertTree := (.conflictDup 0 4 5 8)
theorem t165857_ok : checkTreeNode 12 85 13 [1,4,12,7,9,10,11,3,0,2,6] [] [] t165857 = true := by
  decide +kernel
def t165856 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165856_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,11,3,0,2,6] [12] [] t165856 = true := by
  decide +kernel
def t129575 : CertTree := (.conflictDup 5 8 8 11)
theorem t129575_ok : checkTreeNode 12 85 12 [1,4,0,0,10,7,9,3,11,2,6] [] [] t129575 = true := by
  decide +kernel
def t129574 : CertTree := (.advance 6 8 t165902)
theorem t129574_ok : checkTreeNode 12 85 12 [1,4,0,11,10,7,9,3,0,2,6] [] [] t129574 = true := by
  dsimp only [t129574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165902_ok]
  decide +kernel
def t129573 : CertTree := (.conflictDup 0 3 5 7)
theorem t129573_ok : checkTreeNode 12 85 12 [1,4,11,0,10,7,9,3,0,2,6] [] [] t129573 = true := by
  decide +kernel
def t129572 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129572_ok : checkTreeNode 12 85 12 [1,4,0,0,10,7,9,3,0,2,6] [11] [] t129572 = true := by
  decide +kernel
def t129571 : CertTree := (.conflictDup 5 8 8 11)
theorem t129571_ok : checkTreeNode 12 85 12 [1,4,0,10,0,7,9,3,11,2,6] [] [] t129571 = true := by
  decide +kernel
def t129570 : CertTree := (.advance 6 8 t165901)
theorem t129570_ok : checkTreeNode 12 85 12 [1,4,0,10,11,7,9,3,0,2,6] [] [] t129570 = true := by
  dsimp only [t129570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165901_ok]
  decide +kernel
def t129569 : CertTree := (.conflictDup 0 3 5 7)
theorem t129569_ok : checkTreeNode 12 85 12 [1,4,11,10,0,7,9,3,0,2,6] [] [] t129569 = true := by
  decide +kernel
def t129568 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129568_ok : checkTreeNode 12 85 12 [1,4,0,10,0,7,9,3,0,2,6] [11] [] t129568 = true := by
  decide +kernel
def t129567 : CertTree := (.conflictDup 5 8 8 11)
theorem t129567_ok : checkTreeNode 12 85 12 [1,4,10,0,0,7,9,3,11,2,6] [] [] t129567 = true := by
  decide +kernel
def t129566 : CertTree := (.advance 6 8 t165900)
theorem t129566_ok : checkTreeNode 12 85 12 [1,4,10,0,11,7,9,3,0,2,6] [] [] t129566 = true := by
  dsimp only [t129566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165900_ok]
  decide +kernel
def t129565 : CertTree := (.advance 6 8 t165899)
theorem t129565_ok : checkTreeNode 12 85 12 [1,4,10,11,0,7,9,3,0,2,6] [] [] t129565 = true := by
  dsimp only [t129565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165899_ok]
  decide +kernel
def t129564 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t129564_ok : checkTreeNode 12 85 12 [1,4,10,0,0,7,9,3,0,2,6] [11] [] t129564 = true := by
  decide +kernel
def t129563 : CertTree := (.conflictDup 6 8 8 10)
theorem t129563_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,10,3,11,2,6] [] [] t129563 = true := by
  decide +kernel
def t129562 : CertTree := (.conflictDup 3 5 5 8)
theorem t129562_ok : checkTreeNode 12 85 12 [1,4,0,11,9,7,10,3,0,2,6] [] [] t129562 = true := by
  decide +kernel
def t129561 : CertTree := (.conflictDup 0 3 4 6)
theorem t129561_ok : checkTreeNode 12 85 12 [1,4,11,0,9,7,10,3,0,2,6] [] [] t129561 = true := by
  decide +kernel
def t129560 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129560_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,10,3,0,2,6] [11] [] t129560 = true := by
  decide +kernel
def t129559 : CertTree := (.conflictDup 3 5 8 11)
theorem t129559_ok : checkTreeNode 12 85 12 [1,4,0,10,9,7,0,3,11,2,6] [] [] t129559 = true := by
  decide +kernel
def t129558 : CertTree := (.branch false t165896 [(2,t165897),(8,t165898)])
theorem t129558_ok : checkTreeNode 12 85 12 [1,4,0,10,9,7,11,3,0,2,6] [] [] t129558 = true := by
  dsimp only [t129558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165896_ok,t165897_ok,t165898_ok]
  decide +kernel
def t129557 : CertTree := (.conflictDup 0 3 4 6)
theorem t129557_ok : checkTreeNode 12 85 12 [1,4,11,10,9,7,0,3,0,2,6] [] [] t129557 = true := by
  decide +kernel
def t129556 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129556_ok : checkTreeNode 12 85 12 [1,4,0,10,9,7,0,3,0,2,6] [11] [] t129556 = true := by
  decide +kernel
def t129555 : CertTree := (.conflictDup 4 6 7 10)
theorem t129555_ok : checkTreeNode 12 85 12 [1,4,10,0,9,7,0,3,11,2,6] [] [] t129555 = true := by
  decide +kernel
def t129554 : CertTree := (.conflictDup 1 3 6 8)
theorem t129554_ok : checkTreeNode 12 85 12 [1,4,10,0,9,7,11,3,0,2,6] [] [] t129554 = true := by
  decide +kernel
def t129553 : CertTree := (.branch false t165893 [(6,t165894),(8,t165895)])
theorem t129553_ok : checkTreeNode 12 85 12 [1,4,10,11,9,7,0,3,0,2,6] [] [] t129553 = true := by
  dsimp only [t129553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165893_ok,t165894_ok,t165895_ok]
  decide +kernel
def t129552 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129552_ok : checkTreeNode 12 85 12 [1,4,10,0,9,7,0,3,0,2,6] [11] [] t129552 = true := by
  decide +kernel
def t129551 : CertTree := (.conflictDup 6 8 8 10)
theorem t129551_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,10,3,11,2,6] [] [] t129551 = true := by
  decide +kernel
def t129550 : CertTree := (.conflictDup 3 5 5 8)
theorem t129550_ok : checkTreeNode 12 85 12 [1,4,0,9,11,7,10,3,0,2,6] [] [] t129550 = true := by
  decide +kernel
def t129549 : CertTree := (.conflictDup 2 4 5 8)
theorem t129549_ok : checkTreeNode 12 85 12 [1,4,11,9,0,7,10,3,0,2,6] [] [] t129549 = true := by
  decide +kernel
def t129548 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129548_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,10,3,0,2,6] [11] [] t129548 = true := by
  decide +kernel
def t129547 : CertTree := (.conflictDup 3 5 8 11)
theorem t129547_ok : checkTreeNode 12 85 12 [1,4,0,9,10,7,0,3,11,2,6] [] [] t129547 = true := by
  decide +kernel
def t129546 : CertTree := (.branch false t165890 [(2,t165891),(8,t165892)])
theorem t129546_ok : checkTreeNode 12 85 12 [1,4,0,9,10,7,11,3,0,2,6] [] [] t129546 = true := by
  dsimp only [t129546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165890_ok,t165891_ok,t165892_ok]
  decide +kernel
def t129545 : CertTree := (.branch false t165887 [(6,t165888),(8,t165889)])
theorem t129545_ok : checkTreeNode 12 85 12 [1,4,11,9,10,7,0,3,0,2,6] [] [] t129545 = true := by
  dsimp only [t129545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165887_ok,t165888_ok,t165889_ok]
  decide +kernel
def t129544 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129544_ok : checkTreeNode 12 85 12 [1,4,0,9,10,7,0,3,0,2,6] [11] [] t129544 = true := by
  decide +kernel
def t129543 : CertTree := (.conflictDup 2 4 8 11)
theorem t129543_ok : checkTreeNode 12 85 12 [1,4,10,9,0,7,0,3,11,2,6] [] [] t129543 = true := by
  decide +kernel
def t129542 : CertTree := (.conflictDup 1 3 6 8)
theorem t129542_ok : checkTreeNode 12 85 12 [1,4,10,9,0,7,11,3,0,2,6] [] [] t129542 = true := by
  decide +kernel
def t129541 : CertTree := (.branch false t165884 [(6,t165885),(8,t165886)])
theorem t129541_ok : checkTreeNode 12 85 12 [1,4,10,9,11,7,0,3,0,2,6] [] [] t129541 = true := by
  dsimp only [t129541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165884_ok,t165885_ok,t165886_ok]
  decide +kernel
def t129540 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129540_ok : checkTreeNode 12 85 12 [1,4,10,9,0,7,0,3,0,2,6] [11] [] t129540 = true := by
  decide +kernel
def t129539 : CertTree := (.conflictDup 1 3 8 10)
theorem t129539_ok : checkTreeNode 12 85 12 [1,4,9,0,10,7,0,3,11,2,6] [] [] t129539 = true := by
  decide +kernel
def t129538 : CertTree := (.conflictDup 0 3 6 8)
theorem t129538_ok : checkTreeNode 12 85 12 [1,4,9,0,10,7,11,3,0,2,6] [] [] t129538 = true := by
  decide +kernel
def t129537 : CertTree := (.branch false t165881 [(6,t165882),(8,t165883)])
theorem t129537_ok : checkTreeNode 12 85 12 [1,4,9,11,10,7,0,3,0,2,6] [] [] t129537 = true := by
  dsimp only [t129537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165881_ok,t165882_ok,t165883_ok]
  decide +kernel
def t129536 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129536_ok : checkTreeNode 12 85 12 [1,4,9,0,10,7,0,3,0,2,6] [11] [] t129536 = true := by
  decide +kernel
def t129535 : CertTree := (.conflictDup 2 4 8 11)
theorem t129535_ok : checkTreeNode 12 85 12 [1,4,9,10,0,7,0,3,11,2,6] [] [] t129535 = true := by
  decide +kernel
def t129534 : CertTree := (.conflictDup 0 3 6 8)
theorem t129534_ok : checkTreeNode 12 85 12 [1,4,9,10,0,7,11,3,0,2,6] [] [] t129534 = true := by
  decide +kernel
def t129533 : CertTree := (.branch false t165878 [(6,t165879),(8,t165880)])
theorem t129533_ok : checkTreeNode 12 85 12 [1,4,9,10,11,7,0,3,0,2,6] [] [] t129533 = true := by
  dsimp only [t129533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165878_ok,t165879_ok,t165880_ok]
  decide +kernel
def t129532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129532_ok : checkTreeNode 12 85 12 [1,4,9,10,0,7,0,3,0,2,6] [11] [] t129532 = true := by
  decide +kernel
def t129531 : CertTree := (.conflictDup 5 7 8 11)
theorem t129531_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,9,3,11,2,6] [] [] t129531 = true := by
  decide +kernel
def t129530 : CertTree := (.advance 6 8 t165877)
theorem t129530_ok : checkTreeNode 12 85 12 [1,4,0,11,7,10,9,3,0,2,6] [] [] t129530 = true := by
  dsimp only [t129530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165877_ok]
  decide +kernel
def t129529 : CertTree := (.advance 6 8 t165876)
theorem t129529_ok : checkTreeNode 12 85 12 [1,4,11,0,7,10,9,3,0,2,6] [] [] t129529 = true := by
  dsimp only [t129529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165876_ok]
  decide +kernel
def t129528 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129528_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,9,3,0,2,6] [11] [] t129528 = true := by
  decide +kernel
def t129527 : CertTree := (.conflictDup 1 3 7 9)
theorem t129527_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,9,3,11,2,6] [] [] t129527 = true := by
  decide +kernel
def t129526 : CertTree := (.advance 6 8 t165875)
theorem t129526_ok : checkTreeNode 12 85 12 [1,4,10,0,7,11,9,3,0,2,6] [] [] t129526 = true := by
  dsimp only [t129526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165875_ok]
  decide +kernel
def t129525 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t129525_ok : checkTreeNode 12 85 12 [1,4,10,11,7,0,9,3,0,2,6] [] [] t129525 = true := by
  decide +kernel
def t129524 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129524_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,9,3,0,2,6] [11] [] t129524 = true := by
  decide +kernel
def t129523 : CertTree := (.conflictDup 5 7 8 11)
theorem t129523_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,10,3,11,2,6] [] [] t129523 = true := by
  decide +kernel
def t129522 : CertTree := (.branch false t165872 [(2,t165873),(8,t165874)])
theorem t129522_ok : checkTreeNode 12 85 12 [1,4,0,11,7,9,10,3,0,2,6] [] [] t129522 = true := by
  dsimp only [t129522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165872_ok,t165873_ok,t165874_ok]
  decide +kernel
def t129521 : CertTree := (.conflictDup 0 3 4 6)
theorem t129521_ok : checkTreeNode 12 85 12 [1,4,11,0,7,9,10,3,0,2,6] [] [] t129521 = true := by
  decide +kernel
def t129520 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129520_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,10,3,0,2,6] [11] [] t129520 = true := by
  decide +kernel
def t129519 : CertTree := (.conflictDup 4 6 7 10)
theorem t129519_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,0,3,11,2,6] [] [] t129519 = true := by
  decide +kernel
def t129518 : CertTree := (.branch false t165869 [(2,t165870),(8,t165871)])
theorem t129518_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,11,3,0,2,6] [] [] t129518 = true := by
  dsimp only [t129518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165869_ok,t165870_ok,t165871_ok]
  decide +kernel
def t129517 : CertTree := (.conflictDup 0 3 4 6)
theorem t129517_ok : checkTreeNode 12 85 12 [1,4,11,10,7,9,0,3,0,2,6] [] [] t129517 = true := by
  decide +kernel
def t129516 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129516_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,0,3,0,2,6] [11] [] t129516 = true := by
  decide +kernel
def t129515 : CertTree := (.conflictDup 4 6 7 10)
theorem t129515_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,0,3,11,2,6] [] [] t129515 = true := by
  decide +kernel
def t129514 : CertTree := (.conflictDup 1 3 6 8)
theorem t129514_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,11,3,0,2,6] [] [] t129514 = true := by
  decide +kernel
def t129513 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129513_ok : checkTreeNode 12 85 12 [1,4,10,11,7,9,0,3,0,2,6] [] [] t129513 = true := by
  decide +kernel
def t129512 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129512_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,0,3,0,2,6] [11] [] t129512 = true := by
  decide +kernel
def t129511 : CertTree := (.conflictDup 3 5 7 10)
theorem t129511_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,0,3,11,2,6] [] [] t129511 = true := by
  decide +kernel
def t129510 : CertTree := (.branch false t165866 [(2,t165867),(8,t165868)])
theorem t129510_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,11,3,0,2,6] [] [] t129510 = true := by
  dsimp only [t129510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165866_ok,t165867_ok,t165868_ok]
  decide +kernel
def t129509 : CertTree := (.conflictDup 0 3 3 5)
theorem t129509_ok : checkTreeNode 12 85 12 [1,4,11,9,7,10,0,3,0,2,6] [] [] t129509 = true := by
  decide +kernel
def t129508 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129508_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,0,3,0,2,6] [11] [] t129508 = true := by
  decide +kernel
def t129507 : CertTree := (.conflictDup 1 3 8 10)
theorem t129507_ok : checkTreeNode 12 85 12 [1,4,9,0,7,10,0,3,11,2,6] [] [] t129507 = true := by
  decide +kernel
def t129506 : CertTree := (.conflictDup 0 3 6 8)
theorem t129506_ok : checkTreeNode 12 85 12 [1,4,9,0,7,10,11,3,0,2,6] [] [] t129506 = true := by
  decide +kernel
def t129505 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129505_ok : checkTreeNode 12 85 12 [1,4,9,11,7,10,0,3,0,2,6] [] [] t129505 = true := by
  decide +kernel
def t129504 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129504_ok : checkTreeNode 12 85 12 [1,4,9,0,7,10,0,3,0,2,6] [11] [] t129504 = true := by
  decide +kernel
def t129503 : CertTree := (.conflictDup 5 7 8 11)
theorem t129503_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,9,3,11,2,6] [] [] t129503 = true := by
  decide +kernel
def t129502 : CertTree := (.advance 6 8 t165865)
theorem t129502_ok : checkTreeNode 12 85 12 [1,4,0,7,11,10,9,3,0,2,6] [] [] t129502 = true := by
  dsimp only [t129502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165865_ok]
  decide +kernel
def t129501 : CertTree := (.conflictDup 1 4 5 8)
theorem t129501_ok : checkTreeNode 12 85 12 [1,4,11,7,0,10,9,3,0,2,6] [] [] t129501 = true := by
  decide +kernel
def t129500 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129500_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,9,3,0,2,6] [11] [] t129500 = true := by
  decide +kernel
def t129499 : CertTree := (.conflictDup 5 7 8 11)
theorem t129499_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,10,3,11,2,6] [] [] t129499 = true := by
  decide +kernel
def t129498 : CertTree := (.branch false t165862 [(2,t165863),(8,t165864)])
theorem t129498_ok : checkTreeNode 12 85 12 [1,4,0,7,11,9,10,3,0,2,6] [] [] t129498 = true := by
  dsimp only [t129498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165862_ok,t165863_ok,t165864_ok]
  decide +kernel
def t129497 : CertTree := (.conflictDup 1 4 5 8)
theorem t129497_ok : checkTreeNode 12 85 12 [1,4,11,7,0,9,10,3,0,2,6] [] [] t129497 = true := by
  decide +kernel
def t129496 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129496_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,10,3,0,2,6] [11] [] t129496 = true := by
  decide +kernel
def t129495 : CertTree := (.conflictDup 4 6 8 11)
theorem t129495_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,0,3,11,2,6] [] [] t129495 = true := by
  decide +kernel
def t129494 : CertTree := (.branch false t165859 [(2,t165860),(8,t165861)])
theorem t129494_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,11,3,0,2,6] [] [] t129494 = true := by
  dsimp only [t129494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165859_ok,t165860_ok,t165861_ok]
  decide +kernel
def t129493 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129493_ok : checkTreeNode 12 85 12 [1,4,11,7,10,9,0,3,0,2,6] [] [] t129493 = true := by
  decide +kernel
def t129492 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129492_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,0,3,0,2,6] [11] [] t129492 = true := by
  decide +kernel
def t129491 : CertTree := (.conflictDup 4 6 8 11)
theorem t129491_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,0,3,11,2,6] [] [] t129491 = true := by
  decide +kernel
def t129490 : CertTree := (.branch false t165856 [(2,t165857),(8,t165858)])
theorem t129490_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,11,3,0,2,6] [] [] t129490 = true := by
  dsimp only [t129490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165856_ok,t165857_ok,t165858_ok]
  decide +kernel
def t129489 : CertTree := (.conflictDup 0 3 3 5)
theorem t129489_ok : checkTreeNode 12 85 12 [1,4,11,7,9,10,0,3,0,2,6] [] [] t129489 = true := by
  decide +kernel
def t129488 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129488_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,0,3,0,2,6] [11] [] t129488 = true := by
  decide +kernel
def t91972 : CertTree := (.conflictDup 6 8 8 10)
theorem t91972_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,9,3,10,2,6] [] [] t91972 = true := by
  decide +kernel
def t91971 : CertTree := (.branch false t129572 [(2,t129573),(3,t129574),(8,t129575)])
theorem t91971_ok : checkTreeNode 12 85 11 [1,4,0,0,10,7,9,3,0,2,6] [] [] t91971 = true := by
  dsimp only [t91971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129572_ok,t129573_ok,t129574_ok,t129575_ok]
  decide +kernel
def t91970 : CertTree := (.branch false t129568 [(2,t129569),(4,t129570),(8,t129571)])
theorem t91970_ok : checkTreeNode 12 85 11 [1,4,0,10,0,7,9,3,0,2,6] [] [] t91970 = true := by
  dsimp only [t91970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129568_ok,t129569_ok,t129570_ok,t129571_ok]
  decide +kernel
def t91969 : CertTree := (.branch false t129564 [(3,t129565),(4,t129566),(8,t129567)])
theorem t91969_ok : checkTreeNode 12 85 11 [1,4,10,0,0,7,9,3,0,2,6] [] [] t91969 = true := by
  dsimp only [t91969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129564_ok,t129565_ok,t129566_ok,t129567_ok]
  decide +kernel
def t91968 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t91968_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,9,3,0,2,6] [10] [] t91968 = true := by
  decide +kernel
def t91967 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t91967_ok : checkTreeNode 12 85 11 [1,4,0,0,9,7,0,3,10,2,6] [] [] t91967 = true := by
  decide +kernel
def t91966 : CertTree := (.branch false t129560 [(2,t129561),(3,t129562),(8,t129563)])
theorem t91966_ok : checkTreeNode 12 85 11 [1,4,0,0,9,7,10,3,0,2,6] [] [] t91966 = true := by
  dsimp only [t91966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129560_ok,t129561_ok,t129562_ok,t129563_ok]
  decide +kernel
def t91965 : CertTree := (.branch false t129556 [(2,t129557),(6,t129558),(8,t129559)])
theorem t91965_ok : checkTreeNode 12 85 11 [1,4,0,10,9,7,0,3,0,2,6] [] [] t91965 = true := by
  dsimp only [t91965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129556_ok,t129557_ok,t129558_ok,t129559_ok]
  decide +kernel
def t91964 : CertTree := (.branch false t129552 [(3,t129553),(6,t129554),(8,t129555)])
theorem t91964_ok : checkTreeNode 12 85 11 [1,4,10,0,9,7,0,3,0,2,6] [] [] t91964 = true := by
  dsimp only [t91964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129552_ok,t129553_ok,t129554_ok,t129555_ok]
  decide +kernel
def t91963 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91963_ok : checkTreeNode 12 85 11 [1,4,0,0,9,7,0,3,0,2,6] [10] [] t91963 = true := by
  decide +kernel
def t91962 : CertTree := (.dual 4 [(1,p 0x111ce61a294824318818c2),(1,p 0x739c294a)] [])
theorem t91962_ok : checkTreeNode 12 85 11 [1,4,0,9,0,7,0,3,10,2,6] [] [] t91962 = true := by
  decide +kernel
def t91961 : CertTree := (.branch false t129548 [(2,t129549),(4,t129550),(8,t129551)])
theorem t91961_ok : checkTreeNode 12 85 11 [1,4,0,9,0,7,10,3,0,2,6] [] [] t91961 = true := by
  dsimp only [t91961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129548_ok,t129549_ok,t129550_ok,t129551_ok]
  decide +kernel
def t91960 : CertTree := (.branch false t129544 [(2,t129545),(6,t129546),(8,t129547)])
theorem t91960_ok : checkTreeNode 12 85 11 [1,4,0,9,10,7,0,3,0,2,6] [] [] t91960 = true := by
  dsimp only [t91960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129544_ok,t129545_ok,t129546_ok,t129547_ok]
  decide +kernel
def t91959 : CertTree := (.branch false t129540 [(4,t129541),(6,t129542),(8,t129543)])
theorem t91959_ok : checkTreeNode 12 85 11 [1,4,10,9,0,7,0,3,0,2,6] [] [] t91959 = true := by
  dsimp only [t91959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129540_ok,t129541_ok,t129542_ok,t129543_ok]
  decide +kernel
def t91958 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91958_ok : checkTreeNode 12 85 11 [1,4,0,9,0,7,0,3,0,2,6] [10] [] t91958 = true := by
  decide +kernel
def t91957 : CertTree := (.conflictDup 1 3 7 9)
theorem t91957_ok : checkTreeNode 12 85 11 [1,4,9,0,0,7,0,3,10,2,6] [] [] t91957 = true := by
  decide +kernel
def t91956 : CertTree := (.conflictDup 1 3 6 8)
theorem t91956_ok : checkTreeNode 12 85 11 [1,4,9,0,0,7,10,3,0,2,6] [] [] t91956 = true := by
  decide +kernel
def t91955 : CertTree := (.branch false t129536 [(3,t129537),(6,t129538),(8,t129539)])
theorem t91955_ok : checkTreeNode 12 85 11 [1,4,9,0,10,7,0,3,0,2,6] [] [] t91955 = true := by
  dsimp only [t91955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129536_ok,t129537_ok,t129538_ok,t129539_ok]
  decide +kernel
def t91954 : CertTree := (.branch false t129532 [(4,t129533),(6,t129534),(8,t129535)])
theorem t91954_ok : checkTreeNode 12 85 11 [1,4,9,10,0,7,0,3,0,2,6] [] [] t91954 = true := by
  dsimp only [t91954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129532_ok,t129533_ok,t129534_ok,t129535_ok]
  decide +kernel
def t91953 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91953_ok : checkTreeNode 12 85 11 [1,4,9,0,0,7,0,3,0,2,6] [10] [] t91953 = true := by
  decide +kernel
def t91952 : CertTree := (.conflictDup 6 8 8 10)
theorem t91952_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,9,3,10,2,6] [] [] t91952 = true := by
  decide +kernel
def t91951 : CertTree := (.branch false t129528 [(2,t129529),(3,t129530),(8,t129531)])
theorem t91951_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,9,3,0,2,6] [] [] t91951 = true := by
  dsimp only [t91951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129528_ok,t129529_ok,t129530_ok,t129531_ok]
  decide +kernel
def t91950 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91950_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,9,3,0,2,6] [] [] t91950 = true := by
  decide +kernel
def t91949 : CertTree := (.branch false t129524 [(3,t129525),(5,t129526),(8,t129527)])
theorem t91949_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,9,3,0,2,6] [] [] t91949 = true := by
  dsimp only [t91949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129524_ok,t129525_ok,t129526_ok,t129527_ok]
  decide +kernel
def t91948 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91948_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,9,3,0,2,6] [10] [] t91948 = true := by
  decide +kernel
def t91947 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t91947_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,0,3,10,2,6] [] [] t91947 = true := by
  decide +kernel
def t91946 : CertTree := (.branch false t129520 [(2,t129521),(3,t129522),(8,t129523)])
theorem t91946_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,10,3,0,2,6] [] [] t91946 = true := by
  dsimp only [t91946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129520_ok,t129521_ok,t129522_ok,t129523_ok]
  decide +kernel
def t91945 : CertTree := (.branch false t129516 [(2,t129517),(6,t129518),(8,t129519)])
theorem t91945_ok : checkTreeNode 12 85 11 [1,4,0,10,7,9,0,3,0,2,6] [] [] t91945 = true := by
  dsimp only [t91945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129516_ok,t129517_ok,t129518_ok,t129519_ok]
  decide +kernel
def t91944 : CertTree := (.branch false t129512 [(3,t129513),(6,t129514),(8,t129515)])
theorem t91944_ok : checkTreeNode 12 85 11 [1,4,10,0,7,9,0,3,0,2,6] [] [] t91944 = true := by
  dsimp only [t91944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129512_ok,t129513_ok,t129514_ok,t129515_ok]
  decide +kernel
def t91943 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91943_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,0,3,0,2,6] [10] [] t91943 = true := by
  decide +kernel
def t91942 : CertTree := (.dual 3 [(1,p 0x89e318a1c318818c2)] [])
theorem t91942_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,0,3,10,2,6] [] [] t91942 = true := by
  decide +kernel
def t91941 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91941_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,10,3,0,2,6] [] [] t91941 = true := by
  decide +kernel
def t91940 : CertTree := (.branch false t129508 [(2,t129509),(6,t129510),(8,t129511)])
theorem t91940_ok : checkTreeNode 12 85 11 [1,4,0,9,7,10,0,3,0,2,6] [] [] t91940 = true := by
  dsimp only [t91940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129508_ok,t129509_ok,t129510_ok,t129511_ok]
  decide +kernel
def t91939 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t91939_ok : checkTreeNode 12 85 11 [1,4,10,9,7,0,0,3,0,2,6] [] [] t91939 = true := by
  decide +kernel
def t91938 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t91938_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,0,3,0,2,6] [10] [] t91938 = true := by
  decide +kernel
def t91937 : CertTree := (.conflictDup 1 3 7 9)
theorem t91937_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,0,3,10,2,6] [] [] t91937 = true := by
  decide +kernel
def t91936 : CertTree := (.conflictDup 1 3 6 8)
theorem t91936_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,10,3,0,2,6] [] [] t91936 = true := by
  decide +kernel
def t91935 : CertTree := (.branch false t129504 [(3,t129505),(6,t129506),(8,t129507)])
theorem t91935_ok : checkTreeNode 12 85 11 [1,4,9,0,7,10,0,3,0,2,6] [] [] t91935 = true := by
  dsimp only [t91935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129504_ok,t129505_ok,t129506_ok,t129507_ok]
  decide +kernel
def t91934 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t91934_ok : checkTreeNode 12 85 11 [1,4,9,10,7,0,0,3,0,2,6] [] [] t91934 = true := by
  decide +kernel
def t91933 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91933_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,0,3,0,2,6] [10] [] t91933 = true := by
  decide +kernel
def t91932 : CertTree := (.conflictDup 6 8 8 10)
theorem t91932_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,9,3,10,2,6] [] [] t91932 = true := by
  decide +kernel
def t91931 : CertTree := (.branch false t129500 [(2,t129501),(4,t129502),(8,t129503)])
theorem t91931_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,9,3,0,2,6] [] [] t91931 = true := by
  dsimp only [t91931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129500_ok,t129501_ok,t129502_ok,t129503_ok]
  decide +kernel
def t91930 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91930_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,9,3,0,2,6] [] [] t91930 = true := by
  decide +kernel
def t91929 : CertTree := (.dual 10003 [(556,p 0x5cb4a0524e45118a40a51852882942),(1111,p 0x5ca4a089a2948),(1666,p 0x1a294a)] [])
theorem t91929_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,9,3,0,2,6] [] [] t91929 = true := by
  decide +kernel
def t91928 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91928_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,9,3,0,2,6] [10] [] t91928 = true := by
  decide +kernel
def t91927 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t91927_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,0,3,10,2,6] [] [] t91927 = true := by
  decide +kernel
def t91926 : CertTree := (.branch false t129496 [(2,t129497),(4,t129498),(8,t129499)])
theorem t91926_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,10,3,0,2,6] [] [] t91926 = true := by
  dsimp only [t91926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129496_ok,t129497_ok,t129498_ok,t129499_ok]
  decide +kernel
def t91925 : CertTree := (.branch false t129492 [(2,t129493),(6,t129494),(8,t129495)])
theorem t91925_ok : checkTreeNode 12 85 11 [1,4,0,7,10,9,0,3,0,2,6] [] [] t91925 = true := by
  dsimp only [t91925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129492_ok,t129493_ok,t129494_ok,t129495_ok]
  decide +kernel
def t91924 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a)] [])
theorem t91924_ok : checkTreeNode 12 85 11 [1,4,10,7,0,9,0,3,0,2,6] [] [] t91924 = true := by
  decide +kernel
def t91923 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91923_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,0,3,0,2,6] [10] [] t91923 = true := by
  decide +kernel
def t91922 : CertTree := (.dual 3 [(1,p 0x89e318a1c318818c2)] [])
theorem t91922_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,0,3,10,2,6] [] [] t91922 = true := by
  decide +kernel
def t91921 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91921_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,10,3,0,2,6] [] [] t91921 = true := by
  decide +kernel
def t91920 : CertTree := (.branch false t129488 [(2,t129489),(6,t129490),(8,t129491)])
theorem t91920_ok : checkTreeNode 12 85 11 [1,4,0,7,9,10,0,3,0,2,6] [] [] t91920 = true := by
  dsimp only [t91920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129488_ok,t129489_ok,t129490_ok,t129491_ok]
  decide +kernel
def t91919 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t91919_ok : checkTreeNode 12 85 11 [1,4,10,7,9,0,0,3,0,2,6] [] [] t91919 = true := by
  decide +kernel
def t91918 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t91918_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,0,3,0,2,6] [10] [] t91918 = true := by
  decide +kernel
def t55500 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t55500_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,0,3,9,2,6] [] [] t55500 = true := by
  decide +kernel
def t55499 : CertTree := (.branch false t91968 [(2,t91969),(3,t91970),(4,t91971),(8,t91972)])
theorem t55499_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,9,3,0,2,6] [] [] t55499 = true := by
  dsimp only [t55499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91968_ok,t91969_ok,t91970_ok,t91971_ok,t91972_ok]
  decide +kernel
def t55498 : CertTree := (.branch false t91963 [(2,t91964),(3,t91965),(6,t91966),(8,t91967)])
theorem t55498_ok : checkTreeNode 12 85 10 [1,4,0,0,9,7,0,3,0,2,6] [] [] t55498 = true := by
  dsimp only [t55498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91963_ok,t91964_ok,t91965_ok,t91966_ok,t91967_ok]
  decide +kernel
def t55497 : CertTree := (.branch false t91958 [(2,t91959),(4,t91960),(6,t91961),(8,t91962)])
theorem t55497_ok : checkTreeNode 12 85 10 [1,4,0,9,0,7,0,3,0,2,6] [] [] t55497 = true := by
  dsimp only [t55497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91958_ok,t91959_ok,t91960_ok,t91961_ok,t91962_ok]
  decide +kernel
def t55496 : CertTree := (.branch false t91953 [(3,t91954),(4,t91955),(6,t91956),(8,t91957)])
theorem t55496_ok : checkTreeNode 12 85 10 [1,4,9,0,0,7,0,3,0,2,6] [] [] t55496 = true := by
  dsimp only [t55496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91953_ok,t91954_ok,t91955_ok,t91956_ok,t91957_ok]
  decide +kernel
def t55495 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t55495_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,0,3,0,2,6] [9] [] t55495 = true := by
  decide +kernel
def t55494 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t55494_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,0,3,9,2,6] [] [] t55494 = true := by
  decide +kernel
def t55493 : CertTree := (.branch false t91948 [(2,t91949),(3,t91950),(5,t91951),(8,t91952)])
theorem t55493_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,9,3,0,2,6] [] [] t55493 = true := by
  dsimp only [t55493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91948_ok,t91949_ok,t91950_ok,t91951_ok,t91952_ok]
  decide +kernel
def t55492 : CertTree := (.branch false t91943 [(2,t91944),(3,t91945),(6,t91946),(8,t91947)])
theorem t55492_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,0,3,0,2,6] [] [] t55492 = true := by
  dsimp only [t55492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91943_ok,t91944_ok,t91945_ok,t91946_ok,t91947_ok]
  decide +kernel
def t55491 : CertTree := (.branch false t91938 [(2,t91939),(5,t91940),(6,t91941),(8,t91942)])
theorem t55491_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,0,3,0,2,6] [] [] t55491 = true := by
  dsimp only [t55491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91938_ok,t91939_ok,t91940_ok,t91941_ok,t91942_ok]
  decide +kernel
def t55490 : CertTree := (.branch false t91933 [(3,t91934),(5,t91935),(6,t91936),(8,t91937)])
theorem t55490_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,0,3,0,2,6] [] [] t55490 = true := by
  dsimp only [t55490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91933_ok,t91934_ok,t91935_ok,t91936_ok,t91937_ok]
  decide +kernel
def t55489 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t55489_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,0,3,0,2,6] [9] [] t55489 = true := by
  decide +kernel
def t55488 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t55488_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,0,3,9,2,6] [] [] t55488 = true := by
  decide +kernel
def t55487 : CertTree := (.branch false t91928 [(2,t91929),(4,t91930),(5,t91931),(8,t91932)])
theorem t55487_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,9,3,0,2,6] [] [] t55487 = true := by
  dsimp only [t55487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91928_ok,t91929_ok,t91930_ok,t91931_ok,t91932_ok]
  decide +kernel
def t55486 : CertTree := (.branch false t91923 [(2,t91924),(4,t91925),(6,t91926),(8,t91927)])
theorem t55486_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,0,3,0,2,6] [] [] t55486 = true := by
  dsimp only [t55486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91923_ok,t91924_ok,t91925_ok,t91926_ok,t91927_ok]
  decide +kernel
def t55485 : CertTree := (.branch false t91918 [(2,t91919),(5,t91920),(6,t91921),(8,t91922)])
theorem t55485_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,0,3,0,2,6] [] [] t55485 = true := by
  dsimp only [t55485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91918_ok,t91919_ok,t91920_ok,t91921_ok,t91922_ok]
  decide +kernel
def t55484 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x79a294a)] [])
theorem t55484_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,0,3,0,2,6] [] [] t55484 = true := by
  decide +kernel
def t55483 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t55483_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,0,3,0,2,6] [9] [] t55483 = true := by
  decide +kernel
def t29690 : CertTree := (.branch false t55495 [(2,t55496),(3,t55497),(4,t55498),(6,t55499),(8,t55500)])
theorem t29690_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,3,0,2,6] [] [] t29690 = true := by
  dsimp only [t29690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55495_ok,t55496_ok,t55497_ok,t55498_ok,t55499_ok,t55500_ok]
  decide +kernel
def t29689 : CertTree := (.branch false t55489 [(2,t55490),(3,t55491),(5,t55492),(6,t55493),(8,t55494)])
theorem t29689_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,3,0,2,6] [] [] t29689 = true := by
  dsimp only [t29689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55489_ok,t55490_ok,t55491_ok,t55492_ok,t55493_ok,t55494_ok]
  decide +kernel
def t29688 : CertTree := (.branch false t55483 [(2,t55484),(4,t55485),(5,t55486),(6,t55487),(8,t55488)])
theorem t29688_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,3,0,2,6] [] [] t29688 = true := by
  dsimp only [t29688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55483_ok,t55484_ok,t55485_ok,t55486_ok,t55487_ok,t55488_ok]
  decide +kernel
def t15128 : CertTree := (.dual 48 [(2,p 0x5d344f34518828c2),(1,p 0x4d13cd2c418820c2),(2,p 0x4513cd24418820c2),(3,p 0x44f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t15128_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,3,7,2,6] [] [] t15128 = true := by
  decide +kernel
def t15127 : CertTree := (.dual 10001 [(1250,p 0x172d2814939144d2c418820c2),(417,p 0xd2c91c318818c2),(833,p 0x6962108)] [])
theorem t15127_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,7,3,0,2,6] [] [] t15127 = true := by
  decide +kernel
def t15126 : CertTree := (.advance 9 11 t29690)
theorem t15126_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,0,3,0,2,6] [] [] t15126 = true := by
  dsimp only [t15126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29690_ok]
  decide +kernel
def t15125 : CertTree := (.advance 9 11 t29689)
theorem t15125_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,0,3,0,2,6] [] [] t15125 = true := by
  dsimp only [t15125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29689_ok]
  decide +kernel
def t15124 : CertTree := (.advance 9 11 t29688)
theorem t15124_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,0,3,0,2,6] [] [] t15124 = true := by
  dsimp only [t15124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29688_ok]
  decide +kernel
def t15123 : CertTree := (.dual 8 [(1,p 0x172d282289a58a41842082102),(2,p 0x25291e6962108),(2,p 0x79a294a)] [])
theorem t15123_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,0,3,0,2,6] [] [] t15123 = true := by
  decide +kernel
def t15122 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t15122_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,3,0,2,6] [7] [] t15122 = true := by
  decide +kernel
def t7146 : CertTree := (.dual 10000 [(3333,p 0x2e89e6962108),(6667,p 0x89e6962108)] [])
theorem t7146_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,0,0,0,2,3] [] [] t7146 = true := by
  decide +kernel
def t7145 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t7145_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,0,0,2,3] [6] [] t7145 = true := by
  decide +kernel
def t7112 : CertTree := (.branch false t15122 [(2,t15123),(3,t15124),(4,t15125),(5,t15126),(6,t15127),(8,t15128)])
theorem t7112_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,3,0,2,6] [] [] t7112 = true := by
  dsimp only [t7112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15122_ok,t15123_ok,t15124_ok,t15125_ok,t15126_ok,t15127_ok,t15128_ok]
  decide +kernel
end Pure12L85
