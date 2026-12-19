import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202495 : CertTree := (.conflictDup 4 6 8 11)
theorem t202495_ok : checkTreeNode 12 85 15 [1,5,0,11,14,2,8,12,9,4,3] [] [] t202495 = true := by
  decide +kernel
def t202494 : CertTree := (.conflictDup 2 4 7 10)
theorem t202494_ok : checkTreeNode 12 85 15 [1,5,14,11,0,2,8,12,9,4,3] [] [] t202494 = true := by
  decide +kernel
def t202493 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202493_ok : checkTreeNode 12 85 15 [1,5,0,11,0,2,8,12,9,4,3] [14] [] t202493 = true := by
  decide +kernel
def t202492 : CertTree := (.conflictDup 4 7 8 11)
theorem t202492_ok : checkTreeNode 12 85 15 [1,5,0,12,11,2,8,9,14,4,3] [] [] t202492 = true := by
  decide +kernel
def t202491 : CertTree := (.conflictDup 1 3 5 8)
theorem t202491_ok : checkTreeNode 12 85 15 [1,5,14,12,11,2,8,9,0,4,3] [] [] t202491 = true := by
  decide +kernel
def t202490 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202490_ok : checkTreeNode 12 85 15 [1,5,0,12,11,2,8,9,0,4,3] [14] [] t202490 = true := by
  decide +kernel
def t202489 : CertTree := (.conflictDup 3 7 7 10)
theorem t202489_ok : checkTreeNode 12 85 15 [1,5,0,9,11,2,8,14,12,4,3] [] [] t202489 = true := by
  decide +kernel
def t202488 : CertTree := (.conflictDup 1 3 8 11)
theorem t202488_ok : checkTreeNode 12 85 15 [1,5,14,9,11,2,8,0,12,4,3] [] [] t202488 = true := by
  decide +kernel
def t202487 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202487_ok : checkTreeNode 12 85 15 [1,5,0,9,11,2,8,0,12,4,3] [14] [] t202487 = true := by
  decide +kernel
def t202486 : CertTree := (.conflictDup 4 7 8 11)
theorem t202486_ok : checkTreeNode 12 85 15 [1,5,12,0,8,2,11,9,14,4,3] [] [] t202486 = true := by
  decide +kernel
def t202485 : CertTree := (.conflictDup 3 5 5 8)
theorem t202485_ok : checkTreeNode 12 85 15 [1,5,12,14,8,2,11,9,0,4,3] [] [] t202485 = true := by
  decide +kernel
def t202484 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202484_ok : checkTreeNode 12 85 15 [1,5,12,0,8,2,11,9,0,4,3] [14] [] t202484 = true := by
  decide +kernel
def t202483 : CertTree := (.conflictDup 4 7 8 11)
theorem t202483_ok : checkTreeNode 12 85 15 [1,5,0,9,8,2,11,12,14,4,3] [] [] t202483 = true := by
  decide +kernel
def t202482 : CertTree := (.conflictDup 2 4 6 8)
theorem t202482_ok : checkTreeNode 12 85 15 [1,5,14,9,8,2,11,12,0,4,3] [] [] t202482 = true := by
  decide +kernel
def t202481 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202481_ok : checkTreeNode 12 85 15 [1,5,0,9,8,2,11,12,0,4,3] [14] [] t202481 = true := by
  decide +kernel
def t188898 : CertTree := (.branch false t202493 [(2,t202494),(4,t202495)])
theorem t188898_ok : checkTreeNode 12 85 14 [1,5,0,11,0,2,8,12,9,4,3] [] [] t188898 = true := by
  dsimp only [t188898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202493_ok,t202494_ok,t202495_ok]
  decide +kernel
def t188897 : CertTree := (.branch false t202490 [(2,t202491),(8,t202492)])
theorem t188897_ok : checkTreeNode 12 85 14 [1,5,0,12,11,2,8,9,0,4,3] [] [] t188897 = true := by
  dsimp only [t188897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202490_ok,t202491_ok,t202492_ok]
  decide +kernel
def t188896 : CertTree := (.conflictDup 6 8 8 10)
theorem t188896_ok : checkTreeNode 12 85 14 [1,5,0,11,12,2,8,9,13,4,3] [] [] t188896 = true := by
  decide +kernel
def t188895 : CertTree := (.conflictDup 0 3 5 8)
theorem t188895_ok : checkTreeNode 12 85 14 [1,5,13,11,12,2,8,9,0,4,3] [] [] t188895 = true := by
  decide +kernel
def t188894 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188894_ok : checkTreeNode 12 85 14 [1,5,0,11,12,2,8,9,0,4,3] [13] [] t188894 = true := by
  decide +kernel
def t188893 : CertTree := (.conflictDup 4 6 8 10)
theorem t188893_ok : checkTreeNode 12 85 14 [1,5,0,9,13,2,8,12,11,4,3] [] [] t188893 = true := by
  decide +kernel
def t188892 : CertTree := (.conflictDup 1 3 8 11)
theorem t188892_ok : checkTreeNode 12 85 14 [1,5,13,9,0,2,8,12,11,4,3] [] [] t188892 = true := by
  decide +kernel
def t188891 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188891_ok : checkTreeNode 12 85 14 [1,5,0,9,0,2,8,12,11,4,3] [13] [] t188891 = true := by
  decide +kernel
def t188890 : CertTree := (.conflictDup 3 7 7 11)
theorem t188890_ok : checkTreeNode 12 85 14 [1,5,0,9,12,2,8,13,11,4,3] [] [] t188890 = true := by
  decide +kernel
def t188889 : CertTree := (.conflictDup 1 3 8 11)
theorem t188889_ok : checkTreeNode 12 85 14 [1,5,13,9,12,2,8,0,11,4,3] [] [] t188889 = true := by
  decide +kernel
def t188888 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188888_ok : checkTreeNode 12 85 14 [1,5,0,9,12,2,8,0,11,4,3] [13] [] t188888 = true := by
  decide +kernel
def t188887 : CertTree := (.branch false t202487 [(2,t202488),(7,t202489)])
theorem t188887_ok : checkTreeNode 12 85 14 [1,5,0,9,11,2,8,0,12,4,3] [] [] t188887 = true := by
  dsimp only [t188887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202487_ok,t202488_ok,t202489_ok]
  decide +kernel
def t188886 : CertTree := (.conflictDup 2 4 8 11)
theorem t188886_ok : checkTreeNode 12 85 14 [1,5,11,9,12,2,8,0,13,4,3] [] [] t188886 = true := by
  decide +kernel
def t188885 : CertTree := (.conflictDup 3 5 6 8)
theorem t188885_ok : checkTreeNode 12 85 14 [1,5,11,9,12,2,8,13,0,4,3] [] [] t188885 = true := by
  decide +kernel
def t188884 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t188884_ok : checkTreeNode 12 85 14 [1,5,11,9,12,2,8,0,0,4,3] [13] [] t188884 = true := by
  decide +kernel
def t188883 : CertTree := (.conflictDup 3 5 6 8)
theorem t188883_ok : checkTreeNode 12 85 14 [1,5,0,13,8,2,12,9,11,4,3] [] [] t188883 = true := by
  decide +kernel
def t188882 : CertTree := (.conflictDup 1 3 8 11)
theorem t188882_ok : checkTreeNode 12 85 14 [1,5,13,0,8,2,12,9,11,4,3] [] [] t188882 = true := by
  decide +kernel
def t188881 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t188881_ok : checkTreeNode 12 85 14 [1,5,0,0,8,2,12,9,11,4,3] [13] [] t188881 = true := by
  decide +kernel
def t188880 : CertTree := (.branch false t202484 [(3,t202485),(8,t202486)])
theorem t188880_ok : checkTreeNode 12 85 14 [1,5,12,0,8,2,11,9,0,4,3] [] [] t188880 = true := by
  dsimp only [t188880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202484_ok,t202485_ok,t202486_ok]
  decide +kernel
def t188879 : CertTree := (.conflictDup 1 3 8 10)
theorem t188879_ok : checkTreeNode 12 85 14 [1,5,12,11,8,2,0,9,13,4,3] [] [] t188879 = true := by
  decide +kernel
def t188878 : CertTree := (.conflictDup 2 4 4 7)
theorem t188878_ok : checkTreeNode 12 85 14 [1,5,12,11,8,2,13,9,0,4,3] [] [] t188878 = true := by
  decide +kernel
def t188877 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188877_ok : checkTreeNode 12 85 14 [1,5,12,11,8,2,0,9,0,4,3] [13] [] t188877 = true := by
  decide +kernel
def t188876 : CertTree := (.conflictDup 0 3 8 10)
theorem t188876_ok : checkTreeNode 12 85 14 [1,5,11,0,8,2,12,9,13,4,3] [] [] t188876 = true := by
  decide +kernel
def t188875 : CertTree := (.conflictDup 3 5 6 8)
theorem t188875_ok : checkTreeNode 12 85 14 [1,5,11,13,8,2,12,9,0,4,3] [] [] t188875 = true := by
  decide +kernel
def t188874 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188874_ok : checkTreeNode 12 85 14 [1,5,11,0,8,2,12,9,0,4,3] [13] [] t188874 = true := by
  decide +kernel
def t188873 : CertTree := (.conflictDup 3 5 8 11)
theorem t188873_ok : checkTreeNode 12 85 14 [1,5,11,12,8,2,0,9,13,4,3] [] [] t188873 = true := by
  decide +kernel
def t188872 : CertTree := (.conflictDup 3 6 6 8)
theorem t188872_ok : checkTreeNode 12 85 14 [1,5,11,12,8,2,13,9,0,4,3] [] [] t188872 = true := by
  decide +kernel
def t188871 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188871_ok : checkTreeNode 12 85 14 [1,5,11,12,8,2,0,9,0,4,3] [13] [] t188871 = true := by
  decide +kernel
def t188870 : CertTree := (.conflictDup 5 7 8 10)
theorem t188870_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,13,12,11,4,3] [] [] t188870 = true := by
  decide +kernel
def t188869 : CertTree := (.conflictDup 1 3 8 11)
theorem t188869_ok : checkTreeNode 12 85 14 [1,5,13,9,8,2,0,12,11,4,3] [] [] t188869 = true := by
  decide +kernel
def t188868 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188868_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,0,12,11,4,3] [13] [] t188868 = true := by
  decide +kernel
def t188867 : CertTree := (.conflictDup 3 7 7 11)
theorem t188867_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,12,13,11,4,3] [] [] t188867 = true := by
  decide +kernel
def t188866 : CertTree := (.conflictDup 1 3 8 11)
theorem t188866_ok : checkTreeNode 12 85 14 [1,5,13,9,8,2,12,0,11,4,3] [] [] t188866 = true := by
  decide +kernel
def t188865 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188865_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,12,0,11,4,3] [13] [] t188865 = true := by
  decide +kernel
def t188864 : CertTree := (.conflictDup 3 5 8 10)
theorem t188864_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,12,11,13,4,3] [] [] t188864 = true := by
  decide +kernel
def t188863 : CertTree := (.conflictDup 2 4 4 7)
theorem t188863_ok : checkTreeNode 12 85 14 [1,5,13,9,8,2,12,11,0,4,3] [] [] t188863 = true := by
  decide +kernel
def t188862 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188862_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,12,11,0,4,3] [13] [] t188862 = true := by
  decide +kernel
def t188861 : CertTree := (.branch false t202481 [(2,t202482),(8,t202483)])
theorem t188861_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,11,12,0,4,3] [] [] t188861 = true := by
  dsimp only [t188861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202481_ok,t202482_ok,t202483_ok]
  decide +kernel
def t188860 : CertTree := (.conflictDup 3 5 8 11)
theorem t188860_ok : checkTreeNode 12 85 14 [1,5,9,12,8,2,0,11,13,4,3] [] [] t188860 = true := by
  decide +kernel
def t188859 : CertTree := (.conflictDup 1 4 5 8)
theorem t188859_ok : checkTreeNode 12 85 14 [1,5,9,12,8,2,13,11,0,4,3] [] [] t188859 = true := by
  decide +kernel
def t188858 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188858_ok : checkTreeNode 12 85 14 [1,5,9,12,8,2,0,11,0,4,3] [13] [] t188858 = true := by
  decide +kernel
def t162201 : CertTree := (.advance 8 10 t188898)
theorem t162201_ok : checkTreeNode 12 85 13 [1,5,0,11,0,2,8,12,9,4,3] [] [] t162201 = true := by
  dsimp only [t162201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188898_ok]
  decide +kernel
def t162200 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t162200_ok : checkTreeNode 12 85 13 [1,5,0,11,12,2,8,0,9,4,3] [] [] t162200 = true := by
  decide +kernel
def t162199 : CertTree := (.dual 2 [(1,p 0x8420314a)] [])
theorem t162199_ok : checkTreeNode 12 85 13 [1,5,12,11,0,2,8,0,9,4,3] [] [] t162199 = true := by
  decide +kernel
def t162198 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162198_ok : checkTreeNode 12 85 13 [1,5,0,11,0,2,8,0,9,4,3] [12] [] t162198 = true := by
  decide +kernel
def t162197 : CertTree := (.conflictDup 5 8 8 11)
theorem t162197_ok : checkTreeNode 12 85 13 [1,5,0,0,11,2,8,9,12,4,3] [] [] t162197 = true := by
  decide +kernel
def t162196 : CertTree := (.advance 4 6 t188897)
theorem t162196_ok : checkTreeNode 12 85 13 [1,5,0,12,11,2,8,9,0,4,3] [] [] t162196 = true := by
  dsimp only [t162196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188897_ok]
  decide +kernel
def t162195 : CertTree := (.conflictDup 1 3 6 8)
theorem t162195_ok : checkTreeNode 12 85 13 [1,5,12,0,11,2,8,9,0,4,3] [] [] t162195 = true := by
  decide +kernel
def t162194 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t162194_ok : checkTreeNode 12 85 13 [1,5,0,0,11,2,8,9,0,4,3] [12] [] t162194 = true := by
  decide +kernel
def t162193 : CertTree := (.conflictDup 5 8 8 11)
theorem t162193_ok : checkTreeNode 12 85 13 [1,5,0,11,0,2,8,9,12,4,3] [] [] t162193 = true := by
  decide +kernel
def t162192 : CertTree := (.branch false t188894 [(2,t188895),(8,t188896)])
theorem t162192_ok : checkTreeNode 12 85 13 [1,5,0,11,12,2,8,9,0,4,3] [] [] t162192 = true := by
  dsimp only [t162192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188894_ok,t188895_ok,t188896_ok]
  decide +kernel
def t162191 : CertTree := (.conflictDup 1 3 6 8)
theorem t162191_ok : checkTreeNode 12 85 13 [1,5,12,11,0,2,8,9,0,4,3] [] [] t162191 = true := by
  decide +kernel
def t162190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162190_ok : checkTreeNode 12 85 13 [1,5,0,11,0,2,8,9,0,4,3] [12] [] t162190 = true := by
  decide +kernel
def t162189 : CertTree := (.branch false t188891 [(2,t188892),(4,t188893)])
theorem t162189_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,8,12,11,4,3] [] [] t162189 = true := by
  dsimp only [t162189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188891_ok,t188892_ok,t188893_ok]
  decide +kernel
def t162188 : CertTree := (.branch false t188888 [(2,t188889),(7,t188890)])
theorem t162188_ok : checkTreeNode 12 85 13 [1,5,0,9,12,2,8,0,11,4,3] [] [] t162188 = true := by
  dsimp only [t162188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188888_ok,t188889_ok,t188890_ok]
  decide +kernel
def t162187 : CertTree := (.conflictDup 0 3 8 11)
theorem t162187_ok : checkTreeNode 12 85 13 [1,5,12,9,0,2,8,0,11,4,3] [] [] t162187 = true := by
  decide +kernel
def t162186 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162186_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,8,0,11,4,3] [12] [] t162186 = true := by
  decide +kernel
def t162185 : CertTree := (.conflictDup 6 8 8 11)
theorem t162185_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,8,11,12,4,3] [] [] t162185 = true := by
  decide +kernel
def t162184 : CertTree := (.conflictDup 3 5 5 8)
theorem t162184_ok : checkTreeNode 12 85 13 [1,5,0,9,12,2,8,11,0,4,3] [] [] t162184 = true := by
  decide +kernel
def t162183 : CertTree := (.conflictDup 2 4 5 8)
theorem t162183_ok : checkTreeNode 12 85 13 [1,5,12,9,0,2,8,11,0,4,3] [] [] t162183 = true := by
  decide +kernel
def t162182 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162182_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,8,11,0,4,3] [12] [] t162182 = true := by
  decide +kernel
def t162181 : CertTree := (.advance 4 6 t188887)
theorem t162181_ok : checkTreeNode 12 85 13 [1,5,0,9,11,2,8,0,12,4,3] [] [] t162181 = true := by
  dsimp only [t162181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188887_ok]
  decide +kernel
def t162180 : CertTree := (.conflictDup 3 5 6 8)
theorem t162180_ok : checkTreeNode 12 85 13 [1,5,0,9,11,2,8,12,0,4,3] [] [] t162180 = true := by
  decide +kernel
def t162179 : CertTree := (.conflictDup 2 4 4 7)
theorem t162179_ok : checkTreeNode 12 85 13 [1,5,12,9,11,2,8,0,0,4,3] [] [] t162179 = true := by
  decide +kernel
def t162178 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162178_ok : checkTreeNode 12 85 13 [1,5,0,9,11,2,8,0,0,4,3] [12] [] t162178 = true := by
  decide +kernel
def t162177 : CertTree := (.conflictDup 1 3 8 10)
theorem t162177_ok : checkTreeNode 12 85 13 [1,5,11,9,0,2,8,0,12,4,3] [] [] t162177 = true := by
  decide +kernel
def t162176 : CertTree := (.conflictDup 2 4 6 8)
theorem t162176_ok : checkTreeNode 12 85 13 [1,5,11,9,0,2,8,12,0,4,3] [] [] t162176 = true := by
  decide +kernel
def t162175 : CertTree := (.branch false t188884 [(7,t188885),(8,t188886)])
theorem t162175_ok : checkTreeNode 12 85 13 [1,5,11,9,12,2,8,0,0,4,3] [] [] t162175 = true := by
  dsimp only [t162175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188884_ok,t188885_ok,t188886_ok]
  decide +kernel
def t162174 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162174_ok : checkTreeNode 12 85 13 [1,5,11,9,0,2,8,0,0,4,3] [12] [] t162174 = true := by
  decide +kernel
def t162173 : CertTree := (.conflictDup 6 8 8 11)
theorem t162173_ok : checkTreeNode 12 85 13 [1,5,9,0,0,2,8,11,12,4,3] [] [] t162173 = true := by
  decide +kernel
def t162172 : CertTree := (.conflictDup 1 3 4 6)
theorem t162172_ok : checkTreeNode 12 85 13 [1,5,9,0,12,2,8,11,0,4,3] [] [] t162172 = true := by
  decide +kernel
def t162171 : CertTree := (.conflictDup 2 4 5 8)
theorem t162171_ok : checkTreeNode 12 85 13 [1,5,9,12,0,2,8,11,0,4,3] [] [] t162171 = true := by
  decide +kernel
def t162170 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t162170_ok : checkTreeNode 12 85 13 [1,5,9,0,0,2,8,11,0,4,3] [12] [] t162170 = true := by
  decide +kernel
def t162169 : CertTree := (.dual 2 [(1,p 0x44841c314a)] [])
theorem t162169_ok : checkTreeNode 12 85 13 [1,5,9,11,0,2,8,0,12,4,3] [] [] t162169 = true := by
  decide +kernel
def t162168 : CertTree := (.conflictDup 2 4 6 8)
theorem t162168_ok : checkTreeNode 12 85 13 [1,5,9,11,0,2,8,12,0,4,3] [] [] t162168 = true := by
  decide +kernel
def t162167 : CertTree := (.conflictDup 1 3 4 6)
theorem t162167_ok : checkTreeNode 12 85 13 [1,5,9,11,12,2,8,0,0,4,3] [] [] t162167 = true := by
  decide +kernel
def t162166 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162166_ok : checkTreeNode 12 85 13 [1,5,9,11,0,2,8,0,0,4,3] [12] [] t162166 = true := by
  decide +kernel
def t162165 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(2,p 0x1218c6)] [])
theorem t162165_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,12,11,9,4,3] [] [] t162165 = true := by
  decide +kernel
def t162164 : CertTree := (.conflictDup 3 5 7 9)
theorem t162164_ok : checkTreeNode 12 85 13 [1,5,0,12,8,2,0,11,9,4,3] [] [] t162164 = true := by
  decide +kernel
def t162163 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t162163_ok : checkTreeNode 12 85 13 [1,5,12,0,8,2,0,11,9,4,3] [] [] t162163 = true := by
  decide +kernel
def t162162 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t162162_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,0,11,9,4,3] [12] [] t162162 = true := by
  decide +kernel
def t162161 : CertTree := (.conflictDup 3 6 7 9)
theorem t162161_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,0,12,9,4,3] [] [] t162161 = true := by
  decide +kernel
def t162160 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t162160_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,12,0,9,4,3] [] [] t162160 = true := by
  decide +kernel
def t162159 : CertTree := (.dual 2 [(1,p 0x89e39cc)] [])
theorem t162159_ok : checkTreeNode 12 85 13 [1,5,12,11,8,2,0,0,9,4,3] [] [] t162159 = true := by
  decide +kernel
def t162158 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t162158_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,0,0,9,4,3] [12] [] t162158 = true := by
  decide +kernel
def t162157 : CertTree := (.branch false t188881 [(2,t188882),(3,t188883)])
theorem t162157_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,12,9,11,4,3] [] [] t162157 = true := by
  dsimp only [t162157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188881_ok,t188882_ok,t188883_ok]
  decide +kernel
def t162156 : CertTree := (.conflictDup 3 5 7 9)
theorem t162156_ok : checkTreeNode 12 85 13 [1,5,0,12,8,2,0,9,11,4,3] [] [] t162156 = true := by
  decide +kernel
def t162155 : CertTree := (.conflictDup 0 3 8 11)
theorem t162155_ok : checkTreeNode 12 85 13 [1,5,12,0,8,2,0,9,11,4,3] [] [] t162155 = true := by
  decide +kernel
def t162154 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t162154_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,0,9,11,4,3] [12] [] t162154 = true := by
  decide +kernel
def t162153 : CertTree := (.conflictDup 4 7 7 9)
theorem t162153_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,11,9,12,4,3] [] [] t162153 = true := by
  decide +kernel
def t162152 : CertTree := (.conflictDup 3 5 6 8)
theorem t162152_ok : checkTreeNode 12 85 13 [1,5,0,12,8,2,11,9,0,4,3] [] [] t162152 = true := by
  decide +kernel
def t162151 : CertTree := (.advance 5 7 t188880)
theorem t162151_ok : checkTreeNode 12 85 13 [1,5,12,0,8,2,11,9,0,4,3] [] [] t162151 = true := by
  dsimp only [t162151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188880_ok]
  decide +kernel
def t162150 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t162150_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,11,9,0,4,3] [12] [] t162150 = true := by
  decide +kernel
def t162149 : CertTree := (.conflictDup 3 5 8 11)
theorem t162149_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,0,9,12,4,3] [] [] t162149 = true := by
  decide +kernel
def t162148 : CertTree := (.conflictDup 3 6 6 8)
theorem t162148_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,12,9,0,4,3] [] [] t162148 = true := by
  decide +kernel
def t162147 : CertTree := (.branch false t188877 [(6,t188878),(8,t188879)])
theorem t162147_ok : checkTreeNode 12 85 13 [1,5,12,11,8,2,0,9,0,4,3] [] [] t162147 = true := by
  dsimp only [t162147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188877_ok,t188878_ok,t188879_ok]
  decide +kernel
def t162146 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162146_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,0,9,0,4,3] [12] [] t162146 = true := by
  decide +kernel
def t162145 : CertTree := (.conflictDup 1 3 8 10)
theorem t162145_ok : checkTreeNode 12 85 13 [1,5,11,0,8,2,0,9,12,4,3] [] [] t162145 = true := by
  decide +kernel
def t162144 : CertTree := (.branch false t188874 [(3,t188875),(8,t188876)])
theorem t162144_ok : checkTreeNode 12 85 13 [1,5,11,0,8,2,12,9,0,4,3] [] [] t162144 = true := by
  dsimp only [t162144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188874_ok,t188875_ok,t188876_ok]
  decide +kernel
def t162143 : CertTree := (.branch false t188871 [(6,t188872),(8,t188873)])
theorem t162143_ok : checkTreeNode 12 85 13 [1,5,11,12,8,2,0,9,0,4,3] [] [] t162143 = true := by
  dsimp only [t162143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188871_ok,t188872_ok,t188873_ok]
  decide +kernel
def t162142 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162142_ok : checkTreeNode 12 85 13 [1,5,11,0,8,2,0,9,0,4,3] [12] [] t162142 = true := by
  decide +kernel
def t162141 : CertTree := (.branch false t188868 [(2,t188869),(6,t188870)])
theorem t162141_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,12,11,4,3] [] [] t162141 = true := by
  dsimp only [t162141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188868_ok,t188869_ok,t188870_ok]
  decide +kernel
def t162140 : CertTree := (.branch false t188865 [(2,t188866),(7,t188867)])
theorem t162140_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,12,0,11,4,3] [] [] t162140 = true := by
  dsimp only [t162140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188865_ok,t188866_ok,t188867_ok]
  decide +kernel
def t162139 : CertTree := (.conflictDup 0 3 8 11)
theorem t162139_ok : checkTreeNode 12 85 13 [1,5,12,9,8,2,0,0,11,4,3] [] [] t162139 = true := by
  decide +kernel
def t162138 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t162138_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,0,11,4,3] [12] [] t162138 = true := by
  decide +kernel
def t162137 : CertTree := (.conflictDup 3 6 8 11)
theorem t162137_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,11,12,4,3] [] [] t162137 = true := by
  decide +kernel
def t162136 : CertTree := (.branch false t188862 [(2,t188863),(8,t188864)])
theorem t162136_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,12,11,0,4,3] [] [] t162136 = true := by
  dsimp only [t162136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188862_ok,t188863_ok,t188864_ok]
  decide +kernel
def t162135 : CertTree := (.conflictDup 1 3 3 5)
theorem t162135_ok : checkTreeNode 12 85 13 [1,5,12,9,8,2,0,11,0,4,3] [] [] t162135 = true := by
  decide +kernel
def t162134 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162134_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,11,0,4,3] [12] [] t162134 = true := by
  decide +kernel
def t162133 : CertTree := (.conflictDup 3 6 8 11)
theorem t162133_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,11,0,12,4,3] [] [] t162133 = true := by
  decide +kernel
def t162132 : CertTree := (.advance 5 7 t188861)
theorem t162132_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,11,12,0,4,3] [] [] t162132 = true := by
  dsimp only [t162132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188861_ok]
  decide +kernel
def t162131 : CertTree := (.conflictDup 2 4 4 7)
theorem t162131_ok : checkTreeNode 12 85 13 [1,5,12,9,8,2,11,0,0,4,3] [] [] t162131 = true := by
  decide +kernel
def t162130 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162130_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,11,0,0,4,3] [12] [] t162130 = true := by
  decide +kernel
def t162129 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t162129_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,0,11,12,4,3] [] [] t162129 = true := by
  decide +kernel
def t162128 : CertTree := (.conflictDup 1 3 5 7)
theorem t162128_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,12,11,0,4,3] [] [] t162128 = true := by
  decide +kernel
def t162127 : CertTree := (.branch false t188858 [(6,t188859),(8,t188860)])
theorem t162127_ok : checkTreeNode 12 85 13 [1,5,9,12,8,2,0,11,0,4,3] [] [] t162127 = true := by
  dsimp only [t162127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188858_ok,t188859_ok,t188860_ok]
  decide +kernel
def t162126 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162126_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,0,11,0,4,3] [12] [] t162126 = true := by
  decide +kernel
def t124202 : CertTree := (.dual 4 [(1,p 0x3491c318818c2),(1,p 0x69218c6)] [])
theorem t124202_ok : checkTreeNode 12 85 12 [1,5,0,0,0,2,8,11,9,4,3] [] [] t124202 = true := by
  decide +kernel
def t124201 : CertTree := (.conflictDup 4 6 8 10)
theorem t124201_ok : checkTreeNode 12 85 12 [1,5,0,0,11,2,8,0,9,4,3] [] [] t124201 = true := by
  decide +kernel
def t124200 : CertTree := (.branch false t162198 [(2,t162199),(4,t162200),(7,t162201)])
theorem t124200_ok : checkTreeNode 12 85 12 [1,5,0,11,0,2,8,0,9,4,3] [] [] t124200 = true := by
  dsimp only [t124200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162198_ok,t162199_ok,t162200_ok,t162201_ok]
  decide +kernel
def t124199 : CertTree := (.conflictDup 1 3 8 11)
theorem t124199_ok : checkTreeNode 12 85 12 [1,5,11,0,0,2,8,0,9,4,3] [] [] t124199 = true := by
  decide +kernel
def t124198 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t124198_ok : checkTreeNode 12 85 12 [1,5,0,0,0,2,8,0,9,4,3] [11] [] t124198 = true := by
  decide +kernel
def t124197 : CertTree := (.dual 9 [(1,p 0x44f24418820c2),(1,p 0x3491c318818c2)] [])
theorem t124197_ok : checkTreeNode 12 85 12 [1,5,0,0,0,2,8,9,11,4,3] [] [] t124197 = true := by
  decide +kernel
def t124196 : CertTree := (.branch false t162194 [(2,t162195),(3,t162196),(8,t162197)])
theorem t124196_ok : checkTreeNode 12 85 12 [1,5,0,0,11,2,8,9,0,4,3] [] [] t124196 = true := by
  dsimp only [t124196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162194_ok,t162195_ok,t162196_ok,t162197_ok]
  decide +kernel
def t124195 : CertTree := (.branch false t162190 [(2,t162191),(4,t162192),(8,t162193)])
theorem t124195_ok : checkTreeNode 12 85 12 [1,5,0,11,0,2,8,9,0,4,3] [] [] t124195 = true := by
  dsimp only [t124195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162190_ok,t162191_ok,t162192_ok,t162193_ok]
  decide +kernel
def t124194 : CertTree := (.conflictDup 0 3 6 8)
theorem t124194_ok : checkTreeNode 12 85 12 [1,5,11,0,0,2,8,9,0,4,3] [] [] t124194 = true := by
  decide +kernel
def t124193 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t124193_ok : checkTreeNode 12 85 12 [1,5,0,0,0,2,8,9,0,4,3] [11] [] t124193 = true := by
  decide +kernel
def t124192 : CertTree := (.branch false t162186 [(2,t162187),(4,t162188),(7,t162189)])
theorem t124192_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,8,0,11,4,3] [] [] t124192 = true := by
  dsimp only [t124192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162186_ok,t162187_ok,t162188_ok,t162189_ok]
  decide +kernel
def t124191 : CertTree := (.branch false t162182 [(2,t162183),(4,t162184),(8,t162185)])
theorem t124191_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,8,11,0,4,3] [] [] t124191 = true := by
  dsimp only [t124191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162182_ok,t162183_ok,t162184_ok,t162185_ok]
  decide +kernel
def t124190 : CertTree := (.branch false t162178 [(2,t162179),(7,t162180),(8,t162181)])
theorem t124190_ok : checkTreeNode 12 85 12 [1,5,0,9,11,2,8,0,0,4,3] [] [] t124190 = true := by
  dsimp only [t124190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162178_ok,t162179_ok,t162180_ok,t162181_ok]
  decide +kernel
def t124189 : CertTree := (.branch false t162174 [(4,t162175),(7,t162176),(8,t162177)])
theorem t124189_ok : checkTreeNode 12 85 12 [1,5,11,9,0,2,8,0,0,4,3] [] [] t124189 = true := by
  dsimp only [t124189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162174_ok,t162175_ok,t162176_ok,t162177_ok]
  decide +kernel
def t124188 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124188_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,8,0,0,4,3] [11] [] t124188 = true := by
  decide +kernel
def t124187 : CertTree := (.conflictDup 0 3 8 10)
theorem t124187_ok : checkTreeNode 12 85 12 [1,5,9,0,0,2,8,0,11,4,3] [] [] t124187 = true := by
  decide +kernel
def t124186 : CertTree := (.branch false t162170 [(3,t162171),(4,t162172),(8,t162173)])
theorem t124186_ok : checkTreeNode 12 85 12 [1,5,9,0,0,2,8,11,0,4,3] [] [] t124186 = true := by
  dsimp only [t124186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162170_ok,t162171_ok,t162172_ok,t162173_ok]
  decide +kernel
def t124185 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t124185_ok : checkTreeNode 12 85 12 [1,5,9,0,11,2,8,0,0,4,3] [] [] t124185 = true := by
  decide +kernel
def t124184 : CertTree := (.branch false t162166 [(4,t162167),(7,t162168),(8,t162169)])
theorem t124184_ok : checkTreeNode 12 85 12 [1,5,9,11,0,2,8,0,0,4,3] [] [] t124184 = true := by
  dsimp only [t124184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162166_ok,t162167_ok,t162168_ok,t162169_ok]
  decide +kernel
def t124183 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t124183_ok : checkTreeNode 12 85 12 [1,5,9,0,0,2,8,0,0,4,3] [11] [] t124183 = true := by
  decide +kernel
def t124182 : CertTree := (.branch false t162162 [(2,t162163),(3,t162164),(6,t162165)])
theorem t124182_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,0,11,9,4,3] [] [] t124182 = true := by
  dsimp only [t124182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162162_ok,t162163_ok,t162164_ok,t162165_ok]
  decide +kernel
def t124181 : CertTree := (.conflictDup 5 7 8 10)
theorem t124181_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,11,0,9,4,3] [] [] t124181 = true := by
  decide +kernel
def t124180 : CertTree := (.branch false t162158 [(2,t162159),(6,t162160),(7,t162161)])
theorem t124180_ok : checkTreeNode 12 85 12 [1,5,0,11,8,2,0,0,9,4,3] [] [] t124180 = true := by
  dsimp only [t124180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162158_ok,t162159_ok,t162160_ok,t162161_ok]
  decide +kernel
def t124179 : CertTree := (.conflictDup 1 3 8 11)
theorem t124179_ok : checkTreeNode 12 85 12 [1,5,11,0,8,2,0,0,9,4,3] [] [] t124179 = true := by
  decide +kernel
def t124178 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t124178_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,0,0,9,4,3] [11] [] t124178 = true := by
  decide +kernel
def t124177 : CertTree := (.branch false t162154 [(2,t162155),(3,t162156),(6,t162157)])
theorem t124177_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,0,9,11,4,3] [] [] t124177 = true := by
  dsimp only [t124177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162154_ok,t162155_ok,t162156_ok,t162157_ok]
  decide +kernel
def t124176 : CertTree := (.branch false t162150 [(2,t162151),(3,t162152),(8,t162153)])
theorem t124176_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,11,9,0,4,3] [] [] t124176 = true := by
  dsimp only [t124176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162150_ok,t162151_ok,t162152_ok,t162153_ok]
  decide +kernel
def t124175 : CertTree := (.branch false t162146 [(2,t162147),(6,t162148),(8,t162149)])
theorem t124175_ok : checkTreeNode 12 85 12 [1,5,0,11,8,2,0,9,0,4,3] [] [] t124175 = true := by
  dsimp only [t124175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162146_ok,t162147_ok,t162148_ok,t162149_ok]
  decide +kernel
def t124174 : CertTree := (.branch false t162142 [(3,t162143),(6,t162144),(8,t162145)])
theorem t124174_ok : checkTreeNode 12 85 12 [1,5,11,0,8,2,0,9,0,4,3] [] [] t124174 = true := by
  dsimp only [t124174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162142_ok,t162143_ok,t162144_ok,t162145_ok]
  decide +kernel
def t124173 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t124173_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,0,9,0,4,3] [11] [] t124173 = true := by
  decide +kernel
def t124172 : CertTree := (.branch false t162138 [(2,t162139),(6,t162140),(7,t162141)])
theorem t124172_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,0,0,11,4,3] [] [] t124172 = true := by
  dsimp only [t124172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162138_ok,t162139_ok,t162140_ok,t162141_ok]
  decide +kernel
def t124171 : CertTree := (.branch false t162134 [(2,t162135),(6,t162136),(8,t162137)])
theorem t124171_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,0,11,0,4,3] [] [] t124171 = true := by
  dsimp only [t124171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162134_ok,t162135_ok,t162136_ok,t162137_ok]
  decide +kernel
def t124170 : CertTree := (.branch false t162130 [(2,t162131),(7,t162132),(8,t162133)])
theorem t124170_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,11,0,0,4,3] [] [] t124170 = true := by
  dsimp only [t124170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162130_ok,t162131_ok,t162132_ok,t162133_ok]
  decide +kernel
def t124169 : CertTree := (.conflictDup 0 3 3 5)
theorem t124169_ok : checkTreeNode 12 85 12 [1,5,11,9,8,2,0,0,0,4,3] [] [] t124169 = true := by
  decide +kernel
def t124168 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t124168_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,0,0,0,4,3] [11] [] t124168 = true := by
  decide +kernel
def t124167 : CertTree := (.conflictDup 0 3 8 10)
theorem t124167_ok : checkTreeNode 12 85 12 [1,5,9,0,8,2,0,0,11,4,3] [] [] t124167 = true := by
  decide +kernel
def t124166 : CertTree := (.branch false t162126 [(3,t162127),(6,t162128),(8,t162129)])
theorem t124166_ok : checkTreeNode 12 85 12 [1,5,9,0,8,2,0,11,0,4,3] [] [] t124166 = true := by
  dsimp only [t124166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162126_ok,t162127_ok,t162128_ok,t162129_ok]
  decide +kernel
def t124165 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t124165_ok : checkTreeNode 12 85 12 [1,5,9,0,8,2,11,0,0,4,3] [] [] t124165 = true := by
  decide +kernel
def t124164 : CertTree := (.dual 4 [(1,p 0x2e89e39cc),(1,p 0x2689e39cc)] [])
theorem t124164_ok : checkTreeNode 12 85 12 [1,5,9,11,8,2,0,0,0,4,3] [] [] t124164 = true := by
  decide +kernel
def t124163 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t124163_ok : checkTreeNode 12 85 12 [1,5,9,0,8,2,0,0,0,4,3] [11] [] t124163 = true := by
  decide +kernel
def t87118 : CertTree := (.branch false t124198 [(2,t124199),(3,t124200),(4,t124201),(7,t124202)])
theorem t87118_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,8,0,9,4,3] [] [] t87118 = true := by
  dsimp only [t87118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124198_ok,t124199_ok,t124200_ok,t124201_ok,t124202_ok]
  decide +kernel
def t87117 : CertTree := (.branch false t124193 [(2,t124194),(3,t124195),(4,t124196),(8,t124197)])
theorem t87117_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,8,9,0,4,3] [] [] t87117 = true := by
  dsimp only [t87117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124193_ok,t124194_ok,t124195_ok,t124196_ok,t124197_ok]
  decide +kernel
def t87116 : CertTree := (.branch false t124188 [(2,t124189),(4,t124190),(7,t124191),(8,t124192)])
theorem t87116_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,8,0,0,4,3] [] [] t87116 = true := by
  dsimp only [t87116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124188_ok,t124189_ok,t124190_ok,t124191_ok,t124192_ok]
  decide +kernel
def t87115 : CertTree := (.branch false t124183 [(3,t124184),(4,t124185),(7,t124186),(8,t124187)])
theorem t87115_ok : checkTreeNode 12 85 11 [1,5,9,0,0,2,8,0,0,4,3] [] [] t87115 = true := by
  dsimp only [t87115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124183_ok,t124184_ok,t124185_ok,t124186_ok,t124187_ok]
  decide +kernel
def t87114 : CertTree := (.branch false t124178 [(2,t124179),(3,t124180),(6,t124181),(7,t124182)])
theorem t87114_ok : checkTreeNode 12 85 11 [1,5,0,0,8,2,0,0,9,4,3] [] [] t87114 = true := by
  dsimp only [t87114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124178_ok,t124179_ok,t124180_ok,t124181_ok,t124182_ok]
  decide +kernel
def t87113 : CertTree := (.branch false t124173 [(2,t124174),(3,t124175),(6,t124176),(8,t124177)])
theorem t87113_ok : checkTreeNode 12 85 11 [1,5,0,0,8,2,0,9,0,4,3] [] [] t87113 = true := by
  dsimp only [t87113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124173_ok,t124174_ok,t124175_ok,t124176_ok,t124177_ok]
  decide +kernel
def t87112 : CertTree := (.branch false t124168 [(2,t124169),(6,t124170),(7,t124171),(8,t124172)])
theorem t87112_ok : checkTreeNode 12 85 11 [1,5,0,9,8,2,0,0,0,4,3] [] [] t87112 = true := by
  dsimp only [t87112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124168_ok,t124169_ok,t124170_ok,t124171_ok,t124172_ok]
  decide +kernel
def t87111 : CertTree := (.branch false t124163 [(3,t124164),(6,t124165),(7,t124166),(8,t124167)])
theorem t87111_ok : checkTreeNode 12 85 11 [1,5,9,0,8,2,0,0,0,4,3] [] [] t87111 = true := by
  dsimp only [t87111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124163_ok,t124164_ok,t124165_ok,t124166_ok,t124167_ok]
  decide +kernel
def t51190 : CertTree := (.advance 5 7 t87118)
theorem t51190_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,8,0,9,4,3] [] [] t51190 = true := by
  dsimp only [t51190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87118_ok]
  decide +kernel
def t51189 : CertTree := (.advance 5 7 t87117)
theorem t51189_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,8,9,0,4,3] [] [] t51189 = true := by
  dsimp only [t51189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87117_ok]
  decide +kernel
def t51188 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t51188_ok : checkTreeNode 12 85 10 [1,5,0,0,9,2,8,0,0,4,3] [] [] t51188 = true := by
  decide +kernel
def t51187 : CertTree := (.advance 5 7 t87116)
theorem t51187_ok : checkTreeNode 12 85 10 [1,5,0,9,0,2,8,0,0,4,3] [] [] t51187 = true := by
  dsimp only [t51187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87116_ok]
  decide +kernel
def t51186 : CertTree := (.advance 5 7 t87115)
theorem t51186_ok : checkTreeNode 12 85 10 [1,5,9,0,0,2,8,0,0,4,3] [] [] t51186 = true := by
  dsimp only [t51186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87115_ok]
  decide +kernel
def t51185 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51185_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,8,0,0,4,3] [9] [] t51185 = true := by
  decide +kernel
def t51184 : CertTree := (.advance 4 6 t87114)
theorem t51184_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,0,9,4,3] [] [] t51184 = true := by
  dsimp only [t51184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87114_ok]
  decide +kernel
def t51183 : CertTree := (.advance 4 6 t87113)
theorem t51183_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,9,0,4,3] [] [] t51183 = true := by
  dsimp only [t51183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87113_ok]
  decide +kernel
def t51182 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t51182_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,9,0,0,4,3] [] [] t51182 = true := by
  decide +kernel
def t51181 : CertTree := (.advance 4 6 t87112)
theorem t51181_ok : checkTreeNode 12 85 10 [1,5,0,9,8,2,0,0,0,4,3] [] [] t51181 = true := by
  dsimp only [t51181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87112_ok]
  decide +kernel
def t51180 : CertTree := (.advance 4 6 t87111)
theorem t51180_ok : checkTreeNode 12 85 10 [1,5,9,0,8,2,0,0,0,4,3] [] [] t51180 = true := by
  dsimp only [t51180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87111_ok]
  decide +kernel
def t51179 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t51179_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,0,0,4,3] [9] [] t51179 = true := by
  decide +kernel
def t26809 : CertTree := (.branch false t51185 [(2,t51186),(3,t51187),(4,t51188),(7,t51189),(8,t51190)])
theorem t26809_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,8,0,0,4,3] [] [] t26809 = true := by
  dsimp only [t26809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51185_ok,t51186_ok,t51187_ok,t51188_ok,t51189_ok,t51190_ok]
  decide +kernel
def t26808 : CertTree := (.branch false t51179 [(2,t51180),(3,t51181),(6,t51182),(7,t51183),(8,t51184)])
theorem t26808_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,0,0,0,4,3] [] [] t26808 = true := by
  dsimp only [t26808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51179_ok,t51180_ok,t51181_ok,t51182_ok,t51183_ok,t51184_ok]
  decide +kernel
end Pure12L85
