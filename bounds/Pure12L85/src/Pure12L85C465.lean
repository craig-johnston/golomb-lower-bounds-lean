import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210929 : CertTree := (.conflictDup 0 3 8 11)
theorem t210929_ok : checkTreeNode 12 85 18 [1,2,17,6,8,5,10,12,9,7,4] [] [] t210929 = true := by
  decide +kernel
def t210928 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210928_ok : checkTreeNode 12 85 18 [1,2,0,6,8,5,10,12,9,7,4] [17] [] t210928 = true := by
  decide +kernel
def t210221 : CertTree := (.branch false t210928 [(2,t210929)])
theorem t210221_ok : checkTreeNode 12 85 17 [1,2,0,6,8,5,10,12,9,7,4] [] [] t210221 = true := by
  dsimp only [t210221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210928_ok,t210929_ok]
  decide +kernel
def t208193 : CertTree := (.advance 8 10 t210221)
theorem t208193_ok : checkTreeNode 12 85 16 [1,2,0,6,8,5,10,12,9,7,4] [] [] t208193 = true := by
  dsimp only [t208193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210221_ok]
  decide +kernel
def t201776 : CertTree := (.advance 5 7 t208193)
theorem t201776_ok : checkTreeNode 12 85 15 [1,2,0,6,8,5,10,12,9,7,4] [] [] t201776 = true := by
  dsimp only [t201776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208193_ok]
  decide +kernel
def t187019 : CertTree := (.conflictDup 2 4 8 10)
theorem t187019_ok : checkTreeNode 12 85 14 [1,2,13,6,10,5,9,8,12,7,4] [] [] t187019 = true := by
  decide +kernel
def t187018 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187018_ok : checkTreeNode 12 85 14 [1,2,0,6,10,5,9,8,12,7,4] [13] [] t187018 = true := by
  decide +kernel
def t187017 : CertTree := (.advance 3 5 t201776)
theorem t187017_ok : checkTreeNode 12 85 14 [1,2,0,6,8,5,10,12,9,7,4] [] [] t187017 = true := by
  dsimp only [t187017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201776_ok]
  decide +kernel
def t158917 : CertTree := (.conflictDup 4 6 7 9)
theorem t158917_ok : checkTreeNode 12 85 13 [1,2,0,6,12,5,10,8,9,7,4] [] [] t158917 = true := by
  decide +kernel
def t158916 : CertTree := (.conflictDup 1 4 8 11)
theorem t158916_ok : checkTreeNode 12 85 13 [1,2,12,6,0,5,10,8,9,7,4] [] [] t158916 = true := by
  decide +kernel
def t158915 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158915_ok : checkTreeNode 12 85 13 [1,2,0,6,0,5,10,8,9,7,4] [12] [] t158915 = true := by
  decide +kernel
def t158914 : CertTree := (.branch false t187018 [(2,t187019)])
theorem t158914_ok : checkTreeNode 12 85 13 [1,2,0,6,10,5,9,8,12,7,4] [] [] t158914 = true := by
  dsimp only [t158914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187018_ok,t187019_ok]
  decide +kernel
def t158913 : CertTree := (.conflictDup 1 3 5 7)
theorem t158913_ok : checkTreeNode 12 85 13 [1,2,12,6,10,5,9,8,0,7,4] [] [] t158913 = true := by
  decide +kernel
def t158912 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158912_ok : checkTreeNode 12 85 13 [1,2,0,6,10,5,9,8,0,7,4] [12] [] t158912 = true := by
  decide +kernel
def t158911 : CertTree := (.conflictDup 5 7 8 10)
theorem t158911_ok : checkTreeNode 12 85 13 [1,2,0,6,9,5,12,8,10,7,4] [] [] t158911 = true := by
  decide +kernel
def t158910 : CertTree := (.conflictDup 0 4 8 11)
theorem t158910_ok : checkTreeNode 12 85 13 [1,2,12,6,9,5,0,8,10,7,4] [] [] t158910 = true := by
  decide +kernel
def t158909 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158909_ok : checkTreeNode 12 85 13 [1,2,0,6,9,5,0,8,10,7,4] [12] [] t158909 = true := by
  decide +kernel
def t158908 : CertTree := (.conflictDup 3 5 6 8)
theorem t158908_ok : checkTreeNode 12 85 13 [1,2,0,6,12,5,8,10,9,7,4] [] [] t158908 = true := by
  decide +kernel
def t158907 : CertTree := (.conflictDup 1 4 8 11)
theorem t158907_ok : checkTreeNode 12 85 13 [1,2,12,6,0,5,8,10,9,7,4] [] [] t158907 = true := by
  decide +kernel
def t158906 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158906_ok : checkTreeNode 12 85 13 [1,2,0,6,0,5,8,10,9,7,4] [12] [] t158906 = true := by
  decide +kernel
def t158905 : CertTree := (.conflictDup 4 7 8 11)
theorem t158905_ok : checkTreeNode 12 85 13 [1,2,0,6,10,5,8,9,12,7,4] [] [] t158905 = true := by
  decide +kernel
def t158904 : CertTree := (.conflictDup 0 3 4 6)
theorem t158904_ok : checkTreeNode 12 85 13 [1,2,12,6,10,5,8,9,0,7,4] [] [] t158904 = true := by
  decide +kernel
def t158903 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158903_ok : checkTreeNode 12 85 13 [1,2,0,6,10,5,8,9,0,7,4] [12] [] t158903 = true := by
  decide +kernel
def t158902 : CertTree := (.conflictDup 4 7 7 9)
theorem t158902_ok : checkTreeNode 12 85 13 [1,2,0,6,9,5,8,12,10,7,4] [] [] t158902 = true := by
  decide +kernel
def t158901 : CertTree := (.conflictDup 0 4 8 11)
theorem t158901_ok : checkTreeNode 12 85 13 [1,2,12,6,9,5,8,0,10,7,4] [] [] t158901 = true := by
  decide +kernel
def t158900 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158900_ok : checkTreeNode 12 85 13 [1,2,0,6,9,5,8,0,10,7,4] [12] [] t158900 = true := by
  decide +kernel
def t158899 : CertTree := (.conflictDup 5 8 8 11)
theorem t158899_ok : checkTreeNode 12 85 13 [1,2,0,6,9,5,8,10,12,7,4] [] [] t158899 = true := by
  decide +kernel
def t158898 : CertTree := (.conflictDup 2 4 6 8)
theorem t158898_ok : checkTreeNode 12 85 13 [1,2,12,6,9,5,8,10,0,7,4] [] [] t158898 = true := by
  decide +kernel
def t158897 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158897_ok : checkTreeNode 12 85 13 [1,2,0,6,9,5,8,10,0,7,4] [12] [] t158897 = true := by
  decide +kernel
def t158896 : CertTree := (.advance 4 6 t187017)
theorem t158896_ok : checkTreeNode 12 85 13 [1,2,0,6,8,5,10,12,9,7,4] [] [] t158896 = true := by
  dsimp only [t158896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187017_ok]
  decide +kernel
def t158895 : CertTree := (.conflictDup 1 4 8 11)
theorem t158895_ok : checkTreeNode 12 85 13 [1,2,12,6,8,5,10,0,9,7,4] [] [] t158895 = true := by
  decide +kernel
def t158894 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158894_ok : checkTreeNode 12 85 13 [1,2,0,6,8,5,10,0,9,7,4] [12] [] t158894 = true := by
  decide +kernel
def t119771 : CertTree := (.branch false t158915 [(2,t158916),(4,t158917)])
theorem t119771_ok : checkTreeNode 12 85 12 [1,2,0,6,0,5,10,8,9,7,4] [] [] t119771 = true := by
  dsimp only [t119771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158915_ok,t158916_ok,t158917_ok]
  decide +kernel
def t119770 : CertTree := (.branch false t158912 [(2,t158913),(8,t158914)])
theorem t119770_ok : checkTreeNode 12 85 12 [1,2,0,6,10,5,9,8,0,7,4] [] [] t119770 = true := by
  dsimp only [t119770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158912_ok,t158913_ok,t158914_ok]
  decide +kernel
def t119769 : CertTree := (.branch false t158909 [(2,t158910),(6,t158911)])
theorem t119769_ok : checkTreeNode 12 85 12 [1,2,0,6,9,5,0,8,10,7,4] [] [] t119769 = true := by
  dsimp only [t119769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158909_ok,t158910_ok,t158911_ok]
  decide +kernel
def t119768 : CertTree := (.branch false t158906 [(2,t158907),(4,t158908)])
theorem t119768_ok : checkTreeNode 12 85 12 [1,2,0,6,0,5,8,10,9,7,4] [] [] t119768 = true := by
  dsimp only [t119768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158906_ok,t158907_ok,t158908_ok]
  decide +kernel
def t119767 : CertTree := (.branch false t158903 [(2,t158904),(8,t158905)])
theorem t119767_ok : checkTreeNode 12 85 12 [1,2,0,6,10,5,8,9,0,7,4] [] [] t119767 = true := by
  dsimp only [t119767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158903_ok,t158904_ok,t158905_ok]
  decide +kernel
def t119766 : CertTree := (.branch false t158900 [(2,t158901),(7,t158902)])
theorem t119766_ok : checkTreeNode 12 85 12 [1,2,0,6,9,5,8,0,10,7,4] [] [] t119766 = true := by
  dsimp only [t119766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158900_ok,t158901_ok,t158902_ok]
  decide +kernel
def t119765 : CertTree := (.branch false t158897 [(2,t158898),(8,t158899)])
theorem t119765_ok : checkTreeNode 12 85 12 [1,2,0,6,9,5,8,10,0,7,4] [] [] t119765 = true := by
  dsimp only [t119765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158897_ok,t158898_ok,t158899_ok]
  decide +kernel
def t119764 : CertTree := (.branch false t158894 [(2,t158895),(7,t158896)])
theorem t119764_ok : checkTreeNode 12 85 12 [1,2,0,6,8,5,10,0,9,7,4] [] [] t119764 = true := by
  dsimp only [t119764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158894_ok,t158895_ok,t158896_ok]
  decide +kernel
def t119763 : CertTree := (.conflictDup 3 6 8 11)
theorem t119763_ok : checkTreeNode 12 85 12 [1,2,0,6,11,5,9,7,10,8,4] [] [] t119763 = true := by
  decide +kernel
def t119762 : CertTree := (.conflictDup 2 4 7 9)
theorem t119762_ok : checkTreeNode 12 85 12 [1,2,11,6,0,5,9,7,10,8,4] [] [] t119762 = true := by
  decide +kernel
def t119761 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t119761_ok : checkTreeNode 12 85 12 [1,2,0,6,0,5,9,7,10,8,4] [11] [] t119761 = true := by
  decide +kernel
def t119760 : CertTree := (.conflictDup 6 8 8 10)
theorem t119760_ok : checkTreeNode 12 85 12 [1,2,0,6,9,5,11,7,10,8,4] [] [] t119760 = true := by
  decide +kernel
def t119759 : CertTree := (.conflictDup 0 5 7 11)
theorem t119759_ok : checkTreeNode 12 85 12 [1,2,11,6,9,5,0,7,10,8,4] [] [] t119759 = true := by
  decide +kernel
def t119758 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119758_ok : checkTreeNode 12 85 12 [1,2,0,6,9,5,0,7,10,8,4] [11] [] t119758 = true := by
  decide +kernel
def t82112 : CertTree := (.conflictDup 6 8 8 11)
theorem t82112_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,10,9,8,7,4] [] [] t82112 = true := by
  decide +kernel
def t82111 : CertTree := (.conflictDup 4 6 8 10)
theorem t82111_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,0,9,8,7,4] [] [] t82111 = true := by
  decide +kernel
def t82110 : CertTree := (.conflictDup 0 4 8 11)
theorem t82110_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,0,9,8,7,4] [] [] t82110 = true := by
  decide +kernel
def t82109 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82109_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,0,9,8,7,4] [10] [] t82109 = true := by
  decide +kernel
def t82108 : CertTree := (.conflictDup 6 8 8 11)
theorem t82108_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,10,8,7,4] [] [] t82108 = true := by
  decide +kernel
def t82107 : CertTree := (.conflictDup 4 6 8 10)
theorem t82107_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,9,0,8,7,4] [] [] t82107 = true := by
  decide +kernel
def t82106 : CertTree := (.conflictDup 0 4 8 11)
theorem t82106_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,9,0,8,7,4] [] [] t82106 = true := by
  decide +kernel
def t82105 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82105_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,0,8,7,4] [10] [] t82105 = true := by
  decide +kernel
def t82104 : CertTree := (.advance 9 11 t119771)
theorem t82104_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,10,8,9,7,4] [] [] t82104 = true := by
  dsimp only [t82104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119771_ok]
  decide +kernel
def t82103 : CertTree := (.conflictDup 3 5 8 10)
theorem t82103_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,0,8,9,7,4] [] [] t82103 = true := by
  decide +kernel
def t82102 : CertTree := (.conflictDup 2 4 8 10)
theorem t82102_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,0,8,9,7,4] [] [] t82102 = true := by
  decide +kernel
def t82101 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82101_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,0,8,9,7,4] [10] [] t82101 = true := by
  decide +kernel
def t82100 : CertTree := (.conflictDup 6 8 8 10)
theorem t82100_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,8,10,7,4] [] [] t82100 = true := by
  decide +kernel
def t82099 : CertTree := (.advance 9 11 t119770)
theorem t82099_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,9,8,0,7,4] [] [] t82099 = true := by
  dsimp only [t82099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119770_ok]
  decide +kernel
def t82098 : CertTree := (.dual 5 [(1,p 0x1729281a3148),(1,p 0x294a)] [])
theorem t82098_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,9,8,0,7,4] [] [] t82098 = true := by
  decide +kernel
def t82097 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82097_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,8,0,7,4] [10] [] t82097 = true := by
  decide +kernel
def t82096 : CertTree := (.advance 9 11 t119769)
theorem t82096_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,0,8,10,7,4] [] [] t82096 = true := by
  dsimp only [t82096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119769_ok]
  decide +kernel
def t82095 : CertTree := (.conflictDup 3 5 5 7)
theorem t82095_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,10,8,0,7,4] [] [] t82095 = true := by
  decide +kernel
def t82094 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t82094_ok : checkTreeNode 12 85 11 [1,2,10,6,9,5,0,8,0,7,4] [] [] t82094 = true := by
  decide +kernel
def t82093 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82093_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,0,8,0,7,4] [10] [] t82093 = true := by
  decide +kernel
def t82092 : CertTree := (.advance 9 11 t119768)
theorem t82092_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,8,10,9,7,4] [] [] t82092 = true := by
  dsimp only [t82092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119768_ok]
  decide +kernel
def t82091 : CertTree := (.conflictDup 3 5 8 10)
theorem t82091_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,8,0,9,7,4] [] [] t82091 = true := by
  decide +kernel
def t82090 : CertTree := (.conflictDup 2 4 8 10)
theorem t82090_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,8,0,9,7,4] [] [] t82090 = true := by
  decide +kernel
def t82089 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82089_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,8,0,9,7,4] [10] [] t82089 = true := by
  decide +kernel
def t82088 : CertTree := (.conflictDup 6 8 8 10)
theorem t82088_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,8,9,10,7,4] [] [] t82088 = true := by
  decide +kernel
def t82087 : CertTree := (.advance 9 11 t119767)
theorem t82087_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,8,9,0,7,4] [] [] t82087 = true := by
  dsimp only [t82087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119767_ok]
  decide +kernel
def t82086 : CertTree := (.conflictDup 0 3 5 7)
theorem t82086_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,8,9,0,7,4] [] [] t82086 = true := by
  decide +kernel
def t82085 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82085_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,8,9,0,7,4] [10] [] t82085 = true := by
  decide +kernel
def t82084 : CertTree := (.advance 9 11 t119766)
theorem t82084_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,8,0,10,7,4] [] [] t82084 = true := by
  dsimp only [t82084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119766_ok]
  decide +kernel
def t82083 : CertTree := (.advance 9 11 t119765)
theorem t82083_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,8,10,0,7,4] [] [] t82083 = true := by
  dsimp only [t82083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119765_ok]
  decide +kernel
def t82082 : CertTree := (.conflictDup 0 3 5 7)
theorem t82082_ok : checkTreeNode 12 85 11 [1,2,10,6,9,5,8,0,0,7,4] [] [] t82082 = true := by
  decide +kernel
def t82081 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t82081_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,8,0,0,7,4] [10] [] t82081 = true := by
  decide +kernel
def t82080 : CertTree := (.conflictDup 3 6 7 9)
theorem t82080_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,0,10,9,7,4] [] [] t82080 = true := by
  decide +kernel
def t82079 : CertTree := (.advance 9 11 t119764)
theorem t82079_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,10,0,9,7,4] [] [] t82079 = true := by
  dsimp only [t82079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119764_ok]
  decide +kernel
def t82078 : CertTree := (.conflictDup 2 4 8 10)
theorem t82078_ok : checkTreeNode 12 85 11 [1,2,10,6,8,5,0,0,9,7,4] [] [] t82078 = true := by
  decide +kernel
def t82077 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t82077_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,0,0,9,7,4] [10] [] t82077 = true := by
  decide +kernel
def t82076 : CertTree := (.conflictDup 3 6 7 9)
theorem t82076_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,0,9,10,7,4] [] [] t82076 = true := by
  decide +kernel
def t82075 : CertTree := (.conflictDup 3 6 6 8)
theorem t82075_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,10,9,0,7,4] [] [] t82075 = true := by
  decide +kernel
def t82074 : CertTree := (.conflictDup 0 3 4 6)
theorem t82074_ok : checkTreeNode 12 85 11 [1,2,10,6,8,5,0,9,0,7,4] [] [] t82074 = true := by
  decide +kernel
def t82073 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82073_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,0,9,0,7,4] [10] [] t82073 = true := by
  decide +kernel
def t82072 : CertTree := (.conflictDup 6 8 8 11)
theorem t82072_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,10,9,7,8,4] [] [] t82072 = true := by
  decide +kernel
def t82071 : CertTree := (.conflictDup 4 6 8 10)
theorem t82071_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,0,9,7,8,4] [] [] t82071 = true := by
  decide +kernel
def t82070 : CertTree := (.conflictDup 1 3 9 11)
theorem t82070_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,0,9,7,8,4] [] [] t82070 = true := by
  decide +kernel
def t82069 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82069_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,0,9,7,8,4] [10] [] t82069 = true := by
  decide +kernel
def t82068 : CertTree := (.conflictDup 6 8 8 11)
theorem t82068_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,10,7,8,4] [] [] t82068 = true := by
  decide +kernel
def t82067 : CertTree := (.conflictDup 4 6 8 10)
theorem t82067_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,9,0,7,8,4] [] [] t82067 = true := by
  decide +kernel
def t82066 : CertTree := (.conflictDup 1 3 9 11)
theorem t82066_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,9,0,7,8,4] [] [] t82066 = true := by
  decide +kernel
def t82065 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82065_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,0,7,8,4] [10] [] t82065 = true := by
  decide +kernel
def t82064 : CertTree := (.conflictDup 5 7 7 9)
theorem t82064_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,10,8,7,9,4] [] [] t82064 = true := by
  decide +kernel
def t82063 : CertTree := (.conflictDup 3 5 8 10)
theorem t82063_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,0,8,7,9,4] [] [] t82063 = true := by
  decide +kernel
def t82062 : CertTree := (.conflictDup 0 3 9 11)
theorem t82062_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,0,8,7,9,4] [] [] t82062 = true := by
  decide +kernel
def t82061 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82061_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,0,8,7,9,4] [10] [] t82061 = true := by
  decide +kernel
def t82060 : CertTree := (.conflictDup 4 6 9 11)
theorem t82060_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,8,0,7,10,4] [] [] t82060 = true := by
  decide +kernel
def t82059 : CertTree := (.dual 9998 [(357,p 0x172d4916a40b51c5a8c34618830c2),(476,p 0x5cb5245a9034618830c2),(3572,p 0x5294)] [])
theorem t82059_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,8,10,7,0,4] [] [] t82059 = true := by
  decide +kernel
def t82058 : CertTree := (.conflictDup 0 3 5 7)
theorem t82058_ok : checkTreeNode 12 85 11 [1,2,10,6,9,5,8,0,7,0,4] [] [] t82058 = true := by
  decide +kernel
def t82057 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82057_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,8,0,7,0,4] [10] [] t82057 = true := by
  decide +kernel
def t82056 : CertTree := (.conflictDup 3 5 9 11)
theorem t82056_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,0,9,7,10,4] [] [] t82056 = true := by
  decide +kernel
def t82055 : CertTree := (.conflictDup 3 6 6 8)
theorem t82055_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,10,9,7,0,4] [] [] t82055 = true := by
  decide +kernel
def t82054 : CertTree := (.conflictDup 2 4 7 9)
theorem t82054_ok : checkTreeNode 12 85 11 [1,2,10,6,8,5,0,9,7,0,4] [] [] t82054 = true := by
  decide +kernel
def t82053 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82053_ok : checkTreeNode 12 85 11 [1,2,0,6,8,5,0,9,7,0,4] [10] [] t82053 = true := by
  decide +kernel
def t82052 : CertTree := (.conflictDup 6 8 8 10)
theorem t82052_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,10,7,9,8,4] [] [] t82052 = true := by
  decide +kernel
def t82051 : CertTree := (.conflictDup 3 6 8 11)
theorem t82051_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,0,7,9,8,4] [] [] t82051 = true := by
  decide +kernel
def t82050 : CertTree := (.conflictDup 1 3 9 11)
theorem t82050_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,0,7,9,8,4] [] [] t82050 = true := by
  decide +kernel
def t82049 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82049_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,0,7,9,8,4] [10] [] t82049 = true := by
  decide +kernel
def t82048 : CertTree := (.branch false t119761 [(2,t119762),(4,t119763)])
theorem t82048_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,7,10,8,4] [] [] t82048 = true := by
  dsimp only [t82048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119761_ok,t119762_ok,t119763_ok]
  decide +kernel
def t82047 : CertTree := (.conflictDup 3 5 6 8)
theorem t82047_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,9,7,0,8,4] [] [] t82047 = true := by
  decide +kernel
def t82046 : CertTree := (.conflictDup 1 3 9 11)
theorem t82046_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,9,7,0,8,4] [] [] t82046 = true := by
  decide +kernel
def t82045 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82045_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,7,0,8,4] [10] [] t82045 = true := by
  decide +kernel
def t82044 : CertTree := (.branch false t119758 [(2,t119759),(6,t119760)])
theorem t82044_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,0,7,10,8,4] [] [] t82044 = true := by
  dsimp only [t82044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119758_ok,t119759_ok,t119760_ok]
  decide +kernel
def t82043 : CertTree := (.conflictDup 3 5 5 7)
theorem t82043_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,10,7,0,8,4] [] [] t82043 = true := by
  decide +kernel
def t82042 : CertTree := (.conflictDup 1 3 9 11)
theorem t82042_ok : checkTreeNode 12 85 11 [1,2,10,6,9,5,0,7,0,8,4] [] [] t82042 = true := by
  decide +kernel
def t82041 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82041_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,0,7,0,8,4] [10] [] t82041 = true := by
  decide +kernel
def t82040 : CertTree := (.conflictDup 6 8 8 10)
theorem t82040_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,10,7,8,9,4] [] [] t82040 = true := by
  decide +kernel
def t82039 : CertTree := (.conflictDup 3 6 8 11)
theorem t82039_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,0,7,8,9,4] [] [] t82039 = true := by
  decide +kernel
def t82038 : CertTree := (.conflictDup 0 3 9 11)
theorem t82038_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,0,7,8,9,4] [] [] t82038 = true := by
  decide +kernel
def t82037 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82037_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,0,7,8,9,4] [10] [] t82037 = true := by
  decide +kernel
def t82036 : CertTree := (.conflictDup 6 8 8 10)
theorem t82036_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,7,10,8,9,4] [] [] t82036 = true := by
  decide +kernel
def t82035 : CertTree := (.conflictDup 3 6 8 11)
theorem t82035_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,7,0,8,9,4] [] [] t82035 = true := by
  decide +kernel
def t82034 : CertTree := (.conflictDup 0 3 9 11)
theorem t82034_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,7,0,8,9,4] [] [] t82034 = true := by
  decide +kernel
def t82033 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82033_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,7,0,8,9,4] [10] [] t82033 = true := by
  decide +kernel
def t82032 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t82032_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,7,8,10,9,4] [] [] t82032 = true := by
  decide +kernel
def t82031 : CertTree := (.conflictDup 4 6 6 8)
theorem t82031_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,7,8,0,9,4] [] [] t82031 = true := by
  decide +kernel
def t82030 : CertTree := (.conflictDup 0 3 9 11)
theorem t82030_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,7,8,0,9,4] [] [] t82030 = true := by
  decide +kernel
def t82029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82029_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,7,8,0,9,4] [10] [] t82029 = true := by
  decide +kernel
def t46323 : CertTree := (.branch false t82109 [(2,t82110),(4,t82111),(6,t82112)])
theorem t46323_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,9,8,7,4] [] [] t46323 = true := by
  dsimp only [t46323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82109_ok,t82110_ok,t82111_ok,t82112_ok]
  decide +kernel
def t46322 : CertTree := (.branch false t82105 [(2,t82106),(4,t82107),(7,t82108)])
theorem t46322_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,9,0,8,7,4] [] [] t46322 = true := by
  dsimp only [t46322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82105_ok,t82106_ok,t82107_ok,t82108_ok]
  decide +kernel
def t46321 : CertTree := (.conflictDup 3 5 8 10)
theorem t46321_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,0,0,8,7,4] [] [] t46321 = true := by
  decide +kernel
def t46320 : CertTree := (.conflictDup 1 3 9 11)
theorem t46320_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,0,0,8,7,4] [] [] t46320 = true := by
  decide +kernel
def t46319 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t46319_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,0,8,7,4] [9] [] t46319 = true := by
  decide +kernel
def t46318 : CertTree := (.branch false t82101 [(2,t82102),(4,t82103),(6,t82104)])
theorem t46318_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,8,9,7,4] [] [] t46318 = true := by
  dsimp only [t46318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82101_ok,t82102_ok,t82103_ok,t82104_ok]
  decide +kernel
def t46317 : CertTree := (.branch false t82097 [(2,t82098),(4,t82099),(8,t82100)])
theorem t46317_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,9,8,0,7,4] [] [] t46317 = true := by
  dsimp only [t46317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82097_ok,t82098_ok,t82099_ok,t82100_ok]
  decide +kernel
def t46316 : CertTree := (.branch false t82093 [(2,t82094),(6,t82095),(8,t82096)])
theorem t46316_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,0,8,0,7,4] [] [] t46316 = true := by
  dsimp only [t46316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82093_ok,t82094_ok,t82095_ok,t82096_ok]
  decide +kernel
def t46315 : CertTree := (.conflictDup 1 3 9 11)
theorem t46315_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,0,8,0,7,4] [] [] t46315 = true := by
  decide +kernel
def t46314 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46314_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,8,0,7,4] [9] [] t46314 = true := by
  decide +kernel
def t46313 : CertTree := (.branch false t82089 [(2,t82090),(4,t82091),(7,t82092)])
theorem t46313_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,0,9,7,4] [] [] t46313 = true := by
  dsimp only [t46313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82089_ok,t82090_ok,t82091_ok,t82092_ok]
  decide +kernel
def t46312 : CertTree := (.branch false t82085 [(2,t82086),(4,t82087),(8,t82088)])
theorem t46312_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,9,0,7,4] [] [] t46312 = true := by
  dsimp only [t46312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82085_ok,t82086_ok,t82087_ok,t82088_ok]
  decide +kernel
def t46311 : CertTree := (.branch false t82081 [(2,t82082),(7,t82083),(8,t82084)])
theorem t46311_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,8,0,0,7,4] [] [] t46311 = true := by
  dsimp only [t46311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82081_ok,t82082_ok,t82083_ok,t82084_ok]
  decide +kernel
def t46310 : CertTree := (.conflictDup 1 3 9 11)
theorem t46310_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,8,0,0,7,4] [] [] t46310 = true := by
  decide +kernel
def t46309 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t46309_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,0,0,7,4] [9] [] t46309 = true := by
  decide +kernel
def t46308 : CertTree := (.branch false t82077 [(2,t82078),(6,t82079),(7,t82080)])
theorem t46308_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,0,9,7,4] [] [] t46308 = true := by
  dsimp only [t46308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82077_ok,t82078_ok,t82079_ok,t82080_ok]
  decide +kernel
def t46307 : CertTree := (.branch false t82073 [(2,t82074),(6,t82075),(8,t82076)])
theorem t46307_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,9,0,7,4] [] [] t46307 = true := by
  dsimp only [t46307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82073_ok,t82074_ok,t82075_ok,t82076_ok]
  decide +kernel
def t46306 : CertTree := (.conflictDup 3 5 5 7)
theorem t46306_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,9,0,0,7,4] [] [] t46306 = true := by
  decide +kernel
def t46305 : CertTree := (.conflictDup 1 3 9 11)
theorem t46305_ok : checkTreeNode 12 85 10 [1,2,9,6,8,5,0,0,0,7,4] [] [] t46305 = true := by
  decide +kernel
def t46304 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t46304_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,0,0,7,4] [9] [] t46304 = true := by
  decide +kernel
def t46303 : CertTree := (.branch false t82069 [(2,t82070),(4,t82071),(6,t82072)])
theorem t46303_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,9,7,8,4] [] [] t46303 = true := by
  dsimp only [t46303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82069_ok,t82070_ok,t82071_ok,t82072_ok]
  decide +kernel
def t46302 : CertTree := (.branch false t82065 [(2,t82066),(4,t82067),(7,t82068)])
theorem t46302_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,9,0,7,8,4] [] [] t46302 = true := by
  dsimp only [t46302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82065_ok,t82066_ok,t82067_ok,t82068_ok]
  decide +kernel
def t46301 : CertTree := (.conflictDup 3 5 8 10)
theorem t46301_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,0,0,7,8,4] [] [] t46301 = true := by
  decide +kernel
def t46300 : CertTree := (.conflictDup 0 3 9 11)
theorem t46300_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,0,0,7,8,4] [] [] t46300 = true := by
  decide +kernel
def t46299 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t46299_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,0,7,8,4] [9] [] t46299 = true := by
  decide +kernel
def t46298 : CertTree := (.branch false t82061 [(2,t82062),(4,t82063),(6,t82064)])
theorem t46298_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,8,7,9,4] [] [] t46298 = true := by
  dsimp only [t46298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82061_ok,t82062_ok,t82063_ok,t82064_ok]
  decide +kernel
def t46297 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46297_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,9,8,7,0,4] [] [] t46297 = true := by
  decide +kernel
def t46296 : CertTree := (.conflictDup 3 5 7 9)
theorem t46296_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,0,8,7,0,4] [] [] t46296 = true := by
  decide +kernel
def t46295 : CertTree := (.conflictDup 2 4 7 9)
theorem t46295_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,0,8,7,0,4] [] [] t46295 = true := by
  decide +kernel
def t46294 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t46294_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,8,7,0,4] [9] [] t46294 = true := by
  decide +kernel
def t46293 : CertTree := (.conflictDup 5 7 9 11)
theorem t46293_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,0,7,9,4] [] [] t46293 = true := by
  decide +kernel
def t46292 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46292_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,9,7,0,4] [] [] t46292 = true := by
  decide +kernel
def t46291 : CertTree := (.branch false t82057 [(2,t82058),(7,t82059),(9,t82060)])
theorem t46291_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,8,0,7,0,4] [] [] t46291 = true := by
  dsimp only [t46291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82057_ok,t82058_ok,t82059_ok,t82060_ok]
  decide +kernel
def t46290 : CertTree := (.dual 10005 [(149,p 0xb96a4972d071683131ca40e51872883942),(544,p 0x172d4926420e21061e3148),(1386,p 0x5cb5249908388418394a),(198,p 0xb96a488420394a)] [])
theorem t46290_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,8,0,7,0,4] [] [] t46290 = true := by
  decide +kernel
def t46289 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46289_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,0,7,0,4] [9] [] t46289 = true := by
  decide +kernel
def t46288 : CertTree := (.conflictDup 4 6 9 11)
theorem t46288_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,0,7,9,4] [] [] t46288 = true := by
  decide +kernel
def t46287 : CertTree := (.branch false t82053 [(2,t82054),(6,t82055),(9,t82056)])
theorem t46287_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,9,7,0,4] [] [] t46287 = true := by
  dsimp only [t46287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82053_ok,t82054_ok,t82055_ok,t82056_ok]
  decide +kernel
def t46286 : CertTree := (.conflictDup 3 5 5 7)
theorem t46286_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,9,0,7,0,4] [] [] t46286 = true := by
  decide +kernel
def t46285 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t46285_ok : checkTreeNode 12 85 10 [1,2,9,6,8,5,0,0,7,0,4] [] [] t46285 = true := by
  decide +kernel
def t46284 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t46284_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,0,7,0,4] [9] [] t46284 = true := by
  decide +kernel
def t46283 : CertTree := (.branch false t82049 [(2,t82050),(4,t82051),(6,t82052)])
theorem t46283_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,7,9,8,4] [] [] t46283 = true := by
  dsimp only [t46283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82049_ok,t82050_ok,t82051_ok,t82052_ok]
  decide +kernel
def t46282 : CertTree := (.branch false t82045 [(2,t82046),(4,t82047),(8,t82048)])
theorem t46282_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,9,7,0,8,4] [] [] t46282 = true := by
  dsimp only [t46282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82045_ok,t82046_ok,t82047_ok,t82048_ok]
  decide +kernel
def t46281 : CertTree := (.branch false t82041 [(2,t82042),(6,t82043),(8,t82044)])
theorem t46281_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,0,7,0,8,4] [] [] t46281 = true := by
  dsimp only [t46281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82041_ok,t82042_ok,t82043_ok,t82044_ok]
  decide +kernel
def t46280 : CertTree := (.conflictDup 0 3 9 11)
theorem t46280_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,0,7,0,8,4] [] [] t46280 = true := by
  decide +kernel
def t46279 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46279_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,7,0,8,4] [9] [] t46279 = true := by
  decide +kernel
def t46278 : CertTree := (.branch false t82037 [(2,t82038),(4,t82039),(6,t82040)])
theorem t46278_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,7,8,9,4] [] [] t46278 = true := by
  dsimp only [t46278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82037_ok,t82038_ok,t82039_ok,t82040_ok]
  decide +kernel
def t46277 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46277_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,9,7,8,0,4] [] [] t46277 = true := by
  decide +kernel
def t46276 : CertTree := (.conflictDup 3 5 7 9)
theorem t46276_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,0,7,8,0,4] [] [] t46276 = true := by
  decide +kernel
def t46275 : CertTree := (.conflictDup 2 4 7 9)
theorem t46275_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,0,7,8,0,4] [] [] t46275 = true := by
  decide +kernel
def t46274 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t46274_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,7,8,0,4] [9] [] t46274 = true := by
  decide +kernel
def t46273 : CertTree := (.conflictDup 5 7 9 11)
theorem t46273_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,7,0,9,4] [] [] t46273 = true := by
  decide +kernel
def t46272 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46272_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,7,9,0,4] [] [] t46272 = true := by
  decide +kernel
def t46271 : CertTree := (.conflictDup 3 5 6 8)
theorem t46271_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,8,7,0,0,4] [] [] t46271 = true := by
  decide +kernel
def t46270 : CertTree := (.conflictDup 2 4 6 8)
theorem t46270_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,8,7,0,0,4] [] [] t46270 = true := by
  decide +kernel
def t46269 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46269_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,7,0,0,4] [9] [] t46269 = true := by
  decide +kernel
def t46268 : CertTree := (.conflictDup 4 6 9 11)
theorem t46268_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,7,0,9,4] [] [] t46268 = true := by
  decide +kernel
def t46267 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t46267_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,7,9,0,4] [] [] t46267 = true := by
  decide +kernel
def t46266 : CertTree := (.conflictDup 3 5 5 7)
theorem t46266_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,9,7,0,0,4] [] [] t46266 = true := by
  decide +kernel
def t46265 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t46265_ok : checkTreeNode 12 85 10 [1,2,9,6,8,5,0,7,0,0,4] [] [] t46265 = true := by
  decide +kernel
def t46264 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t46264_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,7,0,0,4] [9] [] t46264 = true := by
  decide +kernel
def t46263 : CertTree := (.branch false t82033 [(2,t82034),(4,t82035),(7,t82036)])
theorem t46263_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,7,0,8,9,4] [] [] t46263 = true := by
  dsimp only [t46263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82033_ok,t82034_ok,t82035_ok,t82036_ok]
  decide +kernel
def t46262 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46262_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,7,9,8,0,4] [] [] t46262 = true := by
  decide +kernel
def t46261 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t46261_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,7,0,8,0,4] [] [] t46261 = true := by
  decide +kernel
def t46260 : CertTree := (.conflictDup 0 3 5 7)
theorem t46260_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,7,0,8,0,4] [] [] t46260 = true := by
  decide +kernel
def t46259 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46259_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,7,0,8,0,4] [9] [] t46259 = true := by
  decide +kernel
def t46258 : CertTree := (.branch false t82029 [(2,t82030),(4,t82031),(8,t82032)])
theorem t46258_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,7,8,0,9,4] [] [] t46258 = true := by
  dsimp only [t46258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82029_ok,t82030_ok,t82031_ok,t82032_ok]
  decide +kernel
def t46257 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46257_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,7,8,9,0,4] [] [] t46257 = true := by
  decide +kernel
def t46256 : CertTree := (.conflictDup 3 5 6 8)
theorem t46256_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,7,8,0,0,4] [] [] t46256 = true := by
  decide +kernel
def t46255 : CertTree := (.conflictDup 2 4 6 8)
theorem t46255_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,7,8,0,0,4] [] [] t46255 = true := by
  decide +kernel
def t46254 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46254_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,7,8,0,0,4] [9] [] t46254 = true := by
  decide +kernel
def t46253 : CertTree := (.conflictDup 3 5 9 11)
theorem t46253_ok : checkTreeNode 12 85 10 [1,2,0,6,7,5,0,0,8,9,4] [] [] t46253 = true := by
  decide +kernel
def t46252 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t46252_ok : checkTreeNode 12 85 10 [1,2,0,6,7,5,0,9,8,0,4] [] [] t46252 = true := by
  decide +kernel
def t46251 : CertTree := (.dual 12 [(1,p 0xb96a4972907128309414420834618830c2)] [])
theorem t46251_ok : checkTreeNode 12 85 10 [1,2,0,6,7,5,9,0,8,0,4] [] [] t46251 = true := by
  decide +kernel
def t46250 : CertTree := (.conflictDup 0 3 4 6)
theorem t46250_ok : checkTreeNode 12 85 10 [1,2,9,6,7,5,0,0,8,0,4] [] [] t46250 = true := by
  decide +kernel
def t46249 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t46249_ok : checkTreeNode 12 85 10 [1,2,0,6,7,5,0,0,8,0,4] [9] [] t46249 = true := by
  decide +kernel
def t23540 : CertTree := (.branch false t46319 [(2,t46320),(4,t46321),(6,t46322),(7,t46323)])
theorem t23540_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,0,8,7,4] [] [] t23540 = true := by
  dsimp only [t23540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46319_ok,t46320_ok,t46321_ok,t46322_ok,t46323_ok]
  decide +kernel
def t23539 : CertTree := (.branch false t46314 [(2,t46315),(4,t46316),(6,t46317),(8,t46318)])
theorem t23539_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,8,0,7,4] [] [] t23539 = true := by
  dsimp only [t23539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46314_ok,t46315_ok,t46316_ok,t46317_ok,t46318_ok]
  decide +kernel
def t23538 : CertTree := (.branch false t46309 [(2,t46310),(4,t46311),(7,t46312),(8,t46313)])
theorem t23538_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,8,0,0,7,4] [] [] t23538 = true := by
  dsimp only [t23538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46309_ok,t46310_ok,t46311_ok,t46312_ok,t46313_ok]
  decide +kernel
def t23537 : CertTree := (.branch false t46304 [(2,t46305),(6,t46306),(7,t46307),(8,t46308)])
theorem t23537_ok : checkTreeNode 12 85 9 [1,2,0,6,8,5,0,0,0,7,4] [] [] t23537 = true := by
  dsimp only [t23537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46304_ok,t46305_ok,t46306_ok,t46307_ok,t46308_ok]
  decide +kernel
def t23536 : CertTree := (.conflictDup 0 3 9 11)
theorem t23536_ok : checkTreeNode 12 85 9 [1,2,8,6,0,5,0,0,0,7,4] [] [] t23536 = true := by
  decide +kernel
def t23535 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t23535_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,0,0,7,4] [8] [] t23535 = true := by
  decide +kernel
def t23534 : CertTree := (.branch false t46299 [(2,t46300),(4,t46301),(6,t46302),(7,t46303)])
theorem t23534_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,0,7,8,4] [] [] t23534 = true := by
  dsimp only [t23534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46299_ok,t46300_ok,t46301_ok,t46302_ok,t46303_ok]
  decide +kernel
def t23533 : CertTree := (.branch false t46294 [(2,t46295),(4,t46296),(6,t46297),(9,t46298)])
theorem t23533_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,8,7,0,4] [] [] t23533 = true := by
  dsimp only [t23533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46294_ok,t46295_ok,t46296_ok,t46297_ok,t46298_ok]
  decide +kernel
def t23532 : CertTree := (.branch false t46289 [(2,t46290),(4,t46291),(7,t46292),(9,t46293)])
theorem t23532_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,8,0,7,0,4] [] [] t23532 = true := by
  dsimp only [t23532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46289_ok,t46290_ok,t46291_ok,t46292_ok,t46293_ok]
  decide +kernel
def t23531 : CertTree := (.branch false t46284 [(2,t46285),(6,t46286),(7,t46287),(9,t46288)])
theorem t23531_ok : checkTreeNode 12 85 9 [1,2,0,6,8,5,0,0,7,0,4] [] [] t23531 = true := by
  dsimp only [t23531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46284_ok,t46285_ok,t46286_ok,t46287_ok,t46288_ok]
  decide +kernel
def t23530 : CertTree := (.dual 10001 [(909,p 0x5cb524ba641cc3c62902946),(455,p 0x2e5a924d120e61a3148),(454,p 0x2e5a924511ce61a2948),(455,p 0x5a944511ce61a2948)] [])
theorem t23530_ok : checkTreeNode 12 85 9 [1,2,8,6,0,5,0,0,7,0,4] [] [] t23530 = true := by
  decide +kernel
def t23529 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t23529_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,0,7,0,4] [8] [] t23529 = true := by
  decide +kernel
def t23528 : CertTree := (.branch false t46279 [(2,t46280),(4,t46281),(6,t46282),(8,t46283)])
theorem t23528_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,7,0,8,4] [] [] t23528 = true := by
  dsimp only [t23528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46279_ok,t46280_ok,t46281_ok,t46282_ok,t46283_ok]
  decide +kernel
def t23527 : CertTree := (.branch false t46274 [(2,t46275),(4,t46276),(6,t46277),(9,t46278)])
theorem t23527_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,7,8,0,4] [] [] t23527 = true := by
  dsimp only [t23527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46274_ok,t46275_ok,t46276_ok,t46277_ok,t46278_ok]
  decide +kernel
def t23526 : CertTree := (.branch false t46269 [(2,t46270),(4,t46271),(8,t46272),(9,t46273)])
theorem t23526_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,8,7,0,0,4] [] [] t23526 = true := by
  dsimp only [t23526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46269_ok,t46270_ok,t46271_ok,t46272_ok,t46273_ok]
  decide +kernel
def t23525 : CertTree := (.branch false t46264 [(2,t46265),(6,t46266),(8,t46267),(9,t46268)])
theorem t23525_ok : checkTreeNode 12 85 9 [1,2,0,6,8,5,0,7,0,0,4] [] [] t23525 = true := by
  dsimp only [t23525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46264_ok,t46265_ok,t46266_ok,t46267_ok,t46268_ok]
  decide +kernel
def t23524 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t23524_ok : checkTreeNode 12 85 9 [1,2,8,6,0,5,0,7,0,0,4] [] [] t23524 = true := by
  decide +kernel
def t23523 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t23523_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,7,0,0,4] [8] [] t23523 = true := by
  decide +kernel
def t23522 : CertTree := (.conflictDup 5 7 9 11)
theorem t23522_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,7,0,0,8,4] [] [] t23522 = true := by
  decide +kernel
def t23521 : CertTree := (.branch false t46259 [(2,t46260),(4,t46261),(7,t46262),(9,t46263)])
theorem t23521_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,7,0,8,0,4] [] [] t23521 = true := by
  dsimp only [t23521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46259_ok,t46260_ok,t46261_ok,t46262_ok,t46263_ok]
  decide +kernel
def t23520 : CertTree := (.branch false t46254 [(2,t46255),(4,t46256),(8,t46257),(9,t46258)])
theorem t23520_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,7,8,0,0,4] [] [] t23520 = true := by
  dsimp only [t23520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46254_ok,t46255_ok,t46256_ok,t46257_ok,t46258_ok]
  decide +kernel
def t23519 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23519_ok : checkTreeNode 12 85 9 [1,2,0,6,8,5,7,0,0,0,4] [] [] t23519 = true := by
  decide +kernel
def t23518 : CertTree := (.dual 10001 [(909,p 0x5d75c941c420c3c62902946),(455,p 0x2eba6420e21061a3148),(454,p 0x175d121071a2948),(455,p 0x174d121071a2948)] [])
theorem t23518_ok : checkTreeNode 12 85 9 [1,2,8,6,0,5,7,0,0,0,4] [] [] t23518 = true := by
  decide +kernel
def t23517 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t23517_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,7,0,0,0,4] [8] [] t23517 = true := by
  decide +kernel
def t23516 : CertTree := (.conflictDup 4 6 9 11)
theorem t23516_ok : checkTreeNode 12 85 9 [1,2,0,6,7,5,0,0,0,8,4] [] [] t23516 = true := by
  decide +kernel
def t23515 : CertTree := (.branch false t46249 [(2,t46250),(6,t46251),(7,t46252),(9,t46253)])
theorem t23515_ok : checkTreeNode 12 85 9 [1,2,0,6,7,5,0,0,8,0,4] [] [] t23515 = true := by
  dsimp only [t23515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46249_ok,t46250_ok,t46251_ok,t46252_ok,t46253_ok]
  decide +kernel
def t23514 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t23514_ok : checkTreeNode 12 85 9 [1,2,0,6,7,5,0,8,0,0,4] [] [] t23514 = true := by
  decide +kernel
def t23513 : CertTree := (.conflictDup 3 5 5 7)
theorem t23513_ok : checkTreeNode 12 85 9 [1,2,0,6,7,5,8,0,0,0,4] [] [] t23513 = true := by
  decide +kernel
def t23512 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c8),(1,p 0x175d74c839839ca),(2,p 0x175d744839839ca),(3,p 0xbae8a239cc),(1,p 0x2d4a2239ce)] [])
theorem t23512_ok : checkTreeNode 12 85 9 [1,2,8,6,7,5,0,0,0,0,4] [] [] t23512 = true := by
  decide +kernel
def t23511 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t23511_ok : checkTreeNode 12 85 9 [1,2,0,6,7,5,0,0,0,0,4] [8] [] t23511 = true := by
  decide +kernel
def t11301 : CertTree := (.branch false t23535 [(2,t23536),(4,t23537),(6,t23538),(7,t23539),(8,t23540)])
theorem t11301_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,0,0,0,7,4] [] [] t11301 = true := by
  dsimp only [t11301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23535_ok,t23536_ok,t23537_ok,t23538_ok,t23539_ok,t23540_ok]
  decide +kernel
def t11300 : CertTree := (.branch false t23529 [(2,t23530),(4,t23531),(6,t23532),(7,t23533),(9,t23534)])
theorem t11300_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,0,0,7,0,4] [] [] t11300 = true := by
  dsimp only [t11300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23529_ok,t23530_ok,t23531_ok,t23532_ok,t23533_ok,t23534_ok]
  decide +kernel
def t11299 : CertTree := (.branch false t23523 [(2,t23524),(4,t23525),(6,t23526),(8,t23527),(9,t23528)])
theorem t11299_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,0,7,0,0,4] [] [] t11299 = true := by
  dsimp only [t11299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23523_ok,t23524_ok,t23525_ok,t23526_ok,t23527_ok,t23528_ok]
  decide +kernel
def t11298 : CertTree := (.branch false t23517 [(2,t23518),(4,t23519),(7,t23520),(8,t23521),(9,t23522)])
theorem t11298_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,7,0,0,0,4] [] [] t11298 = true := by
  dsimp only [t11298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23517_ok,t23518_ok,t23519_ok,t23520_ok,t23521_ok,t23522_ok]
  decide +kernel
def t11297 : CertTree := (.branch false t23511 [(2,t23512),(6,t23513),(7,t23514),(8,t23515),(9,t23516)])
theorem t11297_ok : checkTreeNode 12 85 8 [1,2,0,6,7,5,0,0,0,0,4] [] [] t11297 = true := by
  dsimp only [t11297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23511_ok,t23512_ok,t23513_ok,t23514_ok,t23515_ok,t23516_ok]
  decide +kernel
def t11296 : CertTree := (.dual 10000 [(64,p 0x2ebae990730f18a40c51852882942),(1019,p 0xbaeba641cc3c62902946),(63,p 0xbae9a641cc3c62902946),(128,p 0x5d74d120e61e2948),(382,p 0x5d74511ce61a2948),(382,p 0x5d344739c314a),(64,p 0x55344739c314a),(382,p 0x529444739c294a)] [])
theorem t11296_ok : checkTreeNode 12 85 8 [1,2,7,6,0,5,0,0,0,0,4] [] [] t11296 = true := by
  decide +kernel
def t11295 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t11295_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,0,0,0,0,4] [7] [] t11295 = true := by
  decide +kernel
def t4566 : CertTree := (.branch false t11295 [(2,t11296),(4,t11297),(6,t11298),(7,t11299),(8,t11300),(9,t11301)])
theorem t4566_ok : checkTreeNode 12 85 7 [1,2,0,6,0,5,0,0,0,0,4] [] [] t4566 = true := by
  dsimp only [t4566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11295_ok,t11296_ok,t11297_ok,t11298_ok,t11299_ok,t11300_ok,t11301_ok]
  decide +kernel
end Pure12L85
