import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210919 : CertTree := (.conflictDup 0 4 7 10)
theorem t210919_ok : checkTreeNode 12 85 17 [2,4,16,7,12,1,10,15,9,5,3] [] [] t210919 = true := by
  decide +kernel
def t210918 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210918_ok : checkTreeNode 12 85 17 [2,4,0,7,12,1,10,15,9,5,3] [16] [] t210918 = true := by
  decide +kernel
def t210192 : CertTree := (.conflictDup 0 3 8 10)
theorem t210192_ok : checkTreeNode 12 85 16 [2,4,14,13,11,1,9,7,15,5,3] [] [] t210192 = true := by
  decide +kernel
def t210191 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210191_ok : checkTreeNode 12 85 16 [2,4,14,13,11,1,9,7,0,5,3] [15] [] t210191 = true := by
  decide +kernel
def t210190 : CertTree := (.branch false t210918 [(2,t210919)])
theorem t210190_ok : checkTreeNode 12 85 16 [2,4,0,7,12,1,10,15,9,5,3] [] [] t210190 = true := by
  dsimp only [t210190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210918_ok,t210919_ok]
  decide +kernel
def t210189 : CertTree := (.conflictDup 1 3 3 5)
theorem t210189_ok : checkTreeNode 12 85 16 [2,4,15,7,12,1,10,0,9,5,3] [] [] t210189 = true := by
  decide +kernel
def t210188 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210188_ok : checkTreeNode 12 85 16 [2,4,0,7,12,1,10,0,9,5,3] [15] [] t210188 = true := by
  decide +kernel
def t210187 : CertTree := (.conflictDup 2 4 8 11)
theorem t210187_ok : checkTreeNode 12 85 16 [2,4,15,7,9,1,11,13,14,5,3] [] [] t210187 = true := by
  decide +kernel
def t210186 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210186_ok : checkTreeNode 12 85 16 [2,4,0,7,9,1,11,13,14,5,3] [15] [] t210186 = true := by
  decide +kernel
def t208107 : CertTree := (.conflictDup 4 6 8 11)
theorem t208107_ok : checkTreeNode 12 85 15 [2,4,0,9,14,1,10,13,7,5,3] [] [] t208107 = true := by
  decide +kernel
def t208106 : CertTree := (.conflictDup 0 3 7 9)
theorem t208106_ok : checkTreeNode 12 85 15 [2,4,14,9,0,1,10,13,7,5,3] [] [] t208106 = true := by
  decide +kernel
def t208105 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208105_ok : checkTreeNode 12 85 15 [2,4,0,9,0,1,10,13,7,5,3] [14] [] t208105 = true := by
  decide +kernel
def t208104 : CertTree := (.conflictDup 4 7 7 9)
theorem t208104_ok : checkTreeNode 12 85 15 [2,4,0,13,11,1,9,7,14,5,3] [] [] t208104 = true := by
  decide +kernel
def t208103 : CertTree := (.branch false t210191 [(8,t210192)])
theorem t208103_ok : checkTreeNode 12 85 15 [2,4,14,13,11,1,9,7,0,5,3] [] [] t208103 = true := by
  dsimp only [t208103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210191_ok,t210192_ok]
  decide +kernel
def t208102 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208102_ok : checkTreeNode 12 85 15 [2,4,0,13,11,1,9,7,0,5,3] [14] [] t208102 = true := by
  decide +kernel
def t208101 : CertTree := (.conflictDup 4 7 8 11)
theorem t208101_ok : checkTreeNode 12 85 15 [2,4,0,11,12,1,9,7,14,5,3] [] [] t208101 = true := by
  decide +kernel
def t208100 : CertTree := (.conflictDup 1 4 4 8)
theorem t208100_ok : checkTreeNode 12 85 15 [2,4,14,11,12,1,9,7,0,5,3] [] [] t208100 = true := by
  decide +kernel
def t208099 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208099_ok : checkTreeNode 12 85 15 [2,4,0,11,12,1,9,7,0,5,3] [14] [] t208099 = true := by
  decide +kernel
def t208098 : CertTree := (.conflictDup 3 5 8 11)
theorem t208098_ok : checkTreeNode 12 85 15 [2,4,0,13,9,1,11,7,14,5,3] [] [] t208098 = true := by
  decide +kernel
def t208097 : CertTree := (.conflictDup 1 3 6 8)
theorem t208097_ok : checkTreeNode 12 85 15 [2,4,14,13,9,1,11,7,0,5,3] [] [] t208097 = true := by
  decide +kernel
def t208096 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208096_ok : checkTreeNode 12 85 15 [2,4,0,13,9,1,11,7,0,5,3] [14] [] t208096 = true := by
  decide +kernel
def t208095 : CertTree := (.conflictDup 4 7 8 11)
theorem t208095_ok : checkTreeNode 12 85 15 [2,4,11,0,9,1,12,7,14,5,3] [] [] t208095 = true := by
  decide +kernel
def t208094 : CertTree := (.conflictDup 1 4 4 8)
theorem t208094_ok : checkTreeNode 12 85 15 [2,4,11,14,9,1,12,7,0,5,3] [] [] t208094 = true := by
  decide +kernel
def t208093 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208093_ok : checkTreeNode 12 85 15 [2,4,11,0,9,1,12,7,0,5,3] [14] [] t208093 = true := by
  decide +kernel
def t208092 : CertTree := (.conflictDup 3 6 8 11)
theorem t208092_ok : checkTreeNode 12 85 15 [2,4,0,9,12,1,10,7,14,5,3] [] [] t208092 = true := by
  decide +kernel
def t208091 : CertTree := (.conflictDup 1 3 5 8)
theorem t208091_ok : checkTreeNode 12 85 15 [2,4,14,9,12,1,10,7,0,5,3] [] [] t208091 = true := by
  decide +kernel
def t208090 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208090_ok : checkTreeNode 12 85 15 [2,4,0,9,12,1,10,7,0,5,3] [14] [] t208090 = true := by
  decide +kernel
def t208089 : CertTree := (.conflictDup 0 3 5 7)
theorem t208089_ok : checkTreeNode 12 85 15 [2,4,9,0,10,1,14,7,12,5,3] [] [] t208089 = true := by
  decide +kernel
def t208088 : CertTree := (.conflictDup 1 4 7 11)
theorem t208088_ok : checkTreeNode 12 85 15 [2,4,9,14,10,1,0,7,12,5,3] [] [] t208088 = true := by
  decide +kernel
def t208087 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208087_ok : checkTreeNode 12 85 15 [2,4,9,0,10,1,0,7,12,5,3] [14] [] t208087 = true := by
  decide +kernel
def t208086 : CertTree := (.conflictDup 3 5 8 11)
theorem t208086_ok : checkTreeNode 12 85 15 [2,4,9,12,10,1,0,7,14,5,3] [] [] t208086 = true := by
  decide +kernel
def t208085 : CertTree := (.conflictDup 2 4 6 8)
theorem t208085_ok : checkTreeNode 12 85 15 [2,4,9,12,10,1,14,7,0,5,3] [] [] t208085 = true := by
  decide +kernel
def t208084 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t208084_ok : checkTreeNode 12 85 15 [2,4,9,12,10,1,0,7,0,5,3] [14] [] t208084 = true := by
  decide +kernel
def t208083 : CertTree := (.conflictDup 3 6 8 11)
theorem t208083_ok : checkTreeNode 12 85 15 [2,4,9,10,11,1,0,7,14,5,3] [] [] t208083 = true := by
  decide +kernel
def t208082 : CertTree := (.conflictDup 3 5 6 8)
theorem t208082_ok : checkTreeNode 12 85 15 [2,4,9,10,11,1,14,7,0,5,3] [] [] t208082 = true := by
  decide +kernel
def t208081 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t208081_ok : checkTreeNode 12 85 15 [2,4,9,10,11,1,0,7,0,5,3] [14] [] t208081 = true := by
  decide +kernel
def t208080 : CertTree := (.branch false t210188 [(2,t210189),(7,t210190)])
theorem t208080_ok : checkTreeNode 12 85 15 [2,4,0,7,12,1,10,0,9,5,3] [] [] t208080 = true := by
  dsimp only [t208080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210188_ok,t210189_ok,t210190_ok]
  decide +kernel
def t208079 : CertTree := (.conflictDup 5 8 8 11)
theorem t208079_ok : checkTreeNode 12 85 15 [2,4,0,7,10,1,12,9,14,5,3] [] [] t208079 = true := by
  decide +kernel
def t208078 : CertTree := (.conflictDup 2 4 6 8)
theorem t208078_ok : checkTreeNode 12 85 15 [2,4,14,7,10,1,12,9,0,5,3] [] [] t208078 = true := by
  decide +kernel
def t208077 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208077_ok : checkTreeNode 12 85 15 [2,4,0,7,10,1,12,9,0,5,3] [14] [] t208077 = true := by
  decide +kernel
def t208076 : CertTree := (.conflictDup 6 8 8 11)
theorem t208076_ok : checkTreeNode 12 85 15 [2,4,0,7,11,1,9,13,14,5,3] [] [] t208076 = true := by
  decide +kernel
def t208075 : CertTree := (.conflictDup 2 4 4 7)
theorem t208075_ok : checkTreeNode 12 85 15 [2,4,14,7,11,1,9,13,0,5,3] [] [] t208075 = true := by
  decide +kernel
def t208074 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208074_ok : checkTreeNode 12 85 15 [2,4,0,7,11,1,9,13,0,5,3] [14] [] t208074 = true := by
  decide +kernel
def t208073 : CertTree := (.conflictDup 4 7 8 11)
theorem t208073_ok : checkTreeNode 12 85 15 [2,4,0,7,9,1,12,11,14,5,3] [] [] t208073 = true := by
  decide +kernel
def t208072 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208072_ok : checkTreeNode 12 85 15 [2,4,14,7,9,1,12,11,0,5,3] [] [] t208072 = true := by
  decide +kernel
def t208071 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208071_ok : checkTreeNode 12 85 15 [2,4,0,7,9,1,12,11,0,5,3] [14] [] t208071 = true := by
  decide +kernel
def t208070 : CertTree := (.branch false t210186 [(2,t210187)])
theorem t208070_ok : checkTreeNode 12 85 15 [2,4,0,7,9,1,11,13,14,5,3] [] [] t208070 = true := by
  dsimp only [t208070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210186_ok,t210187_ok]
  decide +kernel
def t208069 : CertTree := (.conflictDup 1 4 5 8)
theorem t208069_ok : checkTreeNode 12 85 15 [2,4,14,7,9,1,11,13,0,5,3] [] [] t208069 = true := by
  decide +kernel
def t208068 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208068_ok : checkTreeNode 12 85 15 [2,4,0,7,9,1,11,13,0,5,3] [14] [] t208068 = true := by
  decide +kernel
def t201554 : CertTree := (.branch false t208105 [(2,t208106),(4,t208107)])
theorem t201554_ok : checkTreeNode 12 85 14 [2,4,0,9,0,1,10,13,7,5,3] [] [] t201554 = true := by
  dsimp only [t201554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208105_ok,t208106_ok,t208107_ok]
  decide +kernel
def t201553 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t201553_ok : checkTreeNode 12 85 14 [2,4,0,9,13,1,10,0,7,5,3] [] [] t201553 = true := by
  decide +kernel
def t201552 : CertTree := (.dual 2 [(1,p 0x8420314a)] [])
theorem t201552_ok : checkTreeNode 12 85 14 [2,4,13,9,0,1,10,0,7,5,3] [] [] t201552 = true := by
  decide +kernel
def t201551 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t201551_ok : checkTreeNode 12 85 14 [2,4,0,9,0,1,10,0,7,5,3] [13] [] t201551 = true := by
  decide +kernel
def t201550 : CertTree := (.conflictDup 4 7 8 11)
theorem t201550_ok : checkTreeNode 12 85 14 [2,4,0,0,11,1,9,7,13,5,3] [] [] t201550 = true := by
  decide +kernel
def t201549 : CertTree := (.branch false t208102 [(2,t208103),(8,t208104)])
theorem t201549_ok : checkTreeNode 12 85 14 [2,4,0,13,11,1,9,7,0,5,3] [] [] t201549 = true := by
  dsimp only [t201549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208102_ok,t208103_ok,t208104_ok]
  decide +kernel
def t201548 : CertTree := (.conflictDup 1 3 5 8)
theorem t201548_ok : checkTreeNode 12 85 14 [2,4,13,0,11,1,9,7,0,5,3] [] [] t201548 = true := by
  decide +kernel
def t201547 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t201547_ok : checkTreeNode 12 85 14 [2,4,0,0,11,1,9,7,0,5,3] [13] [] t201547 = true := by
  decide +kernel
def t201546 : CertTree := (.branch false t208099 [(2,t208100),(8,t208101)])
theorem t201546_ok : checkTreeNode 12 85 14 [2,4,0,11,12,1,9,7,0,5,3] [] [] t201546 = true := by
  dsimp only [t201546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208099_ok,t208100_ok,t208101_ok]
  decide +kernel
def t201545 : CertTree := (.conflictDup 4 7 7 10)
theorem t201545_ok : checkTreeNode 12 85 14 [2,4,0,12,9,1,13,7,11,5,3] [] [] t201545 = true := by
  decide +kernel
def t201544 : CertTree := (.conflictDup 0 3 8 11)
theorem t201544_ok : checkTreeNode 12 85 14 [2,4,13,12,9,1,0,7,11,5,3] [] [] t201544 = true := by
  decide +kernel
def t201543 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201543_ok : checkTreeNode 12 85 14 [2,4,0,12,9,1,0,7,11,5,3] [13] [] t201543 = true := by
  decide +kernel
def t201542 : CertTree := (.conflictDup 4 7 8 11)
theorem t201542_ok : checkTreeNode 12 85 14 [2,4,0,0,9,1,11,7,13,5,3] [] [] t201542 = true := by
  decide +kernel
def t201541 : CertTree := (.branch false t208096 [(2,t208097),(8,t208098)])
theorem t201541_ok : checkTreeNode 12 85 14 [2,4,0,13,9,1,11,7,0,5,3] [] [] t201541 = true := by
  dsimp only [t201541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208096_ok,t208097_ok,t208098_ok]
  decide +kernel
def t201540 : CertTree := (.conflictDup 0 3 5 8)
theorem t201540_ok : checkTreeNode 12 85 14 [2,4,13,0,9,1,11,7,0,5,3] [] [] t201540 = true := by
  decide +kernel
def t201539 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t201539_ok : checkTreeNode 12 85 14 [2,4,0,0,9,1,11,7,0,5,3] [13] [] t201539 = true := by
  decide +kernel
def t201538 : CertTree := (.conflictDup 3 6 8 11)
theorem t201538_ok : checkTreeNode 12 85 14 [2,4,12,11,9,1,0,7,13,5,3] [] [] t201538 = true := by
  decide +kernel
def t201537 : CertTree := (.conflictDup 3 5 6 8)
theorem t201537_ok : checkTreeNode 12 85 14 [2,4,12,11,9,1,13,7,0,5,3] [] [] t201537 = true := by
  decide +kernel
def t201536 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201536_ok : checkTreeNode 12 85 14 [2,4,12,11,9,1,0,7,0,5,3] [13] [] t201536 = true := by
  decide +kernel
def t201535 : CertTree := (.branch false t208093 [(3,t208094),(8,t208095)])
theorem t201535_ok : checkTreeNode 12 85 14 [2,4,11,0,9,1,12,7,0,5,3] [] [] t201535 = true := by
  dsimp only [t201535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208093_ok,t208094_ok,t208095_ok]
  decide +kernel
def t201534 : CertTree := (.conflictDup 3 5 8 11)
theorem t201534_ok : checkTreeNode 12 85 14 [2,4,11,12,9,1,0,7,13,5,3] [] [] t201534 = true := by
  decide +kernel
def t201533 : CertTree := (.conflictDup 3 5 5 8)
theorem t201533_ok : checkTreeNode 12 85 14 [2,4,11,12,9,1,13,7,0,5,3] [] [] t201533 = true := by
  decide +kernel
def t201532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201532_ok : checkTreeNode 12 85 14 [2,4,11,12,9,1,0,7,0,5,3] [13] [] t201532 = true := by
  decide +kernel
def t201531 : CertTree := (.conflictDup 4 7 7 11)
theorem t201531_ok : checkTreeNode 12 85 14 [2,4,0,9,11,1,13,7,10,5,3] [] [] t201531 = true := by
  decide +kernel
def t201530 : CertTree := (.conflictDup 2 4 7 10)
theorem t201530_ok : checkTreeNode 12 85 14 [2,4,13,9,11,1,0,7,10,5,3] [] [] t201530 = true := by
  decide +kernel
def t201529 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201529_ok : checkTreeNode 12 85 14 [2,4,0,9,11,1,0,7,10,5,3] [13] [] t201529 = true := by
  decide +kernel
def t201528 : CertTree := (.branch false t208090 [(2,t208091),(8,t208092)])
theorem t201528_ok : checkTreeNode 12 85 14 [2,4,0,9,12,1,10,7,0,5,3] [] [] t201528 = true := by
  dsimp only [t201528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208090_ok,t208091_ok,t208092_ok]
  decide +kernel
def t201527 : CertTree := (.conflictDup 2 4 8 11)
theorem t201527_ok : checkTreeNode 12 85 14 [2,4,12,9,10,1,0,7,13,5,3] [] [] t201527 = true := by
  decide +kernel
def t201526 : CertTree := (.conflictDup 3 6 6 8)
theorem t201526_ok : checkTreeNode 12 85 14 [2,4,12,9,10,1,13,7,0,5,3] [] [] t201526 = true := by
  decide +kernel
def t201525 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201525_ok : checkTreeNode 12 85 14 [2,4,12,9,10,1,0,7,0,5,3] [13] [] t201525 = true := by
  decide +kernel
def t201524 : CertTree := (.conflictDup 3 6 8 11)
theorem t201524_ok : checkTreeNode 12 85 14 [2,4,10,9,11,1,0,7,13,5,3] [] [] t201524 = true := by
  decide +kernel
def t201523 : CertTree := (.conflictDup 3 5 6 8)
theorem t201523_ok : checkTreeNode 12 85 14 [2,4,10,9,11,1,13,7,0,5,3] [] [] t201523 = true := by
  decide +kernel
def t201522 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201522_ok : checkTreeNode 12 85 14 [2,4,10,9,11,1,0,7,0,5,3] [13] [] t201522 = true := by
  decide +kernel
def t201521 : CertTree := (.branch false t208087 [(3,t208088),(6,t208089)])
theorem t201521_ok : checkTreeNode 12 85 14 [2,4,9,0,10,1,0,7,12,5,3] [] [] t201521 = true := by
  dsimp only [t201521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208087_ok,t208088_ok,t208089_ok]
  decide +kernel
def t201520 : CertTree := (.branch false t208084 [(6,t208085),(8,t208086)])
theorem t201520_ok : checkTreeNode 12 85 14 [2,4,9,12,10,1,0,7,0,5,3] [] [] t201520 = true := by
  dsimp only [t201520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208084_ok,t208085_ok,t208086_ok]
  decide +kernel
def t201519 : CertTree := (.branch false t208081 [(6,t208082),(8,t208083)])
theorem t201519_ok : checkTreeNode 12 85 14 [2,4,9,10,11,1,0,7,0,5,3] [] [] t201519 = true := by
  dsimp only [t201519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208081_ok,t208082_ok,t208083_ok]
  decide +kernel
def t201518 : CertTree := (.conflictDup 4 6 8 10)
theorem t201518_ok : checkTreeNode 12 85 14 [2,4,0,7,13,1,11,10,9,5,3] [] [] t201518 = true := by
  decide +kernel
def t201517 : CertTree := (.conflictDup 1 3 8 11)
theorem t201517_ok : checkTreeNode 12 85 14 [2,4,13,7,0,1,11,10,9,5,3] [] [] t201517 = true := by
  decide +kernel
def t201516 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201516_ok : checkTreeNode 12 85 14 [2,4,0,7,0,1,11,10,9,5,3] [13] [] t201516 = true := by
  decide +kernel
def t201515 : CertTree := (.conflictDup 4 6 8 10)
theorem t201515_ok : checkTreeNode 12 85 14 [2,4,0,7,13,1,10,12,9,5,3] [] [] t201515 = true := by
  decide +kernel
def t201514 : CertTree := (.conflictDup 1 3 8 11)
theorem t201514_ok : checkTreeNode 12 85 14 [2,4,13,7,0,1,10,12,9,5,3] [] [] t201514 = true := by
  decide +kernel
def t201513 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201513_ok : checkTreeNode 12 85 14 [2,4,0,7,0,1,10,12,9,5,3] [13] [] t201513 = true := by
  decide +kernel
def t201512 : CertTree := (.advance 8 10 t208080)
theorem t201512_ok : checkTreeNode 12 85 14 [2,4,0,7,12,1,10,0,9,5,3] [] [] t201512 = true := by
  dsimp only [t201512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208080_ok]
  decide +kernel
def t201511 : CertTree := (.conflictDup 1 4 6 8)
theorem t201511_ok : checkTreeNode 12 85 14 [2,4,12,7,0,1,10,13,9,5,3] [] [] t201511 = true := by
  decide +kernel
def t201510 : CertTree := (.conflictDup 4 6 8 10)
theorem t201510_ok : checkTreeNode 12 85 14 [2,4,12,7,13,1,10,0,9,5,3] [] [] t201510 = true := by
  decide +kernel
def t201509 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t201509_ok : checkTreeNode 12 85 14 [2,4,12,7,0,1,10,0,9,5,3] [13] [] t201509 = true := by
  decide +kernel
def t201508 : CertTree := (.conflictDup 3 5 6 8)
theorem t201508_ok : checkTreeNode 12 85 14 [2,4,0,7,13,1,11,9,10,5,3] [] [] t201508 = true := by
  decide +kernel
def t201507 : CertTree := (.conflictDup 1 4 7 10)
theorem t201507_ok : checkTreeNode 12 85 14 [2,4,13,7,0,1,11,9,10,5,3] [] [] t201507 = true := by
  decide +kernel
def t201506 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201506_ok : checkTreeNode 12 85 14 [2,4,0,7,0,1,11,9,10,5,3] [13] [] t201506 = true := by
  decide +kernel
def t201505 : CertTree := (.branch false t208077 [(2,t208078),(8,t208079)])
theorem t201505_ok : checkTreeNode 12 85 14 [2,4,0,7,10,1,12,9,0,5,3] [] [] t201505 = true := by
  dsimp only [t201505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208077_ok,t208078_ok,t208079_ok]
  decide +kernel
def t201504 : CertTree := (.conflictDup 4 7 7 9)
theorem t201504_ok : checkTreeNode 12 85 14 [2,4,0,7,13,1,9,12,11,5,3] [] [] t201504 = true := by
  decide +kernel
def t201503 : CertTree := (.conflictDup 0 3 8 11)
theorem t201503_ok : checkTreeNode 12 85 14 [2,4,13,7,0,1,9,12,11,5,3] [] [] t201503 = true := by
  decide +kernel
def t201502 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201502_ok : checkTreeNode 12 85 14 [2,4,0,7,0,1,9,12,11,5,3] [13] [] t201502 = true := by
  decide +kernel
def t201501 : CertTree := (.conflictDup 5 8 8 11)
theorem t201501_ok : checkTreeNode 12 85 14 [2,4,12,7,0,1,9,11,13,5,3] [] [] t201501 = true := by
  decide +kernel
def t201500 : CertTree := (.conflictDup 3 5 6 8)
theorem t201500_ok : checkTreeNode 12 85 14 [2,4,12,7,13,1,9,11,0,5,3] [] [] t201500 = true := by
  decide +kernel
def t201499 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t201499_ok : checkTreeNode 12 85 14 [2,4,12,7,0,1,9,11,0,5,3] [13] [] t201499 = true := by
  decide +kernel
def t201498 : CertTree := (.conflictDup 4 7 8 11)
theorem t201498_ok : checkTreeNode 12 85 14 [2,4,0,7,11,1,9,0,13,5,3] [] [] t201498 = true := by
  decide +kernel
def t201497 : CertTree := (.branch false t208074 [(2,t208075),(8,t208076)])
theorem t201497_ok : checkTreeNode 12 85 14 [2,4,0,7,11,1,9,13,0,5,3] [] [] t201497 = true := by
  dsimp only [t201497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208074_ok,t208075_ok,t208076_ok]
  decide +kernel
def t201496 : CertTree := (.conflictDup 0 3 3 6)
theorem t201496_ok : checkTreeNode 12 85 14 [2,4,13,7,11,1,9,0,0,5,3] [] [] t201496 = true := by
  decide +kernel
def t201495 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t201495_ok : checkTreeNode 12 85 14 [2,4,0,7,11,1,9,0,0,5,3] [13] [] t201495 = true := by
  decide +kernel
def t201494 : CertTree := (.branch false t208071 [(2,t208072),(8,t208073)])
theorem t201494_ok : checkTreeNode 12 85 14 [2,4,0,7,9,1,12,11,0,5,3] [] [] t201494 = true := by
  dsimp only [t201494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208071_ok,t208072_ok,t208073_ok]
  decide +kernel
def t201493 : CertTree := (.conflictDup 4 7 8 11)
theorem t201493_ok : checkTreeNode 12 85 14 [2,4,0,7,9,1,11,0,13,5,3] [] [] t201493 = true := by
  decide +kernel
def t201492 : CertTree := (.branch false t208068 [(2,t208069),(8,t208070)])
theorem t201492_ok : checkTreeNode 12 85 14 [2,4,0,7,9,1,11,13,0,5,3] [] [] t201492 = true := by
  dsimp only [t201492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208068_ok,t208069_ok,t208070_ok]
  decide +kernel
def t201491 : CertTree := (.conflictDup 1 3 3 6)
theorem t201491_ok : checkTreeNode 12 85 14 [2,4,13,7,9,1,11,0,0,5,3] [] [] t201491 = true := by
  decide +kernel
def t201490 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t201490_ok : checkTreeNode 12 85 14 [2,4,0,7,9,1,11,0,0,5,3] [13] [] t201490 = true := by
  decide +kernel
def t186377 : CertTree := (.branch false t201551 [(2,t201552),(4,t201553),(7,t201554)])
theorem t186377_ok : checkTreeNode 12 85 13 [2,4,0,9,0,1,10,0,7,5,3] [] [] t186377 = true := by
  dsimp only [t186377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201551_ok,t201552_ok,t201553_ok,t201554_ok]
  decide +kernel
def t186376 : CertTree := (.branch false t201547 [(2,t201548),(3,t201549),(8,t201550)])
theorem t186376_ok : checkTreeNode 12 85 13 [2,4,0,0,11,1,9,7,0,5,3] [] [] t186376 = true := by
  dsimp only [t186376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201547_ok,t201548_ok,t201549_ok,t201550_ok]
  decide +kernel
def t186375 : CertTree := (.conflictDup 5 8 8 10)
theorem t186375_ok : checkTreeNode 12 85 13 [2,4,0,11,0,1,9,7,12,5,3] [] [] t186375 = true := by
  decide +kernel
def t186374 : CertTree := (.advance 4 6 t201546)
theorem t186374_ok : checkTreeNode 12 85 13 [2,4,0,11,12,1,9,7,0,5,3] [] [] t186374 = true := by
  dsimp only [t186374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201546_ok]
  decide +kernel
def t186373 : CertTree := (.conflictDup 1 3 6 8)
theorem t186373_ok : checkTreeNode 12 85 13 [2,4,12,11,0,1,9,7,0,5,3] [] [] t186373 = true := by
  decide +kernel
def t186372 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186372_ok : checkTreeNode 12 85 13 [2,4,0,11,0,1,9,7,0,5,3] [12] [] t186372 = true := by
  decide +kernel
def t186371 : CertTree := (.conflictDup 6 8 8 11)
theorem t186371_ok : checkTreeNode 12 85 13 [2,4,0,0,9,1,12,7,11,5,3] [] [] t186371 = true := by
  decide +kernel
def t186370 : CertTree := (.branch false t201543 [(2,t201544),(6,t201545)])
theorem t186370_ok : checkTreeNode 12 85 13 [2,4,0,12,9,1,0,7,11,5,3] [] [] t186370 = true := by
  dsimp only [t186370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201543_ok,t201544_ok,t201545_ok]
  decide +kernel
def t186369 : CertTree := (.conflictDup 1 3 8 10)
theorem t186369_ok : checkTreeNode 12 85 13 [2,4,12,0,9,1,0,7,11,5,3] [] [] t186369 = true := by
  decide +kernel
def t186368 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186368_ok : checkTreeNode 12 85 13 [2,4,0,0,9,1,0,7,11,5,3] [12] [] t186368 = true := by
  decide +kernel
def t186367 : CertTree := (.branch false t201539 [(2,t201540),(3,t201541),(8,t201542)])
theorem t186367_ok : checkTreeNode 12 85 13 [2,4,0,0,9,1,11,7,0,5,3] [] [] t186367 = true := by
  dsimp only [t186367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201539_ok,t201540_ok,t201541_ok,t201542_ok]
  decide +kernel
def t186366 : CertTree := (.conflictDup 3 5 8 11)
theorem t186366_ok : checkTreeNode 12 85 13 [2,4,0,11,9,1,0,7,12,5,3] [] [] t186366 = true := by
  decide +kernel
def t186365 : CertTree := (.conflictDup 3 5 5 8)
theorem t186365_ok : checkTreeNode 12 85 13 [2,4,0,11,9,1,12,7,0,5,3] [] [] t186365 = true := by
  decide +kernel
def t186364 : CertTree := (.branch false t201536 [(6,t201537),(8,t201538)])
theorem t186364_ok : checkTreeNode 12 85 13 [2,4,12,11,9,1,0,7,0,5,3] [] [] t186364 = true := by
  dsimp only [t186364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201536_ok,t201537_ok,t201538_ok]
  decide +kernel
def t186363 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186363_ok : checkTreeNode 12 85 13 [2,4,0,11,9,1,0,7,0,5,3] [12] [] t186363 = true := by
  decide +kernel
def t186362 : CertTree := (.conflictDup 0 3 8 10)
theorem t186362_ok : checkTreeNode 12 85 13 [2,4,11,0,9,1,0,7,12,5,3] [] [] t186362 = true := by
  decide +kernel
def t186361 : CertTree := (.advance 5 7 t201535)
theorem t186361_ok : checkTreeNode 12 85 13 [2,4,11,0,9,1,12,7,0,5,3] [] [] t186361 = true := by
  dsimp only [t186361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201535_ok]
  decide +kernel
def t186360 : CertTree := (.branch false t201532 [(6,t201533),(8,t201534)])
theorem t186360_ok : checkTreeNode 12 85 13 [2,4,11,12,9,1,0,7,0,5,3] [] [] t186360 = true := by
  dsimp only [t186360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201532_ok,t201533_ok,t201534_ok]
  decide +kernel
def t186359 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186359_ok : checkTreeNode 12 85 13 [2,4,11,0,9,1,0,7,0,5,3] [12] [] t186359 = true := by
  decide +kernel
def t186358 : CertTree := (.branch false t201529 [(2,t201530),(6,t201531)])
theorem t186358_ok : checkTreeNode 12 85 13 [2,4,0,9,11,1,0,7,10,5,3] [] [] t186358 = true := by
  dsimp only [t186358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201529_ok,t201530_ok,t201531_ok]
  decide +kernel
def t186357 : CertTree := (.conflictDup 6 8 8 10)
theorem t186357_ok : checkTreeNode 12 85 13 [2,4,0,9,0,1,10,7,12,5,3] [] [] t186357 = true := by
  decide +kernel
def t186356 : CertTree := (.advance 4 6 t201528)
theorem t186356_ok : checkTreeNode 12 85 13 [2,4,0,9,12,1,10,7,0,5,3] [] [] t186356 = true := by
  dsimp only [t186356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201528_ok]
  decide +kernel
def t186355 : CertTree := (.conflictDup 0 3 5 8)
theorem t186355_ok : checkTreeNode 12 85 13 [2,4,12,9,0,1,10,7,0,5,3] [] [] t186355 = true := by
  decide +kernel
def t186354 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186354_ok : checkTreeNode 12 85 13 [2,4,0,9,0,1,10,7,0,5,3] [12] [] t186354 = true := by
  decide +kernel
def t186353 : CertTree := (.conflictDup 3 6 8 11)
theorem t186353_ok : checkTreeNode 12 85 13 [2,4,0,9,10,1,0,7,12,5,3] [] [] t186353 = true := by
  decide +kernel
def t186352 : CertTree := (.conflictDup 3 5 6 8)
theorem t186352_ok : checkTreeNode 12 85 13 [2,4,0,9,10,1,12,7,0,5,3] [] [] t186352 = true := by
  decide +kernel
def t186351 : CertTree := (.branch false t201525 [(6,t201526),(8,t201527)])
theorem t186351_ok : checkTreeNode 12 85 13 [2,4,12,9,10,1,0,7,0,5,3] [] [] t186351 = true := by
  dsimp only [t186351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201525_ok,t201526_ok,t201527_ok]
  decide +kernel
def t186350 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186350_ok : checkTreeNode 12 85 13 [2,4,0,9,10,1,0,7,0,5,3] [12] [] t186350 = true := by
  decide +kernel
def t186349 : CertTree := (.branch false t201522 [(6,t201523),(8,t201524)])
theorem t186349_ok : checkTreeNode 12 85 13 [2,4,10,9,11,1,0,7,0,5,3] [] [] t186349 = true := by
  dsimp only [t186349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201522_ok,t201523_ok,t201524_ok]
  decide +kernel
def t186348 : CertTree := (.advance 1 3 t201521)
theorem t186348_ok : checkTreeNode 12 85 13 [2,4,9,0,10,1,0,7,12,5,3] [] [] t186348 = true := by
  dsimp only [t186348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201521_ok]
  decide +kernel
def t186347 : CertTree := (.conflictDup 1 3 5 7)
theorem t186347_ok : checkTreeNode 12 85 13 [2,4,9,0,10,1,12,7,0,5,3] [] [] t186347 = true := by
  decide +kernel
def t186346 : CertTree := (.advance 1 3 t201520)
theorem t186346_ok : checkTreeNode 12 85 13 [2,4,9,12,10,1,0,7,0,5,3] [] [] t186346 = true := by
  dsimp only [t186346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201520_ok]
  decide +kernel
def t186345 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186345_ok : checkTreeNode 12 85 13 [2,4,9,0,10,1,0,7,0,5,3] [12] [] t186345 = true := by
  decide +kernel
def t186344 : CertTree := (.advance 1 3 t201519)
theorem t186344_ok : checkTreeNode 12 85 13 [2,4,9,10,11,1,0,7,0,5,3] [] [] t186344 = true := by
  dsimp only [t186344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201519_ok]
  decide +kernel
def t186343 : CertTree := (.branch false t201516 [(2,t201517),(4,t201518)])
theorem t186343_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,11,10,9,5,3] [] [] t186343 = true := by
  dsimp only [t186343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201516_ok,t201517_ok,t201518_ok]
  decide +kernel
def t186342 : CertTree := (.branch false t201513 [(2,t201514),(4,t201515)])
theorem t186342_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,10,12,9,5,3] [] [] t186342 = true := by
  dsimp only [t186342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201513_ok,t201514_ok,t201515_ok]
  decide +kernel
def t186341 : CertTree := (.advance 4 6 t201512)
theorem t186341_ok : checkTreeNode 12 85 13 [2,4,0,7,12,1,10,0,9,5,3] [] [] t186341 = true := by
  dsimp only [t186341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201512_ok]
  decide +kernel
def t186340 : CertTree := (.branch false t201509 [(4,t201510),(7,t201511)])
theorem t186340_ok : checkTreeNode 12 85 13 [2,4,12,7,0,1,10,0,9,5,3] [] [] t186340 = true := by
  dsimp only [t186340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201509_ok,t201510_ok,t201511_ok]
  decide +kernel
def t186339 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186339_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,10,0,9,5,3] [12] [] t186339 = true := by
  decide +kernel
def t186338 : CertTree := (.branch false t201506 [(2,t201507),(4,t201508)])
theorem t186338_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,11,9,10,5,3] [] [] t186338 = true := by
  dsimp only [t186338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201506_ok,t201507_ok,t201508_ok]
  decide +kernel
def t186337 : CertTree := (.conflictDup 5 8 8 11)
theorem t186337_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,10,9,12,5,3] [] [] t186337 = true := by
  decide +kernel
def t186336 : CertTree := (.conflictDup 3 5 6 8)
theorem t186336_ok : checkTreeNode 12 85 13 [2,4,0,7,12,1,10,9,0,5,3] [] [] t186336 = true := by
  decide +kernel
def t186335 : CertTree := (.conflictDup 2 4 6 8)
theorem t186335_ok : checkTreeNode 12 85 13 [2,4,12,7,0,1,10,9,0,5,3] [] [] t186335 = true := by
  decide +kernel
def t186334 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186334_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,10,9,0,5,3] [12] [] t186334 = true := by
  decide +kernel
def t186333 : CertTree := (.conflictDup 3 5 8 10)
theorem t186333_ok : checkTreeNode 12 85 13 [2,4,0,7,10,1,0,9,12,5,3] [] [] t186333 = true := by
  decide +kernel
def t186332 : CertTree := (.advance 5 7 t201505)
theorem t186332_ok : checkTreeNode 12 85 13 [2,4,0,7,10,1,12,9,0,5,3] [] [] t186332 = true := by
  dsimp only [t186332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201505_ok]
  decide +kernel
def t186331 : CertTree := (.conflictDup 0 3 3 6)
theorem t186331_ok : checkTreeNode 12 85 13 [2,4,12,7,10,1,0,9,0,5,3] [] [] t186331 = true := by
  decide +kernel
def t186330 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186330_ok : checkTreeNode 12 85 13 [2,4,0,7,10,1,0,9,0,5,3] [12] [] t186330 = true := by
  decide +kernel
def t186329 : CertTree := (.branch false t201502 [(2,t201503),(4,t201504)])
theorem t186329_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,12,11,5,3] [] [] t186329 = true := by
  dsimp only [t186329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201502_ok,t201503_ok,t201504_ok]
  decide +kernel
def t186328 : CertTree := (.conflictDup 3 5 8 11)
theorem t186328_ok : checkTreeNode 12 85 13 [2,4,0,7,12,1,9,0,11,5,3] [] [] t186328 = true := by
  decide +kernel
def t186327 : CertTree := (.conflictDup 2 4 8 11)
theorem t186327_ok : checkTreeNode 12 85 13 [2,4,12,7,0,1,9,0,11,5,3] [] [] t186327 = true := by
  decide +kernel
def t186326 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186326_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,0,11,5,3] [12] [] t186326 = true := by
  decide +kernel
def t186325 : CertTree := (.conflictDup 6 8 8 11)
theorem t186325_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,11,12,5,3] [] [] t186325 = true := by
  decide +kernel
def t186324 : CertTree := (.conflictDup 3 6 6 8)
theorem t186324_ok : checkTreeNode 12 85 13 [2,4,0,7,12,1,9,11,0,5,3] [] [] t186324 = true := by
  decide +kernel
def t186323 : CertTree := (.branch false t201499 [(4,t201500),(8,t201501)])
theorem t186323_ok : checkTreeNode 12 85 13 [2,4,12,7,0,1,9,11,0,5,3] [] [] t186323 = true := by
  dsimp only [t186323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201499_ok,t201500_ok,t201501_ok]
  decide +kernel
def t186322 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186322_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,11,0,5,3] [12] [] t186322 = true := by
  decide +kernel
def t186321 : CertTree := (.branch false t201495 [(2,t201496),(7,t201497),(8,t201498)])
theorem t186321_ok : checkTreeNode 12 85 13 [2,4,0,7,11,1,9,0,0,5,3] [] [] t186321 = true := by
  dsimp only [t186321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201495_ok,t201496_ok,t201497_ok,t201498_ok]
  decide +kernel
def t186320 : CertTree := (.conflictDup 3 6 8 10)
theorem t186320_ok : checkTreeNode 12 85 13 [2,4,0,7,9,1,0,11,12,5,3] [] [] t186320 = true := by
  decide +kernel
def t186319 : CertTree := (.advance 5 7 t201494)
theorem t186319_ok : checkTreeNode 12 85 13 [2,4,0,7,9,1,12,11,0,5,3] [] [] t186319 = true := by
  dsimp only [t186319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201494_ok]
  decide +kernel
def t186318 : CertTree := (.conflictDup 1 3 3 5)
theorem t186318_ok : checkTreeNode 12 85 13 [2,4,12,7,9,1,0,11,0,5,3] [] [] t186318 = true := by
  decide +kernel
def t186317 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186317_ok : checkTreeNode 12 85 13 [2,4,0,7,9,1,0,11,0,5,3] [12] [] t186317 = true := by
  decide +kernel
def t186316 : CertTree := (.branch false t201490 [(2,t201491),(7,t201492),(8,t201493)])
theorem t186316_ok : checkTreeNode 12 85 13 [2,4,0,7,9,1,11,0,0,5,3] [] [] t186316 = true := by
  dsimp only [t186316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201490_ok,t201491_ok,t201492_ok,t201493_ok]
  decide +kernel
def t157562 : CertTree := (.conflictDup 1 3 8 10)
theorem t157562_ok : checkTreeNode 12 85 12 [2,10,5,0,8,1,0,6,11,4,3] [] [] t157562 = true := by
  decide +kernel
def t157561 : CertTree := (.conflictDup 0 3 6 8)
theorem t157561_ok : checkTreeNode 12 85 12 [2,10,5,0,8,1,11,6,0,4,3] [] [] t157561 = true := by
  decide +kernel
def t157560 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t157560_ok : checkTreeNode 12 85 12 [2,10,5,11,8,1,0,6,0,4,3] [] [] t157560 = true := by
  decide +kernel
def t157559 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157559_ok : checkTreeNode 12 85 12 [2,10,5,0,8,1,0,6,0,4,3] [11] [] t157559 = true := by
  decide +kernel
def t157520 : CertTree := (.conflictDup 5 7 8 10)
theorem t157520_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,11,10,7,5,3] [] [] t157520 = true := by
  decide +kernel
def t157519 : CertTree := (.conflictDup 4 6 8 10)
theorem t157519_ok : checkTreeNode 12 85 12 [2,4,0,9,11,1,0,10,7,5,3] [] [] t157519 = true := by
  decide +kernel
def t157518 : CertTree := (.conflictDup 1 3 8 11)
theorem t157518_ok : checkTreeNode 12 85 12 [2,4,11,9,0,1,0,10,7,5,3] [] [] t157518 = true := by
  decide +kernel
def t157517 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157517_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,0,10,7,5,3] [11] [] t157517 = true := by
  decide +kernel
def t157516 : CertTree := (.advance 8 10 t186377)
theorem t157516_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,10,0,7,5,3] [] [] t157516 = true := by
  dsimp only [t157516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186377_ok]
  decide +kernel
def t157515 : CertTree := (.conflictDup 6 8 8 10)
theorem t157515_ok : checkTreeNode 12 85 12 [2,4,0,0,0,1,9,7,11,5,3] [] [] t157515 = true := by
  decide +kernel
def t157514 : CertTree := (.advance 4 6 t186376)
theorem t157514_ok : checkTreeNode 12 85 12 [2,4,0,0,11,1,9,7,0,5,3] [] [] t157514 = true := by
  dsimp only [t157514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186376_ok]
  decide +kernel
def t157513 : CertTree := (.branch false t186372 [(2,t186373),(4,t186374),(8,t186375)])
theorem t157513_ok : checkTreeNode 12 85 12 [2,4,0,11,0,1,9,7,0,5,3] [] [] t157513 = true := by
  dsimp only [t157513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186372_ok,t186373_ok,t186374_ok,t186375_ok]
  decide +kernel
def t157512 : CertTree := (.conflictDup 0 3 5 8)
theorem t157512_ok : checkTreeNode 12 85 12 [2,4,11,0,0,1,9,7,0,5,3] [] [] t157512 = true := by
  decide +kernel
def t157511 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t157511_ok : checkTreeNode 12 85 12 [2,4,0,0,0,1,9,7,0,5,3] [11] [] t157511 = true := by
  decide +kernel
def t157510 : CertTree := (.branch false t186368 [(2,t186369),(3,t186370),(6,t186371)])
theorem t157510_ok : checkTreeNode 12 85 12 [2,4,0,0,9,1,0,7,11,5,3] [] [] t157510 = true := by
  dsimp only [t157510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186368_ok,t186369_ok,t186370_ok,t186371_ok]
  decide +kernel
def t157509 : CertTree := (.advance 5 7 t186367)
theorem t157509_ok : checkTreeNode 12 85 12 [2,4,0,0,9,1,11,7,0,5,3] [] [] t157509 = true := by
  dsimp only [t157509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186367_ok]
  decide +kernel
def t157508 : CertTree := (.branch false t186363 [(2,t186364),(6,t186365),(8,t186366)])
theorem t157508_ok : checkTreeNode 12 85 12 [2,4,0,11,9,1,0,7,0,5,3] [] [] t157508 = true := by
  dsimp only [t157508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186363_ok,t186364_ok,t186365_ok,t186366_ok]
  decide +kernel
def t157507 : CertTree := (.branch false t186359 [(3,t186360),(6,t186361),(8,t186362)])
theorem t157507_ok : checkTreeNode 12 85 12 [2,4,11,0,9,1,0,7,0,5,3] [] [] t157507 = true := by
  dsimp only [t157507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186359_ok,t186360_ok,t186361_ok,t186362_ok]
  decide +kernel
def t157506 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157506_ok : checkTreeNode 12 85 12 [2,4,0,0,9,1,0,7,0,5,3] [11] [] t157506 = true := by
  decide +kernel
def t157505 : CertTree := (.conflictDup 6 8 8 11)
theorem t157505_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,11,7,10,5,3] [] [] t157505 = true := by
  decide +kernel
def t157504 : CertTree := (.advance 4 6 t186358)
theorem t157504_ok : checkTreeNode 12 85 12 [2,4,0,9,11,1,0,7,10,5,3] [] [] t157504 = true := by
  dsimp only [t157504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186358_ok]
  decide +kernel
def t157503 : CertTree := (.conflictDup 1 3 8 10)
theorem t157503_ok : checkTreeNode 12 85 12 [2,4,11,9,0,1,0,7,10,5,3] [] [] t157503 = true := by
  decide +kernel
def t157502 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157502_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,0,7,10,5,3] [11] [] t157502 = true := by
  decide +kernel
def t157501 : CertTree := (.branch false t186354 [(2,t186355),(4,t186356),(8,t186357)])
theorem t157501_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,10,7,0,5,3] [] [] t157501 = true := by
  dsimp only [t157501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186354_ok,t186355_ok,t186356_ok,t186357_ok]
  decide +kernel
def t157500 : CertTree := (.branch false t186350 [(2,t186351),(6,t186352),(8,t186353)])
theorem t157500_ok : checkTreeNode 12 85 12 [2,4,0,9,10,1,0,7,0,5,3] [] [] t157500 = true := by
  dsimp only [t157500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186350_ok,t186351_ok,t186352_ok,t186353_ok]
  decide +kernel
def t157499 : CertTree := (.conflictDup 2 4 8 11)
theorem t157499_ok : checkTreeNode 12 85 12 [2,4,10,9,0,1,0,7,11,5,3] [] [] t157499 = true := by
  decide +kernel
def t157498 : CertTree := (.conflictDup 2 4 5 8)
theorem t157498_ok : checkTreeNode 12 85 12 [2,4,10,9,0,1,11,7,0,5,3] [] [] t157498 = true := by
  decide +kernel
def t157497 : CertTree := (.advance 4 6 t186349)
theorem t157497_ok : checkTreeNode 12 85 12 [2,4,10,9,11,1,0,7,0,5,3] [] [] t157497 = true := by
  dsimp only [t157497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186349_ok]
  decide +kernel
def t157496 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157496_ok : checkTreeNode 12 85 12 [2,4,10,9,0,1,0,7,0,5,3] [11] [] t157496 = true := by
  decide +kernel
def t157495 : CertTree := (.branch false t186345 [(3,t186346),(6,t186347),(8,t186348)])
theorem t157495_ok : checkTreeNode 12 85 12 [2,4,9,0,10,1,0,7,0,5,3] [] [] t157495 = true := by
  dsimp only [t157495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186345_ok,t186346_ok,t186347_ok,t186348_ok]
  decide +kernel
def t157494 : CertTree := (.conflictDup 2 4 8 11)
theorem t157494_ok : checkTreeNode 12 85 12 [2,4,9,10,0,1,0,7,11,5,3] [] [] t157494 = true := by
  decide +kernel
def t157493 : CertTree := (.conflictDup 2 4 5 8)
theorem t157493_ok : checkTreeNode 12 85 12 [2,4,9,10,0,1,11,7,0,5,3] [] [] t157493 = true := by
  decide +kernel
def t157492 : CertTree := (.advance 4 6 t186344)
theorem t157492_ok : checkTreeNode 12 85 12 [2,4,9,10,11,1,0,7,0,5,3] [] [] t157492 = true := by
  dsimp only [t157492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186344_ok]
  decide +kernel
def t157491 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157491_ok : checkTreeNode 12 85 12 [2,4,9,10,0,1,0,7,0,5,3] [11] [] t157491 = true := by
  decide +kernel
def t157490 : CertTree := (.advance 5 7 t186343)
theorem t157490_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,11,10,9,5,3] [] [] t157490 = true := by
  dsimp only [t157490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186343_ok]
  decide +kernel
def t157489 : CertTree := (.conflictDup 3 6 7 9)
theorem t157489_ok : checkTreeNode 12 85 12 [2,4,0,7,11,1,0,10,9,5,3] [] [] t157489 = true := by
  decide +kernel
def t157488 : CertTree := (.conflictDup 0 3 8 11)
theorem t157488_ok : checkTreeNode 12 85 12 [2,4,11,7,0,1,0,10,9,5,3] [] [] t157488 = true := by
  decide +kernel
def t157487 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157487_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,0,10,9,5,3] [11] [] t157487 = true := by
  decide +kernel
def t157486 : CertTree := (.branch false t186339 [(2,t186340),(4,t186341),(7,t186342)])
theorem t157486_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,10,0,9,5,3] [] [] t157486 = true := by
  dsimp only [t157486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186339_ok,t186340_ok,t186341_ok,t186342_ok]
  decide +kernel
def t157485 : CertTree := (.advance 5 7 t186338)
theorem t157485_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,11,9,10,5,3] [] [] t157485 = true := by
  dsimp only [t157485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186338_ok]
  decide +kernel
def t157484 : CertTree := (.conflictDup 3 5 8 11)
theorem t157484_ok : checkTreeNode 12 85 12 [2,4,0,7,11,1,0,9,10,5,3] [] [] t157484 = true := by
  decide +kernel
def t157483 : CertTree := (.conflictDup 2 4 8 11)
theorem t157483_ok : checkTreeNode 12 85 12 [2,4,11,7,0,1,0,9,10,5,3] [] [] t157483 = true := by
  decide +kernel
def t157482 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157482_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,0,9,10,5,3] [11] [] t157482 = true := by
  decide +kernel
def t157481 : CertTree := (.branch false t186334 [(2,t186335),(4,t186336),(8,t186337)])
theorem t157481_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,10,9,0,5,3] [] [] t157481 = true := by
  dsimp only [t157481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186334_ok,t186335_ok,t186336_ok,t186337_ok]
  decide +kernel
def t157480 : CertTree := (.branch false t186330 [(2,t186331),(6,t186332),(8,t186333)])
theorem t157480_ok : checkTreeNode 12 85 12 [2,4,0,7,10,1,0,9,0,5,3] [] [] t157480 = true := by
  dsimp only [t157480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186330_ok,t186331_ok,t186332_ok,t186333_ok]
  decide +kernel
def t157479 : CertTree := (.branch false t186326 [(2,t186327),(4,t186328),(7,t186329)])
theorem t157479_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,9,0,11,5,3] [] [] t157479 = true := by
  dsimp only [t157479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186326_ok,t186327_ok,t186328_ok,t186329_ok]
  decide +kernel
def t157478 : CertTree := (.branch false t186322 [(2,t186323),(4,t186324),(8,t186325)])
theorem t157478_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,9,11,0,5,3] [] [] t157478 = true := by
  dsimp only [t157478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186322_ok,t186323_ok,t186324_ok,t186325_ok]
  decide +kernel
def t157477 : CertTree := (.advance 4 6 t186321)
theorem t157477_ok : checkTreeNode 12 85 12 [2,4,0,7,11,1,9,0,0,5,3] [] [] t157477 = true := by
  dsimp only [t157477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186321_ok]
  decide +kernel
def t157476 : CertTree := (.dual 5 [(1,p 0xba6420e21061e3148),(1,p 0x264210)] [])
theorem t157476_ok : checkTreeNode 12 85 12 [2,4,11,7,0,1,9,0,0,5,3] [] [] t157476 = true := by
  decide +kernel
def t157475 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157475_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,9,0,0,5,3] [11] [] t157475 = true := by
  decide +kernel
def t157474 : CertTree := (.conflictDup 3 5 8 10)
theorem t157474_ok : checkTreeNode 12 85 12 [2,4,0,7,9,1,0,0,11,5,3] [] [] t157474 = true := by
  decide +kernel
def t157473 : CertTree := (.branch false t186317 [(2,t186318),(6,t186319),(8,t186320)])
theorem t157473_ok : checkTreeNode 12 85 12 [2,4,0,7,9,1,0,11,0,5,3] [] [] t157473 = true := by
  dsimp only [t157473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186317_ok,t186318_ok,t186319_ok,t186320_ok]
  decide +kernel
def t157472 : CertTree := (.advance 5 7 t186316)
theorem t157472_ok : checkTreeNode 12 85 12 [2,4,0,7,9,1,11,0,0,5,3] [] [] t157472 = true := by
  dsimp only [t157472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186316_ok]
  decide +kernel
def t157471 : CertTree := (.conflictDup 0 3 3 6)
theorem t157471_ok : checkTreeNode 12 85 12 [2,4,11,7,9,1,0,0,0,5,3] [] [] t157471 = true := by
  decide +kernel
def t157470 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t157470_ok : checkTreeNode 12 85 12 [2,4,0,7,9,1,0,0,0,5,3] [11] [] t157470 = true := by
  decide +kernel
def t117641 : CertTree := (.dual 8 [(1,p 0x1324e610728d1883122082)] [])
theorem t117641_ok : checkTreeNode 12 85 11 [2,0,5,0,8,1,0,6,10,4,3] [] [] t117641 = true := by
  decide +kernel
def t117640 : CertTree := (.dual 25 [(1,p 0x5cb4a05a4e2d261692911c831a2882),(1,p 0x2e5a502d2712930f1883162882)] [])
theorem t117640_ok : checkTreeNode 12 85 11 [2,0,5,0,8,1,10,6,0,4,3] [] [] t117640 = true := by
  decide +kernel
def t117639 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t117639_ok : checkTreeNode 12 85 11 [2,0,5,10,8,1,0,6,0,4,3] [] [] t117639 = true := by
  decide +kernel
def t117638 : CertTree := (.branch false t157559 [(3,t157560),(6,t157561),(8,t157562)])
theorem t117638_ok : checkTreeNode 12 85 11 [2,10,5,0,8,1,0,6,0,4,3] [] [] t117638 = true := by
  dsimp only [t117638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157559_ok,t157560_ok,t157561_ok,t157562_ok]
  decide +kernel
def t117637 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117637_ok : checkTreeNode 12 85 11 [2,0,5,0,8,1,0,6,0,4,3] [10] [] t117637 = true := by
  decide +kernel
def t117584 : CertTree := (.branch false t157517 [(2,t157518),(4,t157519),(6,t157520)])
theorem t117584_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,0,10,7,5,3] [] [] t117584 = true := by
  dsimp only [t117584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157517_ok,t157518_ok,t157519_ok,t157520_ok]
  decide +kernel
def t117583 : CertTree := (.advance 5 7 t157516)
theorem t117583_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,10,0,7,5,3] [] [] t117583 = true := by
  dsimp only [t117583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157516_ok]
  decide +kernel
def t117582 : CertTree := (.dual 4 [(1,p 0x99e39cc1c318818c2),(1,p 0x113c739818c6),(1,p 0x4210)] [])
theorem t117582_ok : checkTreeNode 12 85 11 [2,4,0,9,10,1,0,0,7,5,3] [] [] t117582 = true := by
  decide +kernel
def t117581 : CertTree := (.dual 2 [(1,p 0x113c7398314a)] [])
theorem t117581_ok : checkTreeNode 12 85 11 [2,4,10,9,0,1,0,0,7,5,3] [] [] t117581 = true := by
  decide +kernel
def t117580 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117580_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,0,0,7,5,3] [10] [] t117580 = true := by
  decide +kernel
def t117579 : CertTree := (.branch false t157511 [(2,t157512),(3,t157513),(4,t157514),(8,t157515)])
theorem t117579_ok : checkTreeNode 12 85 11 [2,4,0,0,0,1,9,7,0,5,3] [] [] t117579 = true := by
  dsimp only [t117579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157511_ok,t157512_ok,t157513_ok,t157514_ok,t157515_ok]
  decide +kernel
def t117578 : CertTree := (.branch false t157506 [(2,t157507),(3,t157508),(6,t157509),(8,t157510)])
theorem t117578_ok : checkTreeNode 12 85 11 [2,4,0,0,9,1,0,7,0,5,3] [] [] t117578 = true := by
  dsimp only [t117578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157506_ok,t157507_ok,t157508_ok,t157509_ok,t157510_ok]
  decide +kernel
def t117577 : CertTree := (.branch false t157502 [(2,t157503),(4,t157504),(6,t157505)])
theorem t117577_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,0,7,10,5,3] [] [] t117577 = true := by
  dsimp only [t117577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157502_ok,t157503_ok,t157504_ok,t157505_ok]
  decide +kernel
def t117576 : CertTree := (.advance 5 7 t157501)
theorem t117576_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,10,7,0,5,3] [] [] t117576 = true := by
  dsimp only [t117576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157501_ok]
  decide +kernel
def t117575 : CertTree := (.advance 4 6 t157500)
theorem t117575_ok : checkTreeNode 12 85 11 [2,4,0,9,10,1,0,7,0,5,3] [] [] t117575 = true := by
  dsimp only [t117575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157500_ok]
  decide +kernel
def t117574 : CertTree := (.branch false t157496 [(4,t157497),(6,t157498),(8,t157499)])
theorem t117574_ok : checkTreeNode 12 85 11 [2,4,10,9,0,1,0,7,0,5,3] [] [] t117574 = true := by
  dsimp only [t117574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157496_ok,t157497_ok,t157498_ok,t157499_ok]
  decide +kernel
def t117573 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117573_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,0,7,0,5,3] [10] [] t117573 = true := by
  decide +kernel
def t117572 : CertTree := (.conflictDup 0 3 8 10)
theorem t117572_ok : checkTreeNode 12 85 11 [2,4,9,0,0,1,0,7,10,5,3] [] [] t117572 = true := by
  decide +kernel
def t117571 : CertTree := (.dual 10001 [(1667,p 0x5c94a06922106),(3333,p 0x94a46922106)] [])
theorem t117571_ok : checkTreeNode 12 85 11 [2,4,9,0,0,1,10,7,0,5,3] [] [] t117571 = true := by
  decide +kernel
def t117570 : CertTree := (.advance 4 6 t157495)
theorem t117570_ok : checkTreeNode 12 85 11 [2,4,9,0,10,1,0,7,0,5,3] [] [] t117570 = true := by
  dsimp only [t117570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157495_ok]
  decide +kernel
def t117569 : CertTree := (.branch false t157491 [(4,t157492),(6,t157493),(8,t157494)])
theorem t117569_ok : checkTreeNode 12 85 11 [2,4,9,10,0,1,0,7,0,5,3] [] [] t117569 = true := by
  dsimp only [t117569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157491_ok,t157492_ok,t157493_ok,t157494_ok]
  decide +kernel
def t117568 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t117568_ok : checkTreeNode 12 85 11 [2,4,9,0,0,1,0,7,0,5,3] [10] [] t117568 = true := by
  decide +kernel
def t117567 : CertTree := (.branch false t157487 [(2,t157488),(4,t157489),(6,t157490)])
theorem t117567_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,10,9,5,3] [] [] t117567 = true := by
  dsimp only [t117567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157487_ok,t157488_ok,t157489_ok,t157490_ok]
  decide +kernel
def t117566 : CertTree := (.advance 5 7 t157486)
theorem t117566_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,10,0,9,5,3] [] [] t117566 = true := by
  dsimp only [t117566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157486_ok]
  decide +kernel
def t117565 : CertTree := (.conflictDup 3 5 8 11)
theorem t117565_ok : checkTreeNode 12 85 11 [2,4,0,7,10,1,0,0,9,5,3] [] [] t117565 = true := by
  decide +kernel
def t117564 : CertTree := (.conflictDup 2 4 8 11)
theorem t117564_ok : checkTreeNode 12 85 11 [2,4,10,7,0,1,0,0,9,5,3] [] [] t117564 = true := by
  decide +kernel
def t117563 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117563_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,0,9,5,3] [10] [] t117563 = true := by
  decide +kernel
def t117562 : CertTree := (.branch false t157482 [(2,t157483),(4,t157484),(6,t157485)])
theorem t117562_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,9,10,5,3] [] [] t117562 = true := by
  dsimp only [t117562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157482_ok,t157483_ok,t157484_ok,t157485_ok]
  decide +kernel
def t117561 : CertTree := (.advance 5 7 t157481)
theorem t117561_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,10,9,0,5,3] [] [] t117561 = true := by
  dsimp only [t117561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157481_ok]
  decide +kernel
def t117560 : CertTree := (.advance 4 6 t157480)
theorem t117560_ok : checkTreeNode 12 85 11 [2,4,0,7,10,1,0,9,0,5,3] [] [] t117560 = true := by
  dsimp only [t117560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157480_ok]
  decide +kernel
def t117559 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117559_ok : checkTreeNode 12 85 11 [2,4,10,7,0,1,0,9,0,5,3] [] [] t117559 = true := by
  decide +kernel
def t117558 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117558_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,9,0,5,3] [10] [] t117558 = true := by
  decide +kernel
def t117557 : CertTree := (.branch false t157475 [(2,t157476),(4,t157477),(7,t157478),(8,t157479)])
theorem t117557_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,9,0,0,5,3] [] [] t117557 = true := by
  dsimp only [t117557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157475_ok,t157476_ok,t157477_ok,t157478_ok,t157479_ok]
  decide +kernel
def t117556 : CertTree := (.branch false t157470 [(2,t157471),(6,t157472),(7,t157473),(8,t157474)])
theorem t117556_ok : checkTreeNode 12 85 11 [2,4,0,7,9,1,0,0,0,5,3] [] [] t117556 = true := by
  dsimp only [t117556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157470_ok,t157471_ok,t157472_ok,t157473_ok,t157474_ok]
  decide +kernel
def t78755 : CertTree := (.branch false t117637 [(1,t117638),(3,t117639),(6,t117640),(8,t117641)])
theorem t78755_ok : checkTreeNode 12 85 10 [2,0,5,0,8,1,0,6,0,4,3] [] [] t78755 = true := by
  dsimp only [t78755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117637_ok,t117638_ok,t117639_ok,t117640_ok,t117641_ok]
  decide +kernel
def t78754 : CertTree := (.conflictDup 2 4 8 10)
theorem t78754_ok : checkTreeNode 12 85 10 [2,0,5,8,0,1,0,6,9,4,3] [] [] t78754 = true := by
  decide +kernel
def t78753 : CertTree := (.dual 9998 [(357,p 0x5cb4a05a4e2d2622414820a31a3082),(476,p 0x5cb4a05a4e2d2622394818a3122082),(3572,p 0x1084)] [])
theorem t78753_ok : checkTreeNode 12 85 10 [2,0,5,8,0,1,9,6,0,4,3] [] [] t78753 = true := by
  decide +kernel
def t78752 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t78752_ok : checkTreeNode 12 85 10 [2,0,5,8,9,1,0,6,0,4,3] [] [] t78752 = true := by
  decide +kernel
def t78751 : CertTree := (.dual 10001 [(588,p 0x172d282241cc3c62903146),(1177,p 0xb94941120e61a3148),(588,p 0x4a52448398314a)] [])
theorem t78751_ok : checkTreeNode 12 85 10 [2,9,5,8,0,1,0,6,0,4,3] [] [] t78751 = true := by
  decide +kernel
def t78750 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t78750_ok : checkTreeNode 12 85 10 [2,0,5,8,0,1,0,6,0,4,3] [9] [] t78750 = true := by
  decide +kernel
def t78749 : CertTree := (.conflictDup 1 3 8 10)
theorem t78749_ok : checkTreeNode 12 85 10 [2,8,5,0,0,1,0,6,9,4,3] [] [] t78749 = true := by
  decide +kernel
def t78748 : CertTree := (.conflictDup 0 3 6 8)
theorem t78748_ok : checkTreeNode 12 85 10 [2,8,5,0,0,1,9,6,0,4,3] [] [] t78748 = true := by
  decide +kernel
def t78747 : CertTree := (.conflictDup 0 2 4 6)
theorem t78747_ok : checkTreeNode 12 85 10 [2,8,5,0,9,1,0,6,0,4,3] [] [] t78747 = true := by
  decide +kernel
def t78746 : CertTree := (.dual 10001 [(588,p 0x172d282241cc3c62903146),(1177,p 0xb94941120e61a3148),(588,p 0x4a52448398314a)] [])
theorem t78746_ok : checkTreeNode 12 85 10 [2,8,5,9,0,1,0,6,0,4,3] [] [] t78746 = true := by
  decide +kernel
def t78745 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t78745_ok : checkTreeNode 12 85 10 [2,8,5,0,0,1,0,6,0,4,3] [9] [] t78745 = true := by
  decide +kernel
def t78698 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t78698_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,0,9,7,5,3] [] [] t78698 = true := by
  decide +kernel
def t78697 : CertTree := (.dual 2 [(1,p 0x21081a48e18c4),(1,p 0x84202108)] [])
theorem t78697_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,9,0,7,5,3] [] [] t78697 = true := by
  decide +kernel
def t78696 : CertTree := (.dual 2 [(1,p 0x113c739848e18c4),(1,p 0x84202108)] [])
theorem t78696_ok : checkTreeNode 12 85 10 [2,4,0,0,9,1,0,0,7,5,3] [] [] t78696 = true := by
  decide +kernel
def t78695 : CertTree := (.branch false t117580 [(2,t117581),(4,t117582),(6,t117583),(7,t117584)])
theorem t78695_ok : checkTreeNode 12 85 10 [2,4,0,9,0,1,0,0,7,5,3] [] [] t78695 = true := by
  dsimp only [t78695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117580_ok,t117581_ok,t117582_ok,t117583_ok,t117584_ok]
  decide +kernel
def t78694 : CertTree := (.conflictDup 0 3 8 11)
theorem t78694_ok : checkTreeNode 12 85 10 [2,4,9,0,0,1,0,0,7,5,3] [] [] t78694 = true := by
  decide +kernel
def t78693 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t78693_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,0,0,7,5,3] [9] [] t78693 = true := by
  decide +kernel
def t78692 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t78692_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,0,7,9,5,3] [] [] t78692 = true := by
  decide +kernel
def t78691 : CertTree := (.advance 5 7 t117579)
theorem t78691_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,9,7,0,5,3] [] [] t78691 = true := by
  dsimp only [t78691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117579_ok]
  decide +kernel
def t78690 : CertTree := (.advance 4 6 t117578)
theorem t78690_ok : checkTreeNode 12 85 10 [2,4,0,0,9,1,0,7,0,5,3] [] [] t78690 = true := by
  dsimp only [t78690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117578_ok]
  decide +kernel
def t78689 : CertTree := (.branch false t117573 [(2,t117574),(4,t117575),(6,t117576),(8,t117577)])
theorem t78689_ok : checkTreeNode 12 85 10 [2,4,0,9,0,1,0,7,0,5,3] [] [] t78689 = true := by
  dsimp only [t78689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117573_ok,t117574_ok,t117575_ok,t117576_ok,t117577_ok]
  decide +kernel
def t78688 : CertTree := (.branch false t117568 [(3,t117569),(4,t117570),(6,t117571),(8,t117572)])
theorem t78688_ok : checkTreeNode 12 85 10 [2,4,9,0,0,1,0,7,0,5,3] [] [] t78688 = true := by
  dsimp only [t78688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117568_ok,t117569_ok,t117570_ok,t117571_ok,t117572_ok]
  decide +kernel
def t78687 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t78687_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,0,7,0,5,3] [9] [] t78687 = true := by
  decide +kernel
def t78686 : CertTree := (.branch false t117563 [(2,t117564),(4,t117565),(6,t117566),(7,t117567)])
theorem t78686_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,0,9,5,3] [] [] t78686 = true := by
  dsimp only [t78686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117563_ok,t117564_ok,t117565_ok,t117566_ok,t117567_ok]
  decide +kernel
def t78685 : CertTree := (.branch false t117558 [(2,t117559),(4,t117560),(6,t117561),(8,t117562)])
theorem t78685_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,9,0,5,3] [] [] t78685 = true := by
  dsimp only [t78685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117558_ok,t117559_ok,t117560_ok,t117561_ok,t117562_ok]
  decide +kernel
def t78684 : CertTree := (.advance 5 7 t117557)
theorem t78684_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,9,0,0,5,3] [] [] t78684 = true := by
  dsimp only [t78684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117557_ok]
  decide +kernel
def t78683 : CertTree := (.advance 4 6 t117556)
theorem t78683_ok : checkTreeNode 12 85 10 [2,4,0,7,9,1,0,0,0,5,3] [] [] t78683 = true := by
  dsimp only [t78683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117556_ok]
  decide +kernel
def t78682 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t78682_ok : checkTreeNode 12 85 10 [2,4,9,7,0,1,0,0,0,5,3] [] [] t78682 = true := by
  decide +kernel
def t78681 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78681_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,0,0,5,3] [9] [] t78681 = true := by
  decide +kernel
def t42878 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t42878_ok : checkTreeNode 12 85 9 [2,0,5,0,0,1,0,6,8,4,3] [] [] t42878 = true := by
  decide +kernel
def t42877 : CertTree := (.dual 10004 [(217,p 0xb96940b49c524c44f1c83162882),(653,p 0xb96940b49c4a4c44d1883122082),(1087,p 0x4a5234910830e1882)] [])
theorem t42877_ok : checkTreeNode 12 85 9 [2,0,5,0,0,1,8,6,0,4,3] [] [] t42877 = true := by
  decide +kernel
def t42876 : CertTree := (.advance 4 6 t78755)
theorem t42876_ok : checkTreeNode 12 85 9 [2,0,5,0,8,1,0,6,0,4,3] [] [] t42876 = true := by
  dsimp only [t42876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78755_ok]
  decide +kernel
def t42875 : CertTree := (.branch false t78750 [(1,t78751),(4,t78752),(6,t78753),(8,t78754)])
theorem t42875_ok : checkTreeNode 12 85 9 [2,0,5,8,0,1,0,6,0,4,3] [] [] t42875 = true := by
  dsimp only [t42875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78750_ok,t78751_ok,t78752_ok,t78753_ok,t78754_ok]
  decide +kernel
def t42874 : CertTree := (.branch false t78745 [(3,t78746),(4,t78747),(6,t78748),(8,t78749)])
theorem t42874_ok : checkTreeNode 12 85 9 [2,8,5,0,0,1,0,6,0,4,3] [] [] t42874 = true := by
  dsimp only [t42874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78745_ok,t78746_ok,t78747_ok,t78748_ok,t78749_ok]
  decide +kernel
def t42873 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t42873_ok : checkTreeNode 12 85 9 [2,0,5,0,0,1,0,6,0,4,3] [8] [] t42873 = true := by
  decide +kernel
def t42826 : CertTree := (.branch false t78693 [(2,t78694),(3,t78695),(4,t78696),(6,t78697),(7,t78698)])
theorem t42826_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,0,7,5,3] [] [] t42826 = true := by
  dsimp only [t42826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78693_ok,t78694_ok,t78695_ok,t78696_ok,t78697_ok,t78698_ok]
  decide +kernel
def t42825 : CertTree := (.branch false t78687 [(2,t78688),(3,t78689),(4,t78690),(6,t78691),(8,t78692)])
theorem t42825_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,7,0,5,3] [] [] t42825 = true := by
  dsimp only [t42825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78687_ok,t78688_ok,t78689_ok,t78690_ok,t78691_ok,t78692_ok]
  decide +kernel
def t42824 : CertTree := (.branch false t78681 [(2,t78682),(4,t78683),(6,t78684),(7,t78685),(8,t78686)])
theorem t42824_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,0,0,0,5,3] [] [] t42824 = true := by
  dsimp only [t42824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78681_ok,t78682_ok,t78683_ok,t78684_ok,t78685_ok,t78686_ok]
  decide +kernel
def t21562 : CertTree := (.branch false t42873 [(1,t42874),(3,t42875),(4,t42876),(6,t42877),(8,t42878)])
theorem t21562_ok : checkTreeNode 12 85 8 [2,0,5,0,0,1,0,6,0,4,3] [] [] t21562 = true := by
  dsimp only [t21562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42873_ok,t42874_ok,t42875_ok,t42876_ok,t42877_ok,t42878_ok]
  decide +kernel
def t21457 : CertTree := (.advance 9 11 t42826)
theorem t21457_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,0,7,5,3] [] [] t21457 = true := by
  dsimp only [t21457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42826_ok]
  decide +kernel
def t21456 : CertTree := (.advance 9 11 t42825)
theorem t21456_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,7,0,5,3] [] [] t21456 = true := by
  dsimp only [t21456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42825_ok]
  decide +kernel
def t21455 : CertTree := (.conflictDup 5 7 9 11)
theorem t21455_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,7,0,0,5,3] [] [] t21455 = true := by
  decide +kernel
def t21454 : CertTree := (.conflictDup 4 6 9 11)
theorem t21454_ok : checkTreeNode 12 85 8 [2,4,0,0,7,1,0,0,0,5,3] [] [] t21454 = true := by
  decide +kernel
def t21453 : CertTree := (.advance 9 11 t42824)
theorem t21453_ok : checkTreeNode 12 85 8 [2,4,0,7,0,1,0,0,0,5,3] [] [] t21453 = true := by
  dsimp only [t21453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42824_ok]
  decide +kernel
def t21452 : CertTree := (.dual 2 [(1,p 0x5513c73986922106),(1,p 0x4210)] [])
theorem t21452_ok : checkTreeNode 12 85 8 [2,4,7,0,0,1,0,0,0,5,3] [] [] t21452 = true := by
  decide +kernel
def t21451 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t21451_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,0,0,5,3] [7] [] t21451 = true := by
  decide +kernel
def t10412 : CertTree := (.dual 10000 [(357,p 0xbae59cc4cf1c831a3082),(357,p 0xba649cc3cd1883122082),(1072,p 0x99e39cc34910830e1882)] [])
theorem t10412_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,0,6,4,3] [] [] t10412 = true := by
  decide +kernel
def t10411 : CertTree := (.advance 9 11 t21562)
theorem t10411_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,6,0,4,3] [] [] t10411 = true := by
  dsimp only [t10411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21562_ok]
  decide +kernel
def t10410 : CertTree := (.conflictDup 5 7 9 11)
theorem t10410_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,6,0,0,4,3] [] [] t10410 = true := by
  decide +kernel
def t10409 : CertTree := (.conflictDup 4 6 9 11)
theorem t10409_ok : checkTreeNode 12 85 7 [2,0,5,0,6,1,0,0,0,4,3] [] [] t10409 = true := by
  decide +kernel
def t10408 : CertTree := (.dual 10003 [(455,p 0x175d324e61e394818a3122082),(909,p 0x175d120e61e314818a3122082),(909,p 0x1344f1ce60a1082)] [])
theorem t10408_ok : checkTreeNode 12 85 7 [2,0,5,6,0,1,0,0,0,4,3] [] [] t10408 = true := by
  decide +kernel
def t10407 : CertTree := (.dual 4 [(1,p 0x5d13c73986922106),(1,p 0x4d13c73986922106),(2,p 0x4210)] [])
theorem t10407_ok : checkTreeNode 12 85 7 [2,6,5,0,0,1,0,0,0,4,3] [] [] t10407 = true := by
  decide +kernel
def t10406 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t10406_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,0,0,4,3] [6] [] t10406 = true := by
  decide +kernel
def t10319 : CertTree := (.branch false t21451 [(2,t21452),(3,t21453),(4,t21454),(6,t21455),(7,t21456),(8,t21457)])
theorem t10319_ok : checkTreeNode 12 85 7 [2,4,0,0,0,1,0,0,0,5,3] [] [] t10319 = true := by
  dsimp only [t10319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21451_ok,t21452_ok,t21453_ok,t21454_ok,t21455_ok,t21456_ok,t21457_ok]
  decide +kernel
def t4237 : CertTree := (.branch false t10406 [(1,t10407),(3,t10408),(4,t10409),(6,t10410),(7,t10411),(8,t10412)])
theorem t4237_ok : checkTreeNode 12 85 6 [2,0,5,0,0,1,0,0,0,4,3] [] [] t4237 = true := by
  dsimp only [t4237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10406_ok,t10407_ok,t10408_ok,t10409_ok,t10410_ok,t10411_ok,t10412_ok]
  decide +kernel
def t4236 : CertTree := (.conflictDup 0 2 9 11)
theorem t4236_ok : checkTreeNode 12 85 6 [2,5,0,0,0,1,0,0,0,4,3] [] [] t4236 = true := by
  decide +kernel
def t4235 : CertTree := (.dual 48 [(2,p 0x5d75c939889e6962882),(1,p 0x5d74c839879a5922082),(2,p 0x5d744839879a4922082),(3,p 0x5d144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t4235_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,0,0,4,3] [5] [] t4235 = true := by
  decide +kernel
def t4201 : CertTree := (.advance 0 2 t10319)
theorem t4201_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,0,0,0,5,3] [] [] t4201 = true := by
  dsimp only [t4201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10319_ok]
  decide +kernel
end Pure12L85
