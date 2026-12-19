import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t194101 : CertTree := (.conflictDup 0 3 8 11)
theorem t194101_ok : checkTreeNode 12 85 14 [1,8,11,3,12,0,6,4,13,5,2] [] [] t194101 = true := by
  decide +kernel
def t194100 : CertTree := (.conflictDup 0 4 5 8)
theorem t194100_ok : checkTreeNode 12 85 14 [1,8,11,3,12,13,6,4,0,5,2] [] [] t194100 = true := by
  decide +kernel
def t194099 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194099_ok : checkTreeNode 12 85 14 [1,8,11,3,12,0,6,4,0,5,2] [13] [] t194099 = true := by
  decide +kernel
def t172401 : CertTree := (.conflictDup 5 7 8 10)
theorem t172401_ok : checkTreeNode 12 85 13 [1,8,0,3,0,11,6,4,12,5,2] [] [] t172401 = true := by
  decide +kernel
def t172400 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t172400_ok : checkTreeNode 12 85 13 [1,8,0,3,12,11,6,4,0,5,2] [] [] t172400 = true := by
  decide +kernel
def t172399 : CertTree := (.conflictDup 0 3 5 8)
theorem t172399_ok : checkTreeNode 12 85 13 [1,8,12,3,0,11,6,4,0,5,2] [] [] t172399 = true := by
  decide +kernel
def t172398 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172398_ok : checkTreeNode 12 85 13 [1,8,0,3,0,11,6,4,0,5,2] [12] [] t172398 = true := by
  decide +kernel
def t172397 : CertTree := (.conflictDup 1 3 8 11)
theorem t172397_ok : checkTreeNode 12 85 13 [1,8,11,3,0,0,6,4,12,5,2] [] [] t172397 = true := by
  decide +kernel
def t172396 : CertTree := (.conflictDup 1 4 5 8)
theorem t172396_ok : checkTreeNode 12 85 13 [1,8,11,3,0,12,6,4,0,5,2] [] [] t172396 = true := by
  decide +kernel
def t172395 : CertTree := (.branch false t194099 [(5,t194100),(8,t194101)])
theorem t172395_ok : checkTreeNode 12 85 13 [1,8,11,3,12,0,6,4,0,5,2] [] [] t172395 = true := by
  dsimp only [t172395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194099_ok,t194100_ok,t194101_ok]
  decide +kernel
def t172394 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t172394_ok : checkTreeNode 12 85 13 [1,8,11,3,0,0,6,4,0,5,2] [12] [] t172394 = true := by
  decide +kernel
def t172393 : CertTree := (.conflictDup 3 6 8 10)
theorem t172393_ok : checkTreeNode 12 85 13 [1,9,0,3,8,6,0,4,12,5,2] [] [] t172393 = true := by
  decide +kernel
def t172392 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t172392_ok : checkTreeNode 12 85 13 [1,9,0,3,8,6,12,4,0,5,2] [] [] t172392 = true := by
  decide +kernel
def t172391 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t172391_ok : checkTreeNode 12 85 13 [1,9,12,3,8,6,0,4,0,5,2] [] [] t172391 = true := by
  decide +kernel
def t172390 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172390_ok : checkTreeNode 12 85 13 [1,9,0,3,8,6,0,4,0,5,2] [12] [] t172390 = true := by
  decide +kernel
def t172389 : CertTree := (.conflictDup 3 6 8 11)
theorem t172389_ok : checkTreeNode 12 85 13 [1,8,0,3,10,6,11,4,12,5,2] [] [] t172389 = true := by
  decide +kernel
def t172388 : CertTree := (.conflictDup 2 4 6 8)
theorem t172388_ok : checkTreeNode 12 85 13 [1,8,12,3,10,6,11,4,0,5,2] [] [] t172388 = true := by
  decide +kernel
def t172387 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172387_ok : checkTreeNode 12 85 13 [1,8,0,3,10,6,11,4,0,5,2] [12] [] t172387 = true := by
  decide +kernel
def t172386 : CertTree := (.conflictDup 3 6 8 10)
theorem t172386_ok : checkTreeNode 12 85 13 [1,10,0,3,6,8,0,4,12,5,2] [] [] t172386 = true := by
  decide +kernel
def t172385 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t172385_ok : checkTreeNode 12 85 13 [1,10,0,3,6,8,12,4,0,5,2] [] [] t172385 = true := by
  decide +kernel
def t172384 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t172384_ok : checkTreeNode 12 85 13 [1,10,12,3,6,8,0,4,0,5,2] [] [] t172384 = true := by
  decide +kernel
def t172383 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172383_ok : checkTreeNode 12 85 13 [1,10,0,3,6,8,0,4,0,5,2] [12] [] t172383 = true := by
  decide +kernel
def t137879 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t137879_ok : checkTreeNode 12 85 12 [1,8,0,3,0,0,6,4,11,5,2] [] [] t137879 = true := by
  decide +kernel
def t137878 : CertTree := (.branch false t172398 [(2,t172399),(4,t172400),(8,t172401)])
theorem t137878_ok : checkTreeNode 12 85 12 [1,8,0,3,0,11,6,4,0,5,2] [] [] t137878 = true := by
  dsimp only [t137878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172398_ok,t172399_ok,t172400_ok,t172401_ok]
  decide +kernel
def t137877 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t137877_ok : checkTreeNode 12 85 12 [1,8,0,3,11,0,6,4,0,5,2] [] [] t137877 = true := by
  decide +kernel
def t137876 : CertTree := (.branch false t172394 [(4,t172395),(5,t172396),(8,t172397)])
theorem t137876_ok : checkTreeNode 12 85 12 [1,8,11,3,0,0,6,4,0,5,2] [] [] t137876 = true := by
  dsimp only [t137876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172394_ok,t172395_ok,t172396_ok,t172397_ok]
  decide +kernel
def t137875 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137875_ok : checkTreeNode 12 85 12 [1,8,0,3,0,0,6,4,0,5,2] [11] [] t137875 = true := by
  decide +kernel
def t137874 : CertTree := (.conflictDup 5 8 8 11)
theorem t137874_ok : checkTreeNode 12 85 12 [1,9,0,3,0,6,8,4,11,5,2] [] [] t137874 = true := by
  decide +kernel
def t137873 : CertTree := (.conflictDup 3 5 5 7)
theorem t137873_ok : checkTreeNode 12 85 12 [1,9,0,3,11,6,8,4,0,5,2] [] [] t137873 = true := by
  decide +kernel
def t137872 : CertTree := (.conflictDup 2 4 5 7)
theorem t137872_ok : checkTreeNode 12 85 12 [1,9,11,3,0,6,8,4,0,5,2] [] [] t137872 = true := by
  decide +kernel
def t137871 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137871_ok : checkTreeNode 12 85 12 [1,9,0,3,0,6,8,4,0,5,2] [11] [] t137871 = true := by
  decide +kernel
def t137870 : CertTree := (.branch false t172390 [(2,t172391),(6,t172392),(8,t172393)])
theorem t137870_ok : checkTreeNode 12 85 12 [1,9,0,3,8,6,0,4,0,5,2] [] [] t137870 = true := by
  dsimp only [t137870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172390_ok,t172391_ok,t172392_ok,t172393_ok]
  decide +kernel
def t137869 : CertTree := (.conflictDup 5 7 8 11)
theorem t137869_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,11,4,10,5,2] [] [] t137869 = true := by
  decide +kernel
def t137868 : CertTree := (.conflictDup 4 6 8 11)
theorem t137868_ok : checkTreeNode 12 85 12 [1,8,0,3,11,6,0,4,10,5,2] [] [] t137868 = true := by
  decide +kernel
def t137867 : CertTree := (.conflictDup 1 3 7 10)
theorem t137867_ok : checkTreeNode 12 85 12 [1,8,11,3,0,6,0,4,10,5,2] [] [] t137867 = true := by
  decide +kernel
def t137866 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137866_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,0,4,10,5,2] [11] [] t137866 = true := by
  decide +kernel
def t137865 : CertTree := (.conflictDup 5 7 8 10)
theorem t137865_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,10,4,11,5,2] [] [] t137865 = true := by
  decide +kernel
def t137864 : CertTree := (.conflictDup 3 5 6 8)
theorem t137864_ok : checkTreeNode 12 85 12 [1,8,0,3,11,6,10,4,0,5,2] [] [] t137864 = true := by
  decide +kernel
def t137863 : CertTree := (.conflictDup 2 4 6 8)
theorem t137863_ok : checkTreeNode 12 85 12 [1,8,11,3,0,6,10,4,0,5,2] [] [] t137863 = true := by
  decide +kernel
def t137862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137862_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,10,4,0,5,2] [11] [] t137862 = true := by
  decide +kernel
def t137861 : CertTree := (.conflictDup 4 6 8 10)
theorem t137861_ok : checkTreeNode 12 85 12 [1,8,0,3,10,6,0,4,11,5,2] [] [] t137861 = true := by
  decide +kernel
def t137860 : CertTree := (.branch false t172387 [(2,t172388),(8,t172389)])
theorem t137860_ok : checkTreeNode 12 85 12 [1,8,0,3,10,6,11,4,0,5,2] [] [] t137860 = true := by
  dsimp only [t137860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172387_ok,t172388_ok,t172389_ok]
  decide +kernel
def t137859 : CertTree := (.conflictDup 1 3 3 6)
theorem t137859_ok : checkTreeNode 12 85 12 [1,8,11,3,10,6,0,4,0,5,2] [] [] t137859 = true := by
  decide +kernel
def t137858 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137858_ok : checkTreeNode 12 85 12 [1,8,0,3,10,6,0,4,0,5,2] [11] [] t137858 = true := by
  decide +kernel
def t137857 : CertTree := (.conflictDup 1 3 8 11)
theorem t137857_ok : checkTreeNode 12 85 12 [1,8,10,3,0,6,0,4,11,5,2] [] [] t137857 = true := by
  decide +kernel
def t137856 : CertTree := (.conflictDup 1 4 5 8)
theorem t137856_ok : checkTreeNode 12 85 12 [1,8,10,3,0,6,11,4,0,5,2] [] [] t137856 = true := by
  decide +kernel
def t137855 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t137855_ok : checkTreeNode 12 85 12 [1,8,10,3,11,6,0,4,0,5,2] [] [] t137855 = true := by
  decide +kernel
def t137854 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t137854_ok : checkTreeNode 12 85 12 [1,8,10,3,0,6,0,4,0,5,2] [11] [] t137854 = true := by
  decide +kernel
def t137853 : CertTree := (.branch false t172383 [(2,t172384),(6,t172385),(8,t172386)])
theorem t137853_ok : checkTreeNode 12 85 12 [1,10,0,3,6,8,0,4,0,5,2] [] [] t137853 = true := by
  dsimp only [t137853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172383_ok,t172384_ok,t172385_ok,t172386_ok]
  decide +kernel
def t137852 : CertTree := (.conflictDup 5 7 8 11)
theorem t137852_ok : checkTreeNode 12 85 12 [1,0,6,3,0,10,8,4,11,5,2] [] [] t137852 = true := by
  decide +kernel
def t137851 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25261a3082)] [])
theorem t137851_ok : checkTreeNode 12 85 12 [1,0,6,3,11,10,8,4,0,5,2] [] [] t137851 = true := by
  decide +kernel
def t137850 : CertTree := (.conflictDup 0 2 6 8)
theorem t137850_ok : checkTreeNode 12 85 12 [1,11,6,3,0,10,8,4,0,5,2] [] [] t137850 = true := by
  decide +kernel
def t137849 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137849_ok : checkTreeNode 12 85 12 [1,0,6,3,0,10,8,4,0,5,2] [11] [] t137849 = true := by
  decide +kernel
def t99304 : CertTree := (.branch false t137875 [(2,t137876),(4,t137877),(5,t137878),(8,t137879)])
theorem t99304_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,6,4,0,5,2] [] [] t99304 = true := by
  dsimp only [t99304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137875_ok,t137876_ok,t137877_ok,t137878_ok,t137879_ok]
  decide +kernel
def t99303 : CertTree := (.branch false t137871 [(2,t137872),(4,t137873),(8,t137874)])
theorem t99303_ok : checkTreeNode 12 85 11 [1,9,0,3,0,6,8,4,0,5,2] [] [] t99303 = true := by
  dsimp only [t99303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137871_ok,t137872_ok,t137873_ok,t137874_ok]
  decide +kernel
def t99302 : CertTree := (.advance 3 5 t137870)
theorem t99302_ok : checkTreeNode 12 85 11 [1,9,0,3,8,6,0,4,0,5,2] [] [] t99302 = true := by
  dsimp only [t99302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137870_ok]
  decide +kernel
def t99301 : CertTree := (.conflictDup 5 7 8 10)
theorem t99301_ok : checkTreeNode 12 85 11 [1,0,8,3,0,6,9,4,10,5,2] [] [] t99301 = true := by
  decide +kernel
def t99300 : CertTree := (.conflictDup 3 5 6 8)
theorem t99300_ok : checkTreeNode 12 85 11 [1,0,8,3,10,6,9,4,0,5,2] [] [] t99300 = true := by
  decide +kernel
def t99299 : CertTree := (.conflictDup 0 3 5 8)
theorem t99299_ok : checkTreeNode 12 85 11 [1,10,8,3,0,6,9,4,0,5,2] [] [] t99299 = true := by
  decide +kernel
def t99298 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99298_ok : checkTreeNode 12 85 11 [1,0,8,3,0,6,9,4,0,5,2] [10] [] t99298 = true := by
  decide +kernel
def t99297 : CertTree := (.branch false t137866 [(2,t137867),(4,t137868),(6,t137869)])
theorem t99297_ok : checkTreeNode 12 85 11 [1,8,0,3,0,6,0,4,10,5,2] [] [] t99297 = true := by
  dsimp only [t99297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137866_ok,t137867_ok,t137868_ok,t137869_ok]
  decide +kernel
def t99296 : CertTree := (.branch false t137862 [(2,t137863),(4,t137864),(8,t137865)])
theorem t99296_ok : checkTreeNode 12 85 11 [1,8,0,3,0,6,10,4,0,5,2] [] [] t99296 = true := by
  dsimp only [t99296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137862_ok,t137863_ok,t137864_ok,t137865_ok]
  decide +kernel
def t99295 : CertTree := (.branch false t137858 [(2,t137859),(6,t137860),(8,t137861)])
theorem t99295_ok : checkTreeNode 12 85 11 [1,8,0,3,10,6,0,4,0,5,2] [] [] t99295 = true := by
  dsimp only [t99295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137858_ok,t137859_ok,t137860_ok,t137861_ok]
  decide +kernel
def t99294 : CertTree := (.branch false t137854 [(4,t137855),(6,t137856),(8,t137857)])
theorem t99294_ok : checkTreeNode 12 85 11 [1,8,10,3,0,6,0,4,0,5,2] [] [] t99294 = true := by
  dsimp only [t99294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137854_ok,t137855_ok,t137856_ok,t137857_ok]
  decide +kernel
def t99293 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99293_ok : checkTreeNode 12 85 11 [1,8,0,3,0,6,0,4,0,5,2] [10] [] t99293 = true := by
  decide +kernel
def t99292 : CertTree := (.conflictDup 3 6 8 11)
theorem t99292_ok : checkTreeNode 12 85 11 [1,0,0,3,6,8,0,4,10,5,2] [] [] t99292 = true := by
  decide +kernel
def t99291 : CertTree := (.conflictDup 4 6 6 8)
theorem t99291_ok : checkTreeNode 12 85 11 [1,0,0,3,6,8,10,4,0,5,2] [] [] t99291 = true := by
  decide +kernel
def t99290 : CertTree := (.dual 9998 [(333,p 0x2e5a505c939841ca1ce4162882),(667,p 0x172d282641cc1ce5122082),(333,p 0x172d282241cc1ce5122082),(667,p 0x1ce70a1082)] [])
theorem t99290_ok : checkTreeNode 12 85 11 [1,0,10,3,6,8,0,4,0,5,2] [] [] t99290 = true := by
  decide +kernel
def t99289 : CertTree := (.advance 0 2 t137853)
theorem t99289_ok : checkTreeNode 12 85 11 [1,10,0,3,6,8,0,4,0,5,2] [] [] t99289 = true := by
  dsimp only [t99289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137853_ok]
  decide +kernel
def t99288 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t99288_ok : checkTreeNode 12 85 11 [1,0,0,3,6,8,0,4,0,5,2] [10] [] t99288 = true := by
  decide +kernel
def t99287 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t99287_ok : checkTreeNode 12 85 11 [1,0,6,3,0,0,8,4,10,5,2] [] [] t99287 = true := by
  decide +kernel
def t99286 : CertTree := (.branch false t137849 [(1,t137850),(4,t137851),(8,t137852)])
theorem t99286_ok : checkTreeNode 12 85 11 [1,0,6,3,0,10,8,4,0,5,2] [] [] t99286 = true := by
  dsimp only [t99286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137849_ok,t137850_ok,t137851_ok,t137852_ok]
  decide +kernel
def t99285 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t99285_ok : checkTreeNode 12 85 11 [1,0,6,3,10,0,8,4,0,5,2] [] [] t99285 = true := by
  decide +kernel
def t99284 : CertTree := (.dual 10003 [(1429,p 0x172d281293913462902946),(2857,p 0x1a294a)] [])
theorem t99284_ok : checkTreeNode 12 85 11 [1,10,6,3,0,0,8,4,0,5,2] [] [] t99284 = true := by
  decide +kernel
def t99283 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t99283_ok : checkTreeNode 12 85 11 [1,0,6,3,0,0,8,4,0,5,2] [10] [] t99283 = true := by
  decide +kernel
def t61390 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61390_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,6,4,9,5,2] [] [] t61390 = true := by
  decide +kernel
def t61389 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t61389_ok : checkTreeNode 12 85 10 [1,0,8,3,0,9,6,4,0,5,2] [] [] t61389 = true := by
  decide +kernel
def t61388 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t61388_ok : checkTreeNode 12 85 10 [1,0,8,3,9,0,6,4,0,5,2] [] [] t61388 = true := by
  decide +kernel
def t61387 : CertTree := (.conflictDup 0 2 6 8)
theorem t61387_ok : checkTreeNode 12 85 10 [1,9,8,3,0,0,6,4,0,5,2] [] [] t61387 = true := by
  decide +kernel
def t61386 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61386_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,6,4,0,5,2] [9] [] t61386 = true := by
  decide +kernel
def t61385 : CertTree := (.advance 6 8 t99304)
theorem t61385_ok : checkTreeNode 12 85 10 [1,8,0,3,0,0,6,4,0,5,2] [] [] t61385 = true := by
  dsimp only [t61385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99304_ok]
  decide +kernel
def t61384 : CertTree := (.conflictDup 5 7 8 10)
theorem t61384_ok : checkTreeNode 12 85 10 [1,0,0,3,0,6,8,4,9,5,2] [] [] t61384 = true := by
  decide +kernel
def t61383 : CertTree := (.conflictDup 3 5 6 8)
theorem t61383_ok : checkTreeNode 12 85 10 [1,0,0,3,9,6,8,4,0,5,2] [] [] t61383 = true := by
  decide +kernel
def t61382 : CertTree := (.conflictDup 2 4 6 8)
theorem t61382_ok : checkTreeNode 12 85 10 [1,0,9,3,0,6,8,4,0,5,2] [] [] t61382 = true := by
  decide +kernel
def t61381 : CertTree := (.advance 0 2 t99303)
theorem t61381_ok : checkTreeNode 12 85 10 [1,9,0,3,0,6,8,4,0,5,2] [] [] t61381 = true := by
  dsimp only [t61381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99303_ok]
  decide +kernel
def t61380 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61380_ok : checkTreeNode 12 85 10 [1,0,0,3,0,6,8,4,0,5,2] [9] [] t61380 = true := by
  decide +kernel
def t61379 : CertTree := (.conflictDup 4 6 8 10)
theorem t61379_ok : checkTreeNode 12 85 10 [1,0,0,3,8,6,0,4,9,5,2] [] [] t61379 = true := by
  decide +kernel
def t61378 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t61378_ok : checkTreeNode 12 85 10 [1,0,0,3,8,6,9,4,0,5,2] [] [] t61378 = true := by
  decide +kernel
def t61377 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61377_ok : checkTreeNode 12 85 10 [1,0,9,3,8,6,0,4,0,5,2] [] [] t61377 = true := by
  decide +kernel
def t61376 : CertTree := (.advance 0 2 t99302)
theorem t61376_ok : checkTreeNode 12 85 10 [1,9,0,3,8,6,0,4,0,5,2] [] [] t61376 = true := by
  dsimp only [t61376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99302_ok]
  decide +kernel
def t61375 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t61375_ok : checkTreeNode 12 85 10 [1,0,0,3,8,6,0,4,0,5,2] [9] [] t61375 = true := by
  decide +kernel
def t61374 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t61374_ok : checkTreeNode 12 85 10 [1,0,8,3,0,6,0,4,9,5,2] [] [] t61374 = true := by
  decide +kernel
def t61373 : CertTree := (.branch false t99298 [(1,t99299),(4,t99300),(8,t99301)])
theorem t61373_ok : checkTreeNode 12 85 10 [1,0,8,3,0,6,9,4,0,5,2] [] [] t61373 = true := by
  dsimp only [t61373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99298_ok,t99299_ok,t99300_ok,t99301_ok]
  decide +kernel
def t61372 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61372_ok : checkTreeNode 12 85 10 [1,0,8,3,9,6,0,4,0,5,2] [] [] t61372 = true := by
  decide +kernel
def t61371 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t61371_ok : checkTreeNode 12 85 10 [1,9,8,3,0,6,0,4,0,5,2] [] [] t61371 = true := by
  decide +kernel
def t61370 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61370_ok : checkTreeNode 12 85 10 [1,0,8,3,0,6,0,4,0,5,2] [9] [] t61370 = true := by
  decide +kernel
def t61369 : CertTree := (.branch false t99293 [(2,t99294),(4,t99295),(6,t99296),(8,t99297)])
theorem t61369_ok : checkTreeNode 12 85 10 [1,8,0,3,0,6,0,4,0,5,2] [] [] t61369 = true := by
  dsimp only [t61369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99293_ok,t99294_ok,t99295_ok,t99296_ok,t99297_ok]
  decide +kernel
def t61368 : CertTree := (.branch false t99288 [(1,t99289),(2,t99290),(6,t99291),(8,t99292)])
theorem t61368_ok : checkTreeNode 12 85 10 [1,0,0,3,6,8,0,4,0,5,2] [] [] t61368 = true := by
  dsimp only [t61368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99288_ok,t99289_ok,t99290_ok,t99291_ok,t99292_ok]
  decide +kernel
def t61367 : CertTree := (.branch false t99283 [(1,t99284),(4,t99285),(5,t99286),(8,t99287)])
theorem t61367_ok : checkTreeNode 12 85 10 [1,0,6,3,0,0,8,4,0,5,2] [] [] t61367 = true := by
  dsimp only [t61367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99283_ok,t99284_ok,t99285_ok,t99286_ok,t99287_ok]
  decide +kernel
def t32607 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32607_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,6,4,8,5,2] [] [] t32607 = true := by
  decide +kernel
def t32606 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t32606_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,6,4,0,5,2] [] [] t32606 = true := by
  decide +kernel
def t32605 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t32605_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,6,4,0,5,2] [] [] t32605 = true := by
  decide +kernel
def t32604 : CertTree := (.branch false t61386 [(1,t61387),(4,t61388),(5,t61389),(8,t61390)])
theorem t32604_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,6,4,0,5,2] [] [] t32604 = true := by
  dsimp only [t32604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61386_ok,t61387_ok,t61388_ok,t61389_ok,t61390_ok]
  decide +kernel
def t32603 : CertTree := (.advance 0 2 t61385)
theorem t32603_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,6,4,0,5,2] [] [] t32603 = true := by
  dsimp only [t32603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61385_ok]
  decide +kernel
def t32602 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32602_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,6,4,0,5,2] [8] [] t32602 = true := by
  decide +kernel
def t32601 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t32601_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,0,4,8,5,2] [] [] t32601 = true := by
  decide +kernel
def t32600 : CertTree := (.branch false t61380 [(1,t61381),(2,t61382),(4,t61383),(8,t61384)])
theorem t32600_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,8,4,0,5,2] [] [] t32600 = true := by
  dsimp only [t32600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61380_ok,t61381_ok,t61382_ok,t61383_ok,t61384_ok]
  decide +kernel
def t32599 : CertTree := (.branch false t61375 [(1,t61376),(2,t61377),(6,t61378),(8,t61379)])
theorem t32599_ok : checkTreeNode 12 85 9 [1,0,0,3,8,6,0,4,0,5,2] [] [] t32599 = true := by
  dsimp only [t32599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61375_ok,t61376_ok,t61377_ok,t61378_ok,t61379_ok]
  decide +kernel
def t32598 : CertTree := (.branch false t61370 [(1,t61371),(4,t61372),(6,t61373),(8,t61374)])
theorem t32598_ok : checkTreeNode 12 85 9 [1,0,8,3,0,6,0,4,0,5,2] [] [] t32598 = true := by
  dsimp only [t32598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61370_ok,t61371_ok,t61372_ok,t61373_ok,t61374_ok]
  decide +kernel
def t32597 : CertTree := (.advance 0 2 t61369)
theorem t32597_ok : checkTreeNode 12 85 9 [1,8,0,3,0,6,0,4,0,5,2] [] [] t32597 = true := by
  dsimp only [t32597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61369_ok]
  decide +kernel
def t32596 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t32596_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,0,4,0,5,2] [8] [] t32596 = true := by
  decide +kernel
def t32595 : CertTree := (.dual 40 [(1,p 0x2e99062873106962882),(4,p 0x2688e62863105922082),(1,p 0x2268c628631048a1082),(3,p 0xf18c60a1082)] [])
theorem t32595_ok : checkTreeNode 12 85 9 [1,0,0,3,6,0,0,4,8,5,2] [] [] t32595 = true := by
  decide +kernel
def t32594 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t32594_ok : checkTreeNode 12 85 9 [1,0,0,3,6,0,8,4,0,5,2] [] [] t32594 = true := by
  decide +kernel
def t32593 : CertTree := (.advance 3 5 t61368)
theorem t32593_ok : checkTreeNode 12 85 9 [1,0,0,3,6,8,0,4,0,5,2] [] [] t32593 = true := by
  dsimp only [t32593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61368_ok]
  decide +kernel
def t32592 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32592_ok : checkTreeNode 12 85 9 [1,0,8,3,6,0,0,4,0,5,2] [] [] t32592 = true := by
  decide +kernel
def t32591 : CertTree := (.conflictDup 0 2 3 5)
theorem t32591_ok : checkTreeNode 12 85 9 [1,8,0,3,6,0,0,4,0,5,2] [] [] t32591 = true := by
  decide +kernel
def t32590 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t32590_ok : checkTreeNode 12 85 9 [1,0,0,3,6,0,0,4,0,5,2] [8] [] t32590 = true := by
  decide +kernel
def t32589 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t32589_ok : checkTreeNode 12 85 9 [1,0,6,3,0,0,0,4,8,5,2] [] [] t32589 = true := by
  decide +kernel
def t32588 : CertTree := (.advance 2 4 t61367)
theorem t32588_ok : checkTreeNode 12 85 9 [1,0,6,3,0,0,8,4,0,5,2] [] [] t32588 = true := by
  dsimp only [t32588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61367_ok]
  decide +kernel
def t32587 : CertTree := (.dual 10000 [(263,p 0xb96941724e62241481ca3162882),(790,p 0xb96941120e61a314814a3122082),(526,p 0xb94941120e61a314814a3122082),(1316,p 0x39ce)] [])
theorem t32587_ok : checkTreeNode 12 85 9 [1,0,6,3,0,8,0,4,0,5,2] [] [] t32587 = true := by
  decide +kernel
def t32586 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32586_ok : checkTreeNode 12 85 9 [1,0,6,3,8,0,0,4,0,5,2] [] [] t32586 = true := by
  decide +kernel
def t32585 : CertTree := (.conflictDup 0 2 2 4)
theorem t32585_ok : checkTreeNode 12 85 9 [1,8,6,3,0,0,0,4,0,5,2] [] [] t32585 = true := by
  decide +kernel
def t32584 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t32584_ok : checkTreeNode 12 85 9 [1,0,6,3,0,0,0,4,0,5,2] [8] [] t32584 = true := by
  decide +kernel
def t16340 : CertTree := (.branch false t32602 [(1,t32603),(2,t32604),(4,t32605),(5,t32606),(8,t32607)])
theorem t16340_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,6,4,0,5,2] [] [] t16340 = true := by
  dsimp only [t16340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32602_ok,t32603_ok,t32604_ok,t32605_ok,t32606_ok,t32607_ok]
  decide +kernel
def t16339 : CertTree := (.branch false t32596 [(1,t32597),(2,t32598),(4,t32599),(6,t32600),(8,t32601)])
theorem t16339_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,0,4,0,5,2] [] [] t16339 = true := by
  dsimp only [t16339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32596_ok,t32597_ok,t32598_ok,t32599_ok,t32600_ok,t32601_ok]
  decide +kernel
def t16338 : CertTree := (.branch false t32590 [(1,t32591),(2,t32592),(5,t32593),(6,t32594),(8,t32595)])
theorem t16338_ok : checkTreeNode 12 85 8 [1,0,0,3,6,0,0,4,0,5,2] [] [] t16338 = true := by
  dsimp only [t16338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32590_ok,t32591_ok,t32592_ok,t32593_ok,t32594_ok,t32595_ok]
  decide +kernel
def t16337 : CertTree := (.branch false t32584 [(1,t32585),(4,t32586),(5,t32587),(6,t32588),(8,t32589)])
theorem t16337_ok : checkTreeNode 12 85 8 [1,0,6,3,0,0,0,4,0,5,2] [] [] t16337 = true := by
  dsimp only [t16337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32584_ok,t32585_ok,t32586_ok,t32587_ok,t32588_ok,t32589_ok]
  decide +kernel
def t7575 : CertTree := (.dual 10004 [(152,p 0x5d34472906922082),(1212,p 0x4d13c62905922082),(151,p 0x44d34629048a1082),(758,p 0x3cd14a50a1082)] [])
theorem t7575_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,4,6,5,2] [] [] t7575 = true := by
  decide +kernel
def t7574 : CertTree := (.advance 9 11 t16340)
theorem t7574_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,6,4,0,5,2] [] [] t7574 = true := by
  dsimp only [t7574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16340_ok]
  decide +kernel
def t7573 : CertTree := (.advance 9 11 t16339)
theorem t7573_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,0,4,0,5,2] [] [] t7573 = true := by
  dsimp only [t7573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16339_ok]
  decide +kernel
def t7572 : CertTree := (.advance 9 11 t16338)
theorem t7572_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,0,4,0,5,2] [] [] t7572 = true := by
  dsimp only [t7572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16338_ok]
  decide +kernel
def t7571 : CertTree := (.advance 9 11 t16337)
theorem t7571_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,0,4,0,5,2] [] [] t7571 = true := by
  dsimp only [t7571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16337_ok]
  decide +kernel
def t7570 : CertTree := (.conflictDup 0 2 9 11)
theorem t7570_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,0,4,0,5,2] [] [] t7570 = true := by
  decide +kernel
def t7569 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t7569_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,4,0,5,2] [6] [] t7569 = true := by
  decide +kernel
def t2937 : CertTree := (.dual 48 [(2,p 0xb96a4975d34472906962882),(1,p 0xb96a4974d13c62905922082),(2,p 0xb96a4974513c62904922082),(3,p 0xb96a49144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t2937_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,0,4,0,2] [5] [] t2937 = true := by
  decide +kernel
def t2936 : CertTree := (.branch false t7569 [(1,t7570),(2,t7571),(4,t7572),(5,t7573),(6,t7574),(8,t7575)])
theorem t2936_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,4,0,5,2] [] [] t2936 = true := by
  dsimp only [t2936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7569_ok,t7570_ok,t7571_ok,t7572_ok,t7573_ok,t7574_ok,t7575_ok]
  decide +kernel
end Pure12L85
