import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186774 : CertTree := (.conflictDup 3 6 7 9)
theorem t186774_ok : checkTreeNode 12 85 14 [1,2,0,6,10,5,9,13,8,4,7] [] [] t186774 = true := by
  decide +kernel
def t186773 : CertTree := (.conflictDup 2 4 8 11)
theorem t186773_ok : checkTreeNode 12 85 14 [1,2,13,6,10,5,9,0,8,4,7] [] [] t186773 = true := by
  decide +kernel
def t186772 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186772_ok : checkTreeNode 12 85 14 [1,2,0,6,10,5,9,0,8,4,7] [13] [] t186772 = true := by
  decide +kernel
def t186771 : CertTree := (.conflictDup 5 7 7 9)
theorem t186771_ok : checkTreeNode 12 85 14 [1,2,0,6,9,5,13,10,8,4,7] [] [] t186771 = true := by
  decide +kernel
def t186770 : CertTree := (.conflictDup 2 4 8 11)
theorem t186770_ok : checkTreeNode 12 85 14 [1,2,13,6,9,5,0,10,8,4,7] [] [] t186770 = true := by
  decide +kernel
def t186769 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186769_ok : checkTreeNode 12 85 14 [1,2,0,6,9,5,0,10,8,4,7] [13] [] t186769 = true := by
  decide +kernel
def t158026 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158026_ok : checkTreeNode 12 85 13 [1,2,0,9,0,5,8,12,6,4,7] [] [] t158026 = true := by
  decide +kernel
def t158025 : CertTree := (.conflictDup 4 6 8 11)
theorem t158025_ok : checkTreeNode 12 85 13 [1,2,0,9,12,5,8,0,6,4,7] [] [] t158025 = true := by
  decide +kernel
def t158024 : CertTree := (.dual 10002 [(1429,p 0x2e420e21061e3148),(1428,p 0x8420314a)] [])
theorem t158024_ok : checkTreeNode 12 85 13 [1,2,12,9,0,5,8,0,6,4,7] [] [] t158024 = true := by
  decide +kernel
def t158023 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158023_ok : checkTreeNode 12 85 13 [1,2,0,9,0,5,8,0,6,4,7] [12] [] t158023 = true := by
  decide +kernel
def t158022 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t158022_ok : checkTreeNode 12 85 13 [1,2,0,8,0,5,9,12,6,4,7] [] [] t158022 = true := by
  decide +kernel
def t158021 : CertTree := (.conflictDup 4 6 8 11)
theorem t158021_ok : checkTreeNode 12 85 13 [1,2,0,8,12,5,9,0,6,4,7] [] [] t158021 = true := by
  decide +kernel
def t158020 : CertTree := (.conflictDup 1 3 5 7)
theorem t158020_ok : checkTreeNode 12 85 13 [1,2,12,8,0,5,9,0,6,4,7] [] [] t158020 = true := by
  decide +kernel
def t158019 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158019_ok : checkTreeNode 12 85 13 [1,2,0,8,0,5,9,0,6,4,7] [12] [] t158019 = true := by
  decide +kernel
def t158018 : CertTree := (.conflictDup 3 5 5 7)
theorem t158018_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,12,6,10,4,7] [] [] t158018 = true := by
  decide +kernel
def t158017 : CertTree := (.conflictDup 2 4 8 11)
theorem t158017_ok : checkTreeNode 12 85 13 [1,2,12,9,8,5,0,6,10,4,7] [] [] t158017 = true := by
  decide +kernel
def t158016 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158016_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,0,6,10,4,7] [12] [] t158016 = true := by
  decide +kernel
def t158015 : CertTree := (.branch false t186772 [(2,t186773),(7,t186774)])
theorem t158015_ok : checkTreeNode 12 85 13 [1,2,0,6,10,5,9,0,8,4,7] [] [] t158015 = true := by
  dsimp only [t158015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186772_ok,t186773_ok,t186774_ok]
  decide +kernel
def t158014 : CertTree := (.branch false t186769 [(2,t186770),(6,t186771)])
theorem t158014_ok : checkTreeNode 12 85 13 [1,2,0,6,9,5,0,10,8,4,7] [] [] t158014 = true := by
  dsimp only [t158014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186769_ok,t186770_ok,t186771_ok]
  decide +kernel
def t118276 : CertTree := (.branch false t158023 [(2,t158024),(4,t158025),(7,t158026)])
theorem t118276_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,8,0,6,4,7] [] [] t118276 = true := by
  dsimp only [t118276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158023_ok,t158024_ok,t158025_ok,t158026_ok]
  decide +kernel
def t118275 : CertTree := (.branch false t158019 [(2,t158020),(4,t158021),(7,t158022)])
theorem t118275_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,9,0,6,4,7] [] [] t118275 = true := by
  dsimp only [t118275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158019_ok,t158020_ok,t158021_ok,t158022_ok]
  decide +kernel
def t118274 : CertTree := (.branch false t158016 [(2,t158017),(6,t158018)])
theorem t118274_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,0,6,10,4,7] [] [] t118274 = true := by
  dsimp only [t118274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158016_ok,t158017_ok,t158018_ok]
  decide +kernel
def t118273 : CertTree := (.advance 8 10 t158015)
theorem t118273_ok : checkTreeNode 12 85 12 [1,2,0,6,10,5,9,0,8,4,7] [] [] t118273 = true := by
  dsimp only [t118273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158015_ok]
  decide +kernel
def t118272 : CertTree := (.advance 8 10 t158014)
theorem t118272_ok : checkTreeNode 12 85 12 [1,2,0,6,9,5,0,10,8,4,7] [] [] t118272 = true := by
  dsimp only [t118272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158014_ok]
  decide +kernel
def t80747 : CertTree := (.advance 9 11 t118276)
theorem t80747_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,8,0,6,4,7] [] [] t80747 = true := by
  dsimp only [t80747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118276_ok]
  decide +kernel
def t80746 : CertTree := (.advance 9 11 t118275)
theorem t80746_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,0,6,4,7] [] [] t80746 = true := by
  dsimp only [t80746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118275_ok]
  decide +kernel
def t80745 : CertTree := (.advance 9 11 t118274)
theorem t80745_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,0,6,10,4,7] [] [] t80745 = true := by
  dsimp only [t80745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118274_ok]
  decide +kernel
def t80744 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80744_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,10,6,0,4,7] [] [] t80744 = true := by
  decide +kernel
def t80743 : CertTree := (.conflictDup 0 3 4 6)
theorem t80743_ok : checkTreeNode 12 85 11 [1,2,10,9,8,5,0,6,0,4,7] [] [] t80743 = true := by
  decide +kernel
def t80742 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80742_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,0,6,0,4,7] [10] [] t80742 = true := by
  decide +kernel
def t80741 : CertTree := (.conflictDup 4 6 8 10)
theorem t80741_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,6,10,4,7] [] [] t80741 = true := by
  decide +kernel
def t80740 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80740_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,10,6,0,4,7] [] [] t80740 = true := by
  decide +kernel
def t80739 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80739_ok : checkTreeNode 12 85 11 [1,2,10,8,9,5,0,6,0,4,7] [] [] t80739 = true := by
  decide +kernel
def t80738 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80738_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,6,0,4,7] [10] [] t80738 = true := by
  decide +kernel
def t80737 : CertTree := (.conflictDup 6 8 8 11)
theorem t80737_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,10,8,4,7] [] [] t80737 = true := by
  decide +kernel
def t80736 : CertTree := (.advance 9 11 t118273)
theorem t80736_ok : checkTreeNode 12 85 11 [1,2,0,6,10,5,9,0,8,4,7] [] [] t80736 = true := by
  dsimp only [t80736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118273_ok]
  decide +kernel
def t80735 : CertTree := (.conflictDup 0 4 8 11)
theorem t80735_ok : checkTreeNode 12 85 11 [1,2,10,6,0,5,9,0,8,4,7] [] [] t80735 = true := by
  decide +kernel
def t80734 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80734_ok : checkTreeNode 12 85 11 [1,2,0,6,0,5,9,0,8,4,7] [10] [] t80734 = true := by
  decide +kernel
def t80733 : CertTree := (.advance 9 11 t118272)
theorem t80733_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,0,10,8,4,7] [] [] t80733 = true := by
  dsimp only [t80733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118272_ok]
  decide +kernel
def t80732 : CertTree := (.conflictDup 3 5 5 7)
theorem t80732_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,10,0,8,4,7] [] [] t80732 = true := by
  decide +kernel
def t80731 : CertTree := (.conflictDup 0 4 8 11)
theorem t80731_ok : checkTreeNode 12 85 11 [1,2,10,6,9,5,0,0,8,4,7] [] [] t80731 = true := by
  decide +kernel
def t80730 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80730_ok : checkTreeNode 12 85 11 [1,2,0,6,9,5,0,0,8,4,7] [10] [] t80730 = true := by
  decide +kernel
def t45087 : CertTree := (.conflictDup 6 8 8 11)
theorem t45087_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,9,6,4,7] [] [] t45087 = true := by
  decide +kernel
def t45086 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t45086_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,8,0,6,4,7] [] [] t45086 = true := by
  decide +kernel
def t45085 : CertTree := (.advance 8 10 t80747)
theorem t45085_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,8,0,6,4,7] [] [] t45085 = true := by
  dsimp only [t45085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80747_ok]
  decide +kernel
def t45084 : CertTree := (.conflictDup 1 3 9 11)
theorem t45084_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,8,0,6,4,7] [] [] t45084 = true := by
  decide +kernel
def t45083 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t45083_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,0,6,4,7] [9] [] t45083 = true := by
  decide +kernel
def t45082 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t45082_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,9,6,4,7] [] [] t45082 = true := by
  decide +kernel
def t45081 : CertTree := (.advance 8 10 t80746)
theorem t45081_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,0,6,4,7] [] [] t45081 = true := by
  dsimp only [t45081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80746_ok]
  decide +kernel
def t45080 : CertTree := (.conflictDup 3 5 8 11)
theorem t45080_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,0,6,4,7] [] [] t45080 = true := by
  decide +kernel
def t45079 : CertTree := (.conflictDup 1 3 9 11)
theorem t45079_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,0,6,4,7] [] [] t45079 = true := by
  decide +kernel
def t45078 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45078_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,0,6,4,7] [9] [] t45078 = true := by
  decide +kernel
def t45077 : CertTree := (.conflictDup 5 7 8 10)
theorem t45077_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,6,9,4,7] [] [] t45077 = true := by
  decide +kernel
def t45076 : CertTree := (.conflictDup 4 6 6 8)
theorem t45076_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,8,6,0,4,7] [] [] t45076 = true := by
  decide +kernel
def t45075 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t45075_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,8,6,0,4,7] [] [] t45075 = true := by
  decide +kernel
def t45074 : CertTree := (.conflictDup 1 3 9 11)
theorem t45074_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,8,6,0,4,7] [] [] t45074 = true := by
  decide +kernel
def t45073 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t45073_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,6,0,4,7] [9] [] t45073 = true := by
  decide +kernel
def t45072 : CertTree := (.conflictDup 4 6 8 10)
theorem t45072_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,0,6,9,4,7] [] [] t45072 = true := by
  decide +kernel
def t45071 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t45071_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,9,6,0,4,7] [] [] t45071 = true := by
  decide +kernel
def t45070 : CertTree := (.branch false t80742 [(2,t80743),(6,t80744),(8,t80745)])
theorem t45070_ok : checkTreeNode 12 85 10 [1,2,0,9,8,5,0,6,0,4,7] [] [] t45070 = true := by
  dsimp only [t45070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80742_ok,t80743_ok,t80744_ok,t80745_ok]
  decide +kernel
def t45069 : CertTree := (.conflictDup 1 3 9 11)
theorem t45069_ok : checkTreeNode 12 85 10 [1,2,9,0,8,5,0,6,0,4,7] [] [] t45069 = true := by
  decide +kernel
def t45068 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45068_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,0,6,0,4,7] [9] [] t45068 = true := by
  decide +kernel
def t45067 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t45067_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,6,9,4,7] [] [] t45067 = true := by
  decide +kernel
def t45066 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t45066_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,6,0,4,7] [] [] t45066 = true := by
  decide +kernel
def t45065 : CertTree := (.branch false t80738 [(2,t80739),(6,t80740),(8,t80741)])
theorem t45065_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,6,0,4,7] [] [] t45065 = true := by
  dsimp only [t45065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80738_ok,t80739_ok,t80740_ok,t80741_ok]
  decide +kernel
def t45064 : CertTree := (.conflictDup 1 3 9 11)
theorem t45064_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,6,0,4,7] [] [] t45064 = true := by
  decide +kernel
def t45063 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45063_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,6,0,4,7] [9] [] t45063 = true := by
  decide +kernel
def t45062 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t45062_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,9,8,4,7] [] [] t45062 = true := by
  decide +kernel
def t45061 : CertTree := (.branch false t80734 [(2,t80735),(4,t80736),(7,t80737)])
theorem t45061_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,9,0,8,4,7] [] [] t45061 = true := by
  dsimp only [t45061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80734_ok,t80735_ok,t80736_ok,t80737_ok]
  decide +kernel
def t45060 : CertTree := (.branch false t80730 [(2,t80731),(6,t80732),(7,t80733)])
theorem t45060_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,0,0,8,4,7] [] [] t45060 = true := by
  dsimp only [t45060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80730_ok,t80731_ok,t80732_ok,t80733_ok]
  decide +kernel
def t45059 : CertTree := (.conflictDup 1 3 9 11)
theorem t45059_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,0,0,8,4,7] [] [] t45059 = true := by
  decide +kernel
def t45058 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45058_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,0,8,4,7] [9] [] t45058 = true := by
  decide +kernel
def t45057 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t45057_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,8,9,4,7] [] [] t45057 = true := by
  decide +kernel
def t45056 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t45056_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,9,8,0,4,7] [] [] t45056 = true := by
  decide +kernel
def t45055 : CertTree := (.dual 10003 [(556,p 0x5cb4a0b94730839441c834618830c2),(555,p 0x2e5a5044839839ca24418820c2)] [])
theorem t45055_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,0,8,0,4,7] [] [] t45055 = true := by
  decide +kernel
def t45054 : CertTree := (.conflictDup 1 3 9 11)
theorem t45054_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,0,8,0,4,7] [] [] t45054 = true := by
  decide +kernel
def t45053 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45053_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,0,8,0,4,7] [9] [] t45053 = true := by
  decide +kernel
def t45052 : CertTree := (.conflictDup 5 7 8 10)
theorem t45052_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,0,9,4,7] [] [] t45052 = true := by
  decide +kernel
def t45051 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t45051_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,9,0,4,7] [] [] t45051 = true := by
  decide +kernel
def t45050 : CertTree := (.dual 9997 [(333,p 0x5d72d07148308414420834618830c2),(1000,p 0x1754841c420c24418820c2),(667,p 0x2a4210)] [])
theorem t45050_ok : checkTreeNode 12 85 10 [1,2,0,6,9,5,8,0,0,4,7] [] [] t45050 = true := by
  decide +kernel
def t45049 : CertTree := (.conflictDup 1 3 9 11)
theorem t45049_ok : checkTreeNode 12 85 10 [1,2,9,6,0,5,8,0,0,4,7] [] [] t45049 = true := by
  decide +kernel
def t45048 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45048_ok : checkTreeNode 12 85 10 [1,2,0,6,0,5,8,0,0,4,7] [9] [] t45048 = true := by
  decide +kernel
def t45047 : CertTree := (.conflictDup 4 6 8 10)
theorem t45047_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,0,9,4,7] [] [] t45047 = true := by
  decide +kernel
def t45046 : CertTree := (.dual 10003 [(556,p 0x5cb4a0b94730839441c834618830c2),(555,p 0x2e5a5044839839ca24418820c2)] [])
theorem t45046_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,9,0,4,7] [] [] t45046 = true := by
  decide +kernel
def t45045 : CertTree := (.conflictDup 3 5 5 7)
theorem t45045_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,9,0,0,4,7] [] [] t45045 = true := by
  decide +kernel
def t45044 : CertTree := (.conflictDup 1 3 9 11)
theorem t45044_ok : checkTreeNode 12 85 10 [1,2,9,6,8,5,0,0,0,4,7] [] [] t45044 = true := by
  decide +kernel
def t45043 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t45043_ok : checkTreeNode 12 85 10 [1,2,0,6,8,5,0,0,0,4,7] [9] [] t45043 = true := by
  decide +kernel
def t22862 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22862_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,8,6,4,7] [] [] t22862 = true := by
  decide +kernel
def t22861 : CertTree := (.branch false t45083 [(2,t45084),(3,t45085),(4,t45086),(7,t45087)])
theorem t22861_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,0,6,4,7] [] [] t22861 = true := by
  dsimp only [t22861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45083_ok,t45084_ok,t45085_ok,t45086_ok,t45087_ok]
  decide +kernel
def t22860 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t22860_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,0,6,4,7] [] [] t22860 = true := by
  decide +kernel
def t22859 : CertTree := (.branch false t45078 [(2,t45079),(4,t45080),(6,t45081),(7,t45082)])
theorem t22859_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,0,6,4,7] [] [] t22859 = true := by
  dsimp only [t22859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45078_ok,t45079_ok,t45080_ok,t45081_ok,t45082_ok]
  decide +kernel
def t22858 : CertTree := (.conflictDup 0 3 9 11)
theorem t22858_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,0,6,4,7] [] [] t22858 = true := by
  decide +kernel
def t22857 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22857_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,0,6,4,7] [8] [] t22857 = true := by
  decide +kernel
def t22856 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22856_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,6,8,4,7] [] [] t22856 = true := by
  decide +kernel
def t22855 : CertTree := (.branch false t45073 [(2,t45074),(3,t45075),(4,t45076),(8,t45077)])
theorem t22855_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,6,0,4,7] [] [] t22855 = true := by
  dsimp only [t22855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45073_ok,t45074_ok,t45075_ok,t45076_ok,t45077_ok]
  decide +kernel
def t22854 : CertTree := (.branch false t45068 [(2,t45069),(3,t45070),(6,t45071),(8,t45072)])
theorem t22854_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,6,0,4,7] [] [] t22854 = true := by
  dsimp only [t22854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45068_ok,t45069_ok,t45070_ok,t45071_ok,t45072_ok]
  decide +kernel
def t22853 : CertTree := (.branch false t45063 [(2,t45064),(4,t45065),(6,t45066),(8,t45067)])
theorem t22853_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,6,0,4,7] [] [] t22853 = true := by
  dsimp only [t22853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45063_ok,t45064_ok,t45065_ok,t45066_ok,t45067_ok]
  decide +kernel
def t22852 : CertTree := (.conflictDup 0 3 9 11)
theorem t22852_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,6,0,4,7] [] [] t22852 = true := by
  decide +kernel
def t22851 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22851_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,6,0,4,7] [8] [] t22851 = true := by
  decide +kernel
def t22850 : CertTree := (.branch false t45058 [(2,t45059),(4,t45060),(6,t45061),(7,t45062)])
theorem t22850_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,0,8,4,7] [] [] t22850 = true := by
  dsimp only [t22850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45058_ok,t45059_ok,t45060_ok,t45061_ok,t45062_ok]
  decide +kernel
def t22849 : CertTree := (.branch false t45053 [(2,t45054),(4,t45055),(6,t45056),(8,t45057)])
theorem t22849_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,8,0,4,7] [] [] t22849 = true := by
  dsimp only [t22849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45053_ok,t45054_ok,t45055_ok,t45056_ok,t45057_ok]
  decide +kernel
def t22848 : CertTree := (.branch false t45048 [(2,t45049),(4,t45050),(7,t45051),(8,t45052)])
theorem t22848_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,8,0,0,4,7] [] [] t22848 = true := by
  dsimp only [t22848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45048_ok,t45049_ok,t45050_ok,t45051_ok,t45052_ok]
  decide +kernel
def t22847 : CertTree := (.branch false t45043 [(2,t45044),(6,t45045),(7,t45046),(8,t45047)])
theorem t22847_ok : checkTreeNode 12 85 9 [1,2,0,6,8,5,0,0,0,4,7] [] [] t22847 = true := by
  dsimp only [t22847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45043_ok,t45044_ok,t45045_ok,t45046_ok,t45047_ok]
  decide +kernel
def t22846 : CertTree := (.conflictDup 0 3 9 11)
theorem t22846_ok : checkTreeNode 12 85 9 [1,2,8,6,0,5,0,0,0,4,7] [] [] t22846 = true := by
  decide +kernel
def t22845 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t22845_ok : checkTreeNode 12 85 9 [1,2,0,6,0,5,0,0,0,4,7] [8] [] t22845 = true := by
  decide +kernel
def t11084 : CertTree := (.branch false t22857 [(2,t22858),(3,t22859),(4,t22860),(6,t22861),(7,t22862)])
theorem t11084_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,6,4,7] [] [] t11084 = true := by
  dsimp only [t11084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22857_ok,t22858_ok,t22859_ok,t22860_ok,t22861_ok,t22862_ok]
  decide +kernel
def t11083 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t11083_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,7,6,4,0] [] [] t11083 = true := by
  decide +kernel
def t11082 : CertTree := (.dual 10000 [(1333,p 0x5cb5a85ad254941c420c3cd24418820c2),(667,p 0x2e5ad42d6926420e3cb1c318818c2),(667,p 0x172d6a162108)] [])
theorem t11082_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,0,6,4,0] [] [] t11082 = true := by
  decide +kernel
def t11081 : CertTree := (.dual 10003 [(435,p 0x5cb5a85ad25d728e614729134618830c2),(145,p 0x5cb5a85ad25d524e610728f34618830c2),(1014,p 0x2e5ad42d692678e730b1c318818c2)] [])
theorem t11081_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,0,6,4,0] [] [] t11081 = true := by
  decide +kernel
def t11080 : CertTree := (.dual 9997 [(333,p 0x5cb5a85ad25d728e622394834618830c2),(667,p 0x5cb5a85ad25d320e61e314824418820c2),(333,p 0x5cb5a85ad25511ce61e314824418820c2),(667,p 0x16b58739c294a)] [])
theorem t11080_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,0,6,4,0] [] [] t11080 = true := by
  decide +kernel
def t11079 : CertTree := (.conflictDup 0 3 8 10)
theorem t11079_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,0,6,4,0] [] [] t11079 = true := by
  decide +kernel
def t11078 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae49cc44f34518828c2),(1,p 0xb96b50b5a4ba641cc3cd2c418820c2),(2,p 0xb96b50b5a4ba241cc3cd24418820c2),(3,p 0xb96b50b5a48a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t11078_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,6,4,0] [7] [] t11078 = true := by
  decide +kernel
def t11077 : CertTree := (.branch false t22851 [(2,t22852),(3,t22853),(4,t22854),(6,t22855),(8,t22856)])
theorem t11077_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,6,0,4,7] [] [] t11077 = true := by
  dsimp only [t11077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22851_ok,t22852_ok,t22853_ok,t22854_ok,t22855_ok,t22856_ok]
  decide +kernel
def t11076 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t11076_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,6,7,4,0] [] [] t11076 = true := by
  decide +kernel
def t11075 : CertTree := (.dual 9999 [(476,p 0x5cb5a8b96940b49c524c44f34618830c2),(476,p 0x5cb5a8b94940a49c4a4c44d24418820c2),(477,p 0x5cb5a852523491c318818c2)] [])
theorem t11075_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,6,0,4,0] [] [] t11075 = true := by
  decide +kernel
def t11074 : CertTree := (.dual 10002 [(702,p 0x5cb5a8b96941728e612728f34618830c2),(175,p 0x2e5ad45ca4a088e730d1c318818c2),(351,p 0x2e5ad429290e73891c318818c2)] [])
theorem t11074_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,6,0,4,0] [] [] t11074 = true := by
  decide +kernel
def t11073 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t11073_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,6,0,4,0] [] [] t11073 = true := by
  decide +kernel
def t11072 : CertTree := (.dual 10000 [(1538,p 0x5cb5a8b94941120e61e68841842082102),(770,p 0x5cb5a8a9294111ce61a2108),(769,p 0xb5ac294a)] [])
theorem t11072_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,6,0,4,0] [] [] t11072 = true := by
  decide +kernel
def t11071 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t11071_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,6,0,4,0] [7] [] t11071 = true := by
  decide +kernel
def t11070 : CertTree := (.conflictDup 5 7 9 11)
theorem t11070_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,6,0,0,4,7] [] [] t11070 = true := by
  decide +kernel
def t11069 : CertTree := (.conflictDup 5 7 8 10)
theorem t11069_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,6,0,7,4,0] [] [] t11069 = true := by
  decide +kernel
def t11068 : CertTree := (.dual 9999 [(476,p 0x5cb5a8b96940b49c524c44f34618830c2),(476,p 0x5cb5a8b94940a49c4a4c44d24418820c2),(477,p 0x5cb5a852523491c318818c2)] [])
theorem t11068_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,6,7,0,4,0] [] [] t11068 = true := by
  decide +kernel
def t11067 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e250610828f34518828c2),(1,p 0x172d6a2e890838b1c318818c2)] [])
theorem t11067_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,6,0,0,4,0] [] [] t11067 = true := by
  decide +kernel
def t11066 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t11066_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,6,0,0,4,0] [] [] t11066 = true := by
  decide +kernel
def t11065 : CertTree := (.dual 9998 [(370,p 0x5cb5a8bae5a0e29062278e41872083902),(2963,p 0xb96b5152108162108),(1111,p 0x2e5ad42108162108)] [])
theorem t11065_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,6,0,0,4,0] [] [] t11065 = true := by
  decide +kernel
def t11064 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t11064_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,6,0,0,4,0] [7] [] t11064 = true := by
  decide +kernel
def t11063 : CertTree := (.conflictDup 4 6 9 11)
theorem t11063_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,0,0,0,4,7] [] [] t11063 = true := by
  decide +kernel
def t11062 : CertTree := (.conflictDup 4 6 8 10)
theorem t11062_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,0,0,7,4,0] [] [] t11062 = true := by
  decide +kernel
def t11061 : CertTree := (.dual 10002 [(702,p 0x5cb5a8b96941728e612728f34618830c2),(175,p 0x2e5ad45ca4a088e730d1c318818c2),(351,p 0x2e5ad429290e73891c318818c2)] [])
theorem t11061_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,0,7,0,4,0] [] [] t11061 = true := by
  decide +kernel
def t11060 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e250610828f34518828c2),(1,p 0x172d6a2e890838b1c318818c2)] [])
theorem t11060_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,7,0,0,4,0] [] [] t11060 = true := by
  decide +kernel
def t11059 : CertTree := (.dual 10002 [(161,p 0x5cb5a8baeb92730839439c834618830c2),(645,p 0x5cb5a8baeb92730839439c834518828c2),(162,p 0x5cb5a8bae990730739439c834518828c2),(806,p 0xb5ac4a52)] [])
theorem t11059_ok : checkTreeNode 12 85 8 [1,2,0,7,6,5,0,0,0,4,0] [] [] t11059 = true := by
  decide +kernel
def t11058 : CertTree := (.dual 10000 [(588,p 0x5cb5a8baeb92730839478c41852082902),(2059,p 0xb96b51544739c2108),(1471,p 0x2e5ad444739c2108)] [])
theorem t11058_ok : checkTreeNode 12 85 8 [1,2,7,0,6,5,0,0,0,4,0] [] [] t11058 = true := by
  decide +kernel
def t11057 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t11057_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,0,0,0,4,0] [7] [] t11057 = true := by
  decide +kernel
def t11056 : CertTree := (.branch false t22845 [(2,t22846),(4,t22847),(6,t22848),(7,t22849),(8,t22850)])
theorem t11056_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,0,0,0,4,7] [] [] t11056 = true := by
  dsimp only [t11056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22845_ok,t22846_ok,t22847_ok,t22848_ok,t22849_ok,t22850_ok]
  decide +kernel
def t11055 : CertTree := (.dual 9999 [(217,p 0x5cb5a85ad25d728e622394834618830c2),(218,p 0x5cb5a85ad25d524e622394834518828c2),(435,p 0x5cb5a85ad25d320e61e394824418820c2),(434,p 0x5cb5a85ad255120e61e314824418820c2)] [])
theorem t11055_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,0,0,7,4,0] [] [] t11055 = true := by
  decide +kernel
def t11054 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t11054_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,0,7,0,4,0] [] [] t11054 = true := by
  decide +kernel
def t11053 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t11053_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,7,0,0,4,0] [] [] t11053 = true := by
  decide +kernel
def t11052 : CertTree := (.dual 10002 [(161,p 0x5cb5a8baeb92730839439c834618830c2),(645,p 0x5cb5a8baeb92730839439c834518828c2),(162,p 0x5cb5a8bae990730739439c834518828c2),(806,p 0xb5ac4a52)] [])
theorem t11052_ok : checkTreeNode 12 85 8 [1,2,0,6,7,5,0,0,0,4,0] [] [] t11052 = true := by
  decide +kernel
def t11051 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb9273111ca40c51852882942),(1,p 0x172d6a2eba641cc3c62902946),(2,p 0xb96b5175d120e61e3148),(3,p 0xb96b5174511ce61a2948),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t11051_ok : checkTreeNode 12 85 8 [1,2,7,6,0,5,0,0,0,4,0] [] [] t11051 = true := by
  decide +kernel
def t11050 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e622394834518828c2),(1,p 0xb96b5175d320e61e31482c418820c2),(2,p 0xb96b5175d120e61e314824418820c2),(3,p 0xb96b5174511ce61a29481c318818c2),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t11050_ok : checkTreeNode 12 85 8 [1,2,0,6,0,5,0,0,0,4,0] [7] [] t11050 = true := by
  decide +kernel
def t4514 : CertTree := (.branch false t11078 [(2,t11079),(3,t11080),(4,t11081),(6,t11082),(7,t11083),(10,t11084)])
theorem t4514_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,0,6,4,0] [] [] t4514 = true := by
  dsimp only [t4514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11078_ok,t11079_ok,t11080_ok,t11081_ok,t11082_ok,t11083_ok,t11084_ok]
  decide +kernel
def t4513 : CertTree := (.branch false t11071 [(2,t11072),(3,t11073),(4,t11074),(6,t11075),(8,t11076),(10,t11077)])
theorem t4513_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,6,0,4,0] [] [] t4513 = true := by
  dsimp only [t4513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11071_ok,t11072_ok,t11073_ok,t11074_ok,t11075_ok,t11076_ok,t11077_ok]
  decide +kernel
def t4512 : CertTree := (.branch false t11064 [(2,t11065),(3,t11066),(4,t11067),(7,t11068),(8,t11069),(10,t11070)])
theorem t4512_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,6,0,0,4,0] [] [] t4512 = true := by
  dsimp only [t4512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11064_ok,t11065_ok,t11066_ok,t11067_ok,t11068_ok,t11069_ok,t11070_ok]
  decide +kernel
def t4511 : CertTree := (.branch false t11057 [(2,t11058),(3,t11059),(6,t11060),(7,t11061),(8,t11062),(10,t11063)])
theorem t4511_ok : checkTreeNode 12 85 7 [1,2,0,0,6,5,0,0,0,4,0] [] [] t4511 = true := by
  dsimp only [t4511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11057_ok,t11058_ok,t11059_ok,t11060_ok,t11061_ok,t11062_ok,t11063_ok]
  decide +kernel
def t4510 : CertTree := (.branch false t11050 [(2,t11051),(4,t11052),(6,t11053),(7,t11054),(8,t11055),(10,t11056)])
theorem t4510_ok : checkTreeNode 12 85 7 [1,2,0,6,0,5,0,0,0,4,0] [] [] t4510 = true := by
  dsimp only [t4510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11050_ok,t11051_ok,t11052_ok,t11053_ok,t11054_ok,t11055_ok,t11056_ok]
  decide +kernel
end Pure12L85
