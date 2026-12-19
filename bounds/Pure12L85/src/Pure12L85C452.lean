import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t80842 : CertTree := (.conflictDup 4 6 8 10)
theorem t80842_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,5,10,4,7] [] [] t80842 = true := by
  decide +kernel
def t80841 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80841_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,10,5,0,4,7] [] [] t80841 = true := by
  decide +kernel
def t80840 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80840_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,0,5,0,4,7] [] [] t80840 = true := by
  decide +kernel
def t80839 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80839_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,5,0,4,7] [10] [] t80839 = true := by
  decide +kernel
def t80838 : CertTree := (.conflictDup 4 6 7 9)
theorem t80838_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,5,10,4,7] [] [] t80838 = true := by
  decide +kernel
def t80837 : CertTree := (.conflictDup 4 6 6 8)
theorem t80837_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,10,5,0,4,7] [] [] t80837 = true := by
  decide +kernel
def t80836 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80836_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,0,5,0,4,7] [] [] t80836 = true := by
  decide +kernel
def t80835 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80835_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,5,0,4,7] [10] [] t80835 = true := by
  decide +kernel
def t80834 : CertTree := (.conflictDup 4 6 7 9)
theorem t80834_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,8,5,10,4,7] [] [] t80834 = true := by
  decide +kernel
def t80833 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80833_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,8,5,0,4,7] [] [] t80833 = true := by
  decide +kernel
def t80832 : CertTree := (.conflictDup 0 3 6 8)
theorem t80832_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,8,5,0,4,7] [] [] t80832 = true := by
  decide +kernel
def t80831 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80831_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,8,5,0,4,7] [10] [] t80831 = true := by
  decide +kernel
def t80830 : CertTree := (.conflictDup 4 6 8 10)
theorem t80830_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,5,10,4,7] [] [] t80830 = true := by
  decide +kernel
def t80829 : CertTree := (.conflictDup 3 5 6 8)
theorem t80829_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,10,5,0,4,7] [] [] t80829 = true := by
  decide +kernel
def t80828 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80828_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,0,5,0,4,7] [] [] t80828 = true := by
  decide +kernel
def t80827 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80827_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,5,0,4,7] [10] [] t80827 = true := by
  decide +kernel
def t45307 : CertTree := (.conflictDup 6 8 8 10)
theorem t45307_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,5,9,4,7] [] [] t45307 = true := by
  decide +kernel
def t45306 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t45306_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,8,5,0,4,7] [] [] t45306 = true := by
  decide +kernel
def t45305 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t45305_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,8,5,0,4,7] [] [] t45305 = true := by
  decide +kernel
def t45304 : CertTree := (.conflictDup 1 3 9 11)
theorem t45304_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,8,5,0,4,7] [] [] t45304 = true := by
  decide +kernel
def t45303 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t45303_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,5,0,4,7] [9] [] t45303 = true := by
  decide +kernel
def t45302 : CertTree := (.conflictDup 4 6 7 9)
theorem t45302_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,5,9,4,7] [] [] t45302 = true := by
  decide +kernel
def t45301 : CertTree := (.conflictDup 4 6 6 8)
theorem t45301_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,9,5,0,4,7] [] [] t45301 = true := by
  decide +kernel
def t45300 : CertTree := (.branch false t80839 [(2,t80840),(6,t80841),(8,t80842)])
theorem t45300_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,0,5,0,4,7] [] [] t45300 = true := by
  dsimp only [t45300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80839_ok,t80840_ok,t80841_ok,t80842_ok]
  decide +kernel
def t45299 : CertTree := (.conflictDup 1 3 9 11)
theorem t45299_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,0,5,0,4,7] [] [] t45299 = true := by
  decide +kernel
def t45298 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45298_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,5,0,4,7] [9] [] t45298 = true := by
  decide +kernel
def t45297 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t45297_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,5,9,4,7] [] [] t45297 = true := by
  decide +kernel
def t45296 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t45296_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,9,5,0,4,7] [] [] t45296 = true := by
  decide +kernel
def t45295 : CertTree := (.branch false t80835 [(2,t80836),(6,t80837),(8,t80838)])
theorem t45295_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,0,5,0,4,7] [] [] t45295 = true := by
  dsimp only [t45295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80835_ok,t80836_ok,t80837_ok,t80838_ok]
  decide +kernel
def t45294 : CertTree := (.conflictDup 1 3 9 11)
theorem t45294_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,0,5,0,4,7] [] [] t45294 = true := by
  decide +kernel
def t45293 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45293_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,5,0,4,7] [9] [] t45293 = true := by
  decide +kernel
def t45292 : CertTree := (.conflictDup 6 8 8 10)
theorem t45292_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,5,9,4,7] [] [] t45292 = true := by
  decide +kernel
def t45291 : CertTree := (.branch false t80831 [(2,t80832),(3,t80833),(8,t80834)])
theorem t45291_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,8,5,0,4,7] [] [] t45291 = true := by
  dsimp only [t45291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80831_ok,t80832_ok,t80833_ok,t80834_ok]
  decide +kernel
def t45290 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45290_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,8,5,0,4,7] [] [] t45290 = true := by
  decide +kernel
def t45289 : CertTree := (.conflictDup 1 3 9 11)
theorem t45289_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,8,5,0,4,7] [] [] t45289 = true := by
  decide +kernel
def t45288 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45288_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,5,0,4,7] [9] [] t45288 = true := by
  decide +kernel
def t45287 : CertTree := (.conflictDup 4 6 7 9)
theorem t45287_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,5,9,4,7] [] [] t45287 = true := by
  decide +kernel
def t45286 : CertTree := (.conflictDup 4 6 6 8)
theorem t45286_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,5,0,4,7] [] [] t45286 = true := by
  decide +kernel
def t45285 : CertTree := (.branch false t80827 [(2,t80828),(6,t80829),(8,t80830)])
theorem t45285_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,5,0,4,7] [] [] t45285 = true := by
  dsimp only [t45285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80827_ok,t80828_ok,t80829_ok,t80830_ok]
  decide +kernel
def t45284 : CertTree := (.conflictDup 1 3 9 11)
theorem t45284_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,5,0,4,7] [] [] t45284 = true := by
  decide +kernel
def t45283 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45283_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,5,0,4,7] [9] [] t45283 = true := by
  decide +kernel
def t22952 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22952_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,5,8,4,7] [] [] t22952 = true := by
  decide +kernel
def t22951 : CertTree := (.branch false t45303 [(2,t45304),(3,t45305),(4,t45306),(8,t45307)])
theorem t22951_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,5,0,4,7] [] [] t22951 = true := by
  dsimp only [t22951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45303_ok,t45304_ok,t45305_ok,t45306_ok,t45307_ok]
  decide +kernel
def t22950 : CertTree := (.branch false t45298 [(2,t45299),(3,t45300),(6,t45301),(8,t45302)])
theorem t22950_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,5,0,4,7] [] [] t22950 = true := by
  dsimp only [t22950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45298_ok,t45299_ok,t45300_ok,t45301_ok,t45302_ok]
  decide +kernel
def t22949 : CertTree := (.branch false t45293 [(2,t45294),(4,t45295),(6,t45296),(8,t45297)])
theorem t22949_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,5,0,4,7] [] [] t22949 = true := by
  dsimp only [t22949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45293_ok,t45294_ok,t45295_ok,t45296_ok,t45297_ok]
  decide +kernel
def t22948 : CertTree := (.conflictDup 0 3 9 11)
theorem t22948_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,5,0,4,7] [] [] t22948 = true := by
  decide +kernel
def t22947 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22947_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,5,0,4,7] [8] [] t22947 = true := by
  decide +kernel
def t22946 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t22946_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,5,8,4,7] [] [] t22946 = true := by
  decide +kernel
def t22945 : CertTree := (.branch false t45288 [(2,t45289),(3,t45290),(5,t45291),(8,t45292)])
theorem t22945_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,5,0,4,7] [] [] t22945 = true := by
  dsimp only [t22945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45288_ok,t45289_ok,t45290_ok,t45291_ok,t45292_ok]
  decide +kernel
def t22944 : CertTree := (.branch false t45283 [(2,t45284),(3,t45285),(6,t45286),(8,t45287)])
theorem t22944_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,5,0,4,7] [] [] t22944 = true := by
  dsimp only [t22944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45283_ok,t45284_ok,t45285_ok,t45286_ok,t45287_ok]
  decide +kernel
def t22943 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t22943_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,5,0,4,7] [] [] t22943 = true := by
  decide +kernel
def t22942 : CertTree := (.conflictDup 0 3 9 11)
theorem t22942_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,5,0,4,7] [] [] t22942 = true := by
  decide +kernel
def t22941 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22941_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,5,0,4,7] [8] [] t22941 = true := by
  decide +kernel
def t11140 : CertTree := (.branch false t22947 [(2,t22948),(3,t22949),(4,t22950),(6,t22951),(8,t22952)])
theorem t11140_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,5,0,4,7] [] [] t11140 = true := by
  dsimp only [t11140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22947_ok,t22948_ok,t22949_ok,t22950_ok,t22951_ok,t22952_ok]
  decide +kernel
def t11139 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t11139_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,5,7,4,0] [] [] t11139 = true := by
  decide +kernel
def t11138 : CertTree := (.dual 9999 [(476,p 0x5cb5a8b96940b49c524c44f34618830c2),(476,p 0x5cb5a8b94940a49c4a4c44d24418820c2),(477,p 0x5cb5a852523491c318818c2)] [])
theorem t11138_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,7,5,0,4,0] [] [] t11138 = true := by
  decide +kernel
def t11137 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941520e610728d2c518828c2),(417,p 0x5cb5a8b96941520e610728d24418820c2),(5000,p 0x5ad6)] [])
theorem t11137_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,0,5,0,4,0] [] [] t11137 = true := by
  decide +kernel
def t11136 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t11136_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,0,5,0,4,0] [] [] t11136 = true := by
  decide +kernel
def t11135 : CertTree := (.dual 10000 [(1538,p 0x5cb5a8b94941120e61e68841842082102),(770,p 0x5cb5a8a9294111ce61a2108),(769,p 0xb5ac294a)] [])
theorem t11135_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,0,5,0,4,0] [] [] t11135 = true := by
  decide +kernel
def t11134 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t11134_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,5,0,4,0] [7] [] t11134 = true := by
  decide +kernel
def t11133 : CertTree := (.branch false t22941 [(2,t22942),(3,t22943),(5,t22944),(6,t22945),(8,t22946)])
theorem t11133_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,5,0,4,7] [] [] t11133 = true := by
  dsimp only [t11133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22941_ok,t22942_ok,t22943_ok,t22944_ok,t22945_ok,t22946_ok]
  decide +kernel
def t11132 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t11132_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,5,7,4,0] [] [] t11132 = true := by
  decide +kernel
def t11131 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96940a49c890628d2c518820c2),(454,p 0x5cb5a8b96940949c890628d2c518820c2),(455,p 0x5cb5a8b96940949c890628d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t11131_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,5,0,4,0] [] [] t11131 = true := by
  decide +kernel
def t11130 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941520e610728d2c518828c2),(417,p 0x5cb5a8b96941520e610728d24418820c2),(5000,p 0x5ad6)] [])
theorem t11130_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,5,0,4,0] [] [] t11130 = true := by
  decide +kernel
def t11129 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831431882c518820c2),(454,p 0x5cb5a8b96941344831431882c518820c2),(455,p 0x5cb5a8b969413448314318824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t11129_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,5,0,4,0] [] [] t11129 = true := by
  decide +kernel
def t11128 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831468a41852082102),(454,p 0x5cb5a8b96941344831468a41852082102),(455,p 0x5cb5a8b96941344831468841842082102),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t11128_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,5,0,4,0] [] [] t11128 = true := by
  decide +kernel
def t11127 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e990628f34518828c2),(1,p 0xb96b5172d282688e628d2c418820c2),(2,p 0xb96b5172d282288e628d24418820c2),(3,p 0x2e5ad42d292278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t11127_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,5,0,4,0] [7] [] t11127 = true := by
  decide +kernel
def t4530 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t4530_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,5,6,4,0] [] [] t4530 = true := by
  decide +kernel
def t4529 : CertTree := (.dual 9999 [(476,p 0xb96b5172d2816939544f2c518828c2),(476,p 0xb96b5172d2814939344f2c518828c2),(477,p 0x172d6a12948f2c91c318818c2)] [])
theorem t4529_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,6,5,0,4,0] [] [] t4529 = true := by
  decide +kernel
def t4528 : CertTree := (.branch false t11134 [(2,t11135),(3,t11136),(4,t11137),(6,t11138),(8,t11139),(10,t11140)])
theorem t4528_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,0,5,0,4,0] [] [] t4528 = true := by
  dsimp only [t4528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11134_ok,t11135_ok,t11136_ok,t11137_ok,t11138_ok,t11139_ok,t11140_ok]
  decide +kernel
def t4527 : CertTree := (.branch false t11127 [(2,t11128),(3,t11129),(5,t11130),(6,t11131),(8,t11132),(10,t11133)])
theorem t4527_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,0,5,0,4,0] [] [] t4527 = true := by
  dsimp only [t4527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11127_ok,t11128_ok,t11129_ok,t11130_ok,t11131_ok,t11132_ok,t11133_ok]
  decide +kernel
end Pure12L85
