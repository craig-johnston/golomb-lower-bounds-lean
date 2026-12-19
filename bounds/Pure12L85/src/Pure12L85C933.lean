import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203212 : CertTree := (.conflictDup 5 7 8 11)
theorem t203212_ok : checkTreeNode 12 85 15 [1,3,9,0,8,11,10,6,14,2,5] [] [] t203212 = true := by
  decide +kernel
def t203211 : CertTree := (.conflictDup 0 4 5 8)
theorem t203211_ok : checkTreeNode 12 85 15 [1,3,9,14,8,11,10,6,0,2,5] [] [] t203211 = true := by
  decide +kernel
def t203210 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203210_ok : checkTreeNode 12 85 15 [1,3,9,0,8,11,10,6,0,2,5] [14] [] t203210 = true := by
  decide +kernel
def t203209 : CertTree := (.conflictDup 5 7 8 11)
theorem t203209_ok : checkTreeNode 12 85 15 [1,3,9,0,8,10,11,6,14,2,5] [] [] t203209 = true := by
  decide +kernel
def t203208 : CertTree := (.conflictDup 0 4 5 8)
theorem t203208_ok : checkTreeNode 12 85 15 [1,3,9,14,8,10,11,6,0,2,5] [] [] t203208 = true := by
  decide +kernel
def t203207 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203207_ok : checkTreeNode 12 85 15 [1,3,9,0,8,10,11,6,0,2,5] [14] [] t203207 = true := by
  decide +kernel
def t203206 : CertTree := (.conflictDup 2 4 7 9)
theorem t203206_ok : checkTreeNode 12 85 15 [1,3,9,11,8,10,0,6,14,2,5] [] [] t203206 = true := by
  decide +kernel
def t203205 : CertTree := (.conflictDup 2 4 6 8)
theorem t203205_ok : checkTreeNode 12 85 15 [1,3,9,11,8,10,14,6,0,2,5] [] [] t203205 = true := by
  decide +kernel
def t203204 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203204_ok : checkTreeNode 12 85 15 [1,3,9,11,8,10,0,6,0,2,5] [14] [] t203204 = true := by
  decide +kernel
def t203203 : CertTree := (.conflictDup 4 7 7 11)
theorem t203203_ok : checkTreeNode 12 85 15 [1,3,13,9,11,12,6,14,8,2,5] [] [] t203203 = true := by
  decide +kernel
def t203202 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t203202_ok : checkTreeNode 12 85 15 [1,3,13,9,11,12,6,0,8,2,5] [14] [] t203202 = true := by
  decide +kernel
def t190442 : CertTree := (.branch false t203210 [(3,t203211),(8,t203212)])
theorem t190442_ok : checkTreeNode 12 85 14 [1,3,9,0,8,11,10,6,0,2,5] [] [] t190442 = true := by
  dsimp only [t190442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203210_ok,t203211_ok,t203212_ok]
  decide +kernel
def t190441 : CertTree := (.branch false t203207 [(3,t203208),(8,t203209)])
theorem t190441_ok : checkTreeNode 12 85 14 [1,3,9,0,8,10,11,6,0,2,5] [] [] t190441 = true := by
  dsimp only [t190441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203207_ok,t203208_ok,t203209_ok]
  decide +kernel
def t190440 : CertTree := (.branch false t203204 [(6,t203205),(8,t203206)])
theorem t190440_ok : checkTreeNode 12 85 14 [1,3,9,11,8,10,0,6,0,2,5] [] [] t190440 = true := by
  dsimp only [t190440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203204_ok,t203205_ok,t203206_ok]
  decide +kernel
def t190439 : CertTree := (.conflictDup 3 5 7 9)
theorem t190439_ok : checkTreeNode 12 85 14 [1,3,0,12,9,11,6,13,8,2,5] [] [] t190439 = true := by
  decide +kernel
def t190438 : CertTree := (.conflictDup 0 3 5 7)
theorem t190438_ok : checkTreeNode 12 85 14 [1,3,13,12,9,11,6,0,8,2,5] [] [] t190438 = true := by
  decide +kernel
def t190437 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190437_ok : checkTreeNode 12 85 14 [1,3,0,12,9,11,6,0,8,2,5] [13] [] t190437 = true := by
  decide +kernel
def t190436 : CertTree := (.conflictDup 4 6 7 9)
theorem t190436_ok : checkTreeNode 12 85 14 [1,3,0,11,9,12,6,13,8,2,5] [] [] t190436 = true := by
  decide +kernel
def t190435 : CertTree := (.conflictDup 1 4 4 7)
theorem t190435_ok : checkTreeNode 12 85 14 [1,3,13,11,9,12,6,0,8,2,5] [] [] t190435 = true := by
  decide +kernel
def t190434 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190434_ok : checkTreeNode 12 85 14 [1,3,0,11,9,12,6,0,8,2,5] [13] [] t190434 = true := by
  decide +kernel
def t190433 : CertTree := (.conflictDup 4 6 7 10)
theorem t190433_ok : checkTreeNode 12 85 14 [1,3,0,9,12,11,6,13,8,2,5] [] [] t190433 = true := by
  decide +kernel
def t190432 : CertTree := (.conflictDup 0 3 5 7)
theorem t190432_ok : checkTreeNode 12 85 14 [1,3,13,9,12,11,6,0,8,2,5] [] [] t190432 = true := by
  decide +kernel
def t190431 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190431_ok : checkTreeNode 12 85 14 [1,3,0,9,12,11,6,0,8,2,5] [13] [] t190431 = true := by
  decide +kernel
def t190430 : CertTree := (.conflictDup 4 6 7 10)
theorem t190430_ok : checkTreeNode 12 85 14 [1,3,0,9,11,12,6,13,8,2,5] [] [] t190430 = true := by
  decide +kernel
def t190429 : CertTree := (.branch false t203202 [(7,t203203)])
theorem t190429_ok : checkTreeNode 12 85 14 [1,3,13,9,11,12,6,0,8,2,5] [] [] t190429 = true := by
  dsimp only [t190429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203202_ok,t203203_ok]
  decide +kernel
def t190428 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190428_ok : checkTreeNode 12 85 14 [1,3,0,9,11,12,6,0,8,2,5] [13] [] t190428 = true := by
  decide +kernel
def t165104 : CertTree := (.conflictDup 4 6 8 11)
theorem t165104_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,9,6,12,2,5] [] [] t165104 = true := by
  decide +kernel
def t165103 : CertTree := (.conflictDup 1 3 6 8)
theorem t165103_ok : checkTreeNode 12 85 13 [1,3,12,10,8,11,9,6,0,2,5] [] [] t165103 = true := by
  decide +kernel
def t165102 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165102_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,9,6,0,2,5] [12] [] t165102 = true := by
  decide +kernel
def t165101 : CertTree := (.conflictDup 4 6 8 11)
theorem t165101_ok : checkTreeNode 12 85 13 [1,3,10,0,8,11,9,6,12,2,5] [] [] t165101 = true := by
  decide +kernel
def t165100 : CertTree := (.conflictDup 0 4 5 8)
theorem t165100_ok : checkTreeNode 12 85 13 [1,3,10,12,8,11,9,6,0,2,5] [] [] t165100 = true := by
  decide +kernel
def t165099 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165099_ok : checkTreeNode 12 85 13 [1,3,10,0,8,11,9,6,0,2,5] [12] [] t165099 = true := by
  decide +kernel
def t165098 : CertTree := (.conflictDup 3 5 8 11)
theorem t165098_ok : checkTreeNode 12 85 13 [1,3,10,11,8,0,9,6,12,2,5] [] [] t165098 = true := by
  decide +kernel
def t165097 : CertTree := (.conflictDup 2 4 5 7)
theorem t165097_ok : checkTreeNode 12 85 13 [1,3,10,11,8,12,9,6,0,2,5] [] [] t165097 = true := by
  decide +kernel
def t165096 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t165096_ok : checkTreeNode 12 85 13 [1,3,10,11,8,0,9,6,0,2,5] [12] [] t165096 = true := by
  decide +kernel
def t165095 : CertTree := (.conflictDup 5 7 8 11)
theorem t165095_ok : checkTreeNode 12 85 13 [1,3,11,0,8,9,10,6,12,2,5] [] [] t165095 = true := by
  decide +kernel
def t165094 : CertTree := (.conflictDup 0 4 4 7)
theorem t165094_ok : checkTreeNode 12 85 13 [1,3,11,12,8,9,10,6,0,2,5] [] [] t165094 = true := by
  decide +kernel
def t165093 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165093_ok : checkTreeNode 12 85 13 [1,3,11,0,8,9,10,6,0,2,5] [12] [] t165093 = true := by
  decide +kernel
def t165092 : CertTree := (.conflictDup 1 3 8 10)
theorem t165092_ok : checkTreeNode 12 85 13 [1,3,11,10,8,9,0,6,12,2,5] [] [] t165092 = true := by
  decide +kernel
def t165091 : CertTree := (.conflictDup 3 5 6 8)
theorem t165091_ok : checkTreeNode 12 85 13 [1,3,11,10,8,9,12,6,0,2,5] [] [] t165091 = true := by
  decide +kernel
def t165090 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165090_ok : checkTreeNode 12 85 13 [1,3,11,10,8,9,0,6,0,2,5] [12] [] t165090 = true := by
  decide +kernel
def t165089 : CertTree := (.conflictDup 3 5 8 11)
theorem t165089_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,0,6,12,2,5] [] [] t165089 = true := by
  decide +kernel
def t165088 : CertTree := (.conflictDup 2 4 5 7)
theorem t165088_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,12,6,0,2,5] [] [] t165088 = true := by
  decide +kernel
def t165087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165087_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,0,6,0,2,5] [12] [] t165087 = true := by
  decide +kernel
def t165086 : CertTree := (.conflictDup 4 6 8 11)
theorem t165086_ok : checkTreeNode 12 85 13 [1,3,0,9,8,11,10,6,12,2,5] [] [] t165086 = true := by
  decide +kernel
def t165085 : CertTree := (.conflictDup 0 3 6 8)
theorem t165085_ok : checkTreeNode 12 85 13 [1,3,12,9,8,11,10,6,0,2,5] [] [] t165085 = true := by
  decide +kernel
def t165084 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165084_ok : checkTreeNode 12 85 13 [1,3,0,9,8,11,10,6,0,2,5] [12] [] t165084 = true := by
  decide +kernel
def t165083 : CertTree := (.conflictDup 1 3 8 10)
theorem t165083_ok : checkTreeNode 12 85 13 [1,3,11,9,8,0,10,6,12,2,5] [] [] t165083 = true := by
  decide +kernel
def t165082 : CertTree := (.conflictDup 2 5 5 8)
theorem t165082_ok : checkTreeNode 12 85 13 [1,3,11,9,8,12,10,6,0,2,5] [] [] t165082 = true := by
  decide +kernel
def t165081 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t165081_ok : checkTreeNode 12 85 13 [1,3,11,9,8,0,10,6,0,2,5] [12] [] t165081 = true := by
  decide +kernel
def t165080 : CertTree := (.conflictDup 1 3 8 10)
theorem t165080_ok : checkTreeNode 12 85 13 [1,3,11,9,8,10,0,6,12,2,5] [] [] t165080 = true := by
  decide +kernel
def t165079 : CertTree := (.conflictDup 4 6 6 8)
theorem t165079_ok : checkTreeNode 12 85 13 [1,3,11,9,8,10,12,6,0,2,5] [] [] t165079 = true := by
  decide +kernel
def t165078 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165078_ok : checkTreeNode 12 85 13 [1,3,11,9,8,10,0,6,0,2,5] [12] [] t165078 = true := by
  decide +kernel
def t165077 : CertTree := (.advance 0 3 t190442)
theorem t165077_ok : checkTreeNode 12 85 13 [1,3,9,0,8,11,10,6,0,2,5] [] [] t165077 = true := by
  dsimp only [t165077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190442_ok]
  decide +kernel
def t165076 : CertTree := (.advance 0 3 t190441)
theorem t165076_ok : checkTreeNode 12 85 13 [1,3,9,0,8,10,11,6,0,2,5] [] [] t165076 = true := by
  dsimp only [t165076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190441_ok]
  decide +kernel
def t165075 : CertTree := (.advance 0 3 t190440)
theorem t165075_ok : checkTreeNode 12 85 13 [1,3,9,11,8,10,0,6,0,2,5] [] [] t165075 = true := by
  dsimp only [t165075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190440_ok]
  decide +kernel
def t165074 : CertTree := (.conflictDup 5 7 7 10)
theorem t165074_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,9,6,12,2,5] [] [] t165074 = true := by
  decide +kernel
def t165073 : CertTree := (.conflictDup 1 3 6 8)
theorem t165073_ok : checkTreeNode 12 85 13 [1,3,12,8,10,11,9,6,0,2,5] [] [] t165073 = true := by
  decide +kernel
def t165072 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165072_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,9,6,0,2,5] [12] [] t165072 = true := by
  decide +kernel
def t165071 : CertTree := (.conflictDup 0 3 8 10)
theorem t165071_ok : checkTreeNode 12 85 13 [1,3,10,8,0,11,9,6,12,2,5] [] [] t165071 = true := by
  decide +kernel
def t165070 : CertTree := (.conflictDup 3 5 5 7)
theorem t165070_ok : checkTreeNode 12 85 13 [1,3,10,8,12,11,9,6,0,2,5] [] [] t165070 = true := by
  decide +kernel
def t165069 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t165069_ok : checkTreeNode 12 85 13 [1,3,10,8,0,11,9,6,0,2,5] [12] [] t165069 = true := by
  decide +kernel
def t165068 : CertTree := (.conflictDup 3 5 8 11)
theorem t165068_ok : checkTreeNode 12 85 13 [1,3,10,8,11,0,9,6,12,2,5] [] [] t165068 = true := by
  decide +kernel
def t165067 : CertTree := (.conflictDup 1 4 5 7)
theorem t165067_ok : checkTreeNode 12 85 13 [1,3,10,8,11,12,9,6,0,2,5] [] [] t165067 = true := by
  decide +kernel
def t165066 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t165066_ok : checkTreeNode 12 85 13 [1,3,10,8,11,0,9,6,0,2,5] [12] [] t165066 = true := by
  decide +kernel
def t165065 : CertTree := (.conflictDup 4 6 8 11)
theorem t165065_ok : checkTreeNode 12 85 13 [1,3,0,8,10,9,11,6,12,2,5] [] [] t165065 = true := by
  decide +kernel
def t165064 : CertTree := (.conflictDup 2 4 5 7)
theorem t165064_ok : checkTreeNode 12 85 13 [1,3,12,8,10,9,11,6,0,2,5] [] [] t165064 = true := by
  decide +kernel
def t165063 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165063_ok : checkTreeNode 12 85 13 [1,3,0,8,10,9,11,6,0,2,5] [12] [] t165063 = true := by
  decide +kernel
def t165062 : CertTree := (.conflictDup 0 3 8 10)
theorem t165062_ok : checkTreeNode 12 85 13 [1,3,10,8,0,9,11,6,12,2,5] [] [] t165062 = true := by
  decide +kernel
def t165061 : CertTree := (.conflictDup 3 5 5 7)
theorem t165061_ok : checkTreeNode 12 85 13 [1,3,10,8,12,9,11,6,0,2,5] [] [] t165061 = true := by
  decide +kernel
def t165060 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t165060_ok : checkTreeNode 12 85 13 [1,3,10,8,0,9,11,6,0,2,5] [12] [] t165060 = true := by
  decide +kernel
def t165059 : CertTree := (.conflictDup 3 5 8 11)
theorem t165059_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,0,6,12,2,5] [] [] t165059 = true := by
  decide +kernel
def t165058 : CertTree := (.conflictDup 2 4 6 8)
theorem t165058_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,12,6,0,2,5] [] [] t165058 = true := by
  decide +kernel
def t165057 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165057_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,0,6,0,2,5] [12] [] t165057 = true := by
  decide +kernel
def t165056 : CertTree := (.conflictDup 4 6 7 10)
theorem t165056_ok : checkTreeNode 12 85 13 [1,3,0,8,9,11,10,6,12,2,5] [] [] t165056 = true := by
  decide +kernel
def t165055 : CertTree := (.conflictDup 0 3 6 8)
theorem t165055_ok : checkTreeNode 12 85 13 [1,3,12,8,9,11,10,6,0,2,5] [] [] t165055 = true := by
  decide +kernel
def t165054 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165054_ok : checkTreeNode 12 85 13 [1,3,0,8,9,11,10,6,0,2,5] [12] [] t165054 = true := by
  decide +kernel
def t165053 : CertTree := (.conflictDup 2 4 8 11)
theorem t165053_ok : checkTreeNode 12 85 13 [1,3,11,8,9,0,10,6,12,2,5] [] [] t165053 = true := by
  decide +kernel
def t165052 : CertTree := (.conflictDup 2 5 5 8)
theorem t165052_ok : checkTreeNode 12 85 13 [1,3,11,8,9,12,10,6,0,2,5] [] [] t165052 = true := by
  decide +kernel
def t165051 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t165051_ok : checkTreeNode 12 85 13 [1,3,11,8,9,0,10,6,0,2,5] [12] [] t165051 = true := by
  decide +kernel
def t165050 : CertTree := (.conflictDup 4 6 7 9)
theorem t165050_ok : checkTreeNode 12 85 13 [1,3,0,0,9,11,6,12,8,2,5] [] [] t165050 = true := by
  decide +kernel
def t165049 : CertTree := (.branch false t190437 [(2,t190438),(7,t190439)])
theorem t165049_ok : checkTreeNode 12 85 13 [1,3,0,12,9,11,6,0,8,2,5] [] [] t165049 = true := by
  dsimp only [t165049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190437_ok,t190438_ok,t190439_ok]
  decide +kernel
def t165048 : CertTree := (.conflictDup 1 3 8 11)
theorem t165048_ok : checkTreeNode 12 85 13 [1,3,12,0,9,11,6,0,8,2,5] [] [] t165048 = true := by
  decide +kernel
def t165047 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t165047_ok : checkTreeNode 12 85 13 [1,3,0,0,9,11,6,0,8,2,5] [12] [] t165047 = true := by
  decide +kernel
def t165046 : CertTree := (.conflictDup 3 5 7 9)
theorem t165046_ok : checkTreeNode 12 85 13 [1,3,0,11,9,0,6,12,8,2,5] [] [] t165046 = true := by
  decide +kernel
def t165045 : CertTree := (.branch false t190434 [(2,t190435),(7,t190436)])
theorem t165045_ok : checkTreeNode 12 85 13 [1,3,0,11,9,12,6,0,8,2,5] [] [] t165045 = true := by
  dsimp only [t165045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190434_ok,t190435_ok,t190436_ok]
  decide +kernel
def t165044 : CertTree := (.conflictDup 1 3 8 11)
theorem t165044_ok : checkTreeNode 12 85 13 [1,3,12,11,9,0,6,0,8,2,5] [] [] t165044 = true := by
  decide +kernel
def t165043 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165043_ok : checkTreeNode 12 85 13 [1,3,0,11,9,0,6,0,8,2,5] [12] [] t165043 = true := by
  decide +kernel
def t165042 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t165042_ok : checkTreeNode 12 85 13 [1,3,0,9,0,11,6,12,8,2,5] [] [] t165042 = true := by
  decide +kernel
def t165041 : CertTree := (.branch false t190431 [(2,t190432),(7,t190433)])
theorem t165041_ok : checkTreeNode 12 85 13 [1,3,0,9,12,11,6,0,8,2,5] [] [] t165041 = true := by
  dsimp only [t165041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190431_ok,t190432_ok,t190433_ok]
  decide +kernel
def t165040 : CertTree := (.conflictDup 1 3 8 11)
theorem t165040_ok : checkTreeNode 12 85 13 [1,3,12,9,0,11,6,0,8,2,5] [] [] t165040 = true := by
  decide +kernel
def t165039 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165039_ok : checkTreeNode 12 85 13 [1,3,0,9,0,11,6,0,8,2,5] [12] [] t165039 = true := by
  decide +kernel
def t165038 : CertTree := (.conflictDup 3 5 7 9)
theorem t165038_ok : checkTreeNode 12 85 13 [1,3,0,9,11,0,6,12,8,2,5] [] [] t165038 = true := by
  decide +kernel
def t165037 : CertTree := (.branch false t190428 [(2,t190429),(7,t190430)])
theorem t165037_ok : checkTreeNode 12 85 13 [1,3,0,9,11,12,6,0,8,2,5] [] [] t165037 = true := by
  dsimp only [t165037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190428_ok,t190429_ok,t190430_ok]
  decide +kernel
def t165036 : CertTree := (.conflictDup 1 3 8 11)
theorem t165036_ok : checkTreeNode 12 85 13 [1,3,12,9,11,0,6,0,8,2,5] [] [] t165036 = true := by
  decide +kernel
def t165035 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165035_ok : checkTreeNode 12 85 13 [1,3,0,9,11,0,6,0,8,2,5] [12] [] t165035 = true := by
  decide +kernel
def t128260 : CertTree := (.conflictDup 4 6 8 11)
theorem t128260_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,9,6,11,2,5] [] [] t128260 = true := by
  decide +kernel
def t128259 : CertTree := (.conflictDup 3 5 5 7)
theorem t128259_ok : checkTreeNode 12 85 12 [1,3,0,11,8,10,9,6,0,2,5] [] [] t128259 = true := by
  decide +kernel
def t128258 : CertTree := (.conflictDup 0 3 6 8)
theorem t128258_ok : checkTreeNode 12 85 12 [1,3,11,0,8,10,9,6,0,2,5] [] [] t128258 = true := by
  decide +kernel
def t128257 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128257_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,9,6,0,2,5] [11] [] t128257 = true := by
  decide +kernel
def t128256 : CertTree := (.conflictDup 3 5 8 11)
theorem t128256_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,9,6,11,2,5] [] [] t128256 = true := by
  decide +kernel
def t128255 : CertTree := (.branch false t165102 [(2,t165103),(8,t165104)])
theorem t128255_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,9,6,0,2,5] [] [] t128255 = true := by
  dsimp only [t128255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165102_ok,t165103_ok,t165104_ok]
  decide +kernel
def t128254 : CertTree := (.conflictDup 0 3 6 8)
theorem t128254_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,9,6,0,2,5] [] [] t128254 = true := by
  decide +kernel
def t128253 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128253_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,9,6,0,2,5] [11] [] t128253 = true := by
  decide +kernel
def t128252 : CertTree := (.conflictDup 1 3 8 10)
theorem t128252_ok : checkTreeNode 12 85 12 [1,3,10,0,8,0,9,6,11,2,5] [] [] t128252 = true := by
  decide +kernel
def t128251 : CertTree := (.branch false t165099 [(3,t165100),(8,t165101)])
theorem t128251_ok : checkTreeNode 12 85 12 [1,3,10,0,8,11,9,6,0,2,5] [] [] t128251 = true := by
  dsimp only [t128251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165099_ok,t165100_ok,t165101_ok]
  decide +kernel
def t128250 : CertTree := (.branch false t165096 [(5,t165097),(8,t165098)])
theorem t128250_ok : checkTreeNode 12 85 12 [1,3,10,11,8,0,9,6,0,2,5] [] [] t128250 = true := by
  dsimp only [t128250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165096_ok,t165097_ok,t165098_ok]
  decide +kernel
def t128249 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128249_ok : checkTreeNode 12 85 12 [1,3,10,0,8,0,9,6,0,2,5] [11] [] t128249 = true := by
  decide +kernel
def t128248 : CertTree := (.conflictDup 5 7 7 10)
theorem t128248_ok : checkTreeNode 12 85 12 [1,3,0,0,8,9,10,6,11,2,5] [] [] t128248 = true := by
  decide +kernel
def t128247 : CertTree := (.conflictDup 3 5 5 7)
theorem t128247_ok : checkTreeNode 12 85 12 [1,3,0,11,8,9,10,6,0,2,5] [] [] t128247 = true := by
  decide +kernel
def t128246 : CertTree := (.branch false t165093 [(3,t165094),(8,t165095)])
theorem t128246_ok : checkTreeNode 12 85 12 [1,3,11,0,8,9,10,6,0,2,5] [] [] t128246 = true := by
  dsimp only [t128246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165093_ok,t165094_ok,t165095_ok]
  decide +kernel
def t128245 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128245_ok : checkTreeNode 12 85 12 [1,3,0,0,8,9,10,6,0,2,5] [11] [] t128245 = true := by
  decide +kernel
def t128244 : CertTree := (.conflictDup 3 5 8 11)
theorem t128244_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,0,6,11,2,5] [] [] t128244 = true := by
  decide +kernel
def t128243 : CertTree := (.conflictDup 4 6 6 8)
theorem t128243_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,11,6,0,2,5] [] [] t128243 = true := by
  decide +kernel
def t128242 : CertTree := (.branch false t165090 [(6,t165091),(8,t165092)])
theorem t128242_ok : checkTreeNode 12 85 12 [1,3,11,10,8,9,0,6,0,2,5] [] [] t128242 = true := by
  dsimp only [t128242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165090_ok,t165091_ok,t165092_ok]
  decide +kernel
def t128241 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128241_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,0,6,0,2,5] [11] [] t128241 = true := by
  decide +kernel
def t128240 : CertTree := (.conflictDup 1 3 8 10)
theorem t128240_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,0,6,11,2,5] [] [] t128240 = true := by
  decide +kernel
def t128239 : CertTree := (.conflictDup 4 6 6 8)
theorem t128239_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,11,6,0,2,5] [] [] t128239 = true := by
  decide +kernel
def t128238 : CertTree := (.branch false t165087 [(6,t165088),(8,t165089)])
theorem t128238_ok : checkTreeNode 12 85 12 [1,3,10,11,8,9,0,6,0,2,5] [] [] t128238 = true := by
  dsimp only [t128238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165087_ok,t165088_ok,t165089_ok]
  decide +kernel
def t128237 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128237_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,0,6,0,2,5] [11] [] t128237 = true := by
  decide +kernel
def t128236 : CertTree := (.conflictDup 3 5 7 9)
theorem t128236_ok : checkTreeNode 12 85 12 [1,3,0,9,8,0,10,6,11,2,5] [] [] t128236 = true := by
  decide +kernel
def t128235 : CertTree := (.branch false t165084 [(2,t165085),(8,t165086)])
theorem t128235_ok : checkTreeNode 12 85 12 [1,3,0,9,8,11,10,6,0,2,5] [] [] t128235 = true := by
  dsimp only [t128235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165084_ok,t165085_ok,t165086_ok]
  decide +kernel
def t128234 : CertTree := (.branch false t165081 [(5,t165082),(8,t165083)])
theorem t128234_ok : checkTreeNode 12 85 12 [1,3,11,9,8,0,10,6,0,2,5] [] [] t128234 = true := by
  dsimp only [t128234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165081_ok,t165082_ok,t165083_ok]
  decide +kernel
def t128233 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128233_ok : checkTreeNode 12 85 12 [1,3,0,9,8,0,10,6,0,2,5] [11] [] t128233 = true := by
  decide +kernel
def t128232 : CertTree := (.conflictDup 4 6 8 11)
theorem t128232_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,0,6,11,2,5] [] [] t128232 = true := by
  decide +kernel
def t128231 : CertTree := (.conflictDup 3 5 6 8)
theorem t128231_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,11,6,0,2,5] [] [] t128231 = true := by
  decide +kernel
def t128230 : CertTree := (.branch false t165078 [(6,t165079),(8,t165080)])
theorem t128230_ok : checkTreeNode 12 85 12 [1,3,11,9,8,10,0,6,0,2,5] [] [] t128230 = true := by
  dsimp only [t128230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165078_ok,t165079_ok,t165080_ok]
  decide +kernel
def t128229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128229_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,0,6,0,2,5] [11] [] t128229 = true := by
  decide +kernel
def t128228 : CertTree := (.conflictDup 1 3 8 10)
theorem t128228_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,0,6,11,2,5] [] [] t128228 = true := by
  decide +kernel
def t128227 : CertTree := (.conflictDup 3 5 6 8)
theorem t128227_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,11,6,0,2,5] [] [] t128227 = true := by
  decide +kernel
def t128226 : CertTree := (.conflictDup 2 4 4 6)
theorem t128226_ok : checkTreeNode 12 85 12 [1,3,10,9,8,11,0,6,0,2,5] [] [] t128226 = true := by
  decide +kernel
def t128225 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t128225_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,0,6,0,2,5] [11] [] t128225 = true := by
  decide +kernel
def t128224 : CertTree := (.conflictDup 0 3 8 10)
theorem t128224_ok : checkTreeNode 12 85 12 [1,3,9,0,8,0,10,6,11,2,5] [] [] t128224 = true := by
  decide +kernel
def t128223 : CertTree := (.advance 1 3 t165077)
theorem t128223_ok : checkTreeNode 12 85 12 [1,3,9,0,8,11,10,6,0,2,5] [] [] t128223 = true := by
  dsimp only [t128223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165077_ok]
  decide +kernel
def t128222 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e4473143188),(2,p 0x318c)] [])
theorem t128222_ok : checkTreeNode 12 85 12 [1,3,9,11,8,0,10,6,0,2,5] [] [] t128222 = true := by
  decide +kernel
def t128221 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128221_ok : checkTreeNode 12 85 12 [1,3,9,0,8,0,10,6,0,2,5] [11] [] t128221 = true := by
  decide +kernel
def t128220 : CertTree := (.conflictDup 4 6 8 11)
theorem t128220_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,0,6,11,2,5] [] [] t128220 = true := by
  decide +kernel
def t128219 : CertTree := (.advance 1 3 t165076)
theorem t128219_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,11,6,0,2,5] [] [] t128219 = true := by
  dsimp only [t128219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165076_ok]
  decide +kernel
def t128218 : CertTree := (.advance 1 3 t165075)
theorem t128218_ok : checkTreeNode 12 85 12 [1,3,9,11,8,10,0,6,0,2,5] [] [] t128218 = true := by
  dsimp only [t128218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165075_ok]
  decide +kernel
def t128217 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128217_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,0,6,0,2,5] [11] [] t128217 = true := by
  decide +kernel
def t128216 : CertTree := (.conflictDup 5 7 7 10)
theorem t128216_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,9,6,11,2,5] [] [] t128216 = true := by
  decide +kernel
def t128215 : CertTree := (.conflictDup 3 5 5 7)
theorem t128215_ok : checkTreeNode 12 85 12 [1,3,0,8,11,10,9,6,0,2,5] [] [] t128215 = true := by
  decide +kernel
def t128214 : CertTree := (.conflictDup 0 3 6 8)
theorem t128214_ok : checkTreeNode 12 85 12 [1,3,11,8,0,10,9,6,0,2,5] [] [] t128214 = true := by
  decide +kernel
def t128213 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128213_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,9,6,0,2,5] [11] [] t128213 = true := by
  decide +kernel
def t128212 : CertTree := (.conflictDup 3 5 8 11)
theorem t128212_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,9,6,11,2,5] [] [] t128212 = true := by
  decide +kernel
def t128211 : CertTree := (.branch false t165072 [(2,t165073),(8,t165074)])
theorem t128211_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,9,6,0,2,5] [] [] t128211 = true := by
  dsimp only [t128211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165072_ok,t165073_ok,t165074_ok]
  decide +kernel
def t128210 : CertTree := (.conflictDup 0 3 6 8)
theorem t128210_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,9,6,0,2,5] [] [] t128210 = true := by
  decide +kernel
def t128209 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128209_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,9,6,0,2,5] [11] [] t128209 = true := by
  decide +kernel
def t128208 : CertTree := (.conflictDup 2 4 8 11)
theorem t128208_ok : checkTreeNode 12 85 12 [1,3,10,8,0,0,9,6,11,2,5] [] [] t128208 = true := by
  decide +kernel
def t128207 : CertTree := (.branch false t165069 [(4,t165070),(8,t165071)])
theorem t128207_ok : checkTreeNode 12 85 12 [1,3,10,8,0,11,9,6,0,2,5] [] [] t128207 = true := by
  dsimp only [t128207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165069_ok,t165070_ok,t165071_ok]
  decide +kernel
def t128206 : CertTree := (.branch false t165066 [(5,t165067),(8,t165068)])
theorem t128206_ok : checkTreeNode 12 85 12 [1,3,10,8,11,0,9,6,0,2,5] [] [] t128206 = true := by
  dsimp only [t128206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165066_ok,t165067_ok,t165068_ok]
  decide +kernel
def t128205 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t128205_ok : checkTreeNode 12 85 12 [1,3,10,8,0,0,9,6,0,2,5] [11] [] t128205 = true := by
  decide +kernel
def t128204 : CertTree := (.conflictDup 5 7 7 10)
theorem t128204_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,10,6,11,2,5] [] [] t128204 = true := by
  decide +kernel
def t128203 : CertTree := (.conflictDup 3 5 5 7)
theorem t128203_ok : checkTreeNode 12 85 12 [1,3,0,8,11,9,10,6,0,2,5] [] [] t128203 = true := by
  decide +kernel
def t128202 : CertTree := (.conflictDup 2 4 5 7)
theorem t128202_ok : checkTreeNode 12 85 12 [1,3,11,8,0,9,10,6,0,2,5] [] [] t128202 = true := by
  decide +kernel
def t128201 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128201_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,10,6,0,2,5] [11] [] t128201 = true := by
  decide +kernel
def t128200 : CertTree := (.conflictDup 3 5 8 11)
theorem t128200_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,0,6,11,2,5] [] [] t128200 = true := by
  decide +kernel
def t128199 : CertTree := (.branch false t165063 [(2,t165064),(8,t165065)])
theorem t128199_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,11,6,0,2,5] [] [] t128199 = true := by
  dsimp only [t128199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165063_ok,t165064_ok,t165065_ok]
  decide +kernel
def t128198 : CertTree := (.conflictDup 2 4 4 6)
theorem t128198_ok : checkTreeNode 12 85 12 [1,3,11,8,10,9,0,6,0,2,5] [] [] t128198 = true := by
  decide +kernel
def t128197 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128197_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,0,6,0,2,5] [11] [] t128197 = true := by
  decide +kernel
def t128196 : CertTree := (.conflictDup 2 4 8 11)
theorem t128196_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,0,6,11,2,5] [] [] t128196 = true := by
  decide +kernel
def t128195 : CertTree := (.branch false t165060 [(4,t165061),(8,t165062)])
theorem t128195_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,11,6,0,2,5] [] [] t128195 = true := by
  dsimp only [t128195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165060_ok,t165061_ok,t165062_ok]
  decide +kernel
def t128194 : CertTree := (.branch false t165057 [(6,t165058),(8,t165059)])
theorem t128194_ok : checkTreeNode 12 85 12 [1,3,10,8,11,9,0,6,0,2,5] [] [] t128194 = true := by
  dsimp only [t128194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165057_ok,t165058_ok,t165059_ok]
  decide +kernel
def t128193 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t128193_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,0,6,0,2,5] [11] [] t128193 = true := by
  decide +kernel
def t128192 : CertTree := (.conflictDup 3 5 7 9)
theorem t128192_ok : checkTreeNode 12 85 12 [1,3,0,8,9,0,10,6,11,2,5] [] [] t128192 = true := by
  decide +kernel
def t128191 : CertTree := (.branch false t165054 [(2,t165055),(8,t165056)])
theorem t128191_ok : checkTreeNode 12 85 12 [1,3,0,8,9,11,10,6,0,2,5] [] [] t128191 = true := by
  dsimp only [t128191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165054_ok,t165055_ok,t165056_ok]
  decide +kernel
def t128190 : CertTree := (.branch false t165051 [(5,t165052),(8,t165053)])
theorem t128190_ok : checkTreeNode 12 85 12 [1,3,11,8,9,0,10,6,0,2,5] [] [] t128190 = true := by
  dsimp only [t128190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165051_ok,t165052_ok,t165053_ok]
  decide +kernel
def t128189 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128189_ok : checkTreeNode 12 85 12 [1,3,0,8,9,0,10,6,0,2,5] [11] [] t128189 = true := by
  decide +kernel
def t128188 : CertTree := (.conflictDup 4 6 7 10)
theorem t128188_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,0,6,11,2,5] [] [] t128188 = true := by
  decide +kernel
def t128187 : CertTree := (.conflictDup 3 5 6 8)
theorem t128187_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,11,6,0,2,5] [] [] t128187 = true := by
  decide +kernel
def t128186 : CertTree := (.conflictDup 2 4 4 6)
theorem t128186_ok : checkTreeNode 12 85 12 [1,3,11,8,9,10,0,6,0,2,5] [] [] t128186 = true := by
  decide +kernel
def t128185 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128185_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,0,6,0,2,5] [11] [] t128185 = true := by
  decide +kernel
def t128184 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t128184_ok : checkTreeNode 12 85 12 [1,3,0,0,9,0,6,11,8,2,5] [] [] t128184 = true := by
  decide +kernel
def t128183 : CertTree := (.branch false t165047 [(2,t165048),(3,t165049),(7,t165050)])
theorem t128183_ok : checkTreeNode 12 85 12 [1,3,0,0,9,11,6,0,8,2,5] [] [] t128183 = true := by
  dsimp only [t128183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165047_ok,t165048_ok,t165049_ok,t165050_ok]
  decide +kernel
def t128182 : CertTree := (.branch false t165043 [(2,t165044),(5,t165045),(7,t165046)])
theorem t128182_ok : checkTreeNode 12 85 12 [1,3,0,11,9,0,6,0,8,2,5] [] [] t128182 = true := by
  dsimp only [t128182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165043_ok,t165044_ok,t165045_ok,t165046_ok]
  decide +kernel
def t128181 : CertTree := (.conflictDup 0 3 8 11)
theorem t128181_ok : checkTreeNode 12 85 12 [1,3,11,0,9,0,6,0,8,2,5] [] [] t128181 = true := by
  decide +kernel
def t128180 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t128180_ok : checkTreeNode 12 85 12 [1,3,0,0,9,0,6,0,8,2,5] [11] [] t128180 = true := by
  decide +kernel
def t128179 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t128179_ok : checkTreeNode 12 85 12 [1,3,0,9,0,0,6,11,8,2,5] [] [] t128179 = true := by
  decide +kernel
def t128178 : CertTree := (.branch false t165039 [(2,t165040),(4,t165041),(7,t165042)])
theorem t128178_ok : checkTreeNode 12 85 12 [1,3,0,9,0,11,6,0,8,2,5] [] [] t128178 = true := by
  dsimp only [t128178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165039_ok,t165040_ok,t165041_ok,t165042_ok]
  decide +kernel
def t128177 : CertTree := (.branch false t165035 [(2,t165036),(5,t165037),(7,t165038)])
theorem t128177_ok : checkTreeNode 12 85 12 [1,3,0,9,11,0,6,0,8,2,5] [] [] t128177 = true := by
  dsimp only [t128177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165035_ok,t165036_ok,t165037_ok,t165038_ok]
  decide +kernel
def t128176 : CertTree := (.conflictDup 0 3 8 11)
theorem t128176_ok : checkTreeNode 12 85 12 [1,3,11,9,0,0,6,0,8,2,5] [] [] t128176 = true := by
  decide +kernel
def t128175 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t128175_ok : checkTreeNode 12 85 12 [1,3,0,9,0,0,6,0,8,2,5] [11] [] t128175 = true := by
  decide +kernel
def t90844 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t90844_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,9,6,10,2,5] [] [] t90844 = true := by
  decide +kernel
def t90843 : CertTree := (.branch false t128257 [(2,t128258),(3,t128259),(8,t128260)])
theorem t90843_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,9,6,0,2,5] [] [] t90843 = true := by
  dsimp only [t90843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128257_ok,t128258_ok,t128259_ok,t128260_ok]
  decide +kernel
def t90842 : CertTree := (.branch false t128253 [(2,t128254),(5,t128255),(8,t128256)])
theorem t90842_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,9,6,0,2,5] [] [] t90842 = true := by
  dsimp only [t90842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128253_ok,t128254_ok,t128255_ok,t128256_ok]
  decide +kernel
def t90841 : CertTree := (.branch false t128249 [(3,t128250),(5,t128251),(8,t128252)])
theorem t90841_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,9,6,0,2,5] [] [] t90841 = true := by
  dsimp only [t90841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128249_ok,t128250_ok,t128251_ok,t128252_ok]
  decide +kernel
def t90840 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90840_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,9,6,0,2,5] [10] [] t90840 = true := by
  decide +kernel
def t90839 : CertTree := (.conflictDup 4 6 8 11)
theorem t90839_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,0,6,10,2,5] [] [] t90839 = true := by
  decide +kernel
def t90838 : CertTree := (.branch false t128245 [(2,t128246),(3,t128247),(8,t128248)])
theorem t90838_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,10,6,0,2,5] [] [] t90838 = true := by
  dsimp only [t90838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128245_ok,t128246_ok,t128247_ok,t128248_ok]
  decide +kernel
def t90837 : CertTree := (.branch false t128241 [(2,t128242),(6,t128243),(8,t128244)])
theorem t90837_ok : checkTreeNode 12 85 11 [1,3,0,10,8,9,0,6,0,2,5] [] [] t90837 = true := by
  dsimp only [t90837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128241_ok,t128242_ok,t128243_ok,t128244_ok]
  decide +kernel
def t90836 : CertTree := (.branch false t128237 [(3,t128238),(6,t128239),(8,t128240)])
theorem t90836_ok : checkTreeNode 12 85 11 [1,3,10,0,8,9,0,6,0,2,5] [] [] t90836 = true := by
  dsimp only [t90836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128237_ok,t128238_ok,t128239_ok,t128240_ok]
  decide +kernel
def t90835 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90835_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,0,6,0,2,5] [10] [] t90835 = true := by
  decide +kernel
def t90834 : CertTree := (.conflictDup 3 5 8 11)
theorem t90834_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,0,6,10,2,5] [] [] t90834 = true := by
  decide +kernel
def t90833 : CertTree := (.branch false t128233 [(2,t128234),(5,t128235),(8,t128236)])
theorem t90833_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,10,6,0,2,5] [] [] t90833 = true := by
  dsimp only [t90833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128233_ok,t128234_ok,t128235_ok,t128236_ok]
  decide +kernel
def t90832 : CertTree := (.branch false t128229 [(2,t128230),(6,t128231),(8,t128232)])
theorem t90832_ok : checkTreeNode 12 85 11 [1,3,0,9,8,10,0,6,0,2,5] [] [] t90832 = true := by
  dsimp only [t90832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128229_ok,t128230_ok,t128231_ok,t128232_ok]
  decide +kernel
def t90831 : CertTree := (.branch false t128225 [(5,t128226),(6,t128227),(8,t128228)])
theorem t90831_ok : checkTreeNode 12 85 11 [1,3,10,9,8,0,0,6,0,2,5] [] [] t90831 = true := by
  dsimp only [t90831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128225_ok,t128226_ok,t128227_ok,t128228_ok]
  decide +kernel
def t90830 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90830_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,0,6,0,2,5] [10] [] t90830 = true := by
  decide +kernel
def t90829 : CertTree := (.conflictDup 1 3 8 10)
theorem t90829_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,0,6,10,2,5] [] [] t90829 = true := by
  decide +kernel
def t90828 : CertTree := (.branch false t128221 [(3,t128222),(5,t128223),(8,t128224)])
theorem t90828_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,10,6,0,2,5] [] [] t90828 = true := by
  dsimp only [t90828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128221_ok,t128222_ok,t128223_ok,t128224_ok]
  decide +kernel
def t90827 : CertTree := (.branch false t128217 [(3,t128218),(6,t128219),(8,t128220)])
theorem t90827_ok : checkTreeNode 12 85 11 [1,3,9,0,8,10,0,6,0,2,5] [] [] t90827 = true := by
  dsimp only [t90827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128217_ok,t128218_ok,t128219_ok,t128220_ok]
  decide +kernel
def t90826 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t90826_ok : checkTreeNode 12 85 11 [1,3,9,10,8,0,0,6,0,2,5] [] [] t90826 = true := by
  decide +kernel
def t90825 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t90825_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,0,6,0,2,5] [10] [] t90825 = true := by
  decide +kernel
def t90824 : CertTree := (.dual 10003 [(357,p 0x9a231482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t90824_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,9,6,10,2,5] [] [] t90824 = true := by
  decide +kernel
def t90823 : CertTree := (.branch false t128213 [(2,t128214),(4,t128215),(8,t128216)])
theorem t90823_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,9,6,0,2,5] [] [] t90823 = true := by
  dsimp only [t90823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128213_ok,t128214_ok,t128215_ok,t128216_ok]
  decide +kernel
def t90822 : CertTree := (.branch false t128209 [(2,t128210),(5,t128211),(8,t128212)])
theorem t90822_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,9,6,0,2,5] [] [] t90822 = true := by
  dsimp only [t90822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128209_ok,t128210_ok,t128211_ok,t128212_ok]
  decide +kernel
def t90821 : CertTree := (.branch false t128205 [(4,t128206),(5,t128207),(8,t128208)])
theorem t90821_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,9,6,0,2,5] [] [] t90821 = true := by
  dsimp only [t90821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128205_ok,t128206_ok,t128207_ok,t128208_ok]
  decide +kernel
def t90820 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90820_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,9,6,0,2,5] [10] [] t90820 = true := by
  decide +kernel
def t90819 : CertTree := (.dual 4 [(1,p 0x111ce61a294824318818c2),(1,p 0x739c294a)] [])
theorem t90819_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,0,6,10,2,5] [] [] t90819 = true := by
  decide +kernel
def t90818 : CertTree := (.branch false t128201 [(2,t128202),(4,t128203),(8,t128204)])
theorem t90818_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,10,6,0,2,5] [] [] t90818 = true := by
  dsimp only [t90818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128201_ok,t128202_ok,t128203_ok,t128204_ok]
  decide +kernel
def t90817 : CertTree := (.branch false t128197 [(2,t128198),(6,t128199),(8,t128200)])
theorem t90817_ok : checkTreeNode 12 85 11 [1,3,0,8,10,9,0,6,0,2,5] [] [] t90817 = true := by
  dsimp only [t90817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128197_ok,t128198_ok,t128199_ok,t128200_ok]
  decide +kernel
def t90816 : CertTree := (.branch false t128193 [(4,t128194),(6,t128195),(8,t128196)])
theorem t90816_ok : checkTreeNode 12 85 11 [1,3,10,8,0,9,0,6,0,2,5] [] [] t90816 = true := by
  dsimp only [t90816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128193_ok,t128194_ok,t128195_ok,t128196_ok]
  decide +kernel
def t90815 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90815_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,0,6,0,2,5] [10] [] t90815 = true := by
  decide +kernel
def t90814 : CertTree := (.conflictDup 3 5 8 11)
theorem t90814_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,0,6,10,2,5] [] [] t90814 = true := by
  decide +kernel
def t90813 : CertTree := (.branch false t128189 [(2,t128190),(5,t128191),(8,t128192)])
theorem t90813_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,10,6,0,2,5] [] [] t90813 = true := by
  dsimp only [t90813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128189_ok,t128190_ok,t128191_ok,t128192_ok]
  decide +kernel
def t90812 : CertTree := (.branch false t128185 [(2,t128186),(6,t128187),(8,t128188)])
theorem t90812_ok : checkTreeNode 12 85 11 [1,3,0,8,9,10,0,6,0,2,5] [] [] t90812 = true := by
  dsimp only [t90812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128185_ok,t128186_ok,t128187_ok,t128188_ok]
  decide +kernel
def t90811 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t90811_ok : checkTreeNode 12 85 11 [1,3,10,8,9,0,0,6,0,2,5] [] [] t90811 = true := by
  decide +kernel
def t90810 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90810_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,0,6,0,2,5] [10] [] t90810 = true := by
  decide +kernel
def t90809 : CertTree := (.branch false t128180 [(2,t128181),(3,t128182),(5,t128183),(7,t128184)])
theorem t90809_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,6,0,8,2,5] [] [] t90809 = true := by
  dsimp only [t90809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128180_ok,t128181_ok,t128182_ok,t128183_ok,t128184_ok]
  decide +kernel
def t90808 : CertTree := (.branch false t128175 [(2,t128176),(4,t128177),(5,t128178),(7,t128179)])
theorem t90808_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,6,0,8,2,5] [] [] t90808 = true := by
  dsimp only [t90808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128175_ok,t128176_ok,t128177_ok,t128178_ok,t128179_ok]
  decide +kernel
def t54557 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t54557_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,0,6,9,2,5] [] [] t54557 = true := by
  decide +kernel
def t54556 : CertTree := (.branch false t90840 [(2,t90841),(3,t90842),(5,t90843),(8,t90844)])
theorem t54556_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,9,6,0,2,5] [] [] t54556 = true := by
  dsimp only [t54556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90840_ok,t90841_ok,t90842_ok,t90843_ok,t90844_ok]
  decide +kernel
def t54555 : CertTree := (.branch false t90835 [(2,t90836),(3,t90837),(6,t90838),(8,t90839)])
theorem t54555_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,0,6,0,2,5] [] [] t54555 = true := by
  dsimp only [t54555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90835_ok,t90836_ok,t90837_ok,t90838_ok,t90839_ok]
  decide +kernel
def t54554 : CertTree := (.branch false t90830 [(2,t90831),(5,t90832),(6,t90833),(8,t90834)])
theorem t54554_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,0,6,0,2,5] [] [] t54554 = true := by
  dsimp only [t54554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90830_ok,t90831_ok,t90832_ok,t90833_ok,t90834_ok]
  decide +kernel
def t54553 : CertTree := (.branch false t90825 [(3,t90826),(5,t90827),(6,t90828),(8,t90829)])
theorem t54553_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,0,6,0,2,5] [] [] t54553 = true := by
  dsimp only [t54553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90825_ok,t90826_ok,t90827_ok,t90828_ok,t90829_ok]
  decide +kernel
def t54552 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t54552_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,0,6,0,2,5] [9] [] t54552 = true := by
  decide +kernel
def t54551 : CertTree := (.dual 10002 [(1667,p 0x2679a294824418820c2),(3333,p 0x79a294a)] [])
theorem t54551_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,0,6,9,2,5] [] [] t54551 = true := by
  decide +kernel
def t54550 : CertTree := (.branch false t90820 [(2,t90821),(4,t90822),(5,t90823),(8,t90824)])
theorem t54550_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,9,6,0,2,5] [] [] t54550 = true := by
  dsimp only [t54550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90820_ok,t90821_ok,t90822_ok,t90823_ok,t90824_ok]
  decide +kernel
def t54549 : CertTree := (.branch false t90815 [(2,t90816),(4,t90817),(6,t90818),(8,t90819)])
theorem t54549_ok : checkTreeNode 12 85 10 [1,3,0,8,0,9,0,6,0,2,5] [] [] t54549 = true := by
  dsimp only [t54549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90815_ok,t90816_ok,t90817_ok,t90818_ok,t90819_ok]
  decide +kernel
def t54548 : CertTree := (.branch false t90810 [(2,t90811),(5,t90812),(6,t90813),(8,t90814)])
theorem t54548_ok : checkTreeNode 12 85 10 [1,3,0,8,9,0,0,6,0,2,5] [] [] t54548 = true := by
  dsimp only [t54548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90810_ok,t90811_ok,t90812_ok,t90813_ok,t90814_ok]
  decide +kernel
def t54547 : CertTree := (.dual 5 [(1,p 0x1729282279a2948),(2,p 0x79a294a)] [])
theorem t54547_ok : checkTreeNode 12 85 10 [1,3,9,8,0,0,0,6,0,2,5] [] [] t54547 = true := by
  decide +kernel
def t54546 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t54546_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,0,6,0,2,5] [9] [] t54546 = true := by
  decide +kernel
def t54545 : CertTree := (.conflictDup 6 8 8 11)
theorem t54545_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,6,9,8,2,5] [] [] t54545 = true := by
  decide +kernel
def t54544 : CertTree := (.conflictDup 5 7 8 11)
theorem t54544_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,6,0,8,2,5] [] [] t54544 = true := by
  decide +kernel
def t54543 : CertTree := (.advance 8 10 t90809)
theorem t54543_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,6,0,8,2,5] [] [] t54543 = true := by
  dsimp only [t54543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90809_ok]
  decide +kernel
def t54542 : CertTree := (.advance 8 10 t90808)
theorem t54542_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,6,0,8,2,5] [] [] t54542 = true := by
  dsimp only [t54542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90808_ok]
  decide +kernel
def t54541 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t54541_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,6,0,8,2,5] [] [] t54541 = true := by
  decide +kernel
def t54540 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t54540_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,6,0,8,2,5] [9] [] t54540 = true := by
  decide +kernel
def t29078 : CertTree := (.branch false t54552 [(2,t54553),(3,t54554),(5,t54555),(6,t54556),(8,t54557)])
theorem t29078_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,0,6,0,2,5] [] [] t29078 = true := by
  dsimp only [t29078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54552_ok,t54553_ok,t54554_ok,t54555_ok,t54556_ok,t54557_ok]
  decide +kernel
def t29077 : CertTree := (.branch false t54546 [(2,t54547),(4,t54548),(5,t54549),(6,t54550),(8,t54551)])
theorem t29077_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,0,6,0,2,5] [] [] t29077 = true := by
  dsimp only [t29077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54546_ok,t54547_ok,t54548_ok,t54549_ok,t54550_ok,t54551_ok]
  decide +kernel
def t29076 : CertTree := (.dual 2 [(1,p 0x29291e6962108),(1,p 0x1e6962108)] [])
theorem t29076_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,0,6,0,2,5] [] [] t29076 = true := by
  decide +kernel
def t29075 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t29075_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,0,6,0,2,5] [8] [] t29075 = true := by
  decide +kernel
def t29074 : CertTree := (.branch false t54540 [(2,t54541),(3,t54542),(4,t54543),(5,t54544),(7,t54545)])
theorem t29074_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,0,8,2,5] [] [] t29074 = true := by
  dsimp only [t29074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54540_ok,t54541_ok,t54542_ok,t54543_ok,t54544_ok,t54545_ok]
  decide +kernel
end Pure12L85
