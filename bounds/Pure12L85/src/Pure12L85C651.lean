import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180376 : CertTree := (.conflictDup 3 5 6 8)
theorem t180376_ok : checkTreeNode 12 85 13 [2,1,0,10,8,5,12,6,9,7,4] [] [] t180376 = true := by
  decide +kernel
def t180375 : CertTree := (.conflictDup 2 4 7 10)
theorem t180375_ok : checkTreeNode 12 85 13 [2,1,12,10,8,5,0,6,9,7,4] [] [] t180375 = true := by
  decide +kernel
def t180374 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180374_ok : checkTreeNode 12 85 13 [2,1,0,10,8,5,0,6,9,7,4] [12] [] t180374 = true := by
  decide +kernel
def t180373 : CertTree := (.dual 9996 [(833,p 0x34618830c2)] [])
theorem t180373_ok : checkTreeNode 12 85 13 [2,1,0,8,9,5,10,6,12,7,4] [] [] t180373 = true := by
  decide +kernel
def t180372 : CertTree := (.conflictDup 1 4 5 8)
theorem t180372_ok : checkTreeNode 12 85 13 [2,1,12,8,9,5,10,6,0,7,4] [] [] t180372 = true := by
  decide +kernel
def t180371 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180371_ok : checkTreeNode 12 85 13 [2,1,0,8,9,5,10,6,0,7,4] [12] [] t180371 = true := by
  decide +kernel
def t148730 : CertTree := (.branch false t180374 [(2,t180375),(6,t180376)])
theorem t148730_ok : checkTreeNode 12 85 12 [2,1,0,10,8,5,0,6,9,7,4] [] [] t148730 = true := by
  dsimp only [t148730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180374_ok,t180375_ok,t180376_ok]
  decide +kernel
def t148729 : CertTree := (.branch false t180371 [(2,t180372),(8,t180373)])
theorem t148729_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,10,6,0,7,4] [] [] t148729 = true := by
  dsimp only [t148729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180371_ok,t180372_ok,t180373_ok]
  decide +kernel
def t109296 : CertTree := (.conflictDup 5 7 8 10)
theorem t109296_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,10,6,8,7,4] [] [] t109296 = true := by
  decide +kernel
def t109295 : CertTree := (.conflictDup 3 5 8 11)
theorem t109295_ok : checkTreeNode 12 85 11 [2,1,0,9,10,5,0,6,8,7,4] [] [] t109295 = true := by
  decide +kernel
def t109294 : CertTree := (.conflictDup 1 3 9 11)
theorem t109294_ok : checkTreeNode 12 85 11 [2,1,10,9,0,5,0,6,8,7,4] [] [] t109294 = true := by
  decide +kernel
def t109293 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109293_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,0,6,8,7,4] [10] [] t109293 = true := by
  decide +kernel
def t109292 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t109292_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,8,6,10,7,4] [] [] t109292 = true := by
  decide +kernel
def t109291 : CertTree := (.conflictDup 3 5 5 8)
theorem t109291_ok : checkTreeNode 12 85 11 [2,1,0,9,10,5,8,6,0,7,4] [] [] t109291 = true := by
  decide +kernel
def t109290 : CertTree := (.conflictDup 1 3 9 11)
theorem t109290_ok : checkTreeNode 12 85 11 [2,1,10,9,0,5,8,6,0,7,4] [] [] t109290 = true := by
  decide +kernel
def t109289 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109289_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,8,6,0,7,4] [10] [] t109289 = true := by
  decide +kernel
def t109288 : CertTree := (.conflictDup 6 8 8 10)
theorem t109288_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,10,6,9,7,4] [] [] t109288 = true := by
  decide +kernel
def t109287 : CertTree := (.advance 9 11 t148730)
theorem t109287_ok : checkTreeNode 12 85 11 [2,1,0,10,8,5,0,6,9,7,4] [] [] t109287 = true := by
  dsimp only [t109287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148730_ok]
  decide +kernel
def t109286 : CertTree := (.conflictDup 1 3 9 11)
theorem t109286_ok : checkTreeNode 12 85 11 [2,1,10,0,8,5,0,6,9,7,4] [] [] t109286 = true := by
  decide +kernel
def t109285 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109285_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,0,6,9,7,4] [10] [] t109285 = true := by
  decide +kernel
def t109284 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t109284_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,9,6,10,7,4] [] [] t109284 = true := by
  decide +kernel
def t109283 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t109283_ok : checkTreeNode 12 85 11 [2,1,0,10,8,5,9,6,0,7,4] [] [] t109283 = true := by
  decide +kernel
def t109282 : CertTree := (.conflictDup 1 3 9 11)
theorem t109282_ok : checkTreeNode 12 85 11 [2,1,10,0,8,5,9,6,0,7,4] [] [] t109282 = true := by
  decide +kernel
def t109281 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109281_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,9,6,0,7,4] [10] [] t109281 = true := by
  decide +kernel
def t109280 : CertTree := (.conflictDup 3 5 8 10)
theorem t109280_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,0,6,10,7,4] [] [] t109280 = true := by
  decide +kernel
def t109279 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t109279_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,10,6,0,7,4] [] [] t109279 = true := by
  decide +kernel
def t109278 : CertTree := (.conflictDup 1 3 9 11)
theorem t109278_ok : checkTreeNode 12 85 11 [2,1,10,9,8,5,0,6,0,7,4] [] [] t109278 = true := by
  decide +kernel
def t109277 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109277_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,0,6,0,7,4] [10] [] t109277 = true := by
  decide +kernel
def t109276 : CertTree := (.conflictDup 6 8 8 10)
theorem t109276_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,10,6,9,7,4] [] [] t109276 = true := by
  decide +kernel
def t109275 : CertTree := (.conflictDup 4 6 7 9)
theorem t109275_ok : checkTreeNode 12 85 11 [2,1,0,8,10,5,0,6,9,7,4] [] [] t109275 = true := by
  decide +kernel
def t109274 : CertTree := (.conflictDup 1 3 9 11)
theorem t109274_ok : checkTreeNode 12 85 11 [2,1,10,8,0,5,0,6,9,7,4] [] [] t109274 = true := by
  decide +kernel
def t109273 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109273_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,0,6,9,7,4] [10] [] t109273 = true := by
  decide +kernel
def t109272 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t109272_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,6,10,7,4] [] [] t109272 = true := by
  decide +kernel
def t109271 : CertTree := (.conflictDup 4 6 6 8)
theorem t109271_ok : checkTreeNode 12 85 11 [2,1,0,8,10,5,9,6,0,7,4] [] [] t109271 = true := by
  decide +kernel
def t109270 : CertTree := (.conflictDup 1 3 9 11)
theorem t109270_ok : checkTreeNode 12 85 11 [2,1,10,8,0,5,9,6,0,7,4] [] [] t109270 = true := by
  decide +kernel
def t109269 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109269_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,6,0,7,4] [10] [] t109269 = true := by
  decide +kernel
def t109268 : CertTree := (.conflictDup 3 5 8 10)
theorem t109268_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,0,6,10,7,4] [] [] t109268 = true := by
  decide +kernel
def t109267 : CertTree := (.advance 9 11 t148729)
theorem t109267_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,10,6,0,7,4] [] [] t109267 = true := by
  dsimp only [t109267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148729_ok]
  decide +kernel
def t109266 : CertTree := (.conflictDup 1 3 9 11)
theorem t109266_ok : checkTreeNode 12 85 11 [2,1,10,8,9,5,0,6,0,7,4] [] [] t109266 = true := by
  decide +kernel
def t109265 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109265_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,0,6,0,7,4] [10] [] t109265 = true := by
  decide +kernel
def t109264 : CertTree := (.conflictDup 5 7 8 10)
theorem t109264_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,10,6,7,8,4] [] [] t109264 = true := by
  decide +kernel
def t109263 : CertTree := (.conflictDup 3 5 8 11)
theorem t109263_ok : checkTreeNode 12 85 11 [2,1,0,10,9,5,0,6,7,8,4] [] [] t109263 = true := by
  decide +kernel
def t109262 : CertTree := (.conflictDup 0 3 7 9)
theorem t109262_ok : checkTreeNode 12 85 11 [2,1,10,0,9,5,0,6,7,8,4] [] [] t109262 = true := by
  decide +kernel
def t109261 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109261_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,0,6,7,8,4] [10] [] t109261 = true := by
  decide +kernel
def t109260 : CertTree := (.conflictDup 4 6 9 11)
theorem t109260_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,0,6,7,10,4] [] [] t109260 = true := by
  decide +kernel
def t109259 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109259_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,10,6,7,0,4] [] [] t109259 = true := by
  decide +kernel
def t109258 : CertTree := (.conflictDup 0 3 7 9)
theorem t109258_ok : checkTreeNode 12 85 11 [2,1,10,8,9,5,0,6,7,0,4] [] [] t109258 = true := by
  decide +kernel
def t109257 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109257_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,0,6,7,0,4] [10] [] t109257 = true := by
  decide +kernel
def t109256 : CertTree := (.conflictDup 5 8 8 11)
theorem t109256_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,10,6,8,9,4] [] [] t109256 = true := by
  decide +kernel
def t109255 : CertTree := (.conflictDup 3 5 8 10)
theorem t109255_ok : checkTreeNode 12 85 11 [2,1,0,10,7,5,0,6,8,9,4] [] [] t109255 = true := by
  decide +kernel
def t109254 : CertTree := (.conflictDup 0 3 9 11)
theorem t109254_ok : checkTreeNode 12 85 11 [2,1,10,0,7,5,0,6,8,9,4] [] [] t109254 = true := by
  decide +kernel
def t109253 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109253_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,0,6,8,9,4] [10] [] t109253 = true := by
  decide +kernel
def t109252 : CertTree := (.conflictDup 5 8 8 11)
theorem t109252_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,10,6,9,8,4] [] [] t109252 = true := by
  decide +kernel
def t109251 : CertTree := (.conflictDup 3 5 8 10)
theorem t109251_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,0,6,9,8,4] [] [] t109251 = true := by
  decide +kernel
def t109250 : CertTree := (.conflictDup 2 4 8 10)
theorem t109250_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,0,6,9,8,4] [] [] t109250 = true := by
  decide +kernel
def t109249 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109249_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,0,6,9,8,4] [10] [] t109249 = true := by
  decide +kernel
def t109248 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109248_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,9,6,10,8,4] [] [] t109248 = true := by
  decide +kernel
def t109247 : CertTree := (.conflictDup 4 6 6 8)
theorem t109247_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,9,6,0,8,4] [] [] t109247 = true := by
  decide +kernel
def t109246 : CertTree := (.conflictDup 0 4 5 8)
theorem t109246_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,9,6,0,8,4] [] [] t109246 = true := by
  decide +kernel
def t109245 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109245_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,9,6,0,8,4] [10] [] t109245 = true := by
  decide +kernel
def t109244 : CertTree := (.conflictDup 3 5 7 9)
theorem t109244_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,0,6,10,8,4] [] [] t109244 = true := by
  decide +kernel
def t109243 : CertTree := (.conflictDup 3 5 6 8)
theorem t109243_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,10,6,0,8,4] [] [] t109243 = true := by
  decide +kernel
def t109242 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t109242_ok : checkTreeNode 12 85 11 [2,1,10,7,9,5,0,6,0,8,4] [] [] t109242 = true := by
  decide +kernel
def t109241 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109241_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,0,6,0,8,4] [10] [] t109241 = true := by
  decide +kernel
def t109240 : CertTree := (.conflictDup 5 8 8 11)
theorem t109240_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,10,6,8,9,4] [] [] t109240 = true := by
  decide +kernel
def t109239 : CertTree := (.conflictDup 3 5 8 10)
theorem t109239_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,0,6,8,9,4] [] [] t109239 = true := by
  decide +kernel
def t109238 : CertTree := (.conflictDup 0 3 9 11)
theorem t109238_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,0,6,8,9,4] [] [] t109238 = true := by
  decide +kernel
def t109237 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109237_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,0,6,8,9,4] [10] [] t109237 = true := by
  decide +kernel
def t71393 : CertTree := (.conflictDup 6 8 8 10)
theorem t71393_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,9,6,8,7,4] [] [] t71393 = true := by
  decide +kernel
def t71392 : CertTree := (.conflictDup 4 6 7 9)
theorem t71392_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,0,6,8,7,4] [] [] t71392 = true := by
  decide +kernel
def t71391 : CertTree := (.branch false t109293 [(2,t109294),(4,t109295),(6,t109296)])
theorem t71391_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,0,6,8,7,4] [] [] t71391 = true := by
  dsimp only [t71391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109293_ok,t109294_ok,t109295_ok,t109296_ok]
  decide +kernel
def t71390 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t71390_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,0,6,8,7,4] [] [] t71390 = true := by
  decide +kernel
def t71389 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t71389_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,0,6,8,7,4] [9] [] t71389 = true := by
  decide +kernel
def t71388 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t71388_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,8,6,9,7,4] [] [] t71388 = true := by
  decide +kernel
def t71387 : CertTree := (.conflictDup 4 6 6 8)
theorem t71387_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,8,6,0,7,4] [] [] t71387 = true := by
  decide +kernel
def t71386 : CertTree := (.branch false t109289 [(2,t109290),(4,t109291),(8,t109292)])
theorem t71386_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,8,6,0,7,4] [] [] t71386 = true := by
  dsimp only [t71386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109289_ok,t109290_ok,t109291_ok,t109292_ok]
  decide +kernel
def t71385 : CertTree := (.dual 2 [(1,p 0x132528162108),(1,p 0x162108)] [])
theorem t71385_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,8,6,0,7,4] [] [] t71385 = true := by
  decide +kernel
def t71384 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t71384_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,8,6,0,7,4] [9] [] t71384 = true := by
  decide +kernel
def t71383 : CertTree := (.branch false t109285 [(2,t109286),(3,t109287),(6,t109288)])
theorem t71383_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,0,6,9,7,4] [] [] t71383 = true := by
  dsimp only [t71383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109285_ok,t109286_ok,t109287_ok,t109288_ok]
  decide +kernel
def t71382 : CertTree := (.branch false t109281 [(2,t109282),(3,t109283),(8,t109284)])
theorem t71382_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,9,6,0,7,4] [] [] t71382 = true := by
  dsimp only [t71382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109281_ok,t109282_ok,t109283_ok,t109284_ok]
  decide +kernel
def t71381 : CertTree := (.branch false t109277 [(2,t109278),(6,t109279),(8,t109280)])
theorem t71381_ok : checkTreeNode 12 85 10 [2,1,0,9,8,5,0,6,0,7,4] [] [] t71381 = true := by
  dsimp only [t71381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109277_ok,t109278_ok,t109279_ok,t109280_ok]
  decide +kernel
def t71380 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t71380_ok : checkTreeNode 12 85 10 [2,1,9,0,8,5,0,6,0,7,4] [] [] t71380 = true := by
  decide +kernel
def t71379 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71379_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,0,6,0,7,4] [9] [] t71379 = true := by
  decide +kernel
def t71378 : CertTree := (.branch false t109273 [(2,t109274),(4,t109275),(6,t109276)])
theorem t71378_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,6,9,7,4] [] [] t71378 = true := by
  dsimp only [t71378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109273_ok,t109274_ok,t109275_ok,t109276_ok]
  decide +kernel
def t71377 : CertTree := (.branch false t109269 [(2,t109270),(4,t109271),(8,t109272)])
theorem t71377_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,6,0,7,4] [] [] t71377 = true := by
  dsimp only [t71377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109269_ok,t109270_ok,t109271_ok,t109272_ok]
  decide +kernel
def t71376 : CertTree := (.branch false t109265 [(2,t109266),(6,t109267),(8,t109268)])
theorem t71376_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,6,0,7,4] [] [] t71376 = true := by
  dsimp only [t71376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109265_ok,t109266_ok,t109267_ok,t109268_ok]
  decide +kernel
def t71375 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t71375_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,6,0,7,4] [] [] t71375 = true := by
  decide +kernel
def t71374 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71374_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,6,0,7,4] [9] [] t71374 = true := by
  decide +kernel
def t71373 : CertTree := (.conflictDup 6 8 8 10)
theorem t71373_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,9,6,7,8,4] [] [] t71373 = true := by
  decide +kernel
def t71372 : CertTree := (.branch false t109261 [(2,t109262),(3,t109263),(6,t109264)])
theorem t71372_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,0,6,7,8,4] [] [] t71372 = true := by
  dsimp only [t71372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109261_ok,t109262_ok,t109263_ok,t109264_ok]
  decide +kernel
def t71371 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t71371_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,0,6,7,8,4] [] [] t71371 = true := by
  decide +kernel
def t71370 : CertTree := (.conflictDup 0 3 9 11)
theorem t71370_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,0,6,7,8,4] [] [] t71370 = true := by
  decide +kernel
def t71369 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t71369_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,0,6,7,8,4] [9] [] t71369 = true := by
  decide +kernel
def t71368 : CertTree := (.conflictDup 7 9 9 11)
theorem t71368_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,6,7,9,4] [] [] t71368 = true := by
  decide +kernel
def t71367 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71367_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,6,7,0,4] [] [] t71367 = true := by
  decide +kernel
def t71366 : CertTree := (.branch false t109257 [(2,t109258),(6,t109259),(9,t109260)])
theorem t71366_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,6,7,0,4] [] [] t71366 = true := by
  dsimp only [t71366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109257_ok,t109258_ok,t109259_ok,t109260_ok]
  decide +kernel
def t71365 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t71365_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,6,7,0,4] [] [] t71365 = true := by
  decide +kernel
def t71364 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t71364_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,6,7,0,4] [9] [] t71364 = true := by
  decide +kernel
def t71363 : CertTree := (.conflictDup 6 8 9 11)
theorem t71363_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,6,0,9,4] [] [] t71363 = true := by
  decide +kernel
def t71362 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71362_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,6,9,0,4] [] [] t71362 = true := by
  decide +kernel
def t71361 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t71361_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,7,6,0,0,4] [] [] t71361 = true := by
  decide +kernel
def t71360 : CertTree := (.conflictDup 1 4 5 8)
theorem t71360_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,7,6,0,0,4] [] [] t71360 = true := by
  decide +kernel
def t71359 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71359_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,6,0,0,4] [9] [] t71359 = true := by
  decide +kernel
def t71358 : CertTree := (.branch false t109253 [(2,t109254),(3,t109255),(6,t109256)])
theorem t71358_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,6,8,9,4] [] [] t71358 = true := by
  dsimp only [t71358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109253_ok,t109254_ok,t109255_ok,t109256_ok]
  decide +kernel
def t71357 : CertTree := (.conflictDup 5 7 7 9)
theorem t71357_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,9,6,8,0,4] [] [] t71357 = true := by
  decide +kernel
def t71356 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t71356_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,0,6,8,0,4] [] [] t71356 = true := by
  decide +kernel
def t71355 : CertTree := (.conflictDup 0 3 4 6)
theorem t71355_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,0,6,8,0,4] [] [] t71355 = true := by
  decide +kernel
def t71354 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t71354_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,6,8,0,4] [9] [] t71354 = true := by
  decide +kernel
def t71353 : CertTree := (.branch false t109249 [(2,t109250),(4,t109251),(6,t109252)])
theorem t71353_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,6,9,8,4] [] [] t71353 = true := by
  dsimp only [t71353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109249_ok,t109250_ok,t109251_ok,t109252_ok]
  decide +kernel
def t71352 : CertTree := (.branch false t109245 [(2,t109246),(4,t109247),(8,t109248)])
theorem t71352_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,9,6,0,8,4] [] [] t71352 = true := by
  dsimp only [t71352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109245_ok,t109246_ok,t109247_ok,t109248_ok]
  decide +kernel
def t71351 : CertTree := (.branch false t109241 [(2,t109242),(6,t109243),(8,t109244)])
theorem t71351_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,0,6,0,8,4] [] [] t71351 = true := by
  dsimp only [t71351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109241_ok,t109242_ok,t109243_ok,t109244_ok]
  decide +kernel
def t71350 : CertTree := (.conflictDup 0 3 9 11)
theorem t71350_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,0,6,0,8,4] [] [] t71350 = true := by
  decide +kernel
def t71349 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71349_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,6,0,8,4] [9] [] t71349 = true := by
  decide +kernel
def t71348 : CertTree := (.branch false t109237 [(2,t109238),(4,t109239),(6,t109240)])
theorem t71348_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,6,8,9,4] [] [] t71348 = true := by
  dsimp only [t71348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109237_ok,t109238_ok,t109239_ok,t109240_ok]
  decide +kernel
def t71347 : CertTree := (.conflictDup 5 7 7 9)
theorem t71347_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,9,6,8,0,4] [] [] t71347 = true := by
  decide +kernel
def t71346 : CertTree := (.conflictDup 4 6 7 9)
theorem t71346_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,0,6,8,0,4] [] [] t71346 = true := by
  decide +kernel
def t71345 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t71345_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,0,6,8,0,4] [] [] t71345 = true := by
  decide +kernel
def t71344 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t71344_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,6,8,0,4] [9] [] t71344 = true := by
  decide +kernel
def t71343 : CertTree := (.conflictDup 5 7 9 11)
theorem t71343_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,6,0,9,4] [] [] t71343 = true := by
  decide +kernel
def t71342 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71342_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,6,9,0,4] [] [] t71342 = true := by
  decide +kernel
def t71341 : CertTree := (.conflictDup 4 6 6 8)
theorem t71341_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,8,6,0,0,4] [] [] t71341 = true := by
  decide +kernel
def t71340 : CertTree := (.conflictDup 0 4 5 8)
theorem t71340_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,8,6,0,0,4] [] [] t71340 = true := by
  decide +kernel
def t71339 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71339_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,6,0,0,4] [9] [] t71339 = true := by
  decide +kernel
def t38343 : CertTree := (.branch false t71389 [(2,t71390),(3,t71391),(4,t71392),(6,t71393)])
theorem t38343_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,6,8,7,4] [] [] t38343 = true := by
  dsimp only [t38343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71389_ok,t71390_ok,t71391_ok,t71392_ok,t71393_ok]
  decide +kernel
def t38342 : CertTree := (.branch false t71384 [(2,t71385),(3,t71386),(4,t71387),(8,t71388)])
theorem t38342_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,6,0,7,4] [] [] t38342 = true := by
  dsimp only [t38342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71384_ok,t71385_ok,t71386_ok,t71387_ok,t71388_ok]
  decide +kernel
def t38341 : CertTree := (.branch false t71379 [(2,t71380),(3,t71381),(6,t71382),(8,t71383)])
theorem t38341_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,6,0,7,4] [] [] t38341 = true := by
  dsimp only [t38341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71379_ok,t71380_ok,t71381_ok,t71382_ok,t71383_ok]
  decide +kernel
def t38340 : CertTree := (.branch false t71374 [(2,t71375),(4,t71376),(6,t71377),(8,t71378)])
theorem t38340_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,6,0,7,4] [] [] t38340 = true := by
  dsimp only [t38340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71374_ok,t71375_ok,t71376_ok,t71377_ok,t71378_ok]
  decide +kernel
def t38339 : CertTree := (.conflictDup 0 3 9 11)
theorem t38339_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,6,0,7,4] [] [] t38339 = true := by
  decide +kernel
def t38338 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t38338_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,6,0,7,4] [8] [] t38338 = true := by
  decide +kernel
def t38337 : CertTree := (.branch false t71369 [(2,t71370),(3,t71371),(4,t71372),(6,t71373)])
theorem t38337_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,6,7,8,4] [] [] t38337 = true := by
  dsimp only [t38337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71369_ok,t71370_ok,t71371_ok,t71372_ok,t71373_ok]
  decide +kernel
def t38336 : CertTree := (.conflictDup 5 7 7 9)
theorem t38336_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,6,7,0,4] [] [] t38336 = true := by
  decide +kernel
def t38335 : CertTree := (.conflictDup 4 6 7 9)
theorem t38335_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,6,7,0,4] [] [] t38335 = true := by
  decide +kernel
def t38334 : CertTree := (.branch false t71364 [(2,t71365),(4,t71366),(6,t71367),(9,t71368)])
theorem t38334_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,6,7,0,4] [] [] t38334 = true := by
  dsimp only [t38334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71364_ok,t71365_ok,t71366_ok,t71367_ok,t71368_ok]
  decide +kernel
def t38333 : CertTree := (.dual 10003 [(1053,p 0x172d4916a41324e61e68a41852082102),(526,p 0xb94a4911ce61a2108),(526,p 0x5a941ce71a2108),(527,p 0x5a941ce7162108)] [])
theorem t38333_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,6,7,0,4] [] [] t38333 = true := by
  decide +kernel
def t38332 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t38332_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,6,7,0,4] [8] [] t38332 = true := by
  decide +kernel
def t38331 : CertTree := (.conflictDup 5 7 9 11)
theorem t38331_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,6,0,8,4] [] [] t38331 = true := by
  decide +kernel
def t38330 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38330_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,6,8,0,4] [] [] t38330 = true := by
  decide +kernel
def t38329 : CertTree := (.conflictDup 4 6 6 8)
theorem t38329_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,7,6,0,0,4] [] [] t38329 = true := by
  decide +kernel
def t38328 : CertTree := (.branch false t71359 [(2,t71360),(4,t71361),(8,t71362),(9,t71363)])
theorem t38328_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,7,6,0,0,4] [] [] t38328 = true := by
  dsimp only [t38328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71359_ok,t71360_ok,t71361_ok,t71362_ok,t71363_ok]
  decide +kernel
def t38327 : CertTree := (.dual 9999 [(1111,p 0x175ca4a04a4e25262278841842082102),(2222,p 0x172529162108)] [])
theorem t38327_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,7,6,0,0,4] [] [] t38327 = true := by
  decide +kernel
def t38326 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38326_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,6,0,0,4] [8] [] t38326 = true := by
  decide +kernel
def t38325 : CertTree := (.conflictDup 4 6 9 11)
theorem t38325_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,6,0,8,4] [] [] t38325 = true := by
  decide +kernel
def t38324 : CertTree := (.branch false t71354 [(2,t71355),(3,t71356),(6,t71357),(9,t71358)])
theorem t38324_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,6,8,0,4] [] [] t38324 = true := by
  dsimp only [t38324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71354_ok,t71355_ok,t71356_ok,t71357_ok,t71358_ok]
  decide +kernel
def t38323 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38323_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,8,6,0,0,4] [] [] t38323 = true := by
  decide +kernel
def t38322 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38322_ok : checkTreeNode 12 85 9 [2,1,0,8,7,5,0,6,0,0,4] [] [] t38322 = true := by
  decide +kernel
def t38321 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t38321_ok : checkTreeNode 12 85 9 [2,1,8,0,7,5,0,6,0,0,4] [] [] t38321 = true := by
  decide +kernel
def t38320 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t38320_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,6,0,0,4] [8] [] t38320 = true := by
  decide +kernel
def t38319 : CertTree := (.branch false t71349 [(2,t71350),(4,t71351),(6,t71352),(8,t71353)])
theorem t38319_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,6,0,8,4] [] [] t38319 = true := by
  dsimp only [t38319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71349_ok,t71350_ok,t71351_ok,t71352_ok,t71353_ok]
  decide +kernel
def t38318 : CertTree := (.branch false t71344 [(2,t71345),(4,t71346),(6,t71347),(9,t71348)])
theorem t38318_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,6,8,0,4] [] [] t38318 = true := by
  dsimp only [t38318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71344_ok,t71345_ok,t71346_ok,t71347_ok,t71348_ok]
  decide +kernel
def t38317 : CertTree := (.branch false t71339 [(2,t71340),(4,t71341),(8,t71342),(9,t71343)])
theorem t38317_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,8,6,0,0,4] [] [] t38317 = true := by
  dsimp only [t38317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71339_ok,t71340_ok,t71341_ok,t71342_ok,t71343_ok]
  decide +kernel
def t38316 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38316_ok : checkTreeNode 12 85 9 [2,1,0,7,8,5,0,6,0,0,4] [] [] t38316 = true := by
  decide +kernel
def t38315 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t38315_ok : checkTreeNode 12 85 9 [2,1,8,7,0,5,0,6,0,0,4] [] [] t38315 = true := by
  decide +kernel
def t38314 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t38314_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,6,0,0,4] [8] [] t38314 = true := by
  decide +kernel
def t19154 : CertTree := (.branch false t38338 [(2,t38339),(3,t38340),(4,t38341),(6,t38342),(8,t38343)])
theorem t19154_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,6,0,7,4] [] [] t19154 = true := by
  dsimp only [t19154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38338_ok,t38339_ok,t38340_ok,t38341_ok,t38342_ok,t38343_ok]
  decide +kernel
def t19153 : CertTree := (.branch false t38332 [(2,t38333),(3,t38334),(4,t38335),(6,t38336),(9,t38337)])
theorem t19153_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,6,7,0,4] [] [] t19153 = true := by
  dsimp only [t19153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38332_ok,t38333_ok,t38334_ok,t38335_ok,t38336_ok,t38337_ok]
  decide +kernel
def t19152 : CertTree := (.branch false t38326 [(2,t38327),(3,t38328),(4,t38329),(8,t38330),(9,t38331)])
theorem t19152_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,7,6,0,0,4] [] [] t19152 = true := by
  dsimp only [t19152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38326_ok,t38327_ok,t38328_ok,t38329_ok,t38330_ok,t38331_ok]
  decide +kernel
def t19151 : CertTree := (.branch false t38320 [(2,t38321),(3,t38322),(6,t38323),(8,t38324),(9,t38325)])
theorem t19151_ok : checkTreeNode 12 85 8 [2,1,0,0,7,5,0,6,0,0,4] [] [] t19151 = true := by
  dsimp only [t19151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38320_ok,t38321_ok,t38322_ok,t38323_ok,t38324_ok,t38325_ok]
  decide +kernel
def t19150 : CertTree := (.branch false t38314 [(2,t38315),(4,t38316),(6,t38317),(8,t38318),(9,t38319)])
theorem t19150_ok : checkTreeNode 12 85 8 [2,1,0,7,0,5,0,6,0,0,4] [] [] t19150 = true := by
  dsimp only [t19150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38314_ok,t38315_ok,t38316_ok,t38317_ok,t38318_ok,t38319_ok]
  decide +kernel
def t19149 : CertTree := (.dual 9999 [(588,p 0x2eb96941324e62268a41852082902),(588,p 0x2eb94941120e61a58841842082102),(589,p 0x2e99294111ce61a2108),(588,p 0x2e4a521ce71a2108),(588,p 0x2e4a521ce7162108)] [])
theorem t19149_ok : checkTreeNode 12 85 8 [2,1,7,0,0,5,0,6,0,0,4] [] [] t19149 = true := by
  decide +kernel
def t19148 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t19148_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,6,0,0,4] [7] [] t19148 = true := by
  decide +kernel
def t8865 : CertTree := (.branch false t19148 [(2,t19149),(3,t19150),(4,t19151),(6,t19152),(8,t19153),(9,t19154)])
theorem t8865_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,6,0,0,4] [] [] t8865 = true := by
  dsimp only [t8865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19148_ok,t19149_ok,t19150_ok,t19151_ok,t19152_ok,t19153_ok,t19154_ok]
  decide +kernel
end Pure12L85
