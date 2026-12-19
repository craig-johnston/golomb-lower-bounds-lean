import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199211 : CertTree := (.conflictDup 0 3 8 10)
theorem t199211_ok : checkTreeNode 12 85 14 [3,1,11,0,5,9,10,7,13,2,6] [] [] t199211 = true := by
  decide +kernel
def t199210 : CertTree := (.conflictDup 2 4 4 7)
theorem t199210_ok : checkTreeNode 12 85 14 [3,1,11,13,5,9,10,7,0,2,6] [] [] t199210 = true := by
  decide +kernel
def t199209 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199209_ok : checkTreeNode 12 85 14 [3,1,11,0,5,9,10,7,0,2,6] [13] [] t199209 = true := by
  decide +kernel
def t199208 : CertTree := (.conflictDup 4 7 7 9)
theorem t199208_ok : checkTreeNode 12 85 14 [3,1,0,11,5,7,10,9,13,2,6] [] [] t199208 = true := by
  decide +kernel
def t199207 : CertTree := (.conflictDup 0 3 5 7)
theorem t199207_ok : checkTreeNode 12 85 14 [3,1,13,11,5,7,10,9,0,2,6] [] [] t199207 = true := by
  decide +kernel
def t199206 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199206_ok : checkTreeNode 12 85 14 [3,1,0,11,5,7,10,9,0,2,6] [13] [] t199206 = true := by
  decide +kernel
def t199205 : CertTree := (.conflictDup 3 5 8 10)
theorem t199205_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,11,9,13,2,6] [] [] t199205 = true := by
  decide +kernel
def t199204 : CertTree := (.conflictDup 0 4 5 8)
theorem t199204_ok : checkTreeNode 12 85 14 [3,1,13,10,5,7,11,9,0,2,6] [] [] t199204 = true := by
  decide +kernel
def t199203 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199203_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,11,9,0,2,6] [13] [] t199203 = true := by
  decide +kernel
def t199202 : CertTree := (.conflictDup 4 7 8 11)
theorem t199202_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,9,11,13,2,6] [] [] t199202 = true := by
  decide +kernel
def t199201 : CertTree := (.conflictDup 0 4 5 8)
theorem t199201_ok : checkTreeNode 12 85 14 [3,1,13,10,5,7,9,11,0,2,6] [] [] t199201 = true := by
  decide +kernel
def t199200 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199200_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,9,11,0,2,6] [13] [] t199200 = true := by
  decide +kernel
def t181310 : CertTree := (.conflictDup 4 6 8 10)
theorem t181310_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,10,7,12,2,6] [] [] t181310 = true := by
  decide +kernel
def t181309 : CertTree := (.conflictDup 1 4 4 7)
theorem t181309_ok : checkTreeNode 12 85 13 [3,1,12,11,5,9,10,7,0,2,6] [] [] t181309 = true := by
  decide +kernel
def t181308 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181308_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,10,7,0,2,6] [12] [] t181308 = true := by
  decide +kernel
def t181307 : CertTree := (.branch false t199209 [(3,t199210),(8,t199211)])
theorem t181307_ok : checkTreeNode 12 85 13 [3,1,11,0,5,9,10,7,0,2,6] [] [] t181307 = true := by
  dsimp only [t181307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199209_ok,t199210_ok,t199211_ok]
  decide +kernel
def t181306 : CertTree := (.conflictDup 6 8 8 11)
theorem t181306_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,12,7,11,2,6] [] [] t181306 = true := by
  decide +kernel
def t181305 : CertTree := (.conflictDup 1 3 8 10)
theorem t181305_ok : checkTreeNode 12 85 13 [3,1,12,10,5,9,0,7,11,2,6] [] [] t181305 = true := by
  decide +kernel
def t181304 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181304_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,0,7,11,2,6] [12] [] t181304 = true := by
  decide +kernel
def t181303 : CertTree := (.conflictDup 5 7 8 11)
theorem t181303_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,11,7,12,2,6] [] [] t181303 = true := by
  decide +kernel
def t181302 : CertTree := (.conflictDup 2 5 5 8)
theorem t181302_ok : checkTreeNode 12 85 13 [3,1,12,10,5,9,11,7,0,2,6] [] [] t181302 = true := by
  decide +kernel
def t181301 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181301_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,11,7,0,2,6] [12] [] t181301 = true := by
  decide +kernel
def t181300 : CertTree := (.conflictDup 6 8 8 11)
theorem t181300_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,7,12,11,2,6] [] [] t181300 = true := by
  decide +kernel
def t181299 : CertTree := (.conflictDup 1 3 8 10)
theorem t181299_ok : checkTreeNode 12 85 13 [3,1,12,10,5,9,7,0,11,2,6] [] [] t181299 = true := by
  decide +kernel
def t181298 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181298_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,7,0,11,2,6] [12] [] t181298 = true := by
  decide +kernel
def t181297 : CertTree := (.conflictDup 4 6 8 10)
theorem t181297_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,7,11,12,2,6] [] [] t181297 = true := by
  decide +kernel
def t181296 : CertTree := (.conflictDup 2 5 5 8)
theorem t181296_ok : checkTreeNode 12 85 13 [3,1,12,10,5,9,7,11,0,2,6] [] [] t181296 = true := by
  decide +kernel
def t181295 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181295_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,7,11,0,2,6] [12] [] t181295 = true := by
  decide +kernel
def t181294 : CertTree := (.branch false t199206 [(2,t199207),(8,t199208)])
theorem t181294_ok : checkTreeNode 12 85 13 [3,1,0,11,5,7,10,9,0,2,6] [] [] t181294 = true := by
  dsimp only [t181294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199206_ok,t199207_ok,t199208_ok]
  decide +kernel
def t181293 : CertTree := (.branch false t199203 [(2,t199204),(8,t199205)])
theorem t181293_ok : checkTreeNode 12 85 13 [3,1,0,10,5,7,11,9,0,2,6] [] [] t181293 = true := by
  dsimp only [t181293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199203_ok,t199204_ok,t199205_ok]
  decide +kernel
def t181292 : CertTree := (.branch false t199200 [(2,t199201),(8,t199202)])
theorem t181292_ok : checkTreeNode 12 85 13 [3,1,0,10,5,7,9,11,0,2,6] [] [] t181292 = true := by
  dsimp only [t181292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199200_ok,t199201_ok,t199202_ok]
  decide +kernel
def t181291 : CertTree := (.conflictDup 3 6 7 10)
theorem t181291_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,10,9,12,2,6] [] [] t181291 = true := by
  decide +kernel
def t181290 : CertTree := (.conflictDup 2 4 5 7)
theorem t181290_ok : checkTreeNode 12 85 13 [3,1,12,5,11,7,10,9,0,2,6] [] [] t181290 = true := by
  decide +kernel
def t181289 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181289_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,10,9,0,2,6] [12] [] t181289 = true := by
  decide +kernel
def t181288 : CertTree := (.conflictDup 6 8 8 11)
theorem t181288_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,11,9,12,2,6] [] [] t181288 = true := by
  decide +kernel
def t181287 : CertTree := (.conflictDup 2 5 5 8)
theorem t181287_ok : checkTreeNode 12 85 13 [3,1,12,5,10,7,11,9,0,2,6] [] [] t181287 = true := by
  decide +kernel
def t181286 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181286_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,11,9,0,2,6] [12] [] t181286 = true := by
  decide +kernel
def t181285 : CertTree := (.conflictDup 3 7 7 11)
theorem t181285_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,9,12,11,2,6] [] [] t181285 = true := by
  decide +kernel
def t181284 : CertTree := (.conflictDup 1 3 8 10)
theorem t181284_ok : checkTreeNode 12 85 13 [3,1,12,5,10,7,9,0,11,2,6] [] [] t181284 = true := by
  decide +kernel
def t181283 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181283_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,9,0,11,2,6] [12] [] t181283 = true := by
  decide +kernel
def t181282 : CertTree := (.conflictDup 6 8 8 11)
theorem t181282_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,9,11,12,2,6] [] [] t181282 = true := by
  decide +kernel
def t181281 : CertTree := (.conflictDup 2 5 5 8)
theorem t181281_ok : checkTreeNode 12 85 13 [3,1,12,5,10,7,9,11,0,2,6] [] [] t181281 = true := by
  decide +kernel
def t181280 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181280_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,9,11,0,2,6] [12] [] t181280 = true := by
  decide +kernel
def t181279 : CertTree := (.conflictDup 3 7 7 11)
theorem t181279_ok : checkTreeNode 12 85 13 [3,1,0,5,9,7,10,12,11,2,6] [] [] t181279 = true := by
  decide +kernel
def t181278 : CertTree := (.conflictDup 1 3 8 10)
theorem t181278_ok : checkTreeNode 12 85 13 [3,1,12,5,9,7,10,0,11,2,6] [] [] t181278 = true := by
  decide +kernel
def t181277 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181277_ok : checkTreeNode 12 85 13 [3,1,0,5,9,7,10,0,11,2,6] [12] [] t181277 = true := by
  decide +kernel
def t150412 : CertTree := (.conflictDup 5 7 8 11)
theorem t150412_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,9,7,11,2,6] [] [] t150412 = true := by
  decide +kernel
def t150411 : CertTree := (.conflictDup 3 5 6 8)
theorem t150411_ok : checkTreeNode 12 85 12 [3,1,0,11,5,10,9,7,0,2,6] [] [] t150411 = true := by
  decide +kernel
def t150410 : CertTree := (.conflictDup 0 3 4 6)
theorem t150410_ok : checkTreeNode 12 85 12 [3,1,11,0,5,10,9,7,0,2,6] [] [] t150410 = true := by
  decide +kernel
def t150409 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150409_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,9,7,0,2,6] [11] [] t150409 = true := by
  decide +kernel
def t150408 : CertTree := (.conflictDup 5 7 8 11)
theorem t150408_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,10,7,11,2,6] [] [] t150408 = true := by
  decide +kernel
def t150407 : CertTree := (.branch false t181308 [(2,t181309),(8,t181310)])
theorem t150407_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,10,7,0,2,6] [] [] t150407 = true := by
  dsimp only [t150407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181308_ok,t181309_ok,t181310_ok]
  decide +kernel
def t150406 : CertTree := (.advance 1 3 t181307)
theorem t150406_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,10,7,0,2,6] [] [] t150406 = true := by
  dsimp only [t150406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181307_ok]
  decide +kernel
def t150405 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150405_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,10,7,0,2,6] [11] [] t150405 = true := by
  decide +kernel
def t150404 : CertTree := (.branch false t181304 [(2,t181305),(6,t181306)])
theorem t150404_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,0,7,11,2,6] [] [] t150404 = true := by
  dsimp only [t150404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181304_ok,t181305_ok,t181306_ok]
  decide +kernel
def t150403 : CertTree := (.branch false t181301 [(2,t181302),(8,t181303)])
theorem t150403_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,11,7,0,2,6] [] [] t150403 = true := by
  dsimp only [t150403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181301_ok,t181302_ok,t181303_ok]
  decide +kernel
def t150402 : CertTree := (.conflictDup 0 3 3 5)
theorem t150402_ok : checkTreeNode 12 85 12 [3,1,11,10,5,9,0,7,0,2,6] [] [] t150402 = true := by
  decide +kernel
def t150401 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150401_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,0,7,0,2,6] [11] [] t150401 = true := by
  decide +kernel
def t150400 : CertTree := (.conflictDup 4 7 7 10)
theorem t150400_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,7,9,11,2,6] [] [] t150400 = true := by
  decide +kernel
def t150399 : CertTree := (.conflictDup 3 5 6 8)
theorem t150399_ok : checkTreeNode 12 85 12 [3,1,0,11,5,10,7,9,0,2,6] [] [] t150399 = true := by
  decide +kernel
def t150398 : CertTree := (.conflictDup 0 3 4 6)
theorem t150398_ok : checkTreeNode 12 85 12 [3,1,11,0,5,10,7,9,0,2,6] [] [] t150398 = true := by
  decide +kernel
def t150397 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150397_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,7,9,0,2,6] [11] [] t150397 = true := by
  decide +kernel
def t150396 : CertTree := (.conflictDup 4 7 7 9)
theorem t150396_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,7,10,11,2,6] [] [] t150396 = true := by
  decide +kernel
def t150395 : CertTree := (.conflictDup 3 5 5 7)
theorem t150395_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,7,10,0,2,6] [] [] t150395 = true := by
  decide +kernel
def t150394 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t150394_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,7,10,0,2,6] [] [] t150394 = true := by
  decide +kernel
def t150393 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150393_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,7,10,0,2,6] [11] [] t150393 = true := by
  decide +kernel
def t150392 : CertTree := (.branch false t181298 [(2,t181299),(7,t181300)])
theorem t150392_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,7,0,11,2,6] [] [] t150392 = true := by
  dsimp only [t150392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181298_ok,t181299_ok,t181300_ok]
  decide +kernel
def t150391 : CertTree := (.branch false t181295 [(2,t181296),(8,t181297)])
theorem t150391_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,7,11,0,2,6] [] [] t150391 = true := by
  dsimp only [t150391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181295_ok,t181296_ok,t181297_ok]
  decide +kernel
def t150390 : CertTree := (.conflictDup 2 4 4 7)
theorem t150390_ok : checkTreeNode 12 85 12 [3,1,11,10,5,9,7,0,0,2,6] [] [] t150390 = true := by
  decide +kernel
def t150389 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150389_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,7,0,0,2,6] [11] [] t150389 = true := by
  decide +kernel
def t150388 : CertTree := (.conflictDup 6 8 8 11)
theorem t150388_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,10,9,11,2,6] [] [] t150388 = true := by
  decide +kernel
def t150387 : CertTree := (.advance 4 6 t181294)
theorem t150387_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,10,9,0,2,6] [] [] t150387 = true := by
  dsimp only [t150387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181294_ok]
  decide +kernel
def t150386 : CertTree := (.conflictDup 1 3 4 6)
theorem t150386_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,10,9,0,2,6] [] [] t150386 = true := by
  decide +kernel
def t150385 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150385_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,10,9,0,2,6] [11] [] t150385 = true := by
  decide +kernel
def t150384 : CertTree := (.conflictDup 3 6 7 10)
theorem t150384_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,0,9,11,2,6] [] [] t150384 = true := by
  decide +kernel
def t150383 : CertTree := (.advance 4 6 t181293)
theorem t150383_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,11,9,0,2,6] [] [] t150383 = true := by
  dsimp only [t150383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181293_ok]
  decide +kernel
def t150382 : CertTree := (.conflictDup 1 3 4 6)
theorem t150382_ok : checkTreeNode 12 85 12 [3,1,11,10,5,7,0,9,0,2,6] [] [] t150382 = true := by
  decide +kernel
def t150381 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150381_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,0,9,0,2,6] [11] [] t150381 = true := by
  decide +kernel
def t150380 : CertTree := (.conflictDup 6 8 8 11)
theorem t150380_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,9,10,11,2,6] [] [] t150380 = true := by
  decide +kernel
def t150379 : CertTree := (.conflictDup 3 5 5 7)
theorem t150379_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,9,10,0,2,6] [] [] t150379 = true := by
  decide +kernel
def t150378 : CertTree := (.conflictDup 1 3 4 6)
theorem t150378_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,9,10,0,2,6] [] [] t150378 = true := by
  decide +kernel
def t150377 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150377_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,9,10,0,2,6] [11] [] t150377 = true := by
  decide +kernel
def t150376 : CertTree := (.dual 10000 [(3333,p 0x22420e1c318818c2),(3334,p 0x4210)] [])
theorem t150376_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,9,0,11,2,6] [] [] t150376 = true := by
  decide +kernel
def t150375 : CertTree := (.advance 4 6 t181292)
theorem t150375_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,9,11,0,2,6] [] [] t150375 = true := by
  dsimp only [t150375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181292_ok]
  decide +kernel
def t150374 : CertTree := (.conflictDup 2 4 4 7)
theorem t150374_ok : checkTreeNode 12 85 12 [3,1,11,10,5,7,9,0,0,2,6] [] [] t150374 = true := by
  decide +kernel
def t150373 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150373_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,9,0,0,2,6] [11] [] t150373 = true := by
  decide +kernel
def t150372 : CertTree := (.conflictDup 3 6 7 9)
theorem t150372_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,0,10,11,2,6] [] [] t150372 = true := by
  decide +kernel
def t150371 : CertTree := (.conflictDup 3 6 6 8)
theorem t150371_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,11,10,0,2,6] [] [] t150371 = true := by
  decide +kernel
def t150370 : CertTree := (.conflictDup 1 3 4 6)
theorem t150370_ok : checkTreeNode 12 85 12 [3,1,11,9,5,7,0,10,0,2,6] [] [] t150370 = true := by
  decide +kernel
def t150369 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150369_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,0,10,0,2,6] [11] [] t150369 = true := by
  decide +kernel
def t150368 : CertTree := (.dual 10000 [(3333,p 0x22420e1c318818c2),(3334,p 0x4210)] [])
theorem t150368_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,10,0,11,2,6] [] [] t150368 = true := by
  decide +kernel
def t150367 : CertTree := (.conflictDup 3 6 6 8)
theorem t150367_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,10,11,0,2,6] [] [] t150367 = true := by
  decide +kernel
def t150366 : CertTree := (.conflictDup 1 3 4 6)
theorem t150366_ok : checkTreeNode 12 85 12 [3,1,11,9,5,7,10,0,0,2,6] [] [] t150366 = true := by
  decide +kernel
def t150365 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150365_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,10,0,0,2,6] [11] [] t150365 = true := by
  decide +kernel
def t150364 : CertTree := (.conflictDup 6 8 8 11)
theorem t150364_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,10,9,11,2,6] [] [] t150364 = true := by
  decide +kernel
def t150363 : CertTree := (.branch false t181289 [(2,t181290),(8,t181291)])
theorem t150363_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,10,9,0,2,6] [] [] t150363 = true := by
  dsimp only [t150363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181289_ok,t181290_ok,t181291_ok]
  decide +kernel
def t150362 : CertTree := (.conflictDup 1 4 5 7)
theorem t150362_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,10,9,0,2,6] [] [] t150362 = true := by
  decide +kernel
def t150361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150361_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,10,9,0,2,6] [11] [] t150361 = true := by
  decide +kernel
def t150360 : CertTree := (.conflictDup 3 6 7 10)
theorem t150360_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,0,9,11,2,6] [] [] t150360 = true := by
  decide +kernel
def t150359 : CertTree := (.branch false t181286 [(2,t181287),(8,t181288)])
theorem t150359_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,11,9,0,2,6] [] [] t150359 = true := by
  dsimp only [t150359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181286_ok,t181287_ok,t181288_ok]
  decide +kernel
def t150358 : CertTree := (.conflictDup 1 4 4 6)
theorem t150358_ok : checkTreeNode 12 85 12 [3,1,11,5,10,7,0,9,0,2,6] [] [] t150358 = true := by
  decide +kernel
def t150357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150357_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,0,9,0,2,6] [11] [] t150357 = true := by
  decide +kernel
def t150356 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t150356_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,9,11,10,2,6] [] [] t150356 = true := by
  decide +kernel
def t150355 : CertTree := (.conflictDup 4 6 8 11)
theorem t150355_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,9,0,10,2,6] [] [] t150355 = true := by
  decide +kernel
def t150354 : CertTree := (.conflictDup 1 3 8 10)
theorem t150354_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,9,0,10,2,6] [] [] t150354 = true := by
  decide +kernel
def t150353 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150353_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,9,0,10,2,6] [11] [] t150353 = true := by
  decide +kernel
def t150352 : CertTree := (.conflictDup 6 8 8 11)
theorem t150352_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,9,10,11,2,6] [] [] t150352 = true := by
  decide +kernel
def t150351 : CertTree := (.conflictDup 3 5 5 7)
theorem t150351_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,9,10,0,2,6] [] [] t150351 = true := by
  decide +kernel
def t150350 : CertTree := (.conflictDup 2 4 5 7)
theorem t150350_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,9,10,0,2,6] [] [] t150350 = true := by
  decide +kernel
def t150349 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150349_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,9,10,0,2,6] [11] [] t150349 = true := by
  decide +kernel
def t150348 : CertTree := (.branch false t181283 [(2,t181284),(7,t181285)])
theorem t150348_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,9,0,11,2,6] [] [] t150348 = true := by
  dsimp only [t150348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181283_ok,t181284_ok,t181285_ok]
  decide +kernel
def t150347 : CertTree := (.branch false t181280 [(2,t181281),(8,t181282)])
theorem t150347_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,9,11,0,2,6] [] [] t150347 = true := by
  dsimp only [t150347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181280_ok,t181281_ok,t181282_ok]
  decide +kernel
def t150346 : CertTree := (.conflictDup 2 4 5 7)
theorem t150346_ok : checkTreeNode 12 85 12 [3,1,11,5,10,7,9,0,0,2,6] [] [] t150346 = true := by
  decide +kernel
def t150345 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150345_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,9,0,0,2,6] [11] [] t150345 = true := by
  decide +kernel
def t150344 : CertTree := (.conflictDup 3 6 7 9)
theorem t150344_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,0,10,11,2,6] [] [] t150344 = true := by
  decide +kernel
def t150343 : CertTree := (.conflictDup 3 6 6 8)
theorem t150343_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,11,10,0,2,6] [] [] t150343 = true := by
  decide +kernel
def t150342 : CertTree := (.conflictDup 2 4 4 6)
theorem t150342_ok : checkTreeNode 12 85 12 [3,1,11,5,9,7,0,10,0,2,6] [] [] t150342 = true := by
  decide +kernel
def t150341 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150341_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,0,10,0,2,6] [11] [] t150341 = true := by
  decide +kernel
def t150340 : CertTree := (.branch false t181277 [(2,t181278),(7,t181279)])
theorem t150340_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,10,0,11,2,6] [] [] t150340 = true := by
  dsimp only [t150340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181277_ok,t181278_ok,t181279_ok]
  decide +kernel
def t150339 : CertTree := (.conflictDup 3 6 6 8)
theorem t150339_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,10,11,0,2,6] [] [] t150339 = true := by
  decide +kernel
def t150338 : CertTree := (.conflictDup 1 4 5 7)
theorem t150338_ok : checkTreeNode 12 85 12 [3,1,11,5,9,7,10,0,0,2,6] [] [] t150338 = true := by
  decide +kernel
def t150337 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150337_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,10,0,0,2,6] [11] [] t150337 = true := by
  decide +kernel
def t110983 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110983_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,9,7,10,2,6] [] [] t110983 = true := by
  decide +kernel
def t110982 : CertTree := (.branch false t150409 [(2,t150410),(3,t150411),(8,t150412)])
theorem t110982_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,9,7,0,2,6] [] [] t110982 = true := by
  dsimp only [t110982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150409_ok,t150410_ok,t150411_ok,t150412_ok]
  decide +kernel
def t110981 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t110981_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,9,7,0,2,6] [] [] t110981 = true := by
  decide +kernel
def t110980 : CertTree := (.dual 9999 [(714,p 0x5cb4a0524e44831468a41852082902),(1429,p 0x52523c63142908),(714,p 0x1494863182108)] [])
theorem t110980_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,9,7,0,2,6] [] [] t110980 = true := by
  decide +kernel
def t110979 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110979_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,9,7,0,2,6] [10] [] t110979 = true := by
  decide +kernel
def t110978 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t110978_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,0,7,10,2,6] [] [] t110978 = true := by
  decide +kernel
def t110977 : CertTree := (.branch false t150405 [(2,t150406),(3,t150407),(8,t150408)])
theorem t110977_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,10,7,0,2,6] [] [] t110977 = true := by
  dsimp only [t110977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150405_ok,t150406_ok,t150407_ok,t150408_ok]
  decide +kernel
def t110976 : CertTree := (.branch false t150401 [(2,t150402),(6,t150403),(8,t150404)])
theorem t110976_ok : checkTreeNode 12 85 11 [3,1,0,10,5,9,0,7,0,2,6] [] [] t110976 = true := by
  dsimp only [t110976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150401_ok,t150402_ok,t150403_ok,t150404_ok]
  decide +kernel
def t110975 : CertTree := (.conflictDup 0 3 4 6)
theorem t110975_ok : checkTreeNode 12 85 11 [3,1,10,0,5,9,0,7,0,2,6] [] [] t110975 = true := by
  decide +kernel
def t110974 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110974_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,0,7,0,2,6] [10] [] t110974 = true := by
  decide +kernel
def t110973 : CertTree := (.conflictDup 6 8 8 11)
theorem t110973_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,10,9,2,6] [] [] t110973 = true := by
  decide +kernel
def t110972 : CertTree := (.conflictDup 5 7 8 11)
theorem t110972_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,7,0,9,2,6] [] [] t110972 = true := by
  decide +kernel
def t110971 : CertTree := (.dual 10000 [(556,p 0x2e5a0e44831439882c518828c2),(555,p 0x2e520e44731439882c518828c2),(1667,p 0x318c)] [])
theorem t110971_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,7,0,9,2,6] [] [] t110971 = true := by
  decide +kernel
def t110970 : CertTree := (.conflictDup 1 3 8 10)
theorem t110970_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,7,0,9,2,6] [] [] t110970 = true := by
  decide +kernel
def t110969 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110969_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,0,9,2,6] [10] [] t110969 = true := by
  decide +kernel
def t110968 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110968_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,9,10,2,6] [] [] t110968 = true := by
  decide +kernel
def t110967 : CertTree := (.branch false t150397 [(2,t150398),(3,t150399),(8,t150400)])
theorem t110967_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,7,9,0,2,6] [] [] t110967 = true := by
  dsimp only [t110967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150397_ok,t150398_ok,t150399_ok,t150400_ok]
  decide +kernel
def t110966 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t110966_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,7,9,0,2,6] [] [] t110966 = true := by
  decide +kernel
def t110965 : CertTree := (.dual 9999 [(714,p 0x5cb4a0524e44831468a41852082902),(1429,p 0x52523c63142908),(714,p 0x1494863182108)] [])
theorem t110965_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,7,9,0,2,6] [] [] t110965 = true := by
  decide +kernel
def t110964 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110964_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,9,0,2,6] [10] [] t110964 = true := by
  decide +kernel
def t110963 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t110963_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,7,0,10,2,6] [] [] t110963 = true := by
  decide +kernel
def t110962 : CertTree := (.branch false t150393 [(2,t150394),(3,t150395),(8,t150396)])
theorem t110962_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,7,10,0,2,6] [] [] t110962 = true := by
  dsimp only [t110962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150393_ok,t150394_ok,t150395_ok,t150396_ok]
  decide +kernel
def t110961 : CertTree := (.branch false t150389 [(2,t150390),(7,t150391),(8,t150392)])
theorem t110961_ok : checkTreeNode 12 85 11 [3,1,0,10,5,9,7,0,0,2,6] [] [] t110961 = true := by
  dsimp only [t110961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150389_ok,t150390_ok,t150391_ok,t150392_ok]
  decide +kernel
def t110960 : CertTree := (.conflictDup 0 3 4 6)
theorem t110960_ok : checkTreeNode 12 85 11 [3,1,10,0,5,9,7,0,0,2,6] [] [] t110960 = true := by
  decide +kernel
def t110959 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110959_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,7,0,0,2,6] [10] [] t110959 = true := by
  decide +kernel
def t110958 : CertTree := (.conflictDup 4 6 8 10)
theorem t110958_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,9,10,2,6] [] [] t110958 = true := by
  decide +kernel
def t110957 : CertTree := (.branch false t150385 [(2,t150386),(3,t150387),(8,t150388)])
theorem t110957_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,10,9,0,2,6] [] [] t110957 = true := by
  dsimp only [t110957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150385_ok,t150386_ok,t150387_ok,t150388_ok]
  decide +kernel
def t110956 : CertTree := (.branch false t150381 [(2,t150382),(6,t150383),(8,t150384)])
theorem t110956_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,0,9,0,2,6] [] [] t110956 = true := by
  dsimp only [t110956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150381_ok,t150382_ok,t150383_ok,t150384_ok]
  decide +kernel
def t110955 : CertTree := (.dual 10000 [(3333,p 0x52523c73982108),(3334,p 0x12948739c2108),(3333,p 0x2108)] [])
theorem t110955_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,0,9,0,2,6] [] [] t110955 = true := by
  decide +kernel
def t110954 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110954_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,9,0,2,6] [10] [] t110954 = true := by
  decide +kernel
def t110953 : CertTree := (.conflictDup 4 6 8 10)
theorem t110953_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,9,0,10,2,6] [] [] t110953 = true := by
  decide +kernel
def t110952 : CertTree := (.branch false t150377 [(2,t150378),(3,t150379),(8,t150380)])
theorem t110952_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,9,10,0,2,6] [] [] t110952 = true := by
  dsimp only [t110952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150377_ok,t150378_ok,t150379_ok,t150380_ok]
  decide +kernel
def t110951 : CertTree := (.branch false t150373 [(2,t150374),(7,t150375),(8,t150376)])
theorem t110951_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,9,0,0,2,6] [] [] t110951 = true := by
  dsimp only [t110951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150373_ok,t150374_ok,t150375_ok,t150376_ok]
  decide +kernel
def t110950 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t110950_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,9,0,0,2,6] [] [] t110950 = true := by
  decide +kernel
def t110949 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110949_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,9,0,0,2,6] [10] [] t110949 = true := by
  decide +kernel
def t110948 : CertTree := (.conflictDup 4 6 8 10)
theorem t110948_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,0,0,10,2,6] [] [] t110948 = true := by
  decide +kernel
def t110947 : CertTree := (.branch false t150369 [(2,t150370),(6,t150371),(8,t150372)])
theorem t110947_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,0,10,0,2,6] [] [] t110947 = true := by
  dsimp only [t110947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150369_ok,t150370_ok,t150371_ok,t150372_ok]
  decide +kernel
def t110946 : CertTree := (.branch false t150365 [(2,t150366),(7,t150367),(8,t150368)])
theorem t110946_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,10,0,0,2,6] [] [] t110946 = true := by
  dsimp only [t110946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150365_ok,t150366_ok,t150367_ok,t150368_ok]
  decide +kernel
def t110945 : CertTree := (.conflictDup 0 3 3 5)
theorem t110945_ok : checkTreeNode 12 85 11 [3,1,10,9,5,7,0,0,0,2,6] [] [] t110945 = true := by
  decide +kernel
def t110944 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110944_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,0,0,0,2,6] [10] [] t110944 = true := by
  decide +kernel
def t110943 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t110943_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,9,10,2,6] [] [] t110943 = true := by
  decide +kernel
def t110942 : CertTree := (.branch false t150361 [(2,t150362),(4,t150363),(8,t150364)])
theorem t110942_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,10,9,0,2,6] [] [] t110942 = true := by
  dsimp only [t110942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150361_ok,t150362_ok,t150363_ok,t150364_ok]
  decide +kernel
def t110941 : CertTree := (.branch false t150357 [(2,t150358),(6,t150359),(8,t150360)])
theorem t110941_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,0,9,0,2,6] [] [] t110941 = true := by
  dsimp only [t110941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150357_ok,t150358_ok,t150359_ok,t150360_ok]
  decide +kernel
def t110940 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t110940_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,0,9,0,2,6] [] [] t110940 = true := by
  decide +kernel
def t110939 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110939_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,9,0,2,6] [10] [] t110939 = true := by
  decide +kernel
def t110938 : CertTree := (.branch false t150353 [(2,t150354),(4,t150355),(7,t150356)])
theorem t110938_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,9,0,10,2,6] [] [] t110938 = true := by
  dsimp only [t110938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150353_ok,t150354_ok,t150355_ok,t150356_ok]
  decide +kernel
def t110937 : CertTree := (.branch false t150349 [(2,t150350),(4,t150351),(8,t150352)])
theorem t110937_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,9,10,0,2,6] [] [] t110937 = true := by
  dsimp only [t110937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150349_ok,t150350_ok,t150351_ok,t150352_ok]
  decide +kernel
def t110936 : CertTree := (.branch false t150345 [(2,t150346),(7,t150347),(8,t150348)])
theorem t110936_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,9,0,0,2,6] [] [] t110936 = true := by
  dsimp only [t110936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150345_ok,t150346_ok,t150347_ok,t150348_ok]
  decide +kernel
def t110935 : CertTree := (.conflictDup 1 4 5 7)
theorem t110935_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,9,0,0,2,6] [] [] t110935 = true := by
  decide +kernel
def t110934 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110934_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,9,0,0,2,6] [10] [] t110934 = true := by
  decide +kernel
def t110933 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce),(1667,p 0x39ce)] [])
theorem t110933_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,0,0,10,2,6] [] [] t110933 = true := by
  decide +kernel
def t110932 : CertTree := (.branch false t150341 [(2,t150342),(6,t150343),(8,t150344)])
theorem t110932_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,0,10,0,2,6] [] [] t110932 = true := by
  dsimp only [t110932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150341_ok,t150342_ok,t150343_ok,t150344_ok]
  decide +kernel
def t110931 : CertTree := (.branch false t150337 [(2,t150338),(7,t150339),(8,t150340)])
theorem t110931_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,10,0,0,2,6] [] [] t110931 = true := by
  dsimp only [t110931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150337_ok,t150338_ok,t150339_ok,t150340_ok]
  decide +kernel
def t110930 : CertTree := (.conflictDup 1 4 4 6)
theorem t110930_ok : checkTreeNode 12 85 11 [3,1,10,5,9,7,0,0,0,2,6] [] [] t110930 = true := by
  decide +kernel
def t110929 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110929_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,0,0,0,2,6] [10] [] t110929 = true := by
  decide +kernel
def t72932 : CertTree := (.dual 33 [(2,p 0x2e890628f2c518828c2),(1,p 0x2278e628d1c318818c2),(2,p 0x2278c628b1c318818c2),(3,p 0xf34631458e18c4)] [])
theorem t72932_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,7,9,2,6] [] [] t72932 = true := by
  decide +kernel
def t72931 : CertTree := (.branch false t110979 [(2,t110980),(3,t110981),(5,t110982),(8,t110983)])
theorem t72931_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,9,7,0,2,6] [] [] t72931 = true := by
  dsimp only [t72931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110979_ok,t110980_ok,t110981_ok,t110982_ok,t110983_ok]
  decide +kernel
def t72930 : CertTree := (.branch false t110974 [(2,t110975),(3,t110976),(6,t110977),(8,t110978)])
theorem t72930_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,0,7,0,2,6] [] [] t72930 = true := by
  dsimp only [t72930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110974_ok,t110975_ok,t110976_ok,t110977_ok,t110978_ok]
  decide +kernel
def t72929 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t72929_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,0,7,0,2,6] [] [] t72929 = true := by
  decide +kernel
def t72928 : CertTree := (.dual 10 [(1,p 0xb96941544831468a41852082902),(1,p 0x1494913463142108)] [])
theorem t72928_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,0,7,0,2,6] [] [] t72928 = true := by
  decide +kernel
def t72927 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t72927_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,7,0,2,6] [9] [] t72927 = true := by
  decide +kernel
def t72926 : CertTree := (.branch false t110969 [(2,t110970),(3,t110971),(5,t110972),(7,t110973)])
theorem t72926_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,0,9,2,6] [] [] t72926 = true := by
  dsimp only [t72926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110969_ok,t110970_ok,t110971_ok,t110972_ok,t110973_ok]
  decide +kernel
def t72925 : CertTree := (.branch false t110964 [(2,t110965),(3,t110966),(5,t110967),(8,t110968)])
theorem t72925_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,9,0,2,6] [] [] t72925 = true := by
  dsimp only [t72925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110964_ok,t110965_ok,t110966_ok,t110967_ok,t110968_ok]
  decide +kernel
def t72924 : CertTree := (.branch false t110959 [(2,t110960),(3,t110961),(7,t110962),(8,t110963)])
theorem t72924_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,7,0,0,2,6] [] [] t72924 = true := by
  dsimp only [t72924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110959_ok,t110960_ok,t110961_ok,t110962_ok,t110963_ok]
  decide +kernel
def t72923 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t72923_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,7,0,0,2,6] [] [] t72923 = true := by
  decide +kernel
def t72922 : CertTree := (.dual 10000 [(769,p 0xbae4a0e44831468a41852082902),(1539,p 0xba2420e3c63142908),(769,p 0x4210)] [])
theorem t72922_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,7,0,0,2,6] [] [] t72922 = true := by
  decide +kernel
def t72921 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72921_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,0,0,2,6] [9] [] t72921 = true := by
  decide +kernel
def t72920 : CertTree := (.dual 5 [(1,p 0x2288e730b1c318818c2),(1,p 0x44739c58e18c4),(1,p 0x44739c2108)] [])
theorem t72920_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,0,9,2,6] [] [] t72920 = true := by
  decide +kernel
def t72919 : CertTree := (.branch false t110954 [(2,t110955),(3,t110956),(6,t110957),(8,t110958)])
theorem t72919_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,9,0,2,6] [] [] t72919 = true := by
  dsimp only [t72919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110954_ok,t110955_ok,t110956_ok,t110957_ok,t110958_ok]
  decide +kernel
def t72918 : CertTree := (.branch false t110949 [(2,t110950),(3,t110951),(7,t110952),(8,t110953)])
theorem t72918_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,9,0,0,2,6] [] [] t72918 = true := by
  dsimp only [t72918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110949_ok,t110950_ok,t110951_ok,t110952_ok,t110953_ok]
  decide +kernel
def t72917 : CertTree := (.branch false t110944 [(2,t110945),(6,t110946),(7,t110947),(8,t110948)])
theorem t72917_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,0,0,0,2,6] [] [] t72917 = true := by
  dsimp only [t72917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110944_ok,t110945_ok,t110946_ok,t110947_ok,t110948_ok]
  decide +kernel
def t72916 : CertTree := (.dual 5 [(1,p 0x5d14473982908),(1,p 0x1544739c2908),(1,p 0x44739c2108)] [])
theorem t72916_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,0,0,0,2,6] [] [] t72916 = true := by
  decide +kernel
def t72915 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72915_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,0,0,2,6] [9] [] t72915 = true := by
  decide +kernel
def t72914 : CertTree := (.dual 10002 [(833,p 0x5d120e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t72914_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,0,9,2,6] [] [] t72914 = true := by
  decide +kernel
def t72913 : CertTree := (.branch false t110939 [(2,t110940),(4,t110941),(6,t110942),(8,t110943)])
theorem t72913_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,9,0,2,6] [] [] t72913 = true := by
  dsimp only [t72913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110939_ok,t110940_ok,t110941_ok,t110942_ok,t110943_ok]
  decide +kernel
def t72912 : CertTree := (.branch false t110934 [(2,t110935),(4,t110936),(7,t110937),(8,t110938)])
theorem t72912_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,9,0,0,2,6] [] [] t72912 = true := by
  dsimp only [t72912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110934_ok,t110935_ok,t110936_ok,t110937_ok,t110938_ok]
  decide +kernel
def t72911 : CertTree := (.branch false t110929 [(2,t110930),(6,t110931),(7,t110932),(8,t110933)])
theorem t72911_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,0,0,0,2,6] [] [] t72911 = true := by
  dsimp only [t72911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110929_ok,t110930_ok,t110931_ok,t110932_ok,t110933_ok]
  decide +kernel
def t72910 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t72910_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,0,0,0,2,6] [] [] t72910 = true := by
  decide +kernel
def t72909 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72909_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,0,0,2,6] [9] [] t72909 = true := by
  decide +kernel
def t39430 : CertTree := (.branch false t72927 [(2,t72928),(3,t72929),(5,t72930),(6,t72931),(8,t72932)])
theorem t39430_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,7,0,2,6] [] [] t39430 = true := by
  dsimp only [t39430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72927_ok,t72928_ok,t72929_ok,t72930_ok,t72931_ok,t72932_ok]
  decide +kernel
def t39429 : CertTree := (.branch false t72921 [(2,t72922),(3,t72923),(5,t72924),(7,t72925),(8,t72926)])
theorem t39429_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,7,0,0,2,6] [] [] t39429 = true := by
  dsimp only [t39429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72921_ok,t72922_ok,t72923_ok,t72924_ok,t72925_ok,t72926_ok]
  decide +kernel
def t39428 : CertTree := (.branch false t72915 [(2,t72916),(3,t72917),(6,t72918),(7,t72919),(8,t72920)])
theorem t39428_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,0,0,0,2,6] [] [] t39428 = true := by
  dsimp only [t39428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72915_ok,t72916_ok,t72917_ok,t72918_ok,t72919_ok,t72920_ok]
  decide +kernel
def t39427 : CertTree := (.branch false t72909 [(2,t72910),(4,t72911),(6,t72912),(7,t72913),(8,t72914)])
theorem t39427_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,0,0,0,2,6] [] [] t39427 = true := by
  dsimp only [t39427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72909_ok,t72910_ok,t72911_ok,t72912_ok,t72913_ok,t72914_ok]
  decide +kernel
def t19579 : CertTree := (.dual 10001 [(1667,p 0xaa278c628b1c318818c2),(1666,p 0x89e68c628b1c318818c2),(1667,p 0x113c63182108),(1667,p 0x739c2108)] [])
theorem t19579_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,0,7,2,6] [] [] t19579 = true := by
  decide +kernel
def t19578 : CertTree := (.advance 9 11 t39430)
theorem t19578_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,7,0,2,6] [] [] t19578 = true := by
  dsimp only [t19578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39430_ok]
  decide +kernel
def t19577 : CertTree := (.advance 9 11 t39429)
theorem t19577_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,7,0,0,2,6] [] [] t19577 = true := by
  dsimp only [t19577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39429_ok]
  decide +kernel
def t19576 : CertTree := (.advance 9 11 t39428)
theorem t19576_ok : checkTreeNode 12 85 8 [3,1,0,0,5,7,0,0,0,2,6] [] [] t19576 = true := by
  dsimp only [t19576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39428_ok]
  decide +kernel
def t19575 : CertTree := (.dual 10000 [(741,p 0x175d544831439882c518828c2),(370,p 0x175d344731439882c518828c2),(741,p 0xaa279a318a)] [])
theorem t19575_ok : checkTreeNode 12 85 8 [3,1,0,7,5,0,0,0,0,2,6] [] [] t19575 = true := by
  decide +kernel
def t19574 : CertTree := (.conflictDup 1 3 9 11)
theorem t19574_ok : checkTreeNode 12 85 8 [3,1,7,0,5,0,0,0,0,2,6] [] [] t19574 = true := by
  decide +kernel
def t19573 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t19573_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,0,0,2,6] [7] [] t19573 = true := by
  decide +kernel
def t19572 : CertTree := (.dual 10003 [(1429,p 0xba689e31482c418820c2),(1428,p 0x79a294a)] [])
theorem t19572_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,0,7,2,6] [] [] t19572 = true := by
  decide +kernel
def t19571 : CertTree := (.dual 8 [(1,p 0x172d282a89e39482c518820c2),(1,p 0x318c)] [])
theorem t19571_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,7,0,2,6] [] [] t19571 = true := by
  decide +kernel
def t19570 : CertTree := (.dual 8 [(1,p 0x175ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t19570_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,7,0,0,2,6] [] [] t19570 = true := by
  decide +kernel
def t19569 : CertTree := (.advance 9 11 t39427)
theorem t19569_ok : checkTreeNode 12 85 8 [3,1,0,5,0,7,0,0,0,2,6] [] [] t19569 = true := by
  dsimp only [t19569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39427_ok]
  decide +kernel
def t19568 : CertTree := (.dual 10000 [(741,p 0x175d544831439882c518828c2),(370,p 0x175d344731439882c518828c2),(741,p 0xaa279a318a)] [])
theorem t19568_ok : checkTreeNode 12 85 8 [3,1,0,5,7,0,0,0,0,2,6] [] [] t19568 = true := by
  decide +kernel
def t19567 : CertTree := (.conflictDup 1 3 9 11)
theorem t19567_ok : checkTreeNode 12 85 8 [3,1,7,5,0,0,0,0,0,2,6] [] [] t19567 = true := by
  decide +kernel
def t19566 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t19566_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,0,0,2,6] [7] [] t19566 = true := by
  decide +kernel
def t8992 : CertTree := (.branch false t19573 [(2,t19574),(3,t19575),(5,t19576),(6,t19577),(7,t19578),(8,t19579)])
theorem t8992_ok : checkTreeNode 12 85 7 [3,1,0,0,5,0,0,0,0,2,6] [] [] t8992 = true := by
  dsimp only [t8992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19573_ok,t19574_ok,t19575_ok,t19576_ok,t19577_ok,t19578_ok,t19579_ok]
  decide +kernel
def t8991 : CertTree := (.dual 9996 [(256,p 0xb96b50b5a4baea92628f34618830c2),(513,p 0xb96b50b5a4baa890628f2c518828c2),(513,p 0xb96b50b5a49a278c628b1c318818c2),(256,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t8991_ok : checkTreeNode 12 85 7 [3,1,0,0,5,0,0,0,6,2,0] [] [] t8991 = true := by
  decide +kernel
def t8990 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a890628d2c518828c2),(1,p 0xb96b5172d282a890628d2c418820c2),(2,p 0xb5ac318c)] [])
theorem t8990_ok : checkTreeNode 12 85 7 [3,1,0,0,5,0,0,6,0,2,0] [] [] t8990 = true := by
  decide +kernel
def t8989 : CertTree := (.dual 9999 [(833,p 0xb96b5175ca41c990628f2c518828c2),(834,p 0xb96b51744841c78c628b1c318818c2)] [])
theorem t8989_ok : checkTreeNode 12 85 7 [3,1,0,0,5,0,6,0,0,2,0] [] [] t8989 = true := by
  decide +kernel
def t8988 : CertTree := (.dual 10003 [(667,p 0xb96b5175d728e610728f34618830c2),(222,p 0xb96b5175511ce60e728d1c318818c2),(222,p 0xb96b5175511ce60e728b1c318818c2),(222,p 0x172d6a2a88e73891c318818c2)] [])
theorem t8988_ok : checkTreeNode 12 85 7 [3,1,0,0,5,6,0,0,0,2,0] [] [] t8988 = true := by
  decide +kernel
def t8987 : CertTree := (.dual 8 [(1,p 0xb96b5175d544731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t8987_ok : checkTreeNode 12 85 7 [3,1,0,6,5,0,0,0,0,2,0] [] [] t8987 = true := by
  decide +kernel
def t8986 : CertTree := (.dual 48 [(2,p 0xb96b5175d74c831478c41852082902),(1,p 0xb96b5175d344731468a41842082102),(2,p 0xb96b5175d144731468841842082102),(3,p 0xb96b5174513c63142908),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t8986_ok : checkTreeNode 12 85 7 [3,1,6,0,5,0,0,0,0,2,0] [] [] t8986 = true := by
  decide +kernel
def t8985 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t8985_ok : checkTreeNode 12 85 7 [3,1,0,0,5,0,0,0,0,2,0] [6] [] t8985 = true := by
  decide +kernel
def t8984 : CertTree := (.branch false t19566 [(2,t19567),(4,t19568),(5,t19569),(6,t19570),(7,t19571),(8,t19572)])
theorem t8984_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,0,0,0,2,6] [] [] t8984 = true := by
  dsimp only [t8984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19566_ok,t19567_ok,t19568_ok,t19569_ok,t19570_ok,t19571_ok,t19572_ok]
  decide +kernel
def t8983 : CertTree := (.dual 10004 [(146,p 0xb96b50b5a4baeba241483c718830c2),(631,p 0xb96b50b5a4baa89e39482c518820c2),(485,p 0xb96b50b5a4ba289e314824418820c2),(49,p 0x172d6a1e7962948),(48,p 0x172d6a1e6962948),(49,p 0x172d6a1e318c),(4369,p 0x5ad6)] [])
theorem t8983_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,0,0,6,2,0] [] [] t8983 = true := by
  decide +kernel
def t8982 : CertTree := (.dual 50 [(1,p 0xb96b5172d282eaa2414834618830c2),(1,p 0xb96b5172d282eaa2414834518828c2),(4,p 0xb96b5172d282689e31482c418820c2)] [])
theorem t8982_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,0,6,0,2,0] [] [] t8982 = true := by
  decide +kernel
def t8981 : CertTree := (.dual 10004 [(146,p 0xb96b5175cb41cba241483c718830c2),(631,p 0xb96b5175ca41c89e39482c518820c2),(485,p 0xb96b5175c841c89e314824418820c2),(49,p 0xb96b50a4a47962948),(48,p 0xb96b50a4a46962948),(49,p 0xb96b50a4a4318c),(4369,p 0x5ad6)] [])
theorem t8981_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,6,0,0,2,0] [] [] t8981 = true := by
  decide +kernel
def t8980 : CertTree := (.dual 10002 [(417,p 0xb96b5175d728e622394834618830c2),(416,p 0xb96b5175d320e61e394824418820c2),(417,p 0xb96b51755120e61e314824418820c2),(417,p 0xb5ac4a52)] [])
theorem t8980_ok : checkTreeNode 12 85 7 [3,1,0,5,0,6,0,0,0,2,0] [] [] t8980 = true := by
  decide +kernel
def t8979 : CertTree := (.dual 10004 [(146,p 0xb96b5175d75c831441883c718830c2),(631,p 0xb96b5175d544731439882c518820c2),(485,p 0xb96b5175d1447314318824418820c2),(49,p 0x2e5ad429291e398c),(97,p 0x2e5ad429291e318c),(4369,p 0x5ad6)] [])
theorem t8979_ok : checkTreeNode 12 85 7 [3,1,0,5,6,0,0,0,0,2,0] [] [] t8979 = true := by
  decide +kernel
def t8978 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t8978_ok : checkTreeNode 12 85 7 [3,1,6,5,0,0,0,0,0,2,0] [] [] t8978 = true := by
  decide +kernel
def t8977 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t8977_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,0,0,0,2,0] [6] [] t8977 = true := by
  decide +kernel
def t3393 : CertTree := (.branch false t8985 [(2,t8986),(3,t8987),(5,t8988),(6,t8989),(7,t8990),(8,t8991),(10,t8992)])
theorem t3393_ok : checkTreeNode 12 85 6 [3,1,0,0,5,0,0,0,0,2,0] [] [] t3393 = true := by
  dsimp only [t3393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8985_ok,t8986_ok,t8987_ok,t8988_ok,t8989_ok,t8990_ok,t8991_ok,t8992_ok]
  decide +kernel
def t3392 : CertTree := (.branch false t8977 [(2,t8978),(4,t8979),(5,t8980),(6,t8981),(7,t8982),(8,t8983),(10,t8984)])
theorem t3392_ok : checkTreeNode 12 85 6 [3,1,0,5,0,0,0,0,0,2,0] [] [] t3392 = true := by
  dsimp only [t3392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8977_ok,t8978_ok,t8979_ok,t8980_ok,t8981_ok,t8982_ok,t8983_ok,t8984_ok]
  decide +kernel
def t3391 : CertTree := (.dual 10000 [(806,p 0x172d6a2eba689e68a41842082102),(162,p 0x172d6a2eaa279a58841842082102),(80,p 0x5cb5a8baa89e6962106),(162,p 0x5cb5a8ba289e6962106),(484,p 0x172d6a2e8a279a2908),(241,p 0x172d6a2e8a279a2108),(162,p 0x172d6a2e89e7962108),(1451,p 0x5cb5a889e6962108)] [])
theorem t3391_ok : checkTreeNode 12 85 6 [3,1,5,0,0,0,0,0,0,2,0] [] [] t3391 = true := by
  decide +kernel
def t3390 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f34518828c2),(1,p 0x2e5ad45d74d13cd2c418820c2),(2,p 0x2e5ad45d74513cd24418820c2),(3,p 0x2e5ad45d144f34b1c318818c2),(1,p 0x5cb5a889e6962108),(15,p 0x5ad6)] [])
theorem t3390_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,0,0,0,2,0] [5] [] t3390 = true := by
  decide +kernel
def t3309 : CertTree := (.dual 10000 [(645,p 0xbaeaa699e68a41852082902),(323,p 0xbaa9a679a48841842082102),(2903,p 0xba689e6962108),(1290,p 0x9a279a294a)] [])
theorem t3309_ok : checkTreeNode 12 85 6 [2,1,5,0,0,0,0,0,0,0,4] [] [] t3309 = true := by
  decide +kernel
end Pure12L85
