import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228990 : CertTree := (.conflictDup 1 4 7 10)
theorem t228990_ok : checkTreeNode 11 72 17 [1,3,6,16,5,8,7,11,12,2] [] [] t228990 = true := by
  decide +kernel
def t228989 : CertTree := (.dual 1 [] [])
theorem t228989_ok : checkTreeNode 11 72 17 [1,3,6,0,5,8,7,11,12,2] [16] [] t228989 = true := by
  decide +kernel
def t226763 : CertTree := (.branch false t228989 [(3,t228990)])
theorem t226763_ok : checkTreeNode 11 72 16 [1,3,6,0,5,8,7,11,12,2] [] [] t226763 = true := by
  dsimp only [t226763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228989_ok,t228990_ok]
  decide +kernel
def t226762 : CertTree := (.conflictDup 0 3 7 10)
theorem t226762_ok : checkTreeNode 11 72 16 [1,3,15,8,5,9,11,7,10,2] [6] [] t226762 = true := by
  decide +kernel
def t226761 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226761_ok : checkTreeNode 11 72 16 [1,3,0,8,5,9,11,7,10,2] [15,6] [] t226761 = true := by
  decide +kernel
def t222414 : CertTree := (.advance 5 7 t226763)
theorem t222414_ok : checkTreeNode 11 72 15 [1,3,6,0,5,8,7,11,12,2] [] [] t222414 = true := by
  dsimp only [t222414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226763_ok]
  decide +kernel
def t222413 : CertTree := (.branch false t226761 [(2,t226762)])
theorem t222413_ok : checkTreeNode 11 72 15 [1,3,0,8,5,9,11,7,10,2] [6] [] t222413 = true := by
  dsimp only [t222413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226761_ok,t226762_ok]
  decide +kernel
def t212306 : CertTree := (.conflictDup 1 4 7 10)
theorem t212306_ok : checkTreeNode 11 72 14 [1,3,6,13,5,11,7,8,12,2] [] [] t212306 = true := by
  decide +kernel
def t212305 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t212305_ok : checkTreeNode 11 72 14 [1,3,6,0,5,11,7,8,12,2] [13] [] t212305 = true := by
  decide +kernel
def t212304 : CertTree := (.advance 8 10 t222414)
theorem t212304_ok : checkTreeNode 11 72 14 [1,3,6,0,5,8,7,11,12,2] [] [] t212304 = true := by
  dsimp only [t212304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222414_ok]
  decide +kernel
def t212303 : CertTree := (.conflictDup 4 7 7 10)
theorem t212303_ok : checkTreeNode 11 72 14 [1,3,6,0,5,7,11,8,13,2] [] [] t212303 = true := by
  decide +kernel
def t212302 : CertTree := (.conflictDup 2 4 6 8)
theorem t212302_ok : checkTreeNode 11 72 14 [1,3,6,13,5,7,11,8,0,2] [] [] t212302 = true := by
  decide +kernel
def t212301 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t212301_ok : checkTreeNode 11 72 14 [1,3,6,0,5,7,11,8,0,2] [13] [] t212301 = true := by
  decide +kernel
def t212300 : CertTree := (.conflictDup 3 6 7 10)
theorem t212300_ok : checkTreeNode 11 72 14 [1,3,6,11,5,7,0,8,13,2] [] [] t212300 = true := by
  decide +kernel
def t212299 : CertTree := (.conflictDup 0 4 6 8)
theorem t212299_ok : checkTreeNode 11 72 14 [1,3,6,11,5,7,13,8,0,2] [] [] t212299 = true := by
  decide +kernel
def t212298 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t212298_ok : checkTreeNode 11 72 14 [1,3,6,11,5,7,0,8,0,2] [13] [] t212298 = true := by
  decide +kernel
def t212297 : CertTree := (.conflictDup 5 7 8 10)
theorem t212297_ok : checkTreeNode 11 72 14 [1,3,6,0,5,7,8,11,13,2] [] [] t212297 = true := by
  decide +kernel
def t212296 : CertTree := (.conflictDup 2 4 6 8)
theorem t212296_ok : checkTreeNode 11 72 14 [1,3,6,13,5,7,8,11,0,2] [] [] t212296 = true := by
  decide +kernel
def t212295 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t212295_ok : checkTreeNode 11 72 14 [1,3,6,0,5,7,8,11,0,2] [13] [] t212295 = true := by
  decide +kernel
def t212294 : CertTree := (.advance 4 6 t222413)
theorem t212294_ok : checkTreeNode 11 72 14 [1,3,0,8,5,9,11,7,10,2] [6] [] t212294 = true := by
  dsimp only [t212294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222413_ok]
  decide +kernel
def t192484 : CertTree := (.conflictDup 5 7 7 10)
theorem t192484_ok : checkTreeNode 11 72 13 [1,3,6,0,5,12,8,7,11,2] [] [] t192484 = true := by
  decide +kernel
def t192483 : CertTree := (.conflictDup 2 4 7 9)
theorem t192483_ok : checkTreeNode 11 72 13 [1,3,6,12,5,0,8,7,11,2] [] [] t192483 = true := by
  decide +kernel
def t192482 : CertTree := (.dual 7 [(1,p 0x44731458a41852082102)] [])
theorem t192482_ok : checkTreeNode 11 72 13 [1,3,6,0,5,0,8,7,11,2] [12] [] t192482 = true := by
  decide +kernel
def t192481 : CertTree := (.conflictDup 5 7 7 9)
theorem t192481_ok : checkTreeNode 11 72 13 [1,3,6,0,5,11,8,7,12,2] [] [] t192481 = true := by
  decide +kernel
def t192480 : CertTree := (.conflictDup 1 5 5 8)
theorem t192480_ok : checkTreeNode 11 72 13 [1,3,6,12,5,11,8,7,0,2] [] [] t192480 = true := by
  decide +kernel
def t192479 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192479_ok : checkTreeNode 11 72 13 [1,3,6,0,5,11,8,7,0,2] [12] [] t192479 = true := by
  decide +kernel
def t192478 : CertTree := (.conflictDup 0 4 7 10)
theorem t192478_ok : checkTreeNode 11 72 13 [1,3,6,11,5,0,8,7,12,2] [] [] t192478 = true := by
  decide +kernel
def t192477 : CertTree := (.conflictDup 1 4 5 7)
theorem t192477_ok : checkTreeNode 11 72 13 [1,3,6,11,5,12,8,7,0,2] [] [] t192477 = true := by
  decide +kernel
def t192476 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t192476_ok : checkTreeNode 11 72 13 [1,3,6,11,5,0,8,7,0,2] [12] [] t192476 = true := by
  decide +kernel
def t192475 : CertTree := (.conflictDup 5 7 7 9)
theorem t192475_ok : checkTreeNode 11 72 13 [1,3,6,0,5,8,11,7,12,2] [] [] t192475 = true := by
  decide +kernel
def t192474 : CertTree := (.conflictDup 2 4 6 8)
theorem t192474_ok : checkTreeNode 11 72 13 [1,3,6,12,5,8,11,7,0,2] [] [] t192474 = true := by
  decide +kernel
def t192473 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192473_ok : checkTreeNode 11 72 13 [1,3,6,0,5,8,11,7,0,2] [12] [] t192473 = true := by
  decide +kernel
def t192472 : CertTree := (.conflictDup 0 4 7 10)
theorem t192472_ok : checkTreeNode 11 72 13 [1,3,6,11,5,8,0,7,12,2] [] [] t192472 = true := by
  decide +kernel
def t192471 : CertTree := (.conflictDup 1 4 5 7)
theorem t192471_ok : checkTreeNode 11 72 13 [1,3,6,11,5,8,12,7,0,2] [] [] t192471 = true := by
  decide +kernel
def t192470 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192470_ok : checkTreeNode 11 72 13 [1,3,6,11,5,8,0,7,0,2] [12] [] t192470 = true := by
  decide +kernel
def t192469 : CertTree := (.conflictDup 5 7 7 9)
theorem t192469_ok : checkTreeNode 11 72 13 [1,3,6,0,5,12,7,8,11,2] [] [] t192469 = true := by
  decide +kernel
def t192468 : CertTree := (.conflictDup 1 4 7 10)
theorem t192468_ok : checkTreeNode 11 72 13 [1,3,6,12,5,0,7,8,11,2] [] [] t192468 = true := by
  decide +kernel
def t192467 : CertTree := (.dual 7 [(1,p 0x44731458a41852082102)] [])
theorem t192467_ok : checkTreeNode 11 72 13 [1,3,6,0,5,0,7,8,11,2] [12] [] t192467 = true := by
  decide +kernel
def t192466 : CertTree := (.branch false t212305 [(3,t212306)])
theorem t192466_ok : checkTreeNode 11 72 13 [1,3,6,0,5,11,7,8,12,2] [] [] t192466 = true := by
  dsimp only [t192466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212305_ok,t212306_ok]
  decide +kernel
def t192465 : CertTree := (.conflictDup 1 5 5 8)
theorem t192465_ok : checkTreeNode 11 72 13 [1,3,6,12,5,11,7,8,0,2] [] [] t192465 = true := by
  decide +kernel
def t192464 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192464_ok : checkTreeNode 11 72 13 [1,3,6,0,5,11,7,8,0,2] [12] [] t192464 = true := by
  decide +kernel
def t192463 : CertTree := (.conflictDup 2 5 7 10)
theorem t192463_ok : checkTreeNode 11 72 13 [1,3,6,11,5,0,7,8,12,2] [] [] t192463 = true := by
  decide +kernel
def t192462 : CertTree := (.conflictDup 2 4 4 6)
theorem t192462_ok : checkTreeNode 11 72 13 [1,3,6,11,5,12,7,8,0,2] [] [] t192462 = true := by
  decide +kernel
def t192461 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t192461_ok : checkTreeNode 11 72 13 [1,3,6,11,5,0,7,8,0,2] [12] [] t192461 = true := by
  decide +kernel
def t192460 : CertTree := (.advance 4 6 t212304)
theorem t192460_ok : checkTreeNode 11 72 13 [1,3,6,0,5,8,7,11,12,2] [] [] t192460 = true := by
  dsimp only [t192460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212304_ok]
  decide +kernel
def t192459 : CertTree := (.conflictDup 2 4 6 8)
theorem t192459_ok : checkTreeNode 11 72 13 [1,3,6,12,5,8,7,11,0,2] [] [] t192459 = true := by
  decide +kernel
def t192458 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192458_ok : checkTreeNode 11 72 13 [1,3,6,0,5,8,7,11,0,2] [12] [] t192458 = true := by
  decide +kernel
def t192457 : CertTree := (.branch false t212301 [(3,t212302),(8,t212303)])
theorem t192457_ok : checkTreeNode 11 72 13 [1,3,6,0,5,7,11,8,0,2] [] [] t192457 = true := by
  dsimp only [t192457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212301_ok,t212302_ok,t212303_ok]
  decide +kernel
def t192456 : CertTree := (.branch false t212298 [(6,t212299),(8,t212300)])
theorem t192456_ok : checkTreeNode 11 72 13 [1,3,6,11,5,7,0,8,0,2] [] [] t192456 = true := by
  dsimp only [t192456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212298_ok,t212299_ok,t212300_ok]
  decide +kernel
def t192455 : CertTree := (.branch false t212295 [(3,t212296),(8,t212297)])
theorem t192455_ok : checkTreeNode 11 72 13 [1,3,6,0,5,7,8,11,0,2] [] [] t192455 = true := by
  dsimp only [t192455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212295_ok,t212296_ok,t212297_ok]
  decide +kernel
def t192454 : CertTree := (.advance 3 5 t212294)
theorem t192454_ok : checkTreeNode 11 72 13 [1,3,0,8,5,9,11,7,10,2] [6] [] t192454 = true := by
  dsimp only [t192454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212294_ok]
  decide +kernel
def t163277 : CertTree := (.branch false t192482 [(3,t192483),(5,t192484)])
theorem t163277_ok : checkTreeNode 11 72 12 [1,3,6,0,5,0,8,7,11,2] [] [] t163277 = true := by
  dsimp only [t163277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192482_ok,t192483_ok,t192484_ok]
  decide +kernel
def t163276 : CertTree := (.branch false t192479 [(3,t192480),(8,t192481)])
theorem t163276_ok : checkTreeNode 11 72 12 [1,3,6,0,5,11,8,7,0,2] [] [] t163276 = true := by
  dsimp only [t163276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192479_ok,t192480_ok,t192481_ok]
  decide +kernel
def t163275 : CertTree := (.branch false t192476 [(5,t192477),(8,t192478)])
theorem t163275_ok : checkTreeNode 11 72 12 [1,3,6,11,5,0,8,7,0,2] [] [] t163275 = true := by
  dsimp only [t163275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192476_ok,t192477_ok,t192478_ok]
  decide +kernel
def t163274 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t163274_ok : checkTreeNode 11 72 12 [1,3,6,0,5,0,8,7,0,2] [11] [] t163274 = true := by
  decide +kernel
def t163273 : CertTree := (.conflictDup 4 6 8 10)
theorem t163273_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,0,7,11,2] [] [] t163273 = true := by
  decide +kernel
def t163272 : CertTree := (.branch false t192473 [(3,t192474),(8,t192475)])
theorem t163272_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,11,7,0,2] [] [] t163272 = true := by
  dsimp only [t163272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192473_ok,t192474_ok,t192475_ok]
  decide +kernel
def t163271 : CertTree := (.branch false t192470 [(6,t192471),(8,t192472)])
theorem t163271_ok : checkTreeNode 11 72 12 [1,3,6,11,5,8,0,7,0,2] [] [] t163271 = true := by
  dsimp only [t163271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192470_ok,t192471_ok,t192472_ok]
  decide +kernel
def t163270 : CertTree := (.dual 2 [(1,p 0x14948739c2108)] [])
theorem t163270_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,0,7,0,2] [11] [] t163270 = true := by
  decide +kernel
def t163269 : CertTree := (.branch false t192467 [(3,t192468),(5,t192469)])
theorem t163269_ok : checkTreeNode 11 72 12 [1,3,6,0,5,0,7,8,11,2] [] [] t163269 = true := by
  dsimp only [t163269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192467_ok,t192468_ok,t192469_ok]
  decide +kernel
def t163268 : CertTree := (.branch false t192464 [(3,t192465),(8,t192466)])
theorem t163268_ok : checkTreeNode 11 72 12 [1,3,6,0,5,11,7,8,0,2] [] [] t163268 = true := by
  dsimp only [t163268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192464_ok,t192465_ok,t192466_ok]
  decide +kernel
def t163267 : CertTree := (.branch false t192461 [(5,t192462),(8,t192463)])
theorem t163267_ok : checkTreeNode 11 72 12 [1,3,6,11,5,0,7,8,0,2] [] [] t163267 = true := by
  dsimp only [t163267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192461_ok,t192462_ok,t192463_ok]
  decide +kernel
def t163266 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t163266_ok : checkTreeNode 11 72 12 [1,3,6,0,5,0,7,8,0,2] [11] [] t163266 = true := by
  decide +kernel
def t163265 : CertTree := (.conflictDup 4 6 8 10)
theorem t163265_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,7,0,11,2] [] [] t163265 = true := by
  decide +kernel
def t163264 : CertTree := (.branch false t192458 [(3,t192459),(8,t192460)])
theorem t163264_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,7,11,0,2] [] [] t163264 = true := by
  dsimp only [t163264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192458_ok,t192459_ok,t192460_ok]
  decide +kernel
def t163263 : CertTree := (.conflictDup 1 4 4 7)
theorem t163263_ok : checkTreeNode 11 72 12 [1,3,6,11,5,8,7,0,0,2] [] [] t163263 = true := by
  decide +kernel
def t163262 : CertTree := (.dual 8 [(1,p 0x1554841c58a41842082102),(1,p 0x5512107122106),(2,p 0x264210)] [])
theorem t163262_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,7,0,0,2] [11] [] t163262 = true := by
  decide +kernel
def t163261 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t163261_ok : checkTreeNode 11 72 12 [1,3,6,0,5,7,0,8,11,2] [] [] t163261 = true := by
  decide +kernel
def t163260 : CertTree := (.advance 4 6 t192457)
theorem t163260_ok : checkTreeNode 11 72 12 [1,3,6,0,5,7,11,8,0,2] [] [] t163260 = true := by
  dsimp only [t163260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192457_ok]
  decide +kernel
def t163259 : CertTree := (.advance 4 6 t192456)
theorem t163259_ok : checkTreeNode 11 72 12 [1,3,6,11,5,7,0,8,0,2] [] [] t163259 = true := by
  dsimp only [t163259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192456_ok]
  decide +kernel
def t163258 : CertTree := (.dual 8 [(1,p 0x2a525044739858a41842082102),(1,p 0x1494911ce6122106),(2,p 0x94a439ce)] [])
theorem t163258_ok : checkTreeNode 11 72 12 [1,3,6,0,5,7,0,8,0,2] [11] [] t163258 = true := by
  decide +kernel
def t163257 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t163257_ok : checkTreeNode 11 72 12 [1,3,6,0,5,7,8,0,11,2] [] [] t163257 = true := by
  decide +kernel
def t163256 : CertTree := (.advance 4 6 t192455)
theorem t163256_ok : checkTreeNode 11 72 12 [1,3,6,0,5,7,8,11,0,2] [] [] t163256 = true := by
  dsimp only [t163256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192455_ok]
  decide +kernel
def t163255 : CertTree := (.conflictDup 1 4 4 7)
theorem t163255_ok : checkTreeNode 11 72 12 [1,3,6,11,5,7,8,0,0,2] [] [] t163255 = true := by
  decide +kernel
def t163254 : CertTree := (.dual 8 [(1,p 0x1554841c58a41842082102),(1,p 0x5512107122106),(2,p 0x264210)] [])
theorem t163254_ok : checkTreeNode 11 72 12 [1,3,6,0,5,7,8,0,0,2] [11] [] t163254 = true := by
  decide +kernel
def t163253 : CertTree := (.advance 8 10 t192454)
theorem t163253_ok : checkTreeNode 11 72 12 [1,3,0,8,5,9,11,7,10,2] [6] [] t163253 = true := by
  dsimp only [t163253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192454_ok]
  decide +kernel
def t163252 : CertTree := (.conflictDup 2 4 7 10)
theorem t163252_ok : checkTreeNode 11 72 12 [1,3,11,8,5,9,0,7,10,2] [6] [] t163252 = true := by
  decide +kernel
def t163251 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163251_ok : checkTreeNode 11 72 12 [1,3,0,8,5,9,0,7,10,2] [11,6] [] t163251 = true := by
  decide +kernel
def t126674 : CertTree := (.branch false t163274 [(3,t163275),(5,t163276),(8,t163277)])
theorem t126674_ok : checkTreeNode 11 72 11 [1,3,6,0,5,0,8,7,0,2] [] [] t126674 = true := by
  dsimp only [t126674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163274_ok,t163275_ok,t163276_ok,t163277_ok]
  decide +kernel
def t126673 : CertTree := (.branch false t163270 [(3,t163271),(6,t163272),(8,t163273)])
theorem t126673_ok : checkTreeNode 11 72 11 [1,3,6,0,5,8,0,7,0,2] [] [] t126673 = true := by
  dsimp only [t126673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163270_ok,t163271_ok,t163272_ok,t163273_ok]
  decide +kernel
def t126672 : CertTree := (.branch false t163266 [(3,t163267),(5,t163268),(8,t163269)])
theorem t126672_ok : checkTreeNode 11 72 11 [1,3,6,0,5,0,7,8,0,2] [] [] t126672 = true := by
  dsimp only [t126672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163266_ok,t163267_ok,t163268_ok,t163269_ok]
  decide +kernel
def t126671 : CertTree := (.branch false t163262 [(3,t163263),(7,t163264),(8,t163265)])
theorem t126671_ok : checkTreeNode 11 72 11 [1,3,6,0,5,8,7,0,0,2] [] [] t126671 = true := by
  dsimp only [t126671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163262_ok,t163263_ok,t163264_ok,t163265_ok]
  decide +kernel
def t126670 : CertTree := (.branch false t163258 [(3,t163259),(6,t163260),(8,t163261)])
theorem t126670_ok : checkTreeNode 11 72 11 [1,3,6,0,5,7,0,8,0,2] [] [] t126670 = true := by
  dsimp only [t126670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163258_ok,t163259_ok,t163260_ok,t163261_ok]
  decide +kernel
def t126669 : CertTree := (.branch false t163254 [(3,t163255),(7,t163256),(8,t163257)])
theorem t126669_ok : checkTreeNode 11 72 11 [1,3,6,0,5,7,8,0,0,2] [] [] t126669 = true := by
  dsimp only [t126669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163254_ok,t163255_ok,t163256_ok,t163257_ok]
  decide +kernel
def t126668 : CertTree := (.branch false t163251 [(2,t163252),(6,t163253)])
theorem t126668_ok : checkTreeNode 11 72 11 [1,3,0,8,5,9,0,7,10,2] [6] [] t126668 = true := by
  dsimp only [t126668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163251_ok,t163252_ok,t163253_ok]
  decide +kernel
def t126667 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t126667_ok : checkTreeNode 11 72 11 [1,3,0,8,5,9,10,7,0,2] [6] [] t126667 = true := by
  decide +kernel
def t126666 : CertTree := (.conflictDup 0 3 4 6)
theorem t126666_ok : checkTreeNode 11 72 11 [1,3,10,8,5,9,0,7,0,2] [6] [] t126666 = true := by
  decide +kernel
def t126665 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126665_ok : checkTreeNode 11 72 11 [1,3,0,8,5,9,0,7,0,2] [10,6] [] t126665 = true := by
  decide +kernel
def t87484 : CertTree := (.advance 0 3 t126674)
theorem t87484_ok : checkTreeNode 11 72 10 [1,3,6,0,5,0,8,7,0,2] [] [] t87484 = true := by
  dsimp only [t87484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126674_ok]
  decide +kernel
def t87483 : CertTree := (.advance 0 3 t126673)
theorem t87483_ok : checkTreeNode 11 72 10 [1,3,6,0,5,8,0,7,0,2] [] [] t87483 = true := by
  dsimp only [t87483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126673_ok]
  decide +kernel
def t87482 : CertTree := (.advance 0 3 t126672)
theorem t87482_ok : checkTreeNode 11 72 10 [1,3,6,0,5,0,7,8,0,2] [] [] t87482 = true := by
  dsimp only [t87482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126672_ok]
  decide +kernel
def t87481 : CertTree := (.advance 0 3 t126671)
theorem t87481_ok : checkTreeNode 11 72 10 [1,3,6,0,5,8,7,0,0,2] [] [] t87481 = true := by
  dsimp only [t87481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126671_ok]
  decide +kernel
def t87480 : CertTree := (.advance 0 3 t126670)
theorem t87480_ok : checkTreeNode 11 72 10 [1,3,6,0,5,7,0,8,0,2] [] [] t87480 = true := by
  dsimp only [t87480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126670_ok]
  decide +kernel
def t87479 : CertTree := (.advance 0 3 t126669)
theorem t87479_ok : checkTreeNode 11 72 10 [1,3,6,0,5,7,8,0,0,2] [] [] t87479 = true := by
  dsimp only [t87479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126669_ok]
  decide +kernel
def t87478 : CertTree := (.dual 4 [(1,p 0x89a318a24318818c2),(2,p 0x1e318c)] [])
theorem t87478_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,0,7,9,2] [6] [] t87478 = true := by
  decide +kernel
def t87477 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87477_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,9,7,0,2] [6] [] t87477 = true := by
  decide +kernel
def t87476 : CertTree := (.branch false t126665 [(2,t126666),(6,t126667),(8,t126668)])
theorem t87476_ok : checkTreeNode 11 72 10 [1,3,0,8,5,9,0,7,0,2] [6] [] t87476 = true := by
  dsimp only [t87476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126665_ok,t126666_ok,t126667_ok,t126668_ok]
  decide +kernel
def t87475 : CertTree := (.conflictDup 0 3 3 5)
theorem t87475_ok : checkTreeNode 11 72 10 [1,3,9,8,5,0,0,7,0,2] [6] [] t87475 = true := by
  decide +kernel
def t87474 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t87474_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,0,7,0,2] [9,6] [] t87474 = true := by
  decide +kernel
def t87473 : CertTree := (.dual 10000 [(1429,p 0x78c628b24318818c2),(1428,p 0x68c628b1c318818c2),(2857,p 0x63182108)] [])
theorem t87473_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,9,8,2] [6] [] t87473 = true := by
  decide +kernel
def t87472 : CertTree := (.dual 10000 [(1111,p 0xa90838b1c318818c2),(2222,p 0x10840b1c318818c2),(3334,p 0x84202108)] [])
theorem t87472_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,7,0,8,2] [6] [] t87472 = true := by
  decide +kernel
def t87471 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t87471_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,7,0,8,2] [6] [] t87471 = true := by
  decide +kernel
def t87470 : CertTree := (.dual 8 [(1,p 0x2a520e44731468a41842082102),(1,p 0x42103463142108)] [])
theorem t87470_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,7,0,8,2] [6] [] t87470 = true := by
  decide +kernel
def t87469 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87469_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,0,8,2] [9,6] [] t87469 = true := by
  decide +kernel
def t52518 : CertTree := (.conflictDup 0 3 8 10)
theorem t52518_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,0,7,8,2] [] [] t52518 = true := by
  decide +kernel
def t52517 : CertTree := (.advance 1 3 t87484)
theorem t52517_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,8,7,0,2] [] [] t52517 = true := by
  dsimp only [t52517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87484_ok]
  decide +kernel
def t52516 : CertTree := (.advance 1 3 t87483)
theorem t52516_ok : checkTreeNode 11 72 9 [1,3,6,0,5,8,0,7,0,2] [] [] t52516 = true := by
  dsimp only [t52516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87483_ok]
  decide +kernel
def t52515 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t52515_ok : checkTreeNode 11 72 9 [1,3,6,8,5,0,0,7,0,2] [] [] t52515 = true := by
  decide +kernel
def t52514 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t52514_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,0,7,0,2] [8] [] t52514 = true := by
  decide +kernel
def t52513 : CertTree := (.conflictDup 0 3 8 10)
theorem t52513_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,7,0,8,2] [] [] t52513 = true := by
  decide +kernel
def t52512 : CertTree := (.advance 1 3 t87482)
theorem t52512_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,7,8,0,2] [] [] t52512 = true := by
  dsimp only [t52512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87482_ok]
  decide +kernel
def t52511 : CertTree := (.advance 1 3 t87481)
theorem t52511_ok : checkTreeNode 11 72 9 [1,3,6,0,5,8,7,0,0,2] [] [] t52511 = true := by
  dsimp only [t52511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87481_ok]
  decide +kernel
def t52510 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t52510_ok : checkTreeNode 11 72 9 [1,3,6,8,5,0,7,0,0,2] [] [] t52510 = true := by
  decide +kernel
def t52509 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t52509_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,7,0,0,2] [8] [] t52509 = true := by
  decide +kernel
def t52508 : CertTree := (.conflictDup 0 3 8 10)
theorem t52508_ok : checkTreeNode 11 72 9 [1,3,6,0,5,7,0,0,8,2] [] [] t52508 = true := by
  decide +kernel
def t52507 : CertTree := (.advance 1 3 t87480)
theorem t52507_ok : checkTreeNode 11 72 9 [1,3,6,0,5,7,0,8,0,2] [] [] t52507 = true := by
  dsimp only [t52507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87480_ok]
  decide +kernel
def t52506 : CertTree := (.advance 1 3 t87479)
theorem t52506_ok : checkTreeNode 11 72 9 [1,3,6,0,5,7,8,0,0,2] [] [] t52506 = true := by
  dsimp only [t52506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87479_ok]
  decide +kernel
def t52505 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t52505_ok : checkTreeNode 11 72 9 [1,3,6,8,5,7,0,0,0,2] [] [] t52505 = true := by
  decide +kernel
def t52504 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t52504_ok : checkTreeNode 11 72 9 [1,3,6,0,5,7,0,0,0,2] [8] [] t52504 = true := by
  decide +kernel
def t52503 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t52503_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,7,8,2] [6] [] t52503 = true := by
  decide +kernel
def t52502 : CertTree := (.dual 10003 [(667,p 0xa94940a49c890628f2c518828c2),(1333,p 0x54a4a078c628b1c318818c2),(667,p 0x1294863182108)] [])
theorem t52502_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,8,7,0,2] [6] [] t52502 = true := by
  decide +kernel
def t52501 : CertTree := (.dual 5001 [(278,p 0xa94941520e610728f2c518828c2),(833,p 0x54a4a088e730b1c318818c2)] [])
theorem t52501_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,0,7,0,2] [6] [] t52501 = true := by
  decide +kernel
def t52500 : CertTree := (.branch false t87474 [(2,t87475),(5,t87476),(6,t87477),(8,t87478)])
theorem t52500_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,0,7,0,2] [6] [] t52500 = true := by
  dsimp only [t52500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87474_ok,t87475_ok,t87476_ok,t87477_ok,t87478_ok]
  decide +kernel
def t52499 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t52499_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,0,7,0,2] [6] [] t52499 = true := by
  decide +kernel
def t52498 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t52498_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,7,0,2] [8,6] [] t52498 = true := by
  decide +kernel
def t52497 : CertTree := (.branch false t87469 [(2,t87470),(3,t87471),(5,t87472),(7,t87473)])
theorem t52497_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,0,8,2] [6] [] t52497 = true := by
  dsimp only [t52497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87469_ok,t87470_ok,t87471_ok,t87472_ok,t87473_ok]
  decide +kernel
def t52496 : CertTree := (.dual 10003 [(667,p 0xa94940a49c890628f2c518828c2),(1333,p 0x54a4a078c628b1c318818c2),(667,p 0x1294863182108)] [])
theorem t52496_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,8,0,2] [6] [] t52496 = true := by
  decide +kernel
def t52495 : CertTree := (.dual 10001 [(435,p 0xaaa520e210610828f2c518828c2),(435,p 0x2aa90838d1c318818c2),(1304,p 0x2a990838b1c318818c2),(869,p 0x1521081618c6)] [])
theorem t52495_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,7,0,0,2] [6] [] t52495 = true := by
  decide +kernel
def t52494 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44731439882c518828c2),(1667,p 0x548420318c)] [])
theorem t52494_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,7,0,0,2] [6] [] t52494 = true := by
  decide +kernel
def t52493 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t52493_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,7,0,0,2] [6] [] t52493 = true := by
  decide +kernel
def t52492 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t52492_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,0,0,2] [8,6] [] t52492 = true := by
  decide +kernel
def t26908 : CertTree := (.conflictDup 1 3 8 10)
theorem t26908_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,0,7,2] [] [] t26908 = true := by
  decide +kernel
def t26907 : CertTree := (.branch false t52514 [(3,t52515),(5,t52516),(6,t52517),(8,t52518)])
theorem t26907_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,7,0,2] [] [] t26907 = true := by
  dsimp only [t26907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52514_ok,t52515_ok,t52516_ok,t52517_ok,t52518_ok]
  decide +kernel
def t26906 : CertTree := (.branch false t52509 [(3,t52510),(5,t52511),(7,t52512),(8,t52513)])
theorem t26906_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,7,0,0,2] [] [] t26906 = true := by
  dsimp only [t26906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52509_ok,t52510_ok,t52511_ok,t52512_ok,t52513_ok]
  decide +kernel
def t26905 : CertTree := (.branch false t52504 [(3,t52505),(6,t52506),(7,t52507),(8,t52508)])
theorem t26905_ok : checkTreeNode 11 72 8 [1,3,6,0,5,7,0,0,0,2] [] [] t26905 = true := by
  dsimp only [t26905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52504_ok,t52505_ok,t52506_ok,t52507_ok,t52508_ok]
  decide +kernel
def t26904 : CertTree := (.dual 10 [(1,p 0x155554473143988),(1,p 0xaa279a318a),(1,p 0x2a89e318c)] [])
theorem t26904_ok : checkTreeNode 11 72 8 [1,3,6,7,5,0,0,0,0,2] [] [] t26904 = true := by
  decide +kernel
def t26903 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t26903_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,0,0,2] [7] [] t26903 = true := by
  decide +kernel
def t26902 : CertTree := (.dual 1 [(1,p 0x44f18c61218c6)] [])
theorem t26902_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,0,7,2] [6] [] t26902 = true := by
  decide +kernel
def t26901 : CertTree := (.branch false t52498 [(2,t52499),(3,t52500),(5,t52501),(6,t52502),(8,t52503)])
theorem t26901_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,7,0,2] [6] [] t26901 = true := by
  dsimp only [t26901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52498_ok,t52499_ok,t52500_ok,t52501_ok,t52502_ok,t52503_ok]
  decide +kernel
def t26900 : CertTree := (.branch false t52492 [(2,t52493),(3,t52494),(5,t52495),(7,t52496),(8,t52497)])
theorem t26900_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,7,0,0,2] [6] [] t26900 = true := by
  dsimp only [t26900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52492_ok,t52493_ok,t52494_ok,t52495_ok,t52496_ok,t52497_ok]
  decide +kernel
def t26899 : CertTree := (.dual 4 [(1,p 0x155511ce60e728d24318818c2)] [])
theorem t26899_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,0,0,0,2] [6] [] t26899 = true := by
  decide +kernel
def t26898 : CertTree := (.dual 10 [(1,p 0x1555544731439882c518828c2),(1,p 0x1544f34631418c6),(1,p 0x2a89e318c)] [])
theorem t26898_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,0,0,0,2] [6] [] t26898 = true := by
  decide +kernel
def t26897 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t26897_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,0,0,0,2] [6] [] t26897 = true := by
  decide +kernel
def t26896 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t26896_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,0,0,2] [7,6] [] t26896 = true := by
  decide +kernel
def t11074 : CertTree := (.branch false t26903 [(3,t26904),(5,t26905),(6,t26906),(7,t26907),(8,t26908)])
theorem t11074_ok : checkTreeNode 11 72 7 [1,3,6,0,5,0,0,0,0,2] [] [] t11074 = true := by
  dsimp only [t11074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26903_ok,t26904_ok,t26905_ok,t26906_ok,t26907_ok,t26908_ok]
  decide +kernel
def t11073 : CertTree := (.branch false t26896 [(2,t26897),(3,t26898),(5,t26899),(6,t26900),(7,t26901),(8,t26902)])
theorem t11073_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,0,0,2] [6] [] t11073 = true := by
  dsimp only [t11073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26896_ok,t26897_ok,t26898_ok,t26899_ok,t26900_ok,t26901_ok,t26902_ok]
  decide +kernel
end Pure11L72
