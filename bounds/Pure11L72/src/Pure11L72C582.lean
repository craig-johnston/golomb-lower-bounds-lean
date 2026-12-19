import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225094 : CertTree := (.conflictDup 3 6 7 9)
theorem t225094_ok : checkTreeNode 11 72 15 [2,5,10,1,14,4,8,13,6,3] [] [] t225094 = true := by
  decide +kernel
def t225093 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t225093_ok : checkTreeNode 11 72 15 [2,5,10,1,0,4,8,13,6,3] [14] [] t225093 = true := by
  decide +kernel
def t225091 : CertTree := (.conflictDup 4 6 7 10)
theorem t225091_ok : checkTreeNode 11 72 15 [2,4,11,1,9,13,7,14,5,3] [] [] t225091 = true := by
  decide +kernel
def t225090 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225090_ok : checkTreeNode 11 72 15 [2,4,11,1,9,13,7,0,5,3] [14] [] t225090 = true := by
  decide +kernel
def t225089 : CertTree := (.conflictDup 2 4 7 10)
theorem t225089_ok : checkTreeNode 11 72 15 [2,4,14,1,8,13,11,5,7,3] [] [] t225089 = true := by
  decide +kernel
def t225088 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t225088_ok : checkTreeNode 11 72 15 [2,4,0,1,8,13,11,5,7,3] [14] [] t225088 = true := by
  decide +kernel
def t225087 : CertTree := (.conflictDup 2 4 7 10)
theorem t225087_ok : checkTreeNode 11 72 15 [2,4,14,1,8,11,13,5,7,3] [] [] t225087 = true := by
  decide +kernel
def t225086 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225086_ok : checkTreeNode 11 72 15 [2,4,0,1,8,11,13,5,7,3] [14] [] t225086 = true := by
  decide +kernel
def t225085 : CertTree := (.conflictDup 4 6 6 10)
theorem t225085_ok : checkTreeNode 11 72 15 [2,4,0,1,9,14,7,5,8,3] [] [] t225085 = true := by
  decide +kernel
def t225084 : CertTree := (.conflictDup 0 3 6 9)
theorem t225084_ok : checkTreeNode 11 72 15 [2,4,14,1,9,0,7,5,8,3] [] [] t225084 = true := by
  decide +kernel
def t225083 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t225083_ok : checkTreeNode 11 72 15 [2,4,0,1,9,0,7,5,8,3] [14] [] t225083 = true := by
  decide +kernel
def t218492 : CertTree := (.conflictDup 4 7 7 10)
theorem t218492_ok : checkTreeNode 11 72 14 [2,5,0,1,10,4,8,13,6,3] [] [] t218492 = true := by
  decide +kernel
def t218491 : CertTree := (.conflictDup 2 4 4 6)
theorem t218491_ok : checkTreeNode 11 72 14 [2,5,13,1,10,4,8,0,6,3] [] [] t218491 = true := by
  decide +kernel
def t218490 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t218490_ok : checkTreeNode 11 72 14 [2,5,0,1,10,4,8,0,6,3] [13] [] t218490 = true := by
  decide +kernel
def t218489 : CertTree := (.branch false t225093 [(4,t225094)])
theorem t218489_ok : checkTreeNode 11 72 14 [2,5,10,1,0,4,8,13,6,3] [] [] t218489 = true := by
  dsimp only [t218489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225093_ok,t225094_ok]
  decide +kernel
def t218488 : CertTree := (.conflictDup 0 3 4 6)
theorem t218488_ok : checkTreeNode 11 72 14 [2,5,10,1,13,4,8,0,6,3] [] [] t218488 = true := by
  decide +kernel
def t218487 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218487_ok : checkTreeNode 11 72 14 [2,5,10,1,0,4,8,0,6,3] [13] [] t218487 = true := by
  decide +kernel
def t218479 : CertTree := (.conflictDup 3 6 6 10)
theorem t218479_ok : checkTreeNode 11 72 14 [2,4,0,1,10,13,9,7,5,3] [] [] t218479 = true := by
  decide +kernel
def t218478 : CertTree := (.conflictDup 2 5 6 10)
theorem t218478_ok : checkTreeNode 11 72 14 [2,4,13,1,10,0,9,7,5,3] [] [] t218478 = true := by
  decide +kernel
def t218477 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t218477_ok : checkTreeNode 11 72 14 [2,4,0,1,10,0,9,7,5,3] [13] [] t218477 = true := by
  decide +kernel
def t218476 : CertTree := (.conflictDup 3 6 6 8)
theorem t218476_ok : checkTreeNode 11 72 14 [2,4,0,1,10,9,13,7,5,3] [] [] t218476 = true := by
  decide +kernel
def t218475 : CertTree := (.conflictDup 0 3 4 6)
theorem t218475_ok : checkTreeNode 11 72 14 [2,4,13,1,10,9,0,7,5,3] [] [] t218475 = true := by
  decide +kernel
def t218474 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t218474_ok : checkTreeNode 11 72 14 [2,4,0,1,10,9,0,7,5,3] [13] [] t218474 = true := by
  decide +kernel
def t218473 : CertTree := (.conflictDup 3 6 6 9)
theorem t218473_ok : checkTreeNode 11 72 14 [2,4,0,1,9,13,11,7,5,3] [] [] t218473 = true := by
  decide +kernel
def t218472 : CertTree := (.conflictDup 2 5 6 9)
theorem t218472_ok : checkTreeNode 11 72 14 [2,4,13,1,9,0,11,7,5,3] [] [] t218472 = true := by
  decide +kernel
def t218471 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t218471_ok : checkTreeNode 11 72 14 [2,4,0,1,9,0,11,7,5,3] [13] [] t218471 = true := by
  decide +kernel
def t218470 : CertTree := (.conflictDup 4 6 6 8)
theorem t218470_ok : checkTreeNode 11 72 14 [2,4,0,1,9,11,13,7,5,3] [] [] t218470 = true := by
  decide +kernel
def t218469 : CertTree := (.conflictDup 0 4 4 6)
theorem t218469_ok : checkTreeNode 11 72 14 [2,4,13,1,9,11,0,7,5,3] [] [] t218469 = true := by
  decide +kernel
def t218468 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t218468_ok : checkTreeNode 11 72 14 [2,4,0,1,9,11,0,7,5,3] [13] [] t218468 = true := by
  decide +kernel
def t218467 : CertTree := (.conflictDup 1 3 7 10)
theorem t218467_ok : checkTreeNode 11 72 14 [2,4,13,1,10,12,7,9,5,3] [] [] t218467 = true := by
  decide +kernel
def t218466 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t218466_ok : checkTreeNode 11 72 14 [2,4,0,1,10,12,7,9,5,3] [13] [] t218466 = true := by
  decide +kernel
def t218465 : CertTree := (.conflictDup 1 4 7 10)
theorem t218465_ok : checkTreeNode 11 72 14 [2,4,13,1,11,9,7,10,5,3] [] [] t218465 = true := by
  decide +kernel
def t218464 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t218464_ok : checkTreeNode 11 72 14 [2,4,0,1,11,9,7,10,5,3] [13] [] t218464 = true := by
  decide +kernel
def t218463 : CertTree := (.conflictDup 2 5 7 10)
theorem t218463_ok : checkTreeNode 11 72 14 [2,4,11,1,9,0,7,13,5,3] [] [] t218463 = true := by
  decide +kernel
def t218462 : CertTree := (.branch false t225090 [(7,t225091)])
theorem t218462_ok : checkTreeNode 11 72 14 [2,4,11,1,9,13,7,0,5,3] [] [] t218462 = true := by
  dsimp only [t218462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225090_ok,t225091_ok]
  decide +kernel
def t218461 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218461_ok : checkTreeNode 11 72 14 [2,4,11,1,9,0,7,0,5,3] [13] [] t218461 = true := by
  decide +kernel
def t218460 : CertTree := (.branch false t225088 [(2,t225089)])
theorem t218460_ok : checkTreeNode 11 72 14 [2,4,0,1,8,13,11,5,7,3] [] [] t218460 = true := by
  dsimp only [t218460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225088_ok,t225089_ok]
  decide +kernel
def t218459 : CertTree := (.conflictDup 1 5 6 10)
theorem t218459_ok : checkTreeNode 11 72 14 [2,4,13,1,8,0,11,5,7,3] [] [] t218459 = true := by
  decide +kernel
def t218458 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218458_ok : checkTreeNode 11 72 14 [2,4,0,1,8,0,11,5,7,3] [13] [] t218458 = true := by
  decide +kernel
def t218457 : CertTree := (.branch false t225086 [(2,t225087)])
theorem t218457_ok : checkTreeNode 11 72 14 [2,4,0,1,8,11,13,5,7,3] [] [] t218457 = true := by
  dsimp only [t218457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225086_ok,t225087_ok]
  decide +kernel
def t218456 : CertTree := (.conflictDup 0 3 4 6)
theorem t218456_ok : checkTreeNode 11 72 14 [2,4,13,1,8,11,0,5,7,3] [] [] t218456 = true := by
  decide +kernel
def t218455 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t218455_ok : checkTreeNode 11 72 14 [2,4,0,1,8,11,0,5,7,3] [13] [] t218455 = true := by
  decide +kernel
def t218454 : CertTree := (.branch false t225083 [(2,t225084),(5,t225085)])
theorem t218454_ok : checkTreeNode 11 72 14 [2,4,0,1,9,0,7,5,8,3] [] [] t218454 = true := by
  dsimp only [t218454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225083_ok,t225084_ok,t225085_ok]
  decide +kernel
def t218453 : CertTree := (.conflictDup 2 4 8 10)
theorem t218453_ok : checkTreeNode 11 72 14 [2,4,13,1,9,8,7,5,11,3] [] [] t218453 = true := by
  decide +kernel
def t218452 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218452_ok : checkTreeNode 11 72 14 [2,4,0,1,9,8,7,5,11,3] [13] [] t218452 = true := by
  decide +kernel
def t218451 : CertTree := (.conflictDup 1 3 7 10)
theorem t218451_ok : checkTreeNode 11 72 14 [2,4,13,1,7,11,10,5,9,3] [] [] t218451 = true := by
  decide +kernel
def t218450 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218450_ok : checkTreeNode 11 72 14 [2,4,0,1,7,11,10,5,9,3] [13] [] t218450 = true := by
  decide +kernel
def t204351 : CertTree := (.branch false t218490 [(2,t218491),(7,t218492)])
theorem t204351_ok : checkTreeNode 11 72 13 [2,5,0,1,10,4,8,0,6,3] [] [] t204351 = true := by
  dsimp only [t204351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218490_ok,t218491_ok,t218492_ok]
  decide +kernel
def t204350 : CertTree := (.branch false t218487 [(4,t218488),(7,t218489)])
theorem t204350_ok : checkTreeNode 11 72 13 [2,5,10,1,0,4,8,0,6,3] [] [] t204350 = true := by
  dsimp only [t204350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218487_ok,t218488_ok,t218489_ok]
  decide +kernel
def t204349 : CertTree := (.conflictDup 3 6 7 9)
theorem t204349_ok : checkTreeNode 11 72 13 [2,5,0,1,12,4,6,9,8,3] [] [] t204349 = true := by
  decide +kernel
def t204348 : CertTree := (.conflictDup 0 4 7 10)
theorem t204348_ok : checkTreeNode 11 72 13 [2,5,12,1,0,4,6,9,8,3] [] [] t204348 = true := by
  decide +kernel
def t204347 : CertTree := (.dual 10004 [(78,p 0x26494834618828c2),(310,p 0x1e31482c418820c2),(930,p 0x1a31482c418820c2),(232,p 0x34629020c6),(698,p 0x162948)] [])
theorem t204347_ok : checkTreeNode 11 72 13 [2,5,0,1,0,4,6,9,8,3] [12] [] t204347 = true := by
  decide +kernel
def t204305 : CertTree := (.branch false t218477 [(2,t218478),(5,t218479)])
theorem t204305_ok : checkTreeNode 11 72 13 [2,4,0,1,10,0,9,7,5,3] [] [] t204305 = true := by
  dsimp only [t204305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218477_ok,t218478_ok,t218479_ok]
  decide +kernel
def t204304 : CertTree := (.branch false t218474 [(2,t218475),(6,t218476)])
theorem t204304_ok : checkTreeNode 11 72 13 [2,4,0,1,10,9,0,7,5,3] [] [] t204304 = true := by
  dsimp only [t204304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218474_ok,t218475_ok,t218476_ok]
  decide +kernel
def t204303 : CertTree := (.branch false t218471 [(2,t218472),(5,t218473)])
theorem t204303_ok : checkTreeNode 11 72 13 [2,4,0,1,9,0,11,7,5,3] [] [] t204303 = true := by
  dsimp only [t204303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218471_ok,t218472_ok,t218473_ok]
  decide +kernel
def t204302 : CertTree := (.branch false t218468 [(2,t218469),(6,t218470)])
theorem t204302_ok : checkTreeNode 11 72 13 [2,4,0,1,9,11,0,7,5,3] [] [] t204302 = true := by
  dsimp only [t204302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218468_ok,t218469_ok,t218470_ok]
  decide +kernel
def t204301 : CertTree := (.branch false t218466 [(2,t218467)])
theorem t204301_ok : checkTreeNode 11 72 13 [2,4,0,1,10,12,7,9,5,3] [] [] t204301 = true := by
  dsimp only [t204301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218466_ok,t218467_ok]
  decide +kernel
def t204300 : CertTree := (.conflictDup 1 4 7 10)
theorem t204300_ok : checkTreeNode 11 72 13 [2,4,12,1,10,0,7,9,5,3] [] [] t204300 = true := by
  decide +kernel
def t204299 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t204299_ok : checkTreeNode 11 72 13 [2,4,0,1,10,0,7,9,5,3] [12] [] t204299 = true := by
  decide +kernel
def t204298 : CertTree := (.branch false t218464 [(2,t218465)])
theorem t204298_ok : checkTreeNode 11 72 13 [2,4,0,1,11,9,7,10,5,3] [] [] t204298 = true := by
  dsimp only [t204298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218464_ok,t218465_ok]
  decide +kernel
def t204297 : CertTree := (.conflictDup 3 6 7 10)
theorem t204297_ok : checkTreeNode 11 72 13 [2,4,0,1,10,9,7,12,5,3] [] [] t204297 = true := by
  decide +kernel
def t204296 : CertTree := (.conflictDup 1 3 5 7)
theorem t204296_ok : checkTreeNode 11 72 13 [2,4,12,1,10,9,7,0,5,3] [] [] t204296 = true := by
  decide +kernel
def t204295 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t204295_ok : checkTreeNode 11 72 13 [2,4,0,1,10,9,7,0,5,3] [12] [] t204295 = true := by
  decide +kernel
def t204294 : CertTree := (.conflictDup 5 7 7 10)
theorem t204294_ok : checkTreeNode 11 72 13 [2,4,0,1,9,12,7,11,5,3] [] [] t204294 = true := by
  decide +kernel
def t204293 : CertTree := (.conflictDup 0 4 7 10)
theorem t204293_ok : checkTreeNode 11 72 13 [2,4,12,1,9,0,7,11,5,3] [] [] t204293 = true := by
  decide +kernel
def t204292 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204292_ok : checkTreeNode 11 72 13 [2,4,0,1,9,0,7,11,5,3] [12] [] t204292 = true := by
  decide +kernel
def t204291 : CertTree := (.conflictDup 4 6 7 10)
theorem t204291_ok : checkTreeNode 11 72 13 [2,4,0,1,9,11,7,12,5,3] [] [] t204291 = true := by
  decide +kernel
def t204290 : CertTree := (.conflictDup 0 3 5 7)
theorem t204290_ok : checkTreeNode 11 72 13 [2,4,12,1,9,11,7,0,5,3] [] [] t204290 = true := by
  decide +kernel
def t204289 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t204289_ok : checkTreeNode 11 72 13 [2,4,0,1,9,11,7,0,5,3] [12] [] t204289 = true := by
  decide +kernel
def t204288 : CertTree := (.branch false t218461 [(5,t218462),(7,t218463)])
theorem t204288_ok : checkTreeNode 11 72 13 [2,4,11,1,9,0,7,0,5,3] [] [] t204288 = true := by
  dsimp only [t204288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218461_ok,t218462_ok,t218463_ok]
  decide +kernel
def t204287 : CertTree := (.conflictDup 4 6 7 9)
theorem t204287_ok : checkTreeNode 11 72 13 [2,4,0,1,10,7,9,12,5,3] [] [] t204287 = true := by
  decide +kernel
def t204286 : CertTree := (.conflictDup 1 3 5 7)
theorem t204286_ok : checkTreeNode 11 72 13 [2,4,12,1,10,7,9,0,5,3] [] [] t204286 = true := by
  decide +kernel
def t204285 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t204285_ok : checkTreeNode 11 72 13 [2,4,0,1,10,7,9,0,5,3] [12] [] t204285 = true := by
  decide +kernel
def t204284 : CertTree := (.conflictDup 3 6 7 9)
theorem t204284_ok : checkTreeNode 11 72 13 [2,4,0,1,9,7,11,12,5,3] [] [] t204284 = true := by
  decide +kernel
def t204283 : CertTree := (.conflictDup 0 3 5 7)
theorem t204283_ok : checkTreeNode 11 72 13 [2,4,12,1,9,7,11,0,5,3] [] [] t204283 = true := by
  decide +kernel
def t204282 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t204282_ok : checkTreeNode 11 72 13 [2,4,0,1,9,7,11,0,5,3] [12] [] t204282 = true := by
  decide +kernel
def t204281 : CertTree := (.branch false t218458 [(2,t218459),(5,t218460)])
theorem t204281_ok : checkTreeNode 11 72 13 [2,4,0,1,8,0,11,5,7,3] [] [] t204281 = true := by
  dsimp only [t204281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218458_ok,t218459_ok,t218460_ok]
  decide +kernel
def t204280 : CertTree := (.branch false t218455 [(2,t218456),(6,t218457)])
theorem t204280_ok : checkTreeNode 11 72 13 [2,4,0,1,8,11,0,5,7,3] [] [] t204280 = true := by
  dsimp only [t204280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218455_ok,t218456_ok,t218457_ok]
  decide +kernel
def t204279 : CertTree := (.advance 7 9 t218454)
theorem t204279_ok : checkTreeNode 11 72 13 [2,4,0,1,9,0,7,5,8,3] [] [] t204279 = true := by
  dsimp only [t204279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218454_ok]
  decide +kernel
def t204278 : CertTree := (.branch false t218452 [(2,t218453)])
theorem t204278_ok : checkTreeNode 11 72 13 [2,4,0,1,9,8,7,5,11,3] [] [] t204278 = true := by
  dsimp only [t204278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218452_ok,t218453_ok]
  decide +kernel
def t204277 : CertTree := (.branch false t218450 [(2,t218451)])
theorem t204277_ok : checkTreeNode 11 72 13 [2,4,0,1,7,11,10,5,9,3] [] [] t204277 = true := by
  dsimp only [t204277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218450_ok,t218451_ok]
  decide +kernel
def t178893 : CertTree := (.conflictDup 3 6 7 9)
theorem t178893_ok : checkTreeNode 11 72 12 [2,5,0,1,11,4,8,10,6,3] [] [] t178893 = true := by
  decide +kernel
def t178892 : CertTree := (.conflictDup 0 4 7 10)
theorem t178892_ok : checkTreeNode 11 72 12 [2,5,11,1,0,4,8,10,6,3] [] [] t178892 = true := by
  decide +kernel
def t178891 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178891_ok : checkTreeNode 11 72 12 [2,5,0,1,0,4,8,10,6,3] [11] [] t178891 = true := by
  decide +kernel
def t178890 : CertTree := (.advance 5 7 t204351)
theorem t178890_ok : checkTreeNode 11 72 12 [2,5,0,1,10,4,8,0,6,3] [] [] t178890 = true := by
  dsimp only [t178890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204351_ok]
  decide +kernel
def t178889 : CertTree := (.advance 5 7 t204350)
theorem t178889_ok : checkTreeNode 11 72 12 [2,5,10,1,0,4,8,0,6,3] [] [] t178889 = true := by
  dsimp only [t178889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204350_ok]
  decide +kernel
def t178888 : CertTree := (.conflictDup 5 7 8 10)
theorem t178888_ok : checkTreeNode 11 72 12 [2,5,0,1,8,4,10,6,11,3] [] [] t178888 = true := by
  decide +kernel
def t178887 : CertTree := (.conflictDup 1 3 6 8)
theorem t178887_ok : checkTreeNode 11 72 12 [2,5,11,1,8,4,10,6,0,3] [] [] t178887 = true := by
  decide +kernel
def t178886 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178886_ok : checkTreeNode 11 72 12 [2,5,0,1,8,4,10,6,0,3] [11] [] t178886 = true := by
  decide +kernel
def t178885 : CertTree := (.branch false t204347 [(2,t204348),(4,t204349)])
theorem t178885_ok : checkTreeNode 11 72 12 [2,5,0,1,0,4,6,9,8,3] [] [] t178885 = true := by
  dsimp only [t178885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204347_ok,t204348_ok,t204349_ok]
  decide +kernel
def t178884 : CertTree := (.conflictDup 3 5 8 10)
theorem t178884_ok : checkTreeNode 11 72 12 [2,5,0,1,11,4,6,8,9,3] [] [] t178884 = true := by
  decide +kernel
def t178883 : CertTree := (.conflictDup 2 4 8 10)
theorem t178883_ok : checkTreeNode 11 72 12 [2,5,11,1,0,4,6,8,9,3] [] [] t178883 = true := by
  decide +kernel
def t178882 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178882_ok : checkTreeNode 11 72 12 [2,5,0,1,0,4,6,8,9,3] [11] [] t178882 = true := by
  decide +kernel
def t178811 : CertTree := (.conflictDup 3 5 7 9)
theorem t178811_ok : checkTreeNode 11 72 12 [2,4,0,1,11,10,9,7,5,3] [] [] t178811 = true := by
  decide +kernel
def t178810 : CertTree := (.conflictDup 1 3 7 10)
theorem t178810_ok : checkTreeNode 11 72 12 [2,4,11,1,0,10,9,7,5,3] [] [] t178810 = true := by
  decide +kernel
def t178809 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178809_ok : checkTreeNode 11 72 12 [2,4,0,1,0,10,9,7,5,3] [11] [] t178809 = true := by
  decide +kernel
def t178808 : CertTree := (.advance 7 9 t204305)
theorem t178808_ok : checkTreeNode 11 72 12 [2,4,0,1,10,0,9,7,5,3] [] [] t178808 = true := by
  dsimp only [t178808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204305_ok]
  decide +kernel
def t178807 : CertTree := (.conflictDup 3 5 7 9)
theorem t178807_ok : checkTreeNode 11 72 12 [2,4,0,1,11,9,10,7,5,3] [] [] t178807 = true := by
  decide +kernel
def t178806 : CertTree := (.conflictDup 1 3 7 10)
theorem t178806_ok : checkTreeNode 11 72 12 [2,4,11,1,0,9,10,7,5,3] [] [] t178806 = true := by
  decide +kernel
def t178805 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178805_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,10,7,5,3] [11] [] t178805 = true := by
  decide +kernel
def t178804 : CertTree := (.advance 7 9 t204304)
theorem t178804_ok : checkTreeNode 11 72 12 [2,4,0,1,10,9,0,7,5,3] [] [] t178804 = true := by
  dsimp only [t178804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204304_ok]
  decide +kernel
def t178803 : CertTree := (.advance 7 9 t204303)
theorem t178803_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,11,7,5,3] [] [] t178803 = true := by
  dsimp only [t178803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204303_ok]
  decide +kernel
def t178802 : CertTree := (.advance 7 9 t204302)
theorem t178802_ok : checkTreeNode 11 72 12 [2,4,0,1,9,11,0,7,5,3] [] [] t178802 = true := by
  dsimp only [t178802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204302_ok]
  decide +kernel
def t178801 : CertTree := (.conflictDup 1 3 7 10)
theorem t178801_ok : checkTreeNode 11 72 12 [2,4,11,1,9,0,0,7,5,3] [] [] t178801 = true := by
  decide +kernel
def t178800 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t178800_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,0,7,5,3] [11] [] t178800 = true := by
  decide +kernel
def t178799 : CertTree := (.branch false t204299 [(2,t204300),(5,t204301)])
theorem t178799_ok : checkTreeNode 11 72 12 [2,4,0,1,10,0,7,9,5,3] [] [] t178799 = true := by
  dsimp only [t178799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204299_ok,t204300_ok,t204301_ok]
  decide +kernel
def t178798 : CertTree := (.advance 3 5 t204298)
theorem t178798_ok : checkTreeNode 11 72 12 [2,4,0,1,11,9,7,10,5,3] [] [] t178798 = true := by
  dsimp only [t178798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204298_ok]
  decide +kernel
def t178797 : CertTree := (.conflictDup 0 4 7 10)
theorem t178797_ok : checkTreeNode 11 72 12 [2,4,11,1,0,9,7,10,5,3] [] [] t178797 = true := by
  decide +kernel
def t178796 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178796_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,7,10,5,3] [11] [] t178796 = true := by
  decide +kernel
def t178795 : CertTree := (.branch false t204295 [(2,t204296),(7,t204297)])
theorem t178795_ok : checkTreeNode 11 72 12 [2,4,0,1,10,9,7,0,5,3] [] [] t178795 = true := by
  dsimp only [t178795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204295_ok,t204296_ok,t204297_ok]
  decide +kernel
def t178794 : CertTree := (.branch false t204292 [(2,t204293),(5,t204294)])
theorem t178794_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,7,11,5,3] [] [] t178794 = true := by
  dsimp only [t178794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204292_ok,t204293_ok,t204294_ok]
  decide +kernel
def t178793 : CertTree := (.branch false t204289 [(2,t204290),(7,t204291)])
theorem t178793_ok : checkTreeNode 11 72 12 [2,4,0,1,9,11,7,0,5,3] [] [] t178793 = true := by
  dsimp only [t178793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204289_ok,t204290_ok,t204291_ok]
  decide +kernel
def t178792 : CertTree := (.advance 2 4 t204288)
theorem t178792_ok : checkTreeNode 11 72 12 [2,4,11,1,9,0,7,0,5,3] [] [] t178792 = true := by
  dsimp only [t178792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204288_ok]
  decide +kernel
def t178791 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178791_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,7,0,5,3] [11] [] t178791 = true := by
  decide +kernel
def t178790 : CertTree := (.conflictDup 4 6 7 10)
theorem t178790_ok : checkTreeNode 11 72 12 [2,4,0,1,11,7,9,10,5,3] [] [] t178790 = true := by
  decide +kernel
def t178789 : CertTree := (.conflictDup 0 4 7 10)
theorem t178789_ok : checkTreeNode 11 72 12 [2,4,11,1,0,7,9,10,5,3] [] [] t178789 = true := by
  decide +kernel
def t178788 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t178788_ok : checkTreeNode 11 72 12 [2,4,0,1,0,7,9,10,5,3] [11] [] t178788 = true := by
  decide +kernel
def t178787 : CertTree := (.branch false t204285 [(2,t204286),(7,t204287)])
theorem t178787_ok : checkTreeNode 11 72 12 [2,4,0,1,10,7,9,0,5,3] [] [] t178787 = true := by
  dsimp only [t178787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204285_ok,t204286_ok,t204287_ok]
  decide +kernel
def t178786 : CertTree := (.conflictDup 4 6 7 9)
theorem t178786_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,0,11,5,3] [] [] t178786 = true := by
  decide +kernel
def t178785 : CertTree := (.branch false t204282 [(2,t204283),(7,t204284)])
theorem t178785_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,11,0,5,3] [] [] t178785 = true := by
  dsimp only [t178785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204282_ok,t204283_ok,t204284_ok]
  decide +kernel
def t178784 : CertTree := (.conflictDup 1 4 4 6)
theorem t178784_ok : checkTreeNode 11 72 12 [2,4,11,1,9,7,0,0,5,3] [] [] t178784 = true := by
  decide +kernel
def t178783 : CertTree := (.dual 7 [(1,p 0xa9e39cc2c418820c2)] [])
theorem t178783_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,0,0,5,3] [11] [] t178783 = true := by
  decide +kernel
def t178782 : CertTree := (.conflictDup 3 5 7 9)
theorem t178782_ok : checkTreeNode 11 72 12 [2,4,0,1,11,9,8,5,7,3] [] [] t178782 = true := by
  decide +kernel
def t178781 : CertTree := (.conflictDup 1 3 7 10)
theorem t178781_ok : checkTreeNode 11 72 12 [2,4,11,1,0,9,8,5,7,3] [] [] t178781 = true := by
  decide +kernel
def t178780 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178780_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,8,5,7,3] [11] [] t178780 = true := by
  decide +kernel
def t178779 : CertTree := (.conflictDup 3 5 7 9)
theorem t178779_ok : checkTreeNode 11 72 12 [2,4,0,1,11,8,9,5,7,3] [] [] t178779 = true := by
  decide +kernel
def t178778 : CertTree := (.conflictDup 1 3 7 10)
theorem t178778_ok : checkTreeNode 11 72 12 [2,4,11,1,0,8,9,5,7,3] [] [] t178778 = true := by
  decide +kernel
def t178777 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178777_ok : checkTreeNode 11 72 12 [2,4,0,1,0,8,9,5,7,3] [11] [] t178777 = true := by
  decide +kernel
def t178776 : CertTree := (.advance 7 9 t204281)
theorem t178776_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,11,5,7,3] [] [] t178776 = true := by
  dsimp only [t178776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204281_ok]
  decide +kernel
def t178775 : CertTree := (.advance 7 9 t204280)
theorem t178775_ok : checkTreeNode 11 72 12 [2,4,0,1,8,11,0,5,7,3] [] [] t178775 = true := by
  dsimp only [t178775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204280_ok]
  decide +kernel
def t178774 : CertTree := (.conflictDup 1 3 7 10)
theorem t178774_ok : checkTreeNode 11 72 12 [2,4,11,1,8,0,0,5,7,3] [] [] t178774 = true := by
  decide +kernel
def t178773 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t178773_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,0,5,7,3] [11] [] t178773 = true := by
  decide +kernel
def t178772 : CertTree := (.advance 6 8 t204279)
theorem t178772_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,7,5,8,3] [] [] t178772 = true := by
  dsimp only [t178772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204279_ok]
  decide +kernel
def t178771 : CertTree := (.advance 6 8 t204278)
theorem t178771_ok : checkTreeNode 11 72 12 [2,4,0,1,9,8,7,5,11,3] [] [] t178771 = true := by
  dsimp only [t178771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204278_ok]
  decide +kernel
def t178770 : CertTree := (.conflictDup 2 4 6 8)
theorem t178770_ok : checkTreeNode 11 72 12 [2,4,11,1,9,8,7,5,0,3] [] [] t178770 = true := by
  decide +kernel
def t178769 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178769_ok : checkTreeNode 11 72 12 [2,4,0,1,9,8,7,5,0,3] [11] [] t178769 = true := by
  decide +kernel
def t178768 : CertTree := (.conflictDup 5 7 7 10)
theorem t178768_ok : checkTreeNode 11 72 12 [2,4,0,1,8,11,7,5,10,3] [] [] t178768 = true := by
  decide +kernel
def t178767 : CertTree := (.conflictDup 0 4 7 10)
theorem t178767_ok : checkTreeNode 11 72 12 [2,4,11,1,8,0,7,5,10,3] [] [] t178767 = true := by
  decide +kernel
def t178766 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178766_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,7,5,10,3] [11] [] t178766 = true := by
  decide +kernel
def t178765 : CertTree := (.conflictDup 3 6 7 10)
theorem t178765_ok : checkTreeNode 11 72 12 [2,4,0,1,8,10,7,5,11,3] [] [] t178765 = true := by
  decide +kernel
def t178764 : CertTree := (.conflictDup 2 4 6 8)
theorem t178764_ok : checkTreeNode 11 72 12 [2,4,11,1,8,10,7,5,0,3] [] [] t178764 = true := by
  decide +kernel
def t178763 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178763_ok : checkTreeNode 11 72 12 [2,4,0,1,8,10,7,5,0,3] [11] [] t178763 = true := by
  decide +kernel
def t178762 : CertTree := (.conflictDup 4 6 7 9)
theorem t178762_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,8,5,11,3] [] [] t178762 = true := by
  decide +kernel
def t178761 : CertTree := (.conflictDup 1 3 5 7)
theorem t178761_ok : checkTreeNode 11 72 12 [2,4,11,1,9,7,8,5,0,3] [] [] t178761 = true := by
  decide +kernel
def t178760 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178760_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,8,5,0,3] [11] [] t178760 = true := by
  decide +kernel
def t178759 : CertTree := (.advance 8 10 t204277)
theorem t178759_ok : checkTreeNode 11 72 12 [2,4,0,1,7,11,10,5,9,3] [] [] t178759 = true := by
  dsimp only [t178759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204277_ok]
  decide +kernel
def t178758 : CertTree := (.conflictDup 2 4 8 10)
theorem t178758_ok : checkTreeNode 11 72 12 [2,4,11,1,7,0,10,5,9,3] [] [] t178758 = true := by
  decide +kernel
def t178757 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178757_ok : checkTreeNode 11 72 12 [2,4,0,1,7,0,10,5,9,3] [11] [] t178757 = true := by
  decide +kernel
def t178756 : CertTree := (.conflictDup 4 6 7 10)
theorem t178756_ok : checkTreeNode 11 72 12 [2,4,0,1,7,11,9,5,10,3] [] [] t178756 = true := by
  decide +kernel
def t178755 : CertTree := (.conflictDup 0 4 7 10)
theorem t178755_ok : checkTreeNode 11 72 12 [2,4,11,1,7,0,9,5,10,3] [] [] t178755 = true := by
  decide +kernel
def t178754 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178754_ok : checkTreeNode 11 72 12 [2,4,0,1,7,0,9,5,10,3] [11] [] t178754 = true := by
  decide +kernel
def t178753 : CertTree := (.conflictDup 6 8 8 10)
theorem t178753_ok : checkTreeNode 11 72 12 [2,4,0,1,7,10,9,5,11,3] [] [] t178753 = true := by
  decide +kernel
def t178752 : CertTree := (.conflictDup 2 5 5 7)
theorem t178752_ok : checkTreeNode 11 72 12 [2,4,11,1,7,10,9,5,0,3] [] [] t178752 = true := by
  decide +kernel
def t178751 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178751_ok : checkTreeNode 11 72 12 [2,4,0,1,7,10,9,5,0,3] [11] [] t178751 = true := by
  decide +kernel
def t178750 : CertTree := (.conflictDup 4 6 6 8)
theorem t178750_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,11,5,10,3] [] [] t178750 = true := by
  decide +kernel
def t178749 : CertTree := (.conflictDup 0 4 7 10)
theorem t178749_ok : checkTreeNode 11 72 12 [2,4,11,1,7,9,0,5,10,3] [] [] t178749 = true := by
  decide +kernel
def t178748 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t178748_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,0,5,10,3] [11] [] t178748 = true := by
  decide +kernel
def t178747 : CertTree := (.conflictDup 5 7 7 10)
theorem t178747_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,10,5,11,3] [] [] t178747 = true := by
  decide +kernel
def t178746 : CertTree := (.conflictDup 1 3 6 8)
theorem t178746_ok : checkTreeNode 11 72 12 [2,4,11,1,7,9,10,5,0,3] [] [] t178746 = true := by
  decide +kernel
def t178745 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178745_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,10,5,0,3] [11] [] t178745 = true := by
  decide +kernel
def t145044 : CertTree := (.conflictDup 5 7 7 9)
theorem t145044_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,10,8,6,3] [] [] t145044 = true := by
  decide +kernel
def t145043 : CertTree := (.conflictDup 4 6 7 9)
theorem t145043_ok : checkTreeNode 11 72 11 [2,5,0,1,10,4,0,8,6,3] [] [] t145043 = true := by
  decide +kernel
def t145042 : CertTree := (.conflictDup 0 3 7 10)
theorem t145042_ok : checkTreeNode 11 72 11 [2,5,10,1,0,4,0,8,6,3] [] [] t145042 = true := by
  decide +kernel
def t145041 : CertTree := (.dual 10002 [(698,p 0x1528e622394834518828c2),(232,p 0x1520e61e31482c418820c2),(233,p 0x111ce61a314824418820c2)] [])
theorem t145041_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,0,8,6,3] [10] [] t145041 = true := by
  decide +kernel
def t145040 : CertTree := (.branch false t178891 [(2,t178892),(4,t178893)])
theorem t145040_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,8,10,6,3] [] [] t145040 = true := by
  dsimp only [t145040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178891_ok,t178892_ok,t178893_ok]
  decide +kernel
def t145039 : CertTree := (.advance 3 5 t178890)
theorem t145039_ok : checkTreeNode 11 72 11 [2,5,0,1,10,4,8,0,6,3] [] [] t145039 = true := by
  dsimp only [t145039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178890_ok]
  decide +kernel
def t145038 : CertTree := (.advance 2 4 t178889)
theorem t145038_ok : checkTreeNode 11 72 11 [2,5,10,1,0,4,8,0,6,3] [] [] t145038 = true := by
  dsimp only [t145038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178889_ok]
  decide +kernel
def t145037 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t145037_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,8,0,6,3] [10] [] t145037 = true := by
  decide +kernel
def t145036 : CertTree := (.conflictDup 3 5 8 10)
theorem t145036_ok : checkTreeNode 11 72 11 [2,5,0,1,10,4,9,6,8,3] [] [] t145036 = true := by
  decide +kernel
def t145035 : CertTree := (.conflictDup 2 4 8 10)
theorem t145035_ok : checkTreeNode 11 72 11 [2,5,10,1,0,4,9,6,8,3] [] [] t145035 = true := by
  decide +kernel
def t145034 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145034_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,9,6,8,3] [10] [] t145034 = true := by
  decide +kernel
def t145033 : CertTree := (.conflictDup 3 6 8 10)
theorem t145033_ok : checkTreeNode 11 72 11 [2,5,0,1,8,4,0,6,10,3] [] [] t145033 = true := by
  decide +kernel
def t145032 : CertTree := (.branch false t178886 [(2,t178887),(8,t178888)])
theorem t145032_ok : checkTreeNode 11 72 11 [2,5,0,1,8,4,10,6,0,3] [] [] t145032 = true := by
  dsimp only [t145032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178886_ok,t178887_ok,t178888_ok]
  decide +kernel
def t145031 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t145031_ok : checkTreeNode 11 72 11 [2,5,10,1,8,4,0,6,0,3] [] [] t145031 = true := by
  decide +kernel
def t145030 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145030_ok : checkTreeNode 11 72 11 [2,5,0,1,8,4,0,6,0,3] [10] [] t145030 = true := by
  decide +kernel
def t145029 : CertTree := (.advance 8 10 t178885)
theorem t145029_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,6,9,8,3] [] [] t145029 = true := by
  dsimp only [t145029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178885_ok]
  decide +kernel
def t145028 : CertTree := (.branch false t178882 [(2,t178883),(4,t178884)])
theorem t145028_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,6,8,9,3] [] [] t145028 = true := by
  dsimp only [t145028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178882_ok,t178883_ok,t178884_ok]
  decide +kernel
def t144958 : CertTree := (.branch false t178809 [(2,t178810),(4,t178811)])
theorem t144958_ok : checkTreeNode 11 72 11 [2,4,0,1,0,10,9,7,5,3] [] [] t144958 = true := by
  dsimp only [t144958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178809_ok,t178810_ok,t178811_ok]
  decide +kernel
def t144957 : CertTree := (.advance 3 5 t178808)
theorem t144957_ok : checkTreeNode 11 72 11 [2,4,0,1,10,0,9,7,5,3] [] [] t144957 = true := by
  dsimp only [t144957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178808_ok]
  decide +kernel
def t144956 : CertTree := (.conflictDup 1 4 7 10)
theorem t144956_ok : checkTreeNode 11 72 11 [2,4,10,1,0,0,9,7,5,3] [] [] t144956 = true := by
  decide +kernel
def t144955 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t144955_ok : checkTreeNode 11 72 11 [2,4,0,1,0,0,9,7,5,3] [10] [] t144955 = true := by
  decide +kernel
def t144954 : CertTree := (.branch false t178805 [(2,t178806),(4,t178807)])
theorem t144954_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,10,7,5,3] [] [] t144954 = true := by
  dsimp only [t144954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178805_ok,t178806_ok,t178807_ok]
  decide +kernel
def t144953 : CertTree := (.advance 3 5 t178804)
theorem t144953_ok : checkTreeNode 11 72 11 [2,4,0,1,10,9,0,7,5,3] [] [] t144953 = true := by
  dsimp only [t144953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178804_ok]
  decide +kernel
def t144952 : CertTree := (.conflictDup 1 4 7 10)
theorem t144952_ok : checkTreeNode 11 72 11 [2,4,10,1,0,9,0,7,5,3] [] [] t144952 = true := by
  decide +kernel
def t144951 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t144951_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,0,7,5,3] [10] [] t144951 = true := by
  decide +kernel
def t144950 : CertTree := (.branch false t178800 [(2,t178801),(5,t178802),(6,t178803)])
theorem t144950_ok : checkTreeNode 11 72 11 [2,4,0,1,9,0,0,7,5,3] [] [] t144950 = true := by
  dsimp only [t144950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178800_ok,t178801_ok,t178802_ok,t178803_ok]
  decide +kernel
def t144949 : CertTree := (.conflictDup 5 7 7 10)
theorem t144949_ok : checkTreeNode 11 72 11 [2,4,0,1,0,10,7,9,5,3] [] [] t144949 = true := by
  decide +kernel
def t144948 : CertTree := (.advance 3 5 t178799)
theorem t144948_ok : checkTreeNode 11 72 11 [2,4,0,1,10,0,7,9,5,3] [] [] t144948 = true := by
  dsimp only [t144948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178799_ok]
  decide +kernel
def t144947 : CertTree := (.conflictDup 0 4 7 10)
theorem t144947_ok : checkTreeNode 11 72 11 [2,4,10,1,0,0,7,9,5,3] [] [] t144947 = true := by
  decide +kernel
def t144946 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t144946_ok : checkTreeNode 11 72 11 [2,4,0,1,0,0,7,9,5,3] [10] [] t144946 = true := by
  decide +kernel
def t144945 : CertTree := (.branch false t178796 [(2,t178797),(4,t178798)])
theorem t144945_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,7,10,5,3] [] [] t144945 = true := by
  dsimp only [t144945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178796_ok,t178797_ok,t178798_ok]
  decide +kernel
def t144944 : CertTree := (.advance 3 5 t178795)
theorem t144944_ok : checkTreeNode 11 72 11 [2,4,0,1,10,9,7,0,5,3] [] [] t144944 = true := by
  dsimp only [t144944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178795_ok]
  decide +kernel
def t144943 : CertTree := (.conflictDup 0 3 5 7)
theorem t144943_ok : checkTreeNode 11 72 11 [2,4,10,1,0,9,7,0,5,3] [] [] t144943 = true := by
  decide +kernel
def t144942 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t144942_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,7,0,5,3] [10] [] t144942 = true := by
  decide +kernel
def t144941 : CertTree := (.branch false t178791 [(2,t178792),(5,t178793),(7,t178794)])
theorem t144941_ok : checkTreeNode 11 72 11 [2,4,0,1,9,0,7,0,5,3] [] [] t144941 = true := by
  dsimp only [t144941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178791_ok,t178792_ok,t178793_ok,t178794_ok]
  decide +kernel
def t144940 : CertTree := (.conflictDup 5 7 7 10)
theorem t144940_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,10,9,5,3] [] [] t144940 = true := by
  decide +kernel
def t144939 : CertTree := (.conflictDup 4 6 7 10)
theorem t144939_ok : checkTreeNode 11 72 11 [2,4,0,1,10,7,0,9,5,3] [] [] t144939 = true := by
  decide +kernel
def t144938 : CertTree := (.conflictDup 0 4 7 10)
theorem t144938_ok : checkTreeNode 11 72 11 [2,4,10,1,0,7,0,9,5,3] [] [] t144938 = true := by
  decide +kernel
def t144937 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t144937_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,0,9,5,3] [10] [] t144937 = true := by
  decide +kernel
def t144936 : CertTree := (.branch false t178788 [(2,t178789),(4,t178790)])
theorem t144936_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,9,10,5,3] [] [] t144936 = true := by
  dsimp only [t144936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178788_ok,t178789_ok,t178790_ok]
  decide +kernel
def t144935 : CertTree := (.advance 3 5 t178787)
theorem t144935_ok : checkTreeNode 11 72 11 [2,4,0,1,10,7,9,0,5,3] [] [] t144935 = true := by
  dsimp only [t144935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178787_ok]
  decide +kernel
def t144934 : CertTree := (.conflictDup 0 3 5 7)
theorem t144934_ok : checkTreeNode 11 72 11 [2,4,10,1,0,7,9,0,5,3] [] [] t144934 = true := by
  decide +kernel
def t144933 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t144933_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,9,0,5,3] [10] [] t144933 = true := by
  decide +kernel
def t144932 : CertTree := (.branch false t178783 [(2,t178784),(6,t178785),(7,t178786)])
theorem t144932_ok : checkTreeNode 11 72 11 [2,4,0,1,9,7,0,0,5,3] [] [] t144932 = true := by
  dsimp only [t144932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178783_ok,t178784_ok,t178785_ok,t178786_ok]
  decide +kernel
def t144931 : CertTree := (.branch false t178780 [(2,t178781),(4,t178782)])
theorem t144931_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,8,5,7,3] [] [] t144931 = true := by
  dsimp only [t144931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178780_ok,t178781_ok,t178782_ok]
  decide +kernel
def t144930 : CertTree := (.branch false t178777 [(2,t178778),(4,t178779)])
theorem t144930_ok : checkTreeNode 11 72 11 [2,4,0,1,0,8,9,5,7,3] [] [] t144930 = true := by
  dsimp only [t144930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178777_ok,t178778_ok,t178779_ok]
  decide +kernel
def t144929 : CertTree := (.branch false t178773 [(2,t178774),(5,t178775),(6,t178776)])
theorem t144929_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,0,5,7,3] [] [] t144929 = true := by
  dsimp only [t144929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178773_ok,t178774_ok,t178775_ok,t178776_ok]
  decide +kernel
def t144928 : CertTree := (.advance 8 10 t178772)
theorem t144928_ok : checkTreeNode 11 72 11 [2,4,0,1,9,0,7,5,8,3] [] [] t144928 = true := by
  dsimp only [t144928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178772_ok]
  decide +kernel
def t144927 : CertTree := (.branch false t178769 [(2,t178770),(8,t178771)])
theorem t144927_ok : checkTreeNode 11 72 11 [2,4,0,1,9,8,7,5,0,3] [] [] t144927 = true := by
  dsimp only [t144927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178769_ok,t178770_ok,t178771_ok]
  decide +kernel
def t144926 : CertTree := (.branch false t178766 [(2,t178767),(5,t178768)])
theorem t144926_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,7,5,10,3] [] [] t144926 = true := by
  dsimp only [t144926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178766_ok,t178767_ok,t178768_ok]
  decide +kernel
def t144925 : CertTree := (.branch false t178763 [(2,t178764),(8,t178765)])
theorem t144925_ok : checkTreeNode 11 72 11 [2,4,0,1,8,10,7,5,0,3] [] [] t144925 = true := by
  dsimp only [t144925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178763_ok,t178764_ok,t178765_ok]
  decide +kernel
def t144924 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t144924_ok : checkTreeNode 11 72 11 [2,4,10,1,8,0,7,5,0,3] [] [] t144924 = true := by
  decide +kernel
def t144923 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t144923_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,7,5,0,3] [10] [] t144923 = true := by
  decide +kernel
def t144922 : CertTree := (.conflictDup 4 6 7 10)
theorem t144922_ok : checkTreeNode 11 72 11 [2,4,0,1,10,7,8,5,9,3] [] [] t144922 = true := by
  decide +kernel
def t144921 : CertTree := (.conflictDup 0 4 7 10)
theorem t144921_ok : checkTreeNode 11 72 11 [2,4,10,1,0,7,8,5,9,3] [] [] t144921 = true := by
  decide +kernel
def t144920 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144920_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,8,5,9,3] [10] [] t144920 = true := by
  decide +kernel
def t144919 : CertTree := (.branch false t178760 [(2,t178761),(8,t178762)])
theorem t144919_ok : checkTreeNode 11 72 11 [2,4,0,1,9,7,8,5,0,3] [] [] t144919 = true := by
  dsimp only [t144919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178760_ok,t178761_ok,t178762_ok]
  decide +kernel
def t144918 : CertTree := (.conflictDup 4 6 7 9)
theorem t144918_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,0,5,10,3] [] [] t144918 = true := by
  decide +kernel
def t144917 : CertTree := (.conflictDup 4 6 6 8)
theorem t144917_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,10,5,0,3] [] [] t144917 = true := by
  decide +kernel
def t144916 : CertTree := (.conflictDup 1 4 4 6)
theorem t144916_ok : checkTreeNode 11 72 11 [2,4,10,1,8,7,0,5,0,3] [] [] t144916 = true := by
  decide +kernel
def t144915 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t144915_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,0,5,0,3] [10] [] t144915 = true := by
  decide +kernel
def t144914 : CertTree := (.branch false t178757 [(2,t178758),(5,t178759)])
theorem t144914_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,10,5,9,3] [] [] t144914 = true := by
  dsimp only [t144914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178757_ok,t178758_ok,t178759_ok]
  decide +kernel
def t144913 : CertTree := (.conflictDup 4 6 7 10)
theorem t144913_ok : checkTreeNode 11 72 11 [2,4,0,1,7,10,0,5,9,3] [] [] t144913 = true := by
  decide +kernel
def t144912 : CertTree := (.conflictDup 0 4 7 10)
theorem t144912_ok : checkTreeNode 11 72 11 [2,4,10,1,7,0,0,5,9,3] [] [] t144912 = true := by
  decide +kernel
def t144911 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t144911_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,0,5,9,3] [10] [] t144911 = true := by
  decide +kernel
def t144910 : CertTree := (.branch false t178754 [(2,t178755),(5,t178756)])
theorem t144910_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,9,5,10,3] [] [] t144910 = true := by
  dsimp only [t144910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178754_ok,t178755_ok,t178756_ok]
  decide +kernel
def t144909 : CertTree := (.branch false t178751 [(2,t178752),(8,t178753)])
theorem t144909_ok : checkTreeNode 11 72 11 [2,4,0,1,7,10,9,5,0,3] [] [] t144909 = true := by
  dsimp only [t144909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178751_ok,t178752_ok,t178753_ok]
  decide +kernel
def t144908 : CertTree := (.conflictDup 1 3 6 8)
theorem t144908_ok : checkTreeNode 11 72 11 [2,4,10,1,7,0,9,5,0,3] [] [] t144908 = true := by
  decide +kernel
def t144907 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t144907_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,9,5,0,3] [10] [] t144907 = true := by
  decide +kernel
def t144906 : CertTree := (.branch false t178748 [(2,t178749),(6,t178750)])
theorem t144906_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,0,5,10,3] [] [] t144906 = true := by
  dsimp only [t144906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178748_ok,t178749_ok,t178750_ok]
  decide +kernel
def t144905 : CertTree := (.branch false t178745 [(2,t178746),(8,t178747)])
theorem t144905_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,10,5,0,3] [] [] t144905 = true := by
  dsimp only [t144905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178745_ok,t178746_ok,t178747_ok]
  decide +kernel
def t144904 : CertTree := (.conflictDup 0 3 4 6)
theorem t144904_ok : checkTreeNode 11 72 11 [2,4,10,1,7,9,0,5,0,3] [] [] t144904 = true := by
  decide +kernel
def t144903 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t144903_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,0,5,0,3] [10] [] t144903 = true := by
  decide +kernel
def t105790 : CertTree := (.branch false t145041 [(2,t145042),(4,t145043),(6,t145044)])
theorem t105790_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,0,8,6,3] [] [] t105790 = true := by
  dsimp only [t105790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145041_ok,t145042_ok,t145043_ok,t145044_ok]
  decide +kernel
def t105789 : CertTree := (.branch false t145037 [(2,t145038),(4,t145039),(7,t145040)])
theorem t105789_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,8,0,6,3] [] [] t105789 = true := by
  dsimp only [t105789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145037_ok,t145038_ok,t145039_ok,t145040_ok]
  decide +kernel
def t105788 : CertTree := (.branch false t145034 [(2,t145035),(4,t145036)])
theorem t105788_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,9,6,8,3] [] [] t105788 = true := by
  dsimp only [t105788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145034_ok,t145035_ok,t145036_ok]
  decide +kernel
def t105787 : CertTree := (.conflictDup 3 6 7 9)
theorem t105787_ok : checkTreeNode 11 72 10 [2,5,0,1,9,4,0,6,8,3] [] [] t105787 = true := by
  decide +kernel
def t105786 : CertTree := (.conflictDup 0 4 7 10)
theorem t105786_ok : checkTreeNode 11 72 10 [2,5,9,1,0,4,0,6,8,3] [] [] t105786 = true := by
  decide +kernel
def t105785 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t105785_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,0,6,8,3] [9] [] t105785 = true := by
  decide +kernel
def t105784 : CertTree := (.conflictDup 5 7 8 10)
theorem t105784_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,8,6,9,3] [] [] t105784 = true := by
  decide +kernel
def t105783 : CertTree := (.conflictDup 3 6 6 8)
theorem t105783_ok : checkTreeNode 11 72 10 [2,5,0,1,9,4,8,6,0,3] [] [] t105783 = true := by
  decide +kernel
def t105782 : CertTree := (.conflictDup 1 3 6 8)
theorem t105782_ok : checkTreeNode 11 72 10 [2,5,9,1,0,4,8,6,0,3] [] [] t105782 = true := by
  decide +kernel
def t105781 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105781_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,8,6,0,3] [9] [] t105781 = true := by
  decide +kernel
def t105780 : CertTree := (.branch false t145030 [(2,t145031),(6,t145032),(8,t145033)])
theorem t105780_ok : checkTreeNode 11 72 10 [2,5,0,1,8,4,0,6,0,3] [] [] t105780 = true := by
  dsimp only [t105780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145030_ok,t145031_ok,t145032_ok,t145033_ok]
  decide +kernel
def t105779 : CertTree := (.advance 5 7 t145029)
theorem t105779_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,6,9,8,3] [] [] t105779 = true := by
  dsimp only [t105779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145029_ok]
  decide +kernel
def t105778 : CertTree := (.conflictDup 3 5 5 7)
theorem t105778_ok : checkTreeNode 11 72 10 [2,5,0,1,9,4,6,0,8,3] [] [] t105778 = true := by
  decide +kernel
def t105777 : CertTree := (.conflictDup 2 4 5 7)
theorem t105777_ok : checkTreeNode 11 72 10 [2,5,9,1,0,4,6,0,8,3] [] [] t105777 = true := by
  decide +kernel
def t105776 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t105776_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,6,0,8,3] [9] [] t105776 = true := by
  decide +kernel
def t105775 : CertTree := (.advance 5 7 t145028)
theorem t105775_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,6,8,9,3] [] [] t105775 = true := by
  dsimp only [t105775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145028_ok]
  decide +kernel
def t105774 : CertTree := (.conflictDup 3 6 6 8)
theorem t105774_ok : checkTreeNode 11 72 10 [2,5,0,1,9,4,6,8,0,3] [] [] t105774 = true := by
  decide +kernel
def t105773 : CertTree := (.conflictDup 1 3 6 8)
theorem t105773_ok : checkTreeNode 11 72 10 [2,5,9,1,0,4,6,8,0,3] [] [] t105773 = true := by
  decide +kernel
def t105772 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105772_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,6,8,0,3] [9] [] t105772 = true := by
  decide +kernel
def t105701 : CertTree := (.branch false t144955 [(2,t144956),(4,t144957),(5,t144958)])
theorem t105701_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,9,7,5,3] [] [] t105701 = true := by
  dsimp only [t105701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144955_ok,t144956_ok,t144957_ok,t144958_ok]
  decide +kernel
def t105700 : CertTree := (.branch false t144951 [(2,t144952),(4,t144953),(6,t144954)])
theorem t105700_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,0,7,5,3] [] [] t105700 = true := by
  dsimp only [t105700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144951_ok,t144952_ok,t144953_ok,t144954_ok]
  decide +kernel
def t105699 : CertTree := (.advance 3 5 t144950)
theorem t105699_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,0,7,5,3] [] [] t105699 = true := by
  dsimp only [t105699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144950_ok]
  decide +kernel
def t105698 : CertTree := (.conflictDup 0 3 7 10)
theorem t105698_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,0,7,5,3] [] [] t105698 = true := by
  decide +kernel
def t105697 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t105697_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,0,7,5,3] [9] [] t105697 = true := by
  decide +kernel
def t105696 : CertTree := (.branch false t144946 [(2,t144947),(4,t144948),(5,t144949)])
theorem t105696_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,7,9,5,3] [] [] t105696 = true := by
  dsimp only [t105696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144946_ok,t144947_ok,t144948_ok,t144949_ok]
  decide +kernel
def t105695 : CertTree := (.branch false t144942 [(2,t144943),(4,t144944),(7,t144945)])
theorem t105695_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,7,0,5,3] [] [] t105695 = true := by
  dsimp only [t105695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144942_ok,t144943_ok,t144944_ok,t144945_ok]
  decide +kernel
def t105694 : CertTree := (.advance 3 5 t144941)
theorem t105694_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,7,0,5,3] [] [] t105694 = true := by
  dsimp only [t105694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144941_ok]
  decide +kernel
def t105693 : CertTree := (.dual 8 [(1,p 0x54941c7962948),(3,p 0x84207962948)] [])
theorem t105693_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,7,0,5,3] [] [] t105693 = true := by
  decide +kernel
def t105692 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t105692_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,7,0,5,3] [9] [] t105692 = true := by
  decide +kernel
def t105691 : CertTree := (.branch false t144937 [(2,t144938),(4,t144939),(6,t144940)])
theorem t105691_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,0,9,5,3] [] [] t105691 = true := by
  dsimp only [t105691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144937_ok,t144938_ok,t144939_ok,t144940_ok]
  decide +kernel
def t105690 : CertTree := (.branch false t144933 [(2,t144934),(4,t144935),(7,t144936)])
theorem t105690_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,9,0,5,3] [] [] t105690 = true := by
  dsimp only [t105690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144933_ok,t144934_ok,t144935_ok,t144936_ok]
  decide +kernel
def t105689 : CertTree := (.advance 3 5 t144932)
theorem t105689_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,0,0,5,3] [] [] t105689 = true := by
  dsimp only [t105689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144932_ok]
  decide +kernel
def t105688 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t105688_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,0,0,5,3] [] [] t105688 = true := by
  decide +kernel
def t105687 : CertTree := (.dual 20 [(2,p 0x55520e61e31482c418820c2),(1,p 0x5511ce61a314824418820c2),(2,p 0x111ce7162948)] [])
theorem t105687_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,0,0,5,3] [9] [] t105687 = true := by
  decide +kernel
def t105686 : CertTree := (.advance 8 10 t144931)
theorem t105686_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,8,5,7,3] [] [] t105686 = true := by
  dsimp only [t105686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144931_ok]
  decide +kernel
def t105685 : CertTree := (.conflictDup 3 5 8 10)
theorem t105685_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,8,5,7,3] [] [] t105685 = true := by
  decide +kernel
def t105684 : CertTree := (.conflictDup 2 4 8 10)
theorem t105684_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,8,5,7,3] [] [] t105684 = true := by
  decide +kernel
def t105683 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105683_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,8,5,7,3] [9] [] t105683 = true := by
  decide +kernel
def t105682 : CertTree := (.advance 8 10 t144930)
theorem t105682_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,9,5,7,3] [] [] t105682 = true := by
  dsimp only [t105682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144930_ok]
  decide +kernel
def t105681 : CertTree := (.conflictDup 3 5 8 10)
theorem t105681_ok : checkTreeNode 11 72 10 [2,4,0,1,9,8,0,5,7,3] [] [] t105681 = true := by
  decide +kernel
def t105680 : CertTree := (.conflictDup 2 4 8 10)
theorem t105680_ok : checkTreeNode 11 72 10 [2,4,9,1,0,8,0,5,7,3] [] [] t105680 = true := by
  decide +kernel
def t105679 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t105679_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,0,5,7,3] [9] [] t105679 = true := by
  decide +kernel
def t105678 : CertTree := (.advance 8 10 t144929)
theorem t105678_ok : checkTreeNode 11 72 10 [2,4,0,1,8,0,0,5,7,3] [] [] t105678 = true := by
  dsimp only [t105678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144929_ok]
  decide +kernel
def t105677 : CertTree := (.conflictDup 5 7 7 10)
theorem t105677_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,7,5,8,3] [] [] t105677 = true := by
  decide +kernel
def t105676 : CertTree := (.advance 3 5 t144928)
theorem t105676_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,7,5,8,3] [] [] t105676 = true := by
  dsimp only [t105676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144928_ok]
  decide +kernel
def t105675 : CertTree := (.conflictDup 0 4 7 10)
theorem t105675_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,7,5,8,3] [] [] t105675 = true := by
  decide +kernel
def t105674 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105674_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,7,5,8,3] [9] [] t105674 = true := by
  decide +kernel
def t105673 : CertTree := (.conflictDup 6 8 8 10)
theorem t105673_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,7,5,9,3] [] [] t105673 = true := by
  decide +kernel
def t105672 : CertTree := (.advance 3 5 t144927)
theorem t105672_ok : checkTreeNode 11 72 10 [2,4,0,1,9,8,7,5,0,3] [] [] t105672 = true := by
  dsimp only [t105672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144927_ok]
  decide +kernel
def t105671 : CertTree := (.conflictDup 0 3 5 7)
theorem t105671_ok : checkTreeNode 11 72 10 [2,4,9,1,0,8,7,5,0,3] [] [] t105671 = true := by
  decide +kernel
def t105670 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105670_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,7,5,0,3] [9] [] t105670 = true := by
  decide +kernel
def t105669 : CertTree := (.branch false t144923 [(2,t144924),(5,t144925),(8,t144926)])
theorem t105669_ok : checkTreeNode 11 72 10 [2,4,0,1,8,0,7,5,0,3] [] [] t105669 = true := by
  dsimp only [t105669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144923_ok,t144924_ok,t144925_ok,t144926_ok]
  decide +kernel
def t105668 : CertTree := (.conflictDup 5 7 7 10)
theorem t105668_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,9,5,8,3] [] [] t105668 = true := by
  decide +kernel
def t105667 : CertTree := (.conflictDup 4 6 7 10)
theorem t105667_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,0,5,8,3] [] [] t105667 = true := by
  decide +kernel
def t105666 : CertTree := (.conflictDup 0 4 7 10)
theorem t105666_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,0,5,8,3] [] [] t105666 = true := by
  decide +kernel
def t105665 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t105665_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,0,5,8,3] [9] [] t105665 = true := by
  decide +kernel
def t105664 : CertTree := (.branch false t144920 [(2,t144921),(4,t144922)])
theorem t105664_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,8,5,9,3] [] [] t105664 = true := by
  dsimp only [t105664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144920_ok,t144921_ok,t144922_ok]
  decide +kernel
def t105663 : CertTree := (.advance 3 5 t144919)
theorem t105663_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,8,5,0,3] [] [] t105663 = true := by
  dsimp only [t105663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144919_ok]
  decide +kernel
def t105662 : CertTree := (.conflictDup 1 3 6 8)
theorem t105662_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,8,5,0,3] [] [] t105662 = true := by
  decide +kernel
def t105661 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105661_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,8,5,0,3] [9] [] t105661 = true := by
  decide +kernel
def t105660 : CertTree := (.branch false t144915 [(2,t144916),(6,t144917),(8,t144918)])
theorem t105660_ok : checkTreeNode 11 72 10 [2,4,0,1,8,7,0,5,0,3] [] [] t105660 = true := by
  dsimp only [t105660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144915_ok,t144916_ok,t144917_ok,t144918_ok]
  decide +kernel
def t105659 : CertTree := (.branch false t144911 [(2,t144912),(5,t144913),(6,t144914)])
theorem t105659_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,0,5,9,3] [] [] t105659 = true := by
  dsimp only [t105659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144911_ok,t144912_ok,t144913_ok,t144914_ok]
  decide +kernel
def t105658 : CertTree := (.branch false t144907 [(2,t144908),(5,t144909),(8,t144910)])
theorem t105658_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,9,5,0,3] [] [] t105658 = true := by
  dsimp only [t105658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144907_ok,t144908_ok,t144909_ok,t144910_ok]
  decide +kernel
def t105657 : CertTree := (.branch false t144903 [(2,t144904),(6,t144905),(8,t144906)])
theorem t105657_ok : checkTreeNode 11 72 10 [2,4,0,1,7,9,0,5,0,3] [] [] t105657 = true := by
  dsimp only [t105657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144903_ok,t144904_ok,t144905_ok,t144906_ok]
  decide +kernel
def t105656 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t105656_ok : checkTreeNode 11 72 10 [2,4,9,1,7,0,0,5,0,3] [] [] t105656 = true := by
  decide +kernel
def t105655 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t105655_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,0,5,0,3] [9] [] t105655 = true := by
  decide +kernel
def t66647 : CertTree := (.advance 8 10 t105790)
theorem t66647_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,8,6,3] [] [] t66647 = true := by
  dsimp only [t66647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105790_ok]
  decide +kernel
def t66646 : CertTree := (.advance 8 10 t105789)
theorem t66646_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,8,0,6,3] [] [] t66646 = true := by
  dsimp only [t66646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105789_ok]
  decide +kernel
def t66645 : CertTree := (.conflictDup 3 5 8 10)
theorem t66645_ok : checkTreeNode 11 72 9 [2,5,0,1,8,4,0,0,6,3] [] [] t66645 = true := by
  decide +kernel
def t66644 : CertTree := (.conflictDup 2 4 8 10)
theorem t66644_ok : checkTreeNode 11 72 9 [2,5,8,1,0,4,0,0,6,3] [] [] t66644 = true := by
  decide +kernel
def t66643 : CertTree := (.dual 10002 [(373,p 0x55528e622394834518828c2),(821,p 0x55520e61e31482c418820c2),(75,p 0x54f1ce61a31482c418820c2),(298,p 0x2108162948)] [])
theorem t66643_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,0,6,3] [8] [] t66643 = true := by
  decide +kernel
def t66642 : CertTree := (.branch false t105785 [(2,t105786),(4,t105787),(6,t105788)])
theorem t66642_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,6,8,3] [] [] t66642 = true := by
  dsimp only [t66642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105785_ok,t105786_ok,t105787_ok,t105788_ok]
  decide +kernel
def t66641 : CertTree := (.branch false t105781 [(2,t105782),(4,t105783),(8,t105784)])
theorem t66641_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,8,6,0,3] [] [] t66641 = true := by
  dsimp only [t66641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105781_ok,t105782_ok,t105783_ok,t105784_ok]
  decide +kernel
def t66640 : CertTree := (.advance 3 5 t105780)
theorem t66640_ok : checkTreeNode 11 72 9 [2,5,0,1,8,4,0,6,0,3] [] [] t66640 = true := by
  dsimp only [t66640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105780_ok]
  decide +kernel
def t66639 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66639_ok : checkTreeNode 11 72 9 [2,5,8,1,0,4,0,6,0,3] [] [] t66639 = true := by
  decide +kernel
def t66638 : CertTree := (.dual 11 [(1,p 0xa94941520e61e314824418820c2),(1,p 0xa94941120e61a314824418818c2),(1,p 0x94a4294a)] [])
theorem t66638_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,6,0,3] [8] [] t66638 = true := by
  decide +kernel
def t66637 : CertTree := (.branch false t105776 [(2,t105777),(4,t105778),(7,t105779)])
theorem t66637_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,6,0,8,3] [] [] t66637 = true := by
  dsimp only [t66637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105776_ok,t105777_ok,t105778_ok,t105779_ok]
  decide +kernel
def t66636 : CertTree := (.branch false t105772 [(2,t105773),(4,t105774),(8,t105775)])
theorem t66636_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,6,8,0,3] [] [] t66636 = true := by
  dsimp only [t66636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105772_ok,t105773_ok,t105774_ok,t105775_ok]
  decide +kernel
def t66635 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t66635_ok : checkTreeNode 11 72 9 [2,5,0,1,8,4,6,0,0,3] [] [] t66635 = true := by
  decide +kernel
def t66634 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t66634_ok : checkTreeNode 11 72 9 [2,5,8,1,0,4,6,0,0,3] [] [] t66634 = true := by
  decide +kernel
def t66633 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t66633_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,6,0,0,3] [8] [] t66633 = true := by
  decide +kernel
def t66549 : CertTree := (.branch false t105697 [(2,t105698),(4,t105699),(5,t105700),(6,t105701)])
theorem t66549_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,0,7,5,3] [] [] t66549 = true := by
  dsimp only [t66549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105697_ok,t105698_ok,t105699_ok,t105700_ok,t105701_ok]
  decide +kernel
def t66548 : CertTree := (.branch false t105692 [(2,t105693),(4,t105694),(5,t105695),(7,t105696)])
theorem t66548_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,7,0,5,3] [] [] t66548 = true := by
  dsimp only [t66548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105692_ok,t105693_ok,t105694_ok,t105695_ok,t105696_ok]
  decide +kernel
def t66547 : CertTree := (.branch false t105687 [(2,t105688),(4,t105689),(6,t105690),(7,t105691)])
theorem t66547_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,0,0,5,3] [] [] t66547 = true := by
  dsimp only [t66547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105687_ok,t105688_ok,t105689_ok,t105690_ok,t105691_ok]
  decide +kernel
def t66546 : CertTree := (.branch false t105683 [(2,t105684),(4,t105685),(5,t105686)])
theorem t66546_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,8,5,7,3] [] [] t66546 = true := by
  dsimp only [t66546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105683_ok,t105684_ok,t105685_ok,t105686_ok]
  decide +kernel
def t66545 : CertTree := (.branch false t105679 [(2,t105680),(4,t105681),(6,t105682)])
theorem t66545_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,0,5,7,3] [] [] t66545 = true := by
  dsimp only [t66545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105679_ok,t105680_ok,t105681_ok,t105682_ok]
  decide +kernel
def t66544 : CertTree := (.advance 3 5 t105678)
theorem t66544_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,0,5,7,3] [] [] t66544 = true := by
  dsimp only [t66544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105678_ok]
  decide +kernel
def t66543 : CertTree := (.conflictDup 0 4 7 10)
theorem t66543_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,0,5,7,3] [] [] t66543 = true := by
  decide +kernel
def t66542 : CertTree := (.dual 5 [(1,p 0x2279a294824418818c2),(2,p 0x79a294a)] [])
theorem t66542_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,0,5,7,3] [8] [] t66542 = true := by
  decide +kernel
def t66541 : CertTree := (.branch false t105674 [(2,t105675),(4,t105676),(5,t105677)])
theorem t66541_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,7,5,8,3] [] [] t66541 = true := by
  dsimp only [t66541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105674_ok,t105675_ok,t105676_ok,t105677_ok]
  decide +kernel
def t66540 : CertTree := (.branch false t105670 [(2,t105671),(4,t105672),(8,t105673)])
theorem t66540_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,7,5,0,3] [] [] t66540 = true := by
  dsimp only [t66540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105670_ok,t105671_ok,t105672_ok,t105673_ok]
  decide +kernel
def t66539 : CertTree := (.advance 3 5 t105669)
theorem t66539_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,7,5,0,3] [] [] t66539 = true := by
  dsimp only [t66539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105669_ok]
  decide +kernel
def t66538 : CertTree := (.conflictDup 1 3 6 8)
theorem t66538_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,7,5,0,3] [] [] t66538 = true := by
  decide +kernel
def t66537 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66537_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,7,5,0,3] [8] [] t66537 = true := by
  decide +kernel
def t66536 : CertTree := (.branch false t105665 [(2,t105666),(4,t105667),(6,t105668)])
theorem t66536_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,0,5,8,3] [] [] t66536 = true := by
  dsimp only [t66536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105665_ok,t105666_ok,t105667_ok,t105668_ok]
  decide +kernel
def t66535 : CertTree := (.branch false t105661 [(2,t105662),(4,t105663),(8,t105664)])
theorem t66535_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,8,5,0,3] [] [] t66535 = true := by
  dsimp only [t66535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105661_ok,t105662_ok,t105663_ok,t105664_ok]
  decide +kernel
def t66534 : CertTree := (.advance 3 5 t105660)
theorem t66534_ok : checkTreeNode 11 72 9 [2,4,0,1,8,7,0,5,0,3] [] [] t66534 = true := by
  dsimp only [t66534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105660_ok]
  decide +kernel
def t66533 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66533_ok : checkTreeNode 11 72 9 [2,4,8,1,0,7,0,5,0,3] [] [] t66533 = true := by
  decide +kernel
def t66532 : CertTree := (.dual 11 [(1,p 0xa94941520e61e314824418820c2),(1,p 0xa94941120e61a314824418818c2),(1,p 0x94a4294a)] [])
theorem t66532_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,0,5,0,3] [8] [] t66532 = true := by
  decide +kernel
def t66531 : CertTree := (.branch false t105655 [(2,t105656),(5,t105657),(6,t105658),(8,t105659)])
theorem t66531_ok : checkTreeNode 11 72 9 [2,4,0,1,7,0,0,5,0,3] [] [] t66531 = true := by
  dsimp only [t66531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105655_ok,t105656_ok,t105657_ok,t105658_ok,t105659_ok]
  decide +kernel
def t35310 : CertTree := (.branch false t66643 [(2,t66644),(4,t66645),(6,t66646),(7,t66647)])
theorem t35310_ok : checkTreeNode 11 72 8 [2,5,0,1,0,4,0,0,6,3] [] [] t35310 = true := by
  dsimp only [t35310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66643_ok,t66644_ok,t66645_ok,t66646_ok,t66647_ok]
  decide +kernel
def t35309 : CertTree := (.branch false t66638 [(2,t66639),(4,t66640),(6,t66641),(8,t66642)])
theorem t35309_ok : checkTreeNode 11 72 8 [2,5,0,1,0,4,0,6,0,3] [] [] t35309 = true := by
  dsimp only [t35309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66638_ok,t66639_ok,t66640_ok,t66641_ok,t66642_ok]
  decide +kernel
def t35308 : CertTree := (.branch false t66633 [(2,t66634),(4,t66635),(7,t66636),(8,t66637)])
theorem t35308_ok : checkTreeNode 11 72 8 [2,5,0,1,0,4,6,0,0,3] [] [] t35308 = true := by
  dsimp only [t35308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66633_ok,t66634_ok,t66635_ok,t66636_ok,t66637_ok]
  decide +kernel
def t35265 : CertTree := (.advance 8 10 t66549)
theorem t35265_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,7,5,3] [] [] t35265 = true := by
  dsimp only [t35265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66549_ok]
  decide +kernel
def t35264 : CertTree := (.advance 8 10 t66548)
theorem t35264_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,7,0,5,3] [] [] t35264 = true := by
  dsimp only [t35264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66548_ok]
  decide +kernel
def t35263 : CertTree := (.advance 8 10 t66547)
theorem t35263_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,0,0,5,3] [] [] t35263 = true := by
  dsimp only [t35263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66547_ok]
  decide +kernel
def t35262 : CertTree := (.conflictDup 3 5 8 10)
theorem t35262_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,0,0,5,3] [] [] t35262 = true := by
  decide +kernel
def t35261 : CertTree := (.conflictDup 2 4 8 10)
theorem t35261_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,0,0,5,3] [] [] t35261 = true := by
  decide +kernel
def t35260 : CertTree := (.dual 7 [(1,p 0xaaa89e31482c418820c2)] [])
theorem t35260_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,0,5,3] [7] [] t35260 = true := by
  decide +kernel
def t35259 : CertTree := (.branch false t66542 [(2,t66543),(4,t66544),(5,t66545),(6,t66546)])
theorem t35259_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,5,7,3] [] [] t35259 = true := by
  dsimp only [t35259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66542_ok,t66543_ok,t66544_ok,t66545_ok,t66546_ok]
  decide +kernel
def t35258 : CertTree := (.branch false t66537 [(2,t66538),(4,t66539),(5,t66540),(8,t66541)])
theorem t35258_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,7,5,0,3] [] [] t35258 = true := by
  dsimp only [t35258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66537_ok,t66538_ok,t66539_ok,t66540_ok,t66541_ok]
  decide +kernel
def t35257 : CertTree := (.branch false t66532 [(2,t66533),(4,t66534),(6,t66535),(8,t66536)])
theorem t35257_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,0,5,0,3] [] [] t35257 = true := by
  dsimp only [t35257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66532_ok,t66533_ok,t66534_ok,t66535_ok,t66536_ok]
  decide +kernel
def t35256 : CertTree := (.advance 3 5 t66531)
theorem t35256_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,0,5,0,3] [] [] t35256 = true := by
  dsimp only [t35256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66531_ok]
  decide +kernel
def t35255 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t35255_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,0,5,0,3] [] [] t35255 = true := by
  decide +kernel
def t35254 : CertTree := (.dual 10001 [(1250,p 0x1529282a89e31482c418820c2),(417,p 0x1529281e79a29481c318818c2),(416,p 0xa4a479a294a)] [])
theorem t35254_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,5,0,3] [7] [] t35254 = true := by
  decide +kernel
def t15857 : CertTree := (.advance 0 2 t35310)
theorem t15857_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,0,6,3] [] [] t15857 = true := by
  dsimp only [t15857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35310_ok]
  decide +kernel
def t15856 : CertTree := (.advance 0 2 t35309)
theorem t15856_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,6,0,3] [] [] t15856 = true := by
  dsimp only [t15856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35309_ok]
  decide +kernel
def t15855 : CertTree := (.advance 0 2 t35308)
theorem t15855_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,6,0,0,3] [] [] t15855 = true := by
  dsimp only [t15855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35308_ok]
  decide +kernel
def t15854 : CertTree := (.conflictDup 0 2 3 5)
theorem t15854_ok : checkTreeNode 11 72 7 [2,5,0,1,6,4,0,0,0,3] [] [] t15854 = true := by
  decide +kernel
def t15853 : CertTree := (.conflictDup 0 2 2 4)
theorem t15853_ok : checkTreeNode 11 72 7 [2,5,6,1,0,4,0,0,0,3] [] [] t15853 = true := by
  decide +kernel
def t15852 : CertTree := (.dual 20 [(1,p 0x1555528e622394834518828c2),(1,p 0x1555520e61e31482c418820c2),(1,p 0x1554f1ce61a29481c318818c2)] [])
theorem t15852_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,0,0,3] [6] [] t15852 = true := by
  decide +kernel
def t15837 : CertTree := (.branch false t35260 [(2,t35261),(4,t35262),(5,t35263),(6,t35264),(7,t35265)])
theorem t15837_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,0,0,5,3] [] [] t15837 = true := by
  dsimp only [t15837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35260_ok,t35261_ok,t35262_ok,t35263_ok,t35264_ok,t35265_ok]
  decide +kernel
def t15836 : CertTree := (.branch false t35254 [(2,t35255),(4,t35256),(5,t35257),(6,t35258),(8,t35259)])
theorem t15836_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,0,5,0,3] [] [] t15836 = true := by
  dsimp only [t15836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35254_ok,t35255_ok,t35256_ok,t35257_ok,t35258_ok,t35259_ok]
  decide +kernel
def t5457 : CertTree := (.branch false t15852 [(2,t15853),(4,t15854),(6,t15855),(7,t15856),(8,t15857)])
theorem t5457_ok : checkTreeNode 11 72 6 [2,5,0,1,0,4,0,0,0,3] [] [] t5457 = true := by
  dsimp only [t5457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15852_ok,t15853_ok,t15854_ok,t15855_ok,t15856_ok,t15857_ok]
  decide +kernel
def t5456 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc4472906962882),(2,p 0x2aaaa41cc3c62905922082),(2,p 0x2aa9e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t5456_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,0,0,3] [5] [] t5456 = true := by
  decide +kernel
def t5453 : CertTree := (.advance 0 2 t15837)
theorem t5453_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,0,5,3] [] [] t5453 = true := by
  dsimp only [t5453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15837_ok]
  decide +kernel
def t5452 : CertTree := (.advance 0 2 t15836)
theorem t5452_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,5,0,3] [] [] t5452 = true := by
  dsimp only [t5452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15836_ok]
  decide +kernel
end Pure11L72
