import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208468 : CertTree := (.conflictDup 5 8 8 10)
theorem t208468_ok : checkTreeNode 12 85 16 [1,7,5,0,9,2,15,3,14,6,4] [] [] t208468 = true := by
  decide +kernel
def t208467 : CertTree := (.conflictDup 3 5 8 11)
theorem t208467_ok : checkTreeNode 12 85 16 [1,7,5,15,9,2,0,3,14,6,4] [] [] t208467 = true := by
  decide +kernel
def t208466 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208466_ok : checkTreeNode 12 85 16 [1,7,5,0,9,2,0,3,14,6,4] [15] [] t208466 = true := by
  decide +kernel
def t208465 : CertTree := (.conflictDup 4 7 8 11)
theorem t208465_ok : checkTreeNode 12 85 16 [1,7,5,0,9,2,14,3,15,6,4] [] [] t208465 = true := by
  decide +kernel
def t208464 : CertTree := (.conflictDup 0 4 4 8)
theorem t208464_ok : checkTreeNode 12 85 16 [1,7,5,15,9,2,14,3,0,6,4] [] [] t208464 = true := by
  decide +kernel
def t208463 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208463_ok : checkTreeNode 12 85 16 [1,7,5,0,9,2,14,3,0,6,4] [15] [] t208463 = true := by
  decide +kernel
def t202349 : CertTree := (.conflictDup 2 4 8 10)
theorem t202349_ok : checkTreeNode 12 85 15 [1,6,11,8,0,2,10,3,14,5,4] [] [] t202349 = true := by
  decide +kernel
def t202348 : CertTree := (.conflictDup 0 4 4 7)
theorem t202348_ok : checkTreeNode 12 85 15 [1,6,11,8,14,2,10,3,0,5,4] [] [] t202348 = true := by
  decide +kernel
def t202347 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202347_ok : checkTreeNode 12 85 15 [1,6,11,8,0,2,10,3,0,5,4] [14] [] t202347 = true := by
  decide +kernel
def t202346 : CertTree := (.branch false t208466 [(3,t208467),(6,t208468)])
theorem t202346_ok : checkTreeNode 12 85 15 [1,7,5,0,9,2,0,3,14,6,4] [] [] t202346 = true := by
  dsimp only [t202346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208466_ok,t208467_ok,t208468_ok]
  decide +kernel
def t202345 : CertTree := (.branch false t208463 [(3,t208464),(8,t208465)])
theorem t202345_ok : checkTreeNode 12 85 15 [1,7,5,0,9,2,14,3,0,6,4] [] [] t202345 = true := by
  dsimp only [t202345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208463_ok,t208464_ok,t208465_ok]
  decide +kernel
def t202344 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t202344_ok : checkTreeNode 12 85 15 [1,7,5,14,9,2,0,3,0,6,4] [] [] t202344 = true := by
  decide +kernel
def t202343 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t202343_ok : checkTreeNode 12 85 15 [1,7,5,0,9,2,0,3,0,6,4] [14] [] t202343 = true := by
  decide +kernel
def t202342 : CertTree := (.conflictDup 0 3 6 8)
theorem t202342_ok : checkTreeNode 12 85 15 [1,5,11,0,7,2,14,3,10,8,4] [] [] t202342 = true := by
  decide +kernel
def t202341 : CertTree := (.conflictDup 2 4 7 11)
theorem t202341_ok : checkTreeNode 12 85 15 [1,5,11,14,7,2,0,3,10,8,4] [] [] t202341 = true := by
  decide +kernel
def t202340 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t202340_ok : checkTreeNode 12 85 15 [1,5,11,0,7,2,0,3,10,8,4] [14] [] t202340 = true := by
  decide +kernel
def t188456 : CertTree := (.conflictDup 3 6 8 11)
theorem t188456_ok : checkTreeNode 12 85 14 [1,6,11,12,8,2,0,3,13,5,4] [] [] t188456 = true := by
  decide +kernel
def t188455 : CertTree := (.conflictDup 0 3 5 8)
theorem t188455_ok : checkTreeNode 12 85 14 [1,6,11,12,8,2,13,3,0,5,4] [] [] t188455 = true := by
  decide +kernel
def t188454 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188454_ok : checkTreeNode 12 85 14 [1,6,11,12,8,2,0,3,0,5,4] [13] [] t188454 = true := by
  decide +kernel
def t188453 : CertTree := (.branch false t202347 [(4,t202348),(8,t202349)])
theorem t188453_ok : checkTreeNode 12 85 14 [1,6,11,8,0,2,10,3,0,5,4] [] [] t188453 = true := by
  dsimp only [t188453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202347_ok,t202348_ok,t202349_ok]
  decide +kernel
def t188452 : CertTree := (.branch false t202343 [(3,t202344),(6,t202345),(8,t202346)])
theorem t188452_ok : checkTreeNode 12 85 14 [1,7,5,0,9,2,0,3,0,6,4] [] [] t188452 = true := by
  dsimp only [t188452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202343_ok,t202344_ok,t202345_ok,t202346_ok]
  decide +kernel
def t188451 : CertTree := (.branch false t202340 [(3,t202341),(6,t202342)])
theorem t188451_ok : checkTreeNode 12 85 14 [1,5,11,0,7,2,0,3,10,8,4] [] [] t188451 = true := by
  dsimp only [t188451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202340_ok,t202341_ok,t202342_ok]
  decide +kernel
def t188450 : CertTree := (.conflictDup 4 7 7 10)
theorem t188450_ok : checkTreeNode 12 85 14 [1,5,10,0,7,2,13,3,11,8,4] [] [] t188450 = true := by
  decide +kernel
def t188449 : CertTree := (.conflictDup 2 4 8 11)
theorem t188449_ok : checkTreeNode 12 85 14 [1,5,10,13,7,2,0,3,11,8,4] [] [] t188449 = true := by
  decide +kernel
def t188448 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188448_ok : checkTreeNode 12 85 14 [1,5,10,0,7,2,0,3,11,8,4] [13] [] t188448 = true := by
  decide +kernel
def t161498 : CertTree := (.conflictDup 3 6 8 11)
theorem t161498_ok : checkTreeNode 12 85 13 [1,6,0,11,8,2,0,3,12,5,4] [] [] t161498 = true := by
  decide +kernel
def t161497 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t161497_ok : checkTreeNode 12 85 13 [1,6,0,11,8,2,12,3,0,5,4] [] [] t161497 = true := by
  decide +kernel
def t161496 : CertTree := (.conflictDup 0 3 3 5)
theorem t161496_ok : checkTreeNode 12 85 13 [1,6,12,11,8,2,0,3,0,5,4] [] [] t161496 = true := by
  decide +kernel
def t161495 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161495_ok : checkTreeNode 12 85 13 [1,6,0,11,8,2,0,3,0,5,4] [12] [] t161495 = true := by
  decide +kernel
def t161494 : CertTree := (.conflictDup 1 3 8 10)
theorem t161494_ok : checkTreeNode 12 85 13 [1,6,11,0,8,2,0,3,12,5,4] [] [] t161494 = true := by
  decide +kernel
def t161493 : CertTree := (.conflictDup 1 3 5 8)
theorem t161493_ok : checkTreeNode 12 85 13 [1,6,11,0,8,2,12,3,0,5,4] [] [] t161493 = true := by
  decide +kernel
def t161492 : CertTree := (.branch false t188454 [(6,t188455),(8,t188456)])
theorem t161492_ok : checkTreeNode 12 85 13 [1,6,11,12,8,2,0,3,0,5,4] [] [] t161492 = true := by
  dsimp only [t161492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188454_ok,t188455_ok,t188456_ok]
  decide +kernel
def t161491 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161491_ok : checkTreeNode 12 85 13 [1,6,11,0,8,2,0,3,0,5,4] [12] [] t161491 = true := by
  decide +kernel
def t161490 : CertTree := (.advance 6 8 t188453)
theorem t161490_ok : checkTreeNode 12 85 13 [1,6,11,8,0,2,10,3,0,5,4] [] [] t161490 = true := by
  dsimp only [t161490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188453_ok]
  decide +kernel
def t161489 : CertTree := (.advance 0 3 t188452)
theorem t161489_ok : checkTreeNode 12 85 13 [1,7,5,0,9,2,0,3,0,6,4] [] [] t161489 = true := by
  dsimp only [t161489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188452_ok]
  decide +kernel
def t161488 : CertTree := (.conflictDup 3 6 8 10)
theorem t161488_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,3,12,7,4] [] [] t161488 = true := by
  decide +kernel
def t161487 : CertTree := (.conflictDup 3 5 5 8)
theorem t161487_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,12,3,0,7,4] [] [] t161487 = true := by
  decide +kernel
def t161486 : CertTree := (.conflictDup 1 3 3 5)
theorem t161486_ok : checkTreeNode 12 85 13 [1,5,12,9,8,2,0,3,0,7,4] [] [] t161486 = true := by
  decide +kernel
def t161485 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161485_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,3,0,7,4] [12] [] t161485 = true := by
  decide +kernel
def t161484 : CertTree := (.conflictDup 0 3 7 9)
theorem t161484_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,0,3,12,7,4] [] [] t161484 = true := by
  decide +kernel
def t161483 : CertTree := (.conflictDup 0 3 6 8)
theorem t161483_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,12,3,0,7,4] [] [] t161483 = true := by
  decide +kernel
def t161482 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161482_ok : checkTreeNode 12 85 13 [1,5,9,12,8,2,0,3,0,7,4] [] [] t161482 = true := by
  decide +kernel
def t161481 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161481_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,0,3,0,7,4] [12] [] t161481 = true := by
  decide +kernel
def t161480 : CertTree := (.advance 7 9 t188451)
theorem t161480_ok : checkTreeNode 12 85 13 [1,5,11,0,7,2,0,3,10,8,4] [] [] t161480 = true := by
  dsimp only [t161480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188451_ok]
  decide +kernel
def t161479 : CertTree := (.branch false t188448 [(3,t188449),(6,t188450)])
theorem t161479_ok : checkTreeNode 12 85 13 [1,5,10,0,7,2,0,3,11,8,4] [] [] t161479 = true := by
  dsimp only [t161479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188448_ok,t188449_ok,t188450_ok]
  decide +kernel
def t123292 : CertTree := (.conflictDup 3 5 8 10)
theorem t123292_ok : checkTreeNode 12 85 12 [1,7,0,6,10,2,0,3,11,5,4] [] [] t123292 = true := by
  decide +kernel
def t123291 : CertTree := (.conflictDup 3 5 5 8)
theorem t123291_ok : checkTreeNode 12 85 12 [1,7,0,6,10,2,11,3,0,5,4] [] [] t123291 = true := by
  decide +kernel
def t123290 : CertTree := (.conflictDup 1 3 3 6)
theorem t123290_ok : checkTreeNode 12 85 12 [1,7,11,6,10,2,0,3,0,5,4] [] [] t123290 = true := by
  decide +kernel
def t123289 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123289_ok : checkTreeNode 12 85 12 [1,7,0,6,10,2,0,3,0,5,4] [11] [] t123289 = true := by
  decide +kernel
def t123288 : CertTree := (.conflictDup 0 3 7 9)
theorem t123288_ok : checkTreeNode 12 85 12 [1,7,6,0,10,2,0,3,11,5,4] [] [] t123288 = true := by
  decide +kernel
def t123287 : CertTree := (.conflictDup 0 3 6 8)
theorem t123287_ok : checkTreeNode 12 85 12 [1,7,6,0,10,2,11,3,0,5,4] [] [] t123287 = true := by
  decide +kernel
def t123286 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123286_ok : checkTreeNode 12 85 12 [1,7,6,11,10,2,0,3,0,5,4] [] [] t123286 = true := by
  decide +kernel
def t123285 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123285_ok : checkTreeNode 12 85 12 [1,7,6,0,10,2,0,3,0,5,4] [11] [] t123285 = true := by
  decide +kernel
def t123284 : CertTree := (.conflictDup 2 4 8 10)
theorem t123284_ok : checkTreeNode 12 85 12 [1,7,6,10,0,2,0,3,11,5,4] [] [] t123284 = true := by
  decide +kernel
def t123283 : CertTree := (.conflictDup 0 3 6 8)
theorem t123283_ok : checkTreeNode 12 85 12 [1,7,6,10,0,2,11,3,0,5,4] [] [] t123283 = true := by
  decide +kernel
def t123282 : CertTree := (.conflictDup 1 3 4 6)
theorem t123282_ok : checkTreeNode 12 85 12 [1,7,6,10,11,2,0,3,0,5,4] [] [] t123282 = true := by
  decide +kernel
def t123281 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123281_ok : checkTreeNode 12 85 12 [1,7,6,10,0,2,0,3,0,5,4] [11] [] t123281 = true := by
  decide +kernel
def t123280 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2)] [])
theorem t123280_ok : checkTreeNode 12 85 12 [1,6,0,0,8,2,0,3,11,5,4] [] [] t123280 = true := by
  decide +kernel
def t123279 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t123279_ok : checkTreeNode 12 85 12 [1,6,0,0,8,2,11,3,0,5,4] [] [] t123279 = true := by
  decide +kernel
def t123278 : CertTree := (.branch false t161495 [(2,t161496),(6,t161497),(8,t161498)])
theorem t123278_ok : checkTreeNode 12 85 12 [1,6,0,11,8,2,0,3,0,5,4] [] [] t123278 = true := by
  dsimp only [t123278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161495_ok,t161496_ok,t161497_ok,t161498_ok]
  decide +kernel
def t123277 : CertTree := (.branch false t161491 [(3,t161492),(6,t161493),(8,t161494)])
theorem t123277_ok : checkTreeNode 12 85 12 [1,6,11,0,8,2,0,3,0,5,4] [] [] t123277 = true := by
  dsimp only [t123277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161491_ok,t161492_ok,t161493_ok,t161494_ok]
  decide +kernel
def t123276 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123276_ok : checkTreeNode 12 85 12 [1,6,0,0,8,2,0,3,0,5,4] [11] [] t123276 = true := by
  decide +kernel
def t123275 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t123275_ok : checkTreeNode 12 85 12 [1,6,0,8,0,2,10,3,11,5,4] [] [] t123275 = true := by
  decide +kernel
def t123274 : CertTree := (.conflictDup 4 6 6 8)
theorem t123274_ok : checkTreeNode 12 85 12 [1,6,0,8,11,2,10,3,0,5,4] [] [] t123274 = true := by
  decide +kernel
def t123273 : CertTree := (.advance 5 7 t161490)
theorem t123273_ok : checkTreeNode 12 85 12 [1,6,11,8,0,2,10,3,0,5,4] [] [] t123273 = true := by
  dsimp only [t123273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161490_ok]
  decide +kernel
def t123272 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123272_ok : checkTreeNode 12 85 12 [1,6,0,8,0,2,10,3,0,5,4] [11] [] t123272 = true := by
  decide +kernel
def t123271 : CertTree := (.conflictDup 3 6 8 11)
theorem t123271_ok : checkTreeNode 12 85 12 [1,6,0,8,10,2,0,3,11,5,4] [] [] t123271 = true := by
  decide +kernel
def t123270 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a34618830c2),(1429,p 0x94a418c6)] [])
theorem t123270_ok : checkTreeNode 12 85 12 [1,6,0,8,10,2,11,3,0,5,4] [] [] t123270 = true := by
  decide +kernel
def t123269 : CertTree := (.conflictDup 0 3 3 5)
theorem t123269_ok : checkTreeNode 12 85 12 [1,6,11,8,10,2,0,3,0,5,4] [] [] t123269 = true := by
  decide +kernel
def t123268 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123268_ok : checkTreeNode 12 85 12 [1,6,0,8,10,2,0,3,0,5,4] [11] [] t123268 = true := by
  decide +kernel
def t123267 : CertTree := (.conflictDup 1 3 8 10)
theorem t123267_ok : checkTreeNode 12 85 12 [1,6,10,8,0,2,0,3,11,5,4] [] [] t123267 = true := by
  decide +kernel
def t123266 : CertTree := (.conflictDup 1 3 5 8)
theorem t123266_ok : checkTreeNode 12 85 12 [1,6,10,8,0,2,11,3,0,5,4] [] [] t123266 = true := by
  decide +kernel
def t123265 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123265_ok : checkTreeNode 12 85 12 [1,6,10,8,11,2,0,3,0,5,4] [] [] t123265 = true := by
  decide +kernel
def t123264 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123264_ok : checkTreeNode 12 85 12 [1,6,10,8,0,2,0,3,0,5,4] [11] [] t123264 = true := by
  decide +kernel
def t123263 : CertTree := (.conflictDup 1 3 7 9)
theorem t123263_ok : checkTreeNode 12 85 12 [1,6,8,0,10,2,0,3,11,5,4] [] [] t123263 = true := by
  decide +kernel
def t123262 : CertTree := (.conflictDup 1 3 6 8)
theorem t123262_ok : checkTreeNode 12 85 12 [1,6,8,0,10,2,11,3,0,5,4] [] [] t123262 = true := by
  decide +kernel
def t123261 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t123261_ok : checkTreeNode 12 85 12 [1,6,8,11,10,2,0,3,0,5,4] [] [] t123261 = true := by
  decide +kernel
def t123260 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123260_ok : checkTreeNode 12 85 12 [1,6,8,0,10,2,0,3,0,5,4] [11] [] t123260 = true := by
  decide +kernel
def t123259 : CertTree := (.conflictDup 1 3 7 9)
theorem t123259_ok : checkTreeNode 12 85 12 [1,6,8,10,0,2,0,3,11,5,4] [] [] t123259 = true := by
  decide +kernel
def t123258 : CertTree := (.conflictDup 1 3 6 8)
theorem t123258_ok : checkTreeNode 12 85 12 [1,6,8,10,0,2,11,3,0,5,4] [] [] t123258 = true := by
  decide +kernel
def t123257 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t123257_ok : checkTreeNode 12 85 12 [1,6,8,10,11,2,0,3,0,5,4] [] [] t123257 = true := by
  decide +kernel
def t123256 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123256_ok : checkTreeNode 12 85 12 [1,6,8,10,0,2,0,3,0,5,4] [11] [] t123256 = true := by
  decide +kernel
def t123255 : CertTree := (.advance 1 3 t161489)
theorem t123255_ok : checkTreeNode 12 85 12 [1,7,5,0,9,2,0,3,0,6,4] [] [] t123255 = true := by
  dsimp only [t123255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161489_ok]
  decide +kernel
def t123254 : CertTree := (.branch false t161485 [(2,t161486),(6,t161487),(8,t161488)])
theorem t123254_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,0,3,0,7,4] [] [] t123254 = true := by
  dsimp only [t123254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161485_ok,t161486_ok,t161487_ok,t161488_ok]
  decide +kernel
def t123253 : CertTree := (.branch false t161481 [(3,t161482),(6,t161483),(8,t161484)])
theorem t123253_ok : checkTreeNode 12 85 12 [1,5,9,0,8,2,0,3,0,7,4] [] [] t123253 = true := by
  dsimp only [t123253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161481_ok,t161482_ok,t161483_ok,t161484_ok]
  decide +kernel
def t123252 : CertTree := (.conflictDup 5 7 7 9)
theorem t123252_ok : checkTreeNode 12 85 12 [1,5,0,0,7,2,11,3,10,8,4] [] [] t123252 = true := by
  decide +kernel
def t123251 : CertTree := (.conflictDup 3 5 8 10)
theorem t123251_ok : checkTreeNode 12 85 12 [1,5,0,11,7,2,0,3,10,8,4] [] [] t123251 = true := by
  decide +kernel
def t123250 : CertTree := (.advance 9 11 t161480)
theorem t123250_ok : checkTreeNode 12 85 12 [1,5,11,0,7,2,0,3,10,8,4] [] [] t123250 = true := by
  dsimp only [t123250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161480_ok]
  decide +kernel
def t123249 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123249_ok : checkTreeNode 12 85 12 [1,5,0,0,7,2,0,3,10,8,4] [11] [] t123249 = true := by
  decide +kernel
def t123248 : CertTree := (.advance 9 11 t161479)
theorem t123248_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,0,3,11,8,4] [] [] t123248 = true := by
  dsimp only [t123248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161479_ok]
  decide +kernel
def t123247 : CertTree := (.conflictDup 0 3 5 8)
theorem t123247_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,11,3,0,8,4] [] [] t123247 = true := by
  decide +kernel
def t123246 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123246_ok : checkTreeNode 12 85 12 [1,5,10,11,7,2,0,3,0,8,4] [] [] t123246 = true := by
  decide +kernel
def t123245 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123245_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,0,3,0,8,4] [11] [] t123245 = true := by
  decide +kernel
def t86328 : CertTree := (.dual 8 [(1,p 0x1120e61a314824418820c2),(1,p 0x2241cc34629020c6)] [])
theorem t86328_ok : checkTreeNode 12 85 11 [1,7,0,6,0,2,0,3,10,5,4] [] [] t86328 = true := by
  decide +kernel
def t86327 : CertTree := (.dual 10002 [(500,p 0x5cb4a05a4e2d2622414834618830c2),(333,p 0x2e5a5025271e314824418820c2),(334,p 0x1729281a314824418820c2)] [])
theorem t86327_ok : checkTreeNode 12 85 11 [1,7,0,6,0,2,10,3,0,5,4] [] [] t86327 = true := by
  decide +kernel
def t86326 : CertTree := (.branch false t123289 [(2,t123290),(6,t123291),(8,t123292)])
theorem t86326_ok : checkTreeNode 12 85 11 [1,7,0,6,10,2,0,3,0,5,4] [] [] t86326 = true := by
  dsimp only [t86326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123289_ok,t123290_ok,t123291_ok,t123292_ok]
  decide +kernel
def t86325 : CertTree := (.dual 9995 [(370,p 0x5cb4a0b96731120a40e51862883142),(1111,p 0xb94941120e61a3148)] [])
theorem t86325_ok : checkTreeNode 12 85 11 [1,7,10,6,0,2,0,3,0,5,4] [] [] t86325 = true := by
  decide +kernel
def t86324 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86324_ok : checkTreeNode 12 85 11 [1,7,0,6,0,2,0,3,0,5,4] [10] [] t86324 = true := by
  decide +kernel
def t86323 : CertTree := (.conflictDup 1 3 7 9)
theorem t86323_ok : checkTreeNode 12 85 11 [1,7,6,0,0,2,0,3,10,5,4] [] [] t86323 = true := by
  decide +kernel
def t86322 : CertTree := (.conflictDup 1 3 6 8)
theorem t86322_ok : checkTreeNode 12 85 11 [1,7,6,0,0,2,10,3,0,5,4] [] [] t86322 = true := by
  decide +kernel
def t86321 : CertTree := (.branch false t123285 [(3,t123286),(6,t123287),(8,t123288)])
theorem t86321_ok : checkTreeNode 12 85 11 [1,7,6,0,10,2,0,3,0,5,4] [] [] t86321 = true := by
  dsimp only [t86321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123285_ok,t123286_ok,t123287_ok,t123288_ok]
  decide +kernel
def t86320 : CertTree := (.branch false t123281 [(4,t123282),(6,t123283),(8,t123284)])
theorem t86320_ok : checkTreeNode 12 85 11 [1,7,6,10,0,2,0,3,0,5,4] [] [] t86320 = true := by
  dsimp only [t86320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123281_ok,t123282_ok,t123283_ok,t123284_ok]
  decide +kernel
def t86319 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86319_ok : checkTreeNode 12 85 11 [1,7,6,0,0,2,0,3,0,5,4] [10] [] t86319 = true := by
  decide +kernel
def t86318 : CertTree := (.branch false t123276 [(2,t123277),(3,t123278),(6,t123279),(8,t123280)])
theorem t86318_ok : checkTreeNode 12 85 11 [1,6,0,0,8,2,0,3,0,5,4] [] [] t86318 = true := by
  dsimp only [t86318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123276_ok,t123277_ok,t123278_ok,t123279_ok,t123280_ok]
  decide +kernel
def t86317 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t86317_ok : checkTreeNode 12 85 11 [1,6,0,8,0,2,0,3,10,5,4] [] [] t86317 = true := by
  decide +kernel
def t86316 : CertTree := (.branch false t123272 [(2,t123273),(4,t123274),(8,t123275)])
theorem t86316_ok : checkTreeNode 12 85 11 [1,6,0,8,0,2,10,3,0,5,4] [] [] t86316 = true := by
  dsimp only [t86316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123272_ok,t123273_ok,t123274_ok,t123275_ok]
  decide +kernel
def t86315 : CertTree := (.branch false t123268 [(2,t123269),(6,t123270),(8,t123271)])
theorem t86315_ok : checkTreeNode 12 85 11 [1,6,0,8,10,2,0,3,0,5,4] [] [] t86315 = true := by
  dsimp only [t86315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123268_ok,t123269_ok,t123270_ok,t123271_ok]
  decide +kernel
def t86314 : CertTree := (.branch false t123264 [(4,t123265),(6,t123266),(8,t123267)])
theorem t86314_ok : checkTreeNode 12 85 11 [1,6,10,8,0,2,0,3,0,5,4] [] [] t86314 = true := by
  dsimp only [t86314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123264_ok,t123265_ok,t123266_ok,t123267_ok]
  decide +kernel
def t86313 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86313_ok : checkTreeNode 12 85 11 [1,6,0,8,0,2,0,3,0,5,4] [10] [] t86313 = true := by
  decide +kernel
def t86312 : CertTree := (.conflictDup 0 3 8 10)
theorem t86312_ok : checkTreeNode 12 85 11 [1,6,8,0,0,2,0,3,10,5,4] [] [] t86312 = true := by
  decide +kernel
def t86311 : CertTree := (.conflictDup 0 3 5 8)
theorem t86311_ok : checkTreeNode 12 85 11 [1,6,8,0,0,2,10,3,0,5,4] [] [] t86311 = true := by
  decide +kernel
def t86310 : CertTree := (.branch false t123260 [(3,t123261),(6,t123262),(8,t123263)])
theorem t86310_ok : checkTreeNode 12 85 11 [1,6,8,0,10,2,0,3,0,5,4] [] [] t86310 = true := by
  dsimp only [t86310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123260_ok,t123261_ok,t123262_ok,t123263_ok]
  decide +kernel
def t86309 : CertTree := (.branch false t123256 [(4,t123257),(6,t123258),(8,t123259)])
theorem t86309_ok : checkTreeNode 12 85 11 [1,6,8,10,0,2,0,3,0,5,4] [] [] t86309 = true := by
  dsimp only [t86309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123256_ok,t123257_ok,t123258_ok,t123259_ok]
  decide +kernel
def t86308 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86308_ok : checkTreeNode 12 85 11 [1,6,8,0,0,2,0,3,0,5,4] [10] [] t86308 = true := by
  decide +kernel
def t86307 : CertTree := (.advance 4 6 t123255)
theorem t86307_ok : checkTreeNode 12 85 11 [1,7,5,0,9,2,0,3,0,6,4] [] [] t86307 = true := by
  dsimp only [t86307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123255_ok]
  decide +kernel
def t86306 : CertTree := (.advance 9 11 t123254)
theorem t86306_ok : checkTreeNode 12 85 11 [1,5,0,9,8,2,0,3,0,7,4] [] [] t86306 = true := by
  dsimp only [t86306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123254_ok]
  decide +kernel
def t86305 : CertTree := (.advance 9 11 t123253)
theorem t86305_ok : checkTreeNode 12 85 11 [1,5,9,0,8,2,0,3,0,7,4] [] [] t86305 = true := by
  dsimp only [t86305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123253_ok]
  decide +kernel
def t86304 : CertTree := (.branch false t123249 [(2,t123250),(3,t123251),(6,t123252)])
theorem t86304_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,0,3,10,8,4] [] [] t86304 = true := by
  dsimp only [t86304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123249_ok,t123250_ok,t123251_ok,t123252_ok]
  decide +kernel
def t86303 : CertTree := (.conflictDup 5 7 9 11)
theorem t86303_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,10,3,0,8,4] [] [] t86303 = true := by
  decide +kernel
def t86302 : CertTree := (.dual 9999 [(667,p 0x5cb4a0a94730939441c834618830c2),(166,p 0x5cb4a0990730839439c834618830c2),(1500,p 0x4a52)] [])
theorem t86302_ok : checkTreeNode 12 85 11 [1,5,0,10,7,2,0,3,0,8,4] [] [] t86302 = true := by
  decide +kernel
def t86301 : CertTree := (.branch false t123245 [(3,t123246),(6,t123247),(8,t123248)])
theorem t86301_ok : checkTreeNode 12 85 11 [1,5,10,0,7,2,0,3,0,8,4] [] [] t86301 = true := by
  dsimp only [t86301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123245_ok,t123246_ok,t123247_ok,t123248_ok]
  decide +kernel
def t86300 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86300_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,0,3,0,8,4] [10] [] t86300 = true := by
  decide +kernel
def t50473 : CertTree := (.branch false t86324 [(2,t86325),(4,t86326),(6,t86327),(8,t86328)])
theorem t50473_ok : checkTreeNode 12 85 10 [1,7,0,6,0,2,0,3,0,5,4] [] [] t50473 = true := by
  dsimp only [t50473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86324_ok,t86325_ok,t86326_ok,t86327_ok,t86328_ok]
  decide +kernel
def t50472 : CertTree := (.branch false t86319 [(3,t86320),(4,t86321),(6,t86322),(8,t86323)])
theorem t50472_ok : checkTreeNode 12 85 10 [1,7,6,0,0,2,0,3,0,5,4] [] [] t50472 = true := by
  dsimp only [t50472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86319_ok,t86320_ok,t86321_ok,t86322_ok,t86323_ok]
  decide +kernel
def t50471 : CertTree := (.advance 4 6 t86318)
theorem t50471_ok : checkTreeNode 12 85 10 [1,6,0,0,8,2,0,3,0,5,4] [] [] t50471 = true := by
  dsimp only [t50471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86318_ok]
  decide +kernel
def t50470 : CertTree := (.branch false t86313 [(2,t86314),(4,t86315),(6,t86316),(8,t86317)])
theorem t50470_ok : checkTreeNode 12 85 10 [1,6,0,8,0,2,0,3,0,5,4] [] [] t50470 = true := by
  dsimp only [t50470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86313_ok,t86314_ok,t86315_ok,t86316_ok,t86317_ok]
  decide +kernel
def t50469 : CertTree := (.branch false t86308 [(3,t86309),(4,t86310),(6,t86311),(8,t86312)])
theorem t50469_ok : checkTreeNode 12 85 10 [1,6,8,0,0,2,0,3,0,5,4] [] [] t50469 = true := by
  dsimp only [t50469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86308_ok,t86309_ok,t86310_ok,t86311_ok,t86312_ok]
  decide +kernel
def t50468 : CertTree := (.conflictDup 1 3 7 9)
theorem t50468_ok : checkTreeNode 12 85 10 [1,7,5,0,0,2,0,3,9,6,4] [] [] t50468 = true := by
  decide +kernel
def t50467 : CertTree := (.conflictDup 1 3 6 8)
theorem t50467_ok : checkTreeNode 12 85 10 [1,7,5,0,0,2,9,3,0,6,4] [] [] t50467 = true := by
  decide +kernel
def t50466 : CertTree := (.advance 9 11 t86307)
theorem t50466_ok : checkTreeNode 12 85 10 [1,7,5,0,9,2,0,3,0,6,4] [] [] t50466 = true := by
  dsimp only [t50466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86307_ok]
  decide +kernel
def t50465 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t50465_ok : checkTreeNode 12 85 10 [1,7,5,9,0,2,0,3,0,6,4] [] [] t50465 = true := by
  decide +kernel
def t50464 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t50464_ok : checkTreeNode 12 85 10 [1,7,5,0,0,2,0,3,0,6,4] [9] [] t50464 = true := by
  decide +kernel
def t50463 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t50463_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,3,9,7,4] [] [] t50463 = true := by
  decide +kernel
def t50462 : CertTree := (.conflictDup 5 7 9 11)
theorem t50462_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,9,3,0,7,4] [] [] t50462 = true := by
  decide +kernel
def t50461 : CertTree := (.advance 4 6 t86306)
theorem t50461_ok : checkTreeNode 12 85 10 [1,5,0,9,8,2,0,3,0,7,4] [] [] t50461 = true := by
  dsimp only [t50461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86306_ok]
  decide +kernel
def t50460 : CertTree := (.advance 4 6 t86305)
theorem t50460_ok : checkTreeNode 12 85 10 [1,5,9,0,8,2,0,3,0,7,4] [] [] t50460 = true := by
  dsimp only [t50460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86305_ok]
  decide +kernel
def t50459 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t50459_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,3,0,7,4] [9] [] t50459 = true := by
  decide +kernel
def t50458 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(833,p 0x314a)] [])
theorem t50458_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,3,9,7,4] [] [] t50458 = true := by
  decide +kernel
def t50457 : CertTree := (.conflictDup 5 7 9 11)
theorem t50457_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,9,3,0,7,4] [] [] t50457 = true := by
  decide +kernel
def t50456 : CertTree := (.conflictDup 4 6 9 11)
theorem t50456_ok : checkTreeNode 12 85 10 [1,5,0,8,9,2,0,3,0,7,4] [] [] t50456 = true := by
  decide +kernel
def t50455 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t50455_ok : checkTreeNode 12 85 10 [1,5,9,8,0,2,0,3,0,7,4] [] [] t50455 = true := by
  decide +kernel
def t50454 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50454_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,3,0,7,4] [9] [] t50454 = true := by
  decide +kernel
def t50453 : CertTree := (.dual 8 [(1,p 0x1120e61e68841842082102),(1,p 0x111ce61a2908)] [])
theorem t50453_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,3,9,7,4] [] [] t50453 = true := by
  decide +kernel
def t50452 : CertTree := (.conflictDup 5 7 9 11)
theorem t50452_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,9,3,0,7,4] [] [] t50452 = true := by
  decide +kernel
def t50451 : CertTree := (.conflictDup 4 6 9 11)
theorem t50451_ok : checkTreeNode 12 85 10 [1,5,8,0,9,2,0,3,0,7,4] [] [] t50451 = true := by
  decide +kernel
def t50450 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t50450_ok : checkTreeNode 12 85 10 [1,5,8,9,0,2,0,3,0,7,4] [] [] t50450 = true := by
  decide +kernel
def t50449 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t50449_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,3,0,7,4] [9] [] t50449 = true := by
  decide +kernel
def t50448 : CertTree := (.branch false t86300 [(2,t86301),(3,t86302),(6,t86303),(8,t86304)])
theorem t50448_ok : checkTreeNode 12 85 10 [1,5,0,0,7,2,0,3,0,8,4] [] [] t50448 = true := by
  dsimp only [t50448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86300_ok,t86301_ok,t86302_ok,t86303_ok,t86304_ok]
  decide +kernel
def t50447 : CertTree := (.conflictDup 7 9 9 11)
theorem t50447_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,3,9,8,4] [] [] t50447 = true := by
  decide +kernel
def t50446 : CertTree := (.conflictDup 6 8 9 11)
theorem t50446_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,9,3,0,8,4] [] [] t50446 = true := by
  decide +kernel
def t50445 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a94730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t50445_ok : checkTreeNode 12 85 10 [1,5,0,7,9,2,0,3,0,8,4] [] [] t50445 = true := by
  decide +kernel
def t50444 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t50444_ok : checkTreeNode 12 85 10 [1,5,9,7,0,2,0,3,0,8,4] [] [] t50444 = true := by
  decide +kernel
def t50443 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50443_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,3,0,8,4] [9] [] t50443 = true := by
  decide +kernel
def t26288 : CertTree := (.advance 9 11 t50473)
theorem t26288_ok : checkTreeNode 12 85 9 [1,7,0,6,0,2,0,3,0,5,4] [] [] t26288 = true := by
  dsimp only [t26288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50473_ok]
  decide +kernel
def t26287 : CertTree := (.advance 9 11 t50472)
theorem t26287_ok : checkTreeNode 12 85 9 [1,7,6,0,0,2,0,3,0,5,4] [] [] t26287 = true := by
  dsimp only [t26287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50472_ok]
  decide +kernel
def t26286 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26286_ok : checkTreeNode 12 85 9 [1,6,0,0,0,2,0,3,8,5,4] [] [] t26286 = true := by
  decide +kernel
def t26285 : CertTree := (.dual 40 [(1,p 0xb96940b49c5a4c4d13c618830c2),(3,p 0xb96940949c4a4c44d24418820c2),(3,p 0x4a523491c318818c2)] [])
theorem t26285_ok : checkTreeNode 12 85 9 [1,6,0,0,0,2,8,3,0,5,4] [] [] t26285 = true := by
  decide +kernel
def t26284 : CertTree := (.advance 9 11 t50471)
theorem t26284_ok : checkTreeNode 12 85 9 [1,6,0,0,8,2,0,3,0,5,4] [] [] t26284 = true := by
  dsimp only [t26284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50471_ok]
  decide +kernel
def t26283 : CertTree := (.advance 9 11 t50470)
theorem t26283_ok : checkTreeNode 12 85 9 [1,6,0,8,0,2,0,3,0,5,4] [] [] t26283 = true := by
  dsimp only [t26283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50470_ok]
  decide +kernel
def t26282 : CertTree := (.advance 9 11 t50469)
theorem t26282_ok : checkTreeNode 12 85 9 [1,6,8,0,0,2,0,3,0,5,4] [] [] t26282 = true := by
  dsimp only [t26282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50469_ok]
  decide +kernel
def t26281 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26281_ok : checkTreeNode 12 85 9 [1,6,0,0,0,2,0,3,0,5,4] [8] [] t26281 = true := by
  decide +kernel
def t26280 : CertTree := (.branch false t50464 [(3,t50465),(4,t50466),(6,t50467),(8,t50468)])
theorem t26280_ok : checkTreeNode 12 85 9 [1,7,5,0,0,2,0,3,0,6,4] [] [] t26280 = true := by
  dsimp only [t26280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50464_ok,t50465_ok,t50466_ok,t50467_ok,t50468_ok]
  decide +kernel
def t26279 : CertTree := (.conflictDup 7 9 9 11)
theorem t26279_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,3,8,7,4] [] [] t26279 = true := by
  decide +kernel
def t26278 : CertTree := (.conflictDup 6 8 9 11)
theorem t26278_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,8,3,0,7,4] [] [] t26278 = true := by
  decide +kernel
def t26277 : CertTree := (.branch false t50459 [(2,t50460),(3,t50461),(6,t50462),(8,t50463)])
theorem t26277_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,0,3,0,7,4] [] [] t26277 = true := by
  dsimp only [t26277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50459_ok,t50460_ok,t50461_ok,t50462_ok,t50463_ok]
  decide +kernel
def t26276 : CertTree := (.branch false t50454 [(2,t50455),(4,t50456),(6,t50457),(8,t50458)])
theorem t26276_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,0,3,0,7,4] [] [] t26276 = true := by
  dsimp only [t26276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50454_ok,t50455_ok,t50456_ok,t50457_ok,t50458_ok]
  decide +kernel
def t26275 : CertTree := (.branch false t50449 [(3,t50450),(4,t50451),(6,t50452),(8,t50453)])
theorem t26275_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,0,3,0,7,4] [] [] t26275 = true := by
  dsimp only [t26275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50449_ok,t50450_ok,t50451_ok,t50452_ok,t50453_ok]
  decide +kernel
def t26274 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26274_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,3,0,7,4] [8] [] t26274 = true := by
  decide +kernel
def t26273 : CertTree := (.advance 4 6 t50448)
theorem t26273_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,3,0,8,4] [] [] t26273 = true := by
  dsimp only [t26273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50448_ok]
  decide +kernel
def t26272 : CertTree := (.dual 10003 [(370,p 0x172d4916a4172ce614729134618830c2),(371,p 0x172d4916a41524e612728f34618830c2),(1111,p 0xa52818c6),(2222,p 0x5294)] [])
theorem t26272_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,3,8,0,4] [] [] t26272 = true := by
  decide +kernel
def t26271 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t26271_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,8,3,0,0,4] [] [] t26271 = true := by
  decide +kernel
def t26270 : CertTree := (.dual 10001 [(645,p 0x175cb4a0a94730939441c834618830c2),(323,p 0xbae5a5044839839ca2c418820c2),(967,p 0x2a4a52)] [])
theorem t26270_ok : checkTreeNode 12 85 9 [1,5,0,8,7,2,0,3,0,0,4] [] [] t26270 = true := by
  decide +kernel
def t26269 : CertTree := (.dual 8 [(1,p 0x175cb4a0992730839468c41842082102)] [])
theorem t26269_ok : checkTreeNode 12 85 9 [1,5,8,0,7,2,0,3,0,0,4] [] [] t26269 = true := by
  decide +kernel
def t26268 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t26268_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,3,0,0,4] [8] [] t26268 = true := by
  decide +kernel
def t26267 : CertTree := (.branch false t50443 [(2,t50444),(4,t50445),(6,t50446),(8,t50447)])
theorem t26267_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,3,0,8,4] [] [] t26267 = true := by
  dsimp only [t26267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50443_ok,t50444_ok,t50445_ok,t50446_ok,t50447_ok]
  decide +kernel
def t26266 : CertTree := (.dual 9996 [(333,p 0x172d4916a41728e626414834618830c2),(334,p 0x172d4916a41320e61e314824418820c2),(666,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t26266_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,3,8,0,4] [] [] t26266 = true := by
  decide +kernel
def t26265 : CertTree := (.dual 10000 [(286,p 0x175cb4a05a4e2d262241483c618830c2),(285,p 0x175cb4a05a4e292622414834518828c2),(572,p 0xbae525025271a314824418820c2)] [])
theorem t26265_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,8,3,0,0,4] [] [] t26265 = true := by
  decide +kernel
def t26264 : CertTree := (.dual 10001 [(645,p 0x175cb4a0a94730939441c834618830c2),(323,p 0xbae5a5044839839ca2c418820c2),(967,p 0x2a4a52)] [])
theorem t26264_ok : checkTreeNode 12 85 9 [1,5,0,7,8,2,0,3,0,0,4] [] [] t26264 = true := by
  decide +kernel
def t26263 : CertTree := (.dual 9999 [(185,p 0x175cb4a089073111ca40c51862883142),(1296,p 0x2eb96941120e61e3148),(556,p 0xba64a50448398314a)] [])
theorem t26263_ok : checkTreeNode 12 85 9 [1,5,8,7,0,2,0,3,0,0,4] [] [] t26263 = true := by
  decide +kernel
def t26262 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26262_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,3,0,0,4] [8] [] t26262 = true := by
  decide +kernel
def t26261 : CertTree := (.conflictDup 1 3 9 11)
theorem t26261_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,3,0,8,4] [] [] t26261 = true := by
  decide +kernel
def t26260 : CertTree := (.dual 9999 [(667,p 0x172d4916a41324e62268a41842082102),(666,p 0x172d4916a41320e61e68a41842082102),(667,p 0x2e52921ce71a2108)] [])
theorem t26260_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,3,8,0,4] [] [] t26260 = true := by
  decide +kernel
def t26259 : CertTree := (.conflictDup 0 3 5 8)
theorem t26259_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,8,3,0,0,4] [] [] t26259 = true := by
  decide +kernel
def t26258 : CertTree := (.dual 8 [(1,p 0x175cb4a0992730839468c41842082102)] [])
theorem t26258_ok : checkTreeNode 12 85 9 [1,5,7,0,8,2,0,3,0,0,4] [] [] t26258 = true := by
  decide +kernel
def t26257 : CertTree := (.dual 9999 [(185,p 0x175cb4a089073111ca40c51862883142),(1296,p 0x2eb96941120e61e3148),(556,p 0xba64a50448398314a)] [])
theorem t26257_ok : checkTreeNode 12 85 9 [1,5,7,8,0,2,0,3,0,0,4] [] [] t26257 = true := by
  decide +kernel
def t26256 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t26256_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,3,0,0,4] [8] [] t26256 = true := by
  decide +kernel
def t12997 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12997_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,3,7,5,4] [] [] t12997 = true := by
  decide +kernel
def t12996 : CertTree := (.conflictDup 5 7 9 11)
theorem t12996_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,7,3,0,5,4] [] [] t12996 = true := by
  decide +kernel
def t12995 : CertTree := (.conflictDup 4 6 9 11)
theorem t12995_ok : checkTreeNode 12 85 8 [1,0,0,6,7,2,0,3,0,5,4] [] [] t12995 = true := by
  decide +kernel
def t12994 : CertTree := (.dual 10000 [(238,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082),(159,p 0x5494a0890730d18a4122082)] [])
theorem t12994_ok : checkTreeNode 12 85 8 [1,0,7,6,0,2,0,3,0,5,4] [] [] t12994 = true := by
  decide +kernel
def t12993 : CertTree := (.advance 0 2 t26288)
theorem t12993_ok : checkTreeNode 12 85 8 [1,7,0,6,0,2,0,3,0,5,4] [] [] t12993 = true := by
  dsimp only [t12993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26288_ok]
  decide +kernel
def t12992 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t12992_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,3,0,5,4] [7] [] t12992 = true := by
  decide +kernel
def t12991 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t12991_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,3,7,5,4] [] [] t12991 = true := by
  decide +kernel
def t12990 : CertTree := (.conflictDup 5 7 9 11)
theorem t12990_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,7,3,0,5,4] [] [] t12990 = true := by
  decide +kernel
def t12989 : CertTree := (.conflictDup 4 6 9 11)
theorem t12989_ok : checkTreeNode 12 85 8 [1,0,6,0,7,2,0,3,0,5,4] [] [] t12989 = true := by
  decide +kernel
def t12988 : CertTree := (.dual 10000 [(238,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082),(159,p 0x5494a0890730d18a4122082)] [])
theorem t12988_ok : checkTreeNode 12 85 8 [1,0,6,7,0,2,0,3,0,5,4] [] [] t12988 = true := by
  decide +kernel
def t12987 : CertTree := (.advance 0 2 t26287)
theorem t12987_ok : checkTreeNode 12 85 8 [1,7,6,0,0,2,0,3,0,5,4] [] [] t12987 = true := by
  dsimp only [t12987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26287_ok]
  decide +kernel
def t12986 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t12986_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,3,0,5,4] [7] [] t12986 = true := by
  decide +kernel
def t12985 : CertTree := (.branch false t26281 [(2,t26282),(3,t26283),(4,t26284),(6,t26285),(8,t26286)])
theorem t12985_ok : checkTreeNode 12 85 8 [1,6,0,0,0,2,0,3,0,5,4] [] [] t12985 = true := by
  dsimp only [t12985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26281_ok,t26282_ok,t26283_ok,t26284_ok,t26285_ok,t26286_ok]
  decide +kernel
def t12984 : CertTree := (.conflictDup 7 9 9 11)
theorem t12984_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,3,7,6,4] [] [] t12984 = true := by
  decide +kernel
def t12983 : CertTree := (.conflictDup 6 8 9 11)
theorem t12983_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,7,3,0,6,4] [] [] t12983 = true := by
  decide +kernel
def t12982 : CertTree := (.dual 10000 [(833,p 0xb96941524e610728d1883122082),(417,p 0xb96941120e610728d1883122082),(1250,p 0xa1082)] [])
theorem t12982_ok : checkTreeNode 12 85 8 [1,0,5,0,7,2,0,3,0,6,4] [] [] t12982 = true := by
  decide +kernel
def t12981 : CertTree := (.dual 10000 [(238,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082),(159,p 0x5494a0890730d18a4122082)] [])
theorem t12981_ok : checkTreeNode 12 85 8 [1,0,5,7,0,2,0,3,0,6,4] [] [] t12981 = true := by
  decide +kernel
def t12980 : CertTree := (.advance 0 2 t26280)
theorem t12980_ok : checkTreeNode 12 85 8 [1,7,5,0,0,2,0,3,0,6,4] [] [] t12980 = true := by
  dsimp only [t12980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26280_ok]
  decide +kernel
def t12979 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t12979_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,3,0,6,4] [7] [] t12979 = true := by
  decide +kernel
def t12978 : CertTree := (.branch false t26274 [(2,t26275),(3,t26276),(4,t26277),(6,t26278),(8,t26279)])
theorem t12978_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,3,0,7,4] [] [] t12978 = true := by
  dsimp only [t12978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26274_ok,t26275_ok,t26276_ok,t26277_ok,t26278_ok,t26279_ok]
  decide +kernel
def t12977 : CertTree := (.dual 9999 [(769,p 0x2e5a922d482649cc44d2c418820c2),(385,p 0x2e5a922d482641cc3cd2c418820c2),(384,p 0x2e5a922d482241cc34d24318818c2),(385,p 0xb52869218c6)] [])
theorem t12977_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,3,7,0,4] [] [] t12977 = true := by
  decide +kernel
def t12976 : CertTree := (.dual 9999 [(357,p 0x2eb96940b49c5a4c4d13c618830c2),(357,p 0x2eb96940a49c4a4c44d24418820c2),(1072,p 0xba64a503491c318818c2)] [])
theorem t12976_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,7,3,0,0,4] [] [] t12976 = true := by
  decide +kernel
def t12975 : CertTree := (.branch false t26268 [(2,t26269),(3,t26270),(6,t26271),(8,t26272),(9,t26273)])
theorem t12975_ok : checkTreeNode 12 85 8 [1,5,0,0,7,2,0,3,0,0,4] [] [] t12975 = true := by
  dsimp only [t12975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26268_ok,t26269_ok,t26270_ok,t26271_ok,t26272_ok,t26273_ok]
  decide +kernel
def t12974 : CertTree := (.branch false t26262 [(2,t26263),(4,t26264),(6,t26265),(8,t26266),(9,t26267)])
theorem t12974_ok : checkTreeNode 12 85 8 [1,5,0,7,0,2,0,3,0,0,4] [] [] t12974 = true := by
  dsimp only [t12974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26262_ok,t26263_ok,t26264_ok,t26265_ok,t26266_ok,t26267_ok]
  decide +kernel
def t12973 : CertTree := (.branch false t26256 [(3,t26257),(4,t26258),(6,t26259),(8,t26260),(9,t26261)])
theorem t12973_ok : checkTreeNode 12 85 8 [1,5,7,0,0,2,0,3,0,0,4] [] [] t12973 = true := by
  dsimp only [t12973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26256_ok,t26257_ok,t26258_ok,t26259_ok,t26260_ok,t26261_ok]
  decide +kernel
def t12972 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t12972_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,3,0,0,4] [7] [] t12972 = true := by
  decide +kernel
def t5684 : CertTree := (.conflictDup 7 9 9 11)
theorem t5684_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,3,6,5,4] [] [] t5684 = true := by
  decide +kernel
def t5683 : CertTree := (.conflictDup 6 8 9 11)
theorem t5683_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,3,0,5,4] [] [] t5683 = true := by
  decide +kernel
def t5682 : CertTree := (.dual 10000 [(357,p 0x172d282e59cc24e52269a3082),(179,p 0x172d282241cc20e51a6922082),(714,p 0x172d282241cc1ce51a58e1882),(714,p 0x38a1082),(536,p 0xa1082)] [])
theorem t5682_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,3,0,5,4] [] [] t5682 = true := by
  decide +kernel
def t5681 : CertTree := (.branch false t12992 [(1,t12993),(2,t12994),(4,t12995),(6,t12996),(8,t12997)])
theorem t5681_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,3,0,5,4] [] [] t5681 = true := by
  dsimp only [t5681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12992_ok,t12993_ok,t12994_ok,t12995_ok,t12996_ok,t12997_ok]
  decide +kernel
def t5680 : CertTree := (.branch false t12986 [(1,t12987),(3,t12988),(4,t12989),(6,t12990),(8,t12991)])
theorem t5680_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,3,0,5,4] [] [] t5680 = true := by
  dsimp only [t5680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12986_ok,t12987_ok,t12988_ok,t12989_ok,t12990_ok,t12991_ok]
  decide +kernel
def t5679 : CertTree := (.advance 0 2 t12985)
theorem t5679_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,3,0,5,4] [] [] t5679 = true := by
  dsimp only [t5679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12985_ok]
  decide +kernel
def t5678 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t5678_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,3,0,5,4] [6] [] t5678 = true := by
  decide +kernel
def t5677 : CertTree := (.branch false t12979 [(1,t12980),(3,t12981),(4,t12982),(6,t12983),(8,t12984)])
theorem t5677_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,3,0,6,4] [] [] t5677 = true := by
  dsimp only [t5677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12979_ok,t12980_ok,t12981_ok,t12982_ok,t12983_ok,t12984_ok]
  decide +kernel
def t5676 : CertTree := (.dual 10002 [(280,p 0x2e5a922d482649cc44d1883122082),(1055,p 0x2e5a922d482641cc3cd1483122082),(187,p 0x2e5a922d482641cc3c910830e1882),(310,p 0xb52839ce18a50e1882),(249,p 0xa528294a)] [])
theorem t5676_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,3,6,0,4] [] [] t5676 = true := by
  decide +kernel
def t5675 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4511c83122082),(834,p 0x16a50b10840a1082)] [])
theorem t5675_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,6,3,0,0,4] [] [] t5675 = true := by
  decide +kernel
def t5674 : CertTree := (.dual 10002 [(319,p 0x2eb96941524e612728f18831a3082),(107,p 0x2eb96941320e610728d1883162882),(957,p 0x2eb96941120e610728d14830e1882),(319,p 0x1725290a1082),(745,p 0x294a0a1082)] [])
theorem t5674_ok : checkTreeNode 12 85 7 [1,0,5,0,6,2,0,3,0,0,4] [] [] t5674 = true := by
  decide +kernel
def t5673 : CertTree := (.dual 10000 [(84,p 0x2eb9694172ce622414820a31e3882),(64,p 0x2eb96941320e62239481ca31a3082),(1139,p 0x2eb96941320e61e314814a3122082),(63,p 0x2eb96941120e61e314814a3122082),(190,p 0x1725292241cc18a5122082)] [])
theorem t5673_ok : checkTreeNode 12 85 7 [1,0,5,6,0,2,0,3,0,0,4] [] [] t5673 = true := by
  decide +kernel
def t5672 : CertTree := (.dual 8 [(1,p 0x2eb96941324e62268c41842082102),(2,p 0x5294)] [])
theorem t5672_ok : checkTreeNode 12 85 7 [1,6,5,0,0,2,0,3,0,0,4] [] [] t5672 = true := by
  decide +kernel
def t5671 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t5671_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,3,0,0,4] [6] [] t5671 = true := by
  decide +kernel
def t5670 : CertTree := (.branch false t12972 [(2,t12973),(3,t12974),(4,t12975),(6,t12976),(8,t12977),(9,t12978)])
theorem t5670_ok : checkTreeNode 12 85 7 [1,5,0,0,0,2,0,3,0,0,4] [] [] t5670 = true := by
  dsimp only [t5670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12972_ok,t12973_ok,t12974_ok,t12975_ok,t12976_ok,t12977_ok,t12978_ok]
  decide +kernel
def t2069 : CertTree := (.branch false t5678 [(1,t5679),(2,t5680),(3,t5681),(4,t5682),(6,t5683),(8,t5684)])
theorem t2069_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,3,0,5,4] [] [] t2069 = true := by
  dsimp only [t2069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5678_ok,t5679_ok,t5680_ok,t5681_ok,t5682_ok,t5683_ok,t5684_ok]
  decide +kernel
def t2068 : CertTree := (.dual 10003 [(357,p 0x5cb5245a905c939889a5922082),(1072,p 0x5cb5245a904c839879a5922082),(357,p 0x529418a50a1082),(357,p 0x529414a50a1082)] [])
theorem t2068_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,3,5,0,4] [] [] t2068 = true := by
  decide +kernel
def t2067 : CertTree := (.dual 9999 [(764,p 0x5d72d2816938949889e5962882),(262,p 0x2eb96940b49c8965922082),(197,p 0xb52859238e1882),(589,p 0xb52859238a1082),(109,p 0xb52838a1082)] [])
theorem t2067_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,5,3,0,0,4] [] [] t2067 = true := by
  decide +kernel
def t2066 : CertTree := (.dual 9998 [(714,p 0x5d72d282e51cc24e52269a3082),(1429,p 0x5c94a438a1082),(714,p 0x5294)] [])
theorem t2066_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,0,3,0,0,4] [] [] t2066 = true := by
  decide +kernel
def t2065 : CertTree := (.dual 10003 [(417,p 0x5d72d282e59cc44829069a3082),(833,p 0x5d72d282241cc3c62904922082),(417,p 0x294a0a1082)] [])
theorem t2065_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,0,3,0,0,4] [] [] t2065 = true := by
  decide +kernel
def t2064 : CertTree := (.branch false t5671 [(1,t5672),(3,t5673),(4,t5674),(6,t5675),(8,t5676),(9,t5677)])
theorem t2064_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,0,3,0,0,4] [] [] t2064 = true := by
  dsimp only [t2064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5671_ok,t5672_ok,t5673_ok,t5674_ok,t5675_ok,t5676_ok,t5677_ok]
  decide +kernel
def t2063 : CertTree := (.advance 0 2 t5670)
theorem t2063_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,0,3,0,0,4] [] [] t2063 = true := by
  dsimp only [t2063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5670_ok]
  decide +kernel
def t2062 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e6962882),(1,p 0xbae5a504c839879a5922082),(2,p 0xbae5a5044839879a4922082),(3,p 0x2e5a5244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t2062_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,3,0,0,4] [5] [] t2062 = true := by
  decide +kernel
def t590 : CertTree := (.branch false t2062 [(1,t2063),(2,t2064),(3,t2065),(4,t2066),(6,t2067),(8,t2068),(9,t2069)])
theorem t590_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,3,0,0,4] [] [] t590 = true := by
  dsimp only [t590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2062_ok,t2063_ok,t2064_ok,t2065_ok,t2066_ok,t2067_ok,t2068_ok,t2069_ok]
  decide +kernel
end Pure12L85
