import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202866 : CertTree := (.conflictDup 1 3 8 10)
theorem t202866_ok : checkTreeNode 12 85 15 [1,6,11,0,4,9,10,2,14,3,5] [] [] t202866 = true := by
  decide +kernel
def t202865 : CertTree := (.conflictDup 2 4 4 8)
theorem t202865_ok : checkTreeNode 12 85 15 [1,6,11,14,4,9,10,2,0,3,5] [] [] t202865 = true := by
  decide +kernel
def t202864 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202864_ok : checkTreeNode 12 85 15 [1,6,11,0,4,9,10,2,0,3,5] [14] [] t202864 = true := by
  decide +kernel
def t189599 : CertTree := (.conflictDup 5 8 8 10)
theorem t189599_ok : checkTreeNode 12 85 14 [1,6,11,9,0,4,10,2,13,3,5] [] [] t189599 = true := by
  decide +kernel
def t189598 : CertTree := (.conflictDup 0 4 4 7)
theorem t189598_ok : checkTreeNode 12 85 14 [1,6,11,9,13,4,10,2,0,3,5] [] [] t189598 = true := by
  decide +kernel
def t189597 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189597_ok : checkTreeNode 12 85 14 [1,6,11,9,0,4,10,2,0,3,5] [13] [] t189597 = true := by
  decide +kernel
def t189596 : CertTree := (.branch false t202864 [(3,t202865),(8,t202866)])
theorem t189596_ok : checkTreeNode 12 85 14 [1,6,11,0,4,9,10,2,0,3,5] [] [] t189596 = true := by
  dsimp only [t189596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202864_ok,t202865_ok,t202866_ok]
  decide +kernel
def t163259 : CertTree := (.conflictDup 1 3 7 10)
theorem t163259_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,0,2,12,3,5] [] [] t163259 = true := by
  decide +kernel
def t163258 : CertTree := (.conflictDup 0 3 5 8)
theorem t163258_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,12,2,0,3,5] [] [] t163258 = true := by
  decide +kernel
def t163257 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163257_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,0,2,0,3,5] [12] [] t163257 = true := by
  decide +kernel
def t163256 : CertTree := (.conflictDup 3 5 8 11)
theorem t163256_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,0,2,12,3,5] [] [] t163256 = true := by
  decide +kernel
def t163255 : CertTree := (.conflictDup 1 3 5 7)
theorem t163255_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,12,2,0,3,5] [] [] t163255 = true := by
  decide +kernel
def t163254 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163254_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,0,2,0,3,5] [12] [] t163254 = true := by
  decide +kernel
def t163253 : CertTree := (.branch false t189597 [(4,t189598),(8,t189599)])
theorem t163253_ok : checkTreeNode 12 85 13 [1,6,11,9,0,4,10,2,0,3,5] [] [] t163253 = true := by
  dsimp only [t163253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189597_ok,t189598_ok,t189599_ok]
  decide +kernel
def t163252 : CertTree := (.conflictDup 2 4 8 11)
theorem t163252_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,0,2,12,3,5] [] [] t163252 = true := by
  decide +kernel
def t163251 : CertTree := (.conflictDup 4 6 6 8)
theorem t163251_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,12,2,0,3,5] [] [] t163251 = true := by
  decide +kernel
def t163250 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163250_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,0,2,0,3,5] [12] [] t163250 = true := by
  decide +kernel
def t163249 : CertTree := (.conflictDup 3 5 8 11)
theorem t163249_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,0,2,12,3,5] [] [] t163249 = true := by
  decide +kernel
def t163248 : CertTree := (.conflictDup 1 3 5 7)
theorem t163248_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,12,2,0,3,5] [] [] t163248 = true := by
  decide +kernel
def t163247 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163247_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,0,2,0,3,5] [12] [] t163247 = true := by
  decide +kernel
def t163246 : CertTree := (.conflictDup 2 4 8 11)
theorem t163246_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,0,2,12,3,5] [] [] t163246 = true := by
  decide +kernel
def t163245 : CertTree := (.conflictDup 4 6 6 8)
theorem t163245_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,12,2,0,3,5] [] [] t163245 = true := by
  decide +kernel
def t163244 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163244_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,0,2,0,3,5] [12] [] t163244 = true := by
  decide +kernel
def t163243 : CertTree := (.advance 4 6 t189596)
theorem t163243_ok : checkTreeNode 12 85 13 [1,6,11,0,4,9,10,2,0,3,5] [] [] t163243 = true := by
  dsimp only [t163243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189596_ok]
  decide +kernel
def t163242 : CertTree := (.conflictDup 1 3 8 10)
theorem t163242_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,11,2,12,3,5] [] [] t163242 = true := by
  decide +kernel
def t163241 : CertTree := (.conflictDup 2 4 5 7)
theorem t163241_ok : checkTreeNode 12 85 13 [1,6,9,12,4,10,11,2,0,3,5] [] [] t163241 = true := by
  decide +kernel
def t163240 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163240_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,11,2,0,3,5] [12] [] t163240 = true := by
  decide +kernel
def t125444 : CertTree := (.conflictDup 3 5 8 11)
theorem t125444_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,0,2,11,3,5] [] [] t125444 = true := by
  decide +kernel
def t125443 : CertTree := (.conflictDup 4 6 6 8)
theorem t125443_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,11,2,0,3,5] [] [] t125443 = true := by
  decide +kernel
def t125442 : CertTree := (.branch false t163257 [(6,t163258),(8,t163259)])
theorem t125442_ok : checkTreeNode 12 85 12 [1,6,11,10,9,4,0,2,0,3,5] [] [] t125442 = true := by
  dsimp only [t125442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163257_ok,t163258_ok,t163259_ok]
  decide +kernel
def t125441 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125441_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,0,2,0,3,5] [11] [] t125441 = true := by
  decide +kernel
def t125440 : CertTree := (.conflictDup 1 3 7 10)
theorem t125440_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,0,2,11,3,5] [] [] t125440 = true := by
  decide +kernel
def t125439 : CertTree := (.conflictDup 4 6 6 8)
theorem t125439_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,11,2,0,3,5] [] [] t125439 = true := by
  decide +kernel
def t125438 : CertTree := (.branch false t163254 [(6,t163255),(8,t163256)])
theorem t125438_ok : checkTreeNode 12 85 12 [1,6,10,11,9,4,0,2,0,3,5] [] [] t125438 = true := by
  dsimp only [t125438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163254_ok,t163255_ok,t163256_ok]
  decide +kernel
def t125437 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125437_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,0,2,0,3,5] [11] [] t125437 = true := by
  decide +kernel
def t125436 : CertTree := (.conflictDup 5 7 8 10)
theorem t125436_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,10,2,11,3,5] [] [] t125436 = true := by
  decide +kernel
def t125435 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t125435_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,10,2,0,3,5] [] [] t125435 = true := by
  decide +kernel
def t125434 : CertTree := (.advance 6 8 t163253)
theorem t125434_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,10,2,0,3,5] [] [] t125434 = true := by
  dsimp only [t125434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163253_ok]
  decide +kernel
def t125433 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125433_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,10,2,0,3,5] [11] [] t125433 = true := by
  decide +kernel
def t125432 : CertTree := (.conflictDup 3 5 8 11)
theorem t125432_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,0,2,11,3,5] [] [] t125432 = true := by
  decide +kernel
def t125431 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t125431_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,11,2,0,3,5] [] [] t125431 = true := by
  decide +kernel
def t125430 : CertTree := (.branch false t163250 [(6,t163251),(8,t163252)])
theorem t125430_ok : checkTreeNode 12 85 12 [1,6,11,9,10,4,0,2,0,3,5] [] [] t125430 = true := by
  dsimp only [t125430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163250_ok,t163251_ok,t163252_ok]
  decide +kernel
def t125429 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125429_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,0,2,0,3,5] [11] [] t125429 = true := by
  decide +kernel
def t125428 : CertTree := (.conflictDup 2 4 8 11)
theorem t125428_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,0,2,11,3,5] [] [] t125428 = true := by
  decide +kernel
def t125427 : CertTree := (.conflictDup 0 3 5 8)
theorem t125427_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,11,2,0,3,5] [] [] t125427 = true := by
  decide +kernel
def t125426 : CertTree := (.branch false t163247 [(6,t163248),(8,t163249)])
theorem t125426_ok : checkTreeNode 12 85 12 [1,6,10,9,11,4,0,2,0,3,5] [] [] t125426 = true := by
  dsimp only [t125426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163247_ok,t163248_ok,t163249_ok]
  decide +kernel
def t125425 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125425_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,0,2,0,3,5] [11] [] t125425 = true := by
  decide +kernel
def t125424 : CertTree := (.conflictDup 4 6 8 10)
theorem t125424_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,0,2,11,3,5] [] [] t125424 = true := by
  decide +kernel
def t125423 : CertTree := (.conflictDup 1 3 5 7)
theorem t125423_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,11,2,0,3,5] [] [] t125423 = true := by
  decide +kernel
def t125422 : CertTree := (.branch false t163244 [(6,t163245),(8,t163246)])
theorem t125422_ok : checkTreeNode 12 85 12 [1,6,9,11,10,4,0,2,0,3,5] [] [] t125422 = true := by
  dsimp only [t125422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163244_ok,t163245_ok,t163246_ok]
  decide +kernel
def t125421 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125421_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,0,2,0,3,5] [11] [] t125421 = true := by
  decide +kernel
def t125420 : CertTree := (.conflictDup 2 4 8 11)
theorem t125420_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,0,2,11,3,5] [] [] t125420 = true := by
  decide +kernel
def t125419 : CertTree := (.conflictDup 1 3 5 7)
theorem t125419_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,11,2,0,3,5] [] [] t125419 = true := by
  decide +kernel
def t125418 : CertTree := (.conflictDup 1 3 4 6)
theorem t125418_ok : checkTreeNode 12 85 12 [1,6,9,10,11,4,0,2,0,3,5] [] [] t125418 = true := by
  decide +kernel
def t125417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125417_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,0,2,0,3,5] [11] [] t125417 = true := by
  decide +kernel
def t125416 : CertTree := (.conflictDup 5 7 8 11)
theorem t125416_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,10,2,11,3,5] [] [] t125416 = true := by
  decide +kernel
def t125415 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t125415_ok : checkTreeNode 12 85 12 [1,6,0,11,4,9,10,2,0,3,5] [] [] t125415 = true := by
  decide +kernel
def t125414 : CertTree := (.advance 6 8 t163243)
theorem t125414_ok : checkTreeNode 12 85 12 [1,6,11,0,4,9,10,2,0,3,5] [] [] t125414 = true := by
  dsimp only [t125414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163243_ok]
  decide +kernel
def t125413 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t125413_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,10,2,0,3,5] [11] [] t125413 = true := by
  decide +kernel
def t125412 : CertTree := (.conflictDup 3 5 8 10)
theorem t125412_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,2,11,3,5] [] [] t125412 = true := by
  decide +kernel
def t125411 : CertTree := (.conflictDup 4 6 6 8)
theorem t125411_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,11,2,0,3,5] [] [] t125411 = true := by
  decide +kernel
def t125410 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125410_ok : checkTreeNode 12 85 12 [1,6,11,10,4,9,0,2,0,3,5] [] [] t125410 = true := by
  decide +kernel
def t125409 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125409_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,2,0,3,5] [11] [] t125409 = true := by
  decide +kernel
def t125408 : CertTree := (.conflictDup 1 3 7 10)
theorem t125408_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,2,11,3,5] [] [] t125408 = true := by
  decide +kernel
def t125407 : CertTree := (.conflictDup 4 6 6 8)
theorem t125407_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,11,2,0,3,5] [] [] t125407 = true := by
  decide +kernel
def t125406 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125406_ok : checkTreeNode 12 85 12 [1,6,10,11,4,9,0,2,0,3,5] [] [] t125406 = true := by
  decide +kernel
def t125405 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125405_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,2,0,3,5] [11] [] t125405 = true := by
  decide +kernel
def t125404 : CertTree := (.conflictDup 4 6 8 10)
theorem t125404_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,2,11,3,5] [] [] t125404 = true := by
  decide +kernel
def t125403 : CertTree := (.conflictDup 3 5 6 8)
theorem t125403_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,11,2,0,3,5] [] [] t125403 = true := by
  decide +kernel
def t125402 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125402_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,0,2,0,3,5] [] [] t125402 = true := by
  decide +kernel
def t125401 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125401_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,2,0,3,5] [11] [] t125401 = true := by
  decide +kernel
def t125400 : CertTree := (.conflictDup 0 3 7 10)
theorem t125400_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,10,2,11,3,5] [] [] t125400 = true := by
  decide +kernel
def t125399 : CertTree := (.conflictDup 1 3 4 6)
theorem t125399_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,10,2,0,3,5] [] [] t125399 = true := by
  decide +kernel
def t125398 : CertTree := (.conflictDup 1 3 3 5)
theorem t125398_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,10,2,0,3,5] [] [] t125398 = true := by
  decide +kernel
def t125397 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125397_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,10,2,0,3,5] [11] [] t125397 = true := by
  decide +kernel
def t125396 : CertTree := (.conflictDup 4 6 8 10)
theorem t125396_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,2,11,3,5] [] [] t125396 = true := by
  decide +kernel
def t125395 : CertTree := (.branch false t163240 [(3,t163241),(8,t163242)])
theorem t125395_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,11,2,0,3,5] [] [] t125395 = true := by
  dsimp only [t125395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163240_ok,t163241_ok,t163242_ok]
  decide +kernel
def t125394 : CertTree := (.conflictDup 1 3 3 5)
theorem t125394_ok : checkTreeNode 12 85 12 [1,6,9,11,4,10,0,2,0,3,5] [] [] t125394 = true := by
  decide +kernel
def t125393 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125393_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,2,0,3,5] [11] [] t125393 = true := by
  decide +kernel
def t88585 : CertTree := (.conflictDup 4 6 8 10)
theorem t88585_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,0,2,10,3,5] [] [] t88585 = true := by
  decide +kernel
def t88584 : CertTree := (.dual 10003 [(1429,p 0x172d2812938d24318818c2),(4285,p 0x1218c6)] [])
theorem t88584_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,10,2,0,3,5] [] [] t88584 = true := by
  decide +kernel
def t88583 : CertTree := (.branch false t125441 [(2,t125442),(6,t125443),(8,t125444)])
theorem t88583_ok : checkTreeNode 12 85 11 [1,6,0,10,9,4,0,2,0,3,5] [] [] t88583 = true := by
  dsimp only [t88583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125441_ok,t125442_ok,t125443_ok,t125444_ok]
  decide +kernel
def t88582 : CertTree := (.branch false t125437 [(3,t125438),(6,t125439),(8,t125440)])
theorem t88582_ok : checkTreeNode 12 85 11 [1,6,10,0,9,4,0,2,0,3,5] [] [] t88582 = true := by
  dsimp only [t88582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125437_ok,t125438_ok,t125439_ok,t125440_ok]
  decide +kernel
def t88581 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88581_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,0,2,0,3,5] [10] [] t88581 = true := by
  decide +kernel
def t88580 : CertTree := (.dual 8 [(1,p 0x1120e61a314824418820c2),(1,p 0x2241cc34629020c6)] [])
theorem t88580_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,2,10,3,5] [] [] t88580 = true := by
  decide +kernel
def t88579 : CertTree := (.branch false t125433 [(2,t125434),(4,t125435),(8,t125436)])
theorem t88579_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,10,2,0,3,5] [] [] t88579 = true := by
  dsimp only [t88579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125433_ok,t125434_ok,t125435_ok,t125436_ok]
  decide +kernel
def t88578 : CertTree := (.branch false t125429 [(2,t125430),(6,t125431),(8,t125432)])
theorem t88578_ok : checkTreeNode 12 85 11 [1,6,0,9,10,4,0,2,0,3,5] [] [] t88578 = true := by
  dsimp only [t88578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125429_ok,t125430_ok,t125431_ok,t125432_ok]
  decide +kernel
def t88577 : CertTree := (.branch false t125425 [(4,t125426),(6,t125427),(8,t125428)])
theorem t88577_ok : checkTreeNode 12 85 11 [1,6,10,9,0,4,0,2,0,3,5] [] [] t88577 = true := by
  dsimp only [t88577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125425_ok,t125426_ok,t125427_ok,t125428_ok]
  decide +kernel
def t88576 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88576_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,2,0,3,5] [10] [] t88576 = true := by
  decide +kernel
def t88575 : CertTree := (.conflictDup 1 3 7 10)
theorem t88575_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,0,2,10,3,5] [] [] t88575 = true := by
  decide +kernel
def t88574 : CertTree := (.conflictDup 0 3 5 8)
theorem t88574_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,10,2,0,3,5] [] [] t88574 = true := by
  decide +kernel
def t88573 : CertTree := (.branch false t125421 [(3,t125422),(6,t125423),(8,t125424)])
theorem t88573_ok : checkTreeNode 12 85 11 [1,6,9,0,10,4,0,2,0,3,5] [] [] t88573 = true := by
  dsimp only [t88573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125421_ok,t125422_ok,t125423_ok,t125424_ok]
  decide +kernel
def t88572 : CertTree := (.branch false t125417 [(4,t125418),(6,t125419),(8,t125420)])
theorem t88572_ok : checkTreeNode 12 85 11 [1,6,9,10,0,4,0,2,0,3,5] [] [] t88572 = true := by
  dsimp only [t88572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125417_ok,t125418_ok,t125419_ok,t125420_ok]
  decide +kernel
def t88571 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88571_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,0,2,0,3,5] [10] [] t88571 = true := by
  decide +kernel
def t88570 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88570_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,2,10,3,5] [] [] t88570 = true := by
  decide +kernel
def t88569 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t88569_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,9,2,0,3,5] [] [] t88569 = true := by
  decide +kernel
def t88568 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88568_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,9,2,0,3,5] [] [] t88568 = true := by
  decide +kernel
def t88567 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831468a41852082902),(2,p 0x318c)] [])
theorem t88567_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,9,2,0,3,5] [] [] t88567 = true := by
  decide +kernel
def t88566 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88566_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,2,0,3,5] [10] [] t88566 = true := by
  decide +kernel
def t88565 : CertTree := (.conflictDup 4 6 8 10)
theorem t88565_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,2,10,3,5] [] [] t88565 = true := by
  decide +kernel
def t88564 : CertTree := (.branch false t125413 [(2,t125414),(3,t125415),(8,t125416)])
theorem t88564_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,10,2,0,3,5] [] [] t88564 = true := by
  dsimp only [t88564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125413_ok,t125414_ok,t125415_ok,t125416_ok]
  decide +kernel
def t88563 : CertTree := (.branch false t125409 [(2,t125410),(6,t125411),(8,t125412)])
theorem t88563_ok : checkTreeNode 12 85 11 [1,6,0,10,4,9,0,2,0,3,5] [] [] t88563 = true := by
  dsimp only [t88563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125409_ok,t125410_ok,t125411_ok,t125412_ok]
  decide +kernel
def t88562 : CertTree := (.branch false t125405 [(3,t125406),(6,t125407),(8,t125408)])
theorem t88562_ok : checkTreeNode 12 85 11 [1,6,10,0,4,9,0,2,0,3,5] [] [] t88562 = true := by
  dsimp only [t88562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125405_ok,t125406_ok,t125407_ok,t125408_ok]
  decide +kernel
def t88561 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88561_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,2,0,3,5] [10] [] t88561 = true := by
  decide +kernel
def t88560 : CertTree := (.conflictDup 3 5 8 10)
theorem t88560_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,2,10,3,5] [] [] t88560 = true := by
  decide +kernel
def t88559 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88559_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,10,2,0,3,5] [] [] t88559 = true := by
  decide +kernel
def t88558 : CertTree := (.branch false t125401 [(2,t125402),(6,t125403),(8,t125404)])
theorem t88558_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,0,2,0,3,5] [] [] t88558 = true := by
  dsimp only [t88558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125401_ok,t125402_ok,t125403_ok,t125404_ok]
  decide +kernel
def t88557 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88557_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,0,2,0,3,5] [] [] t88557 = true := by
  decide +kernel
def t88556 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88556_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,2,0,3,5] [10] [] t88556 = true := by
  decide +kernel
def t88555 : CertTree := (.conflictDup 1 3 7 10)
theorem t88555_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,2,10,3,5] [] [] t88555 = true := by
  decide +kernel
def t88554 : CertTree := (.branch false t125397 [(3,t125398),(5,t125399),(8,t125400)])
theorem t88554_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,10,2,0,3,5] [] [] t88554 = true := by
  dsimp only [t88554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125397_ok,t125398_ok,t125399_ok,t125400_ok]
  decide +kernel
def t88553 : CertTree := (.branch false t125393 [(3,t125394),(6,t125395),(8,t125396)])
theorem t88553_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,0,2,0,3,5] [] [] t88553 = true := by
  dsimp only [t88553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125393_ok,t125394_ok,t125395_ok,t125396_ok]
  decide +kernel
def t88552 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88552_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,0,2,0,3,5] [] [] t88552 = true := by
  decide +kernel
def t88551 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88551_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,2,0,3,5] [10] [] t88551 = true := by
  decide +kernel
def t52592 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t52592_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,2,9,3,5] [] [] t52592 = true := by
  decide +kernel
def t52591 : CertTree := (.dual 9998 [(476,p 0xb96940b49c5a4c45134518828c2),(476,p 0xb96940a49c4a4c44d2c418820c2),(953,p 0x1648e18c4)] [])
theorem t52591_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,9,2,0,3,5] [] [] t52591 = true := by
  decide +kernel
def t52590 : CertTree := (.branch false t88581 [(2,t88582),(3,t88583),(6,t88584),(8,t88585)])
theorem t52590_ok : checkTreeNode 12 85 10 [1,6,0,0,9,4,0,2,0,3,5] [] [] t52590 = true := by
  dsimp only [t52590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88581_ok,t88582_ok,t88583_ok,t88584_ok,t88585_ok]
  decide +kernel
def t52589 : CertTree := (.branch false t88576 [(2,t88577),(4,t88578),(6,t88579),(8,t88580)])
theorem t52589_ok : checkTreeNode 12 85 10 [1,6,0,9,0,4,0,2,0,3,5] [] [] t52589 = true := by
  dsimp only [t52589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88576_ok,t88577_ok,t88578_ok,t88579_ok,t88580_ok]
  decide +kernel
def t52588 : CertTree := (.branch false t88571 [(3,t88572),(4,t88573),(6,t88574),(8,t88575)])
theorem t52588_ok : checkTreeNode 12 85 10 [1,6,9,0,0,4,0,2,0,3,5] [] [] t52588 = true := by
  dsimp only [t52588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88571_ok,t88572_ok,t88573_ok,t88574_ok,t88575_ok]
  decide +kernel
def t52587 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t52587_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,2,0,3,5] [9] [] t52587 = true := by
  decide +kernel
def t52586 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t52586_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,2,9,3,5] [] [] t52586 = true := by
  decide +kernel
def t52585 : CertTree := (.branch false t88566 [(2,t88567),(3,t88568),(5,t88569),(8,t88570)])
theorem t52585_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,9,2,0,3,5] [] [] t52585 = true := by
  dsimp only [t52585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88566_ok,t88567_ok,t88568_ok,t88569_ok,t88570_ok]
  decide +kernel
def t52584 : CertTree := (.branch false t88561 [(2,t88562),(3,t88563),(6,t88564),(8,t88565)])
theorem t52584_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,0,2,0,3,5] [] [] t52584 = true := by
  dsimp only [t52584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88561_ok,t88562_ok,t88563_ok,t88564_ok,t88565_ok]
  decide +kernel
def t52583 : CertTree := (.branch false t88556 [(2,t88557),(5,t88558),(6,t88559),(8,t88560)])
theorem t52583_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,0,2,0,3,5] [] [] t52583 = true := by
  dsimp only [t52583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88556_ok,t88557_ok,t88558_ok,t88559_ok,t88560_ok]
  decide +kernel
def t52582 : CertTree := (.branch false t88551 [(3,t88552),(5,t88553),(6,t88554),(8,t88555)])
theorem t52582_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,0,2,0,3,5] [] [] t52582 = true := by
  dsimp only [t52582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88551_ok,t88552_ok,t88553_ok,t88554_ok,t88555_ok]
  decide +kernel
def t52581 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t52581_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,2,0,3,5] [9] [] t52581 = true := by
  decide +kernel
def t27785 : CertTree := (.branch false t52587 [(2,t52588),(3,t52589),(4,t52590),(6,t52591),(8,t52592)])
theorem t27785_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,0,2,0,3,5] [] [] t27785 = true := by
  dsimp only [t27785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52587_ok,t52588_ok,t52589_ok,t52590_ok,t52591_ok,t52592_ok]
  decide +kernel
def t27784 : CertTree := (.branch false t52581 [(2,t52582),(3,t52583),(5,t52584),(6,t52585),(8,t52586)])
theorem t27784_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,2,0,3,5] [] [] t27784 = true := by
  dsimp only [t27784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52581_ok,t52582_ok,t52583_ok,t52584_ok,t52585_ok,t52586_ok]
  decide +kernel
def t14025 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14025_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,2,7,3,5] [] [] t14025 = true := by
  decide +kernel
def t14024 : CertTree := (.dual 10002 [(268,p 0xb96940b49c5a4c4d120831a3082),(357,p 0xb96940b49c524c44d1883122082),(1295,p 0x264a5034910830e1882)] [])
theorem t14024_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,7,2,0,3,5] [] [] t14024 = true := by
  decide +kernel
def t14023 : CertTree := (.dual 9998 [(667,p 0xb96941520e610728d1883122082),(666,p 0xb96941320e610728d1483122082),(1000,p 0xa1082)] [])
theorem t14023_ok : checkTreeNode 12 85 8 [1,0,6,0,7,4,0,2,0,3,5] [] [] t14023 = true := by
  decide +kernel
def t14022 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t14022_ok : checkTreeNode 12 85 8 [1,0,6,7,0,4,0,2,0,3,5] [] [] t14022 = true := by
  decide +kernel
def t14021 : CertTree := (.conflictDup 0 2 9 11)
theorem t14021_ok : checkTreeNode 12 85 8 [1,7,6,0,0,4,0,2,0,3,5] [] [] t14021 = true := by
  decide +kernel
def t14020 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14020_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,2,0,3,5] [7] [] t14020 = true := by
  decide +kernel
def t14019 : CertTree := (.advance 9 11 t27785)
theorem t14019_ok : checkTreeNode 12 85 8 [1,6,0,0,0,4,0,2,0,3,5] [] [] t14019 = true := by
  dsimp only [t14019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27785_ok]
  decide +kernel
def t14018 : CertTree := (.advance 9 11 t27784)
theorem t14018_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,0,2,0,3,5] [] [] t14018 = true := by
  dsimp only [t14018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27784_ok]
  decide +kernel
def t6409 : CertTree := (.conflictDup 7 9 9 11)
theorem t6409_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,2,6,3,5] [] [] t6409 = true := by
  decide +kernel
def t6408 : CertTree := (.conflictDup 6 8 9 11)
theorem t6408_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,2,0,3,5] [] [] t6408 = true := by
  decide +kernel
def t6407 : CertTree := (.dual 10003 [(556,p 0x172d282241cc20e51a6922082),(1111,p 0x172d282241cc20e51a58e1882),(1111,p 0xa1082)] [])
theorem t6407_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,2,0,3,5] [] [] t6407 = true := by
  decide +kernel
def t6406 : CertTree := (.dual 10000 [(116,p 0x172d282e59cc44829069a3082),(349,p 0x172d282e51cc44829069a3082),(116,p 0x172d282e51cc4482906922082),(582,p 0x172d282241cc3462904922082),(581,p 0xa1082)] [])
theorem t6406_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,0,2,0,3,5] [] [] t6406 = true := by
  decide +kernel
def t6405 : CertTree := (.branch false t14020 [(1,t14021),(3,t14022),(4,t14023),(6,t14024),(8,t14025)])
theorem t6405_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,2,0,3,5] [] [] t6405 = true := by
  dsimp only [t6405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14020_ok,t14021_ok,t14022_ok,t14023_ok,t14024_ok,t14025_ok]
  decide +kernel
def t6404 : CertTree := (.advance 0 2 t14019)
theorem t6404_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,2,0,3,5] [] [] t6404 = true := by
  dsimp only [t6404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14019_ok]
  decide +kernel
def t6403 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6403_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,2,0,3,5] [6] [] t6403 = true := by
  decide +kernel
def t6402 : CertTree := (.conflictDup 7 9 9 11)
theorem t6402_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,2,6,3,5] [] [] t6402 = true := by
  decide +kernel
def t6401 : CertTree := (.conflictDup 6 8 9 11)
theorem t6401_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,6,2,0,3,5] [] [] t6401 = true := by
  decide +kernel
def t6400 : CertTree := (.dual 50 [(2,p 0x172d282641cc20e51a6962882),(6,p 0x172d282241cc20e51a58e1882),(5,p 0xa1082)] [])
theorem t6400_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,2,0,3,5] [] [] t6400 = true := by
  decide +kernel
def t6399 : CertTree := (.dual 10 [(1,p 0x172d282e89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t6399_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,2,0,3,5] [] [] t6399 = true := by
  decide +kernel
def t6398 : CertTree := (.dual 10001 [(417,p 0x172d282a890628d1883162882),(833,p 0x172d282a890628d1483122082),(833,p 0x18c60a1082)] [])
theorem t6398_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,2,0,3,5] [] [] t6398 = true := by
  decide +kernel
def t6397 : CertTree := (.advance 0 2 t14018)
theorem t6397_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,2,0,3,5] [] [] t6397 = true := by
  dsimp only [t6397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14018_ok]
  decide +kernel
def t6396 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6396_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,2,0,3,5] [6] [] t6396 = true := by
  decide +kernel
def t2414 : CertTree := (.branch false t6403 [(1,t6404),(2,t6405),(3,t6406),(4,t6407),(6,t6408),(8,t6409)])
theorem t2414_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,2,0,3,5] [] [] t2414 = true := by
  dsimp only [t2414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6403_ok,t6404_ok,t6405_ok,t6406_ok,t6407_ok,t6408_ok,t6409_ok]
  decide +kernel
def t2413 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05c939889e6962882),(1,p 0xb96b50b5a45ad04c839879a5922082),(2,p 0xb96b50b5a45ad044839879a4922082),(3,p 0x5cb5a85ad244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2413_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,2,5,3,0] [] [] t2413 = true := by
  decide +kernel
def t2412 : CertTree := (.dual 8 [(1,p 0xb96b5172d2812938949889a6922082),(2,p 0xb5ac1084)] [])
theorem t2412_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,5,2,0,3,0] [] [] t2412 = true := by
  decide +kernel
def t2411 : CertTree := (.dual 10001 [(326,p 0xb96b5172d282e51cc24e52269a3082),(217,p 0xb96b5172d282641cc20e51a6962882),(653,p 0xb96b5172d282241cc20e51a58e1882),(326,p 0x2e5ad44c94a038a1082),(326,p 0x5cb5a838a1082),(543,p 0x2d6b0a1082)] [])
theorem t2411_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,0,2,0,3,0] [] [] t2411 = true := by
  decide +kernel
def t2410 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2410_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,0,2,0,3,0] [] [] t2410 = true := by
  decide +kernel
def t2409 : CertTree := (.dual 20 [(2,p 0xb96b5172d282241cc44d1883122082),(1,p 0xb96b51729282241cc34910830e1882),(1,p 0xb96b51525282241cc34910830e1882)] [])
theorem t2409_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,0,2,0,3,0] [] [] t2409 = true := by
  decide +kernel
def t2408 : CertTree := (.dual 10002 [(1667,p 0xb96b5172d282241cc44d24418820c2),(3333,p 0x5ad6)] [])
theorem t2408_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,0,2,0,3,0] [] [] t2408 = true := by
  decide +kernel
def t2407 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505c939889e6962882),(1,p 0x172d6a2e5a504c839879a5922082),(2,p 0x172d6a2e5a5044839879a4922082),(3,p 0x5cb5a85a5244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2407_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,2,0,3,0] [5] [] t2407 = true := by
  decide +kernel
def t2406 : CertTree := (.branch false t6396 [(1,t6397),(2,t6398),(3,t6399),(5,t6400),(6,t6401),(8,t6402)])
theorem t2406_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,2,0,3,5] [] [] t2406 = true := by
  dsimp only [t2406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6396_ok,t6397_ok,t6398_ok,t6399_ok,t6400_ok,t6401_ok,t6402_ok]
  decide +kernel
def t2405 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d320c51e6962882),(1,p 0xb96b50b5a45ad04d11cc51a5922082),(2,p 0xb96b50b5a45ad04511cc51a4922082),(3,p 0x5cb5a85ad244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2405_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,2,5,3,0] [] [] t2405 = true := by
  decide +kernel
def t2404 : CertTree := (.dual 9999 [(165,p 0xb96b5172d2816939520c5226962882),(331,p 0xb96b5172d2816939120c51e5962882),(578,p 0xb96b5172d2816939120c51a5922082),(83,p 0x2e5ad41cc61238e1082),(579,p 0x2e5ad418c61238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t2404_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,5,2,0,3,0] [] [] t2404 = true := by
  decide +kernel
def t2403 : CertTree := (.dual 10001 [(326,p 0xb96b5172d282e51cc24e52269a3082),(217,p 0xb96b5172d282641cc20e51a6962882),(653,p 0xb96b5172d282241cc20e51a58e1882),(326,p 0x2e5ad44c94a038a1082),(326,p 0x5cb5a838a1082),(543,p 0x2d6b0a1082)] [])
theorem t2403_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,0,2,0,3,0] [] [] t2403 = true := by
  decide +kernel
def t2402 : CertTree := (.dual 10002 [(531,p 0xb96b5172d282e99062873106962882),(439,p 0xb96b5172d282688e62873106962882),(151,p 0xb96b51729281e68c628631048a1082),(19,p 0x2e5ad45c94a079a318a18c40a1082),(15,p 0x2e5ad45494a079a318a18c40a1082),(19,p 0xb96b50a4a479a318a18c40a1082),(351,p 0x172d6a14948f18c60a1082),(215,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t2402_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,0,2,0,3,0] [] [] t2402 = true := by
  decide +kernel
def t2401 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d2826890628d1483122082),(104,p 0xb96b5172d2826890628b1483122082),(208,p 0xb96b5172d282288e628b1483122082),(105,p 0x172d6a22318c10840e1882),(208,p 0x2e5ad418c60e1882)] [])
theorem t2401_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,0,2,0,3,0] [] [] t2401 = true := by
  decide +kernel
def t2400 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a890628d2c518820c2),(454,p 0xb96b5172d2826890628d2c518820c2),(455,p 0xb96b5172d2826890628d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t2400_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,0,2,0,3,0] [] [] t2400 = true := by
  decide +kernel
def t2399 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d320c51e6962882),(1,p 0x172d6a2e5a504d11cc51a5922082),(2,p 0x172d6a2e5a504511cc51a4922082),(3,p 0x5cb5a85a5244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2399_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,2,0,3,0] [5] [] t2399 = true := by
  decide +kernel
def t728 : CertTree := (.dual 48 [(2,p 0x175cb4a0ba689e6962882),(1,p 0x175cb4a09a279a5922082),(2,p 0x175cb4a08a279a4922082),(3,p 0x5cb4a489e69638e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t728_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,2,0,0,3] [4] [] t728 = true := by
  decide +kernel
def t726 : CertTree := (.dual 48 [(2,p 0x172d6a16b48b5a0ba689e6962882),(1,p 0x172d6a16b48b5a09a279a5922082),(2,p 0x172d6a16b48b5a08a279a4922082),(3,p 0xb96b50b5a489e69638e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t726_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,2,4,3,0] [] [] t726 = true := by
  decide +kernel
def t725 : CertTree := (.dual 9998 [(526,p 0x172d6a2e5a502d272689e6962882),(181,p 0x172d6a2e5a502d27268965962882),(115,p 0x172d6a2e5a502d27268965922082),(181,p 0x172d6a2e5a502d27228965922082),(148,p 0x2e5ad425292259248e1882),(148,p 0x172d6a2259238e1882),(543,p 0x2e5ad434b10840a1082),(148,p 0xb96b50d14a50a1082)] [])
theorem t725_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,4,2,0,3,0] [] [] t725 = true := by
  decide +kernel
def t724 : CertTree := (.branch false t2407 [(1,t2408),(2,t2409),(3,t2410),(4,t2411),(6,t2412),(8,t2413),(10,t2414)])
theorem t724_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,0,2,0,3,0] [] [] t724 = true := by
  dsimp only [t724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2407_ok,t2408_ok,t2409_ok,t2410_ok,t2411_ok,t2412_ok,t2413_ok,t2414_ok]
  decide +kernel
def t723 : CertTree := (.branch false t2399 [(1,t2400),(2,t2401),(3,t2402),(5,t2403),(6,t2404),(8,t2405),(10,t2406)])
theorem t723_ok : checkTreeNode 12 85 5 [1,0,0,0,4,0,0,2,0,3,0] [] [] t723 = true := by
  dsimp only [t723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2399_ok,t2400_ok,t2401_ok,t2402_ok,t2403_ok,t2404_ok,t2405_ok,t2406_ok]
  decide +kernel
end Pure12L85
