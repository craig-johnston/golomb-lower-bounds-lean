import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206984 : CertTree := (.conflictDup 3 5 8 11)
theorem t206984_ok : checkTreeNode 12 85 15 [1,6,11,9,10,13,8,4,14,3,2] [] [] t206984 = true := by
  decide +kernel
def t206983 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206983_ok : checkTreeNode 12 85 15 [1,6,11,9,10,13,8,4,0,3,2] [14] [] t206983 = true := by
  decide +kernel
def t206982 : CertTree := (.conflictDup 4 6 7 11)
theorem t206982_ok : checkTreeNode 12 85 15 [1,6,9,11,13,10,8,4,14,3,2] [] [] t206982 = true := by
  decide +kernel
def t206981 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206981_ok : checkTreeNode 12 85 15 [1,6,9,11,13,10,8,4,0,3,2] [14] [] t206981 = true := by
  decide +kernel
def t199264 : CertTree := (.conflictDup 0 3 8 10)
theorem t199264_ok : checkTreeNode 12 85 14 [3,1,11,0,6,8,10,9,13,2,5] [] [] t199264 = true := by
  decide +kernel
def t199263 : CertTree := (.conflictDup 3 5 6 8)
theorem t199263_ok : checkTreeNode 12 85 14 [3,1,11,13,6,8,10,9,0,2,5] [] [] t199263 = true := by
  decide +kernel
def t199262 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199262_ok : checkTreeNode 12 85 14 [3,1,11,0,6,8,10,9,0,2,5] [13] [] t199262 = true := by
  decide +kernel
def t199261 : CertTree := (.conflictDup 4 7 7 11)
theorem t199261_ok : checkTreeNode 12 85 14 [3,1,0,8,6,13,9,11,10,2,5] [] [] t199261 = true := by
  decide +kernel
def t199260 : CertTree := (.conflictDup 0 3 8 11)
theorem t199260_ok : checkTreeNode 12 85 14 [3,1,13,8,6,0,9,11,10,2,5] [] [] t199260 = true := by
  decide +kernel
def t199259 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199259_ok : checkTreeNode 12 85 14 [3,1,0,8,6,0,9,11,10,2,5] [13] [] t199259 = true := by
  decide +kernel
def t198380 : CertTree := (.conflictDup 5 7 8 11)
theorem t198380_ok : checkTreeNode 12 85 14 [1,6,0,11,9,10,8,4,13,3,2] [] [] t198380 = true := by
  decide +kernel
def t198379 : CertTree := (.conflictDup 0 4 4 8)
theorem t198379_ok : checkTreeNode 12 85 14 [1,6,13,11,9,10,8,4,0,3,2] [] [] t198379 = true := by
  decide +kernel
def t198378 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198378_ok : checkTreeNode 12 85 14 [1,6,0,11,9,10,8,4,0,3,2] [13] [] t198378 = true := by
  decide +kernel
def t198377 : CertTree := (.conflictDup 0 3 8 11)
theorem t198377_ok : checkTreeNode 12 85 14 [1,6,11,10,9,0,8,4,13,3,2] [] [] t198377 = true := by
  decide +kernel
def t198376 : CertTree := (.conflictDup 2 4 5 7)
theorem t198376_ok : checkTreeNode 12 85 14 [1,6,11,10,9,13,8,4,0,3,2] [] [] t198376 = true := by
  decide +kernel
def t198375 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198375_ok : checkTreeNode 12 85 14 [1,6,11,10,9,0,8,4,0,3,2] [13] [] t198375 = true := by
  decide +kernel
def t198374 : CertTree := (.conflictDup 1 3 8 10)
theorem t198374_ok : checkTreeNode 12 85 14 [1,6,10,0,9,11,8,4,13,3,2] [] [] t198374 = true := by
  decide +kernel
def t198373 : CertTree := (.conflictDup 2 4 5 8)
theorem t198373_ok : checkTreeNode 12 85 14 [1,6,10,13,9,11,8,4,0,3,2] [] [] t198373 = true := by
  decide +kernel
def t198372 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198372_ok : checkTreeNode 12 85 14 [1,6,10,0,9,11,8,4,0,3,2] [13] [] t198372 = true := by
  decide +kernel
def t198371 : CertTree := (.conflictDup 1 3 8 10)
theorem t198371_ok : checkTreeNode 12 85 14 [1,6,10,11,9,0,8,4,13,3,2] [] [] t198371 = true := by
  decide +kernel
def t198370 : CertTree := (.conflictDup 2 4 5 7)
theorem t198370_ok : checkTreeNode 12 85 14 [1,6,10,11,9,13,8,4,0,3,2] [] [] t198370 = true := by
  decide +kernel
def t198369 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198369_ok : checkTreeNode 12 85 14 [1,6,10,11,9,0,8,4,0,3,2] [13] [] t198369 = true := by
  decide +kernel
def t198368 : CertTree := (.conflictDup 5 7 8 11)
theorem t198368_ok : checkTreeNode 12 85 14 [1,6,0,9,11,10,8,4,13,3,2] [] [] t198368 = true := by
  decide +kernel
def t198367 : CertTree := (.conflictDup 2 4 5 8)
theorem t198367_ok : checkTreeNode 12 85 14 [1,6,13,9,11,10,8,4,0,3,2] [] [] t198367 = true := by
  decide +kernel
def t198366 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198366_ok : checkTreeNode 12 85 14 [1,6,0,9,11,10,8,4,0,3,2] [13] [] t198366 = true := by
  decide +kernel
def t198365 : CertTree := (.conflictDup 0 3 8 11)
theorem t198365_ok : checkTreeNode 12 85 14 [1,6,11,9,10,0,8,4,13,3,2] [] [] t198365 = true := by
  decide +kernel
def t198364 : CertTree := (.branch false t206983 [(8,t206984)])
theorem t198364_ok : checkTreeNode 12 85 14 [1,6,11,9,10,13,8,4,0,3,2] [] [] t198364 = true := by
  dsimp only [t198364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206983_ok,t206984_ok]
  decide +kernel
def t198363 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198363_ok : checkTreeNode 12 85 14 [1,6,11,9,10,0,8,4,0,3,2] [13] [] t198363 = true := by
  decide +kernel
def t198362 : CertTree := (.conflictDup 1 3 8 10)
theorem t198362_ok : checkTreeNode 12 85 14 [1,6,10,9,11,0,8,4,13,3,2] [] [] t198362 = true := by
  decide +kernel
def t198361 : CertTree := (.conflictDup 1 4 5 8)
theorem t198361_ok : checkTreeNode 12 85 14 [1,6,10,9,11,13,8,4,0,3,2] [] [] t198361 = true := by
  decide +kernel
def t198360 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198360_ok : checkTreeNode 12 85 14 [1,6,10,9,11,0,8,4,0,3,2] [13] [] t198360 = true := by
  decide +kernel
def t198359 : CertTree := (.conflictDup 5 7 8 11)
theorem t198359_ok : checkTreeNode 12 85 14 [1,6,9,0,11,10,8,4,13,3,2] [] [] t198359 = true := by
  decide +kernel
def t198358 : CertTree := (.conflictDup 2 4 5 8)
theorem t198358_ok : checkTreeNode 12 85 14 [1,6,9,13,11,10,8,4,0,3,2] [] [] t198358 = true := by
  decide +kernel
def t198357 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198357_ok : checkTreeNode 12 85 14 [1,6,9,0,11,10,8,4,0,3,2] [13] [] t198357 = true := by
  decide +kernel
def t198356 : CertTree := (.conflictDup 5 7 8 11)
theorem t198356_ok : checkTreeNode 12 85 14 [1,6,9,11,0,10,8,4,13,3,2] [] [] t198356 = true := by
  decide +kernel
def t198355 : CertTree := (.branch false t206981 [(8,t206982)])
theorem t198355_ok : checkTreeNode 12 85 14 [1,6,9,11,13,10,8,4,0,3,2] [] [] t198355 = true := by
  dsimp only [t198355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206981_ok,t206982_ok]
  decide +kernel
def t198354 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198354_ok : checkTreeNode 12 85 14 [1,6,9,11,0,10,8,4,0,3,2] [13] [] t198354 = true := by
  decide +kernel
def t198353 : CertTree := (.conflictDup 0 3 8 10)
theorem t198353_ok : checkTreeNode 12 85 14 [1,6,9,0,10,11,8,4,13,3,2] [] [] t198353 = true := by
  decide +kernel
def t198352 : CertTree := (.conflictDup 3 5 5 8)
theorem t198352_ok : checkTreeNode 12 85 14 [1,6,9,13,10,11,8,4,0,3,2] [] [] t198352 = true := by
  decide +kernel
def t198351 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198351_ok : checkTreeNode 12 85 14 [1,6,9,0,10,11,8,4,0,3,2] [13] [] t198351 = true := by
  decide +kernel
def t198350 : CertTree := (.conflictDup 0 3 8 10)
theorem t198350_ok : checkTreeNode 12 85 14 [1,6,9,11,10,0,8,4,13,3,2] [] [] t198350 = true := by
  decide +kernel
def t198349 : CertTree := (.conflictDup 3 5 5 7)
theorem t198349_ok : checkTreeNode 12 85 14 [1,6,9,11,10,13,8,4,0,3,2] [] [] t198349 = true := by
  decide +kernel
def t198348 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198348_ok : checkTreeNode 12 85 14 [1,6,9,11,10,0,8,4,0,3,2] [13] [] t198348 = true := by
  decide +kernel
def t198347 : CertTree := (.conflictDup 0 3 8 10)
theorem t198347_ok : checkTreeNode 12 85 14 [1,6,9,10,11,0,8,4,13,3,2] [] [] t198347 = true := by
  decide +kernel
def t198346 : CertTree := (.conflictDup 1 4 5 8)
theorem t198346_ok : checkTreeNode 12 85 14 [1,6,9,10,11,13,8,4,0,3,2] [] [] t198346 = true := by
  decide +kernel
def t198345 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198345_ok : checkTreeNode 12 85 14 [1,6,9,10,11,0,8,4,0,3,2] [13] [] t198345 = true := by
  decide +kernel
def t181498 : CertTree := (.conflictDup 6 8 8 11)
theorem t181498_ok : checkTreeNode 12 85 13 [3,1,0,11,6,8,10,9,12,2,5] [] [] t181498 = true := by
  decide +kernel
def t181497 : CertTree := (.conflictDup 0 4 5 8)
theorem t181497_ok : checkTreeNode 12 85 13 [3,1,12,11,6,8,10,9,0,2,5] [] [] t181497 = true := by
  decide +kernel
def t181496 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181496_ok : checkTreeNode 12 85 13 [3,1,0,11,6,8,10,9,0,2,5] [12] [] t181496 = true := by
  decide +kernel
def t181495 : CertTree := (.branch false t199262 [(3,t199263),(8,t199264)])
theorem t181495_ok : checkTreeNode 12 85 13 [3,1,11,0,6,8,10,9,0,2,5] [] [] t181495 = true := by
  dsimp only [t181495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199262_ok,t199263_ok,t199264_ok]
  decide +kernel
def t181494 : CertTree := (.conflictDup 5 7 7 9)
theorem t181494_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,12,9,11,2,5] [] [] t181494 = true := by
  decide +kernel
def t181493 : CertTree := (.conflictDup 1 3 8 10)
theorem t181493_ok : checkTreeNode 12 85 13 [3,1,12,10,6,8,0,9,11,2,5] [] [] t181493 = true := by
  decide +kernel
def t181492 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181492_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,0,9,11,2,5] [12] [] t181492 = true := by
  decide +kernel
def t181491 : CertTree := (.conflictDup 5 7 8 11)
theorem t181491_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,11,9,12,2,5] [] [] t181491 = true := by
  decide +kernel
def t181490 : CertTree := (.conflictDup 2 5 5 8)
theorem t181490_ok : checkTreeNode 12 85 13 [3,1,12,10,6,8,11,9,0,2,5] [] [] t181490 = true := by
  decide +kernel
def t181489 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181489_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,11,9,0,2,5] [12] [] t181489 = true := by
  decide +kernel
def t181488 : CertTree := (.conflictDup 4 7 7 9)
theorem t181488_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,9,12,11,2,5] [] [] t181488 = true := by
  decide +kernel
def t181487 : CertTree := (.conflictDup 1 3 8 10)
theorem t181487_ok : checkTreeNode 12 85 13 [3,1,12,10,6,8,9,0,11,2,5] [] [] t181487 = true := by
  decide +kernel
def t181486 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181486_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,9,0,11,2,5] [12] [] t181486 = true := by
  decide +kernel
def t181485 : CertTree := (.conflictDup 4 6 8 10)
theorem t181485_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,9,11,12,2,5] [] [] t181485 = true := by
  decide +kernel
def t181484 : CertTree := (.conflictDup 2 5 5 8)
theorem t181484_ok : checkTreeNode 12 85 13 [3,1,12,10,6,8,9,11,0,2,5] [] [] t181484 = true := by
  decide +kernel
def t181483 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181483_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,9,11,0,2,5] [12] [] t181483 = true := by
  decide +kernel
def t181482 : CertTree := (.conflictDup 5 7 8 11)
theorem t181482_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,11,10,12,2,5] [] [] t181482 = true := by
  decide +kernel
def t181481 : CertTree := (.conflictDup 2 4 6 8)
theorem t181481_ok : checkTreeNode 12 85 13 [3,1,12,9,6,8,11,10,0,2,5] [] [] t181481 = true := by
  decide +kernel
def t181480 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181480_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,11,10,0,2,5] [12] [] t181480 = true := by
  decide +kernel
def t181479 : CertTree := (.conflictDup 4 6 8 10)
theorem t181479_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,10,11,12,2,5] [] [] t181479 = true := by
  decide +kernel
def t181478 : CertTree := (.conflictDup 2 4 6 8)
theorem t181478_ok : checkTreeNode 12 85 13 [3,1,12,9,6,8,10,11,0,2,5] [] [] t181478 = true := by
  decide +kernel
def t181477 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181477_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,10,11,0,2,5] [12] [] t181477 = true := by
  decide +kernel
def t181476 : CertTree := (.conflictDup 4 6 8 11)
theorem t181476_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,10,9,11,2,5] [] [] t181476 = true := by
  decide +kernel
def t181475 : CertTree := (.conflictDup 1 3 8 10)
theorem t181475_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,10,9,11,2,5] [] [] t181475 = true := by
  decide +kernel
def t181474 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181474_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,10,9,11,2,5] [12] [] t181474 = true := by
  decide +kernel
def t181473 : CertTree := (.conflictDup 6 8 8 11)
theorem t181473_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,10,9,12,2,5] [] [] t181473 = true := by
  decide +kernel
def t181472 : CertTree := (.conflictDup 0 5 5 8)
theorem t181472_ok : checkTreeNode 12 85 13 [3,1,12,8,6,11,10,9,0,2,5] [] [] t181472 = true := by
  decide +kernel
def t181471 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181471_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,10,9,0,2,5] [12] [] t181471 = true := by
  decide +kernel
def t181470 : CertTree := (.conflictDup 5 7 7 10)
theorem t181470_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,12,9,11,2,5] [] [] t181470 = true := by
  decide +kernel
def t181469 : CertTree := (.conflictDup 1 3 8 10)
theorem t181469_ok : checkTreeNode 12 85 13 [3,1,12,8,6,10,0,9,11,2,5] [] [] t181469 = true := by
  decide +kernel
def t181468 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181468_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,0,9,11,2,5] [12] [] t181468 = true := by
  decide +kernel
def t181467 : CertTree := (.conflictDup 3 5 8 10)
theorem t181467_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,11,9,12,2,5] [] [] t181467 = true := by
  decide +kernel
def t181466 : CertTree := (.conflictDup 2 4 6 8)
theorem t181466_ok : checkTreeNode 12 85 13 [3,1,12,8,6,10,11,9,0,2,5] [] [] t181466 = true := by
  decide +kernel
def t181465 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181465_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,11,9,0,2,5] [12] [] t181465 = true := by
  decide +kernel
def t181464 : CertTree := (.branch false t199259 [(2,t199260),(5,t199261)])
theorem t181464_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,9,11,10,2,5] [] [] t181464 = true := by
  dsimp only [t181464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199259_ok,t199260_ok,t199261_ok]
  decide +kernel
def t181463 : CertTree := (.conflictDup 4 6 8 11)
theorem t181463_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,9,10,11,2,5] [] [] t181463 = true := by
  decide +kernel
def t181462 : CertTree := (.conflictDup 1 3 8 10)
theorem t181462_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,9,10,11,2,5] [] [] t181462 = true := by
  decide +kernel
def t181461 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181461_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,9,10,11,2,5] [12] [] t181461 = true := by
  decide +kernel
def t181460 : CertTree := (.conflictDup 6 8 8 11)
theorem t181460_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,9,10,12,2,5] [] [] t181460 = true := by
  decide +kernel
def t181459 : CertTree := (.conflictDup 0 5 5 8)
theorem t181459_ok : checkTreeNode 12 85 13 [3,1,12,8,6,11,9,10,0,2,5] [] [] t181459 = true := by
  decide +kernel
def t181458 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181458_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,9,10,0,2,5] [12] [] t181458 = true := by
  decide +kernel
def t181457 : CertTree := (.conflictDup 4 7 7 10)
theorem t181457_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,9,12,11,2,5] [] [] t181457 = true := by
  decide +kernel
def t181456 : CertTree := (.conflictDup 1 3 8 10)
theorem t181456_ok : checkTreeNode 12 85 13 [3,1,12,8,6,10,9,0,11,2,5] [] [] t181456 = true := by
  decide +kernel
def t181455 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181455_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,9,0,11,2,5] [12] [] t181455 = true := by
  decide +kernel
def t181454 : CertTree := (.conflictDup 5 7 8 11)
theorem t181454_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,9,11,12,2,5] [] [] t181454 = true := by
  decide +kernel
def t181453 : CertTree := (.conflictDup 2 4 6 8)
theorem t181453_ok : checkTreeNode 12 85 13 [3,1,12,8,6,10,9,11,0,2,5] [] [] t181453 = true := by
  decide +kernel
def t181452 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181452_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,9,11,0,2,5] [12] [] t181452 = true := by
  decide +kernel
def t181451 : CertTree := (.conflictDup 3 5 8 10)
theorem t181451_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,11,10,12,2,5] [] [] t181451 = true := by
  decide +kernel
def t181450 : CertTree := (.conflictDup 1 4 6 8)
theorem t181450_ok : checkTreeNode 12 85 13 [3,1,12,8,6,9,11,10,0,2,5] [] [] t181450 = true := by
  decide +kernel
def t181449 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181449_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,11,10,0,2,5] [12] [] t181449 = true := by
  decide +kernel
def t181448 : CertTree := (.conflictDup 4 7 7 10)
theorem t181448_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,10,12,11,2,5] [] [] t181448 = true := by
  decide +kernel
def t181447 : CertTree := (.conflictDup 1 3 8 10)
theorem t181447_ok : checkTreeNode 12 85 13 [3,1,12,8,6,9,10,0,11,2,5] [] [] t181447 = true := by
  decide +kernel
def t181446 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181446_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,10,0,11,2,5] [12] [] t181446 = true := by
  decide +kernel
def t181445 : CertTree := (.conflictDup 5 7 8 11)
theorem t181445_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,10,11,12,2,5] [] [] t181445 = true := by
  decide +kernel
def t181444 : CertTree := (.conflictDup 1 4 6 8)
theorem t181444_ok : checkTreeNode 12 85 13 [3,1,12,8,6,9,10,11,0,2,5] [] [] t181444 = true := by
  decide +kernel
def t181443 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181443_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,10,11,0,2,5] [12] [] t181443 = true := by
  decide +kernel
def t179186 : CertTree := (.branch false t198378 [(2,t198379),(8,t198380)])
theorem t179186_ok : checkTreeNode 12 85 13 [1,6,0,11,9,10,8,4,0,3,2] [] [] t179186 = true := by
  dsimp only [t179186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198378_ok,t198379_ok,t198380_ok]
  decide +kernel
def t179185 : CertTree := (.branch false t198375 [(5,t198376),(8,t198377)])
theorem t179185_ok : checkTreeNode 12 85 13 [1,6,11,10,9,0,8,4,0,3,2] [] [] t179185 = true := by
  dsimp only [t179185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198375_ok,t198376_ok,t198377_ok]
  decide +kernel
def t179184 : CertTree := (.branch false t198372 [(3,t198373),(8,t198374)])
theorem t179184_ok : checkTreeNode 12 85 13 [1,6,10,0,9,11,8,4,0,3,2] [] [] t179184 = true := by
  dsimp only [t179184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198372_ok,t198373_ok,t198374_ok]
  decide +kernel
def t179183 : CertTree := (.branch false t198369 [(5,t198370),(8,t198371)])
theorem t179183_ok : checkTreeNode 12 85 13 [1,6,10,11,9,0,8,4,0,3,2] [] [] t179183 = true := by
  dsimp only [t179183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198369_ok,t198370_ok,t198371_ok]
  decide +kernel
def t179182 : CertTree := (.branch false t198366 [(2,t198367),(8,t198368)])
theorem t179182_ok : checkTreeNode 12 85 13 [1,6,0,9,11,10,8,4,0,3,2] [] [] t179182 = true := by
  dsimp only [t179182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198366_ok,t198367_ok,t198368_ok]
  decide +kernel
def t179181 : CertTree := (.branch false t198363 [(5,t198364),(8,t198365)])
theorem t179181_ok : checkTreeNode 12 85 13 [1,6,11,9,10,0,8,4,0,3,2] [] [] t179181 = true := by
  dsimp only [t179181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198363_ok,t198364_ok,t198365_ok]
  decide +kernel
def t179180 : CertTree := (.branch false t198360 [(5,t198361),(8,t198362)])
theorem t179180_ok : checkTreeNode 12 85 13 [1,6,10,9,11,0,8,4,0,3,2] [] [] t179180 = true := by
  dsimp only [t179180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198360_ok,t198361_ok,t198362_ok]
  decide +kernel
def t179179 : CertTree := (.branch false t198357 [(3,t198358),(8,t198359)])
theorem t179179_ok : checkTreeNode 12 85 13 [1,6,9,0,11,10,8,4,0,3,2] [] [] t179179 = true := by
  dsimp only [t179179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198357_ok,t198358_ok,t198359_ok]
  decide +kernel
def t179178 : CertTree := (.branch false t198354 [(4,t198355),(8,t198356)])
theorem t179178_ok : checkTreeNode 12 85 13 [1,6,9,11,0,10,8,4,0,3,2] [] [] t179178 = true := by
  dsimp only [t179178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198354_ok,t198355_ok,t198356_ok]
  decide +kernel
def t179177 : CertTree := (.branch false t198351 [(3,t198352),(8,t198353)])
theorem t179177_ok : checkTreeNode 12 85 13 [1,6,9,0,10,11,8,4,0,3,2] [] [] t179177 = true := by
  dsimp only [t179177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198351_ok,t198352_ok,t198353_ok]
  decide +kernel
def t179176 : CertTree := (.branch false t198348 [(5,t198349),(8,t198350)])
theorem t179176_ok : checkTreeNode 12 85 13 [1,6,9,11,10,0,8,4,0,3,2] [] [] t179176 = true := by
  dsimp only [t179176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198348_ok,t198349_ok,t198350_ok]
  decide +kernel
def t179175 : CertTree := (.branch false t198345 [(5,t198346),(8,t198347)])
theorem t179175_ok : checkTreeNode 12 85 13 [1,6,9,10,11,0,8,4,0,3,2] [] [] t179175 = true := by
  dsimp only [t179175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198345_ok,t198346_ok,t198347_ok]
  decide +kernel
def t150766 : CertTree := (.conflictDup 5 7 8 11)
theorem t150766_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,10,9,11,2,5] [] [] t150766 = true := by
  decide +kernel
def t150765 : CertTree := (.branch false t181496 [(2,t181497),(8,t181498)])
theorem t150765_ok : checkTreeNode 12 85 12 [3,1,0,11,6,8,10,9,0,2,5] [] [] t150765 = true := by
  dsimp only [t150765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181496_ok,t181497_ok,t181498_ok]
  decide +kernel
def t150764 : CertTree := (.advance 1 3 t181495)
theorem t150764_ok : checkTreeNode 12 85 12 [3,1,11,0,6,8,10,9,0,2,5] [] [] t150764 = true := by
  dsimp only [t150764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181495_ok]
  decide +kernel
def t150763 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150763_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,10,9,0,2,5] [11] [] t150763 = true := by
  decide +kernel
def t150762 : CertTree := (.branch false t181492 [(2,t181493),(6,t181494)])
theorem t150762_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,0,9,11,2,5] [] [] t150762 = true := by
  dsimp only [t150762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181492_ok,t181493_ok,t181494_ok]
  decide +kernel
def t150761 : CertTree := (.branch false t181489 [(2,t181490),(8,t181491)])
theorem t150761_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,11,9,0,2,5] [] [] t150761 = true := by
  dsimp only [t150761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181489_ok,t181490_ok,t181491_ok]
  decide +kernel
def t150760 : CertTree := (.dual 2 [(2,p 0x94a439ce)] [])
theorem t150760_ok : checkTreeNode 12 85 12 [3,1,11,10,6,8,0,9,0,2,5] [] [] t150760 = true := by
  decide +kernel
def t150759 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150759_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,0,9,0,2,5] [11] [] t150759 = true := by
  decide +kernel
def t150758 : CertTree := (.conflictDup 4 7 7 10)
theorem t150758_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,9,10,11,2,5] [] [] t150758 = true := by
  decide +kernel
def t150757 : CertTree := (.conflictDup 3 5 5 7)
theorem t150757_ok : checkTreeNode 12 85 12 [3,1,0,11,6,8,9,10,0,2,5] [] [] t150757 = true := by
  decide +kernel
def t150756 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t150756_ok : checkTreeNode 12 85 12 [3,1,11,0,6,8,9,10,0,2,5] [] [] t150756 = true := by
  decide +kernel
def t150755 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150755_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,9,10,0,2,5] [11] [] t150755 = true := by
  decide +kernel
def t150754 : CertTree := (.branch false t181486 [(2,t181487),(7,t181488)])
theorem t150754_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,9,0,11,2,5] [] [] t150754 = true := by
  dsimp only [t150754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181486_ok,t181487_ok,t181488_ok]
  decide +kernel
def t150753 : CertTree := (.branch false t181483 [(2,t181484),(8,t181485)])
theorem t150753_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,9,11,0,2,5] [] [] t150753 = true := by
  dsimp only [t150753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181483_ok,t181484_ok,t181485_ok]
  decide +kernel
def t150752 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t150752_ok : checkTreeNode 12 85 12 [3,1,11,10,6,8,9,0,0,2,5] [] [] t150752 = true := by
  decide +kernel
def t150751 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150751_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,9,0,0,2,5] [11] [] t150751 = true := by
  decide +kernel
def t150750 : CertTree := (.conflictDup 3 6 7 10)
theorem t150750_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,0,10,11,2,5] [] [] t150750 = true := by
  decide +kernel
def t150749 : CertTree := (.branch false t181480 [(2,t181481),(8,t181482)])
theorem t150749_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,11,10,0,2,5] [] [] t150749 = true := by
  dsimp only [t150749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181480_ok,t181481_ok,t181482_ok]
  decide +kernel
def t150748 : CertTree := (.conflictDup 0 3 3 5)
theorem t150748_ok : checkTreeNode 12 85 12 [3,1,11,9,6,8,0,10,0,2,5] [] [] t150748 = true := by
  decide +kernel
def t150747 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150747_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,0,10,0,2,5] [11] [] t150747 = true := by
  decide +kernel
def t150746 : CertTree := (.conflictDup 5 7 8 11)
theorem t150746_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,10,0,11,2,5] [] [] t150746 = true := by
  decide +kernel
def t150745 : CertTree := (.branch false t181477 [(2,t181478),(8,t181479)])
theorem t150745_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,10,11,0,2,5] [] [] t150745 = true := by
  dsimp only [t150745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181477_ok,t181478_ok,t181479_ok]
  decide +kernel
def t150744 : CertTree := (.conflictDup 0 4 4 7)
theorem t150744_ok : checkTreeNode 12 85 12 [3,1,11,9,6,8,10,0,0,2,5] [] [] t150744 = true := by
  decide +kernel
def t150743 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150743_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,10,0,0,2,5] [11] [] t150743 = true := by
  decide +kernel
def t150742 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] [])
theorem t150742_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,11,9,10,2,5] [] [] t150742 = true := by
  decide +kernel
def t150741 : CertTree := (.conflictDup 4 6 8 11)
theorem t150741_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,0,9,10,2,5] [] [] t150741 = true := by
  decide +kernel
def t150740 : CertTree := (.conflictDup 1 3 8 10)
theorem t150740_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,0,9,10,2,5] [] [] t150740 = true := by
  decide +kernel
def t150739 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t150739_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,0,9,10,2,5] [11] [] t150739 = true := by
  decide +kernel
def t150738 : CertTree := (.branch false t181474 [(2,t181475),(5,t181476)])
theorem t150738_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,10,9,11,2,5] [] [] t150738 = true := by
  dsimp only [t150738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181474_ok,t181475_ok,t181476_ok]
  decide +kernel
def t150737 : CertTree := (.branch false t181471 [(2,t181472),(8,t181473)])
theorem t150737_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,10,9,0,2,5] [] [] t150737 = true := by
  dsimp only [t150737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181471_ok,t181472_ok,t181473_ok]
  decide +kernel
def t150736 : CertTree := (.conflictDup 2 4 6 8)
theorem t150736_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,10,9,0,2,5] [] [] t150736 = true := by
  decide +kernel
def t150735 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150735_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,10,9,0,2,5] [11] [] t150735 = true := by
  decide +kernel
def t150734 : CertTree := (.branch false t181468 [(2,t181469),(6,t181470)])
theorem t150734_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,0,9,11,2,5] [] [] t150734 = true := by
  dsimp only [t150734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181468_ok,t181469_ok,t181470_ok]
  decide +kernel
def t150733 : CertTree := (.branch false t181465 [(2,t181466),(8,t181467)])
theorem t150733_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,11,9,0,2,5] [] [] t150733 = true := by
  dsimp only [t150733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181465_ok,t181466_ok,t181467_ok]
  decide +kernel
def t150732 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t150732_ok : checkTreeNode 12 85 12 [3,1,11,8,6,10,0,9,0,2,5] [] [] t150732 = true := by
  decide +kernel
def t150731 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150731_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,0,9,0,2,5] [11] [] t150731 = true := by
  decide +kernel
def t150730 : CertTree := (.advance 8 10 t181464)
theorem t150730_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,9,11,10,2,5] [] [] t150730 = true := by
  dsimp only [t150730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181464_ok]
  decide +kernel
def t150729 : CertTree := (.conflictDup 4 6 8 11)
theorem t150729_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,9,0,10,2,5] [] [] t150729 = true := by
  decide +kernel
def t150728 : CertTree := (.conflictDup 1 3 8 10)
theorem t150728_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,9,0,10,2,5] [] [] t150728 = true := by
  decide +kernel
def t150727 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150727_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,9,0,10,2,5] [11] [] t150727 = true := by
  decide +kernel
def t150726 : CertTree := (.branch false t181461 [(2,t181462),(5,t181463)])
theorem t150726_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,9,10,11,2,5] [] [] t150726 = true := by
  dsimp only [t150726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181461_ok,t181462_ok,t181463_ok]
  decide +kernel
def t150725 : CertTree := (.branch false t181458 [(2,t181459),(8,t181460)])
theorem t150725_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,9,10,0,2,5] [] [] t150725 = true := by
  dsimp only [t150725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181458_ok,t181459_ok,t181460_ok]
  decide +kernel
def t150724 : CertTree := (.conflictDup 2 4 6 8)
theorem t150724_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,9,10,0,2,5] [] [] t150724 = true := by
  decide +kernel
def t150723 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150723_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,9,10,0,2,5] [11] [] t150723 = true := by
  decide +kernel
def t150722 : CertTree := (.branch false t181455 [(2,t181456),(7,t181457)])
theorem t150722_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,9,0,11,2,5] [] [] t150722 = true := by
  dsimp only [t150722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181455_ok,t181456_ok,t181457_ok]
  decide +kernel
def t150721 : CertTree := (.branch false t181452 [(2,t181453),(8,t181454)])
theorem t150721_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,9,11,0,2,5] [] [] t150721 = true := by
  dsimp only [t150721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181452_ok,t181453_ok,t181454_ok]
  decide +kernel
def t150720 : CertTree := (.conflictDup 2 4 5 7)
theorem t150720_ok : checkTreeNode 12 85 12 [3,1,11,8,6,10,9,0,0,2,5] [] [] t150720 = true := by
  decide +kernel
def t150719 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150719_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,9,0,0,2,5] [11] [] t150719 = true := by
  decide +kernel
def t150718 : CertTree := (.conflictDup 3 6 7 10)
theorem t150718_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,0,10,11,2,5] [] [] t150718 = true := by
  decide +kernel
def t150717 : CertTree := (.branch false t181449 [(2,t181450),(8,t181451)])
theorem t150717_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,11,10,0,2,5] [] [] t150717 = true := by
  dsimp only [t150717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181449_ok,t181450_ok,t181451_ok]
  decide +kernel
def t150716 : CertTree := (.conflictDup 0 3 4 6)
theorem t150716_ok : checkTreeNode 12 85 12 [3,1,11,8,6,9,0,10,0,2,5] [] [] t150716 = true := by
  decide +kernel
def t150715 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150715_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,0,10,0,2,5] [11] [] t150715 = true := by
  decide +kernel
def t150714 : CertTree := (.branch false t181446 [(2,t181447),(7,t181448)])
theorem t150714_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,10,0,11,2,5] [] [] t150714 = true := by
  dsimp only [t150714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181446_ok,t181447_ok,t181448_ok]
  decide +kernel
def t150713 : CertTree := (.branch false t181443 [(2,t181444),(8,t181445)])
theorem t150713_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,10,11,0,2,5] [] [] t150713 = true := by
  dsimp only [t150713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181443_ok,t181444_ok,t181445_ok]
  decide +kernel
def t150712 : CertTree := (.conflictDup 2 4 5 7)
theorem t150712_ok : checkTreeNode 12 85 12 [3,1,11,8,6,9,10,0,0,2,5] [] [] t150712 = true := by
  decide +kernel
def t150711 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150711_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,10,0,0,2,5] [11] [] t150711 = true := by
  decide +kernel
def t146669 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t146669_ok : checkTreeNode 12 85 12 [1,6,0,0,10,9,8,4,11,3,2] [] [] t146669 = true := by
  decide +kernel
def t146668 : CertTree := (.conflictDup 3 5 5 8)
theorem t146668_ok : checkTreeNode 12 85 12 [1,6,0,11,10,9,8,4,0,3,2] [] [] t146668 = true := by
  decide +kernel
def t146667 : CertTree := (.conflictDup 1 3 5 7)
theorem t146667_ok : checkTreeNode 12 85 12 [1,6,11,0,10,9,8,4,0,3,2] [] [] t146667 = true := by
  decide +kernel
def t146666 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146666_ok : checkTreeNode 12 85 12 [1,6,0,0,10,9,8,4,0,3,2] [11] [] t146666 = true := by
  decide +kernel
def t146665 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t146665_ok : checkTreeNode 12 85 12 [1,6,0,10,0,9,8,4,11,3,2] [] [] t146665 = true := by
  decide +kernel
def t146664 : CertTree := (.conflictDup 3 5 5 8)
theorem t146664_ok : checkTreeNode 12 85 12 [1,6,0,10,11,9,8,4,0,3,2] [] [] t146664 = true := by
  decide +kernel
def t146663 : CertTree := (.conflictDup 2 4 5 8)
theorem t146663_ok : checkTreeNode 12 85 12 [1,6,11,10,0,9,8,4,0,3,2] [] [] t146663 = true := by
  decide +kernel
def t146662 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146662_ok : checkTreeNode 12 85 12 [1,6,0,10,0,9,8,4,0,3,2] [11] [] t146662 = true := by
  decide +kernel
def t146661 : CertTree := (.conflictDup 5 7 7 10)
theorem t146661_ok : checkTreeNode 12 85 12 [1,6,0,0,9,10,8,4,11,3,2] [] [] t146661 = true := by
  decide +kernel
def t146660 : CertTree := (.advance 6 8 t179186)
theorem t146660_ok : checkTreeNode 12 85 12 [1,6,0,11,9,10,8,4,0,3,2] [] [] t146660 = true := by
  dsimp only [t146660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179186_ok]
  decide +kernel
def t146659 : CertTree := (.conflictDup 0 3 5 7)
theorem t146659_ok : checkTreeNode 12 85 12 [1,6,11,0,9,10,8,4,0,3,2] [] [] t146659 = true := by
  decide +kernel
def t146658 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146658_ok : checkTreeNode 12 85 12 [1,6,0,0,9,10,8,4,0,3,2] [11] [] t146658 = true := by
  decide +kernel
def t146657 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t146657_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,8,4,11,3,2] [] [] t146657 = true := by
  decide +kernel
def t146656 : CertTree := (.conflictDup 3 5 5 7)
theorem t146656_ok : checkTreeNode 12 85 12 [1,6,0,10,9,11,8,4,0,3,2] [] [] t146656 = true := by
  decide +kernel
def t146655 : CertTree := (.advance 6 8 t179185)
theorem t146655_ok : checkTreeNode 12 85 12 [1,6,11,10,9,0,8,4,0,3,2] [] [] t146655 = true := by
  dsimp only [t146655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179185_ok]
  decide +kernel
def t146654 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146654_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,8,4,0,3,2] [11] [] t146654 = true := by
  decide +kernel
def t146653 : CertTree := (.conflictDup 1 3 8 11)
theorem t146653_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,8,4,11,3,2] [] [] t146653 = true := by
  decide +kernel
def t146652 : CertTree := (.advance 6 8 t179184)
theorem t146652_ok : checkTreeNode 12 85 12 [1,6,10,0,9,11,8,4,0,3,2] [] [] t146652 = true := by
  dsimp only [t146652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179184_ok]
  decide +kernel
def t146651 : CertTree := (.advance 6 8 t179183)
theorem t146651_ok : checkTreeNode 12 85 12 [1,6,10,11,9,0,8,4,0,3,2] [] [] t146651 = true := by
  dsimp only [t146651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179183_ok]
  decide +kernel
def t146650 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146650_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,8,4,0,3,2] [11] [] t146650 = true := by
  decide +kernel
def t146649 : CertTree := (.conflictDup 5 7 7 10)
theorem t146649_ok : checkTreeNode 12 85 12 [1,6,0,9,0,10,8,4,11,3,2] [] [] t146649 = true := by
  decide +kernel
def t146648 : CertTree := (.advance 6 8 t179182)
theorem t146648_ok : checkTreeNode 12 85 12 [1,6,0,9,11,10,8,4,0,3,2] [] [] t146648 = true := by
  dsimp only [t146648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179182_ok]
  decide +kernel
def t146647 : CertTree := (.conflictDup 0 3 5 7)
theorem t146647_ok : checkTreeNode 12 85 12 [1,6,11,9,0,10,8,4,0,3,2] [] [] t146647 = true := by
  decide +kernel
def t146646 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146646_ok : checkTreeNode 12 85 12 [1,6,0,9,0,10,8,4,0,3,2] [11] [] t146646 = true := by
  decide +kernel
def t146645 : CertTree := (.dual 10003 [(714,p 0x4c831431882c418820c2),(715,p 0x44731431882c418820c2)] [])
theorem t146645_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,8,4,11,3,2] [] [] t146645 = true := by
  decide +kernel
def t146644 : CertTree := (.conflictDup 3 5 5 7)
theorem t146644_ok : checkTreeNode 12 85 12 [1,6,0,9,10,11,8,4,0,3,2] [] [] t146644 = true := by
  decide +kernel
def t146643 : CertTree := (.advance 6 8 t179181)
theorem t146643_ok : checkTreeNode 12 85 12 [1,6,11,9,10,0,8,4,0,3,2] [] [] t146643 = true := by
  dsimp only [t146643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179181_ok]
  decide +kernel
def t146642 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146642_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,8,4,0,3,2] [11] [] t146642 = true := by
  decide +kernel
def t146641 : CertTree := (.conflictDup 1 3 8 11)
theorem t146641_ok : checkTreeNode 12 85 12 [1,6,10,9,0,0,8,4,11,3,2] [] [] t146641 = true := by
  decide +kernel
def t146640 : CertTree := (.conflictDup 2 4 5 7)
theorem t146640_ok : checkTreeNode 12 85 12 [1,6,10,9,0,11,8,4,0,3,2] [] [] t146640 = true := by
  decide +kernel
def t146639 : CertTree := (.advance 6 8 t179180)
theorem t146639_ok : checkTreeNode 12 85 12 [1,6,10,9,11,0,8,4,0,3,2] [] [] t146639 = true := by
  dsimp only [t146639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179180_ok]
  decide +kernel
def t146638 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146638_ok : checkTreeNode 12 85 12 [1,6,10,9,0,0,8,4,0,3,2] [11] [] t146638 = true := by
  decide +kernel
def t146637 : CertTree := (.conflictDup 0 3 8 11)
theorem t146637_ok : checkTreeNode 12 85 12 [1,6,9,0,0,10,8,4,11,3,2] [] [] t146637 = true := by
  decide +kernel
def t146636 : CertTree := (.advance 6 8 t179179)
theorem t146636_ok : checkTreeNode 12 85 12 [1,6,9,0,11,10,8,4,0,3,2] [] [] t146636 = true := by
  dsimp only [t146636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179179_ok]
  decide +kernel
def t146635 : CertTree := (.advance 6 8 t179178)
theorem t146635_ok : checkTreeNode 12 85 12 [1,6,9,11,0,10,8,4,0,3,2] [] [] t146635 = true := by
  dsimp only [t146635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179178_ok]
  decide +kernel
def t146634 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t146634_ok : checkTreeNode 12 85 12 [1,6,9,0,0,10,8,4,0,3,2] [11] [] t146634 = true := by
  decide +kernel
def t146633 : CertTree := (.conflictDup 0 3 8 11)
theorem t146633_ok : checkTreeNode 12 85 12 [1,6,9,0,10,0,8,4,11,3,2] [] [] t146633 = true := by
  decide +kernel
def t146632 : CertTree := (.advance 6 8 t179177)
theorem t146632_ok : checkTreeNode 12 85 12 [1,6,9,0,10,11,8,4,0,3,2] [] [] t146632 = true := by
  dsimp only [t146632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179177_ok]
  decide +kernel
def t146631 : CertTree := (.advance 6 8 t179176)
theorem t146631_ok : checkTreeNode 12 85 12 [1,6,9,11,10,0,8,4,0,3,2] [] [] t146631 = true := by
  dsimp only [t146631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179176_ok]
  decide +kernel
def t146630 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146630_ok : checkTreeNode 12 85 12 [1,6,9,0,10,0,8,4,0,3,2] [11] [] t146630 = true := by
  decide +kernel
def t146629 : CertTree := (.conflictDup 0 3 8 11)
theorem t146629_ok : checkTreeNode 12 85 12 [1,6,9,10,0,0,8,4,11,3,2] [] [] t146629 = true := by
  decide +kernel
def t146628 : CertTree := (.conflictDup 2 4 5 7)
theorem t146628_ok : checkTreeNode 12 85 12 [1,6,9,10,0,11,8,4,0,3,2] [] [] t146628 = true := by
  decide +kernel
def t146627 : CertTree := (.advance 6 8 t179175)
theorem t146627_ok : checkTreeNode 12 85 12 [1,6,9,10,11,0,8,4,0,3,2] [] [] t146627 = true := by
  dsimp only [t146627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179175_ok]
  decide +kernel
def t146626 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146626_ok : checkTreeNode 12 85 12 [1,6,9,10,0,0,8,4,0,3,2] [11] [] t146626 = true := by
  decide +kernel
def t111203 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t111203_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,0,9,10,2,5] [] [] t111203 = true := by
  decide +kernel
def t111202 : CertTree := (.branch false t150763 [(2,t150764),(3,t150765),(8,t150766)])
theorem t111202_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,10,9,0,2,5] [] [] t111202 = true := by
  dsimp only [t111202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150763_ok,t150764_ok,t150765_ok,t150766_ok]
  decide +kernel
def t111201 : CertTree := (.branch false t150759 [(2,t150760),(6,t150761),(8,t150762)])
theorem t111201_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,0,9,0,2,5] [] [] t111201 = true := by
  dsimp only [t111201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150759_ok,t150760_ok,t150761_ok,t150762_ok]
  decide +kernel
def t111200 : CertTree := (.conflictDup 0 3 4 6)
theorem t111200_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,0,9,0,2,5] [] [] t111200 = true := by
  decide +kernel
def t111199 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111199_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,0,9,0,2,5] [10] [] t111199 = true := by
  decide +kernel
def t111198 : CertTree := (.conflictDup 5 7 8 11)
theorem t111198_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,9,0,10,2,5] [] [] t111198 = true := by
  decide +kernel
def t111197 : CertTree := (.branch false t150755 [(2,t150756),(3,t150757),(8,t150758)])
theorem t111197_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,9,10,0,2,5] [] [] t111197 = true := by
  dsimp only [t111197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150755_ok,t150756_ok,t150757_ok,t150758_ok]
  decide +kernel
def t111196 : CertTree := (.branch false t150751 [(2,t150752),(7,t150753),(8,t150754)])
theorem t111196_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,9,0,0,2,5] [] [] t111196 = true := by
  dsimp only [t111196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150751_ok,t150752_ok,t150753_ok,t150754_ok]
  decide +kernel
def t111195 : CertTree := (.conflictDup 0 3 4 6)
theorem t111195_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,9,0,0,2,5] [] [] t111195 = true := by
  decide +kernel
def t111194 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111194_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,9,0,0,2,5] [10] [] t111194 = true := by
  decide +kernel
def t111193 : CertTree := (.dual 2 [(1,p 0x111ce70e18c4),(1,p 0x2239ce)] [])
theorem t111193_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,0,10,2,5] [] [] t111193 = true := by
  decide +kernel
def t111192 : CertTree := (.branch false t150747 [(2,t150748),(6,t150749),(8,t150750)])
theorem t111192_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,10,0,2,5] [] [] t111192 = true := by
  dsimp only [t111192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150747_ok,t150748_ok,t150749_ok,t150750_ok]
  decide +kernel
def t111191 : CertTree := (.branch false t150743 [(2,t150744),(7,t150745),(8,t150746)])
theorem t111191_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,10,0,0,2,5] [] [] t111191 = true := by
  dsimp only [t111191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150743_ok,t150744_ok,t150745_ok,t150746_ok]
  decide +kernel
def t111190 : CertTree := (.conflictDup 0 3 4 6)
theorem t111190_ok : checkTreeNode 12 85 11 [3,1,10,9,6,8,0,0,0,2,5] [] [] t111190 = true := by
  decide +kernel
def t111189 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111189_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,0,0,2,5] [10] [] t111189 = true := by
  decide +kernel
def t111188 : CertTree := (.branch false t150739 [(2,t150740),(5,t150741),(6,t150742)])
theorem t111188_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,0,9,10,2,5] [] [] t111188 = true := by
  dsimp only [t111188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150739_ok,t150740_ok,t150741_ok,t150742_ok]
  decide +kernel
def t111187 : CertTree := (.branch false t150735 [(2,t150736),(5,t150737),(8,t150738)])
theorem t111187_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,10,9,0,2,5] [] [] t111187 = true := by
  dsimp only [t111187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150735_ok,t150736_ok,t150737_ok,t150738_ok]
  decide +kernel
def t111186 : CertTree := (.branch false t150731 [(2,t150732),(6,t150733),(8,t150734)])
theorem t111186_ok : checkTreeNode 12 85 11 [3,1,0,8,6,10,0,9,0,2,5] [] [] t111186 = true := by
  dsimp only [t111186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150731_ok,t150732_ok,t150733_ok,t150734_ok]
  decide +kernel
def t111185 : CertTree := (.conflictDup 0 3 3 5)
theorem t111185_ok : checkTreeNode 12 85 11 [3,1,10,8,6,0,0,9,0,2,5] [] [] t111185 = true := by
  decide +kernel
def t111184 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111184_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,0,9,0,2,5] [10] [] t111184 = true := by
  decide +kernel
def t111183 : CertTree := (.branch false t150727 [(2,t150728),(5,t150729),(7,t150730)])
theorem t111183_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,9,0,10,2,5] [] [] t111183 = true := by
  dsimp only [t111183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150727_ok,t150728_ok,t150729_ok,t150730_ok]
  decide +kernel
def t111182 : CertTree := (.branch false t150723 [(2,t150724),(5,t150725),(8,t150726)])
theorem t111182_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,9,10,0,2,5] [] [] t111182 = true := by
  dsimp only [t111182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150723_ok,t150724_ok,t150725_ok,t150726_ok]
  decide +kernel
def t111181 : CertTree := (.branch false t150719 [(2,t150720),(7,t150721),(8,t150722)])
theorem t111181_ok : checkTreeNode 12 85 11 [3,1,0,8,6,10,9,0,0,2,5] [] [] t111181 = true := by
  dsimp only [t111181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150719_ok,t150720_ok,t150721_ok,t150722_ok]
  decide +kernel
def t111180 : CertTree := (.conflictDup 0 3 3 5)
theorem t111180_ok : checkTreeNode 12 85 11 [3,1,10,8,6,0,9,0,0,2,5] [] [] t111180 = true := by
  decide +kernel
def t111179 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111179_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,9,0,0,2,5] [10] [] t111179 = true := by
  decide +kernel
def t111178 : CertTree := (.dual 2 [(1,p 0x111ce70e18c4),(1,p 0x2239ce)] [])
theorem t111178_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,0,10,2,5] [] [] t111178 = true := by
  decide +kernel
def t111177 : CertTree := (.branch false t150715 [(2,t150716),(6,t150717),(8,t150718)])
theorem t111177_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,10,0,2,5] [] [] t111177 = true := by
  dsimp only [t111177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150715_ok,t150716_ok,t150717_ok,t150718_ok]
  decide +kernel
def t111176 : CertTree := (.branch false t150711 [(2,t150712),(7,t150713),(8,t150714)])
theorem t111176_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,10,0,0,2,5] [] [] t111176 = true := by
  dsimp only [t111176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150711_ok,t150712_ok,t150713_ok,t150714_ok]
  decide +kernel
def t111175 : CertTree := (.conflictDup 0 3 3 5)
theorem t111175_ok : checkTreeNode 12 85 11 [3,1,10,8,6,9,0,0,0,2,5] [] [] t111175 = true := by
  decide +kernel
def t111174 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111174_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,0,0,2,5] [10] [] t111174 = true := by
  decide +kernel
def t106808 : CertTree := (.conflictDup 5 7 7 10)
theorem t106808_ok : checkTreeNode 12 85 11 [1,6,0,0,0,9,8,4,10,3,2] [] [] t106808 = true := by
  decide +kernel
def t106807 : CertTree := (.branch false t146666 [(2,t146667),(3,t146668),(8,t146669)])
theorem t106807_ok : checkTreeNode 12 85 11 [1,6,0,0,10,9,8,4,0,3,2] [] [] t106807 = true := by
  dsimp only [t106807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146666_ok,t146667_ok,t146668_ok,t146669_ok]
  decide +kernel
def t106806 : CertTree := (.branch false t146662 [(2,t146663),(4,t146664),(8,t146665)])
theorem t106806_ok : checkTreeNode 12 85 11 [1,6,0,10,0,9,8,4,0,3,2] [] [] t106806 = true := by
  dsimp only [t106806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146662_ok,t146663_ok,t146664_ok,t146665_ok]
  decide +kernel
def t106805 : CertTree := (.conflictDup 0 3 5 7)
theorem t106805_ok : checkTreeNode 12 85 11 [1,6,10,0,0,9,8,4,0,3,2] [] [] t106805 = true := by
  decide +kernel
def t106804 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t106804_ok : checkTreeNode 12 85 11 [1,6,0,0,0,9,8,4,0,3,2] [10] [] t106804 = true := by
  decide +kernel
def t106803 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t106803_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,8,4,10,3,2] [] [] t106803 = true := by
  decide +kernel
def t106802 : CertTree := (.branch false t146658 [(2,t146659),(3,t146660),(8,t146661)])
theorem t106802_ok : checkTreeNode 12 85 11 [1,6,0,0,9,10,8,4,0,3,2] [] [] t106802 = true := by
  dsimp only [t106802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146658_ok,t146659_ok,t146660_ok,t146661_ok]
  decide +kernel
def t106801 : CertTree := (.branch false t146654 [(2,t146655),(5,t146656),(8,t146657)])
theorem t106801_ok : checkTreeNode 12 85 11 [1,6,0,10,9,0,8,4,0,3,2] [] [] t106801 = true := by
  dsimp only [t106801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146654_ok,t146655_ok,t146656_ok,t146657_ok]
  decide +kernel
def t106800 : CertTree := (.branch false t146650 [(3,t146651),(5,t146652),(8,t146653)])
theorem t106800_ok : checkTreeNode 12 85 11 [1,6,10,0,9,0,8,4,0,3,2] [] [] t106800 = true := by
  dsimp only [t106800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146650_ok,t146651_ok,t146652_ok,t146653_ok]
  decide +kernel
def t106799 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t106799_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,8,4,0,3,2] [10] [] t106799 = true := by
  decide +kernel
def t106798 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106798_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,8,4,10,3,2] [] [] t106798 = true := by
  decide +kernel
def t106797 : CertTree := (.branch false t146646 [(2,t146647),(4,t146648),(8,t146649)])
theorem t106797_ok : checkTreeNode 12 85 11 [1,6,0,9,0,10,8,4,0,3,2] [] [] t106797 = true := by
  dsimp only [t106797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146646_ok,t146647_ok,t146648_ok,t146649_ok]
  decide +kernel
def t106796 : CertTree := (.branch false t146642 [(2,t146643),(5,t146644),(8,t146645)])
theorem t106796_ok : checkTreeNode 12 85 11 [1,6,0,9,10,0,8,4,0,3,2] [] [] t106796 = true := by
  dsimp only [t106796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146642_ok,t146643_ok,t146644_ok,t146645_ok]
  decide +kernel
def t106795 : CertTree := (.branch false t146638 [(4,t146639),(5,t146640),(8,t146641)])
theorem t106795_ok : checkTreeNode 12 85 11 [1,6,10,9,0,0,8,4,0,3,2] [] [] t106795 = true := by
  dsimp only [t106795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146638_ok,t146639_ok,t146640_ok,t146641_ok]
  decide +kernel
def t106794 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106794_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,8,4,0,3,2] [10] [] t106794 = true := by
  decide +kernel
def t106793 : CertTree := (.conflictDup 1 3 8 11)
theorem t106793_ok : checkTreeNode 12 85 11 [1,6,9,0,0,0,8,4,10,3,2] [] [] t106793 = true := by
  decide +kernel
def t106792 : CertTree := (.branch false t146634 [(3,t146635),(4,t146636),(8,t146637)])
theorem t106792_ok : checkTreeNode 12 85 11 [1,6,9,0,0,10,8,4,0,3,2] [] [] t106792 = true := by
  dsimp only [t106792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146634_ok,t146635_ok,t146636_ok,t146637_ok]
  decide +kernel
def t106791 : CertTree := (.branch false t146630 [(3,t146631),(5,t146632),(8,t146633)])
theorem t106791_ok : checkTreeNode 12 85 11 [1,6,9,0,10,0,8,4,0,3,2] [] [] t106791 = true := by
  dsimp only [t106791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146630_ok,t146631_ok,t146632_ok,t146633_ok]
  decide +kernel
def t106790 : CertTree := (.branch false t146626 [(4,t146627),(5,t146628),(8,t146629)])
theorem t106790_ok : checkTreeNode 12 85 11 [1,6,9,10,0,0,8,4,0,3,2] [] [] t106790 = true := by
  dsimp only [t106790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146626_ok,t146627_ok,t146628_ok,t146629_ok]
  decide +kernel
def t106789 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t106789_ok : checkTreeNode 12 85 11 [1,6,9,0,0,0,8,4,0,3,2] [10] [] t106789 = true := by
  decide +kernel
def t73016 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t73016_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,0,9,2,5] [] [] t73016 = true := by
  decide +kernel
def t73015 : CertTree := (.branch false t111199 [(2,t111200),(3,t111201),(6,t111202),(8,t111203)])
theorem t73015_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,9,0,2,5] [] [] t73015 = true := by
  dsimp only [t73015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111199_ok,t111200_ok,t111201_ok,t111202_ok,t111203_ok]
  decide +kernel
def t73014 : CertTree := (.branch false t111194 [(2,t111195),(3,t111196),(7,t111197),(8,t111198)])
theorem t73014_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,9,0,0,2,5] [] [] t73014 = true := by
  dsimp only [t73014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111194_ok,t111195_ok,t111196_ok,t111197_ok,t111198_ok]
  decide +kernel
def t73013 : CertTree := (.branch false t111189 [(2,t111190),(6,t111191),(7,t111192),(8,t111193)])
theorem t73013_ok : checkTreeNode 12 85 10 [3,1,0,9,6,8,0,0,0,2,5] [] [] t73013 = true := by
  dsimp only [t73013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111189_ok,t111190_ok,t111191_ok,t111192_ok,t111193_ok]
  decide +kernel
def t73012 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t73012_ok : checkTreeNode 12 85 10 [3,1,9,0,6,8,0,0,0,2,5] [] [] t73012 = true := by
  decide +kernel
def t73011 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t73011_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,0,0,2,5] [9] [] t73011 = true := by
  decide +kernel
def t73010 : CertTree := (.dual 2 [(1,p 0x44f18c60e18c4),(1,p 0x89e318c)] [])
theorem t73010_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,0,9,2,5] [] [] t73010 = true := by
  decide +kernel
def t73009 : CertTree := (.branch false t111184 [(2,t111185),(5,t111186),(6,t111187),(8,t111188)])
theorem t73009_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,9,0,2,5] [] [] t73009 = true := by
  dsimp only [t73009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111184_ok,t111185_ok,t111186_ok,t111187_ok,t111188_ok]
  decide +kernel
def t73008 : CertTree := (.branch false t111179 [(2,t111180),(5,t111181),(7,t111182),(8,t111183)])
theorem t73008_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,9,0,0,2,5] [] [] t73008 = true := by
  dsimp only [t73008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111179_ok,t111180_ok,t111181_ok,t111182_ok,t111183_ok]
  decide +kernel
def t73007 : CertTree := (.branch false t111174 [(2,t111175),(6,t111176),(7,t111177),(8,t111178)])
theorem t73007_ok : checkTreeNode 12 85 10 [3,1,0,8,6,9,0,0,0,2,5] [] [] t73007 = true := by
  dsimp only [t73007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111174_ok,t111175_ok,t111176_ok,t111177_ok,t111178_ok]
  decide +kernel
def t73006 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t73006_ok : checkTreeNode 12 85 10 [3,1,9,8,6,0,0,0,0,2,5] [] [] t73006 = true := by
  decide +kernel
def t73005 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t73005_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,0,0,2,5] [9] [] t73005 = true := by
  decide +kernel
def t68756 : CertTree := (.conflictDup 6 8 8 10)
theorem t68756_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,8,4,9,3,2] [] [] t68756 = true := by
  decide +kernel
def t68755 : CertTree := (.branch false t106804 [(2,t106805),(3,t106806),(4,t106807),(8,t106808)])
theorem t68755_ok : checkTreeNode 12 85 10 [1,6,0,0,0,9,8,4,0,3,2] [] [] t68755 = true := by
  dsimp only [t68755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106804_ok,t106805_ok,t106806_ok,t106807_ok,t106808_ok]
  decide +kernel
def t68754 : CertTree := (.branch false t106799 [(2,t106800),(3,t106801),(5,t106802),(8,t106803)])
theorem t68754_ok : checkTreeNode 12 85 10 [1,6,0,0,9,0,8,4,0,3,2] [] [] t68754 = true := by
  dsimp only [t68754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106799_ok,t106800_ok,t106801_ok,t106802_ok,t106803_ok]
  decide +kernel
def t68753 : CertTree := (.branch false t106794 [(2,t106795),(4,t106796),(5,t106797),(8,t106798)])
theorem t68753_ok : checkTreeNode 12 85 10 [1,6,0,9,0,0,8,4,0,3,2] [] [] t68753 = true := by
  dsimp only [t68753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106794_ok,t106795_ok,t106796_ok,t106797_ok,t106798_ok]
  decide +kernel
def t68752 : CertTree := (.branch false t106789 [(3,t106790),(4,t106791),(5,t106792),(8,t106793)])
theorem t68752_ok : checkTreeNode 12 85 10 [1,6,9,0,0,0,8,4,0,3,2] [] [] t68752 = true := by
  dsimp only [t68752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106789_ok,t106790_ok,t106791_ok,t106792_ok,t106793_ok]
  decide +kernel
def t68751 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t68751_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,8,4,0,3,2] [9] [] t68751 = true := by
  decide +kernel
def t39449 : CertTree := (.branch false t73011 [(2,t73012),(3,t73013),(6,t73014),(7,t73015),(8,t73016)])
theorem t39449_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,0,0,0,2,5] [] [] t39449 = true := by
  dsimp only [t39449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73011_ok,t73012_ok,t73013_ok,t73014_ok,t73015_ok,t73016_ok]
  decide +kernel
def t39448 : CertTree := (.branch false t73005 [(2,t73006),(5,t73007),(6,t73008),(7,t73009),(8,t73010)])
theorem t39448_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,0,0,0,2,5] [] [] t39448 = true := by
  dsimp only [t39448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73005_ok,t73006_ok,t73007_ok,t73008_ok,t73009_ok,t73010_ok]
  decide +kernel
def t39447 : CertTree := (.dual 2 [(1,p 0x1544f3463142908),(1,p 0x4210)] [])
theorem t39447_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,0,0,0,2,5] [] [] t39447 = true := by
  decide +kernel
def t39446 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t39446_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,0,0,2,5] [8] [] t39446 = true := by
  decide +kernel
def t36856 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t36856_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,0,4,8,3,2] [] [] t36856 = true := by
  decide +kernel
def t36855 : CertTree := (.branch false t68751 [(2,t68752),(3,t68753),(4,t68754),(5,t68755),(8,t68756)])
theorem t36855_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,8,4,0,3,2] [] [] t36855 = true := by
  dsimp only [t36855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68751_ok,t68752_ok,t68753_ok,t68754_ok,t68755_ok,t68756_ok]
  decide +kernel
end Pure12L85
