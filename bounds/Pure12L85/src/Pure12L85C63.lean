import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188490 : CertTree := (.conflictDup 3 5 8 11)
theorem t188490_ok : checkTreeNode 12 85 14 [1,6,10,12,9,2,0,4,13,3,5] [] [] t188490 = true := by
  decide +kernel
def t188489 : CertTree := (.conflictDup 0 3 6 8)
theorem t188489_ok : checkTreeNode 12 85 14 [1,6,10,12,9,2,13,4,0,3,5] [] [] t188489 = true := by
  decide +kernel
def t188488 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188488_ok : checkTreeNode 12 85 14 [1,6,10,12,9,2,0,4,0,3,5] [13] [] t188488 = true := by
  decide +kernel
def t188487 : CertTree := (.conflictDup 5 8 8 10)
theorem t188487_ok : checkTreeNode 12 85 14 [1,6,11,9,0,2,10,4,13,3,5] [] [] t188487 = true := by
  decide +kernel
def t188486 : CertTree := (.dual 25 [(1,p 0x172d2816938b4984a4a),(1,p 0xb96940b49c5a4c)] [])
theorem t188486_ok : checkTreeNode 12 85 14 [1,6,11,9,13,2,10,4,0,3,5] [] [] t188486 = true := by
  decide +kernel
def t188485 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t188485_ok : checkTreeNode 12 85 14 [1,6,11,9,0,2,10,4,0,3,5] [13] [] t188485 = true := by
  decide +kernel
def t161553 : CertTree := (.conflictDup 3 5 7 10)
theorem t161553_ok : checkTreeNode 12 85 13 [1,6,0,10,9,2,0,4,12,3,5] [] [] t161553 = true := by
  decide +kernel
def t161552 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t161552_ok : checkTreeNode 12 85 13 [1,6,0,10,9,2,12,4,0,3,5] [] [] t161552 = true := by
  decide +kernel
def t161551 : CertTree := (.conflictDup 0 3 3 5)
theorem t161551_ok : checkTreeNode 12 85 13 [1,6,12,10,9,2,0,4,0,3,5] [] [] t161551 = true := by
  decide +kernel
def t161550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161550_ok : checkTreeNode 12 85 13 [1,6,0,10,9,2,0,4,0,3,5] [12] [] t161550 = true := by
  decide +kernel
def t161549 : CertTree := (.conflictDup 1 3 7 9)
theorem t161549_ok : checkTreeNode 12 85 13 [1,6,10,0,9,2,0,4,12,3,5] [] [] t161549 = true := by
  decide +kernel
def t161548 : CertTree := (.conflictDup 1 3 6 8)
theorem t161548_ok : checkTreeNode 12 85 13 [1,6,10,0,9,2,12,4,0,3,5] [] [] t161548 = true := by
  decide +kernel
def t161547 : CertTree := (.branch false t188488 [(6,t188489),(8,t188490)])
theorem t161547_ok : checkTreeNode 12 85 13 [1,6,10,12,9,2,0,4,0,3,5] [] [] t161547 = true := by
  dsimp only [t161547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188488_ok,t188489_ok,t188490_ok]
  decide +kernel
def t161546 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161546_ok : checkTreeNode 12 85 13 [1,6,10,0,9,2,0,4,0,3,5] [12] [] t161546 = true := by
  decide +kernel
def t161545 : CertTree := (.branch false t188485 [(4,t188486),(8,t188487)])
theorem t161545_ok : checkTreeNode 12 85 13 [1,6,11,9,0,2,10,4,0,3,5] [] [] t161545 = true := by
  dsimp only [t161545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188485_ok,t188486_ok,t188487_ok]
  decide +kernel
def t123383 : CertTree := (.branch false t161550 [(2,t161551),(6,t161552),(8,t161553)])
theorem t123383_ok : checkTreeNode 12 85 12 [1,6,0,10,9,2,0,4,0,3,5] [] [] t123383 = true := by
  dsimp only [t123383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161550_ok,t161551_ok,t161552_ok,t161553_ok]
  decide +kernel
def t123382 : CertTree := (.branch false t161546 [(3,t161547),(6,t161548),(8,t161549)])
theorem t123382_ok : checkTreeNode 12 85 12 [1,6,10,0,9,2,0,4,0,3,5] [] [] t123382 = true := by
  dsimp only [t123382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161546_ok,t161547_ok,t161548_ok,t161549_ok]
  decide +kernel
def t123381 : CertTree := (.conflictDup 6 8 8 10)
theorem t123381_ok : checkTreeNode 12 85 12 [1,6,0,9,0,2,10,4,11,3,5] [] [] t123381 = true := by
  decide +kernel
def t123380 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a34618830c2),(1429,p 0x94a418c6)] [])
theorem t123380_ok : checkTreeNode 12 85 12 [1,6,0,9,11,2,10,4,0,3,5] [] [] t123380 = true := by
  decide +kernel
def t123379 : CertTree := (.advance 5 7 t161545)
theorem t123379_ok : checkTreeNode 12 85 12 [1,6,11,9,0,2,10,4,0,3,5] [] [] t123379 = true := by
  dsimp only [t123379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161545_ok]
  decide +kernel
def t123378 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123378_ok : checkTreeNode 12 85 12 [1,6,0,9,0,2,10,4,0,3,5] [11] [] t123378 = true := by
  decide +kernel
def t123377 : CertTree := (.conflictDup 3 5 8 11)
theorem t123377_ok : checkTreeNode 12 85 12 [1,6,0,9,10,2,0,4,11,3,5] [] [] t123377 = true := by
  decide +kernel
def t123376 : CertTree := (.dual 10002 [(521,p 0xb96940b49c5a4c34618830c2),(208,p 0x2e5a5034418820c2),(417,p 0x2e5a5024418818c2)] [])
theorem t123376_ok : checkTreeNode 12 85 12 [1,6,0,9,10,2,11,4,0,3,5] [] [] t123376 = true := by
  decide +kernel
def t123375 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t123375_ok : checkTreeNode 12 85 12 [1,6,11,9,10,2,0,4,0,3,5] [] [] t123375 = true := by
  decide +kernel
def t123374 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123374_ok : checkTreeNode 12 85 12 [1,6,0,9,10,2,0,4,0,3,5] [11] [] t123374 = true := by
  decide +kernel
def t123373 : CertTree := (.conflictDup 2 4 8 11)
theorem t123373_ok : checkTreeNode 12 85 12 [1,6,10,9,0,2,0,4,11,3,5] [] [] t123373 = true := by
  decide +kernel
def t123372 : CertTree := (.conflictDup 0 3 5 8)
theorem t123372_ok : checkTreeNode 12 85 12 [1,6,10,9,0,2,11,4,0,3,5] [] [] t123372 = true := by
  decide +kernel
def t123371 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t123371_ok : checkTreeNode 12 85 12 [1,6,10,9,11,2,0,4,0,3,5] [] [] t123371 = true := by
  decide +kernel
def t123370 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123370_ok : checkTreeNode 12 85 12 [1,6,10,9,0,2,0,4,0,3,5] [11] [] t123370 = true := by
  decide +kernel
def t123369 : CertTree := (.conflictDup 1 3 7 9)
theorem t123369_ok : checkTreeNode 12 85 12 [1,6,9,0,10,2,0,4,11,3,5] [] [] t123369 = true := by
  decide +kernel
def t123368 : CertTree := (.conflictDup 1 3 6 8)
theorem t123368_ok : checkTreeNode 12 85 12 [1,6,9,0,10,2,11,4,0,3,5] [] [] t123368 = true := by
  decide +kernel
def t123367 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t123367_ok : checkTreeNode 12 85 12 [1,6,9,11,10,2,0,4,0,3,5] [] [] t123367 = true := by
  decide +kernel
def t123366 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123366_ok : checkTreeNode 12 85 12 [1,6,9,0,10,2,0,4,0,3,5] [11] [] t123366 = true := by
  decide +kernel
def t123365 : CertTree := (.conflictDup 2 4 8 11)
theorem t123365_ok : checkTreeNode 12 85 12 [1,6,9,10,0,2,0,4,11,3,5] [] [] t123365 = true := by
  decide +kernel
def t123364 : CertTree := (.conflictDup 1 3 6 8)
theorem t123364_ok : checkTreeNode 12 85 12 [1,6,9,10,0,2,11,4,0,3,5] [] [] t123364 = true := by
  decide +kernel
def t123363 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t123363_ok : checkTreeNode 12 85 12 [1,6,9,10,11,2,0,4,0,3,5] [] [] t123363 = true := by
  decide +kernel
def t123362 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123362_ok : checkTreeNode 12 85 12 [1,6,9,10,0,2,0,4,0,3,5] [11] [] t123362 = true := by
  decide +kernel
def t86393 : CertTree := (.conflictDup 6 8 8 10)
theorem t86393_ok : checkTreeNode 12 85 11 [1,6,0,0,0,2,9,4,10,3,5] [] [] t86393 = true := by
  decide +kernel
def t86392 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t86392_ok : checkTreeNode 12 85 11 [1,6,0,0,10,2,9,4,0,3,5] [] [] t86392 = true := by
  decide +kernel
def t86391 : CertTree := (.dual 10000 [(909,p 0x5cb4a05a4e292622414834418820c2),(455,p 0x629418c6),(2272,p 0x18c6)] [])
theorem t86391_ok : checkTreeNode 12 85 11 [1,6,0,10,0,2,9,4,0,3,5] [] [] t86391 = true := by
  decide +kernel
def t86390 : CertTree := (.dual 9998 [(714,p 0x5cb4a05a4e2d262288c41842082102),(1429,p 0x25291a2108),(1428,p 0x2108)] [])
theorem t86390_ok : checkTreeNode 12 85 11 [1,6,10,0,0,2,9,4,0,3,5] [] [] t86390 = true := by
  decide +kernel
def t86389 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t86389_ok : checkTreeNode 12 85 11 [1,6,0,0,0,2,9,4,0,3,5] [10] [] t86389 = true := by
  decide +kernel
def t86388 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t86388_ok : checkTreeNode 12 85 11 [1,6,0,0,9,2,0,4,10,3,5] [] [] t86388 = true := by
  decide +kernel
def t86387 : CertTree := (.dual 9998 [(714,p 0x2e5a502d2716931134418820c2),(1429,p 0x94a448e18c4),(1428,p 0x1218c6)] [])
theorem t86387_ok : checkTreeNode 12 85 11 [1,6,0,0,9,2,10,4,0,3,5] [] [] t86387 = true := by
  decide +kernel
def t86386 : CertTree := (.advance 4 6 t123383)
theorem t86386_ok : checkTreeNode 12 85 11 [1,6,0,10,9,2,0,4,0,3,5] [] [] t86386 = true := by
  dsimp only [t86386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123383_ok]
  decide +kernel
def t86385 : CertTree := (.advance 4 6 t123382)
theorem t86385_ok : checkTreeNode 12 85 11 [1,6,10,0,9,2,0,4,0,3,5] [] [] t86385 = true := by
  dsimp only [t86385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123382_ok]
  decide +kernel
def t86384 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86384_ok : checkTreeNode 12 85 11 [1,6,0,0,9,2,0,4,0,3,5] [10] [] t86384 = true := by
  decide +kernel
def t86383 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t86383_ok : checkTreeNode 12 85 11 [1,6,0,9,0,2,0,4,10,3,5] [] [] t86383 = true := by
  decide +kernel
def t86382 : CertTree := (.branch false t123378 [(2,t123379),(4,t123380),(8,t123381)])
theorem t86382_ok : checkTreeNode 12 85 11 [1,6,0,9,0,2,10,4,0,3,5] [] [] t86382 = true := by
  dsimp only [t86382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123378_ok,t123379_ok,t123380_ok,t123381_ok]
  decide +kernel
def t86381 : CertTree := (.branch false t123374 [(2,t123375),(6,t123376),(8,t123377)])
theorem t86381_ok : checkTreeNode 12 85 11 [1,6,0,9,10,2,0,4,0,3,5] [] [] t86381 = true := by
  dsimp only [t86381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123374_ok,t123375_ok,t123376_ok,t123377_ok]
  decide +kernel
def t86380 : CertTree := (.branch false t123370 [(4,t123371),(6,t123372),(8,t123373)])
theorem t86380_ok : checkTreeNode 12 85 11 [1,6,10,9,0,2,0,4,0,3,5] [] [] t86380 = true := by
  dsimp only [t86380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123370_ok,t123371_ok,t123372_ok,t123373_ok]
  decide +kernel
def t86379 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86379_ok : checkTreeNode 12 85 11 [1,6,0,9,0,2,0,4,0,3,5] [10] [] t86379 = true := by
  decide +kernel
def t86378 : CertTree := (.dual 5 [(1,p 0x890730f34420c2104)] [])
theorem t86378_ok : checkTreeNode 12 85 11 [1,6,9,0,0,2,0,4,10,3,5] [] [] t86378 = true := by
  decide +kernel
def t86377 : CertTree := (.conflictDup 0 3 5 8)
theorem t86377_ok : checkTreeNode 12 85 11 [1,6,9,0,0,2,10,4,0,3,5] [] [] t86377 = true := by
  decide +kernel
def t86376 : CertTree := (.branch false t123366 [(3,t123367),(6,t123368),(8,t123369)])
theorem t86376_ok : checkTreeNode 12 85 11 [1,6,9,0,10,2,0,4,0,3,5] [] [] t86376 = true := by
  dsimp only [t86376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123366_ok,t123367_ok,t123368_ok,t123369_ok]
  decide +kernel
def t86375 : CertTree := (.branch false t123362 [(4,t123363),(6,t123364),(8,t123365)])
theorem t86375_ok : checkTreeNode 12 85 11 [1,6,9,10,0,2,0,4,0,3,5] [] [] t86375 = true := by
  dsimp only [t86375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123362_ok,t123363_ok,t123364_ok,t123365_ok]
  decide +kernel
def t86374 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86374_ok : checkTreeNode 12 85 11 [1,6,9,0,0,2,0,4,0,3,5] [10] [] t86374 = true := by
  decide +kernel
def t50519 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t50519_ok : checkTreeNode 12 85 10 [1,6,0,0,0,2,0,4,9,3,5] [] [] t50519 = true := by
  decide +kernel
def t50518 : CertTree := (.branch false t86389 [(2,t86390),(3,t86391),(4,t86392),(8,t86393)])
theorem t50518_ok : checkTreeNode 12 85 10 [1,6,0,0,0,2,9,4,0,3,5] [] [] t50518 = true := by
  dsimp only [t50518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86389_ok,t86390_ok,t86391_ok,t86392_ok,t86393_ok]
  decide +kernel
def t50517 : CertTree := (.branch false t86384 [(2,t86385),(3,t86386),(6,t86387),(8,t86388)])
theorem t50517_ok : checkTreeNode 12 85 10 [1,6,0,0,9,2,0,4,0,3,5] [] [] t50517 = true := by
  dsimp only [t50517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86384_ok,t86385_ok,t86386_ok,t86387_ok,t86388_ok]
  decide +kernel
def t50516 : CertTree := (.branch false t86379 [(2,t86380),(4,t86381),(6,t86382),(8,t86383)])
theorem t50516_ok : checkTreeNode 12 85 10 [1,6,0,9,0,2,0,4,0,3,5] [] [] t50516 = true := by
  dsimp only [t50516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86379_ok,t86380_ok,t86381_ok,t86382_ok,t86383_ok]
  decide +kernel
def t50515 : CertTree := (.branch false t86374 [(3,t86375),(4,t86376),(6,t86377),(8,t86378)])
theorem t50515_ok : checkTreeNode 12 85 10 [1,6,9,0,0,2,0,4,0,3,5] [] [] t50515 = true := by
  dsimp only [t50515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86374_ok,t86375_ok,t86376_ok,t86377_ok,t86378_ok]
  decide +kernel
def t50514 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50514_ok : checkTreeNode 12 85 10 [1,6,0,0,0,2,0,4,0,3,5] [9] [] t50514 = true := by
  decide +kernel
def t26351 : CertTree := (.branch false t50514 [(2,t50515),(3,t50516),(4,t50517),(6,t50518),(8,t50519)])
theorem t26351_ok : checkTreeNode 12 85 9 [1,6,0,0,0,2,0,4,0,3,5] [] [] t26351 = true := by
  dsimp only [t26351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50514_ok,t50515_ok,t50516_ok,t50517_ok,t50518_ok,t50519_ok]
  decide +kernel
def t13072 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13072_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,4,7,3,5] [] [] t13072 = true := by
  decide +kernel
def t13071 : CertTree := (.dual 10000 [(625,p 0xb96940b49c5a4c4511c83122082),(833,p 0x16948d14840e1882),(625,p 0xb10840a1082),(834,p 0x10840a1082)] [])
theorem t13071_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,7,4,0,3,5] [] [] t13071 = true := by
  decide +kernel
def t13070 : CertTree := (.dual 16 [(1,p 0xb96941120e610728d1883122082),(2,p 0xb94941120e60e728d10830e1882),(1,p 0xa1082)] [])
theorem t13070_ok : checkTreeNode 12 85 8 [1,0,6,0,7,2,0,4,0,3,5] [] [] t13070 = true := by
  decide +kernel
def t13069 : CertTree := (.dual 10000 [(238,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082),(159,p 0x5494a0890730d18a4122082)] [])
theorem t13069_ok : checkTreeNode 12 85 8 [1,0,6,7,0,2,0,4,0,3,5] [] [] t13069 = true := by
  decide +kernel
def t13068 : CertTree := (.conflictDup 0 2 9 11)
theorem t13068_ok : checkTreeNode 12 85 8 [1,7,6,0,0,2,0,4,0,3,5] [] [] t13068 = true := by
  decide +kernel
def t13067 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13067_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,4,0,3,5] [7] [] t13067 = true := by
  decide +kernel
def t13066 : CertTree := (.advance 9 11 t26351)
theorem t13066_ok : checkTreeNode 12 85 8 [1,6,0,0,0,2,0,4,0,3,5] [] [] t13066 = true := by
  dsimp only [t13066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26351_ok]
  decide +kernel
def t5745 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t5745_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,4,6,3,5] [] [] t5745 = true := by
  decide +kernel
def t5744 : CertTree := (.conflictDup 5 7 9 11)
theorem t5744_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,4,0,3,5] [] [] t5744 = true := by
  decide +kernel
def t5743 : CertTree := (.conflictDup 4 6 9 11)
theorem t5743_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,4,0,3,5] [] [] t5743 = true := by
  decide +kernel
def t5742 : CertTree := (.dual 10005 [(182,p 0x172d282e59cc4c829079a3082),(182,p 0x172d282e59cc44829069a3082),(909,p 0x172d282241cc3c62904922082),(454,p 0xa1082)] [])
theorem t5742_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,4,0,3,5] [] [] t5742 = true := by
  decide +kernel
def t5741 : CertTree := (.branch false t13067 [(1,t13068),(3,t13069),(4,t13070),(6,t13071),(8,t13072)])
theorem t5741_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,4,0,3,5] [] [] t5741 = true := by
  dsimp only [t5741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13067_ok,t13068_ok,t13069_ok,t13070_ok,t13071_ok,t13072_ok]
  decide +kernel
def t5740 : CertTree := (.advance 0 2 t13066)
theorem t5740_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,4,0,3,5] [] [] t5740 = true := by
  dsimp only [t5740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13066_ok]
  decide +kernel
def t5739 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t5739_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,4,0,3,5] [6] [] t5739 = true := by
  decide +kernel
def t2119 : CertTree := (.branch false t5739 [(1,t5740),(2,t5741),(3,t5742),(4,t5743),(6,t5744),(8,t5745)])
theorem t2119_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,4,0,3,5] [] [] t2119 = true := by
  dsimp only [t2119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5739_ok,t5740_ok,t5741_ok,t5742_ok,t5743_ok,t5744_ok,t5745_ok]
  decide +kernel
def t2118 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05c939889e6962882),(1,p 0xb96b50b5a45ad04c839879a5922082),(2,p 0xb96b50b5a45ad044839879a4922082),(3,p 0x5cb5a85ad244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2118_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,4,5,3,0] [] [] t2118 = true := by
  decide +kernel
def t2117 : CertTree := (.dual 8 [(1,p 0xb96b5172d2812938949889a6922082),(2,p 0xb5ac1084)] [])
theorem t2117_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,5,4,0,3,0] [] [] t2117 = true := by
  decide +kernel
def t2116 : CertTree := (.dual 8 [(1,p 0xb96b5172d282649cc20e51a6922082),(2,p 0xb5ac1084)] [])
theorem t2116_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,0,4,0,3,0] [] [] t2116 = true := by
  decide +kernel
def t2115 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2115_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,0,4,0,3,0] [] [] t2115 = true := by
  decide +kernel
def t2114 : CertTree := (.dual 20 [(2,p 0xb96b5172d282241cc44d1883122082),(1,p 0xb96b51729282241cc34910830e1882),(1,p 0xb96b51525282241cc34910830e1882)] [])
theorem t2114_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,0,4,0,3,0] [] [] t2114 = true := by
  decide +kernel
def t2113 : CertTree := (.dual 10002 [(1667,p 0xb96b5172d282241cc44d24418820c2),(3333,p 0x5ad6)] [])
theorem t2113_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,0,4,0,3,0] [] [] t2113 = true := by
  decide +kernel
def t2112 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505c939889e6962882),(1,p 0x172d6a2e5a504c839879a5922082),(2,p 0x172d6a2e5a5044839879a4922082),(3,p 0x5cb5a85a5244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2112_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,4,0,3,0] [5] [] t2112 = true := by
  decide +kernel
def t609 : CertTree := (.dual 48 [(2,p 0x175d75c939889e6962882),(1,p 0x175d74c839879a5922082),(2,p 0x175d744839879a4922082),(3,p 0x175d144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t609_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,0,0,0,3] [4] [] t609 = true := by
  decide +kernel
def t607 : CertTree := (.dual 10004 [(455,p 0x172d6a16b49754a39879e6922082),(454,p 0x172d6a16b4953c739869a48e1882),(455,p 0x172d6a16b4953c739869648e1882),(151,p 0x172d6a16b4953c739869248a1082),(758,p 0x172d6a16b4933c739869248a1082),(151,p 0x172d6a16b4933c739869238a1082),(303,p 0x172d6a16b4913c739869238a1082),(152,p 0x172d6a16b4913c739859238a1082),(303,p 0x5cb5a85ad23c739859238a1082)] [])
theorem t607_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,0,4,3,0] [] [] t607 = true := by
  decide +kernel
def t606 : CertTree := (.branch false t2112 [(1,t2113),(2,t2114),(3,t2115),(4,t2116),(6,t2117),(8,t2118),(10,t2119)])
theorem t606_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,4,0,3,0] [] [] t606 = true := by
  dsimp only [t606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2112_ok,t2113_ok,t2114_ok,t2115_ok,t2116_ok,t2117_ok,t2118_ok,t2119_ok]
  decide +kernel
end Pure12L85
