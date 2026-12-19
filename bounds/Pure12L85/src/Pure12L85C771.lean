import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203632 : CertTree := (.conflictDup 4 6 6 8)
theorem t203632_ok : checkTreeNode 12 85 15 [1,7,0,4,9,11,14,6,10,2,3] [] [] t203632 = true := by
  decide +kernel
def t203631 : CertTree := (.conflictDup 1 3 7 11)
theorem t203631_ok : checkTreeNode 12 85 15 [1,7,14,4,9,11,0,6,10,2,3] [] [] t203631 = true := by
  decide +kernel
def t203630 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t203630_ok : checkTreeNode 12 85 15 [1,7,0,4,9,11,0,6,10,2,3] [14] [] t203630 = true := by
  decide +kernel
def t191206 : CertTree := (.conflictDup 5 7 8 11)
theorem t191206_ok : checkTreeNode 12 85 14 [1,9,0,4,8,7,11,6,13,2,3] [] [] t191206 = true := by
  decide +kernel
def t191205 : CertTree := (.conflictDup 2 4 6 8)
theorem t191205_ok : checkTreeNode 12 85 14 [1,9,13,4,8,7,11,6,0,2,3] [] [] t191205 = true := by
  decide +kernel
def t191204 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191204_ok : checkTreeNode 12 85 14 [1,9,0,4,8,7,11,6,0,2,3] [13] [] t191204 = true := by
  decide +kernel
def t191203 : CertTree := (.conflictDup 3 6 6 8)
theorem t191203_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,13,6,12,2,3] [] [] t191203 = true := by
  decide +kernel
def t191202 : CertTree := (.conflictDup 2 4 8 11)
theorem t191202_ok : checkTreeNode 12 85 14 [1,9,13,4,7,8,0,6,12,2,3] [] [] t191202 = true := by
  decide +kernel
def t191201 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t191201_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,0,6,12,2,3] [13] [] t191201 = true := by
  decide +kernel
def t191200 : CertTree := (.conflictDup 6 8 8 11)
theorem t191200_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,12,6,13,2,3] [] [] t191200 = true := by
  decide +kernel
def t191199 : CertTree := (.conflictDup 1 4 5 8)
theorem t191199_ok : checkTreeNode 12 85 14 [1,9,13,4,7,8,12,6,0,2,3] [] [] t191199 = true := by
  decide +kernel
def t191198 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191198_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,12,6,0,2,3] [13] [] t191198 = true := by
  decide +kernel
def t191197 : CertTree := (.conflictDup 5 7 7 11)
theorem t191197_ok : checkTreeNode 12 85 14 [1,8,0,4,7,13,10,6,12,2,3] [] [] t191197 = true := by
  decide +kernel
def t191196 : CertTree := (.conflictDup 2 4 8 11)
theorem t191196_ok : checkTreeNode 12 85 14 [1,8,13,4,7,0,10,6,12,2,3] [] [] t191196 = true := by
  decide +kernel
def t191195 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191195_ok : checkTreeNode 12 85 14 [1,8,0,4,7,0,10,6,12,2,3] [13] [] t191195 = true := by
  decide +kernel
def t191194 : CertTree := (.conflictDup 4 6 7 9)
theorem t191194_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,10,6,13,2,3] [] [] t191194 = true := by
  decide +kernel
def t191193 : CertTree := (.conflictDup 0 3 5 7)
theorem t191193_ok : checkTreeNode 12 85 14 [1,8,13,4,7,12,10,6,0,2,3] [] [] t191193 = true := by
  decide +kernel
def t191192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191192_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,10,6,0,2,3] [13] [] t191192 = true := by
  decide +kernel
def t191191 : CertTree := (.conflictDup 6 8 8 11)
theorem t191191_ok : checkTreeNode 12 85 14 [1,8,0,4,7,10,12,6,13,2,3] [] [] t191191 = true := by
  decide +kernel
def t191190 : CertTree := (.conflictDup 0 3 5 7)
theorem t191190_ok : checkTreeNode 12 85 14 [1,8,13,4,7,10,12,6,0,2,3] [] [] t191190 = true := by
  decide +kernel
def t191189 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191189_ok : checkTreeNode 12 85 14 [1,8,0,4,7,10,12,6,0,2,3] [13] [] t191189 = true := by
  decide +kernel
def t191188 : CertTree := (.branch false t203630 [(2,t203631),(6,t203632)])
theorem t191188_ok : checkTreeNode 12 85 14 [1,7,0,4,9,11,0,6,10,2,3] [] [] t191188 = true := by
  dsimp only [t191188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203630_ok,t203631_ok,t203632_ok]
  decide +kernel
def t166488 : CertTree := (.conflictDup 6 8 8 10)
theorem t166488_ok : checkTreeNode 12 85 13 [1,10,9,4,0,7,8,6,12,2,3] [] [] t166488 = true := by
  decide +kernel
def t166487 : CertTree := (.conflictDup 1 3 4 6)
theorem t166487_ok : checkTreeNode 12 85 13 [1,10,9,4,12,7,8,6,0,2,3] [] [] t166487 = true := by
  decide +kernel
def t166486 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166486_ok : checkTreeNode 12 85 13 [1,10,9,4,0,7,8,6,0,2,3] [12] [] t166486 = true := by
  decide +kernel
def t166485 : CertTree := (.branch false t191204 [(2,t191205),(8,t191206)])
theorem t166485_ok : checkTreeNode 12 85 13 [1,9,0,4,8,7,11,6,0,2,3] [] [] t166485 = true := by
  dsimp only [t166485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191204_ok,t191205_ok,t191206_ok]
  decide +kernel
def t166484 : CertTree := (.conflictDup 5 7 8 11)
theorem t166484_ok : checkTreeNode 12 85 13 [1,8,0,4,11,7,10,6,12,2,3] [] [] t166484 = true := by
  decide +kernel
def t166483 : CertTree := (.conflictDup 2 4 6 8)
theorem t166483_ok : checkTreeNode 12 85 13 [1,8,12,4,11,7,10,6,0,2,3] [] [] t166483 = true := by
  decide +kernel
def t166482 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166482_ok : checkTreeNode 12 85 13 [1,8,0,4,11,7,10,6,0,2,3] [12] [] t166482 = true := by
  decide +kernel
def t166481 : CertTree := (.conflictDup 4 6 8 11)
theorem t166481_ok : checkTreeNode 12 85 13 [1,8,11,4,10,7,0,6,12,2,3] [] [] t166481 = true := by
  decide +kernel
def t166480 : CertTree := (.conflictDup 2 5 5 8)
theorem t166480_ok : checkTreeNode 12 85 13 [1,8,11,4,10,7,12,6,0,2,3] [] [] t166480 = true := by
  decide +kernel
def t166479 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166479_ok : checkTreeNode 12 85 13 [1,8,11,4,10,7,0,6,0,2,3] [12] [] t166479 = true := by
  decide +kernel
def t166478 : CertTree := (.branch false t191201 [(2,t191202),(6,t191203)])
theorem t166478_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,0,6,12,2,3] [] [] t166478 = true := by
  dsimp only [t166478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191201_ok,t191202_ok,t191203_ok]
  decide +kernel
def t166477 : CertTree := (.branch false t191198 [(2,t191199),(8,t191200)])
theorem t166477_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,12,6,0,2,3] [] [] t166477 = true := by
  dsimp only [t166477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191198_ok,t191199_ok,t191200_ok]
  decide +kernel
def t166476 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t166476_ok : checkTreeNode 12 85 13 [1,9,12,4,7,8,0,6,0,2,3] [] [] t166476 = true := by
  decide +kernel
def t166475 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166475_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,0,6,0,2,3] [12] [] t166475 = true := by
  decide +kernel
def t166474 : CertTree := (.branch false t191195 [(2,t191196),(5,t191197)])
theorem t166474_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,10,6,12,2,3] [] [] t166474 = true := by
  dsimp only [t166474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191195_ok,t191196_ok,t191197_ok]
  decide +kernel
def t166473 : CertTree := (.branch false t191192 [(2,t191193),(8,t191194)])
theorem t166473_ok : checkTreeNode 12 85 13 [1,8,0,4,7,12,10,6,0,2,3] [] [] t166473 = true := by
  dsimp only [t166473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191192_ok,t191193_ok,t191194_ok]
  decide +kernel
def t166472 : CertTree := (.conflictDup 2 4 6 8)
theorem t166472_ok : checkTreeNode 12 85 13 [1,8,12,4,7,0,10,6,0,2,3] [] [] t166472 = true := by
  decide +kernel
def t166471 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166471_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,10,6,0,2,3] [12] [] t166471 = true := by
  decide +kernel
def t166470 : CertTree := (.conflictDup 4 6 8 11)
theorem t166470_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,0,6,12,2,3] [] [] t166470 = true := by
  decide +kernel
def t166469 : CertTree := (.branch false t191189 [(2,t191190),(8,t191191)])
theorem t166469_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,12,6,0,2,3] [] [] t166469 = true := by
  dsimp only [t166469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191189_ok,t191190_ok,t191191_ok]
  decide +kernel
def t166468 : CertTree := (.conflictDup 0 3 3 6)
theorem t166468_ok : checkTreeNode 12 85 13 [1,8,12,4,7,10,0,6,0,2,3] [] [] t166468 = true := by
  decide +kernel
def t166467 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166467_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,0,6,0,2,3] [12] [] t166467 = true := by
  decide +kernel
def t166466 : CertTree := (.conflictDup 0 3 8 11)
theorem t166466_ok : checkTreeNode 12 85 13 [1,9,7,4,0,0,8,6,12,2,3] [] [] t166466 = true := by
  decide +kernel
def t166465 : CertTree := (.conflictDup 1 4 5 7)
theorem t166465_ok : checkTreeNode 12 85 13 [1,9,7,4,0,12,8,6,0,2,3] [] [] t166465 = true := by
  decide +kernel
def t166464 : CertTree := (.conflictDup 1 3 3 5)
theorem t166464_ok : checkTreeNode 12 85 13 [1,9,7,4,12,0,8,6,0,2,3] [] [] t166464 = true := by
  decide +kernel
def t166463 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t166463_ok : checkTreeNode 12 85 13 [1,9,7,4,0,0,8,6,0,2,3] [12] [] t166463 = true := by
  decide +kernel
def t166462 : CertTree := (.conflictDup 4 6 7 11)
theorem t166462_ok : checkTreeNode 12 85 13 [1,7,0,4,10,12,9,6,11,2,3] [] [] t166462 = true := by
  decide +kernel
def t166461 : CertTree := (.conflictDup 2 4 8 11)
theorem t166461_ok : checkTreeNode 12 85 13 [1,7,12,4,10,0,9,6,11,2,3] [] [] t166461 = true := by
  decide +kernel
def t166460 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t166460_ok : checkTreeNode 12 85 13 [1,7,0,4,10,0,9,6,11,2,3] [12] [] t166460 = true := by
  decide +kernel
def t166459 : CertTree := (.conflictDup 3 5 8 10)
theorem t166459_ok : checkTreeNode 12 85 13 [1,7,0,4,10,11,9,6,12,2,3] [] [] t166459 = true := by
  decide +kernel
def t166458 : CertTree := (.conflictDup 2 5 5 8)
theorem t166458_ok : checkTreeNode 12 85 13 [1,7,12,4,10,11,9,6,0,2,3] [] [] t166458 = true := by
  decide +kernel
def t166457 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166457_ok : checkTreeNode 12 85 13 [1,7,0,4,10,11,9,6,0,2,3] [12] [] t166457 = true := by
  decide +kernel
def t166456 : CertTree := (.conflictDup 1 3 8 11)
theorem t166456_ok : checkTreeNode 12 85 13 [1,7,10,4,0,11,9,6,12,2,3] [] [] t166456 = true := by
  decide +kernel
def t166455 : CertTree := (.conflictDup 2 5 5 8)
theorem t166455_ok : checkTreeNode 12 85 13 [1,7,10,4,12,11,9,6,0,2,3] [] [] t166455 = true := by
  decide +kernel
def t166454 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166454_ok : checkTreeNode 12 85 13 [1,7,10,4,0,11,9,6,0,2,3] [12] [] t166454 = true := by
  decide +kernel
def t166453 : CertTree := (.conflictDup 4 6 7 10)
theorem t166453_ok : checkTreeNode 12 85 13 [1,7,0,4,11,9,10,6,12,2,3] [] [] t166453 = true := by
  decide +kernel
def t166452 : CertTree := (.conflictDup 2 4 6 8)
theorem t166452_ok : checkTreeNode 12 85 13 [1,7,12,4,11,9,10,6,0,2,3] [] [] t166452 = true := by
  decide +kernel
def t166451 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166451_ok : checkTreeNode 12 85 13 [1,7,0,4,11,9,10,6,0,2,3] [12] [] t166451 = true := by
  decide +kernel
def t166450 : CertTree := (.conflictDup 6 8 8 11)
theorem t166450_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,11,6,12,2,3] [] [] t166450 = true := by
  decide +kernel
def t166449 : CertTree := (.conflictDup 2 5 5 8)
theorem t166449_ok : checkTreeNode 12 85 13 [1,7,12,4,10,9,11,6,0,2,3] [] [] t166449 = true := by
  decide +kernel
def t166448 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166448_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,11,6,0,2,3] [12] [] t166448 = true := by
  decide +kernel
def t166447 : CertTree := (.conflictDup 1 3 8 11)
theorem t166447_ok : checkTreeNode 12 85 13 [1,7,10,4,11,9,0,6,12,2,3] [] [] t166447 = true := by
  decide +kernel
def t166446 : CertTree := (.conflictDup 0 3 6 8)
theorem t166446_ok : checkTreeNode 12 85 13 [1,7,10,4,11,9,12,6,0,2,3] [] [] t166446 = true := by
  decide +kernel
def t166445 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166445_ok : checkTreeNode 12 85 13 [1,7,10,4,11,9,0,6,0,2,3] [12] [] t166445 = true := by
  decide +kernel
def t166444 : CertTree := (.advance 3 5 t191188)
theorem t166444_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,0,6,10,2,3] [] [] t166444 = true := by
  dsimp only [t166444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191188_ok]
  decide +kernel
def t166443 : CertTree := (.conflictDup 4 6 7 10)
theorem t166443_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,10,6,12,2,3] [] [] t166443 = true := by
  decide +kernel
def t166442 : CertTree := (.conflictDup 2 4 6 8)
theorem t166442_ok : checkTreeNode 12 85 13 [1,7,12,4,9,11,10,6,0,2,3] [] [] t166442 = true := by
  decide +kernel
def t166441 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166441_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,10,6,0,2,3] [12] [] t166441 = true := by
  decide +kernel
def t166440 : CertTree := (.conflictDup 0 4 7 11)
theorem t166440_ok : checkTreeNode 12 85 13 [1,7,11,4,9,0,10,6,12,2,3] [] [] t166440 = true := by
  decide +kernel
def t166439 : CertTree := (.conflictDup 1 4 5 7)
theorem t166439_ok : checkTreeNode 12 85 13 [1,7,11,4,9,12,10,6,0,2,3] [] [] t166439 = true := by
  decide +kernel
def t166438 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166438_ok : checkTreeNode 12 85 13 [1,7,11,4,9,0,10,6,0,2,3] [12] [] t166438 = true := by
  decide +kernel
def t166437 : CertTree := (.conflictDup 6 8 8 11)
theorem t166437_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,11,6,12,2,3] [] [] t166437 = true := by
  decide +kernel
def t166436 : CertTree := (.conflictDup 1 3 4 6)
theorem t166436_ok : checkTreeNode 12 85 13 [1,7,12,4,9,10,11,6,0,2,3] [] [] t166436 = true := by
  decide +kernel
def t166435 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166435_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,11,6,0,2,3] [12] [] t166435 = true := by
  decide +kernel
def t130538 : CertTree := (.branch false t166486 [(4,t166487),(8,t166488)])
theorem t130538_ok : checkTreeNode 12 85 12 [1,10,9,4,0,7,8,6,0,2,3] [] [] t130538 = true := by
  dsimp only [t130538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166486_ok,t166487_ok,t166488_ok]
  decide +kernel
def t130537 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t130537_ok : checkTreeNode 12 85 12 [1,9,0,4,0,7,8,6,11,2,3] [] [] t130537 = true := by
  decide +kernel
def t130536 : CertTree := (.conflictDup 3 5 5 7)
theorem t130536_ok : checkTreeNode 12 85 12 [1,9,0,4,11,7,8,6,0,2,3] [] [] t130536 = true := by
  decide +kernel
def t130535 : CertTree := (.conflictDup 0 3 5 8)
theorem t130535_ok : checkTreeNode 12 85 12 [1,9,11,4,0,7,8,6,0,2,3] [] [] t130535 = true := by
  decide +kernel
def t130534 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130534_ok : checkTreeNode 12 85 12 [1,9,0,4,0,7,8,6,0,2,3] [11] [] t130534 = true := by
  decide +kernel
def t130533 : CertTree := (.conflictDup 3 6 7 10)
theorem t130533_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,0,6,11,2,3] [] [] t130533 = true := by
  decide +kernel
def t130532 : CertTree := (.advance 3 5 t166485)
theorem t130532_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,11,6,0,2,3] [] [] t130532 = true := by
  dsimp only [t130532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166485_ok]
  decide +kernel
def t130531 : CertTree := (.conflictDup 2 4 4 6)
theorem t130531_ok : checkTreeNode 12 85 12 [1,9,11,4,8,7,0,6,0,2,3] [] [] t130531 = true := by
  decide +kernel
def t130530 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130530_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,0,6,0,2,3] [11] [] t130530 = true := by
  decide +kernel
def t130529 : CertTree := (.conflictDup 0 4 7 11)
theorem t130529_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,0,6,11,2,3] [] [] t130529 = true := by
  decide +kernel
def t130528 : CertTree := (.conflictDup 1 3 6 8)
theorem t130528_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,11,6,0,2,3] [] [] t130528 = true := by
  decide +kernel
def t130527 : CertTree := (.conflictDup 0 3 4 6)
theorem t130527_ok : checkTreeNode 12 85 12 [1,9,8,4,11,7,0,6,0,2,3] [] [] t130527 = true := by
  decide +kernel
def t130526 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130526_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,0,6,0,2,3] [11] [] t130526 = true := by
  decide +kernel
def t130525 : CertTree := (.conflictDup 5 7 7 10)
theorem t130525_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,11,6,10,2,3] [] [] t130525 = true := by
  decide +kernel
def t130524 : CertTree := (.conflictDup 3 5 8 11)
theorem t130524_ok : checkTreeNode 12 85 12 [1,8,0,4,11,7,0,6,10,2,3] [] [] t130524 = true := by
  decide +kernel
def t130523 : CertTree := (.conflictDup 2 4 8 11)
theorem t130523_ok : checkTreeNode 12 85 12 [1,8,11,4,0,7,0,6,10,2,3] [] [] t130523 = true := by
  decide +kernel
def t130522 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130522_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,0,6,10,2,3] [11] [] t130522 = true := by
  decide +kernel
def t130521 : CertTree := (.conflictDup 6 8 8 11)
theorem t130521_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,10,6,11,2,3] [] [] t130521 = true := by
  decide +kernel
def t130520 : CertTree := (.branch false t166482 [(2,t166483),(8,t166484)])
theorem t130520_ok : checkTreeNode 12 85 12 [1,8,0,4,11,7,10,6,0,2,3] [] [] t130520 = true := by
  dsimp only [t130520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166482_ok,t166483_ok,t166484_ok]
  decide +kernel
def t130519 : CertTree := (.conflictDup 1 4 5 8)
theorem t130519_ok : checkTreeNode 12 85 12 [1,8,11,4,0,7,10,6,0,2,3] [] [] t130519 = true := by
  decide +kernel
def t130518 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130518_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,10,6,0,2,3] [11] [] t130518 = true := by
  decide +kernel
def t130517 : CertTree := (.conflictDup 4 6 7 9)
theorem t130517_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,0,6,11,2,3] [] [] t130517 = true := by
  decide +kernel
def t130516 : CertTree := (.conflictDup 4 6 6 8)
theorem t130516_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,11,6,0,2,3] [] [] t130516 = true := by
  decide +kernel
def t130515 : CertTree := (.branch false t166479 [(6,t166480),(8,t166481)])
theorem t130515_ok : checkTreeNode 12 85 12 [1,8,11,4,10,7,0,6,0,2,3] [] [] t130515 = true := by
  dsimp only [t130515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166479_ok,t166480_ok,t166481_ok]
  decide +kernel
def t130514 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130514_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,0,6,0,2,3] [11] [] t130514 = true := by
  decide +kernel
def t130513 : CertTree := (.conflictDup 1 4 7 11)
theorem t130513_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,0,6,11,2,3] [] [] t130513 = true := by
  decide +kernel
def t130512 : CertTree := (.conflictDup 1 3 5 7)
theorem t130512_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,11,6,0,2,3] [] [] t130512 = true := by
  decide +kernel
def t130511 : CertTree := (.conflictDup 1 3 4 6)
theorem t130511_ok : checkTreeNode 12 85 12 [1,8,10,4,11,7,0,6,0,2,3] [] [] t130511 = true := by
  decide +kernel
def t130510 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130510_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,0,6,0,2,3] [11] [] t130510 = true := by
  decide +kernel
def t130509 : CertTree := (.branch false t166475 [(2,t166476),(6,t166477),(8,t166478)])
theorem t130509_ok : checkTreeNode 12 85 12 [1,9,0,4,7,8,0,6,0,2,3] [] [] t130509 = true := by
  dsimp only [t130509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166475_ok,t166476_ok,t166477_ok,t166478_ok]
  decide +kernel
def t130508 : CertTree := (.branch false t166471 [(2,t166472),(5,t166473),(8,t166474)])
theorem t130508_ok : checkTreeNode 12 85 12 [1,8,0,4,7,0,10,6,0,2,3] [] [] t130508 = true := by
  dsimp only [t130508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166471_ok,t166472_ok,t166473_ok,t166474_ok]
  decide +kernel
def t130507 : CertTree := (.branch false t166467 [(2,t166468),(6,t166469),(8,t166470)])
theorem t130507_ok : checkTreeNode 12 85 12 [1,8,0,4,7,10,0,6,0,2,3] [] [] t130507 = true := by
  dsimp only [t130507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166467_ok,t166468_ok,t166469_ok,t166470_ok]
  decide +kernel
def t130506 : CertTree := (.branch false t166463 [(4,t166464),(5,t166465),(8,t166466)])
theorem t130506_ok : checkTreeNode 12 85 12 [1,9,7,4,0,0,8,6,0,2,3] [] [] t130506 = true := by
  dsimp only [t130506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166463_ok,t166464_ok,t166465_ok,t166466_ok]
  decide +kernel
def t130505 : CertTree := (.conflictDup 5 7 7 10)
theorem t130505_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,9,6,11,2,3] [] [] t130505 = true := by
  decide +kernel
def t130504 : CertTree := (.conflictDup 3 5 6 8)
theorem t130504_ok : checkTreeNode 12 85 12 [1,7,0,4,11,10,9,6,0,2,3] [] [] t130504 = true := by
  decide +kernel
def t130503 : CertTree := (.conflictDup 2 4 6 8)
theorem t130503_ok : checkTreeNode 12 85 12 [1,7,11,4,0,10,9,6,0,2,3] [] [] t130503 = true := by
  decide +kernel
def t130502 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130502_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,9,6,0,2,3] [11] [] t130502 = true := by
  decide +kernel
def t130501 : CertTree := (.branch false t166460 [(2,t166461),(5,t166462)])
theorem t130501_ok : checkTreeNode 12 85 12 [1,7,0,4,10,0,9,6,11,2,3] [] [] t130501 = true := by
  dsimp only [t130501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166460_ok,t166461_ok,t166462_ok]
  decide +kernel
def t130500 : CertTree := (.branch false t166457 [(2,t166458),(8,t166459)])
theorem t130500_ok : checkTreeNode 12 85 12 [1,7,0,4,10,11,9,6,0,2,3] [] [] t130500 = true := by
  dsimp only [t130500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166457_ok,t166458_ok,t166459_ok]
  decide +kernel
def t130499 : CertTree := (.conflictDup 2 4 6 8)
theorem t130499_ok : checkTreeNode 12 85 12 [1,7,11,4,10,0,9,6,0,2,3] [] [] t130499 = true := by
  decide +kernel
def t130498 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130498_ok : checkTreeNode 12 85 12 [1,7,0,4,10,0,9,6,0,2,3] [11] [] t130498 = true := by
  decide +kernel
def t130497 : CertTree := (.conflictDup 0 4 7 11)
theorem t130497_ok : checkTreeNode 12 85 12 [1,7,10,4,0,0,9,6,11,2,3] [] [] t130497 = true := by
  decide +kernel
def t130496 : CertTree := (.branch false t166454 [(4,t166455),(8,t166456)])
theorem t130496_ok : checkTreeNode 12 85 12 [1,7,10,4,0,11,9,6,0,2,3] [] [] t130496 = true := by
  dsimp only [t130496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166454_ok,t166455_ok,t166456_ok]
  decide +kernel
def t130495 : CertTree := (.conflictDup 3 5 6 8)
theorem t130495_ok : checkTreeNode 12 85 12 [1,7,10,4,11,0,9,6,0,2,3] [] [] t130495 = true := by
  decide +kernel
def t130494 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t130494_ok : checkTreeNode 12 85 12 [1,7,10,4,0,0,9,6,0,2,3] [11] [] t130494 = true := by
  decide +kernel
def t130493 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t130493_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,11,6,10,2,3] [] [] t130493 = true := by
  decide +kernel
def t130492 : CertTree := (.conflictDup 3 5 8 11)
theorem t130492_ok : checkTreeNode 12 85 12 [1,7,0,4,11,9,0,6,10,2,3] [] [] t130492 = true := by
  decide +kernel
def t130491 : CertTree := (.conflictDup 2 4 8 11)
theorem t130491_ok : checkTreeNode 12 85 12 [1,7,11,4,0,9,0,6,10,2,3] [] [] t130491 = true := by
  decide +kernel
def t130490 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130490_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,0,6,10,2,3] [11] [] t130490 = true := by
  decide +kernel
def t130489 : CertTree := (.conflictDup 6 8 8 11)
theorem t130489_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,10,6,11,2,3] [] [] t130489 = true := by
  decide +kernel
def t130488 : CertTree := (.branch false t166451 [(2,t166452),(8,t166453)])
theorem t130488_ok : checkTreeNode 12 85 12 [1,7,0,4,11,9,10,6,0,2,3] [] [] t130488 = true := by
  dsimp only [t130488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166451_ok,t166452_ok,t166453_ok]
  decide +kernel
def t130487 : CertTree := (.conflictDup 0 3 5 7)
theorem t130487_ok : checkTreeNode 12 85 12 [1,7,11,4,0,9,10,6,0,2,3] [] [] t130487 = true := by
  decide +kernel
def t130486 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130486_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,10,6,0,2,3] [11] [] t130486 = true := by
  decide +kernel
def t130485 : CertTree := (.conflictDup 4 6 7 10)
theorem t130485_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,0,6,11,2,3] [] [] t130485 = true := by
  decide +kernel
def t130484 : CertTree := (.branch false t166448 [(2,t166449),(8,t166450)])
theorem t130484_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,11,6,0,2,3] [] [] t130484 = true := by
  dsimp only [t130484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166448_ok,t166449_ok,t166450_ok]
  decide +kernel
def t130483 : CertTree := (.conflictDup 0 3 4 6)
theorem t130483_ok : checkTreeNode 12 85 12 [1,7,11,4,10,9,0,6,0,2,3] [] [] t130483 = true := by
  decide +kernel
def t130482 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130482_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,0,6,0,2,3] [11] [] t130482 = true := by
  decide +kernel
def t130481 : CertTree := (.conflictDup 0 4 7 11)
theorem t130481_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,0,6,11,2,3] [] [] t130481 = true := by
  decide +kernel
def t130480 : CertTree := (.conflictDup 1 3 6 8)
theorem t130480_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,11,6,0,2,3] [] [] t130480 = true := by
  decide +kernel
def t130479 : CertTree := (.branch false t166445 [(6,t166446),(8,t166447)])
theorem t130479_ok : checkTreeNode 12 85 12 [1,7,10,4,11,9,0,6,0,2,3] [] [] t130479 = true := by
  dsimp only [t130479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166445_ok,t166446_ok,t166447_ok]
  decide +kernel
def t130478 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130478_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,0,6,0,2,3] [11] [] t130478 = true := by
  decide +kernel
def t130477 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t130477_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,11,6,10,2,3] [] [] t130477 = true := by
  decide +kernel
def t130476 : CertTree := (.advance 8 10 t166444)
theorem t130476_ok : checkTreeNode 12 85 12 [1,7,0,4,9,11,0,6,10,2,3] [] [] t130476 = true := by
  dsimp only [t130476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166444_ok]
  decide +kernel
def t130475 : CertTree := (.conflictDup 2 4 8 11)
theorem t130475_ok : checkTreeNode 12 85 12 [1,7,11,4,9,0,0,6,10,2,3] [] [] t130475 = true := by
  decide +kernel
def t130474 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t130474_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,0,6,10,2,3] [11] [] t130474 = true := by
  decide +kernel
def t130473 : CertTree := (.conflictDup 6 8 8 11)
theorem t130473_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,10,6,11,2,3] [] [] t130473 = true := by
  decide +kernel
def t130472 : CertTree := (.branch false t166441 [(2,t166442),(8,t166443)])
theorem t130472_ok : checkTreeNode 12 85 12 [1,7,0,4,9,11,10,6,0,2,3] [] [] t130472 = true := by
  dsimp only [t130472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166441_ok,t166442_ok,t166443_ok]
  decide +kernel
def t130471 : CertTree := (.branch false t166438 [(5,t166439),(8,t166440)])
theorem t130471_ok : checkTreeNode 12 85 12 [1,7,11,4,9,0,10,6,0,2,3] [] [] t130471 = true := by
  dsimp only [t130471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166438_ok,t166439_ok,t166440_ok]
  decide +kernel
def t130470 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130470_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,10,6,0,2,3] [11] [] t130470 = true := by
  decide +kernel
def t130469 : CertTree := (.conflictDup 3 5 8 10)
theorem t130469_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,0,6,11,2,3] [] [] t130469 = true := by
  decide +kernel
def t130468 : CertTree := (.branch false t166435 [(2,t166436),(8,t166437)])
theorem t130468_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,11,6,0,2,3] [] [] t130468 = true := by
  dsimp only [t130468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166435_ok,t166436_ok,t166437_ok]
  decide +kernel
def t130467 : CertTree := (.conflictDup 0 3 4 6)
theorem t130467_ok : checkTreeNode 12 85 12 [1,7,11,4,9,10,0,6,0,2,3] [] [] t130467 = true := by
  decide +kernel
def t130466 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130466_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,0,6,0,2,3] [11] [] t130466 = true := by
  decide +kernel
def t130465 : CertTree := (.conflictDup 1 3 8 11)
theorem t130465_ok : checkTreeNode 12 85 12 [1,7,9,4,0,10,0,6,11,2,3] [] [] t130465 = true := by
  decide +kernel
def t130464 : CertTree := (.conflictDup 0 3 6 8)
theorem t130464_ok : checkTreeNode 12 85 12 [1,7,9,4,0,10,11,6,0,2,3] [] [] t130464 = true := by
  decide +kernel
def t130463 : CertTree := (.conflictDup 0 4 4 6)
theorem t130463_ok : checkTreeNode 12 85 12 [1,7,9,4,11,10,0,6,0,2,3] [] [] t130463 = true := by
  decide +kernel
def t130462 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130462_ok : checkTreeNode 12 85 12 [1,7,9,4,0,10,0,6,0,2,3] [11] [] t130462 = true := by
  decide +kernel
def t92763 : CertTree := (.conflictDup 5 7 8 11)
theorem t92763_ok : checkTreeNode 12 85 11 [1,0,9,4,0,7,8,6,10,2,3] [] [] t92763 = true := by
  decide +kernel
def t92762 : CertTree := (.conflictDup 3 5 6 8)
theorem t92762_ok : checkTreeNode 12 85 11 [1,0,9,4,10,7,8,6,0,2,3] [] [] t92762 = true := by
  decide +kernel
def t92761 : CertTree := (.advance 0 2 t130538)
theorem t92761_ok : checkTreeNode 12 85 11 [1,10,9,4,0,7,8,6,0,2,3] [] [] t92761 = true := by
  dsimp only [t92761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130538_ok]
  decide +kernel
def t92760 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92760_ok : checkTreeNode 12 85 11 [1,0,9,4,0,7,8,6,0,2,3] [10] [] t92760 = true := by
  decide +kernel
def t92759 : CertTree := (.branch false t130534 [(2,t130535),(4,t130536),(8,t130537)])
theorem t92759_ok : checkTreeNode 12 85 11 [1,9,0,4,0,7,8,6,0,2,3] [] [] t92759 = true := by
  dsimp only [t92759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130534_ok,t130535_ok,t130536_ok,t130537_ok]
  decide +kernel
def t92758 : CertTree := (.branch false t130530 [(2,t130531),(6,t130532),(8,t130533)])
theorem t92758_ok : checkTreeNode 12 85 11 [1,9,0,4,8,7,0,6,0,2,3] [] [] t92758 = true := by
  dsimp only [t92758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130530_ok,t130531_ok,t130532_ok,t130533_ok]
  decide +kernel
def t92757 : CertTree := (.conflictDup 6 8 8 11)
theorem t92757_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,9,6,10,2,3] [] [] t92757 = true := by
  decide +kernel
def t92756 : CertTree := (.conflictDup 2 5 5 8)
theorem t92756_ok : checkTreeNode 12 85 11 [1,0,8,4,10,7,9,6,0,2,3] [] [] t92756 = true := by
  decide +kernel
def t92755 : CertTree := (.conflictDup 1 4 5 8)
theorem t92755_ok : checkTreeNode 12 85 11 [1,10,8,4,0,7,9,6,0,2,3] [] [] t92755 = true := by
  decide +kernel
def t92754 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92754_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,9,6,0,2,3] [10] [] t92754 = true := by
  decide +kernel
def t92753 : CertTree := (.branch false t130526 [(4,t130527),(6,t130528),(8,t130529)])
theorem t92753_ok : checkTreeNode 12 85 11 [1,9,8,4,0,7,0,6,0,2,3] [] [] t92753 = true := by
  dsimp only [t92753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130526_ok,t130527_ok,t130528_ok,t130529_ok]
  decide +kernel
def t92752 : CertTree := (.branch false t130522 [(2,t130523),(4,t130524),(6,t130525)])
theorem t92752_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,0,6,10,2,3] [] [] t92752 = true := by
  dsimp only [t92752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130522_ok,t130523_ok,t130524_ok,t130525_ok]
  decide +kernel
def t92751 : CertTree := (.branch false t130518 [(2,t130519),(4,t130520),(8,t130521)])
theorem t92751_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,10,6,0,2,3] [] [] t92751 = true := by
  dsimp only [t92751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130518_ok,t130519_ok,t130520_ok,t130521_ok]
  decide +kernel
def t92750 : CertTree := (.branch false t130514 [(2,t130515),(6,t130516),(8,t130517)])
theorem t92750_ok : checkTreeNode 12 85 11 [1,8,0,4,10,7,0,6,0,2,3] [] [] t92750 = true := by
  dsimp only [t92750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130514_ok,t130515_ok,t130516_ok,t130517_ok]
  decide +kernel
def t92749 : CertTree := (.branch false t130510 [(4,t130511),(6,t130512),(8,t130513)])
theorem t92749_ok : checkTreeNode 12 85 11 [1,8,10,4,0,7,0,6,0,2,3] [] [] t92749 = true := by
  dsimp only [t92749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130510_ok,t130511_ok,t130512_ok,t130513_ok]
  decide +kernel
def t92748 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92748_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,0,6,0,2,3] [10] [] t92748 = true := by
  decide +kernel
def t92747 : CertTree := (.advance 3 5 t130509)
theorem t92747_ok : checkTreeNode 12 85 11 [1,9,0,4,7,8,0,6,0,2,3] [] [] t92747 = true := by
  dsimp only [t92747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130509_ok]
  decide +kernel
def t92746 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t92746_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,0,6,10,2,3] [] [] t92746 = true := by
  decide +kernel
def t92745 : CertTree := (.advance 3 5 t130508)
theorem t92745_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,10,6,0,2,3] [] [] t92745 = true := by
  dsimp only [t92745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130508_ok]
  decide +kernel
def t92744 : CertTree := (.advance 3 5 t130507)
theorem t92744_ok : checkTreeNode 12 85 11 [1,8,0,4,7,10,0,6,0,2,3] [] [] t92744 = true := by
  dsimp only [t92744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130507_ok]
  decide +kernel
def t92743 : CertTree := (.dual 9999 [(667,p 0x172d282a89062873103186),(666,p 0xb9694134473143188)] [])
theorem t92743_ok : checkTreeNode 12 85 11 [1,8,10,4,7,0,0,6,0,2,3] [] [] t92743 = true := by
  decide +kernel
def t92742 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92742_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,0,6,0,2,3] [10] [] t92742 = true := by
  decide +kernel
def t92741 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92741_ok : checkTreeNode 12 85 11 [1,0,7,4,0,9,8,6,10,2,3] [] [] t92741 = true := by
  decide +kernel
def t92740 : CertTree := (.conflictDup 3 5 6 8)
theorem t92740_ok : checkTreeNode 12 85 11 [1,0,7,4,10,9,8,6,0,2,3] [] [] t92740 = true := by
  decide +kernel
def t92739 : CertTree := (.conflictDup 1 3 5 7)
theorem t92739_ok : checkTreeNode 12 85 11 [1,10,7,4,0,9,8,6,0,2,3] [] [] t92739 = true := by
  decide +kernel
def t92738 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92738_ok : checkTreeNode 12 85 11 [1,0,7,4,0,9,8,6,0,2,3] [10] [] t92738 = true := by
  decide +kernel
def t92737 : CertTree := (.advance 2 4 t130506)
theorem t92737_ok : checkTreeNode 12 85 11 [1,9,7,4,0,0,8,6,0,2,3] [] [] t92737 = true := by
  dsimp only [t92737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130506_ok]
  decide +kernel
def t92736 : CertTree := (.conflictDup 6 8 8 11)
theorem t92736_ok : checkTreeNode 12 85 11 [1,0,7,4,0,8,9,6,10,2,3] [] [] t92736 = true := by
  decide +kernel
def t92735 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t92735_ok : checkTreeNode 12 85 11 [1,0,7,4,10,8,9,6,0,2,3] [] [] t92735 = true := by
  decide +kernel
def t92734 : CertTree := (.conflictDup 1 3 5 7)
theorem t92734_ok : checkTreeNode 12 85 11 [1,10,7,4,0,8,9,6,0,2,3] [] [] t92734 = true := by
  decide +kernel
def t92733 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92733_ok : checkTreeNode 12 85 11 [1,0,7,4,0,8,9,6,0,2,3] [10] [] t92733 = true := by
  decide +kernel
def t92732 : CertTree := (.conflictDup 6 8 8 11)
theorem t92732_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,9,6,10,2,3] [] [] t92732 = true := by
  decide +kernel
def t92731 : CertTree := (.branch false t130502 [(2,t130503),(4,t130504),(8,t130505)])
theorem t92731_ok : checkTreeNode 12 85 11 [1,7,0,4,0,10,9,6,0,2,3] [] [] t92731 = true := by
  dsimp only [t92731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130502_ok,t130503_ok,t130504_ok,t130505_ok]
  decide +kernel
def t92730 : CertTree := (.branch false t130498 [(2,t130499),(5,t130500),(8,t130501)])
theorem t92730_ok : checkTreeNode 12 85 11 [1,7,0,4,10,0,9,6,0,2,3] [] [] t92730 = true := by
  dsimp only [t92730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130498_ok,t130499_ok,t130500_ok,t130501_ok]
  decide +kernel
def t92729 : CertTree := (.branch false t130494 [(4,t130495),(5,t130496),(8,t130497)])
theorem t92729_ok : checkTreeNode 12 85 11 [1,7,10,4,0,0,9,6,0,2,3] [] [] t92729 = true := by
  dsimp only [t92729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130494_ok,t130495_ok,t130496_ok,t130497_ok]
  decide +kernel
def t92728 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t92728_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,9,6,0,2,3] [10] [] t92728 = true := by
  decide +kernel
def t92727 : CertTree := (.branch false t130490 [(2,t130491),(4,t130492),(6,t130493)])
theorem t92727_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,0,6,10,2,3] [] [] t92727 = true := by
  dsimp only [t92727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130490_ok,t130491_ok,t130492_ok,t130493_ok]
  decide +kernel
def t92726 : CertTree := (.branch false t130486 [(2,t130487),(4,t130488),(8,t130489)])
theorem t92726_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,10,6,0,2,3] [] [] t92726 = true := by
  dsimp only [t92726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130486_ok,t130487_ok,t130488_ok,t130489_ok]
  decide +kernel
def t92725 : CertTree := (.branch false t130482 [(2,t130483),(6,t130484),(8,t130485)])
theorem t92725_ok : checkTreeNode 12 85 11 [1,7,0,4,10,9,0,6,0,2,3] [] [] t92725 = true := by
  dsimp only [t92725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130482_ok,t130483_ok,t130484_ok,t130485_ok]
  decide +kernel
def t92724 : CertTree := (.branch false t130478 [(4,t130479),(6,t130480),(8,t130481)])
theorem t92724_ok : checkTreeNode 12 85 11 [1,7,10,4,0,9,0,6,0,2,3] [] [] t92724 = true := by
  dsimp only [t92724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130478_ok,t130479_ok,t130480_ok,t130481_ok]
  decide +kernel
def t92723 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92723_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,0,6,0,2,3] [10] [] t92723 = true := by
  decide +kernel
def t92722 : CertTree := (.branch false t130474 [(2,t130475),(5,t130476),(6,t130477)])
theorem t92722_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,0,6,10,2,3] [] [] t92722 = true := by
  dsimp only [t92722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130474_ok,t130475_ok,t130476_ok,t130477_ok]
  decide +kernel
def t92721 : CertTree := (.branch false t130470 [(2,t130471),(5,t130472),(8,t130473)])
theorem t92721_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,10,6,0,2,3] [] [] t92721 = true := by
  dsimp only [t92721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130470_ok,t130471_ok,t130472_ok,t130473_ok]
  decide +kernel
def t92720 : CertTree := (.branch false t130466 [(2,t130467),(6,t130468),(8,t130469)])
theorem t92720_ok : checkTreeNode 12 85 11 [1,7,0,4,9,10,0,6,0,2,3] [] [] t92720 = true := by
  dsimp only [t92720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130466_ok,t130467_ok,t130468_ok,t130469_ok]
  decide +kernel
def t92719 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t92719_ok : checkTreeNode 12 85 11 [1,7,10,4,9,0,0,6,0,2,3] [] [] t92719 = true := by
  decide +kernel
def t92718 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92718_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,0,6,0,2,3] [10] [] t92718 = true := by
  decide +kernel
def t92717 : CertTree := (.conflictDup 0 4 7 11)
theorem t92717_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,0,6,10,2,3] [] [] t92717 = true := by
  decide +kernel
def t92716 : CertTree := (.conflictDup 1 3 6 8)
theorem t92716_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,10,6,0,2,3] [] [] t92716 = true := by
  decide +kernel
def t92715 : CertTree := (.branch false t130462 [(4,t130463),(6,t130464),(8,t130465)])
theorem t92715_ok : checkTreeNode 12 85 11 [1,7,9,4,0,10,0,6,0,2,3] [] [] t92715 = true := by
  dsimp only [t92715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130462_ok,t130463_ok,t130464_ok,t130465_ok]
  decide +kernel
def t92714 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t92714_ok : checkTreeNode 12 85 11 [1,7,9,4,10,0,0,6,0,2,3] [] [] t92714 = true := by
  decide +kernel
def t92713 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t92713_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,0,6,0,2,3] [10] [] t92713 = true := by
  decide +kernel
def t56228 : CertTree := (.conflictDup 6 8 8 11)
theorem t56228_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,8,6,9,2,3] [] [] t56228 = true := by
  decide +kernel
def t56227 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56227_ok : checkTreeNode 12 85 10 [1,0,0,4,9,7,8,6,0,2,3] [] [] t56227 = true := by
  decide +kernel
def t56226 : CertTree := (.branch false t92760 [(1,t92761),(4,t92762),(8,t92763)])
theorem t56226_ok : checkTreeNode 12 85 10 [1,0,9,4,0,7,8,6,0,2,3] [] [] t56226 = true := by
  dsimp only [t56226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92760_ok,t92761_ok,t92762_ok,t92763_ok]
  decide +kernel
def t56225 : CertTree := (.advance 0 2 t92759)
theorem t56225_ok : checkTreeNode 12 85 10 [1,9,0,4,0,7,8,6,0,2,3] [] [] t56225 = true := by
  dsimp only [t56225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92759_ok]
  decide +kernel
def t56224 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56224_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,8,6,0,2,3] [9] [] t56224 = true := by
  decide +kernel
def t56223 : CertTree := (.conflictDup 4 6 7 9)
theorem t56223_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,0,6,9,2,3] [] [] t56223 = true := by
  decide +kernel
def t56222 : CertTree := (.conflictDup 4 6 6 8)
theorem t56222_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,9,6,0,2,3] [] [] t56222 = true := by
  decide +kernel
def t56221 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56221_ok : checkTreeNode 12 85 10 [1,0,9,4,8,7,0,6,0,2,3] [] [] t56221 = true := by
  decide +kernel
def t56220 : CertTree := (.advance 0 2 t92758)
theorem t56220_ok : checkTreeNode 12 85 10 [1,9,0,4,8,7,0,6,0,2,3] [] [] t56220 = true := by
  dsimp only [t56220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92758_ok]
  decide +kernel
def t56219 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56219_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,0,6,0,2,3] [9] [] t56219 = true := by
  decide +kernel
def t56218 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t56218_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,0,6,9,2,3] [] [] t56218 = true := by
  decide +kernel
def t56217 : CertTree := (.branch false t92754 [(1,t92755),(4,t92756),(8,t92757)])
theorem t56217_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,9,6,0,2,3] [] [] t56217 = true := by
  dsimp only [t56217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92754_ok,t92755_ok,t92756_ok,t92757_ok]
  decide +kernel
def t56216 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56216_ok : checkTreeNode 12 85 10 [1,0,8,4,9,7,0,6,0,2,3] [] [] t56216 = true := by
  decide +kernel
def t56215 : CertTree := (.advance 0 2 t92753)
theorem t56215_ok : checkTreeNode 12 85 10 [1,9,8,4,0,7,0,6,0,2,3] [] [] t56215 = true := by
  dsimp only [t56215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92753_ok]
  decide +kernel
def t56214 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56214_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,0,6,0,2,3] [9] [] t56214 = true := by
  decide +kernel
def t56213 : CertTree := (.branch false t92748 [(2,t92749),(4,t92750),(6,t92751),(8,t92752)])
theorem t56213_ok : checkTreeNode 12 85 10 [1,8,0,4,0,7,0,6,0,2,3] [] [] t56213 = true := by
  dsimp only [t56213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92748_ok,t92749_ok,t92750_ok,t92751_ok,t92752_ok]
  decide +kernel
def t56212 : CertTree := (.conflictDup 3 5 8 10)
theorem t56212_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,0,6,9,2,3] [] [] t56212 = true := by
  decide +kernel
def t56211 : CertTree := (.conflictDup 4 6 6 8)
theorem t56211_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,9,6,0,2,3] [] [] t56211 = true := by
  decide +kernel
def t56210 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56210_ok : checkTreeNode 12 85 10 [1,0,9,4,7,8,0,6,0,2,3] [] [] t56210 = true := by
  decide +kernel
def t56209 : CertTree := (.advance 0 2 t92747)
theorem t56209_ok : checkTreeNode 12 85 10 [1,9,0,4,7,8,0,6,0,2,3] [] [] t56209 = true := by
  dsimp only [t56209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92747_ok]
  decide +kernel
def t56208 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56208_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,0,6,0,2,3] [9] [] t56208 = true := by
  decide +kernel
def t56207 : CertTree := (.branch false t92742 [(2,t92743),(5,t92744),(6,t92745),(8,t92746)])
theorem t56207_ok : checkTreeNode 12 85 10 [1,8,0,4,7,0,0,6,0,2,3] [] [] t56207 = true := by
  dsimp only [t56207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92742_ok,t92743_ok,t92744_ok,t92745_ok,t92746_ok]
  decide +kernel
def t56206 : CertTree := (.conflictDup 6 8 8 11)
theorem t56206_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,8,6,9,2,3] [] [] t56206 = true := by
  decide +kernel
def t56205 : CertTree := (.branch false t92738 [(1,t92739),(4,t92740),(8,t92741)])
theorem t56205_ok : checkTreeNode 12 85 10 [1,0,7,4,0,9,8,6,0,2,3] [] [] t56205 = true := by
  dsimp only [t56205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92738_ok,t92739_ok,t92740_ok,t92741_ok]
  decide +kernel
def t56204 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56204_ok : checkTreeNode 12 85 10 [1,0,7,4,9,0,8,6,0,2,3] [] [] t56204 = true := by
  decide +kernel
def t56203 : CertTree := (.advance 0 2 t92737)
theorem t56203_ok : checkTreeNode 12 85 10 [1,9,7,4,0,0,8,6,0,2,3] [] [] t56203 = true := by
  dsimp only [t56203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92737_ok]
  decide +kernel
def t56202 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56202_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,8,6,0,2,3] [9] [] t56202 = true := by
  decide +kernel
def t56201 : CertTree := (.conflictDup 2 4 8 10)
theorem t56201_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,0,6,9,2,3] [] [] t56201 = true := by
  decide +kernel
def t56200 : CertTree := (.branch false t92733 [(1,t92734),(4,t92735),(8,t92736)])
theorem t56200_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,9,6,0,2,3] [] [] t56200 = true := by
  dsimp only [t56200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92733_ok,t92734_ok,t92735_ok,t92736_ok]
  decide +kernel
def t56199 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56199_ok : checkTreeNode 12 85 10 [1,0,7,4,9,8,0,6,0,2,3] [] [] t56199 = true := by
  decide +kernel
def t56198 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t56198_ok : checkTreeNode 12 85 10 [1,9,7,4,0,8,0,6,0,2,3] [] [] t56198 = true := by
  decide +kernel
def t56197 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56197_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,0,6,0,2,3] [9] [] t56197 = true := by
  decide +kernel
def t56196 : CertTree := (.dual 2 [(1,p 0x44d2c529020c6)] [])
theorem t56196_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,0,6,9,2,3] [] [] t56196 = true := by
  decide +kernel
def t56195 : CertTree := (.branch false t92728 [(2,t92729),(4,t92730),(5,t92731),(8,t92732)])
theorem t56195_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,9,6,0,2,3] [] [] t56195 = true := by
  dsimp only [t56195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92728_ok,t92729_ok,t92730_ok,t92731_ok,t92732_ok]
  decide +kernel
def t56194 : CertTree := (.branch false t92723 [(2,t92724),(4,t92725),(6,t92726),(8,t92727)])
theorem t56194_ok : checkTreeNode 12 85 10 [1,7,0,4,0,9,0,6,0,2,3] [] [] t56194 = true := by
  dsimp only [t56194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92723_ok,t92724_ok,t92725_ok,t92726_ok,t92727_ok]
  decide +kernel
def t56193 : CertTree := (.branch false t92718 [(2,t92719),(5,t92720),(6,t92721),(8,t92722)])
theorem t56193_ok : checkTreeNode 12 85 10 [1,7,0,4,9,0,0,6,0,2,3] [] [] t56193 = true := by
  dsimp only [t56193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92718_ok,t92719_ok,t92720_ok,t92721_ok,t92722_ok]
  decide +kernel
def t56192 : CertTree := (.branch false t92713 [(4,t92714),(5,t92715),(6,t92716),(8,t92717)])
theorem t56192_ok : checkTreeNode 12 85 10 [1,7,9,4,0,0,0,6,0,2,3] [] [] t56192 = true := by
  dsimp only [t56192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92713_ok,t92714_ok,t92715_ok,t92716_ok,t92717_ok]
  decide +kernel
def t56191 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t56191_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,0,6,0,2,3] [9] [] t56191 = true := by
  decide +kernel
def t30084 : CertTree := (.dual 10000 [(417,p 0x2a41cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t30084_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,0,6,8,2,3] [] [] t30084 = true := by
  decide +kernel
def t30083 : CertTree := (.branch false t56224 [(1,t56225),(2,t56226),(4,t56227),(8,t56228)])
theorem t30083_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,8,6,0,2,3] [] [] t30083 = true := by
  dsimp only [t30083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56224_ok,t56225_ok,t56226_ok,t56227_ok,t56228_ok]
  decide +kernel
def t30082 : CertTree := (.branch false t56219 [(1,t56220),(2,t56221),(6,t56222),(8,t56223)])
theorem t30082_ok : checkTreeNode 12 85 9 [1,0,0,4,8,7,0,6,0,2,3] [] [] t30082 = true := by
  dsimp only [t30082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56219_ok,t56220_ok,t56221_ok,t56222_ok,t56223_ok]
  decide +kernel
def t30081 : CertTree := (.branch false t56214 [(1,t56215),(4,t56216),(6,t56217),(8,t56218)])
theorem t30081_ok : checkTreeNode 12 85 9 [1,0,8,4,0,7,0,6,0,2,3] [] [] t30081 = true := by
  dsimp only [t30081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56214_ok,t56215_ok,t56216_ok,t56217_ok,t56218_ok]
  decide +kernel
def t30080 : CertTree := (.advance 0 2 t56213)
theorem t30080_ok : checkTreeNode 12 85 9 [1,8,0,4,0,7,0,6,0,2,3] [] [] t30080 = true := by
  dsimp only [t30080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56213_ok]
  decide +kernel
def t30079 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t30079_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,0,6,0,2,3] [8] [] t30079 = true := by
  decide +kernel
def t30078 : CertTree := (.dual 10001 [(234,p 0x2eb8e62873106922082),(351,p 0x2a78e62863105922082),(351,p 0x2678e628631058e1882),(204,p 0x2678e628631048e1882),(410,p 0xf3c631448e1882),(146,p 0xf3c631448a1082),(29,p 0xf3c631438a1082),(1140,p 0x3c631838a1082)] [])
theorem t30078_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,0,6,8,2,3] [] [] t30078 = true := by
  decide +kernel
def t30077 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30077_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,8,6,0,2,3] [] [] t30077 = true := by
  decide +kernel
def t30076 : CertTree := (.branch false t56208 [(1,t56209),(2,t56210),(6,t56211),(8,t56212)])
theorem t30076_ok : checkTreeNode 12 85 9 [1,0,0,4,7,8,0,6,0,2,3] [] [] t30076 = true := by
  dsimp only [t30076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56208_ok,t56209_ok,t56210_ok,t56211_ok,t56212_ok]
  decide +kernel
def t30075 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t30075_ok : checkTreeNode 12 85 9 [1,0,8,4,7,0,0,6,0,2,3] [] [] t30075 = true := by
  decide +kernel
def t30074 : CertTree := (.advance 0 2 t56207)
theorem t30074_ok : checkTreeNode 12 85 9 [1,8,0,4,7,0,0,6,0,2,3] [] [] t30074 = true := by
  dsimp only [t30074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56207_ok]
  decide +kernel
def t30073 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t30073_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,0,6,0,2,3] [8] [] t30073 = true := by
  decide +kernel
def t30072 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t30072_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,0,6,8,2,3] [] [] t30072 = true := by
  decide +kernel
def t30071 : CertTree := (.branch false t56202 [(1,t56203),(4,t56204),(5,t56205),(8,t56206)])
theorem t30071_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,8,6,0,2,3] [] [] t30071 = true := by
  dsimp only [t30071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56202_ok,t56203_ok,t56204_ok,t56205_ok,t56206_ok]
  decide +kernel
def t30070 : CertTree := (.branch false t56197 [(1,t56198),(4,t56199),(6,t56200),(8,t56201)])
theorem t30070_ok : checkTreeNode 12 85 9 [1,0,7,4,0,8,0,6,0,2,3] [] [] t30070 = true := by
  dsimp only [t30070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56197_ok,t56198_ok,t56199_ok,t56200_ok,t56201_ok]
  decide +kernel
def t30069 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t30069_ok : checkTreeNode 12 85 9 [1,0,7,4,8,0,0,6,0,2,3] [] [] t30069 = true := by
  decide +kernel
def t30068 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t30068_ok : checkTreeNode 12 85 9 [1,8,7,4,0,0,0,6,0,2,3] [] [] t30068 = true := by
  decide +kernel
def t30067 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t30067_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,0,6,0,2,3] [8] [] t30067 = true := by
  decide +kernel
def t30066 : CertTree := (.branch false t56191 [(2,t56192),(4,t56193),(5,t56194),(6,t56195),(8,t56196)])
theorem t30066_ok : checkTreeNode 12 85 9 [1,7,0,4,0,0,0,6,0,2,3] [] [] t30066 = true := by
  dsimp only [t30066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56191_ok,t56192_ok,t56193_ok,t56194_ok,t56195_ok,t56196_ok]
  decide +kernel
def t15239 : CertTree := (.branch false t30079 [(1,t30080),(2,t30081),(4,t30082),(6,t30083),(8,t30084)])
theorem t15239_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,0,6,0,2,3] [] [] t15239 = true := by
  dsimp only [t15239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30079_ok,t30080_ok,t30081_ok,t30082_ok,t30083_ok,t30084_ok]
  decide +kernel
def t15238 : CertTree := (.branch false t30073 [(1,t30074),(2,t30075),(5,t30076),(6,t30077),(8,t30078)])
theorem t15238_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,0,6,0,2,3] [] [] t15238 = true := by
  dsimp only [t15238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30073_ok,t30074_ok,t30075_ok,t30076_ok,t30077_ok,t30078_ok]
  decide +kernel
def t15237 : CertTree := (.branch false t30067 [(1,t30068),(4,t30069),(5,t30070),(6,t30071),(8,t30072)])
theorem t15237_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,0,6,0,2,3] [] [] t15237 = true := by
  dsimp only [t15237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30067_ok,t30068_ok,t30069_ok,t30070_ok,t30071_ok,t30072_ok]
  decide +kernel
def t15236 : CertTree := (.advance 0 2 t30066)
theorem t15236_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,0,6,0,2,3] [] [] t15236 = true := by
  dsimp only [t15236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30066_ok]
  decide +kernel
end Pure12L85
