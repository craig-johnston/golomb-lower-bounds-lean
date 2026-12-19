import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208548 : CertTree := (.conflictDup 3 6 7 11)
theorem t208548_ok : checkTreeNode 12 85 16 [1,4,13,11,8,12,2,15,7,3,6] [] [] t208548 = true := by
  decide +kernel
def t208547 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208547_ok : checkTreeNode 12 85 16 [1,4,13,11,8,12,2,0,7,3,6] [15] [] t208547 = true := by
  decide +kernel
def t208546 : CertTree := (.conflictDup 3 6 7 11)
theorem t208546_ok : checkTreeNode 12 85 16 [1,4,14,8,12,11,2,15,7,3,6] [] [] t208546 = true := by
  decide +kernel
def t208545 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208545_ok : checkTreeNode 12 85 16 [1,4,14,8,12,11,2,0,7,3,6] [15] [] t208545 = true := by
  decide +kernel
def t208544 : CertTree := (.conflictDup 3 6 7 11)
theorem t208544_ok : checkTreeNode 12 85 16 [1,4,13,11,8,12,2,15,6,3,7] [] [] t208544 = true := by
  decide +kernel
def t208543 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208543_ok : checkTreeNode 12 85 16 [1,4,13,11,8,12,2,0,6,3,7] [15] [] t208543 = true := by
  decide +kernel
def t202585 : CertTree := (.branch false t208547 [(7,t208548)])
theorem t202585_ok : checkTreeNode 12 85 15 [1,4,13,11,8,12,2,0,7,3,6] [] [] t202585 = true := by
  dsimp only [t202585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208547_ok,t208548_ok]
  decide +kernel
def t202584 : CertTree := (.conflictDup 6 8 8 11)
theorem t202584_ok : checkTreeNode 12 85 15 [1,4,0,8,12,11,2,14,7,3,6] [] [] t202584 = true := by
  decide +kernel
def t202583 : CertTree := (.branch false t208545 [(7,t208546)])
theorem t202583_ok : checkTreeNode 12 85 15 [1,4,14,8,12,11,2,0,7,3,6] [] [] t202583 = true := by
  dsimp only [t202583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208545_ok,t208546_ok]
  decide +kernel
def t202582 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202582_ok : checkTreeNode 12 85 15 [1,4,0,8,12,11,2,0,7,3,6] [14] [] t202582 = true := by
  decide +kernel
def t202581 : CertTree := (.conflictDup 4 7 7 10)
theorem t202581_ok : checkTreeNode 12 85 15 [1,4,0,7,13,10,2,14,8,3,6] [] [] t202581 = true := by
  decide +kernel
def t202580 : CertTree := (.conflictDup 1 4 4 7)
theorem t202580_ok : checkTreeNode 12 85 15 [1,4,14,7,13,10,2,0,8,3,6] [] [] t202580 = true := by
  decide +kernel
def t202579 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202579_ok : checkTreeNode 12 85 15 [1,4,0,7,13,10,2,0,8,3,6] [14] [] t202579 = true := by
  decide +kernel
def t202578 : CertTree := (.conflictDup 3 6 6 9)
theorem t202578_ok : checkTreeNode 12 85 15 [1,4,0,7,12,8,2,11,14,3,6] [] [] t202578 = true := by
  decide +kernel
def t202577 : CertTree := (.conflictDup 2 4 5 8)
theorem t202577_ok : checkTreeNode 12 85 15 [1,4,14,7,12,8,2,11,0,3,6] [] [] t202577 = true := by
  decide +kernel
def t202576 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202576_ok : checkTreeNode 12 85 15 [1,4,0,7,12,8,2,11,0,3,6] [14] [] t202576 = true := by
  decide +kernel
def t202575 : CertTree := (.conflictDup 1 4 8 11)
theorem t202575_ok : checkTreeNode 12 85 15 [1,4,12,7,0,8,2,11,14,3,6] [] [] t202575 = true := by
  decide +kernel
def t202574 : CertTree := (.conflictDup 3 5 5 8)
theorem t202574_ok : checkTreeNode 12 85 15 [1,4,12,7,14,8,2,11,0,3,6] [] [] t202574 = true := by
  decide +kernel
def t202573 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202573_ok : checkTreeNode 12 85 15 [1,4,12,7,0,8,2,11,0,3,6] [14] [] t202573 = true := by
  decide +kernel
def t202572 : CertTree := (.branch false t208543 [(7,t208544)])
theorem t202572_ok : checkTreeNode 12 85 15 [1,4,13,11,8,12,2,0,6,3,7] [] [] t202572 = true := by
  dsimp only [t202572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208543_ok,t208544_ok]
  decide +kernel
def t189043 : CertTree := (.conflictDup 4 6 7 9)
theorem t189043_ok : checkTreeNode 12 85 14 [1,4,0,11,8,12,2,13,7,3,6] [] [] t189043 = true := by
  decide +kernel
def t189042 : CertTree := (.advance 5 7 t202585)
theorem t189042_ok : checkTreeNode 12 85 14 [1,4,13,11,8,12,2,0,7,3,6] [] [] t189042 = true := by
  dsimp only [t189042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202585_ok]
  decide +kernel
def t189041 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189041_ok : checkTreeNode 12 85 14 [1,4,0,11,8,12,2,0,7,3,6] [13] [] t189041 = true := by
  decide +kernel
def t189040 : CertTree := (.branch false t202582 [(2,t202583),(7,t202584)])
theorem t189040_ok : checkTreeNode 12 85 14 [1,4,0,8,12,11,2,0,7,3,6] [] [] t189040 = true := by
  dsimp only [t189040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202582_ok,t202583_ok,t202584_ok]
  decide +kernel
def t189039 : CertTree := (.conflictDup 4 6 7 10)
theorem t189039_ok : checkTreeNode 12 85 14 [1,4,0,8,11,12,2,13,7,3,6] [] [] t189039 = true := by
  decide +kernel
def t189038 : CertTree := (.conflictDup 1 4 4 7)
theorem t189038_ok : checkTreeNode 12 85 14 [1,4,13,8,11,12,2,0,7,3,6] [] [] t189038 = true := by
  decide +kernel
def t189037 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189037_ok : checkTreeNode 12 85 14 [1,4,0,8,11,12,2,0,7,3,6] [13] [] t189037 = true := by
  decide +kernel
def t189036 : CertTree := (.conflictDup 3 7 7 10)
theorem t189036_ok : checkTreeNode 12 85 14 [1,4,0,8,7,10,2,13,11,3,6] [] [] t189036 = true := by
  decide +kernel
def t189035 : CertTree := (.conflictDup 1 3 4 6)
theorem t189035_ok : checkTreeNode 12 85 14 [1,4,13,8,7,10,2,0,11,3,6] [] [] t189035 = true := by
  decide +kernel
def t189034 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189034_ok : checkTreeNode 12 85 14 [1,4,0,8,7,10,2,0,11,3,6] [13] [] t189034 = true := by
  decide +kernel
def t189033 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t189033_ok : checkTreeNode 12 85 14 [1,4,0,7,0,10,2,13,8,3,6] [] [] t189033 = true := by
  decide +kernel
def t189032 : CertTree := (.branch false t202579 [(2,t202580),(7,t202581)])
theorem t189032_ok : checkTreeNode 12 85 14 [1,4,0,7,13,10,2,0,8,3,6] [] [] t189032 = true := by
  dsimp only [t189032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202579_ok,t202580_ok,t202581_ok]
  decide +kernel
def t189031 : CertTree := (.conflictDup 1 3 8 11)
theorem t189031_ok : checkTreeNode 12 85 14 [1,4,13,7,0,10,2,0,8,3,6] [] [] t189031 = true := by
  decide +kernel
def t189030 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t189030_ok : checkTreeNode 12 85 14 [1,4,0,7,0,10,2,0,8,3,6] [13] [] t189030 = true := by
  decide +kernel
def t189029 : CertTree := (.conflictDup 0 4 7 9)
theorem t189029_ok : checkTreeNode 12 85 14 [1,4,12,7,0,8,2,13,11,3,6] [] [] t189029 = true := by
  decide +kernel
def t189028 : CertTree := (.conflictDup 3 5 8 11)
theorem t189028_ok : checkTreeNode 12 85 14 [1,4,12,7,13,8,2,0,11,3,6] [] [] t189028 = true := by
  decide +kernel
def t189027 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189027_ok : checkTreeNode 12 85 14 [1,4,12,7,0,8,2,0,11,3,6] [13] [] t189027 = true := by
  decide +kernel
def t189026 : CertTree := (.branch false t202576 [(2,t202577),(8,t202578)])
theorem t189026_ok : checkTreeNode 12 85 14 [1,4,0,7,12,8,2,11,0,3,6] [] [] t189026 = true := by
  dsimp only [t189026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202576_ok,t202577_ok,t202578_ok]
  decide +kernel
def t189025 : CertTree := (.branch false t202573 [(4,t202574),(8,t202575)])
theorem t189025_ok : checkTreeNode 12 85 14 [1,4,12,7,0,8,2,11,0,3,6] [] [] t189025 = true := by
  dsimp only [t189025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202573_ok,t202574_ok,t202575_ok]
  decide +kernel
def t189024 : CertTree := (.conflictDup 5 8 8 11)
theorem t189024_ok : checkTreeNode 12 85 14 [1,4,0,7,11,8,2,12,13,3,6] [] [] t189024 = true := by
  decide +kernel
def t189023 : CertTree := (.conflictDup 0 3 3 5)
theorem t189023_ok : checkTreeNode 12 85 14 [1,4,13,7,11,8,2,12,0,3,6] [] [] t189023 = true := by
  decide +kernel
def t189022 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189022_ok : checkTreeNode 12 85 14 [1,4,0,7,11,8,2,12,0,3,6] [13] [] t189022 = true := by
  decide +kernel
def t189021 : CertTree := (.conflictDup 4 7 7 10)
theorem t189021_ok : checkTreeNode 12 85 14 [1,4,0,11,8,12,2,13,6,3,7] [] [] t189021 = true := by
  decide +kernel
def t189020 : CertTree := (.advance 5 7 t202572)
theorem t189020_ok : checkTreeNode 12 85 14 [1,4,13,11,8,12,2,0,6,3,7] [] [] t189020 = true := by
  dsimp only [t189020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202572_ok]
  decide +kernel
def t189019 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189019_ok : checkTreeNode 12 85 14 [1,4,0,11,8,12,2,0,6,3,7] [13] [] t189019 = true := by
  decide +kernel
def t162474 : CertTree := (.conflictDup 3 5 7 9)
theorem t162474_ok : checkTreeNode 12 85 13 [1,4,0,11,8,0,2,12,7,3,6] [] [] t162474 = true := by
  decide +kernel
def t162473 : CertTree := (.branch false t189041 [(2,t189042),(7,t189043)])
theorem t162473_ok : checkTreeNode 12 85 13 [1,4,0,11,8,12,2,0,7,3,6] [] [] t162473 = true := by
  dsimp only [t162473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189041_ok,t189042_ok,t189043_ok]
  decide +kernel
def t162472 : CertTree := (.conflictDup 1 3 8 11)
theorem t162472_ok : checkTreeNode 12 85 13 [1,4,12,11,8,0,2,0,7,3,6] [] [] t162472 = true := by
  decide +kernel
def t162471 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162471_ok : checkTreeNode 12 85 13 [1,4,0,11,8,0,2,0,7,3,6] [12] [] t162471 = true := by
  decide +kernel
def t162470 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162470_ok : checkTreeNode 12 85 13 [1,4,0,8,0,11,2,12,7,3,6] [] [] t162470 = true := by
  decide +kernel
def t162469 : CertTree := (.advance 5 7 t189040)
theorem t162469_ok : checkTreeNode 12 85 13 [1,4,0,8,12,11,2,0,7,3,6] [] [] t162469 = true := by
  dsimp only [t162469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189040_ok]
  decide +kernel
def t162468 : CertTree := (.conflictDup 1 3 8 11)
theorem t162468_ok : checkTreeNode 12 85 13 [1,4,12,8,0,11,2,0,7,3,6] [] [] t162468 = true := by
  decide +kernel
def t162467 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162467_ok : checkTreeNode 12 85 13 [1,4,0,8,0,11,2,0,7,3,6] [12] [] t162467 = true := by
  decide +kernel
def t162466 : CertTree := (.conflictDup 3 5 7 9)
theorem t162466_ok : checkTreeNode 12 85 13 [1,4,0,8,11,0,2,12,7,3,6] [] [] t162466 = true := by
  decide +kernel
def t162465 : CertTree := (.branch false t189037 [(2,t189038),(7,t189039)])
theorem t162465_ok : checkTreeNode 12 85 13 [1,4,0,8,11,12,2,0,7,3,6] [] [] t162465 = true := by
  dsimp only [t162465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189037_ok,t189038_ok,t189039_ok]
  decide +kernel
def t162464 : CertTree := (.conflictDup 1 3 8 11)
theorem t162464_ok : checkTreeNode 12 85 13 [1,4,12,8,11,0,2,0,7,3,6] [] [] t162464 = true := by
  decide +kernel
def t162463 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162463_ok : checkTreeNode 12 85 13 [1,4,0,8,11,0,2,0,7,3,6] [12] [] t162463 = true := by
  decide +kernel
def t162462 : CertTree := (.branch false t189034 [(2,t189035),(7,t189036)])
theorem t162462_ok : checkTreeNode 12 85 13 [1,4,0,8,7,10,2,0,11,3,6] [] [] t162462 = true := by
  dsimp only [t162462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189034_ok,t189035_ok,t189036_ok]
  decide +kernel
def t162461 : CertTree := (.branch false t189030 [(2,t189031),(4,t189032),(7,t189033)])
theorem t162461_ok : checkTreeNode 12 85 13 [1,4,0,7,0,10,2,0,8,3,6] [] [] t162461 = true := by
  dsimp only [t162461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189030_ok,t189031_ok,t189032_ok,t189033_ok]
  decide +kernel
def t162460 : CertTree := (.conflictDup 6 8 8 10)
theorem t162460_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,2,12,11,3,6] [] [] t162460 = true := by
  decide +kernel
def t162459 : CertTree := (.conflictDup 4 6 8 11)
theorem t162459_ok : checkTreeNode 12 85 13 [1,4,0,7,12,8,2,0,11,3,6] [] [] t162459 = true := by
  decide +kernel
def t162458 : CertTree := (.branch false t189027 [(4,t189028),(7,t189029)])
theorem t162458_ok : checkTreeNode 12 85 13 [1,4,12,7,0,8,2,0,11,3,6] [] [] t162458 = true := by
  dsimp only [t162458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189027_ok,t189028_ok,t189029_ok]
  decide +kernel
def t162457 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162457_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,2,0,11,3,6] [12] [] t162457 = true := by
  decide +kernel
def t162456 : CertTree := (.conflictDup 5 8 8 11)
theorem t162456_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,2,11,12,3,6] [] [] t162456 = true := by
  decide +kernel
def t162455 : CertTree := (.advance 6 8 t189026)
theorem t162455_ok : checkTreeNode 12 85 13 [1,4,0,7,12,8,2,11,0,3,6] [] [] t162455 = true := by
  dsimp only [t162455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189026_ok]
  decide +kernel
def t162454 : CertTree := (.advance 6 8 t189025)
theorem t162454_ok : checkTreeNode 12 85 13 [1,4,12,7,0,8,2,11,0,3,6] [] [] t162454 = true := by
  dsimp only [t162454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189025_ok]
  decide +kernel
def t162453 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162453_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,2,11,0,3,6] [12] [] t162453 = true := by
  decide +kernel
def t162452 : CertTree := (.conflictDup 4 7 8 11)
theorem t162452_ok : checkTreeNode 12 85 13 [1,4,0,7,11,8,2,0,12,3,6] [] [] t162452 = true := by
  decide +kernel
def t162451 : CertTree := (.branch false t189022 [(2,t189023),(8,t189024)])
theorem t162451_ok : checkTreeNode 12 85 13 [1,4,0,7,11,8,2,12,0,3,6] [] [] t162451 = true := by
  dsimp only [t162451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189022_ok,t189023_ok,t189024_ok]
  decide +kernel
def t162450 : CertTree := (.conflictDup 2 4 4 6)
theorem t162450_ok : checkTreeNode 12 85 13 [1,4,12,7,11,8,2,0,0,3,6] [] [] t162450 = true := by
  decide +kernel
def t162449 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162449_ok : checkTreeNode 12 85 13 [1,4,0,7,11,8,2,0,0,3,6] [12] [] t162449 = true := by
  decide +kernel
def t162448 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t162448_ok : checkTreeNode 12 85 13 [1,4,0,11,8,0,2,12,6,3,7] [] [] t162448 = true := by
  decide +kernel
def t162447 : CertTree := (.branch false t189019 [(2,t189020),(7,t189021)])
theorem t162447_ok : checkTreeNode 12 85 13 [1,4,0,11,8,12,2,0,6,3,7] [] [] t162447 = true := by
  dsimp only [t162447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189019_ok,t189020_ok,t189021_ok]
  decide +kernel
def t162446 : CertTree := (.conflictDup 1 3 8 11)
theorem t162446_ok : checkTreeNode 12 85 13 [1,4,12,11,8,0,2,0,6,3,7] [] [] t162446 = true := by
  decide +kernel
def t162445 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162445_ok : checkTreeNode 12 85 13 [1,4,0,11,8,0,2,0,6,3,7] [12] [] t162445 = true := by
  decide +kernel
def t124513 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124513_ok : checkTreeNode 12 85 12 [1,4,0,0,8,0,2,11,7,3,6] [] [] t124513 = true := by
  decide +kernel
def t124512 : CertTree := (.dual 9 [(1,p 0xa92838b1c318818c2),(2,p 0x890838b1c318818c2)] [])
theorem t124512_ok : checkTreeNode 12 85 12 [1,4,0,0,8,11,2,0,7,3,6] [] [] t124512 = true := by
  decide +kernel
def t124511 : CertTree := (.branch false t162471 [(2,t162472),(5,t162473),(7,t162474)])
theorem t124511_ok : checkTreeNode 12 85 12 [1,4,0,11,8,0,2,0,7,3,6] [] [] t124511 = true := by
  dsimp only [t124511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162471_ok,t162472_ok,t162473_ok,t162474_ok]
  decide +kernel
def t124510 : CertTree := (.conflictDup 0 3 8 11)
theorem t124510_ok : checkTreeNode 12 85 12 [1,4,11,0,8,0,2,0,7,3,6] [] [] t124510 = true := by
  decide +kernel
def t124509 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t124509_ok : checkTreeNode 12 85 12 [1,4,0,0,8,0,2,0,7,3,6] [11] [] t124509 = true := by
  decide +kernel
def t124508 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124508_ok : checkTreeNode 12 85 12 [1,4,0,8,0,0,2,11,7,3,6] [] [] t124508 = true := by
  decide +kernel
def t124507 : CertTree := (.branch false t162467 [(2,t162468),(4,t162469),(7,t162470)])
theorem t124507_ok : checkTreeNode 12 85 12 [1,4,0,8,0,11,2,0,7,3,6] [] [] t124507 = true := by
  dsimp only [t124507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162467_ok,t162468_ok,t162469_ok,t162470_ok]
  decide +kernel
def t124506 : CertTree := (.branch false t162463 [(2,t162464),(5,t162465),(7,t162466)])
theorem t124506_ok : checkTreeNode 12 85 12 [1,4,0,8,11,0,2,0,7,3,6] [] [] t124506 = true := by
  dsimp only [t124506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162463_ok,t162464_ok,t162465_ok,t162466_ok]
  decide +kernel
def t124505 : CertTree := (.conflictDup 0 3 8 11)
theorem t124505_ok : checkTreeNode 12 85 12 [1,4,11,8,0,0,2,0,7,3,6] [] [] t124505 = true := by
  decide +kernel
def t124504 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t124504_ok : checkTreeNode 12 85 12 [1,4,0,8,0,0,2,0,7,3,6] [11] [] t124504 = true := by
  decide +kernel
def t124503 : CertTree := (.conflictDup 6 8 8 10)
theorem t124503_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,2,11,10,3,6] [] [] t124503 = true := by
  decide +kernel
def t124502 : CertTree := (.conflictDup 5 7 8 10)
theorem t124502_ok : checkTreeNode 12 85 12 [1,4,0,8,7,11,2,0,10,3,6] [] [] t124502 = true := by
  decide +kernel
def t124501 : CertTree := (.conflictDup 2 4 8 11)
theorem t124501_ok : checkTreeNode 12 85 12 [1,4,11,8,7,0,2,0,10,3,6] [] [] t124501 = true := by
  decide +kernel
def t124500 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124500_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,2,0,10,3,6] [11] [] t124500 = true := by
  decide +kernel
def t124499 : CertTree := (.advance 5 7 t162462)
theorem t124499_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,2,0,11,3,6] [] [] t124499 = true := by
  dsimp only [t124499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162462_ok]
  decide +kernel
def t124498 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e2c518828c2)] [])
theorem t124498_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,2,11,0,3,6] [] [] t124498 = true := by
  decide +kernel
def t124497 : CertTree := (.conflictDup 2 4 4 7)
theorem t124497_ok : checkTreeNode 12 85 12 [1,4,11,8,7,10,2,0,0,3,6] [] [] t124497 = true := by
  decide +kernel
def t124496 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124496_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,2,0,0,3,6] [11] [] t124496 = true := by
  decide +kernel
def t124495 : CertTree := (.advance 5 7 t162461)
theorem t124495_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,2,0,8,3,6] [] [] t124495 = true := by
  dsimp only [t124495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162461_ok]
  decide +kernel
def t124494 : CertTree := (.branch false t162457 [(2,t162458),(4,t162459),(7,t162460)])
theorem t124494_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,2,0,11,3,6] [] [] t124494 = true := by
  dsimp only [t124494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162457_ok,t162458_ok,t162459_ok,t162460_ok]
  decide +kernel
def t124493 : CertTree := (.branch false t162453 [(2,t162454),(4,t162455),(8,t162456)])
theorem t124493_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,2,11,0,3,6] [] [] t124493 = true := by
  dsimp only [t124493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162453_ok,t162454_ok,t162455_ok,t162456_ok]
  decide +kernel
def t124492 : CertTree := (.branch false t162449 [(2,t162450),(7,t162451),(8,t162452)])
theorem t124492_ok : checkTreeNode 12 85 12 [1,4,0,7,11,8,2,0,0,3,6] [] [] t124492 = true := by
  dsimp only [t124492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162449_ok,t162450_ok,t162451_ok,t162452_ok]
  decide +kernel
def t124491 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t124491_ok : checkTreeNode 12 85 12 [1,4,11,7,0,8,2,0,0,3,6] [] [] t124491 = true := by
  decide +kernel
def t124490 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124490_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,2,0,0,3,6] [11] [] t124490 = true := by
  decide +kernel
def t124489 : CertTree := (.conflictDup 6 8 8 10)
theorem t124489_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,2,11,10,3,6] [] [] t124489 = true := by
  decide +kernel
def t124488 : CertTree := (.conflictDup 4 6 8 11)
theorem t124488_ok : checkTreeNode 12 85 12 [1,4,0,7,8,11,2,0,10,3,6] [] [] t124488 = true := by
  decide +kernel
def t124487 : CertTree := (.conflictDup 1 3 3 5)
theorem t124487_ok : checkTreeNode 12 85 12 [1,4,11,7,8,0,2,0,10,3,6] [] [] t124487 = true := by
  decide +kernel
def t124486 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124486_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,2,0,10,3,6] [11] [] t124486 = true := by
  decide +kernel
def t124485 : CertTree := (.conflictDup 4 7 8 11)
theorem t124485_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,2,0,11,3,6] [] [] t124485 = true := by
  decide +kernel
def t124484 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e2c518828c2)] [])
theorem t124484_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,2,11,0,3,6] [] [] t124484 = true := by
  decide +kernel
def t124483 : CertTree := (.conflictDup 2 4 4 6)
theorem t124483_ok : checkTreeNode 12 85 12 [1,4,11,7,8,10,2,0,0,3,6] [] [] t124483 = true := by
  decide +kernel
def t124482 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124482_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,2,0,0,3,6] [11] [] t124482 = true := by
  decide +kernel
def t124481 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124481_ok : checkTreeNode 12 85 12 [1,4,0,0,8,0,2,11,6,3,7] [] [] t124481 = true := by
  decide +kernel
def t124480 : CertTree := (.dual 9999 [(833,p 0xa94838b1c318818c2),(2500,p 0x890838b1c318818c2)] [])
theorem t124480_ok : checkTreeNode 12 85 12 [1,4,0,0,8,11,2,0,6,3,7] [] [] t124480 = true := by
  decide +kernel
def t124479 : CertTree := (.branch false t162445 [(2,t162446),(5,t162447),(7,t162448)])
theorem t124479_ok : checkTreeNode 12 85 12 [1,4,0,11,8,0,2,0,6,3,7] [] [] t124479 = true := by
  dsimp only [t124479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162445_ok,t162446_ok,t162447_ok,t162448_ok]
  decide +kernel
def t124478 : CertTree := (.conflictDup 0 3 8 11)
theorem t124478_ok : checkTreeNode 12 85 12 [1,4,11,0,8,0,2,0,6,3,7] [] [] t124478 = true := by
  decide +kernel
def t124477 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t124477_ok : checkTreeNode 12 85 12 [1,4,0,0,8,0,2,0,6,3,7] [11] [] t124477 = true := by
  decide +kernel
def t87551 : CertTree := (.branch false t124509 [(2,t124510),(3,t124511),(5,t124512),(7,t124513)])
theorem t87551_ok : checkTreeNode 12 85 11 [1,4,0,0,8,0,2,0,7,3,6] [] [] t87551 = true := by
  dsimp only [t87551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124509_ok,t124510_ok,t124511_ok,t124512_ok,t124513_ok]
  decide +kernel
def t87550 : CertTree := (.branch false t124504 [(2,t124505),(4,t124506),(5,t124507),(7,t124508)])
theorem t87550_ok : checkTreeNode 12 85 11 [1,4,0,8,0,0,2,0,7,3,6] [] [] t87550 = true := by
  dsimp only [t87550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124504_ok,t124505_ok,t124506_ok,t124507_ok,t124508_ok]
  decide +kernel
def t87549 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87549_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,2,10,8,3,6] [] [] t87549 = true := by
  decide +kernel
def t87548 : CertTree := (.conflictDup 4 6 8 11)
theorem t87548_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,2,0,8,3,6] [] [] t87548 = true := by
  decide +kernel
def t87547 : CertTree := (.conflictDup 3 5 8 11)
theorem t87547_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,2,0,8,3,6] [] [] t87547 = true := by
  decide +kernel
def t87546 : CertTree := (.dual 2 [(1,p 0x89083873182908)] [])
theorem t87546_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,2,0,8,3,6] [] [] t87546 = true := by
  decide +kernel
def t87545 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87545_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,2,0,8,3,6] [10] [] t87545 = true := by
  decide +kernel
def t87544 : CertTree := (.branch false t124500 [(2,t124501),(5,t124502),(7,t124503)])
theorem t87544_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,2,0,10,3,6] [] [] t87544 = true := by
  dsimp only [t87544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124500_ok,t124501_ok,t124502_ok,t124503_ok]
  decide +kernel
def t87543 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87543_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,2,10,0,3,6] [] [] t87543 = true := by
  decide +kernel
def t87542 : CertTree := (.branch false t124496 [(2,t124497),(7,t124498),(8,t124499)])
theorem t87542_ok : checkTreeNode 12 85 11 [1,4,0,8,7,10,2,0,0,3,6] [] [] t87542 = true := by
  dsimp only [t87542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124496_ok,t124497_ok,t124498_ok,t124499_ok]
  decide +kernel
def t87541 : CertTree := (.conflictDup 0 3 3 5)
theorem t87541_ok : checkTreeNode 12 85 11 [1,4,10,8,7,0,2,0,0,3,6] [] [] t87541 = true := by
  decide +kernel
def t87540 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87540_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,2,0,0,3,6] [10] [] t87540 = true := by
  decide +kernel
def t87539 : CertTree := (.conflictDup 0 3 8 10)
theorem t87539_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,2,0,10,3,6] [] [] t87539 = true := by
  decide +kernel
def t87538 : CertTree := (.conflictDup 1 3 6 8)
theorem t87538_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,2,10,0,3,6] [] [] t87538 = true := by
  decide +kernel
def t87537 : CertTree := (.conflictDup 1 3 5 7)
theorem t87537_ok : checkTreeNode 12 85 11 [1,4,8,0,7,10,2,0,0,3,6] [] [] t87537 = true := by
  decide +kernel
def t87536 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t87536_ok : checkTreeNode 12 85 11 [1,4,8,10,7,0,2,0,0,3,6] [] [] t87536 = true := by
  decide +kernel
def t87535 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87535_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,2,0,0,3,6] [10] [] t87535 = true := by
  decide +kernel
def t87534 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87534_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,2,10,8,3,6] [] [] t87534 = true := by
  decide +kernel
def t87533 : CertTree := (.advance 8 10 t124495)
theorem t87533_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,2,0,8,3,6] [] [] t87533 = true := by
  dsimp only [t87533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124495_ok]
  decide +kernel
def t87532 : CertTree := (.conflictDup 3 5 8 11)
theorem t87532_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,2,0,8,3,6] [] [] t87532 = true := by
  decide +kernel
def t87531 : CertTree := (.conflictDup 2 4 8 11)
theorem t87531_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,2,0,8,3,6] [] [] t87531 = true := by
  decide +kernel
def t87530 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87530_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,2,0,8,3,6] [10] [] t87530 = true := by
  decide +kernel
def t87529 : CertTree := (.branch false t124490 [(2,t124491),(4,t124492),(7,t124493),(8,t124494)])
theorem t87529_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,2,0,0,3,6] [] [] t87529 = true := by
  dsimp only [t87529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124490_ok,t124491_ok,t124492_ok,t124493_ok,t124494_ok]
  decide +kernel
def t87528 : CertTree := (.branch false t124486 [(2,t124487),(5,t124488),(7,t124489)])
theorem t87528_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,2,0,10,3,6] [] [] t87528 = true := by
  dsimp only [t87528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124486_ok,t124487_ok,t124488_ok,t124489_ok]
  decide +kernel
def t87527 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87527_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,2,10,0,3,6] [] [] t87527 = true := by
  decide +kernel
def t87526 : CertTree := (.branch false t124482 [(2,t124483),(7,t124484),(8,t124485)])
theorem t87526_ok : checkTreeNode 12 85 11 [1,4,0,7,8,10,2,0,0,3,6] [] [] t87526 = true := by
  dsimp only [t87526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124482_ok,t124483_ok,t124484_ok,t124485_ok]
  decide +kernel
def t87525 : CertTree := (.conflictDup 0 3 3 5)
theorem t87525_ok : checkTreeNode 12 85 11 [1,4,10,7,8,0,2,0,0,3,6] [] [] t87525 = true := by
  decide +kernel
def t87524 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87524_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,2,0,0,3,6] [10] [] t87524 = true := by
  decide +kernel
def t87523 : CertTree := (.branch false t124477 [(2,t124478),(3,t124479),(5,t124480),(7,t124481)])
theorem t87523_ok : checkTreeNode 12 85 11 [1,4,0,0,8,0,2,0,6,3,7] [] [] t87523 = true := by
  dsimp only [t87523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124477_ok,t124478_ok,t124479_ok,t124480_ok,t124481_ok]
  decide +kernel
def t51644 : CertTree := (.advance 8 10 t87551)
theorem t51644_ok : checkTreeNode 12 85 10 [1,4,0,0,8,0,2,0,7,3,6] [] [] t51644 = true := by
  dsimp only [t51644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87551_ok]
  decide +kernel
def t51643 : CertTree := (.advance 8 10 t87550)
theorem t51643_ok : checkTreeNode 12 85 10 [1,4,0,8,0,0,2,0,7,3,6] [] [] t51643 = true := by
  dsimp only [t51643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87550_ok]
  decide +kernel
def t51642 : CertTree := (.branch false t87545 [(2,t87546),(3,t87547),(5,t87548),(7,t87549)])
theorem t51642_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,2,0,8,3,6] [] [] t51642 = true := by
  dsimp only [t51642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87545_ok,t87546_ok,t87547_ok,t87548_ok,t87549_ok]
  decide +kernel
def t51641 : CertTree := (.branch false t87540 [(2,t87541),(5,t87542),(7,t87543),(8,t87544)])
theorem t51641_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,2,0,0,3,6] [] [] t51641 = true := by
  dsimp only [t51641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87540_ok,t87541_ok,t87542_ok,t87543_ok,t87544_ok]
  decide +kernel
def t51640 : CertTree := (.branch false t87535 [(3,t87536),(5,t87537),(7,t87538),(8,t87539)])
theorem t51640_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,2,0,0,3,6] [] [] t51640 = true := by
  dsimp only [t51640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87535_ok,t87536_ok,t87537_ok,t87538_ok,t87539_ok]
  decide +kernel
def t51639 : CertTree := (.branch false t87530 [(2,t87531),(4,t87532),(5,t87533),(7,t87534)])
theorem t51639_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,2,0,8,3,6] [] [] t51639 = true := by
  dsimp only [t51639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87530_ok,t87531_ok,t87532_ok,t87533_ok,t87534_ok]
  decide +kernel
def t51638 : CertTree := (.advance 5 7 t87529)
theorem t51638_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,2,0,0,3,6] [] [] t51638 = true := by
  dsimp only [t51638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87529_ok]
  decide +kernel
def t51637 : CertTree := (.branch false t87524 [(2,t87525),(5,t87526),(7,t87527),(8,t87528)])
theorem t51637_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,2,0,0,3,6] [] [] t51637 = true := by
  dsimp only [t51637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87524_ok,t87525_ok,t87526_ok,t87527_ok,t87528_ok]
  decide +kernel
def t51636 : CertTree := (.advance 9 11 t87523)
theorem t51636_ok : checkTreeNode 12 85 10 [1,4,0,0,8,0,2,0,6,3,7] [] [] t51636 = true := by
  dsimp only [t51636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87523_ok]
  decide +kernel
def t27134 : CertTree := (.conflictDup 6 8 8 10)
theorem t27134_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,8,7,3,6] [] [] t27134 = true := by
  decide +kernel
def t27133 : CertTree := (.conflictDup 5 7 8 10)
theorem t27133_ok : checkTreeNode 12 85 9 [1,4,0,0,0,8,2,0,7,3,6] [] [] t27133 = true := by
  decide +kernel
def t27132 : CertTree := (.advance 9 11 t51644)
theorem t27132_ok : checkTreeNode 12 85 9 [1,4,0,0,8,0,2,0,7,3,6] [] [] t27132 = true := by
  dsimp only [t27132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51644_ok]
  decide +kernel
def t27131 : CertTree := (.advance 9 11 t51643)
theorem t27131_ok : checkTreeNode 12 85 9 [1,4,0,8,0,0,2,0,7,3,6] [] [] t27131 = true := by
  dsimp only [t27131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51643_ok]
  decide +kernel
def t27130 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t27130_ok : checkTreeNode 12 85 9 [1,4,8,0,0,0,2,0,7,3,6] [] [] t27130 = true := by
  decide +kernel
def t27129 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t27129_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,0,7,3,6] [8] [] t27129 = true := by
  decide +kernel
def t27128 : CertTree := (.advance 9 11 t51642)
theorem t27128_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,0,8,3,6] [] [] t27128 = true := by
  dsimp only [t27128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51642_ok]
  decide +kernel
def t27127 : CertTree := (.dual 10000 [(34,p 0xb96940b49cb9462913c718838c2),(894,p 0xb96940b49c990628f2c518828c2),(103,p 0xa4a488e62891c318818c2),(378,p 0x25290e63091c318818c2)] [])
theorem t27127_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,8,0,3,6] [] [] t27127 = true := by
  decide +kernel
def t27126 : CertTree := (.dual 10007 [(455,p 0xbae5a0e2d061482913c718838c2),(303,p 0x5d3210710830b1c318818c2),(757,p 0x2e890838b1c318818c2),(152,p 0x94a42108)] [])
theorem t27126_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,2,0,0,3,6] [] [] t27126 = true := by
  decide +kernel
def t27125 : CertTree := (.advance 9 11 t51641)
theorem t27125_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,2,0,0,3,6] [] [] t27125 = true := by
  dsimp only [t27125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51641_ok]
  decide +kernel
def t27124 : CertTree := (.advance 9 11 t51640)
theorem t27124_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,2,0,0,3,6] [] [] t27124 = true := by
  dsimp only [t27124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51640_ok]
  decide +kernel
def t27123 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t27123_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,0,0,3,6] [8] [] t27123 = true := by
  decide +kernel
def t27122 : CertTree := (.advance 9 11 t51639)
theorem t27122_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,0,8,3,6] [] [] t27122 = true := by
  dsimp only [t27122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51639_ok]
  decide +kernel
def t27121 : CertTree := (.dual 10002 [(968,p 0xb96940b49c9a239482c518828c2),(322,p 0x25291e294a1c318818c2),(323,p 0x731818c6)] [])
theorem t27121_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,8,0,3,6] [] [] t27121 = true := by
  decide +kernel
def t27120 : CertTree := (.advance 9 11 t51638)
theorem t27120_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,2,0,0,3,6] [] [] t27120 = true := by
  dsimp only [t27120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51638_ok]
  decide +kernel
def t27119 : CertTree := (.advance 9 11 t51637)
theorem t27119_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,2,0,0,3,6] [] [] t27119 = true := by
  dsimp only [t27119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51637_ok]
  decide +kernel
def t27118 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t27118_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,2,0,0,3,6] [] [] t27118 = true := by
  decide +kernel
def t27117 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t27117_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,0,0,3,6] [8] [] t27117 = true := by
  decide +kernel
def t27116 : CertTree := (.conflictDup 6 8 9 11)
theorem t27116_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,8,6,3,7] [] [] t27116 = true := by
  decide +kernel
def t27115 : CertTree := (.conflictDup 5 7 9 11)
theorem t27115_ok : checkTreeNode 12 85 9 [1,4,0,0,0,8,2,0,6,3,7] [] [] t27115 = true := by
  decide +kernel
def t27114 : CertTree := (.advance 8 10 t51636)
theorem t27114_ok : checkTreeNode 12 85 9 [1,4,0,0,8,0,2,0,6,3,7] [] [] t27114 = true := by
  dsimp only [t27114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51636_ok]
  decide +kernel
def t27113 : CertTree := (.dual 7 [(1,p 0x54a41c89e39482c418820c2)] [])
theorem t27113_ok : checkTreeNode 12 85 9 [1,4,0,8,0,0,2,0,6,3,7] [] [] t27113 = true := by
  decide +kernel
def t27112 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t27112_ok : checkTreeNode 12 85 9 [1,4,8,0,0,0,2,0,6,3,7] [] [] t27112 = true := by
  decide +kernel
def t27111 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t27111_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,0,6,3,7] [8] [] t27111 = true := by
  decide +kernel
def t13595 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13595_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,2,0,7,3,5] [] [] t13595 = true := by
  decide +kernel
def t13594 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t13594_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,2,7,0,3,5] [] [] t13594 = true := by
  decide +kernel
def t13593 : CertTree := (.dual 10000 [(117,p 0xbae5a0e250610828f1c83162882),(430,p 0xbae5a0e250610828f1883162882),(117,p 0xbae5a0e210610828f1883162882),(78,p 0x5d72d0710830b1483122082),(860,p 0x2e890838910830e1882),(195,p 0x26890838910830e1882)] [])
theorem t13593_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,2,0,0,3,5] [] [] t13593 = true := by
  decide +kernel
def t13592 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t13592_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,2,0,0,3,5] [] [] t13592 = true := by
  decide +kernel
def t13591 : CertTree := (.conflictDup 0 2 9 11)
theorem t13591_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,2,0,0,3,5] [] [] t13591 = true := by
  decide +kernel
def t13590 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13590_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,2,0,0,3,5] [7] [] t13590 = true := by
  decide +kernel
def t13589 : CertTree := (.branch false t27129 [(2,t27130),(3,t27131),(4,t27132),(5,t27133),(7,t27134)])
theorem t13589_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,0,7,3,6] [] [] t13589 = true := by
  dsimp only [t13589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27129_ok,t27130_ok,t27131_ok,t27132_ok,t27133_ok,t27134_ok]
  decide +kernel
def t13588 : CertTree := (.conflictDup 6 8 9 11)
theorem t13588_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,7,0,3,6] [] [] t13588 = true := by
  decide +kernel
def t13587 : CertTree := (.conflictDup 5 7 9 11)
theorem t13587_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,2,0,0,3,6] [] [] t13587 = true := by
  decide +kernel
def t13586 : CertTree := (.branch false t27123 [(2,t27124),(3,t27125),(5,t27126),(7,t27127),(8,t27128)])
theorem t13586_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,2,0,0,3,6] [] [] t13586 = true := by
  dsimp only [t13586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27123_ok,t27124_ok,t27125_ok,t27126_ok,t27127_ok,t27128_ok]
  decide +kernel
def t13585 : CertTree := (.branch false t27117 [(2,t27118),(4,t27119),(5,t27120),(7,t27121),(8,t27122)])
theorem t13585_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,2,0,0,3,6] [] [] t13585 = true := by
  dsimp only [t13585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27117_ok,t27118_ok,t27119_ok,t27120_ok,t27121_ok,t27122_ok]
  decide +kernel
def t13584 : CertTree := (.dual 9999 [(769,p 0x1754a41c89e78a41852082902),(2308,p 0x1544841c7962108)] [])
theorem t13584_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,2,0,0,3,6] [] [] t13584 = true := by
  decide +kernel
def t13583 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t13583_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,0,0,3,6] [7] [] t13583 = true := by
  decide +kernel
def t13582 : CertTree := (.branch false t27111 [(2,t27112),(3,t27113),(4,t27114),(5,t27115),(7,t27116)])
theorem t13582_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,0,6,3,7] [] [] t13582 = true := by
  dsimp only [t13582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27111_ok,t27112_ok,t27113_ok,t27114_ok,t27115_ok,t27116_ok]
  decide +kernel
def t13581 : CertTree := (.conflictDup 6 8 8 10)
theorem t13581_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,7,6,3,0] [] [] t13581 = true := by
  decide +kernel
def t13580 : CertTree := (.conflictDup 5 7 8 10)
theorem t13580_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,2,0,6,3,0] [] [] t13580 = true := by
  decide +kernel
def t13579 : CertTree := (.dual 13 [(1,p 0x5cb5a85ad25cb41c990628f34518828c2),(1,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t13579_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,2,0,6,3,0] [] [] t13579 = true := by
  decide +kernel
def t13578 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t13578_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,2,0,6,3,0] [] [] t13578 = true := by
  decide +kernel
def t13577 : CertTree := (.dual 10000 [(117,p 0x5cb5a85ad25cb41c9a278e41852082902),(430,p 0x5cb5a85ad25cb41c9a278c41852082902),(117,p 0x5cb5a85ad25cb41c8a278c41852082902),(78,p 0x5cb5a85ad25cb41c89e58a41842082102),(860,p 0x172d6a16b49121071e6922106),(195,p 0xb96b51121071e5922106),(3203,p 0x5ad6)] [])
theorem t13577_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,2,0,6,3,0] [] [] t13577 = true := by
  decide +kernel
def t13576 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t13576_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,0,6,3,0] [7] [] t13576 = true := by
  decide +kernel
def t6108 : CertTree := (.dual 10002 [(385,p 0xb96839544f1c83162882),(384,p 0xa94838f3cb1483122082),(769,p 0x990838f3cb10830e1882),(385,p 0x890838f2c910830e1882)] [])
theorem t6108_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,0,6,3,5] [] [] t6108 = true := by
  decide +kernel
def t6107 : CertTree := (.conflictDup 6 8 9 11)
theorem t6107_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,6,0,3,5] [] [] t6107 = true := by
  decide +kernel
def t6106 : CertTree := (.conflictDup 5 7 9 11)
theorem t6106_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,2,0,0,3,5] [] [] t6106 = true := by
  decide +kernel
def t6105 : CertTree := (.branch false t13590 [(1,t13591),(3,t13592),(5,t13593),(7,t13594),(8,t13595)])
theorem t6105_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,2,0,0,3,5] [] [] t6105 = true := by
  dsimp only [t6105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13590_ok,t13591_ok,t13592_ok,t13593_ok,t13594_ok,t13595_ok]
  decide +kernel
def t6104 : CertTree := (.dual 50 [(1,p 0x175cb41caa239481ca3162882),(2,p 0x175cb41c9a239481ca3162882),(1,p 0x175cb41c99e39481ca3162882),(3,p 0x2e890838f14a5122082)] [])
theorem t6104_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,2,0,0,3,5] [] [] t6104 = true := by
  decide +kernel
def t6103 : CertTree := (.dual 2 [(1,p 0x55121071e5922106)] [])
theorem t6103_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,2,0,0,3,5] [] [] t6103 = true := by
  decide +kernel
def t6102 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t6102_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,0,0,3,5] [6] [] t6102 = true := by
  decide +kernel
def t6101 : CertTree := (.branch false t13583 [(2,t13584),(3,t13585),(4,t13586),(5,t13587),(7,t13588),(8,t13589)])
theorem t6101_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,2,0,0,3,6] [] [] t6101 = true := by
  dsimp only [t6101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13583_ok,t13584_ok,t13585_ok,t13586_ok,t13587_ok,t13588_ok,t13589_ok]
  decide +kernel
def t6100 : CertTree := (.branch false t13576 [(2,t13577),(3,t13578),(4,t13579),(5,t13580),(7,t13581),(10,t13582)])
theorem t6100_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,2,0,6,3,0] [] [] t6100 = true := by
  dsimp only [t6100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13576_ok,t13577_ok,t13578_ok,t13579_ok,t13580_ok,t13581_ok,t13582_ok]
  decide +kernel
def t6099 : CertTree := (.dual 9999 [(109,p 0xb96b5172d2816939544f34518828c2),(656,p 0xb96b5172d2816939344f34518828c2),(109,p 0xb96b5172d2816939344d2c418820c2),(55,p 0xb96b5172d281293913cd2c418820c2),(109,p 0xb96b5172d281293913c924418820c2),(164,p 0x172d6a22294a1c318818c2),(4590,p 0x5ad6)] [])
theorem t6099_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,2,6,0,3,0] [] [] t6099 = true := by
  decide +kernel
def t6098 : CertTree := (.dual 10 [(1,p 0xb96b51754a41c420c3cf24418820c2),(1,p 0xb96b51744841c420c3cb24318818c2)] [])
theorem t6098_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,2,0,0,3,0] [] [] t6098 = true := by
  decide +kernel
def t6097 : CertTree := (.dual 10000 [(833,p 0xb96b5175cb41c890628f2c518828c2),(834,p 0xb96b51744841c78e628b1c318818c2)] [])
theorem t6097_ok : checkTreeNode 12 85 7 [1,4,0,0,6,0,2,0,0,3,0] [] [] t6097 = true := by
  decide +kernel
def t6096 : CertTree := (.dual 10003 [(476,p 0xb96b51754a41c89e39482c518828c2),(953,p 0xb96b51754a41c89e394824418820c2)] [])
theorem t6096_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,2,0,0,3,0] [] [] t6096 = true := by
  decide +kernel
def t6095 : CertTree := (.dual 10003 [(488,p 0xb96b5175cb41c9a278c41852082902),(244,p 0xb96b51754a41c89e58841842082102),(488,p 0xb96b51744841c79e58841842082102),(975,p 0xb96b51544841c7962108)] [])
theorem t6095_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,2,0,0,3,0] [] [] t6095 = true := by
  decide +kernel
def t6094 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t6094_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,2,0,0,3,0] [6] [] t6094 = true := by
  decide +kernel
def t2259 : CertTree := (.branch false t6102 [(1,t6103),(3,t6104),(4,t6105),(5,t6106),(7,t6107),(8,t6108)])
theorem t2259_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,2,0,0,3,5] [] [] t2259 = true := by
  dsimp only [t2259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6102_ok,t6103_ok,t6104_ok,t6105_ok,t6106_ok,t6107_ok,t6108_ok]
  decide +kernel
def t2258 : CertTree := (.dual 9999 [(659,p 0xb96b50b5a4b96839344f1883162882),(440,p 0xb96b50b5a4a94838f3cb10830e1882),(110,p 0x2e5ad42d6910840f3c910830e1882),(604,p 0x172d6a16b48f2c910830e1882),(55,p 0x2e5ad414a50a1082)] [])
theorem t2258_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,2,0,5,3,0] [] [] t2258 = true := by
  decide +kernel
def t2257 : CertTree := (.dual 9999 [(165,p 0xb96b5172d281693954511883162882),(331,p 0xb96b5172d2816939144f1483162882),(578,p 0xb96b5172d2816939144d1483122082),(83,p 0x2e5ad43cb10840e1082),(579,p 0x2e5ad434b10840a1082),(578,p 0x2e5ad418c60a1082)] [])
theorem t2257_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,2,5,0,3,0] [] [] t2257 = true := by
  decide +kernel
def t2256 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c44f1c83162882),(223,p 0xb96b5175cb41c520c44f1883122082),(1000,p 0xb96b51744841c420c3cb10830e1882),(555,p 0x5cb5a84a5210840a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t2256_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,2,0,0,3,0] [] [] t2256 = true := by
  decide +kernel
def t2255 : CertTree := (.dual 10002 [(349,p 0xb96b5175cb41c990628f1883162882),(349,p 0xb96b5175cb41c890628d1483162882),(116,p 0xb96b51754a41c88e628b1483122082),(698,p 0xb96b51744841c78e628b10830e1882),(232,p 0x2e5ad455121071e318a10840e1882)] [])
theorem t2255_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,2,0,0,3,0] [] [] t2255 = true := by
  decide +kernel
def t2254 : CertTree := (.dual 10001 [(60,p 0xb96b5175c941c89e39481ca3162882),(181,p 0xb96b5175c941c89e39481ca3122082),(964,p 0xb96b5175c941c89e314814a3122082),(60,p 0xb96b51754941c89e314814a3122082),(181,p 0xb96b5174c841c89e314814a3122082),(120,p 0x5cb5a8ba2420e3cd14a4122082),(121,p 0x172d6a26890838f14a50e1882)] [])
theorem t2254_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,2,0,0,3,0] [] [] t2254 = true := by
  decide +kernel
def t2253 : CertTree := (.dual 10001 [(1429,p 0xb96b5174c941c89e58841842082102),(1428,p 0x2e5ad455121071e5922106)] [])
theorem t2253_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,2,0,0,3,0] [] [] t2253 = true := by
  decide +kernel
def t2252 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f1883162882),(1,p 0x172d6a2eb9283913cd1483122082),(2,p 0x172d6a2eb9083913cd1083122082),(3,p 0x5cb5a8ba2420e3cd14840e1882),(1,p 0x5cb5a8421034b10840a1082),(15,p 0x5ad6)] [])
theorem t2252_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,2,0,0,3,0] [5] [] t2252 = true := by
  decide +kernel
def t2251 : CertTree := (.branch false t6094 [(2,t6095),(3,t6096),(4,t6097),(5,t6098),(7,t6099),(8,t6100),(10,t6101)])
theorem t2251_ok : checkTreeNode 12 85 6 [1,4,0,0,0,0,2,0,0,3,0] [] [] t2251 = true := by
  dsimp only [t2251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6094_ok,t6095_ok,t6096_ok,t6097_ok,t6098_ok,t6099_ok,t6100_ok,t6101_ok]
  decide +kernel
def t666 : CertTree := (.branch false t2252 [(1,t2253),(3,t2254),(4,t2255),(5,t2256),(7,t2257),(8,t2258),(10,t2259)])
theorem t666_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,2,0,0,3,0] [] [] t666 = true := by
  dsimp only [t666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2252_ok,t2253_ok,t2254_ok,t2255_ok,t2256_ok,t2257_ok,t2258_ok,t2259_ok]
  decide +kernel
def t665 : CertTree := (.advance 0 2 t2251)
theorem t665_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,2,0,0,3,0] [] [] t665 = true := by
  dsimp only [t665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2251_ok]
  decide +kernel
end Pure12L85
