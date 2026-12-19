import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210217 : CertTree := (.conflictDup 3 6 8 11)
theorem t210217_ok : checkTreeNode 12 85 17 [1,2,11,10,7,8,12,6,16,4,5] [] [] t210217 = true := by
  decide +kernel
def t210216 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210216_ok : checkTreeNode 12 85 17 [1,2,11,10,7,8,12,6,0,4,5] [16] [] t210216 = true := by
  decide +kernel
def t210215 : CertTree := (.conflictDup 3 5 8 11)
theorem t210215_ok : checkTreeNode 12 85 17 [1,2,10,16,7,8,11,6,14,4,5] [] [] t210215 = true := by
  decide +kernel
def t210214 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210214_ok : checkTreeNode 12 85 17 [1,2,10,0,7,8,11,6,14,4,5] [16] [] t210214 = true := by
  decide +kernel
def t208182 : CertTree := (.branch false t210216 [(8,t210217)])
theorem t208182_ok : checkTreeNode 12 85 16 [1,2,11,10,7,8,12,6,0,4,5] [] [] t208182 = true := by
  dsimp only [t208182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210216_ok,t210217_ok]
  decide +kernel
def t208181 : CertTree := (.branch false t210214 [(3,t210215)])
theorem t208181_ok : checkTreeNode 12 85 16 [1,2,10,0,7,8,11,6,14,4,5] [] [] t208181 = true := by
  dsimp only [t208181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210214_ok,t210215_ok]
  decide +kernel
def t201753 : CertTree := (.conflictDup 5 7 8 10)
theorem t201753_ok : checkTreeNode 12 85 15 [1,2,10,0,8,7,11,6,14,4,5] [] [] t201753 = true := by
  decide +kernel
def t201752 : CertTree := (.conflictDup 2 4 5 8)
theorem t201752_ok : checkTreeNode 12 85 15 [1,2,10,14,8,7,11,6,0,4,5] [] [] t201752 = true := by
  decide +kernel
def t201751 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201751_ok : checkTreeNode 12 85 15 [1,2,10,0,8,7,11,6,0,4,5] [14] [] t201751 = true := by
  decide +kernel
def t201750 : CertTree := (.conflictDup 1 4 8 11)
theorem t201750_ok : checkTreeNode 12 85 15 [1,2,10,11,8,7,0,6,14,4,5] [] [] t201750 = true := by
  decide +kernel
def t201749 : CertTree := (.conflictDup 2 4 5 7)
theorem t201749_ok : checkTreeNode 12 85 15 [1,2,10,11,8,7,14,6,0,4,5] [] [] t201749 = true := by
  decide +kernel
def t201748 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201748_ok : checkTreeNode 12 85 15 [1,2,10,11,8,7,0,6,0,4,5] [14] [] t201748 = true := by
  decide +kernel
def t201747 : CertTree := (.advance 4 6 t208182)
theorem t201747_ok : checkTreeNode 12 85 15 [1,2,11,10,7,8,12,6,0,4,5] [] [] t201747 = true := by
  dsimp only [t201747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208182_ok]
  decide +kernel
def t201746 : CertTree := (.advance 4 6 t208181)
theorem t201746_ok : checkTreeNode 12 85 15 [1,2,10,0,7,8,11,6,14,4,5] [] [] t201746 = true := by
  dsimp only [t201746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208181_ok]
  decide +kernel
def t201745 : CertTree := (.conflictDup 1 4 4 7)
theorem t201745_ok : checkTreeNode 12 85 15 [1,2,10,14,7,8,11,6,0,4,5] [] [] t201745 = true := by
  decide +kernel
def t201744 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201744_ok : checkTreeNode 12 85 15 [1,2,10,0,7,8,11,6,0,4,5] [14] [] t201744 = true := by
  decide +kernel
def t186907 : CertTree := (.branch false t201751 [(3,t201752),(8,t201753)])
theorem t186907_ok : checkTreeNode 12 85 14 [1,2,10,0,8,7,11,6,0,4,5] [] [] t186907 = true := by
  dsimp only [t186907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201751_ok,t201752_ok,t201753_ok]
  decide +kernel
def t186906 : CertTree := (.branch false t201748 [(6,t201749),(8,t201750)])
theorem t186906_ok : checkTreeNode 12 85 14 [1,2,10,11,8,7,0,6,0,4,5] [] [] t186906 = true := by
  dsimp only [t186906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201748_ok,t201749_ok,t201750_ok]
  decide +kernel
def t186905 : CertTree := (.advance 0 3 t201747)
theorem t186905_ok : checkTreeNode 12 85 14 [1,2,11,10,7,8,12,6,0,4,5] [] [] t186905 = true := by
  dsimp only [t186905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201747_ok]
  decide +kernel
def t186904 : CertTree := (.branch false t201744 [(3,t201745),(8,t201746)])
theorem t186904_ok : checkTreeNode 12 85 14 [1,2,10,0,7,8,11,6,0,4,5] [] [] t186904 = true := by
  dsimp only [t186904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201744_ok,t201745_ok,t201746_ok]
  decide +kernel
def t158558 : CertTree := (.conflictDup 4 6 7 9)
theorem t158558_ok : checkTreeNode 12 85 13 [1,2,0,11,8,10,7,6,12,4,5] [] [] t158558 = true := by
  decide +kernel
def t158557 : CertTree := (.conflictDup 2 4 5 8)
theorem t158557_ok : checkTreeNode 12 85 13 [1,2,12,11,8,10,7,6,0,4,5] [] [] t158557 = true := by
  decide +kernel
def t158556 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158556_ok : checkTreeNode 12 85 13 [1,2,0,11,8,10,7,6,0,4,5] [12] [] t158556 = true := by
  decide +kernel
def t158555 : CertTree := (.conflictDup 4 6 8 11)
theorem t158555_ok : checkTreeNode 12 85 13 [1,2,0,10,8,12,7,6,11,4,5] [] [] t158555 = true := by
  decide +kernel
def t158554 : CertTree := (.conflictDup 0 3 8 10)
theorem t158554_ok : checkTreeNode 12 85 13 [1,2,12,10,8,0,7,6,11,4,5] [] [] t158554 = true := by
  decide +kernel
def t158553 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158553_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,7,6,11,4,5] [12] [] t158553 = true := by
  decide +kernel
def t158552 : CertTree := (.conflictDup 4 6 8 11)
theorem t158552_ok : checkTreeNode 12 85 13 [1,2,0,8,11,10,7,6,12,4,5] [] [] t158552 = true := by
  decide +kernel
def t158551 : CertTree := (.conflictDup 0 4 5 8)
theorem t158551_ok : checkTreeNode 12 85 13 [1,2,12,8,11,10,7,6,0,4,5] [] [] t158551 = true := by
  decide +kernel
def t158550 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158550_ok : checkTreeNode 12 85 13 [1,2,0,8,11,10,7,6,0,4,5] [12] [] t158550 = true := by
  decide +kernel
def t158549 : CertTree := (.conflictDup 6 8 8 10)
theorem t158549_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,10,6,12,4,5] [] [] t158549 = true := by
  decide +kernel
def t158548 : CertTree := (.conflictDup 2 4 5 8)
theorem t158548_ok : checkTreeNode 12 85 13 [1,2,12,11,8,7,10,6,0,4,5] [] [] t158548 = true := by
  decide +kernel
def t158547 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158547_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,10,6,0,4,5] [12] [] t158547 = true := by
  decide +kernel
def t158546 : CertTree := (.conflictDup 6 8 8 10)
theorem t158546_ok : checkTreeNode 12 85 13 [1,2,11,0,8,7,10,6,12,4,5] [] [] t158546 = true := by
  decide +kernel
def t158545 : CertTree := (.conflictDup 2 4 5 8)
theorem t158545_ok : checkTreeNode 12 85 13 [1,2,11,12,8,7,10,6,0,4,5] [] [] t158545 = true := by
  decide +kernel
def t158544 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t158544_ok : checkTreeNode 12 85 13 [1,2,11,0,8,7,10,6,0,4,5] [12] [] t158544 = true := by
  decide +kernel
def t158543 : CertTree := (.conflictDup 2 4 8 11)
theorem t158543_ok : checkTreeNode 12 85 13 [1,2,11,10,8,7,0,6,12,4,5] [] [] t158543 = true := by
  decide +kernel
def t158542 : CertTree := (.conflictDup 3 5 6 8)
theorem t158542_ok : checkTreeNode 12 85 13 [1,2,11,10,8,7,12,6,0,4,5] [] [] t158542 = true := by
  decide +kernel
def t158541 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t158541_ok : checkTreeNode 12 85 13 [1,2,11,10,8,7,0,6,0,4,5] [12] [] t158541 = true := by
  decide +kernel
def t158540 : CertTree := (.advance 0 3 t186907)
theorem t158540_ok : checkTreeNode 12 85 13 [1,2,10,0,8,7,11,6,0,4,5] [] [] t158540 = true := by
  dsimp only [t158540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186907_ok]
  decide +kernel
def t158539 : CertTree := (.advance 0 3 t186906)
theorem t158539_ok : checkTreeNode 12 85 13 [1,2,10,11,8,7,0,6,0,4,5] [] [] t158539 = true := by
  dsimp only [t158539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186906_ok]
  decide +kernel
def t158538 : CertTree := (.conflictDup 6 8 8 10)
theorem t158538_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,10,6,12,4,5] [] [] t158538 = true := by
  decide +kernel
def t158537 : CertTree := (.conflictDup 0 4 5 8)
theorem t158537_ok : checkTreeNode 12 85 13 [1,2,12,8,11,7,10,6,0,4,5] [] [] t158537 = true := by
  decide +kernel
def t158536 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158536_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,10,6,0,4,5] [12] [] t158536 = true := by
  decide +kernel
def t158535 : CertTree := (.conflictDup 1 4 8 11)
theorem t158535_ok : checkTreeNode 12 85 13 [1,2,11,8,0,7,10,6,12,4,5] [] [] t158535 = true := by
  decide +kernel
def t158534 : CertTree := (.conflictDup 2 4 4 6)
theorem t158534_ok : checkTreeNode 12 85 13 [1,2,11,8,12,7,10,6,0,4,5] [] [] t158534 = true := by
  decide +kernel
def t158533 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t158533_ok : checkTreeNode 12 85 13 [1,2,11,8,0,7,10,6,0,4,5] [12] [] t158533 = true := by
  decide +kernel
def t158532 : CertTree := (.conflictDup 1 4 8 11)
theorem t158532_ok : checkTreeNode 12 85 13 [1,2,11,8,10,7,0,6,12,4,5] [] [] t158532 = true := by
  decide +kernel
def t158531 : CertTree := (.conflictDup 3 5 6 8)
theorem t158531_ok : checkTreeNode 12 85 13 [1,2,11,8,10,7,12,6,0,4,5] [] [] t158531 = true := by
  decide +kernel
def t158530 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t158530_ok : checkTreeNode 12 85 13 [1,2,11,8,10,7,0,6,0,4,5] [12] [] t158530 = true := by
  decide +kernel
def t158529 : CertTree := (.conflictDup 4 6 7 9)
theorem t158529_ok : checkTreeNode 12 85 13 [1,2,0,10,7,11,8,6,12,4,5] [] [] t158529 = true := by
  decide +kernel
def t158528 : CertTree := (.conflictDup 1 3 6 8)
theorem t158528_ok : checkTreeNode 12 85 13 [1,2,12,10,7,11,8,6,0,4,5] [] [] t158528 = true := by
  decide +kernel
def t158527 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158527_ok : checkTreeNode 12 85 13 [1,2,0,10,7,11,8,6,0,4,5] [12] [] t158527 = true := by
  decide +kernel
def t158526 : CertTree := (.conflictDup 5 7 7 10)
theorem t158526_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,12,6,10,4,5] [] [] t158526 = true := by
  decide +kernel
def t158525 : CertTree := (.conflictDup 1 3 8 10)
theorem t158525_ok : checkTreeNode 12 85 13 [1,2,12,11,7,8,0,6,10,4,5] [] [] t158525 = true := by
  decide +kernel
def t158524 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158524_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,0,6,10,4,5] [12] [] t158524 = true := by
  decide +kernel
def t158523 : CertTree := (.conflictDup 6 8 8 10)
theorem t158523_ok : checkTreeNode 12 85 13 [1,2,11,0,7,8,10,6,12,4,5] [] [] t158523 = true := by
  decide +kernel
def t158522 : CertTree := (.conflictDup 1 4 4 7)
theorem t158522_ok : checkTreeNode 12 85 13 [1,2,11,12,7,8,10,6,0,4,5] [] [] t158522 = true := by
  decide +kernel
def t158521 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t158521_ok : checkTreeNode 12 85 13 [1,2,11,0,7,8,10,6,0,4,5] [12] [] t158521 = true := by
  decide +kernel
def t158520 : CertTree := (.conflictDup 2 4 8 11)
theorem t158520_ok : checkTreeNode 12 85 13 [1,2,11,10,7,8,0,6,12,4,5] [] [] t158520 = true := by
  decide +kernel
def t158519 : CertTree := (.advance 1 3 t186905)
theorem t158519_ok : checkTreeNode 12 85 13 [1,2,11,10,7,8,12,6,0,4,5] [] [] t158519 = true := by
  dsimp only [t158519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186905_ok]
  decide +kernel
def t158518 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t158518_ok : checkTreeNode 12 85 13 [1,2,11,10,7,8,0,6,0,4,5] [12] [] t158518 = true := by
  decide +kernel
def t158517 : CertTree := (.advance 0 3 t186904)
theorem t158517_ok : checkTreeNode 12 85 13 [1,2,10,0,7,8,11,6,0,4,5] [] [] t158517 = true := by
  dsimp only [t158517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186904_ok]
  decide +kernel
def t158516 : CertTree := (.conflictDup 4 6 8 11)
theorem t158516_ok : checkTreeNode 12 85 13 [1,2,0,8,7,12,11,6,10,4,5] [] [] t158516 = true := by
  decide +kernel
def t158515 : CertTree := (.conflictDup 1 3 8 10)
theorem t158515_ok : checkTreeNode 12 85 13 [1,2,12,8,7,0,11,6,10,4,5] [] [] t158515 = true := by
  decide +kernel
def t158514 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158514_ok : checkTreeNode 12 85 13 [1,2,0,8,7,0,11,6,10,4,5] [12] [] t158514 = true := by
  decide +kernel
def t158513 : CertTree := (.conflictDup 4 6 6 8)
theorem t158513_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,12,6,10,4,5] [] [] t158513 = true := by
  decide +kernel
def t158512 : CertTree := (.conflictDup 1 3 8 10)
theorem t158512_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,0,6,10,4,5] [] [] t158512 = true := by
  decide +kernel
def t158511 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158511_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,0,6,10,4,5] [12] [] t158511 = true := by
  decide +kernel
def t158510 : CertTree := (.conflictDup 5 7 8 11)
theorem t158510_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,10,6,12,4,5] [] [] t158510 = true := by
  decide +kernel
def t158509 : CertTree := (.conflictDup 2 5 5 8)
theorem t158509_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,10,6,0,4,5] [] [] t158509 = true := by
  decide +kernel
def t158508 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158508_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,10,6,0,4,5] [12] [] t158508 = true := by
  decide +kernel
def t158507 : CertTree := (.conflictDup 4 6 8 11)
theorem t158507_ok : checkTreeNode 12 85 13 [1,2,0,7,10,11,8,6,12,4,5] [] [] t158507 = true := by
  decide +kernel
def t158506 : CertTree := (.conflictDup 1 3 6 8)
theorem t158506_ok : checkTreeNode 12 85 13 [1,2,12,7,10,11,8,6,0,4,5] [] [] t158506 = true := by
  decide +kernel
def t158505 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158505_ok : checkTreeNode 12 85 13 [1,2,0,7,10,11,8,6,0,4,5] [12] [] t158505 = true := by
  decide +kernel
def t158504 : CertTree := (.conflictDup 4 6 8 11)
theorem t158504_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,10,6,11,4,5] [] [] t158504 = true := by
  decide +kernel
def t158503 : CertTree := (.conflictDup 0 3 8 10)
theorem t158503_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,10,6,11,4,5] [] [] t158503 = true := by
  decide +kernel
def t158502 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158502_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,10,6,11,4,5] [12] [] t158502 = true := by
  decide +kernel
def t158501 : CertTree := (.conflictDup 4 6 7 10)
theorem t158501_ok : checkTreeNode 12 85 13 [1,2,0,7,8,12,11,6,10,4,5] [] [] t158501 = true := by
  decide +kernel
def t158500 : CertTree := (.conflictDup 2 4 8 11)
theorem t158500_ok : checkTreeNode 12 85 13 [1,2,12,7,8,0,11,6,10,4,5] [] [] t158500 = true := by
  decide +kernel
def t158499 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158499_ok : checkTreeNode 12 85 13 [1,2,0,7,8,0,11,6,10,4,5] [12] [] t158499 = true := by
  decide +kernel
def t158498 : CertTree := (.conflictDup 5 7 8 11)
theorem t158498_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,10,6,12,4,5] [] [] t158498 = true := by
  decide +kernel
def t158497 : CertTree := (.conflictDup 2 5 5 8)
theorem t158497_ok : checkTreeNode 12 85 13 [1,2,12,7,8,11,10,6,0,4,5] [] [] t158497 = true := by
  decide +kernel
def t158496 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158496_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,10,6,0,4,5] [12] [] t158496 = true := by
  decide +kernel
def t158495 : CertTree := (.conflictDup 5 7 8 11)
theorem t158495_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,11,6,12,4,5] [] [] t158495 = true := by
  decide +kernel
def t158494 : CertTree := (.conflictDup 2 5 5 8)
theorem t158494_ok : checkTreeNode 12 85 13 [1,2,12,7,8,10,11,6,0,4,5] [] [] t158494 = true := by
  decide +kernel
def t158493 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158493_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,11,6,0,4,5] [12] [] t158493 = true := by
  decide +kernel
def t119290 : CertTree := (.conflictDup 5 7 8 10)
theorem t119290_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,7,6,11,4,5] [] [] t119290 = true := by
  decide +kernel
def t119289 : CertTree := (.conflictDup 3 5 5 8)
theorem t119289_ok : checkTreeNode 12 85 12 [1,2,0,11,10,8,7,6,0,4,5] [] [] t119289 = true := by
  decide +kernel
def t119288 : CertTree := (.conflictDup 1 3 6 8)
theorem t119288_ok : checkTreeNode 12 85 12 [1,2,11,0,10,8,7,6,0,4,5] [] [] t119288 = true := by
  decide +kernel
def t119287 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119287_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,7,6,0,4,5] [11] [] t119287 = true := by
  decide +kernel
def t119286 : CertTree := (.conflictDup 5 7 8 10)
theorem t119286_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,7,6,11,4,5] [] [] t119286 = true := by
  decide +kernel
def t119285 : CertTree := (.conflictDup 3 5 5 8)
theorem t119285_ok : checkTreeNode 12 85 12 [1,2,0,10,11,8,7,6,0,4,5] [] [] t119285 = true := by
  decide +kernel
def t119284 : CertTree := (.conflictDup 1 3 6 8)
theorem t119284_ok : checkTreeNode 12 85 12 [1,2,11,10,0,8,7,6,0,4,5] [] [] t119284 = true := by
  decide +kernel
def t119283 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119283_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,7,6,0,4,5] [11] [] t119283 = true := by
  decide +kernel
def t119282 : CertTree := (.conflictDup 5 7 7 9)
theorem t119282_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,7,6,11,4,5] [] [] t119282 = true := by
  decide +kernel
def t119281 : CertTree := (.branch false t158556 [(2,t158557),(8,t158558)])
theorem t119281_ok : checkTreeNode 12 85 12 [1,2,0,11,8,10,7,6,0,4,5] [] [] t119281 = true := by
  dsimp only [t119281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158556_ok,t158557_ok,t158558_ok]
  decide +kernel
def t119280 : CertTree := (.conflictDup 1 3 6 8)
theorem t119280_ok : checkTreeNode 12 85 12 [1,2,11,0,8,10,7,6,0,4,5] [] [] t119280 = true := by
  decide +kernel
def t119279 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119279_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,7,6,0,4,5] [11] [] t119279 = true := by
  decide +kernel
def t119278 : CertTree := (.branch false t158553 [(2,t158554),(5,t158555)])
theorem t119278_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,7,6,11,4,5] [] [] t119278 = true := by
  dsimp only [t119278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158553_ok,t158554_ok,t158555_ok]
  decide +kernel
def t119277 : CertTree := (.conflictDup 3 5 5 7)
theorem t119277_ok : checkTreeNode 12 85 12 [1,2,0,10,8,11,7,6,0,4,5] [] [] t119277 = true := by
  decide +kernel
def t119276 : CertTree := (.conflictDup 1 3 6 8)
theorem t119276_ok : checkTreeNode 12 85 12 [1,2,11,10,8,0,7,6,0,4,5] [] [] t119276 = true := by
  decide +kernel
def t119275 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119275_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,7,6,0,4,5] [11] [] t119275 = true := by
  decide +kernel
def t119274 : CertTree := (.conflictDup 5 7 7 9)
theorem t119274_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,7,6,11,4,5] [] [] t119274 = true := by
  decide +kernel
def t119273 : CertTree := (.branch false t158550 [(2,t158551),(8,t158552)])
theorem t119273_ok : checkTreeNode 12 85 12 [1,2,0,8,11,10,7,6,0,4,5] [] [] t119273 = true := by
  dsimp only [t119273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158550_ok,t158551_ok,t158552_ok]
  decide +kernel
def t119272 : CertTree := (.conflictDup 1 3 6 8)
theorem t119272_ok : checkTreeNode 12 85 12 [1,2,11,8,0,10,7,6,0,4,5] [] [] t119272 = true := by
  decide +kernel
def t119271 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119271_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,7,6,0,4,5] [11] [] t119271 = true := by
  decide +kernel
def t119270 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t119270_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,7,6,11,4,5] [] [] t119270 = true := by
  decide +kernel
def t119269 : CertTree := (.conflictDup 3 5 5 7)
theorem t119269_ok : checkTreeNode 12 85 12 [1,2,0,8,10,11,7,6,0,4,5] [] [] t119269 = true := by
  decide +kernel
def t119268 : CertTree := (.conflictDup 1 3 6 8)
theorem t119268_ok : checkTreeNode 12 85 12 [1,2,11,8,10,0,7,6,0,4,5] [] [] t119268 = true := by
  decide +kernel
def t119267 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119267_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,7,6,0,4,5] [11] [] t119267 = true := by
  decide +kernel
def t119266 : CertTree := (.conflictDup 5 7 8 10)
theorem t119266_ok : checkTreeNode 12 85 12 [1,2,0,0,10,7,8,6,11,4,5] [] [] t119266 = true := by
  decide +kernel
def t119265 : CertTree := (.conflictDup 3 5 5 8)
theorem t119265_ok : checkTreeNode 12 85 12 [1,2,0,11,10,7,8,6,0,4,5] [] [] t119265 = true := by
  decide +kernel
def t119264 : CertTree := (.conflictDup 0 3 6 8)
theorem t119264_ok : checkTreeNode 12 85 12 [1,2,11,0,10,7,8,6,0,4,5] [] [] t119264 = true := by
  decide +kernel
def t119263 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119263_ok : checkTreeNode 12 85 12 [1,2,0,0,10,7,8,6,0,4,5] [11] [] t119263 = true := by
  decide +kernel
def t119262 : CertTree := (.conflictDup 5 7 8 10)
theorem t119262_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,8,6,11,4,5] [] [] t119262 = true := by
  decide +kernel
def t119261 : CertTree := (.conflictDup 3 5 5 8)
theorem t119261_ok : checkTreeNode 12 85 12 [1,2,0,10,11,7,8,6,0,4,5] [] [] t119261 = true := by
  decide +kernel
def t119260 : CertTree := (.conflictDup 0 3 6 8)
theorem t119260_ok : checkTreeNode 12 85 12 [1,2,11,10,0,7,8,6,0,4,5] [] [] t119260 = true := by
  decide +kernel
def t119259 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119259_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,8,6,0,4,5] [11] [] t119259 = true := by
  decide +kernel
def t119258 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t119258_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,11,6,10,4,5] [] [] t119258 = true := by
  decide +kernel
def t119257 : CertTree := (.conflictDup 3 5 8 11)
theorem t119257_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,0,6,10,4,5] [] [] t119257 = true := by
  decide +kernel
def t119256 : CertTree := (.conflictDup 0 3 8 10)
theorem t119256_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,0,6,10,4,5] [] [] t119256 = true := by
  decide +kernel
def t119255 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119255_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,0,6,10,4,5] [11] [] t119255 = true := by
  decide +kernel
def t119254 : CertTree := (.conflictDup 4 6 8 10)
theorem t119254_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,10,6,11,4,5] [] [] t119254 = true := by
  decide +kernel
def t119253 : CertTree := (.branch false t158547 [(2,t158548),(8,t158549)])
theorem t119253_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,10,6,0,4,5] [] [] t119253 = true := by
  dsimp only [t119253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158547_ok,t158548_ok,t158549_ok]
  decide +kernel
def t119252 : CertTree := (.branch false t158544 [(3,t158545),(8,t158546)])
theorem t119252_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,10,6,0,4,5] [] [] t119252 = true := by
  dsimp only [t119252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158544_ok,t158545_ok,t158546_ok]
  decide +kernel
def t119251 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119251_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,10,6,0,4,5] [11] [] t119251 = true := by
  decide +kernel
def t119250 : CertTree := (.conflictDup 4 6 8 10)
theorem t119250_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,0,6,11,4,5] [] [] t119250 = true := by
  decide +kernel
def t119249 : CertTree := (.conflictDup 3 5 5 7)
theorem t119249_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,11,6,0,4,5] [] [] t119249 = true := by
  decide +kernel
def t119248 : CertTree := (.branch false t158541 [(6,t158542),(8,t158543)])
theorem t119248_ok : checkTreeNode 12 85 12 [1,2,11,10,8,7,0,6,0,4,5] [] [] t119248 = true := by
  dsimp only [t119248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158541_ok,t158542_ok,t158543_ok]
  decide +kernel
def t119247 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119247_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,0,6,0,4,5] [11] [] t119247 = true := by
  decide +kernel
def t119246 : CertTree := (.conflictDup 4 6 8 10)
theorem t119246_ok : checkTreeNode 12 85 12 [1,2,10,0,8,7,0,6,11,4,5] [] [] t119246 = true := by
  decide +kernel
def t119245 : CertTree := (.advance 1 3 t158540)
theorem t119245_ok : checkTreeNode 12 85 12 [1,2,10,0,8,7,11,6,0,4,5] [] [] t119245 = true := by
  dsimp only [t119245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158540_ok]
  decide +kernel
def t119244 : CertTree := (.advance 1 3 t158539)
theorem t119244_ok : checkTreeNode 12 85 12 [1,2,10,11,8,7,0,6,0,4,5] [] [] t119244 = true := by
  dsimp only [t119244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158539_ok]
  decide +kernel
def t119243 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t119243_ok : checkTreeNode 12 85 12 [1,2,10,0,8,7,0,6,0,4,5] [11] [] t119243 = true := by
  decide +kernel
def t119242 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t119242_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,11,6,10,4,5] [] [] t119242 = true := by
  decide +kernel
def t119241 : CertTree := (.conflictDup 3 5 8 11)
theorem t119241_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,0,6,10,4,5] [] [] t119241 = true := by
  decide +kernel
def t119240 : CertTree := (.conflictDup 2 4 8 11)
theorem t119240_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,0,6,10,4,5] [] [] t119240 = true := by
  decide +kernel
def t119239 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119239_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,0,6,10,4,5] [11] [] t119239 = true := by
  decide +kernel
def t119238 : CertTree := (.conflictDup 5 7 7 9)
theorem t119238_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,10,6,11,4,5] [] [] t119238 = true := by
  decide +kernel
def t119237 : CertTree := (.branch false t158536 [(2,t158537),(8,t158538)])
theorem t119237_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,10,6,0,4,5] [] [] t119237 = true := by
  dsimp only [t119237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158536_ok,t158537_ok,t158538_ok]
  decide +kernel
def t119236 : CertTree := (.branch false t158533 [(4,t158534),(8,t158535)])
theorem t119236_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,10,6,0,4,5] [] [] t119236 = true := by
  dsimp only [t119236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158533_ok,t158534_ok,t158535_ok]
  decide +kernel
def t119235 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119235_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,10,6,0,4,5] [11] [] t119235 = true := by
  decide +kernel
def t119234 : CertTree := (.conflictDup 4 6 7 9)
theorem t119234_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,0,6,11,4,5] [] [] t119234 = true := by
  decide +kernel
def t119233 : CertTree := (.conflictDup 4 6 6 8)
theorem t119233_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,11,6,0,4,5] [] [] t119233 = true := by
  decide +kernel
def t119232 : CertTree := (.branch false t158530 [(6,t158531),(8,t158532)])
theorem t119232_ok : checkTreeNode 12 85 12 [1,2,11,8,10,7,0,6,0,4,5] [] [] t119232 = true := by
  dsimp only [t119232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158530_ok,t158531_ok,t158532_ok]
  decide +kernel
def t119231 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119231_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,0,6,0,4,5] [11] [] t119231 = true := by
  decide +kernel
def t119230 : CertTree := (.conflictDup 4 6 7 9)
theorem t119230_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,8,6,11,4,5] [] [] t119230 = true := by
  decide +kernel
def t119229 : CertTree := (.conflictDup 3 5 5 7)
theorem t119229_ok : checkTreeNode 12 85 12 [1,2,0,11,7,10,8,6,0,4,5] [] [] t119229 = true := by
  decide +kernel
def t119228 : CertTree := (.conflictDup 0 3 6 8)
theorem t119228_ok : checkTreeNode 12 85 12 [1,2,11,0,7,10,8,6,0,4,5] [] [] t119228 = true := by
  decide +kernel
def t119227 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119227_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,8,6,0,4,5] [11] [] t119227 = true := by
  decide +kernel
def t119226 : CertTree := (.conflictDup 3 5 7 9)
theorem t119226_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,8,6,11,4,5] [] [] t119226 = true := by
  decide +kernel
def t119225 : CertTree := (.branch false t158527 [(2,t158528),(8,t158529)])
theorem t119225_ok : checkTreeNode 12 85 12 [1,2,0,10,7,11,8,6,0,4,5] [] [] t119225 = true := by
  dsimp only [t119225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158527_ok,t158528_ok,t158529_ok]
  decide +kernel
def t119224 : CertTree := (.conflictDup 0 3 6 8)
theorem t119224_ok : checkTreeNode 12 85 12 [1,2,11,10,7,0,8,6,0,4,5] [] [] t119224 = true := by
  decide +kernel
def t119223 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119223_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,8,6,0,4,5] [11] [] t119223 = true := by
  decide +kernel
def t119222 : CertTree := (.conflictDup 5 7 8 11)
theorem t119222_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,11,6,10,4,5] [] [] t119222 = true := by
  decide +kernel
def t119221 : CertTree := (.branch false t158524 [(2,t158525),(6,t158526)])
theorem t119221_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,0,6,10,4,5] [] [] t119221 = true := by
  dsimp only [t119221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158524_ok,t158525_ok,t158526_ok]
  decide +kernel
def t119220 : CertTree := (.conflictDup 0 3 8 10)
theorem t119220_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,0,6,10,4,5] [] [] t119220 = true := by
  decide +kernel
def t119219 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119219_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,0,6,10,4,5] [11] [] t119219 = true := by
  decide +kernel
def t119218 : CertTree := (.conflictDup 4 6 8 10)
theorem t119218_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,10,6,11,4,5] [] [] t119218 = true := by
  decide +kernel
def t119217 : CertTree := (.conflictDup 3 5 5 7)
theorem t119217_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,10,6,0,4,5] [] [] t119217 = true := by
  decide +kernel
def t119216 : CertTree := (.branch false t158521 [(3,t158522),(8,t158523)])
theorem t119216_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,10,6,0,4,5] [] [] t119216 = true := by
  dsimp only [t119216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158521_ok,t158522_ok,t158523_ok]
  decide +kernel
def t119215 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119215_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,10,6,0,4,5] [11] [] t119215 = true := by
  decide +kernel
def t119214 : CertTree := (.conflictDup 4 6 8 10)
theorem t119214_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,0,6,11,4,5] [] [] t119214 = true := by
  decide +kernel
def t119213 : CertTree := (.conflictDup 3 5 6 8)
theorem t119213_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,11,6,0,4,5] [] [] t119213 = true := by
  decide +kernel
def t119212 : CertTree := (.branch false t158518 [(6,t158519),(8,t158520)])
theorem t119212_ok : checkTreeNode 12 85 12 [1,2,11,10,7,8,0,6,0,4,5] [] [] t119212 = true := by
  dsimp only [t119212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158518_ok,t158519_ok,t158520_ok]
  decide +kernel
def t119211 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119211_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,0,6,0,4,5] [11] [] t119211 = true := by
  decide +kernel
def t119210 : CertTree := (.conflictDup 4 6 8 10)
theorem t119210_ok : checkTreeNode 12 85 12 [1,2,10,0,7,8,0,6,11,4,5] [] [] t119210 = true := by
  decide +kernel
def t119209 : CertTree := (.advance 1 3 t158517)
theorem t119209_ok : checkTreeNode 12 85 12 [1,2,10,0,7,8,11,6,0,4,5] [] [] t119209 = true := by
  dsimp only [t119209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158517_ok]
  decide +kernel
def t119208 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t119208_ok : checkTreeNode 12 85 12 [1,2,10,11,7,8,0,6,0,4,5] [] [] t119208 = true := by
  decide +kernel
def t119207 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t119207_ok : checkTreeNode 12 85 12 [1,2,10,0,7,8,0,6,0,4,5] [11] [] t119207 = true := by
  decide +kernel
def t119206 : CertTree := (.branch false t158514 [(2,t158515),(5,t158516)])
theorem t119206_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,11,6,10,4,5] [] [] t119206 = true := by
  dsimp only [t119206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158514_ok,t158515_ok,t158516_ok]
  decide +kernel
def t119205 : CertTree := (.branch false t158511 [(2,t158512),(6,t158513)])
theorem t119205_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,0,6,10,4,5] [] [] t119205 = true := by
  dsimp only [t119205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158511_ok,t158512_ok,t158513_ok]
  decide +kernel
def t119204 : CertTree := (.conflictDup 2 4 8 11)
theorem t119204_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,0,6,10,4,5] [] [] t119204 = true := by
  decide +kernel
def t119203 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119203_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,0,6,10,4,5] [11] [] t119203 = true := by
  decide +kernel
def t119202 : CertTree := (.conflictDup 3 5 8 10)
theorem t119202_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,10,6,11,4,5] [] [] t119202 = true := by
  decide +kernel
def t119201 : CertTree := (.branch false t158508 [(2,t158509),(8,t158510)])
theorem t119201_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,10,6,0,4,5] [] [] t119201 = true := by
  dsimp only [t119201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158508_ok,t158509_ok,t158510_ok]
  decide +kernel
def t119200 : CertTree := (.dual 10002 [(833,p 0x5cb4a04a4e4473143188),(834,p 0x2e52504473143188)] [])
theorem t119200_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,10,6,0,4,5] [] [] t119200 = true := by
  decide +kernel
def t119199 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119199_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,10,6,0,4,5] [11] [] t119199 = true := by
  decide +kernel
def t119198 : CertTree := (.conflictDup 3 5 8 10)
theorem t119198_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,0,6,11,4,5] [] [] t119198 = true := by
  decide +kernel
def t119197 : CertTree := (.conflictDup 4 6 6 8)
theorem t119197_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,11,6,0,4,5] [] [] t119197 = true := by
  decide +kernel
def t119196 : CertTree := (.dual 10002 [(1429,p 0x5cb4a0890730739439c8),(1428,p 0x94a439ce)] [])
theorem t119196_ok : checkTreeNode 12 85 12 [1,2,11,8,7,10,0,6,0,4,5] [] [] t119196 = true := by
  decide +kernel
def t119195 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119195_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,0,6,0,4,5] [11] [] t119195 = true := by
  decide +kernel
def t119194 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t119194_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,8,6,11,4,5] [] [] t119194 = true := by
  decide +kernel
def t119193 : CertTree := (.conflictDup 3 5 5 7)
theorem t119193_ok : checkTreeNode 12 85 12 [1,2,0,7,11,10,8,6,0,4,5] [] [] t119193 = true := by
  decide +kernel
def t119192 : CertTree := (.conflictDup 0 3 6 8)
theorem t119192_ok : checkTreeNode 12 85 12 [1,2,11,7,0,10,8,6,0,4,5] [] [] t119192 = true := by
  decide +kernel
def t119191 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119191_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,8,6,0,4,5] [11] [] t119191 = true := by
  decide +kernel
def t119190 : CertTree := (.conflictDup 3 5 7 9)
theorem t119190_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,8,6,11,4,5] [] [] t119190 = true := by
  decide +kernel
def t119189 : CertTree := (.branch false t158505 [(2,t158506),(8,t158507)])
theorem t119189_ok : checkTreeNode 12 85 12 [1,2,0,7,10,11,8,6,0,4,5] [] [] t119189 = true := by
  dsimp only [t119189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158505_ok,t158506_ok,t158507_ok]
  decide +kernel
def t119188 : CertTree := (.conflictDup 0 3 6 8)
theorem t119188_ok : checkTreeNode 12 85 12 [1,2,11,7,10,0,8,6,0,4,5] [] [] t119188 = true := by
  decide +kernel
def t119187 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119187_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,8,6,0,4,5] [11] [] t119187 = true := by
  decide +kernel
def t119186 : CertTree := (.conflictDup 5 7 8 11)
theorem t119186_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,11,6,10,4,5] [] [] t119186 = true := by
  decide +kernel
def t119185 : CertTree := (.conflictDup 4 6 8 11)
theorem t119185_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,0,6,10,4,5] [] [] t119185 = true := by
  decide +kernel
def t119184 : CertTree := (.conflictDup 0 3 8 10)
theorem t119184_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,0,6,10,4,5] [] [] t119184 = true := by
  decide +kernel
def t119183 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119183_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,0,6,10,4,5] [11] [] t119183 = true := by
  decide +kernel
def t119182 : CertTree := (.branch false t158502 [(2,t158503),(4,t158504)])
theorem t119182_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,10,6,11,4,5] [] [] t119182 = true := by
  dsimp only [t119182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158502_ok,t158503_ok,t158504_ok]
  decide +kernel
def t119181 : CertTree := (.conflictDup 3 5 5 7)
theorem t119181_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,10,6,0,4,5] [] [] t119181 = true := by
  decide +kernel
def t119180 : CertTree := (.conflictDup 2 4 5 7)
theorem t119180_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,10,6,0,4,5] [] [] t119180 = true := by
  decide +kernel
def t119179 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119179_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,10,6,0,4,5] [11] [] t119179 = true := by
  decide +kernel
def t119178 : CertTree := (.conflictDup 3 5 7 9)
theorem t119178_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,0,6,11,4,5] [] [] t119178 = true := by
  decide +kernel
def t119177 : CertTree := (.conflictDup 3 5 6 8)
theorem t119177_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,11,6,0,4,5] [] [] t119177 = true := by
  decide +kernel
def t119176 : CertTree := (.conflictDup 2 4 4 6)
theorem t119176_ok : checkTreeNode 12 85 12 [1,2,11,7,10,8,0,6,0,4,5] [] [] t119176 = true := by
  decide +kernel
def t119175 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119175_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,0,6,0,4,5] [11] [] t119175 = true := by
  decide +kernel
def t119174 : CertTree := (.branch false t158499 [(2,t158500),(5,t158501)])
theorem t119174_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,11,6,10,4,5] [] [] t119174 = true := by
  dsimp only [t119174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158499_ok,t158500_ok,t158501_ok]
  decide +kernel
def t119173 : CertTree := (.conflictDup 4 6 8 11)
theorem t119173_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,0,6,10,4,5] [] [] t119173 = true := by
  decide +kernel
def t119172 : CertTree := (.conflictDup 0 3 8 10)
theorem t119172_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,0,6,10,4,5] [] [] t119172 = true := by
  decide +kernel
def t119171 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119171_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,0,6,10,4,5] [11] [] t119171 = true := by
  decide +kernel
def t119170 : CertTree := (.conflictDup 3 5 8 10)
theorem t119170_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,10,6,11,4,5] [] [] t119170 = true := by
  decide +kernel
def t119169 : CertTree := (.branch false t158496 [(2,t158497),(8,t158498)])
theorem t119169_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,10,6,0,4,5] [] [] t119169 = true := by
  dsimp only [t119169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158496_ok,t158497_ok,t158498_ok]
  decide +kernel
def t119168 : CertTree := (.dual 10002 [(833,p 0x5cb4a04a4e4473143188),(834,p 0x2e52504473143188)] [])
theorem t119168_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,10,6,0,4,5] [] [] t119168 = true := by
  decide +kernel
def t119167 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119167_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,10,6,0,4,5] [11] [] t119167 = true := by
  decide +kernel
def t119166 : CertTree := (.conflictDup 3 5 8 10)
theorem t119166_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,0,6,11,4,5] [] [] t119166 = true := by
  decide +kernel
def t119165 : CertTree := (.branch false t158493 [(2,t158494),(8,t158495)])
theorem t119165_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,11,6,0,4,5] [] [] t119165 = true := by
  dsimp only [t119165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158493_ok,t158494_ok,t158495_ok]
  decide +kernel
def t119164 : CertTree := (.conflictDup 2 4 4 6)
theorem t119164_ok : checkTreeNode 12 85 12 [1,2,11,7,8,10,0,6,0,4,5] [] [] t119164 = true := by
  decide +kernel
def t119163 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119163_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,0,6,0,4,5] [11] [] t119163 = true := by
  decide +kernel
def t81282 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t81282_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,7,6,10,4,5] [] [] t81282 = true := by
  decide +kernel
def t81281 : CertTree := (.branch false t119287 [(2,t119288),(3,t119289),(8,t119290)])
theorem t81281_ok : checkTreeNode 12 85 11 [1,2,0,0,10,8,7,6,0,4,5] [] [] t81281 = true := by
  dsimp only [t81281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119287_ok,t119288_ok,t119289_ok,t119290_ok]
  decide +kernel
def t81280 : CertTree := (.branch false t119283 [(2,t119284),(4,t119285),(8,t119286)])
theorem t81280_ok : checkTreeNode 12 85 11 [1,2,0,10,0,8,7,6,0,4,5] [] [] t81280 = true := by
  dsimp only [t81280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119283_ok,t119284_ok,t119285_ok,t119286_ok]
  decide +kernel
def t81279 : CertTree := (.conflictDup 0 3 6 8)
theorem t81279_ok : checkTreeNode 12 85 11 [1,2,10,0,0,8,7,6,0,4,5] [] [] t81279 = true := by
  decide +kernel
def t81278 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t81278_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,7,6,0,4,5] [10] [] t81278 = true := by
  decide +kernel
def t81277 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t81277_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,6,10,4,5] [] [] t81277 = true := by
  decide +kernel
def t81276 : CertTree := (.branch false t119279 [(2,t119280),(3,t119281),(8,t119282)])
theorem t81276_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,7,6,0,4,5] [] [] t81276 = true := by
  dsimp only [t81276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119279_ok,t119280_ok,t119281_ok,t119282_ok]
  decide +kernel
def t81275 : CertTree := (.branch false t119275 [(2,t119276),(5,t119277),(8,t119278)])
theorem t81275_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,7,6,0,4,5] [] [] t81275 = true := by
  dsimp only [t81275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119275_ok,t119276_ok,t119277_ok,t119278_ok]
  decide +kernel
def t81274 : CertTree := (.conflictDup 0 3 6 8)
theorem t81274_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,7,6,0,4,5] [] [] t81274 = true := by
  decide +kernel
def t81273 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81273_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,6,0,4,5] [10] [] t81273 = true := by
  decide +kernel
def t81272 : CertTree := (.dual 10003 [(357,p 0x9a231482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t81272_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,7,6,10,4,5] [] [] t81272 = true := by
  decide +kernel
def t81271 : CertTree := (.branch false t119271 [(2,t119272),(4,t119273),(8,t119274)])
theorem t81271_ok : checkTreeNode 12 85 11 [1,2,0,8,0,10,7,6,0,4,5] [] [] t81271 = true := by
  dsimp only [t81271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119271_ok,t119272_ok,t119273_ok,t119274_ok]
  decide +kernel
def t81270 : CertTree := (.branch false t119267 [(2,t119268),(5,t119269),(8,t119270)])
theorem t81270_ok : checkTreeNode 12 85 11 [1,2,0,8,10,0,7,6,0,4,5] [] [] t81270 = true := by
  dsimp only [t81270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119267_ok,t119268_ok,t119269_ok,t119270_ok]
  decide +kernel
def t81269 : CertTree := (.conflictDup 0 3 6 8)
theorem t81269_ok : checkTreeNode 12 85 11 [1,2,10,8,0,0,7,6,0,4,5] [] [] t81269 = true := by
  decide +kernel
def t81268 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81268_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,7,6,0,4,5] [10] [] t81268 = true := by
  decide +kernel
def t81267 : CertTree := (.conflictDup 6 8 8 10)
theorem t81267_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,8,6,10,4,5] [] [] t81267 = true := by
  decide +kernel
def t81266 : CertTree := (.branch false t119263 [(2,t119264),(3,t119265),(8,t119266)])
theorem t81266_ok : checkTreeNode 12 85 11 [1,2,0,0,10,7,8,6,0,4,5] [] [] t81266 = true := by
  dsimp only [t81266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119263_ok,t119264_ok,t119265_ok,t119266_ok]
  decide +kernel
def t81265 : CertTree := (.branch false t119259 [(2,t119260),(4,t119261),(8,t119262)])
theorem t81265_ok : checkTreeNode 12 85 11 [1,2,0,10,0,7,8,6,0,4,5] [] [] t81265 = true := by
  dsimp only [t81265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119259_ok,t119260_ok,t119261_ok,t119262_ok]
  decide +kernel
def t81264 : CertTree := (.dual 10000 [(3333,p 0x29291a2108),(3334,p 0x2529162108),(3333,p 0x2108)] [])
theorem t81264_ok : checkTreeNode 12 85 11 [1,2,10,0,0,7,8,6,0,4,5] [] [] t81264 = true := by
  decide +kernel
def t81263 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t81263_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,8,6,0,4,5] [10] [] t81263 = true := by
  decide +kernel
def t81262 : CertTree := (.branch false t119255 [(2,t119256),(3,t119257),(6,t119258)])
theorem t81262_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,0,6,10,4,5] [] [] t81262 = true := by
  dsimp only [t81262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119255_ok,t119256_ok,t119257_ok,t119258_ok]
  decide +kernel
def t81261 : CertTree := (.branch false t119251 [(2,t119252),(3,t119253),(8,t119254)])
theorem t81261_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,10,6,0,4,5] [] [] t81261 = true := by
  dsimp only [t81261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119251_ok,t119252_ok,t119253_ok,t119254_ok]
  decide +kernel
def t81260 : CertTree := (.branch false t119247 [(2,t119248),(6,t119249),(8,t119250)])
theorem t81260_ok : checkTreeNode 12 85 11 [1,2,0,10,8,7,0,6,0,4,5] [] [] t81260 = true := by
  dsimp only [t81260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119247_ok,t119248_ok,t119249_ok,t119250_ok]
  decide +kernel
def t81259 : CertTree := (.branch false t119243 [(3,t119244),(6,t119245),(8,t119246)])
theorem t81259_ok : checkTreeNode 12 85 11 [1,2,10,0,8,7,0,6,0,4,5] [] [] t81259 = true := by
  dsimp only [t81259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119243_ok,t119244_ok,t119245_ok,t119246_ok]
  decide +kernel
def t81258 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81258_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,0,6,0,4,5] [10] [] t81258 = true := by
  decide +kernel
def t81257 : CertTree := (.branch false t119239 [(2,t119240),(4,t119241),(6,t119242)])
theorem t81257_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,6,10,4,5] [] [] t81257 = true := by
  dsimp only [t81257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119239_ok,t119240_ok,t119241_ok,t119242_ok]
  decide +kernel
def t81256 : CertTree := (.branch false t119235 [(2,t119236),(4,t119237),(8,t119238)])
theorem t81256_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,10,6,0,4,5] [] [] t81256 = true := by
  dsimp only [t81256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119235_ok,t119236_ok,t119237_ok,t119238_ok]
  decide +kernel
def t81255 : CertTree := (.branch false t119231 [(2,t119232),(6,t119233),(8,t119234)])
theorem t81255_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,0,6,0,4,5] [] [] t81255 = true := by
  dsimp only [t81255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119231_ok,t119232_ok,t119233_ok,t119234_ok]
  decide +kernel
def t81254 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t81254_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,0,6,0,4,5] [] [] t81254 = true := by
  decide +kernel
def t81253 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81253_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,6,0,4,5] [10] [] t81253 = true := by
  decide +kernel
def t81252 : CertTree := (.conflictDup 6 8 8 10)
theorem t81252_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,6,10,4,5] [] [] t81252 = true := by
  decide +kernel
def t81251 : CertTree := (.branch false t119227 [(2,t119228),(3,t119229),(8,t119230)])
theorem t81251_ok : checkTreeNode 12 85 11 [1,2,0,0,7,10,8,6,0,4,5] [] [] t81251 = true := by
  dsimp only [t81251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119227_ok,t119228_ok,t119229_ok,t119230_ok]
  decide +kernel
def t81250 : CertTree := (.branch false t119223 [(2,t119224),(5,t119225),(8,t119226)])
theorem t81250_ok : checkTreeNode 12 85 11 [1,2,0,10,7,0,8,6,0,4,5] [] [] t81250 = true := by
  dsimp only [t81250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119223_ok,t119224_ok,t119225_ok,t119226_ok]
  decide +kernel
def t81249 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t81249_ok : checkTreeNode 12 85 11 [1,2,10,0,7,0,8,6,0,4,5] [] [] t81249 = true := by
  decide +kernel
def t81248 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81248_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,6,0,4,5] [10] [] t81248 = true := by
  decide +kernel
def t81247 : CertTree := (.branch false t119219 [(2,t119220),(3,t119221),(6,t119222)])
theorem t81247_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,0,6,10,4,5] [] [] t81247 = true := by
  dsimp only [t81247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119219_ok,t119220_ok,t119221_ok,t119222_ok]
  decide +kernel
def t81246 : CertTree := (.branch false t119215 [(2,t119216),(3,t119217),(8,t119218)])
theorem t81246_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,10,6,0,4,5] [] [] t81246 = true := by
  dsimp only [t81246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119215_ok,t119216_ok,t119217_ok,t119218_ok]
  decide +kernel
def t81245 : CertTree := (.branch false t119211 [(2,t119212),(6,t119213),(8,t119214)])
theorem t81245_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,0,6,0,4,5] [] [] t81245 = true := by
  dsimp only [t81245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119211_ok,t119212_ok,t119213_ok,t119214_ok]
  decide +kernel
def t81244 : CertTree := (.branch false t119207 [(3,t119208),(6,t119209),(8,t119210)])
theorem t81244_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,0,6,0,4,5] [] [] t81244 = true := by
  dsimp only [t81244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119207_ok,t119208_ok,t119209_ok,t119210_ok]
  decide +kernel
def t81243 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81243_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,0,6,0,4,5] [10] [] t81243 = true := by
  decide +kernel
def t81242 : CertTree := (.branch false t119203 [(2,t119204),(5,t119205),(6,t119206)])
theorem t81242_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,0,6,10,4,5] [] [] t81242 = true := by
  dsimp only [t81242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119203_ok,t119204_ok,t119205_ok,t119206_ok]
  decide +kernel
def t81241 : CertTree := (.branch false t119199 [(2,t119200),(5,t119201),(8,t119202)])
theorem t81241_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,10,6,0,4,5] [] [] t81241 = true := by
  dsimp only [t81241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119199_ok,t119200_ok,t119201_ok,t119202_ok]
  decide +kernel
def t81240 : CertTree := (.branch false t119195 [(2,t119196),(6,t119197),(8,t119198)])
theorem t81240_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,0,6,0,4,5] [] [] t81240 = true := by
  dsimp only [t81240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119195_ok,t119196_ok,t119197_ok,t119198_ok]
  decide +kernel
def t81239 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t81239_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,0,6,0,4,5] [] [] t81239 = true := by
  decide +kernel
def t81238 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81238_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,0,6,0,4,5] [10] [] t81238 = true := by
  decide +kernel
def t81237 : CertTree := (.conflictDup 6 8 8 10)
theorem t81237_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,8,6,10,4,5] [] [] t81237 = true := by
  decide +kernel
def t81236 : CertTree := (.branch false t119191 [(2,t119192),(4,t119193),(8,t119194)])
theorem t81236_ok : checkTreeNode 12 85 11 [1,2,0,7,0,10,8,6,0,4,5] [] [] t81236 = true := by
  dsimp only [t81236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119191_ok,t119192_ok,t119193_ok,t119194_ok]
  decide +kernel
def t81235 : CertTree := (.branch false t119187 [(2,t119188),(5,t119189),(8,t119190)])
theorem t81235_ok : checkTreeNode 12 85 11 [1,2,0,7,10,0,8,6,0,4,5] [] [] t81235 = true := by
  dsimp only [t81235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119187_ok,t119188_ok,t119189_ok,t119190_ok]
  decide +kernel
def t81234 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t81234_ok : checkTreeNode 12 85 11 [1,2,10,7,0,0,8,6,0,4,5] [] [] t81234 = true := by
  decide +kernel
def t81233 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81233_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,8,6,0,4,5] [10] [] t81233 = true := by
  decide +kernel
def t81232 : CertTree := (.branch false t119183 [(2,t119184),(4,t119185),(6,t119186)])
theorem t81232_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,0,6,10,4,5] [] [] t81232 = true := by
  dsimp only [t81232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119183_ok,t119184_ok,t119185_ok,t119186_ok]
  decide +kernel
def t81231 : CertTree := (.branch false t119179 [(2,t119180),(4,t119181),(8,t119182)])
theorem t81231_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,10,6,0,4,5] [] [] t81231 = true := by
  dsimp only [t81231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119179_ok,t119180_ok,t119181_ok,t119182_ok]
  decide +kernel
def t81230 : CertTree := (.branch false t119175 [(2,t119176),(6,t119177),(8,t119178)])
theorem t81230_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,0,6,0,4,5] [] [] t81230 = true := by
  dsimp only [t81230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119175_ok,t119176_ok,t119177_ok,t119178_ok]
  decide +kernel
def t81229 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t81229_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,0,6,0,4,5] [] [] t81229 = true := by
  decide +kernel
def t81228 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81228_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,0,6,0,4,5] [10] [] t81228 = true := by
  decide +kernel
def t81227 : CertTree := (.branch false t119171 [(2,t119172),(5,t119173),(6,t119174)])
theorem t81227_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,0,6,10,4,5] [] [] t81227 = true := by
  dsimp only [t81227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119171_ok,t119172_ok,t119173_ok,t119174_ok]
  decide +kernel
def t81226 : CertTree := (.branch false t119167 [(2,t119168),(5,t119169),(8,t119170)])
theorem t81226_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,10,6,0,4,5] [] [] t81226 = true := by
  dsimp only [t81226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119167_ok,t119168_ok,t119169_ok,t119170_ok]
  decide +kernel
def t81225 : CertTree := (.branch false t119163 [(2,t119164),(6,t119165),(8,t119166)])
theorem t81225_ok : checkTreeNode 12 85 11 [1,2,0,7,8,10,0,6,0,4,5] [] [] t81225 = true := by
  dsimp only [t81225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119163_ok,t119164_ok,t119165_ok,t119166_ok]
  decide +kernel
def t81224 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t81224_ok : checkTreeNode 12 85 11 [1,2,10,7,8,0,0,6,0,4,5] [] [] t81224 = true := by
  decide +kernel
def t81223 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81223_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,0,6,0,4,5] [10] [] t81223 = true := by
  decide +kernel
def t45452 : CertTree := (.branch false t81278 [(2,t81279),(3,t81280),(4,t81281),(8,t81282)])
theorem t45452_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,7,6,0,4,5] [] [] t45452 = true := by
  dsimp only [t45452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81278_ok,t81279_ok,t81280_ok,t81281_ok,t81282_ok]
  decide +kernel
def t45451 : CertTree := (.branch false t81273 [(2,t81274),(3,t81275),(5,t81276),(8,t81277)])
theorem t45451_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,6,0,4,5] [] [] t45451 = true := by
  dsimp only [t45451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81273_ok,t81274_ok,t81275_ok,t81276_ok,t81277_ok]
  decide +kernel
def t45450 : CertTree := (.branch false t81268 [(2,t81269),(4,t81270),(5,t81271),(8,t81272)])
theorem t45450_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,6,0,4,5] [] [] t45450 = true := by
  dsimp only [t45450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81268_ok,t81269_ok,t81270_ok,t81271_ok,t81272_ok]
  decide +kernel
def t45449 : CertTree := (.branch false t81263 [(2,t81264),(3,t81265),(4,t81266),(8,t81267)])
theorem t45449_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,6,0,4,5] [] [] t45449 = true := by
  dsimp only [t45449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81263_ok,t81264_ok,t81265_ok,t81266_ok,t81267_ok]
  decide +kernel
def t45448 : CertTree := (.branch false t81258 [(2,t81259),(3,t81260),(6,t81261),(8,t81262)])
theorem t45448_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,6,0,4,5] [] [] t45448 = true := by
  dsimp only [t45448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81258_ok,t81259_ok,t81260_ok,t81261_ok,t81262_ok]
  decide +kernel
def t45447 : CertTree := (.branch false t81253 [(2,t81254),(4,t81255),(6,t81256),(8,t81257)])
theorem t45447_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,6,0,4,5] [] [] t45447 = true := by
  dsimp only [t45447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81253_ok,t81254_ok,t81255_ok,t81256_ok,t81257_ok]
  decide +kernel
def t45446 : CertTree := (.branch false t81248 [(2,t81249),(3,t81250),(5,t81251),(8,t81252)])
theorem t45446_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,6,0,4,5] [] [] t45446 = true := by
  dsimp only [t45446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81248_ok,t81249_ok,t81250_ok,t81251_ok,t81252_ok]
  decide +kernel
def t45445 : CertTree := (.branch false t81243 [(2,t81244),(3,t81245),(6,t81246),(8,t81247)])
theorem t45445_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,6,0,4,5] [] [] t45445 = true := by
  dsimp only [t45445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81243_ok,t81244_ok,t81245_ok,t81246_ok,t81247_ok]
  decide +kernel
def t45444 : CertTree := (.branch false t81238 [(2,t81239),(5,t81240),(6,t81241),(8,t81242)])
theorem t45444_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,6,0,4,5] [] [] t45444 = true := by
  dsimp only [t45444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81238_ok,t81239_ok,t81240_ok,t81241_ok,t81242_ok]
  decide +kernel
def t45443 : CertTree := (.branch false t81233 [(2,t81234),(4,t81235),(5,t81236),(8,t81237)])
theorem t45443_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,6,0,4,5] [] [] t45443 = true := by
  dsimp only [t45443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81233_ok,t81234_ok,t81235_ok,t81236_ok,t81237_ok]
  decide +kernel
def t45442 : CertTree := (.branch false t81228 [(2,t81229),(4,t81230),(6,t81231),(8,t81232)])
theorem t45442_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,6,0,4,5] [] [] t45442 = true := by
  dsimp only [t45442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81228_ok,t81229_ok,t81230_ok,t81231_ok,t81232_ok]
  decide +kernel
def t45441 : CertTree := (.branch false t81223 [(2,t81224),(5,t81225),(6,t81226),(8,t81227)])
theorem t45441_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,6,0,4,5] [] [] t45441 = true := by
  dsimp only [t45441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81223_ok,t81224_ok,t81225_ok,t81226_ok,t81227_ok]
  decide +kernel
def t23144 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t23144_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,6,8,4,5] [] [] t23144 = true := by
  decide +kernel
def t23143 : CertTree := (.advance 9 11 t45452)
theorem t23143_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,6,0,4,5] [] [] t23143 = true := by
  dsimp only [t23143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45452_ok]
  decide +kernel
def t23142 : CertTree := (.advance 9 11 t45451)
theorem t23142_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,6,0,4,5] [] [] t23142 = true := by
  dsimp only [t23142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45451_ok]
  decide +kernel
def t23141 : CertTree := (.advance 9 11 t45450)
theorem t23141_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,6,0,4,5] [] [] t23141 = true := by
  dsimp only [t23141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45450_ok]
  decide +kernel
def t23140 : CertTree := (.dual 4 [(1,p 0x5c94a06962108),(3,p 0x6962108)] [])
theorem t23140_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,6,0,4,5] [] [] t23140 = true := by
  decide +kernel
def t23139 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t23139_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,6,0,4,5] [8] [] t23139 = true := by
  decide +kernel
def t23138 : CertTree := (.dual 10000 [(3333,p 0x2239cc34b1c318818c2),(3334,p 0x2108)] [])
theorem t23138_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,6,8,4,5] [] [] t23138 = true := by
  decide +kernel
def t23137 : CertTree := (.advance 9 11 t45449)
theorem t23137_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,6,0,4,5] [] [] t23137 = true := by
  dsimp only [t23137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45449_ok]
  decide +kernel
def t23136 : CertTree := (.advance 9 11 t45448)
theorem t23136_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,6,0,4,5] [] [] t23136 = true := by
  dsimp only [t23136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45448_ok]
  decide +kernel
def t23135 : CertTree := (.advance 9 11 t45447)
theorem t23135_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,6,0,4,5] [] [] t23135 = true := by
  dsimp only [t23135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45447_ok]
  decide +kernel
def t23134 : CertTree := (.dual 10002 [(1429,p 0xb9494111ce61a58841842082102),(2857,p 0x4a521ce7162108),(2857,p 0x739c294a)] [])
theorem t23134_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,6,0,4,5] [] [] t23134 = true := by
  decide +kernel
def t23133 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23133_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,6,0,4,5] [8] [] t23133 = true := by
  decide +kernel
def t23132 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t23132_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,6,8,4,5] [] [] t23132 = true := by
  decide +kernel
def t23131 : CertTree := (.advance 9 11 t45446)
theorem t23131_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,6,0,4,5] [] [] t23131 = true := by
  dsimp only [t23131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45446_ok]
  decide +kernel
def t23130 : CertTree := (.advance 9 11 t45445)
theorem t23130_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,6,0,4,5] [] [] t23130 = true := by
  dsimp only [t23130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45445_ok]
  decide +kernel
def t23129 : CertTree := (.advance 9 11 t45444)
theorem t23129_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,6,0,4,5] [] [] t23129 = true := by
  dsimp only [t23129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45444_ok]
  decide +kernel
def t23128 : CertTree := (.dual 9 [(1,p 0xb96941344831468a41852082902),(2,p 0x25291e318c)] [])
theorem t23128_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,6,0,4,5] [] [] t23128 = true := by
  decide +kernel
def t23127 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t23127_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,6,0,4,5] [8] [] t23127 = true := by
  decide +kernel
def t23126 : CertTree := (.dual 9998 [(769,p 0x2a89a31482c418820c2),(769,p 0x2279a314824418820c2),(3077,p 0x79a294a)] [])
theorem t23126_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,6,8,4,5] [] [] t23126 = true := by
  decide +kernel
def t23125 : CertTree := (.advance 9 11 t45443)
theorem t23125_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,6,0,4,5] [] [] t23125 = true := by
  dsimp only [t23125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45443_ok]
  decide +kernel
def t23124 : CertTree := (.advance 9 11 t45442)
theorem t23124_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,6,0,4,5] [] [] t23124 = true := by
  dsimp only [t23124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45442_ok]
  decide +kernel
def t23123 : CertTree := (.advance 9 11 t45441)
theorem t23123_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,6,0,4,5] [] [] t23123 = true := by
  dsimp only [t23123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45441_ok]
  decide +kernel
def t23122 : CertTree := (.dual 10000 [(64,p 0xb96941344f18a40c51852882942),(1019,p 0x2e5a504d13c62902946),(63,p 0x2e4a504d13c62902946),(128,p 0x1725282289e2948),(382,p 0x2d292279a2948),(446,p 0x94a479a314a),(382,p 0x79a294a)] [])
theorem t23122_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,6,0,4,5] [] [] t23122 = true := by
  decide +kernel
def t23121 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t23121_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,6,0,4,5] [8] [] t23121 = true := by
  decide +kernel
def t11202 : CertTree := (.branch false t23139 [(2,t23140),(3,t23141),(4,t23142),(5,t23143),(8,t23144)])
theorem t11202_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,6,0,4,5] [] [] t11202 = true := by
  dsimp only [t11202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23139_ok,t23140_ok,t23141_ok,t23142_ok,t23143_ok,t23144_ok]
  decide +kernel
def t11201 : CertTree := (.branch false t23133 [(2,t23134),(3,t23135),(4,t23136),(6,t23137),(8,t23138)])
theorem t11201_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,6,0,4,5] [] [] t11201 = true := by
  dsimp only [t11201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23133_ok,t23134_ok,t23135_ok,t23136_ok,t23137_ok,t23138_ok]
  decide +kernel
def t11200 : CertTree := (.branch false t23127 [(2,t23128),(3,t23129),(5,t23130),(6,t23131),(8,t23132)])
theorem t11200_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,6,0,4,5] [] [] t11200 = true := by
  dsimp only [t11200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23127_ok,t23128_ok,t23129_ok,t23130_ok,t23131_ok,t23132_ok]
  decide +kernel
def t11199 : CertTree := (.branch false t23121 [(2,t23122),(4,t23123),(5,t23124),(6,t23125),(8,t23126)])
theorem t11199_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,6,0,4,5] [] [] t11199 = true := by
  dsimp only [t11199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23121_ok,t23122_ok,t23123_ok,t23124_ok,t23125_ok,t23126_ok]
  decide +kernel
end Pure12L85
