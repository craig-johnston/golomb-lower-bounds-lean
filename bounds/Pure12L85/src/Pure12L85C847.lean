import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t196592 : CertTree := (.conflictDup 5 7 8 11)
theorem t196592_ok : checkTreeNode 12 85 14 [1,7,0,11,5,10,9,3,13,4,2] [] [] t196592 = true := by
  decide +kernel
def t196591 : CertTree := (.conflictDup 2 4 4 7)
theorem t196591_ok : checkTreeNode 12 85 14 [1,7,13,11,5,10,9,3,0,4,2] [] [] t196591 = true := by
  decide +kernel
def t196590 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196590_ok : checkTreeNode 12 85 14 [1,7,0,11,5,10,9,3,0,4,2] [13] [] t196590 = true := by
  decide +kernel
def t196589 : CertTree := (.conflictDup 5 7 7 10)
theorem t196589_ok : checkTreeNode 12 85 14 [1,7,0,10,5,11,9,3,13,4,2] [] [] t196589 = true := by
  decide +kernel
def t196588 : CertTree := (.conflictDup 2 4 5 8)
theorem t196588_ok : checkTreeNode 12 85 14 [1,7,13,10,5,11,9,3,0,4,2] [] [] t196588 = true := by
  decide +kernel
def t196587 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196587_ok : checkTreeNode 12 85 14 [1,7,0,10,5,11,9,3,0,4,2] [13] [] t196587 = true := by
  decide +kernel
def t196586 : CertTree := (.conflictDup 0 3 8 11)
theorem t196586_ok : checkTreeNode 12 85 14 [1,7,11,10,5,0,9,3,13,4,2] [] [] t196586 = true := by
  decide +kernel
def t196585 : CertTree := (.conflictDup 1 3 4 6)
theorem t196585_ok : checkTreeNode 12 85 14 [1,7,11,10,5,13,9,3,0,4,2] [] [] t196585 = true := by
  decide +kernel
def t196584 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196584_ok : checkTreeNode 12 85 14 [1,7,11,10,5,0,9,3,0,4,2] [13] [] t196584 = true := by
  decide +kernel
def t196583 : CertTree := (.conflictDup 1 3 8 10)
theorem t196583_ok : checkTreeNode 12 85 14 [1,7,10,0,5,11,9,3,13,4,2] [] [] t196583 = true := by
  decide +kernel
def t196582 : CertTree := (.conflictDup 2 4 5 8)
theorem t196582_ok : checkTreeNode 12 85 14 [1,7,10,13,5,11,9,3,0,4,2] [] [] t196582 = true := by
  decide +kernel
def t196581 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196581_ok : checkTreeNode 12 85 14 [1,7,10,0,5,11,9,3,0,4,2] [13] [] t196581 = true := by
  decide +kernel
def t196580 : CertTree := (.conflictDup 1 3 8 10)
theorem t196580_ok : checkTreeNode 12 85 14 [1,7,10,11,5,0,9,3,13,4,2] [] [] t196580 = true := by
  decide +kernel
def t196579 : CertTree := (.conflictDup 0 3 4 6)
theorem t196579_ok : checkTreeNode 12 85 14 [1,7,10,11,5,13,9,3,0,4,2] [] [] t196579 = true := by
  decide +kernel
def t196578 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196578_ok : checkTreeNode 12 85 14 [1,7,10,11,5,0,9,3,0,4,2] [13] [] t196578 = true := by
  decide +kernel
def t196577 : CertTree := (.conflictDup 1 3 7 10)
theorem t196577_ok : checkTreeNode 12 85 14 [1,11,9,5,0,8,7,3,13,4,2] [] [] t196577 = true := by
  decide +kernel
def t196576 : CertTree := (.conflictDup 3 5 5 8)
theorem t196576_ok : checkTreeNode 12 85 14 [1,11,9,5,13,8,7,3,0,4,2] [] [] t196576 = true := by
  decide +kernel
def t196575 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196575_ok : checkTreeNode 12 85 14 [1,11,9,5,0,8,7,3,0,4,2] [13] [] t196575 = true := by
  decide +kernel
def t196574 : CertTree := (.conflictDup 3 5 8 10)
theorem t196574_ok : checkTreeNode 12 85 14 [1,8,0,5,12,11,7,3,13,4,2] [] [] t196574 = true := by
  decide +kernel
def t196573 : CertTree := (.conflictDup 1 3 5 8)
theorem t196573_ok : checkTreeNode 12 85 14 [1,8,13,5,12,11,7,3,0,4,2] [] [] t196573 = true := by
  decide +kernel
def t196572 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196572_ok : checkTreeNode 12 85 14 [1,8,0,5,12,11,7,3,0,4,2] [13] [] t196572 = true := by
  decide +kernel
def t196571 : CertTree := (.conflictDup 5 7 8 11)
theorem t196571_ok : checkTreeNode 12 85 14 [1,8,0,5,11,12,7,3,13,4,2] [] [] t196571 = true := by
  decide +kernel
def t196570 : CertTree := (.conflictDup 0 3 5 8)
theorem t196570_ok : checkTreeNode 12 85 14 [1,8,13,5,11,12,7,3,0,4,2] [] [] t196570 = true := by
  decide +kernel
def t196569 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196569_ok : checkTreeNode 12 85 14 [1,8,0,5,11,12,7,3,0,4,2] [13] [] t196569 = true := by
  decide +kernel
def t196568 : CertTree := (.conflictDup 2 4 8 10)
theorem t196568_ok : checkTreeNode 12 85 14 [1,8,12,5,11,0,7,3,13,4,2] [] [] t196568 = true := by
  decide +kernel
def t196567 : CertTree := (.conflictDup 1 3 5 7)
theorem t196567_ok : checkTreeNode 12 85 14 [1,8,12,5,11,13,7,3,0,4,2] [] [] t196567 = true := by
  decide +kernel
def t196566 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196566_ok : checkTreeNode 12 85 14 [1,8,12,5,11,0,7,3,0,4,2] [13] [] t196566 = true := by
  decide +kernel
def t196565 : CertTree := (.conflictDup 1 3 8 11)
theorem t196565_ok : checkTreeNode 12 85 14 [1,8,11,5,12,0,7,3,13,4,2] [] [] t196565 = true := by
  decide +kernel
def t196564 : CertTree := (.conflictDup 0 3 5 7)
theorem t196564_ok : checkTreeNode 12 85 14 [1,8,11,5,12,13,7,3,0,4,2] [] [] t196564 = true := by
  decide +kernel
def t196563 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196563_ok : checkTreeNode 12 85 14 [1,8,11,5,12,0,7,3,0,4,2] [13] [] t196563 = true := by
  decide +kernel
def t196562 : CertTree := (.conflictDup 4 6 8 11)
theorem t196562_ok : checkTreeNode 12 85 14 [1,9,0,5,12,7,8,3,13,4,2] [] [] t196562 = true := by
  decide +kernel
def t196561 : CertTree := (.conflictDup 2 4 5 8)
theorem t196561_ok : checkTreeNode 12 85 14 [1,9,13,5,12,7,8,3,0,4,2] [] [] t196561 = true := by
  decide +kernel
def t196560 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196560_ok : checkTreeNode 12 85 14 [1,9,0,5,12,7,8,3,0,4,2] [13] [] t196560 = true := by
  decide +kernel
def t196559 : CertTree := (.conflictDup 2 4 8 10)
theorem t196559_ok : checkTreeNode 12 85 14 [1,9,12,5,0,7,8,3,13,4,2] [] [] t196559 = true := by
  decide +kernel
def t196558 : CertTree := (.conflictDup 3 5 5 8)
theorem t196558_ok : checkTreeNode 12 85 14 [1,9,12,5,13,7,8,3,0,4,2] [] [] t196558 = true := by
  decide +kernel
def t196557 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196557_ok : checkTreeNode 12 85 14 [1,9,12,5,0,7,8,3,0,4,2] [13] [] t196557 = true := by
  decide +kernel
def t176503 : CertTree := (.conflictDup 1 3 8 10)
theorem t176503_ok : checkTreeNode 12 85 13 [1,9,7,0,5,0,8,3,12,4,2] [] [] t176503 = true := by
  decide +kernel
def t176502 : CertTree := (.conflictDup 0 3 4 6)
theorem t176502_ok : checkTreeNode 12 85 13 [1,9,7,0,5,12,8,3,0,4,2] [] [] t176502 = true := by
  decide +kernel
def t176501 : CertTree := (.conflictDup 0 3 3 5)
theorem t176501_ok : checkTreeNode 12 85 13 [1,9,7,12,5,0,8,3,0,4,2] [] [] t176501 = true := by
  decide +kernel
def t176500 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176500_ok : checkTreeNode 12 85 13 [1,9,7,0,5,0,8,3,0,4,2] [12] [] t176500 = true := by
  decide +kernel
def t176499 : CertTree := (.conflictDup 1 3 8 10)
theorem t176499_ok : checkTreeNode 12 85 13 [1,9,7,0,5,8,11,3,12,4,2] [] [] t176499 = true := by
  decide +kernel
def t176498 : CertTree := (.conflictDup 2 4 5 7)
theorem t176498_ok : checkTreeNode 12 85 13 [1,9,7,12,5,8,11,3,0,4,2] [] [] t176498 = true := by
  decide +kernel
def t176497 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t176497_ok : checkTreeNode 12 85 13 [1,9,7,0,5,8,11,3,0,4,2] [12] [] t176497 = true := by
  decide +kernel
def t176496 : CertTree := (.branch false t196590 [(2,t196591),(8,t196592)])
theorem t176496_ok : checkTreeNode 12 85 13 [1,7,0,11,5,10,9,3,0,4,2] [] [] t176496 = true := by
  dsimp only [t176496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196590_ok,t196591_ok,t196592_ok]
  decide +kernel
def t176495 : CertTree := (.branch false t196587 [(2,t196588),(8,t196589)])
theorem t176495_ok : checkTreeNode 12 85 13 [1,7,0,10,5,11,9,3,0,4,2] [] [] t176495 = true := by
  dsimp only [t176495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196587_ok,t196588_ok,t196589_ok]
  decide +kernel
def t176494 : CertTree := (.branch false t196584 [(5,t196585),(8,t196586)])
theorem t176494_ok : checkTreeNode 12 85 13 [1,7,11,10,5,0,9,3,0,4,2] [] [] t176494 = true := by
  dsimp only [t176494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196584_ok,t196585_ok,t196586_ok]
  decide +kernel
def t176493 : CertTree := (.branch false t196581 [(3,t196582),(8,t196583)])
theorem t176493_ok : checkTreeNode 12 85 13 [1,7,10,0,5,11,9,3,0,4,2] [] [] t176493 = true := by
  dsimp only [t176493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196581_ok,t196582_ok,t196583_ok]
  decide +kernel
def t176492 : CertTree := (.branch false t196578 [(5,t196579),(8,t196580)])
theorem t176492_ok : checkTreeNode 12 85 13 [1,7,10,11,5,0,9,3,0,4,2] [] [] t176492 = true := by
  dsimp only [t176492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196578_ok,t196579_ok,t196580_ok]
  decide +kernel
def t176491 : CertTree := (.conflictDup 3 5 8 10)
theorem t176491_ok : checkTreeNode 12 85 13 [1,7,0,11,5,9,10,3,12,4,2] [] [] t176491 = true := by
  decide +kernel
def t176490 : CertTree := (.conflictDup 1 3 5 7)
theorem t176490_ok : checkTreeNode 12 85 13 [1,7,12,11,5,9,10,3,0,4,2] [] [] t176490 = true := by
  decide +kernel
def t176489 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176489_ok : checkTreeNode 12 85 13 [1,7,0,11,5,9,10,3,0,4,2] [12] [] t176489 = true := by
  decide +kernel
def t176488 : CertTree := (.conflictDup 1 3 8 11)
theorem t176488_ok : checkTreeNode 12 85 13 [1,7,11,10,5,9,0,3,12,4,2] [] [] t176488 = true := by
  decide +kernel
def t176487 : CertTree := (.conflictDup 3 5 6 8)
theorem t176487_ok : checkTreeNode 12 85 13 [1,7,11,10,5,9,12,3,0,4,2] [] [] t176487 = true := by
  decide +kernel
def t176486 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176486_ok : checkTreeNode 12 85 13 [1,7,11,10,5,9,0,3,0,4,2] [12] [] t176486 = true := by
  decide +kernel
def t176485 : CertTree := (.conflictDup 0 3 8 11)
theorem t176485_ok : checkTreeNode 12 85 13 [1,7,10,11,5,9,0,3,12,4,2] [] [] t176485 = true := by
  decide +kernel
def t176484 : CertTree := (.conflictDup 2 4 5 7)
theorem t176484_ok : checkTreeNode 12 85 13 [1,7,10,11,5,9,12,3,0,4,2] [] [] t176484 = true := by
  decide +kernel
def t176483 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176483_ok : checkTreeNode 12 85 13 [1,7,10,11,5,9,0,3,0,4,2] [12] [] t176483 = true := by
  decide +kernel
def t176482 : CertTree := (.conflictDup 4 6 8 10)
theorem t176482_ok : checkTreeNode 12 85 13 [1,7,0,9,5,11,10,3,12,4,2] [] [] t176482 = true := by
  decide +kernel
def t176481 : CertTree := (.conflictDup 2 4 5 7)
theorem t176481_ok : checkTreeNode 12 85 13 [1,7,12,9,5,11,10,3,0,4,2] [] [] t176481 = true := by
  decide +kernel
def t176480 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176480_ok : checkTreeNode 12 85 13 [1,7,0,9,5,11,10,3,0,4,2] [12] [] t176480 = true := by
  decide +kernel
def t176479 : CertTree := (.conflictDup 1 3 8 11)
theorem t176479_ok : checkTreeNode 12 85 13 [1,7,11,9,5,0,10,3,12,4,2] [] [] t176479 = true := by
  decide +kernel
def t176478 : CertTree := (.conflictDup 2 5 5 8)
theorem t176478_ok : checkTreeNode 12 85 13 [1,7,11,9,5,12,10,3,0,4,2] [] [] t176478 = true := by
  decide +kernel
def t176477 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t176477_ok : checkTreeNode 12 85 13 [1,7,11,9,5,0,10,3,0,4,2] [12] [] t176477 = true := by
  decide +kernel
def t176476 : CertTree := (.conflictDup 1 3 8 11)
theorem t176476_ok : checkTreeNode 12 85 13 [1,7,11,9,5,10,0,3,12,4,2] [] [] t176476 = true := by
  decide +kernel
def t176475 : CertTree := (.conflictDup 4 6 6 8)
theorem t176475_ok : checkTreeNode 12 85 13 [1,7,11,9,5,10,12,3,0,4,2] [] [] t176475 = true := by
  decide +kernel
def t176474 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176474_ok : checkTreeNode 12 85 13 [1,7,11,9,5,10,0,3,0,4,2] [12] [] t176474 = true := by
  decide +kernel
def t176473 : CertTree := (.conflictDup 0 3 8 11)
theorem t176473_ok : checkTreeNode 12 85 13 [1,7,10,9,5,11,0,3,12,4,2] [] [] t176473 = true := by
  decide +kernel
def t176472 : CertTree := (.conflictDup 1 4 5 8)
theorem t176472_ok : checkTreeNode 12 85 13 [1,7,10,9,5,11,12,3,0,4,2] [] [] t176472 = true := by
  decide +kernel
def t176471 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176471_ok : checkTreeNode 12 85 13 [1,7,10,9,5,11,0,3,0,4,2] [12] [] t176471 = true := by
  decide +kernel
def t176470 : CertTree := (.conflictDup 1 3 8 10)
theorem t176470_ok : checkTreeNode 12 85 13 [1,7,9,0,5,10,11,3,12,4,2] [] [] t176470 = true := by
  decide +kernel
def t176469 : CertTree := (.conflictDup 2 4 5 7)
theorem t176469_ok : checkTreeNode 12 85 13 [1,7,9,12,5,10,11,3,0,4,2] [] [] t176469 = true := by
  decide +kernel
def t176468 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t176468_ok : checkTreeNode 12 85 13 [1,7,9,0,5,10,11,3,0,4,2] [12] [] t176468 = true := by
  decide +kernel
def t176467 : CertTree := (.conflictDup 1 3 8 10)
theorem t176467_ok : checkTreeNode 12 85 13 [1,7,9,10,5,0,11,3,12,4,2] [] [] t176467 = true := by
  decide +kernel
def t176466 : CertTree := (.conflictDup 1 4 5 8)
theorem t176466_ok : checkTreeNode 12 85 13 [1,7,9,10,5,12,11,3,0,4,2] [] [] t176466 = true := by
  decide +kernel
def t176465 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t176465_ok : checkTreeNode 12 85 13 [1,7,9,10,5,0,11,3,0,4,2] [12] [] t176465 = true := by
  decide +kernel
def t176464 : CertTree := (.branch false t196575 [(4,t196576),(8,t196577)])
theorem t176464_ok : checkTreeNode 12 85 13 [1,11,9,5,0,8,7,3,0,4,2] [] [] t176464 = true := by
  dsimp only [t176464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196575_ok,t196576_ok,t196577_ok]
  decide +kernel
def t176463 : CertTree := (.conflictDup 5 7 8 11)
theorem t176463_ok : checkTreeNode 12 85 13 [1,8,0,5,0,11,7,3,12,4,2] [] [] t176463 = true := by
  decide +kernel
def t176462 : CertTree := (.branch false t196572 [(2,t196573),(8,t196574)])
theorem t176462_ok : checkTreeNode 12 85 13 [1,8,0,5,12,11,7,3,0,4,2] [] [] t176462 = true := by
  dsimp only [t176462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196572_ok,t196573_ok,t196574_ok]
  decide +kernel
def t176461 : CertTree := (.conflictDup 0 3 5 8)
theorem t176461_ok : checkTreeNode 12 85 13 [1,8,12,5,0,11,7,3,0,4,2] [] [] t176461 = true := by
  decide +kernel
def t176460 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176460_ok : checkTreeNode 12 85 13 [1,8,0,5,0,11,7,3,0,4,2] [12] [] t176460 = true := by
  decide +kernel
def t176459 : CertTree := (.conflictDup 3 5 8 10)
theorem t176459_ok : checkTreeNode 12 85 13 [1,8,0,5,11,0,7,3,12,4,2] [] [] t176459 = true := by
  decide +kernel
def t176458 : CertTree := (.branch false t196569 [(2,t196570),(8,t196571)])
theorem t176458_ok : checkTreeNode 12 85 13 [1,8,0,5,11,12,7,3,0,4,2] [] [] t176458 = true := by
  dsimp only [t176458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196569_ok,t196570_ok,t196571_ok]
  decide +kernel
def t176457 : CertTree := (.branch false t196566 [(5,t196567),(8,t196568)])
theorem t176457_ok : checkTreeNode 12 85 13 [1,8,12,5,11,0,7,3,0,4,2] [] [] t176457 = true := by
  dsimp only [t176457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196566_ok,t196567_ok,t196568_ok]
  decide +kernel
def t176456 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t176456_ok : checkTreeNode 12 85 13 [1,8,0,5,11,0,7,3,0,4,2] [12] [] t176456 = true := by
  decide +kernel
def t176455 : CertTree := (.conflictDup 2 4 8 10)
theorem t176455_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,7,3,12,4,2] [] [] t176455 = true := by
  decide +kernel
def t176454 : CertTree := (.conflictDup 1 3 5 7)
theorem t176454_ok : checkTreeNode 12 85 13 [1,8,11,5,0,12,7,3,0,4,2] [] [] t176454 = true := by
  decide +kernel
def t176453 : CertTree := (.branch false t196563 [(5,t196564),(8,t196565)])
theorem t176453_ok : checkTreeNode 12 85 13 [1,8,11,5,12,0,7,3,0,4,2] [] [] t176453 = true := by
  dsimp only [t176453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196563_ok,t196564_ok,t196565_ok]
  decide +kernel
def t176452 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176452_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,7,3,0,4,2] [12] [] t176452 = true := by
  decide +kernel
def t176451 : CertTree := (.conflictDup 5 8 8 11)
theorem t176451_ok : checkTreeNode 12 85 13 [1,9,0,5,0,7,8,3,12,4,2] [] [] t176451 = true := by
  decide +kernel
def t176450 : CertTree := (.branch false t196560 [(2,t196561),(8,t196562)])
theorem t176450_ok : checkTreeNode 12 85 13 [1,9,0,5,12,7,8,3,0,4,2] [] [] t176450 = true := by
  dsimp only [t176450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196560_ok,t196561_ok,t196562_ok]
  decide +kernel
def t176449 : CertTree := (.branch false t196557 [(4,t196558),(8,t196559)])
theorem t176449_ok : checkTreeNode 12 85 13 [1,9,12,5,0,7,8,3,0,4,2] [] [] t176449 = true := by
  dsimp only [t176449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196557_ok,t196558_ok,t196559_ok]
  decide +kernel
def t176448 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176448_ok : checkTreeNode 12 85 13 [1,9,0,5,0,7,8,3,0,4,2] [12] [] t176448 = true := by
  decide +kernel
def t176447 : CertTree := (.conflictDup 4 6 8 11)
theorem t176447_ok : checkTreeNode 12 85 13 [1,8,0,5,11,7,10,3,12,4,2] [] [] t176447 = true := by
  decide +kernel
def t176446 : CertTree := (.conflictDup 1 3 5 8)
theorem t176446_ok : checkTreeNode 12 85 13 [1,8,12,5,11,7,10,3,0,4,2] [] [] t176446 = true := by
  decide +kernel
def t176445 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176445_ok : checkTreeNode 12 85 13 [1,8,0,5,11,7,10,3,0,4,2] [12] [] t176445 = true := by
  decide +kernel
def t176444 : CertTree := (.conflictDup 5 7 8 11)
theorem t176444_ok : checkTreeNode 12 85 13 [1,8,0,5,10,7,11,3,12,4,2] [] [] t176444 = true := by
  decide +kernel
def t176443 : CertTree := (.conflictDup 0 3 5 8)
theorem t176443_ok : checkTreeNode 12 85 13 [1,8,12,5,10,7,11,3,0,4,2] [] [] t176443 = true := by
  decide +kernel
def t176442 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176442_ok : checkTreeNode 12 85 13 [1,8,0,5,10,7,11,3,0,4,2] [12] [] t176442 = true := by
  decide +kernel
def t176441 : CertTree := (.conflictDup 2 4 8 10)
theorem t176441_ok : checkTreeNode 12 85 13 [1,8,11,5,10,7,0,3,12,4,2] [] [] t176441 = true := by
  decide +kernel
def t176440 : CertTree := (.conflictDup 3 5 6 8)
theorem t176440_ok : checkTreeNode 12 85 13 [1,8,11,5,10,7,12,3,0,4,2] [] [] t176440 = true := by
  decide +kernel
def t176439 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176439_ok : checkTreeNode 12 85 13 [1,8,11,5,10,7,0,3,0,4,2] [12] [] t176439 = true := by
  decide +kernel
def t143196 : CertTree := (.branch false t176500 [(3,t176501),(5,t176502),(8,t176503)])
theorem t143196_ok : checkTreeNode 12 85 12 [1,9,7,0,5,0,8,3,0,4,2] [] [] t143196 = true := by
  dsimp only [t143196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176500_ok,t176501_ok,t176502_ok,t176503_ok]
  decide +kernel
def t143195 : CertTree := (.conflictDup 0 3 8 11)
theorem t143195_ok : checkTreeNode 12 85 12 [1,9,7,0,5,8,0,3,11,4,2] [] [] t143195 = true := by
  decide +kernel
def t143194 : CertTree := (.branch false t176497 [(3,t176498),(8,t176499)])
theorem t143194_ok : checkTreeNode 12 85 12 [1,9,7,0,5,8,11,3,0,4,2] [] [] t143194 = true := by
  dsimp only [t143194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176497_ok,t176498_ok,t176499_ok]
  decide +kernel
def t143193 : CertTree := (.conflictDup 1 3 3 5)
theorem t143193_ok : checkTreeNode 12 85 12 [1,9,7,11,5,8,0,3,0,4,2] [] [] t143193 = true := by
  decide +kernel
def t143192 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143192_ok : checkTreeNode 12 85 12 [1,9,7,0,5,8,0,3,0,4,2] [11] [] t143192 = true := by
  decide +kernel
def t143191 : CertTree := (.conflictDup 1 3 8 10)
theorem t143191_ok : checkTreeNode 12 85 12 [1,8,7,0,5,0,10,3,11,4,2] [] [] t143191 = true := by
  decide +kernel
def t143190 : CertTree := (.conflictDup 0 3 4 6)
theorem t143190_ok : checkTreeNode 12 85 12 [1,8,7,0,5,11,10,3,0,4,2] [] [] t143190 = true := by
  decide +kernel
def t143189 : CertTree := (.conflictDup 0 3 3 5)
theorem t143189_ok : checkTreeNode 12 85 12 [1,8,7,11,5,0,10,3,0,4,2] [] [] t143189 = true := by
  decide +kernel
def t143188 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143188_ok : checkTreeNode 12 85 12 [1,8,7,0,5,0,10,3,0,4,2] [11] [] t143188 = true := by
  decide +kernel
def t143187 : CertTree := (.conflictDup 4 6 8 10)
theorem t143187_ok : checkTreeNode 12 85 12 [1,7,0,0,5,10,9,3,11,4,2] [] [] t143187 = true := by
  decide +kernel
def t143186 : CertTree := (.advance 6 8 t176496)
theorem t143186_ok : checkTreeNode 12 85 12 [1,7,0,11,5,10,9,3,0,4,2] [] [] t143186 = true := by
  dsimp only [t143186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176496_ok]
  decide +kernel
def t143185 : CertTree := (.conflictDup 0 3 5 7)
theorem t143185_ok : checkTreeNode 12 85 12 [1,7,11,0,5,10,9,3,0,4,2] [] [] t143185 = true := by
  decide +kernel
def t143184 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t143184_ok : checkTreeNode 12 85 12 [1,7,0,0,5,10,9,3,0,4,2] [11] [] t143184 = true := by
  decide +kernel
def t143183 : CertTree := (.conflictDup 3 5 8 10)
theorem t143183_ok : checkTreeNode 12 85 12 [1,7,0,10,5,0,9,3,11,4,2] [] [] t143183 = true := by
  decide +kernel
def t143182 : CertTree := (.advance 6 8 t176495)
theorem t143182_ok : checkTreeNode 12 85 12 [1,7,0,10,5,11,9,3,0,4,2] [] [] t143182 = true := by
  dsimp only [t143182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176495_ok]
  decide +kernel
def t143181 : CertTree := (.advance 6 8 t176494)
theorem t143181_ok : checkTreeNode 12 85 12 [1,7,11,10,5,0,9,3,0,4,2] [] [] t143181 = true := by
  dsimp only [t143181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176494_ok]
  decide +kernel
def t143180 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t143180_ok : checkTreeNode 12 85 12 [1,7,0,10,5,0,9,3,0,4,2] [11] [] t143180 = true := by
  decide +kernel
def t143179 : CertTree := (.conflictDup 1 3 8 11)
theorem t143179_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,9,3,11,4,2] [] [] t143179 = true := by
  decide +kernel
def t143178 : CertTree := (.advance 6 8 t176493)
theorem t143178_ok : checkTreeNode 12 85 12 [1,7,10,0,5,11,9,3,0,4,2] [] [] t143178 = true := by
  dsimp only [t143178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176493_ok]
  decide +kernel
def t143177 : CertTree := (.advance 6 8 t176492)
theorem t143177_ok : checkTreeNode 12 85 12 [1,7,10,11,5,0,9,3,0,4,2] [] [] t143177 = true := by
  dsimp only [t143177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176492_ok]
  decide +kernel
def t143176 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143176_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,9,3,0,4,2] [11] [] t143176 = true := by
  decide +kernel
def t143175 : CertTree := (.conflictDup 4 6 7 9)
theorem t143175_ok : checkTreeNode 12 85 12 [1,7,0,0,5,9,10,3,11,4,2] [] [] t143175 = true := by
  decide +kernel
def t143174 : CertTree := (.branch false t176489 [(2,t176490),(8,t176491)])
theorem t143174_ok : checkTreeNode 12 85 12 [1,7,0,11,5,9,10,3,0,4,2] [] [] t143174 = true := by
  dsimp only [t143174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176489_ok,t176490_ok,t176491_ok]
  decide +kernel
def t143173 : CertTree := (.conflictDup 0 3 5 7)
theorem t143173_ok : checkTreeNode 12 85 12 [1,7,11,0,5,9,10,3,0,4,2] [] [] t143173 = true := by
  decide +kernel
def t143172 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t143172_ok : checkTreeNode 12 85 12 [1,7,0,0,5,9,10,3,0,4,2] [11] [] t143172 = true := by
  decide +kernel
def t143171 : CertTree := (.conflictDup 3 5 8 10)
theorem t143171_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,0,3,11,4,2] [] [] t143171 = true := by
  decide +kernel
def t143170 : CertTree := (.conflictDup 4 6 6 8)
theorem t143170_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,11,3,0,4,2] [] [] t143170 = true := by
  decide +kernel
def t143169 : CertTree := (.branch false t176486 [(6,t176487),(8,t176488)])
theorem t143169_ok : checkTreeNode 12 85 12 [1,7,11,10,5,9,0,3,0,4,2] [] [] t143169 = true := by
  dsimp only [t143169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176486_ok,t176487_ok,t176488_ok]
  decide +kernel
def t143168 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143168_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,0,3,0,4,2] [11] [] t143168 = true := by
  decide +kernel
def t143167 : CertTree := (.conflictDup 1 3 8 11)
theorem t143167_ok : checkTreeNode 12 85 12 [1,7,10,0,5,9,0,3,11,4,2] [] [] t143167 = true := by
  decide +kernel
def t143166 : CertTree := (.conflictDup 4 6 6 8)
theorem t143166_ok : checkTreeNode 12 85 12 [1,7,10,0,5,9,11,3,0,4,2] [] [] t143166 = true := by
  decide +kernel
def t143165 : CertTree := (.branch false t176483 [(6,t176484),(8,t176485)])
theorem t143165_ok : checkTreeNode 12 85 12 [1,7,10,11,5,9,0,3,0,4,2] [] [] t143165 = true := by
  dsimp only [t143165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176483_ok,t176484_ok,t176485_ok]
  decide +kernel
def t143164 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143164_ok : checkTreeNode 12 85 12 [1,7,10,0,5,9,0,3,0,4,2] [11] [] t143164 = true := by
  decide +kernel
def t143163 : CertTree := (.conflictDup 3 5 7 9)
theorem t143163_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,10,3,11,4,2] [] [] t143163 = true := by
  decide +kernel
def t143162 : CertTree := (.branch false t176480 [(2,t176481),(8,t176482)])
theorem t143162_ok : checkTreeNode 12 85 12 [1,7,0,9,5,11,10,3,0,4,2] [] [] t143162 = true := by
  dsimp only [t143162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176480_ok,t176481_ok,t176482_ok]
  decide +kernel
def t143161 : CertTree := (.branch false t176477 [(5,t176478),(8,t176479)])
theorem t143161_ok : checkTreeNode 12 85 12 [1,7,11,9,5,0,10,3,0,4,2] [] [] t143161 = true := by
  dsimp only [t143161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176477_ok,t176478_ok,t176479_ok]
  decide +kernel
def t143160 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t143160_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,10,3,0,4,2] [11] [] t143160 = true := by
  decide +kernel
def t143159 : CertTree := (.conflictDup 4 6 8 10)
theorem t143159_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,0,3,11,4,2] [] [] t143159 = true := by
  decide +kernel
def t143158 : CertTree := (.conflictDup 3 5 6 8)
theorem t143158_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,11,3,0,4,2] [] [] t143158 = true := by
  decide +kernel
def t143157 : CertTree := (.branch false t176474 [(6,t176475),(8,t176476)])
theorem t143157_ok : checkTreeNode 12 85 12 [1,7,11,9,5,10,0,3,0,4,2] [] [] t143157 = true := by
  dsimp only [t143157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176474_ok,t176475_ok,t176476_ok]
  decide +kernel
def t143156 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143156_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,0,3,0,4,2] [11] [] t143156 = true := by
  decide +kernel
def t143155 : CertTree := (.conflictDup 1 3 8 11)
theorem t143155_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,0,3,11,4,2] [] [] t143155 = true := by
  decide +kernel
def t143154 : CertTree := (.conflictDup 3 5 6 8)
theorem t143154_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,11,3,0,4,2] [] [] t143154 = true := by
  decide +kernel
def t143153 : CertTree := (.branch false t176471 [(6,t176472),(8,t176473)])
theorem t143153_ok : checkTreeNode 12 85 12 [1,7,10,9,5,11,0,3,0,4,2] [] [] t143153 = true := by
  dsimp only [t143153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176471_ok,t176472_ok,t176473_ok]
  decide +kernel
def t143152 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t143152_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,0,3,0,4,2] [11] [] t143152 = true := by
  decide +kernel
def t143151 : CertTree := (.conflictDup 0 3 8 11)
theorem t143151_ok : checkTreeNode 12 85 12 [1,7,9,0,5,0,10,3,11,4,2] [] [] t143151 = true := by
  decide +kernel
def t143150 : CertTree := (.conflictDup 1 3 4 6)
theorem t143150_ok : checkTreeNode 12 85 12 [1,7,9,0,5,11,10,3,0,4,2] [] [] t143150 = true := by
  decide +kernel
def t143149 : CertTree := (.conflictDup 1 3 3 5)
theorem t143149_ok : checkTreeNode 12 85 12 [1,7,9,11,5,0,10,3,0,4,2] [] [] t143149 = true := by
  decide +kernel
def t143148 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143148_ok : checkTreeNode 12 85 12 [1,7,9,0,5,0,10,3,0,4,2] [11] [] t143148 = true := by
  decide +kernel
def t143147 : CertTree := (.conflictDup 0 3 8 11)
theorem t143147_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,0,3,11,4,2] [] [] t143147 = true := by
  decide +kernel
def t143146 : CertTree := (.branch false t176468 [(3,t176469),(8,t176470)])
theorem t143146_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,11,3,0,4,2] [] [] t143146 = true := by
  dsimp only [t143146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176468_ok,t176469_ok,t176470_ok]
  decide +kernel
def t143145 : CertTree := (.conflictDup 1 3 3 5)
theorem t143145_ok : checkTreeNode 12 85 12 [1,7,9,11,5,10,0,3,0,4,2] [] [] t143145 = true := by
  decide +kernel
def t143144 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143144_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,0,3,0,4,2] [11] [] t143144 = true := by
  decide +kernel
def t143143 : CertTree := (.conflictDup 0 3 8 11)
theorem t143143_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,0,3,11,4,2] [] [] t143143 = true := by
  decide +kernel
def t143142 : CertTree := (.branch false t176465 [(5,t176466),(8,t176467)])
theorem t143142_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,11,3,0,4,2] [] [] t143142 = true := by
  dsimp only [t143142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176465_ok,t176466_ok,t176467_ok]
  decide +kernel
def t143141 : CertTree := (.conflictDup 1 3 4 6)
theorem t143141_ok : checkTreeNode 12 85 12 [1,7,9,10,5,11,0,3,0,4,2] [] [] t143141 = true := by
  decide +kernel
def t143140 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t143140_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,0,3,0,4,2] [11] [] t143140 = true := by
  decide +kernel
def t143139 : CertTree := (.conflictDup 5 7 8 10)
theorem t143139_ok : checkTreeNode 12 85 12 [1,0,9,5,0,8,7,3,11,4,2] [] [] t143139 = true := by
  decide +kernel
def t143138 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25261a3082)] [])
theorem t143138_ok : checkTreeNode 12 85 12 [1,0,9,5,11,8,7,3,0,4,2] [] [] t143138 = true := by
  decide +kernel
def t143137 : CertTree := (.advance 0 2 t176464)
theorem t143137_ok : checkTreeNode 12 85 12 [1,11,9,5,0,8,7,3,0,4,2] [] [] t143137 = true := by
  dsimp only [t143137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176464_ok]
  decide +kernel
def t143136 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143136_ok : checkTreeNode 12 85 12 [1,0,9,5,0,8,7,3,0,4,2] [11] [] t143136 = true := by
  decide +kernel
def t143135 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143135_ok : checkTreeNode 12 85 12 [1,0,8,5,0,9,7,3,11,4,2] [] [] t143135 = true := by
  decide +kernel
def t143134 : CertTree := (.conflictDup 3 5 5 7)
theorem t143134_ok : checkTreeNode 12 85 12 [1,0,8,5,11,9,7,3,0,4,2] [] [] t143134 = true := by
  decide +kernel
def t143133 : CertTree := (.conflictDup 1 3 5 8)
theorem t143133_ok : checkTreeNode 12 85 12 [1,11,8,5,0,9,7,3,0,4,2] [] [] t143133 = true := by
  decide +kernel
def t143132 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143132_ok : checkTreeNode 12 85 12 [1,0,8,5,0,9,7,3,0,4,2] [11] [] t143132 = true := by
  decide +kernel
def t143131 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t143131_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,7,3,11,4,2] [] [] t143131 = true := by
  decide +kernel
def t143130 : CertTree := (.branch false t176460 [(2,t176461),(4,t176462),(8,t176463)])
theorem t143130_ok : checkTreeNode 12 85 12 [1,8,0,5,0,11,7,3,0,4,2] [] [] t143130 = true := by
  dsimp only [t143130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176460_ok,t176461_ok,t176462_ok,t176463_ok]
  decide +kernel
def t143129 : CertTree := (.branch false t176456 [(2,t176457),(5,t176458),(8,t176459)])
theorem t143129_ok : checkTreeNode 12 85 12 [1,8,0,5,11,0,7,3,0,4,2] [] [] t143129 = true := by
  dsimp only [t143129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176456_ok,t176457_ok,t176458_ok,t176459_ok]
  decide +kernel
def t143128 : CertTree := (.branch false t176452 [(4,t176453),(5,t176454),(8,t176455)])
theorem t143128_ok : checkTreeNode 12 85 12 [1,8,11,5,0,0,7,3,0,4,2] [] [] t143128 = true := by
  dsimp only [t143128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176452_ok,t176453_ok,t176454_ok,t176455_ok]
  decide +kernel
def t143127 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t143127_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,7,3,0,4,2] [11] [] t143127 = true := by
  decide +kernel
def t143126 : CertTree := (.branch false t176448 [(2,t176449),(4,t176450),(8,t176451)])
theorem t143126_ok : checkTreeNode 12 85 12 [1,9,0,5,0,7,8,3,0,4,2] [] [] t143126 = true := by
  dsimp only [t143126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176448_ok,t176449_ok,t176450_ok,t176451_ok]
  decide +kernel
def t143125 : CertTree := (.conflictDup 4 6 8 10)
theorem t143125_ok : checkTreeNode 12 85 12 [1,9,0,5,8,7,0,3,11,4,2] [] [] t143125 = true := by
  decide +kernel
def t143124 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t143124_ok : checkTreeNode 12 85 12 [1,9,0,5,8,7,11,3,0,4,2] [] [] t143124 = true := by
  decide +kernel
def t143123 : CertTree := (.conflictDup 1 3 3 6)
theorem t143123_ok : checkTreeNode 12 85 12 [1,9,11,5,8,7,0,3,0,4,2] [] [] t143123 = true := by
  decide +kernel
def t143122 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143122_ok : checkTreeNode 12 85 12 [1,9,0,5,8,7,0,3,0,4,2] [11] [] t143122 = true := by
  decide +kernel
def t143121 : CertTree := (.conflictDup 1 3 8 11)
theorem t143121_ok : checkTreeNode 12 85 12 [1,9,8,5,0,7,0,3,11,4,2] [] [] t143121 = true := by
  decide +kernel
def t143120 : CertTree := (.conflictDup 0 3 5 7)
theorem t143120_ok : checkTreeNode 12 85 12 [1,9,8,5,0,7,11,3,0,4,2] [] [] t143120 = true := by
  decide +kernel
def t143119 : CertTree := (.conflictDup 0 3 4 6)
theorem t143119_ok : checkTreeNode 12 85 12 [1,9,8,5,11,7,0,3,0,4,2] [] [] t143119 = true := by
  decide +kernel
def t143118 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143118_ok : checkTreeNode 12 85 12 [1,9,8,5,0,7,0,3,0,4,2] [11] [] t143118 = true := by
  decide +kernel
def t143117 : CertTree := (.conflictDup 5 7 8 11)
theorem t143117_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,10,3,11,4,2] [] [] t143117 = true := by
  decide +kernel
def t143116 : CertTree := (.branch false t176445 [(2,t176446),(8,t176447)])
theorem t143116_ok : checkTreeNode 12 85 12 [1,8,0,5,11,7,10,3,0,4,2] [] [] t143116 = true := by
  dsimp only [t143116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176445_ok,t176446_ok,t176447_ok]
  decide +kernel
def t143115 : CertTree := (.conflictDup 0 3 5 8)
theorem t143115_ok : checkTreeNode 12 85 12 [1,8,11,5,0,7,10,3,0,4,2] [] [] t143115 = true := by
  decide +kernel
def t143114 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t143114_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,10,3,0,4,2] [11] [] t143114 = true := by
  decide +kernel
def t143113 : CertTree := (.conflictDup 4 6 8 11)
theorem t143113_ok : checkTreeNode 12 85 12 [1,8,0,5,10,7,0,3,11,4,2] [] [] t143113 = true := by
  decide +kernel
def t143112 : CertTree := (.branch false t176442 [(2,t176443),(8,t176444)])
theorem t143112_ok : checkTreeNode 12 85 12 [1,8,0,5,10,7,11,3,0,4,2] [] [] t143112 = true := by
  dsimp only [t143112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176442_ok,t176443_ok,t176444_ok]
  decide +kernel
def t143111 : CertTree := (.branch false t176439 [(6,t176440),(8,t176441)])
theorem t143111_ok : checkTreeNode 12 85 12 [1,8,11,5,10,7,0,3,0,4,2] [] [] t143111 = true := by
  dsimp only [t143111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176439_ok,t176440_ok,t176441_ok]
  decide +kernel
def t143110 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143110_ok : checkTreeNode 12 85 12 [1,8,0,5,10,7,0,3,0,4,2] [11] [] t143110 = true := by
  decide +kernel
def t143109 : CertTree := (.conflictDup 2 4 8 10)
theorem t143109_ok : checkTreeNode 12 85 12 [1,8,10,5,0,7,0,3,11,4,2] [] [] t143109 = true := by
  decide +kernel
def t143108 : CertTree := (.conflictDup 1 3 5 7)
theorem t143108_ok : checkTreeNode 12 85 12 [1,8,10,5,0,7,11,3,0,4,2] [] [] t143108 = true := by
  decide +kernel
def t143107 : CertTree := (.conflictDup 1 3 4 6)
theorem t143107_ok : checkTreeNode 12 85 12 [1,8,10,5,11,7,0,3,0,4,2] [] [] t143107 = true := by
  decide +kernel
def t143106 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143106_ok : checkTreeNode 12 85 12 [1,8,10,5,0,7,0,3,0,4,2] [11] [] t143106 = true := by
  decide +kernel
def t103963 : CertTree := (.conflictDup 4 6 8 10)
theorem t103963_ok : checkTreeNode 12 85 11 [1,0,7,0,5,9,8,3,10,4,2] [] [] t103963 = true := by
  decide +kernel
def t103962 : CertTree := (.conflictDup 2 4 5 7)
theorem t103962_ok : checkTreeNode 12 85 11 [1,0,7,10,5,9,8,3,0,4,2] [] [] t103962 = true := by
  decide +kernel
def t103961 : CertTree := (.conflictDup 0 2 6 8)
theorem t103961_ok : checkTreeNode 12 85 11 [1,10,7,0,5,9,8,3,0,4,2] [] [] t103961 = true := by
  decide +kernel
def t103960 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103960_ok : checkTreeNode 12 85 11 [1,0,7,0,5,9,8,3,0,4,2] [10] [] t103960 = true := by
  decide +kernel
def t103959 : CertTree := (.advance 6 8 t143196)
theorem t103959_ok : checkTreeNode 12 85 11 [1,9,7,0,5,0,8,3,0,4,2] [] [] t103959 = true := by
  dsimp only [t103959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143196_ok]
  decide +kernel
def t103958 : CertTree := (.conflictDup 5 7 7 10)
theorem t103958_ok : checkTreeNode 12 85 11 [1,0,7,0,5,8,9,3,10,4,2] [] [] t103958 = true := by
  decide +kernel
def t103957 : CertTree := (.conflictDup 2 4 5 7)
theorem t103957_ok : checkTreeNode 12 85 11 [1,0,7,10,5,8,9,3,0,4,2] [] [] t103957 = true := by
  decide +kernel
def t103956 : CertTree := (.conflictDup 1 3 5 7)
theorem t103956_ok : checkTreeNode 12 85 11 [1,10,7,0,5,8,9,3,0,4,2] [] [] t103956 = true := by
  decide +kernel
def t103955 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103955_ok : checkTreeNode 12 85 11 [1,0,7,0,5,8,9,3,0,4,2] [10] [] t103955 = true := by
  decide +kernel
def t103954 : CertTree := (.branch false t143192 [(3,t143193),(6,t143194),(8,t143195)])
theorem t103954_ok : checkTreeNode 12 85 11 [1,9,7,0,5,8,0,3,0,4,2] [] [] t103954 = true := by
  dsimp only [t103954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143192_ok,t143193_ok,t143194_ok,t143195_ok]
  decide +kernel
def t103953 : CertTree := (.conflictDup 0 3 8 11)
theorem t103953_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,0,3,10,4,2] [] [] t103953 = true := by
  decide +kernel
def t103952 : CertTree := (.branch false t143188 [(3,t143189),(5,t143190),(8,t143191)])
theorem t103952_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,10,3,0,4,2] [] [] t103952 = true := by
  dsimp only [t103952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143188_ok,t143189_ok,t143190_ok,t143191_ok]
  decide +kernel
def t103951 : CertTree := (.conflictDup 1 3 4 6)
theorem t103951_ok : checkTreeNode 12 85 11 [1,8,7,0,5,10,0,3,0,4,2] [] [] t103951 = true := by
  decide +kernel
def t103950 : CertTree := (.conflictDup 1 3 3 5)
theorem t103950_ok : checkTreeNode 12 85 11 [1,8,7,10,5,0,0,3,0,4,2] [] [] t103950 = true := by
  decide +kernel
def t103949 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103949_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,0,3,0,4,2] [10] [] t103949 = true := by
  decide +kernel
def t103948 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t103948_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,9,3,10,4,2] [] [] t103948 = true := by
  decide +kernel
def t103947 : CertTree := (.branch false t143184 [(2,t143185),(3,t143186),(8,t143187)])
theorem t103947_ok : checkTreeNode 12 85 11 [1,7,0,0,5,10,9,3,0,4,2] [] [] t103947 = true := by
  dsimp only [t103947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143184_ok,t143185_ok,t143186_ok,t143187_ok]
  decide +kernel
def t103946 : CertTree := (.branch false t143180 [(2,t143181),(5,t143182),(8,t143183)])
theorem t103946_ok : checkTreeNode 12 85 11 [1,7,0,10,5,0,9,3,0,4,2] [] [] t103946 = true := by
  dsimp only [t103946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143180_ok,t143181_ok,t143182_ok,t143183_ok]
  decide +kernel
def t103945 : CertTree := (.branch false t143176 [(3,t143177),(5,t143178),(8,t143179)])
theorem t103945_ok : checkTreeNode 12 85 11 [1,7,10,0,5,0,9,3,0,4,2] [] [] t103945 = true := by
  dsimp only [t103945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143176_ok,t143177_ok,t143178_ok,t143179_ok]
  decide +kernel
def t103944 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t103944_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,9,3,0,4,2] [10] [] t103944 = true := by
  decide +kernel
def t103943 : CertTree := (.conflictDup 4 6 8 10)
theorem t103943_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,0,3,10,4,2] [] [] t103943 = true := by
  decide +kernel
def t103942 : CertTree := (.branch false t143172 [(2,t143173),(3,t143174),(8,t143175)])
theorem t103942_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,10,3,0,4,2] [] [] t103942 = true := by
  dsimp only [t103942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143172_ok,t143173_ok,t143174_ok,t143175_ok]
  decide +kernel
def t103941 : CertTree := (.branch false t143168 [(2,t143169),(6,t143170),(8,t143171)])
theorem t103941_ok : checkTreeNode 12 85 11 [1,7,0,10,5,9,0,3,0,4,2] [] [] t103941 = true := by
  dsimp only [t103941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143168_ok,t143169_ok,t143170_ok,t143171_ok]
  decide +kernel
def t103940 : CertTree := (.branch false t143164 [(3,t143165),(6,t143166),(8,t143167)])
theorem t103940_ok : checkTreeNode 12 85 11 [1,7,10,0,5,9,0,3,0,4,2] [] [] t103940 = true := by
  dsimp only [t103940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143164_ok,t143165_ok,t143166_ok,t143167_ok]
  decide +kernel
def t103939 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103939_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,0,3,0,4,2] [10] [] t103939 = true := by
  decide +kernel
def t103938 : CertTree := (.conflictDup 3 5 8 10)
theorem t103938_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,0,3,10,4,2] [] [] t103938 = true := by
  decide +kernel
def t103937 : CertTree := (.branch false t143160 [(2,t143161),(5,t143162),(8,t143163)])
theorem t103937_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,10,3,0,4,2] [] [] t103937 = true := by
  dsimp only [t103937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143160_ok,t143161_ok,t143162_ok,t143163_ok]
  decide +kernel
def t103936 : CertTree := (.branch false t143156 [(2,t143157),(6,t143158),(8,t143159)])
theorem t103936_ok : checkTreeNode 12 85 11 [1,7,0,9,5,10,0,3,0,4,2] [] [] t103936 = true := by
  dsimp only [t103936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143156_ok,t143157_ok,t143158_ok,t143159_ok]
  decide +kernel
def t103935 : CertTree := (.branch false t143152 [(5,t143153),(6,t143154),(8,t143155)])
theorem t103935_ok : checkTreeNode 12 85 11 [1,7,10,9,5,0,0,3,0,4,2] [] [] t103935 = true := by
  dsimp only [t103935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143152_ok,t143153_ok,t143154_ok,t143155_ok]
  decide +kernel
def t103934 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103934_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,0,3,0,4,2] [10] [] t103934 = true := by
  decide +kernel
def t103933 : CertTree := (.conflictDup 1 3 8 11)
theorem t103933_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,0,3,10,4,2] [] [] t103933 = true := by
  decide +kernel
def t103932 : CertTree := (.branch false t143148 [(3,t143149),(5,t143150),(8,t143151)])
theorem t103932_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,10,3,0,4,2] [] [] t103932 = true := by
  dsimp only [t103932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143148_ok,t143149_ok,t143150_ok,t143151_ok]
  decide +kernel
def t103931 : CertTree := (.branch false t143144 [(3,t143145),(6,t143146),(8,t143147)])
theorem t103931_ok : checkTreeNode 12 85 11 [1,7,9,0,5,10,0,3,0,4,2] [] [] t103931 = true := by
  dsimp only [t103931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143144_ok,t143145_ok,t143146_ok,t143147_ok]
  decide +kernel
def t103930 : CertTree := (.branch false t143140 [(5,t143141),(6,t143142),(8,t143143)])
theorem t103930_ok : checkTreeNode 12 85 11 [1,7,9,10,5,0,0,3,0,4,2] [] [] t103930 = true := by
  dsimp only [t103930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143140_ok,t143141_ok,t143142_ok,t143143_ok]
  decide +kernel
def t103929 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103929_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,0,3,0,4,2] [10] [] t103929 = true := by
  decide +kernel
def t103928 : CertTree := (.branch false t143136 [(1,t143137),(4,t143138),(8,t143139)])
theorem t103928_ok : checkTreeNode 12 85 11 [1,0,9,5,0,8,7,3,0,4,2] [] [] t103928 = true := by
  dsimp only [t103928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143136_ok,t143137_ok,t143138_ok,t143139_ok]
  decide +kernel
def t103927 : CertTree := (.branch false t143132 [(1,t143133),(4,t143134),(8,t143135)])
theorem t103927_ok : checkTreeNode 12 85 11 [1,0,8,5,0,9,7,3,0,4,2] [] [] t103927 = true := by
  dsimp only [t103927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143132_ok,t143133_ok,t143134_ok,t143135_ok]
  decide +kernel
def t103926 : CertTree := (.branch false t143127 [(2,t143128),(4,t143129),(5,t143130),(8,t143131)])
theorem t103926_ok : checkTreeNode 12 85 11 [1,8,0,5,0,0,7,3,0,4,2] [] [] t103926 = true := by
  dsimp only [t103926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143127_ok,t143128_ok,t143129_ok,t143130_ok,t143131_ok]
  decide +kernel
def t103925 : CertTree := (.conflictDup 2 4 8 10)
theorem t103925_ok : checkTreeNode 12 85 11 [1,0,9,5,0,7,8,3,10,4,2] [] [] t103925 = true := by
  decide +kernel
def t103924 : CertTree := (.conflictDup 3 5 5 7)
theorem t103924_ok : checkTreeNode 12 85 11 [1,0,9,5,10,7,8,3,0,4,2] [] [] t103924 = true := by
  decide +kernel
def t103923 : CertTree := (.conflictDup 0 2 6 8)
theorem t103923_ok : checkTreeNode 12 85 11 [1,10,9,5,0,7,8,3,0,4,2] [] [] t103923 = true := by
  decide +kernel
def t103922 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103922_ok : checkTreeNode 12 85 11 [1,0,9,5,0,7,8,3,0,4,2] [10] [] t103922 = true := by
  decide +kernel
def t103921 : CertTree := (.advance 6 8 t143126)
theorem t103921_ok : checkTreeNode 12 85 11 [1,9,0,5,0,7,8,3,0,4,2] [] [] t103921 = true := by
  dsimp only [t103921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143126_ok]
  decide +kernel
def t103920 : CertTree := (.branch false t143122 [(2,t143123),(6,t143124),(8,t143125)])
theorem t103920_ok : checkTreeNode 12 85 11 [1,9,0,5,8,7,0,3,0,4,2] [] [] t103920 = true := by
  dsimp only [t103920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143122_ok,t143123_ok,t143124_ok,t143125_ok]
  decide +kernel
def t103919 : CertTree := (.conflictDup 5 7 8 11)
theorem t103919_ok : checkTreeNode 12 85 11 [1,0,8,5,0,7,9,3,10,4,2] [] [] t103919 = true := by
  decide +kernel
def t103918 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e2526162882),(527,p 0x2e5a502d27162082)] [])
theorem t103918_ok : checkTreeNode 12 85 11 [1,0,8,5,10,7,9,3,0,4,2] [] [] t103918 = true := by
  decide +kernel
def t103917 : CertTree := (.conflictDup 0 3 5 8)
theorem t103917_ok : checkTreeNode 12 85 11 [1,10,8,5,0,7,9,3,0,4,2] [] [] t103917 = true := by
  decide +kernel
def t103916 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103916_ok : checkTreeNode 12 85 11 [1,0,8,5,0,7,9,3,0,4,2] [10] [] t103916 = true := by
  decide +kernel
def t103915 : CertTree := (.branch false t143118 [(4,t143119),(6,t143120),(8,t143121)])
theorem t103915_ok : checkTreeNode 12 85 11 [1,9,8,5,0,7,0,3,0,4,2] [] [] t103915 = true := by
  dsimp only [t103915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143118_ok,t143119_ok,t143120_ok,t143121_ok]
  decide +kernel
def t103914 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t103914_ok : checkTreeNode 12 85 11 [1,8,0,5,0,7,0,3,10,4,2] [] [] t103914 = true := by
  decide +kernel
def t103913 : CertTree := (.branch false t143114 [(2,t143115),(4,t143116),(8,t143117)])
theorem t103913_ok : checkTreeNode 12 85 11 [1,8,0,5,0,7,10,3,0,4,2] [] [] t103913 = true := by
  dsimp only [t103913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143114_ok,t143115_ok,t143116_ok,t143117_ok]
  decide +kernel
def t103912 : CertTree := (.branch false t143110 [(2,t143111),(6,t143112),(8,t143113)])
theorem t103912_ok : checkTreeNode 12 85 11 [1,8,0,5,10,7,0,3,0,4,2] [] [] t103912 = true := by
  dsimp only [t103912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143110_ok,t143111_ok,t143112_ok,t143113_ok]
  decide +kernel
def t103911 : CertTree := (.branch false t143106 [(4,t143107),(6,t143108),(8,t143109)])
theorem t103911_ok : checkTreeNode 12 85 11 [1,8,10,5,0,7,0,3,0,4,2] [] [] t103911 = true := by
  dsimp only [t103911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143106_ok,t143107_ok,t143108_ok,t143109_ok]
  decide +kernel
def t103910 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103910_ok : checkTreeNode 12 85 11 [1,8,0,5,0,7,0,3,0,4,2] [10] [] t103910 = true := by
  decide +kernel
def t66037 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t66037_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,8,3,9,4,2] [] [] t66037 = true := by
  decide +kernel
def t66036 : CertTree := (.branch false t103960 [(1,t103961),(3,t103962),(8,t103963)])
theorem t66036_ok : checkTreeNode 12 85 10 [1,0,7,0,5,9,8,3,0,4,2] [] [] t66036 = true := by
  dsimp only [t66036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103960_ok,t103961_ok,t103962_ok,t103963_ok]
  decide +kernel
def t66035 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x5cb4a05a4e448314318818c3162882),(556,p 0xa1082)] [])
theorem t66035_ok : checkTreeNode 12 85 10 [1,0,7,9,5,0,8,3,0,4,2] [] [] t66035 = true := by
  decide +kernel
def t66034 : CertTree := (.advance 0 2 t103959)
theorem t66034_ok : checkTreeNode 12 85 10 [1,9,7,0,5,0,8,3,0,4,2] [] [] t66034 = true := by
  dsimp only [t66034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103959_ok]
  decide +kernel
def t66033 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t66033_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,8,3,0,4,2] [9] [] t66033 = true := by
  decide +kernel
def t66032 : CertTree := (.conflictDup 4 6 8 10)
theorem t66032_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,0,3,9,4,2] [] [] t66032 = true := by
  decide +kernel
def t66031 : CertTree := (.branch false t103955 [(1,t103956),(3,t103957),(8,t103958)])
theorem t66031_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,9,3,0,4,2] [] [] t66031 = true := by
  dsimp only [t66031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103955_ok,t103956_ok,t103957_ok,t103958_ok]
  decide +kernel
def t66030 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t66030_ok : checkTreeNode 12 85 10 [1,0,7,9,5,8,0,3,0,4,2] [] [] t66030 = true := by
  decide +kernel
def t66029 : CertTree := (.advance 0 2 t103954)
theorem t66029_ok : checkTreeNode 12 85 10 [1,9,7,0,5,8,0,3,0,4,2] [] [] t66029 = true := by
  dsimp only [t66029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103954_ok]
  decide +kernel
def t66028 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t66028_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,0,3,0,4,2] [9] [] t66028 = true := by
  decide +kernel
def t66027 : CertTree := (.branch false t103949 [(3,t103950),(5,t103951),(6,t103952),(8,t103953)])
theorem t66027_ok : checkTreeNode 12 85 10 [1,8,7,0,5,0,0,3,0,4,2] [] [] t66027 = true := by
  dsimp only [t66027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103949_ok,t103950_ok,t103951_ok,t103952_ok,t103953_ok]
  decide +kernel
def t66026 : CertTree := (.dual 10 [(1,p 0x2678c628b2c318818c2),(1,p 0x2268c628b1c318818c2),(2,p 0x44d18c51618c6)] [])
theorem t66026_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,0,3,9,4,2] [] [] t66026 = true := by
  decide +kernel
def t66025 : CertTree := (.branch false t103944 [(2,t103945),(3,t103946),(5,t103947),(8,t103948)])
theorem t66025_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,9,3,0,4,2] [] [] t66025 = true := by
  dsimp only [t66025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103944_ok,t103945_ok,t103946_ok,t103947_ok,t103948_ok]
  decide +kernel
def t66024 : CertTree := (.branch false t103939 [(2,t103940),(3,t103941),(6,t103942),(8,t103943)])
theorem t66024_ok : checkTreeNode 12 85 10 [1,7,0,0,5,9,0,3,0,4,2] [] [] t66024 = true := by
  dsimp only [t66024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103939_ok,t103940_ok,t103941_ok,t103942_ok,t103943_ok]
  decide +kernel
def t66023 : CertTree := (.branch false t103934 [(2,t103935),(5,t103936),(6,t103937),(8,t103938)])
theorem t66023_ok : checkTreeNode 12 85 10 [1,7,0,9,5,0,0,3,0,4,2] [] [] t66023 = true := by
  dsimp only [t66023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103934_ok,t103935_ok,t103936_ok,t103937_ok,t103938_ok]
  decide +kernel
def t66022 : CertTree := (.branch false t103929 [(3,t103930),(5,t103931),(6,t103932),(8,t103933)])
theorem t66022_ok : checkTreeNode 12 85 10 [1,7,9,0,5,0,0,3,0,4,2] [] [] t66022 = true := by
  dsimp only [t66022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103929_ok,t103930_ok,t103931_ok,t103932_ok,t103933_ok]
  decide +kernel
def t66021 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t66021_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,0,3,0,4,2] [9] [] t66021 = true := by
  decide +kernel
def t66020 : CertTree := (.conflictDup 5 7 8 11)
theorem t66020_ok : checkTreeNode 12 85 10 [1,0,0,5,0,8,7,3,9,4,2] [] [] t66020 = true := by
  decide +kernel
def t66019 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t66019_ok : checkTreeNode 12 85 10 [1,0,0,5,9,8,7,3,0,4,2] [] [] t66019 = true := by
  decide +kernel
def t66018 : CertTree := (.advance 6 8 t103928)
theorem t66018_ok : checkTreeNode 12 85 10 [1,0,9,5,0,8,7,3,0,4,2] [] [] t66018 = true := by
  dsimp only [t66018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103928_ok]
  decide +kernel
def t66017 : CertTree := (.conflictDup 0 2 6 8)
theorem t66017_ok : checkTreeNode 12 85 10 [1,9,0,5,0,8,7,3,0,4,2] [] [] t66017 = true := by
  decide +kernel
def t66016 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t66016_ok : checkTreeNode 12 85 10 [1,0,0,5,0,8,7,3,0,4,2] [9] [] t66016 = true := by
  decide +kernel
def t66015 : CertTree := (.conflictDup 2 4 8 10)
theorem t66015_ok : checkTreeNode 12 85 10 [1,0,8,5,0,0,7,3,9,4,2] [] [] t66015 = true := by
  decide +kernel
def t66014 : CertTree := (.advance 6 8 t103927)
theorem t66014_ok : checkTreeNode 12 85 10 [1,0,8,5,0,9,7,3,0,4,2] [] [] t66014 = true := by
  dsimp only [t66014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103927_ok]
  decide +kernel
def t66013 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x5cb4a05a4e448314318818c3162882),(556,p 0xa1082)] [])
theorem t66013_ok : checkTreeNode 12 85 10 [1,0,8,5,9,0,7,3,0,4,2] [] [] t66013 = true := by
  decide +kernel
def t66012 : CertTree := (.conflictDup 0 2 6 8)
theorem t66012_ok : checkTreeNode 12 85 10 [1,9,8,5,0,0,7,3,0,4,2] [] [] t66012 = true := by
  decide +kernel
def t66011 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t66011_ok : checkTreeNode 12 85 10 [1,0,8,5,0,0,7,3,0,4,2] [9] [] t66011 = true := by
  decide +kernel
def t66010 : CertTree := (.advance 6 8 t103926)
theorem t66010_ok : checkTreeNode 12 85 10 [1,8,0,5,0,0,7,3,0,4,2] [] [] t66010 = true := by
  dsimp only [t66010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103926_ok]
  decide +kernel
def t66009 : CertTree := (.conflictDup 5 7 8 11)
theorem t66009_ok : checkTreeNode 12 85 10 [1,0,0,5,0,7,8,3,9,4,2] [] [] t66009 = true := by
  decide +kernel
def t66008 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t66008_ok : checkTreeNode 12 85 10 [1,0,0,5,9,7,8,3,0,4,2] [] [] t66008 = true := by
  decide +kernel
def t66007 : CertTree := (.branch false t103922 [(1,t103923),(4,t103924),(8,t103925)])
theorem t66007_ok : checkTreeNode 12 85 10 [1,0,9,5,0,7,8,3,0,4,2] [] [] t66007 = true := by
  dsimp only [t66007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103922_ok,t103923_ok,t103924_ok,t103925_ok]
  decide +kernel
def t66006 : CertTree := (.advance 0 2 t103921)
theorem t66006_ok : checkTreeNode 12 85 10 [1,9,0,5,0,7,8,3,0,4,2] [] [] t66006 = true := by
  dsimp only [t66006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103921_ok]
  decide +kernel
def t66005 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t66005_ok : checkTreeNode 12 85 10 [1,0,0,5,0,7,8,3,0,4,2] [9] [] t66005 = true := by
  decide +kernel
def t66004 : CertTree := (.conflictDup 4 6 8 11)
theorem t66004_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,0,3,9,4,2] [] [] t66004 = true := by
  decide +kernel
def t66003 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t66003_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,9,3,0,4,2] [] [] t66003 = true := by
  decide +kernel
def t66002 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t66002_ok : checkTreeNode 12 85 10 [1,0,9,5,8,7,0,3,0,4,2] [] [] t66002 = true := by
  decide +kernel
def t66001 : CertTree := (.advance 0 2 t103920)
theorem t66001_ok : checkTreeNode 12 85 10 [1,9,0,5,8,7,0,3,0,4,2] [] [] t66001 = true := by
  dsimp only [t66001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103920_ok]
  decide +kernel
def t66000 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t66000_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,0,3,0,4,2] [9] [] t66000 = true := by
  decide +kernel
def t65999 : CertTree := (.conflictDup 2 4 8 10)
theorem t65999_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,0,3,9,4,2] [] [] t65999 = true := by
  decide +kernel
def t65998 : CertTree := (.branch false t103916 [(1,t103917),(4,t103918),(8,t103919)])
theorem t65998_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,9,3,0,4,2] [] [] t65998 = true := by
  dsimp only [t65998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103916_ok,t103917_ok,t103918_ok,t103919_ok]
  decide +kernel
def t65997 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t65997_ok : checkTreeNode 12 85 10 [1,0,8,5,9,7,0,3,0,4,2] [] [] t65997 = true := by
  decide +kernel
def t65996 : CertTree := (.advance 0 2 t103915)
theorem t65996_ok : checkTreeNode 12 85 10 [1,9,8,5,0,7,0,3,0,4,2] [] [] t65996 = true := by
  dsimp only [t65996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103915_ok]
  decide +kernel
def t65995 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65995_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,0,3,0,4,2] [9] [] t65995 = true := by
  decide +kernel
def t65994 : CertTree := (.branch false t103910 [(2,t103911),(4,t103912),(6,t103913),(8,t103914)])
theorem t65994_ok : checkTreeNode 12 85 10 [1,8,0,5,0,7,0,3,0,4,2] [] [] t65994 = true := by
  dsimp only [t65994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103910_ok,t103911_ok,t103912_ok,t103913_ok,t103914_ok]
  decide +kernel
def t35449 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t35449_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,0,3,8,4,2] [] [] t35449 = true := by
  decide +kernel
def t35448 : CertTree := (.branch false t66033 [(1,t66034),(3,t66035),(5,t66036),(8,t66037)])
theorem t35448_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,8,3,0,4,2] [] [] t35448 = true := by
  dsimp only [t35448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66033_ok,t66034_ok,t66035_ok,t66036_ok,t66037_ok]
  decide +kernel
def t35447 : CertTree := (.branch false t66028 [(1,t66029),(3,t66030),(6,t66031),(8,t66032)])
theorem t35447_ok : checkTreeNode 12 85 9 [1,0,7,0,5,8,0,3,0,4,2] [] [] t35447 = true := by
  dsimp only [t35447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66028_ok,t66029_ok,t66030_ok,t66031_ok,t66032_ok]
  decide +kernel
def t35446 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35446_ok : checkTreeNode 12 85 9 [1,0,7,8,5,0,0,3,0,4,2] [] [] t35446 = true := by
  decide +kernel
def t35445 : CertTree := (.advance 0 2 t66027)
theorem t35445_ok : checkTreeNode 12 85 9 [1,8,7,0,5,0,0,3,0,4,2] [] [] t35445 = true := by
  dsimp only [t35445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66027_ok]
  decide +kernel
def t35444 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t35444_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,0,3,0,4,2] [8] [] t35444 = true := by
  decide +kernel
def t35443 : CertTree := (.branch false t66021 [(2,t66022),(3,t66023),(5,t66024),(6,t66025),(8,t66026)])
theorem t35443_ok : checkTreeNode 12 85 9 [1,7,0,0,5,0,0,3,0,4,2] [] [] t35443 = true := by
  dsimp only [t35443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66021_ok,t66022_ok,t66023_ok,t66024_ok,t66025_ok,t66026_ok]
  decide +kernel
def t35442 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t35442_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,7,3,8,4,2] [] [] t35442 = true := by
  decide +kernel
def t35441 : CertTree := (.branch false t66016 [(1,t66017),(2,t66018),(4,t66019),(8,t66020)])
theorem t35441_ok : checkTreeNode 12 85 9 [1,0,0,5,0,8,7,3,0,4,2] [] [] t35441 = true := by
  dsimp only [t35441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66016_ok,t66017_ok,t66018_ok,t66019_ok,t66020_ok]
  decide +kernel
def t35440 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882),(789,p 0xa1082)] [])
theorem t35440_ok : checkTreeNode 12 85 9 [1,0,0,5,8,0,7,3,0,4,2] [] [] t35440 = true := by
  decide +kernel
def t35439 : CertTree := (.branch false t66011 [(1,t66012),(4,t66013),(5,t66014),(8,t66015)])
theorem t35439_ok : checkTreeNode 12 85 9 [1,0,8,5,0,0,7,3,0,4,2] [] [] t35439 = true := by
  dsimp only [t35439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66011_ok,t66012_ok,t66013_ok,t66014_ok,t66015_ok]
  decide +kernel
def t35438 : CertTree := (.advance 0 2 t66010)
theorem t35438_ok : checkTreeNode 12 85 9 [1,8,0,5,0,0,7,3,0,4,2] [] [] t35438 = true := by
  dsimp only [t35438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66010_ok]
  decide +kernel
def t35437 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t35437_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,7,3,0,4,2] [8] [] t35437 = true := by
  decide +kernel
def t35436 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t35436_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,0,3,8,4,2] [] [] t35436 = true := by
  decide +kernel
def t35435 : CertTree := (.branch false t66005 [(1,t66006),(2,t66007),(4,t66008),(8,t66009)])
theorem t35435_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,8,3,0,4,2] [] [] t35435 = true := by
  dsimp only [t35435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66005_ok,t66006_ok,t66007_ok,t66008_ok,t66009_ok]
  decide +kernel
def t35434 : CertTree := (.branch false t66000 [(1,t66001),(2,t66002),(6,t66003),(8,t66004)])
theorem t35434_ok : checkTreeNode 12 85 9 [1,0,0,5,8,7,0,3,0,4,2] [] [] t35434 = true := by
  dsimp only [t35434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66000_ok,t66001_ok,t66002_ok,t66003_ok,t66004_ok]
  decide +kernel
def t35433 : CertTree := (.branch false t65995 [(1,t65996),(4,t65997),(6,t65998),(8,t65999)])
theorem t35433_ok : checkTreeNode 12 85 9 [1,0,8,5,0,7,0,3,0,4,2] [] [] t35433 = true := by
  dsimp only [t35433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65995_ok,t65996_ok,t65997_ok,t65998_ok,t65999_ok]
  decide +kernel
def t35432 : CertTree := (.advance 0 2 t65994)
theorem t35432_ok : checkTreeNode 12 85 9 [1,8,0,5,0,7,0,3,0,4,2] [] [] t35432 = true := by
  dsimp only [t35432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65994_ok]
  decide +kernel
def t35431 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35431_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,0,3,0,4,2] [8] [] t35431 = true := by
  decide +kernel
def t17942 : CertTree := (.branch false t35444 [(1,t35445),(3,t35446),(5,t35447),(6,t35448),(8,t35449)])
theorem t17942_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,0,3,0,4,2] [] [] t17942 = true := by
  dsimp only [t17942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35444_ok,t35445_ok,t35446_ok,t35447_ok,t35448_ok,t35449_ok]
  decide +kernel
def t17941 : CertTree := (.advance 0 2 t35443)
theorem t17941_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,0,3,0,4,2] [] [] t17941 = true := by
  dsimp only [t17941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35443_ok]
  decide +kernel
def t17940 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17940_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,0,3,0,4,2] [7] [] t17940 = true := by
  decide +kernel
def t17939 : CertTree := (.dual 25 [(1,p 0x5d13c62905922082),(1,p 0x4d13c62905922082),(1,p 0x4d13462905922082),(2,p 0x44f34629048a1082)] [])
theorem t17939_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,0,3,7,4,2] [] [] t17939 = true := by
  decide +kernel
def t17938 : CertTree := (.branch false t35437 [(1,t35438),(2,t35439),(4,t35440),(5,t35441),(8,t35442)])
theorem t17938_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,7,3,0,4,2] [] [] t17938 = true := by
  dsimp only [t17938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35437_ok,t35438_ok,t35439_ok,t35440_ok,t35441_ok,t35442_ok]
  decide +kernel
def t17937 : CertTree := (.branch false t35431 [(1,t35432),(2,t35433),(4,t35434),(6,t35435),(8,t35436)])
theorem t17937_ok : checkTreeNode 12 85 8 [1,0,0,5,0,7,0,3,0,4,2] [] [] t17937 = true := by
  dsimp only [t17937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35431_ok,t35432_ok,t35433_ok,t35434_ok,t35435_ok,t35436_ok]
  decide +kernel
end Pure12L85
