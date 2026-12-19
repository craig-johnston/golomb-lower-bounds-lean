import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216215 : CertTree := (.conflictDup 5 7 8 10)
theorem t216215_ok : checkTreeNode 11 72 14 [3,1,7,0,5,13,2,10,9,6] [] [] t216215 = true := by
  decide +kernel
def t216214 : CertTree := (.conflictDup 2 5 7 10)
theorem t216214_ok : checkTreeNode 11 72 14 [3,1,7,13,5,0,2,10,9,6] [] [] t216214 = true := by
  decide +kernel
def t216213 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t216213_ok : checkTreeNode 11 72 14 [3,1,7,0,5,0,2,10,9,6] [13] [] t216213 = true := by
  decide +kernel
def t199800 : CertTree := (.branch false t216213 [(3,t216214),(5,t216215)])
theorem t199800_ok : checkTreeNode 11 72 13 [3,1,7,0,5,0,2,10,9,6] [] [] t199800 = true := by
  dsimp only [t199800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216213_ok,t216214_ok,t216215_ok]
  decide +kernel
def t172599 : CertTree := (.conflictDup 5 7 8 10)
theorem t172599_ok : checkTreeNode 11 72 12 [3,1,0,9,5,11,2,8,7,6] [] [] t172599 = true := by
  decide +kernel
def t172598 : CertTree := (.conflictDup 1 4 7 10)
theorem t172598_ok : checkTreeNode 11 72 12 [3,1,11,9,5,0,2,8,7,6] [] [] t172598 = true := by
  decide +kernel
def t172597 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172597_ok : checkTreeNode 11 72 12 [3,1,0,9,5,0,2,8,7,6] [11] [] t172597 = true := by
  decide +kernel
def t172596 : CertTree := (.advance 6 8 t199800)
theorem t172596_ok : checkTreeNode 11 72 12 [3,1,7,0,5,0,2,10,9,6] [] [] t172596 = true := by
  dsimp only [t172596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199800_ok]
  decide +kernel
def t172595 : CertTree := (.conflictDup 5 7 8 10)
theorem t172595_ok : checkTreeNode 11 72 12 [3,1,0,5,9,11,2,8,7,6] [] [] t172595 = true := by
  decide +kernel
def t172594 : CertTree := (.conflictDup 0 3 7 9)
theorem t172594_ok : checkTreeNode 11 72 12 [3,1,11,5,9,0,2,8,7,6] [] [] t172594 = true := by
  decide +kernel
def t172593 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172593_ok : checkTreeNode 11 72 12 [3,1,0,5,9,0,2,8,7,6] [11] [] t172593 = true := by
  decide +kernel
def t172592 : CertTree := (.conflictDup 6 8 8 10)
theorem t172592_ok : checkTreeNode 11 72 12 [3,1,0,5,9,8,2,11,7,6] [] [] t172592 = true := by
  decide +kernel
def t172591 : CertTree := (.conflictDup 1 4 4 6)
theorem t172591_ok : checkTreeNode 11 72 12 [3,1,11,5,9,8,2,0,7,6] [] [] t172591 = true := by
  decide +kernel
def t172590 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172590_ok : checkTreeNode 11 72 12 [3,1,0,5,9,8,2,0,7,6] [11] [] t172590 = true := by
  decide +kernel
def t172589 : CertTree := (.conflictDup 4 7 7 9)
theorem t172589_ok : checkTreeNode 11 72 12 [3,1,0,5,10,7,2,11,8,6] [] [] t172589 = true := by
  decide +kernel
def t172588 : CertTree := (.conflictDup 1 4 4 6)
theorem t172588_ok : checkTreeNode 11 72 12 [3,1,11,5,10,7,2,0,8,6] [] [] t172588 = true := by
  decide +kernel
def t172587 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172587_ok : checkTreeNode 11 72 12 [3,1,0,5,10,7,2,0,8,6] [11] [] t172587 = true := by
  decide +kernel
def t172586 : CertTree := (.conflictDup 6 8 8 10)
theorem t172586_ok : checkTreeNode 11 72 12 [3,1,0,5,9,8,2,11,6,7] [] [] t172586 = true := by
  decide +kernel
def t172585 : CertTree := (.conflictDup 1 4 4 6)
theorem t172585_ok : checkTreeNode 11 72 12 [3,1,11,5,9,8,2,0,6,7] [] [] t172585 = true := by
  decide +kernel
def t172584 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172584_ok : checkTreeNode 11 72 12 [3,1,0,5,9,8,2,0,6,7] [11] [] t172584 = true := by
  decide +kernel
def t137521 : CertTree := (.branch false t172597 [(2,t172598),(5,t172599)])
theorem t137521_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,2,8,7,6] [] [] t137521 = true := by
  dsimp only [t137521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172597_ok,t172598_ok,t172599_ok]
  decide +kernel
def t137520 : CertTree := (.conflictDup 0 3 6 8)
theorem t137520_ok : checkTreeNode 11 72 11 [3,1,8,0,5,0,2,10,7,6] [] [] t137520 = true := by
  decide +kernel
def t137519 : CertTree := (.conflictDup 0 3 5 7)
theorem t137519_ok : checkTreeNode 11 72 11 [3,1,8,0,5,10,2,0,7,6] [] [] t137519 = true := by
  decide +kernel
def t137518 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t137518_ok : checkTreeNode 11 72 11 [3,1,8,10,5,0,2,0,7,6] [] [] t137518 = true := by
  decide +kernel
def t137517 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137517_ok : checkTreeNode 11 72 11 [3,1,8,0,5,0,2,0,7,6] [10] [] t137517 = true := by
  decide +kernel
def t137516 : CertTree := (.conflictDup 4 6 7 9)
theorem t137516_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,2,7,8,6] [] [] t137516 = true := by
  decide +kernel
def t137515 : CertTree := (.conflictDup 3 5 7 9)
theorem t137515_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,2,7,8,6] [] [] t137515 = true := by
  decide +kernel
def t137514 : CertTree := (.conflictDup 0 3 8 10)
theorem t137514_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,2,7,8,6] [] [] t137514 = true := by
  decide +kernel
def t137513 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t137513_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,2,7,8,6] [10] [] t137513 = true := by
  decide +kernel
def t137512 : CertTree := (.advance 0 3 t172596)
theorem t137512_ok : checkTreeNode 11 72 11 [3,1,7,0,5,0,2,10,9,6] [] [] t137512 = true := by
  dsimp only [t137512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172596_ok]
  decide +kernel
def t137511 : CertTree := (.conflictDup 4 6 8 10)
theorem t137511_ok : checkTreeNode 11 72 11 [3,1,7,0,5,10,2,0,9,6] [] [] t137511 = true := by
  decide +kernel
def t137510 : CertTree := (.conflictDup 3 5 8 10)
theorem t137510_ok : checkTreeNode 11 72 11 [3,1,7,10,5,0,2,0,9,6] [] [] t137510 = true := by
  decide +kernel
def t137509 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137509_ok : checkTreeNode 11 72 11 [3,1,7,0,5,0,2,0,9,6] [10] [] t137509 = true := by
  decide +kernel
def t137508 : CertTree := (.conflictDup 0 3 6 8)
theorem t137508_ok : checkTreeNode 11 72 11 [3,1,8,0,5,0,2,10,6,7] [] [] t137508 = true := by
  decide +kernel
def t137507 : CertTree := (.conflictDup 0 3 5 7)
theorem t137507_ok : checkTreeNode 11 72 11 [3,1,8,0,5,10,2,0,6,7] [] [] t137507 = true := by
  decide +kernel
def t137506 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t137506_ok : checkTreeNode 11 72 11 [3,1,8,10,5,0,2,0,6,7] [] [] t137506 = true := by
  decide +kernel
def t137505 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137505_ok : checkTreeNode 11 72 11 [3,1,8,0,5,0,2,0,6,7] [10] [] t137505 = true := by
  decide +kernel
def t137504 : CertTree := (.branch false t172593 [(2,t172594),(5,t172595)])
theorem t137504_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,2,8,7,6] [] [] t137504 = true := by
  dsimp only [t137504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172593_ok,t172594_ok,t172595_ok]
  decide +kernel
def t137503 : CertTree := (.branch false t172590 [(2,t172591),(7,t172592)])
theorem t137503_ok : checkTreeNode 11 72 11 [3,1,0,5,9,8,2,0,7,6] [] [] t137503 = true := by
  dsimp only [t137503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172590_ok,t172591_ok,t172592_ok]
  decide +kernel
def t137502 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t137502_ok : checkTreeNode 11 72 11 [3,1,0,5,0,10,2,7,8,6] [] [] t137502 = true := by
  decide +kernel
def t137501 : CertTree := (.conflictDup 3 5 7 9)
theorem t137501_ok : checkTreeNode 11 72 11 [3,1,0,5,10,0,2,7,8,6] [] [] t137501 = true := by
  decide +kernel
def t137500 : CertTree := (.conflictDup 0 3 8 10)
theorem t137500_ok : checkTreeNode 11 72 11 [3,1,10,5,0,0,2,7,8,6] [] [] t137500 = true := by
  decide +kernel
def t137499 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137499_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,2,7,8,6] [10] [] t137499 = true := by
  decide +kernel
def t137498 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137498_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,2,10,8,6] [] [] t137498 = true := by
  decide +kernel
def t137497 : CertTree := (.branch false t172587 [(2,t172588),(7,t172589)])
theorem t137497_ok : checkTreeNode 11 72 11 [3,1,0,5,10,7,2,0,8,6] [] [] t137497 = true := by
  dsimp only [t137497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172587_ok,t172588_ok,t172589_ok]
  decide +kernel
def t137496 : CertTree := (.conflictDup 0 3 8 10)
theorem t137496_ok : checkTreeNode 11 72 11 [3,1,10,5,0,7,2,0,8,6] [] [] t137496 = true := by
  decide +kernel
def t137495 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137495_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,2,0,8,6] [10] [] t137495 = true := by
  decide +kernel
def t137494 : CertTree := (.branch false t172584 [(2,t172585),(7,t172586)])
theorem t137494_ok : checkTreeNode 11 72 11 [3,1,0,5,9,8,2,0,6,7] [] [] t137494 = true := by
  dsimp only [t137494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172584_ok,t172585_ok,t172586_ok]
  decide +kernel
def t98672 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t98672_ok : checkTreeNode 11 72 10 [3,1,0,0,5,9,2,8,7,6] [] [] t98672 = true := by
  decide +kernel
def t98671 : CertTree := (.advance 6 8 t137521)
theorem t98671_ok : checkTreeNode 11 72 10 [3,1,0,9,5,0,2,8,7,6] [] [] t98671 = true := by
  dsimp only [t98671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137521_ok]
  decide +kernel
def t98670 : CertTree := (.conflictDup 0 3 8 10)
theorem t98670_ok : checkTreeNode 11 72 10 [3,1,9,0,5,0,2,8,7,6] [] [] t98670 = true := by
  decide +kernel
def t98669 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98669_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,2,8,7,6] [9] [] t98669 = true := by
  decide +kernel
def t98668 : CertTree := (.branch false t137517 [(3,t137518),(5,t137519),(7,t137520)])
theorem t98668_ok : checkTreeNode 11 72 10 [3,1,8,0,5,0,2,0,7,6] [] [] t98668 = true := by
  dsimp only [t98668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137517_ok,t137518_ok,t137519_ok,t137520_ok]
  decide +kernel
def t98667 : CertTree := (.branch false t137513 [(2,t137514),(3,t137515),(5,t137516)])
theorem t98667_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,2,7,8,6] [] [] t98667 = true := by
  dsimp only [t98667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137513_ok,t137514_ok,t137515_ok,t137516_ok]
  decide +kernel
def t98666 : CertTree := (.branch false t137509 [(3,t137510),(5,t137511),(7,t137512)])
theorem t98666_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,2,0,9,6] [] [] t98666 = true := by
  dsimp only [t98666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137509_ok,t137510_ok,t137511_ok,t137512_ok]
  decide +kernel
def t98665 : CertTree := (.conflictDup 0 3 6 8)
theorem t98665_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,2,9,0,6] [] [] t98665 = true := by
  decide +kernel
def t98664 : CertTree := (.conflictDup 0 3 5 7)
theorem t98664_ok : checkTreeNode 11 72 10 [3,1,7,0,5,9,2,0,0,6] [] [] t98664 = true := by
  decide +kernel
def t98663 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t98663_ok : checkTreeNode 11 72 10 [3,1,7,9,5,0,2,0,0,6] [] [] t98663 = true := by
  decide +kernel
def t98662 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t98662_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,2,0,0,6] [9] [] t98662 = true := by
  decide +kernel
def t98661 : CertTree := (.conflictDup 4 6 7 9)
theorem t98661_ok : checkTreeNode 11 72 10 [3,1,0,0,5,9,2,8,6,7] [] [] t98661 = true := by
  decide +kernel
def t98660 : CertTree := (.conflictDup 3 5 7 9)
theorem t98660_ok : checkTreeNode 11 72 10 [3,1,0,9,5,0,2,8,6,7] [] [] t98660 = true := by
  decide +kernel
def t98659 : CertTree := (.conflictDup 0 3 8 10)
theorem t98659_ok : checkTreeNode 11 72 10 [3,1,9,0,5,0,2,8,6,7] [] [] t98659 = true := by
  decide +kernel
def t98658 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98658_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,2,8,6,7] [9] [] t98658 = true := by
  decide +kernel
def t98657 : CertTree := (.branch false t137505 [(3,t137506),(5,t137507),(7,t137508)])
theorem t98657_ok : checkTreeNode 11 72 10 [3,1,8,0,5,0,2,0,6,7] [] [] t98657 = true := by
  dsimp only [t98657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137505_ok,t137506_ok,t137507_ok,t137508_ok]
  decide +kernel
def t98656 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t98656_ok : checkTreeNode 11 72 10 [3,1,0,5,0,9,2,8,7,6] [] [] t98656 = true := by
  decide +kernel
def t98655 : CertTree := (.advance 6 8 t137504)
theorem t98655_ok : checkTreeNode 11 72 10 [3,1,0,5,9,0,2,8,7,6] [] [] t98655 = true := by
  dsimp only [t98655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137504_ok]
  decide +kernel
def t98654 : CertTree := (.conflictDup 0 3 8 10)
theorem t98654_ok : checkTreeNode 11 72 10 [3,1,9,5,0,0,2,8,7,6] [] [] t98654 = true := by
  decide +kernel
def t98653 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98653_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,2,8,7,6] [9] [] t98653 = true := by
  decide +kernel
def t98652 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t98652_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,2,9,7,6] [] [] t98652 = true := by
  decide +kernel
def t98651 : CertTree := (.advance 5 7 t137503)
theorem t98651_ok : checkTreeNode 11 72 10 [3,1,0,5,9,8,2,0,7,6] [] [] t98651 = true := by
  dsimp only [t98651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137503_ok]
  decide +kernel
def t98650 : CertTree := (.conflictDup 0 3 8 10)
theorem t98650_ok : checkTreeNode 11 72 10 [3,1,9,5,0,8,2,0,7,6] [] [] t98650 = true := by
  decide +kernel
def t98649 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98649_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,2,0,7,6] [9] [] t98649 = true := by
  decide +kernel
def t98648 : CertTree := (.branch false t137499 [(2,t137500),(4,t137501),(5,t137502)])
theorem t98648_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,2,7,8,6] [] [] t98648 = true := by
  dsimp only [t98648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137499_ok,t137500_ok,t137501_ok,t137502_ok]
  decide +kernel
def t98647 : CertTree := (.branch false t137495 [(2,t137496),(4,t137497),(7,t137498)])
theorem t98647_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,2,0,8,6] [] [] t98647 = true := by
  dsimp only [t98647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137495_ok,t137496_ok,t137497_ok,t137498_ok]
  decide +kernel
def t98646 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t98646_ok : checkTreeNode 11 72 10 [3,1,0,5,0,9,2,8,6,7] [] [] t98646 = true := by
  decide +kernel
def t98645 : CertTree := (.conflictDup 3 5 7 9)
theorem t98645_ok : checkTreeNode 11 72 10 [3,1,0,5,9,0,2,8,6,7] [] [] t98645 = true := by
  decide +kernel
def t98644 : CertTree := (.conflictDup 0 3 8 10)
theorem t98644_ok : checkTreeNode 11 72 10 [3,1,9,5,0,0,2,8,6,7] [] [] t98644 = true := by
  decide +kernel
def t98643 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98643_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,2,8,6,7] [9] [] t98643 = true := by
  decide +kernel
def t98642 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t98642_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,2,9,6,7] [] [] t98642 = true := by
  decide +kernel
def t98641 : CertTree := (.advance 5 7 t137494)
theorem t98641_ok : checkTreeNode 11 72 10 [3,1,0,5,9,8,2,0,6,7] [] [] t98641 = true := by
  dsimp only [t98641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137494_ok]
  decide +kernel
def t98640 : CertTree := (.conflictDup 0 3 8 10)
theorem t98640_ok : checkTreeNode 11 72 10 [3,1,9,5,0,8,2,0,6,7] [] [] t98640 = true := by
  decide +kernel
def t98639 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98639_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,2,0,6,7] [9] [] t98639 = true := by
  decide +kernel
def t60680 : CertTree := (.branch false t98669 [(2,t98670),(3,t98671),(5,t98672)])
theorem t60680_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,2,8,7,6] [] [] t60680 = true := by
  dsimp only [t60680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98669_ok,t98670_ok,t98671_ok,t98672_ok]
  decide +kernel
def t60679 : CertTree := (.conflictDup 4 6 8 10)
theorem t60679_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,2,0,7,6] [] [] t60679 = true := by
  decide +kernel
def t60678 : CertTree := (.conflictDup 3 5 8 10)
theorem t60678_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,2,0,7,6] [] [] t60678 = true := by
  decide +kernel
def t60677 : CertTree := (.advance 1 3 t98668)
theorem t60677_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,2,0,7,6] [] [] t60677 = true := by
  dsimp only [t60677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98668_ok]
  decide +kernel
def t60676 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60676_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,2,0,7,6] [8] [] t60676 = true := by
  decide +kernel
def t60675 : CertTree := (.advance 6 8 t98667)
theorem t60675_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,2,7,8,6] [] [] t60675 = true := by
  dsimp only [t60675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98667_ok]
  decide +kernel
def t60674 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t60674_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,2,7,0,6] [] [] t60674 = true := by
  decide +kernel
def t60673 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t60673_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,2,7,0,6] [] [] t60673 = true := by
  decide +kernel
def t60672 : CertTree := (.conflictDup 1 3 6 8)
theorem t60672_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,2,7,0,6] [] [] t60672 = true := by
  decide +kernel
def t60671 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60671_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,2,7,0,6] [8] [] t60671 = true := by
  decide +kernel
def t60670 : CertTree := (.conflictDup 4 7 8 10)
theorem t60670_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,2,0,8,6] [] [] t60670 = true := by
  decide +kernel
def t60669 : CertTree := (.dual 9999 [(1111,p 0x2a5250252712930f24418820c2),(370,p 0x2a5250252712930b24418820c2),(371,p 0xa9294091c318818c2)] [])
theorem t60669_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,2,8,0,6] [] [] t60669 = true := by
  decide +kernel
def t60668 : CertTree := (.dual 17 [(1,p 0x555290714830a41442083c718830c2),(1,p 0x154c841c420c1c318818c2)] [])
theorem t60668_ok : checkTreeNode 11 72 9 [3,1,0,8,5,7,2,0,0,6] [] [] t60668 = true := by
  decide +kernel
def t60667 : CertTree := (.conflictDup 1 3 5 7)
theorem t60667_ok : checkTreeNode 11 72 9 [3,1,8,0,5,7,2,0,0,6] [] [] t60667 = true := by
  decide +kernel
def t60666 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60666_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,2,0,0,6] [8] [] t60666 = true := by
  decide +kernel
def t60665 : CertTree := (.branch false t98662 [(3,t98663),(5,t98664),(7,t98665),(8,t98666)])
theorem t60665_ok : checkTreeNode 11 72 9 [3,1,7,0,5,0,2,0,0,6] [] [] t60665 = true := by
  dsimp only [t60665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98662_ok,t98663_ok,t98664_ok,t98665_ok,t98666_ok]
  decide +kernel
def t60664 : CertTree := (.branch false t98658 [(2,t98659),(3,t98660),(5,t98661)])
theorem t60664_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,2,8,6,7] [] [] t60664 = true := by
  dsimp only [t60664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98658_ok,t98659_ok,t98660_ok,t98661_ok]
  decide +kernel
def t60663 : CertTree := (.conflictDup 4 6 8 10)
theorem t60663_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,2,0,6,7] [] [] t60663 = true := by
  decide +kernel
def t60662 : CertTree := (.conflictDup 3 5 8 10)
theorem t60662_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,2,0,6,7] [] [] t60662 = true := by
  decide +kernel
def t60661 : CertTree := (.advance 1 3 t98657)
theorem t60661_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,2,0,6,7] [] [] t60661 = true := by
  dsimp only [t60661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98657_ok]
  decide +kernel
def t60660 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60660_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,2,0,6,7] [8] [] t60660 = true := by
  decide +kernel
def t60659 : CertTree := (.branch false t98653 [(2,t98654),(4,t98655),(5,t98656)])
theorem t60659_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,2,8,7,6] [] [] t60659 = true := by
  dsimp only [t60659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98653_ok,t98654_ok,t98655_ok,t98656_ok]
  decide +kernel
def t60658 : CertTree := (.branch false t98649 [(2,t98650),(4,t98651),(7,t98652)])
theorem t60658_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,2,0,7,6] [] [] t60658 = true := by
  dsimp only [t60658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98649_ok,t98650_ok,t98651_ok,t98652_ok]
  decide +kernel
def t60657 : CertTree := (.conflictDup 3 5 8 10)
theorem t60657_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,2,0,7,6] [] [] t60657 = true := by
  decide +kernel
def t60656 : CertTree := (.conflictDup 2 4 8 10)
theorem t60656_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,2,0,7,6] [] [] t60656 = true := by
  decide +kernel
def t60655 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60655_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,2,0,7,6] [8] [] t60655 = true := by
  decide +kernel
def t60654 : CertTree := (.advance 6 8 t98648)
theorem t60654_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,2,7,8,6] [] [] t60654 = true := by
  dsimp only [t60654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98648_ok]
  decide +kernel
def t60653 : CertTree := (.dual 10001 [(217,p 0x54a4a0524e292622414834618820c2),(870,p 0x54a4a0524e252622314824418820c2),(435,p 0x2a525025271e314824418820c2)] [])
theorem t60653_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,2,7,0,6] [] [] t60653 = true := by
  decide +kernel
def t60652 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t60652_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,2,7,0,6] [] [] t60652 = true := by
  decide +kernel
def t60651 : CertTree := (.conflictDup 1 3 6 8)
theorem t60651_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,2,7,0,6] [] [] t60651 = true := by
  decide +kernel
def t60650 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t60650_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,2,7,0,6] [8] [] t60650 = true := by
  decide +kernel
def t60649 : CertTree := (.advance 5 7 t98647)
theorem t60649_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,2,0,8,6] [] [] t60649 = true := by
  dsimp only [t60649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98647_ok]
  decide +kernel
def t60648 : CertTree := (.dual 10001 [(217,p 0x54a4a0524e292622414834618820c2),(870,p 0x54a4a0524e252622314824418820c2),(435,p 0x2a525025271e314824418820c2)] [])
theorem t60648_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,2,8,0,6] [] [] t60648 = true := by
  decide +kernel
def t60647 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60647_ok : checkTreeNode 11 72 9 [3,1,0,5,8,7,2,0,0,6] [] [] t60647 = true := by
  decide +kernel
def t60646 : CertTree := (.conflictDup 1 3 5 7)
theorem t60646_ok : checkTreeNode 11 72 9 [3,1,8,5,0,7,2,0,0,6] [] [] t60646 = true := by
  decide +kernel
def t60645 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60645_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,2,0,0,6] [8] [] t60645 = true := by
  decide +kernel
def t60644 : CertTree := (.branch false t98643 [(2,t98644),(4,t98645),(5,t98646)])
theorem t60644_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,2,8,6,7] [] [] t60644 = true := by
  dsimp only [t60644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98643_ok,t98644_ok,t98645_ok,t98646_ok]
  decide +kernel
def t60643 : CertTree := (.branch false t98639 [(2,t98640),(4,t98641),(7,t98642)])
theorem t60643_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,2,0,6,7] [] [] t60643 = true := by
  dsimp only [t60643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98639_ok,t98640_ok,t98641_ok,t98642_ok]
  decide +kernel
def t60642 : CertTree := (.conflictDup 3 5 8 10)
theorem t60642_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,2,0,6,7] [] [] t60642 = true := by
  decide +kernel
def t60641 : CertTree := (.conflictDup 2 4 8 10)
theorem t60641_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,2,0,6,7] [] [] t60641 = true := by
  decide +kernel
def t60640 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60640_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,2,0,6,7] [8] [] t60640 = true := by
  decide +kernel
def t30965 : CertTree := (.branch false t60676 [(2,t60677),(3,t60678),(5,t60679),(7,t60680)])
theorem t30965_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,2,0,7,6] [] [] t30965 = true := by
  dsimp only [t30965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60676_ok,t60677_ok,t60678_ok,t60679_ok,t60680_ok]
  decide +kernel
def t30964 : CertTree := (.branch false t60671 [(2,t60672),(3,t60673),(5,t60674),(8,t60675)])
theorem t30964_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,2,7,0,6] [] [] t30964 = true := by
  dsimp only [t30964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60671_ok,t60672_ok,t60673_ok,t60674_ok,t60675_ok]
  decide +kernel
def t30963 : CertTree := (.branch false t60666 [(2,t60667),(3,t60668),(7,t60669),(8,t60670)])
theorem t30963_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,2,0,0,6] [] [] t30963 = true := by
  dsimp only [t30963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60666_ok,t60667_ok,t60668_ok,t60669_ok,t60670_ok]
  decide +kernel
def t30962 : CertTree := (.dual 9 [(1,p 0xaaa520e4c831439882c518828c2)] [])
theorem t30962_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,2,0,0,6] [] [] t30962 = true := by
  decide +kernel
def t30961 : CertTree := (.advance 1 3 t60665)
theorem t30961_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,2,0,0,6] [] [] t30961 = true := by
  dsimp only [t30961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60665_ok]
  decide +kernel
def t30960 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30960_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,2,0,0,6] [7] [] t30960 = true := by
  decide +kernel
def t30959 : CertTree := (.branch false t60660 [(2,t60661),(3,t60662),(5,t60663),(7,t60664)])
theorem t30959_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,2,0,6,7] [] [] t30959 = true := by
  dsimp only [t30959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60660_ok,t60661_ok,t60662_ok,t60663_ok,t60664_ok]
  decide +kernel
def t30958 : CertTree := (.dual 10000 [(667,p 0x15294914a40a51c992628f2c518828c2),(333,p 0x15294914a40a51c890628b2c518828c2),(333,p 0xa94a48a52078e628b1c318818c2)] [])
theorem t30958_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,2,7,6,0] [] [] t30958 = true := by
  decide +kernel
def t30957 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30957_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,2,0,6,0] [] [] t30957 = true := by
  decide +kernel
def t30956 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2)] [])
theorem t30956_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,2,0,6,0] [] [] t30956 = true := by
  decide +kernel
def t30955 : CertTree := (.dual 10000 [(909,p 0x1529492a520e44831468a41852082902),(909,p 0x15294926420e3c73142908),(4546,p 0x5294)] [])
theorem t30955_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,2,0,6,0] [] [] t30955 = true := by
  decide +kernel
def t30954 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t30954_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,2,0,6,0] [7] [] t30954 = true := by
  decide +kernel
def t30953 : CertTree := (.branch false t60655 [(2,t60656),(4,t60657),(5,t60658),(7,t60659)])
theorem t30953_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,2,0,7,6] [] [] t30953 = true := by
  dsimp only [t30953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60655_ok,t60656_ok,t60657_ok,t60658_ok,t60659_ok]
  decide +kernel
def t30952 : CertTree := (.branch false t60650 [(2,t60651),(4,t60652),(5,t60653),(8,t60654)])
theorem t30952_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,2,7,0,6] [] [] t30952 = true := by
  dsimp only [t30952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60650_ok,t60651_ok,t60652_ok,t60653_ok,t60654_ok]
  decide +kernel
def t30951 : CertTree := (.branch false t60645 [(2,t60646),(4,t60647),(7,t60648),(8,t60649)])
theorem t30951_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,2,0,0,6] [] [] t30951 = true := by
  dsimp only [t30951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60645_ok,t60646_ok,t60647_ok,t60648_ok,t60649_ok]
  decide +kernel
def t30950 : CertTree := (.dual 9 [(1,p 0xaaa520e4c831439882c518828c2)] [])
theorem t30950_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,2,0,0,6] [] [] t30950 = true := by
  decide +kernel
def t30949 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t30949_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,2,0,0,6] [] [] t30949 = true := by
  decide +kernel
def t30948 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t30948_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,2,0,0,6] [7] [] t30948 = true := by
  decide +kernel
def t30947 : CertTree := (.branch false t60640 [(2,t60641),(4,t60642),(5,t60643),(7,t60644)])
theorem t30947_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,2,0,6,7] [] [] t30947 = true := by
  dsimp only [t30947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60640_ok,t60641_ok,t60642_ok,t60643_ok,t60644_ok]
  decide +kernel
def t30946 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t30946_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,2,7,6,0] [] [] t30946 = true := by
  decide +kernel
def t30945 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30945_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,2,0,6,0] [] [] t30945 = true := by
  decide +kernel
def t30944 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2)] [])
theorem t30944_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,2,0,6,0] [] [] t30944 = true := by
  decide +kernel
def t30943 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30943_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,2,0,6,0] [] [] t30943 = true := by
  decide +kernel
def t30942 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30942_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,2,0,6,0] [7] [] t30942 = true := by
  decide +kernel
def t12919 : CertTree := (.branch false t30960 [(2,t30961),(3,t30962),(5,t30963),(7,t30964),(8,t30965)])
theorem t12919_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,2,0,0,6] [] [] t12919 = true := by
  dsimp only [t12919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30960_ok,t30961_ok,t30962_ok,t30963_ok,t30964_ok,t30965_ok]
  decide +kernel
def t12918 : CertTree := (.branch false t30954 [(2,t30955),(3,t30956),(5,t30957),(7,t30958),(9,t30959)])
theorem t12918_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,2,0,6,0] [] [] t12918 = true := by
  dsimp only [t12918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30954_ok,t30955_ok,t30956_ok,t30957_ok,t30958_ok,t30959_ok]
  decide +kernel
def t12917 : CertTree := (.dual 10002 [(714,p 0x2aa94940a49c990628f2c518828c2),(715,p 0x2aa94940a49c88e628b24418818c2),(714,p 0x2a4a52)] [])
theorem t12917_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,2,6,0,0] [] [] t12917 = true := by
  decide +kernel
def t12916 : CertTree := (.dual 9999 [(154,p 0x2aaaa520e29061482913c718838c2),(615,p 0x2aaaa520e250612828f2c518820c2),(923,p 0xaaa890838b1c318818c2),(1693,p 0x2a4a52)] [])
theorem t12916_ok : checkTreeNode 11 72 7 [3,1,0,0,5,6,2,0,0,0] [] [] t12916 = true := by
  decide +kernel
def t12915 : CertTree := (.dual 10001 [(556,p 0x2aaaa520e4c931441882c518828c2),(555,p 0x2aaaa520e44731439882c518828c2),(2222,p 0x2a4a52)] [])
theorem t12915_ok : checkTreeNode 11 72 7 [3,1,0,6,5,0,2,0,0,0] [] [] t12915 = true := by
  decide +kernel
def t12914 : CertTree := (.dual 10000 [(1111,p 0x2aaaa520e4c831468a41852082902),(556,p 0x5494a4398c),(5000,p 0x5294)] [])
theorem t12914_ok : checkTreeNode 11 72 7 [3,1,6,0,5,0,2,0,0,0] [] [] t12914 = true := by
  decide +kernel
def t12913 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t12913_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,2,0,0,0] [6] [] t12913 = true := by
  decide +kernel
def t12912 : CertTree := (.branch false t30948 [(2,t30949),(4,t30950),(5,t30951),(7,t30952),(8,t30953)])
theorem t12912_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,2,0,0,6] [] [] t12912 = true := by
  dsimp only [t12912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30948_ok,t30949_ok,t30950_ok,t30951_ok,t30952_ok,t30953_ok]
  decide +kernel
def t12911 : CertTree := (.branch false t30942 [(2,t30943),(4,t30944),(5,t30945),(7,t30946),(9,t30947)])
theorem t12911_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,2,0,6,0] [] [] t12911 = true := by
  dsimp only [t12911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30942_ok,t30943_ok,t30944_ok,t30945_ok,t30946_ok,t30947_ok]
  decide +kernel
def t12910 : CertTree := (.dual 10001 [(667,p 0x2aa94940a49c9a241482c518828c2),(666,p 0x2aa94940a49c89a314824418820c2),(1334,p 0x2a4a52)] [])
theorem t12910_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,2,6,0,0] [] [] t12910 = true := by
  decide +kernel
def t12909 : CertTree := (.dual 10003 [(455,p 0x2aaaa520e25061e39482c518820c2),(454,p 0x2aaaa4a0e25061e39482c518820c2),(455,p 0x2aaaa4a0e25061e394824418820c2),(1363,p 0x2a4a52)] [])
theorem t12909_ok : checkTreeNode 11 72 7 [3,1,0,5,0,6,2,0,0,0] [] [] t12909 = true := by
  decide +kernel
def t12908 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e4c731439882c518820c2),(666,p 0x2aaaa520e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t12908_ok : checkTreeNode 11 72 7 [3,1,0,5,6,0,2,0,0,0] [] [] t12908 = true := by
  decide +kernel
def t12907 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t12907_ok : checkTreeNode 11 72 7 [3,1,6,5,0,0,2,0,0,0] [] [] t12907 = true := by
  decide +kernel
def t12906 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t12906_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,2,0,0,0] [6] [] t12906 = true := by
  decide +kernel
def t4117 : CertTree := (.branch false t12913 [(2,t12914),(3,t12915),(5,t12916),(7,t12917),(8,t12918),(9,t12919)])
theorem t4117_ok : checkTreeNode 11 72 6 [3,1,0,0,5,0,2,0,0,0] [] [] t4117 = true := by
  dsimp only [t4117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12913_ok,t12914_ok,t12915_ok,t12916_ok,t12917_ok,t12918_ok,t12919_ok]
  decide +kernel
def t4116 : CertTree := (.branch false t12906 [(2,t12907),(4,t12908),(5,t12909),(7,t12910),(8,t12911),(9,t12912)])
theorem t4116_ok : checkTreeNode 11 72 6 [3,1,0,5,0,0,2,0,0,0] [] [] t4116 = true := by
  dsimp only [t4116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12906_ok,t12907_ok,t12908_ok,t12909_ok,t12910_ok,t12911_ok,t12912_ok]
  decide +kernel
end Pure11L72
