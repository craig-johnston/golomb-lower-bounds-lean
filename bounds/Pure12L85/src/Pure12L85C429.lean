import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210200 : CertTree := (.conflictDup 1 3 8 11)
theorem t210200_ok : checkTreeNode 12 85 17 [1,2,16,8,9,4,10,15,7,5,6] [] [] t210200 = true := by
  decide +kernel
def t210199 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210199_ok : checkTreeNode 12 85 17 [1,2,0,8,9,4,10,15,7,5,6] [16] [] t210199 = true := by
  decide +kernel
def t208151 : CertTree := (.branch false t210199 [(2,t210200)])
theorem t208151_ok : checkTreeNode 12 85 16 [1,2,0,8,9,4,10,15,7,5,6] [] [] t208151 = true := by
  dsimp only [t208151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210199_ok,t210200_ok]
  decide +kernel
def t208150 : CertTree := (.conflictDup 0 3 8 11)
theorem t208150_ok : checkTreeNode 12 85 16 [1,2,15,8,9,4,10,0,7,5,6] [] [] t208150 = true := by
  decide +kernel
def t208149 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208149_ok : checkTreeNode 12 85 16 [1,2,0,8,9,4,10,0,7,5,6] [15] [] t208149 = true := by
  decide +kernel
def t208148 : CertTree := (.conflictDup 3 6 7 9)
theorem t208148_ok : checkTreeNode 12 85 16 [1,2,0,8,9,4,10,15,6,5,7] [] [] t208148 = true := by
  decide +kernel
def t208147 : CertTree := (.conflictDup 0 3 8 11)
theorem t208147_ok : checkTreeNode 12 85 16 [1,2,15,8,9,4,10,0,6,5,7] [] [] t208147 = true := by
  decide +kernel
def t208146 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208146_ok : checkTreeNode 12 85 16 [1,2,0,8,9,4,10,0,6,5,7] [15] [] t208146 = true := by
  decide +kernel
def t201642 : CertTree := (.branch false t208149 [(2,t208150),(7,t208151)])
theorem t201642_ok : checkTreeNode 12 85 15 [1,2,0,8,9,4,10,0,7,5,6] [] [] t201642 = true := by
  dsimp only [t201642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208149_ok,t208150_ok,t208151_ok]
  decide +kernel
def t201641 : CertTree := (.branch false t208146 [(2,t208147),(7,t208148)])
theorem t201641_ok : checkTreeNode 12 85 15 [1,2,0,8,9,4,10,0,6,5,7] [] [] t201641 = true := by
  dsimp only [t201641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208146_ok,t208147_ok,t208148_ok]
  decide +kernel
def t186597 : CertTree := (.advance 5 7 t201642)
theorem t186597_ok : checkTreeNode 12 85 14 [1,2,0,8,9,4,10,0,7,5,6] [] [] t186597 = true := by
  dsimp only [t186597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201642_ok]
  decide +kernel
def t186596 : CertTree := (.conflictDup 6 8 8 11)
theorem t186596_ok : checkTreeNode 12 85 14 [1,2,0,10,8,4,13,7,9,5,6] [] [] t186596 = true := by
  decide +kernel
def t186595 : CertTree := (.conflictDup 0 3 7 9)
theorem t186595_ok : checkTreeNode 12 85 14 [1,2,13,10,8,4,0,7,9,5,6] [] [] t186595 = true := by
  decide +kernel
def t186594 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186594_ok : checkTreeNode 12 85 14 [1,2,0,10,8,4,0,7,9,5,6] [13] [] t186594 = true := by
  decide +kernel
def t186593 : CertTree := (.advance 5 7 t201641)
theorem t186593_ok : checkTreeNode 12 85 14 [1,2,0,8,9,4,10,0,6,5,7] [] [] t186593 = true := by
  dsimp only [t186593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201641_ok]
  decide +kernel
def t157762 : CertTree := (.advance 4 6 t186597)
theorem t157762_ok : checkTreeNode 12 85 13 [1,2,0,8,9,4,10,0,7,5,6] [] [] t157762 = true := by
  dsimp only [t157762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186597_ok]
  decide +kernel
def t157761 : CertTree := (.branch false t186594 [(2,t186595),(6,t186596)])
theorem t157761_ok : checkTreeNode 12 85 13 [1,2,0,10,8,4,0,7,9,5,6] [] [] t157761 = true := by
  dsimp only [t157761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186594_ok,t186595_ok,t186596_ok]
  decide +kernel
def t157760 : CertTree := (.conflictDup 3 6 6 8)
theorem t157760_ok : checkTreeNode 12 85 13 [1,2,0,7,9,4,12,8,10,5,6] [] [] t157760 = true := by
  decide +kernel
def t157759 : CertTree := (.conflictDup 1 4 8 11)
theorem t157759_ok : checkTreeNode 12 85 13 [1,2,12,7,9,4,0,8,10,5,6] [] [] t157759 = true := by
  decide +kernel
def t157758 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157758_ok : checkTreeNode 12 85 13 [1,2,0,7,9,4,0,8,10,5,6] [12] [] t157758 = true := by
  decide +kernel
def t157757 : CertTree := (.advance 4 6 t186593)
theorem t157757_ok : checkTreeNode 12 85 13 [1,2,0,8,9,4,10,0,6,5,7] [] [] t157757 = true := by
  dsimp only [t157757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186593_ok]
  decide +kernel
def t117834 : CertTree := (.advance 8 10 t157762)
theorem t117834_ok : checkTreeNode 12 85 12 [1,2,0,8,9,4,10,0,7,5,6] [] [] t117834 = true := by
  dsimp only [t117834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157762_ok]
  decide +kernel
def t117833 : CertTree := (.advance 4 6 t157761)
theorem t117833_ok : checkTreeNode 12 85 12 [1,2,0,10,8,4,0,7,9,5,6] [] [] t117833 = true := by
  dsimp only [t117833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157761_ok]
  decide +kernel
def t117832 : CertTree := (.branch false t157758 [(2,t157759),(6,t157760)])
theorem t117832_ok : checkTreeNode 12 85 12 [1,2,0,7,9,4,0,8,10,5,6] [] [] t117832 = true := by
  dsimp only [t117832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157758_ok,t157759_ok,t157760_ok]
  decide +kernel
def t117831 : CertTree := (.advance 9 11 t157757)
theorem t117831_ok : checkTreeNode 12 85 12 [1,2,0,8,9,4,10,0,6,5,7] [] [] t117831 = true := by
  dsimp only [t117831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157757_ok]
  decide +kernel
def t79609 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t79609_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,10,9,7,5,6] [] [] t79609 = true := by
  decide +kernel
def t79608 : CertTree := (.conflictDup 3 5 8 11)
theorem t79608_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,0,9,7,5,6] [] [] t79608 = true := by
  decide +kernel
def t79607 : CertTree := (.conflictDup 2 4 8 11)
theorem t79607_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,0,9,7,5,6] [] [] t79607 = true := by
  decide +kernel
def t79606 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79606_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,0,9,7,5,6] [10] [] t79606 = true := by
  decide +kernel
def t79605 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79605_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,10,7,5,6] [] [] t79605 = true := by
  decide +kernel
def t79604 : CertTree := (.conflictDup 3 5 8 11)
theorem t79604_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,9,0,7,5,6] [] [] t79604 = true := by
  decide +kernel
def t79603 : CertTree := (.conflictDup 2 4 8 11)
theorem t79603_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,9,0,7,5,6] [] [] t79603 = true := by
  decide +kernel
def t79602 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79602_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,0,7,5,6] [10] [] t79602 = true := by
  decide +kernel
def t79601 : CertTree := (.conflictDup 3 5 7 9)
theorem t79601_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,10,7,5,6] [] [] t79601 = true := by
  decide +kernel
def t79600 : CertTree := (.advance 9 11 t117834)
theorem t79600_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,10,0,7,5,6] [] [] t79600 = true := by
  dsimp only [t79600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117834_ok]
  decide +kernel
def t79599 : CertTree := (.conflictDup 2 4 8 11)
theorem t79599_ok : checkTreeNode 12 85 11 [1,2,10,8,9,4,0,0,7,5,6] [] [] t79599 = true := by
  decide +kernel
def t79598 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79598_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,0,7,5,6] [10] [] t79598 = true := by
  decide +kernel
def t79597 : CertTree := (.conflictDup 6 8 8 10)
theorem t79597_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,8,7,10,5,6] [] [] t79597 = true := by
  decide +kernel
def t79596 : CertTree := (.conflictDup 3 5 5 8)
theorem t79596_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,8,7,0,5,6] [] [] t79596 = true := by
  decide +kernel
def t79595 : CertTree := (.conflictDup 2 4 5 8)
theorem t79595_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,8,7,0,5,6] [] [] t79595 = true := by
  decide +kernel
def t79594 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79594_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,8,7,0,5,6] [10] [] t79594 = true := by
  decide +kernel
def t79593 : CertTree := (.conflictDup 5 7 8 10)
theorem t79593_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,10,7,9,5,6] [] [] t79593 = true := by
  decide +kernel
def t79592 : CertTree := (.advance 9 11 t117833)
theorem t79592_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,0,7,9,5,6] [] [] t79592 = true := by
  dsimp only [t79592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117833_ok]
  decide +kernel
def t79591 : CertTree := (.conflictDup 1 3 4 6)
theorem t79591_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,0,7,9,5,6] [] [] t79591 = true := by
  decide +kernel
def t79590 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79590_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,0,7,9,5,6] [10] [] t79590 = true := by
  decide +kernel
def t79589 : CertTree := (.conflictDup 4 7 8 11)
theorem t79589_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,9,7,10,5,6] [] [] t79589 = true := by
  decide +kernel
def t79588 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79588_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,9,7,0,5,6] [] [] t79588 = true := by
  decide +kernel
def t79587 : CertTree := (.conflictDup 0 3 5 7)
theorem t79587_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,9,7,0,5,6] [] [] t79587 = true := by
  decide +kernel
def t79586 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79586_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,9,7,0,5,6] [10] [] t79586 = true := by
  decide +kernel
def t79585 : CertTree := (.conflictDup 3 6 8 11)
theorem t79585_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,0,7,10,5,6] [] [] t79585 = true := by
  decide +kernel
def t79584 : CertTree := (.conflictDup 3 5 6 8)
theorem t79584_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,10,7,0,5,6] [] [] t79584 = true := by
  decide +kernel
def t79583 : CertTree := (.conflictDup 1 3 4 6)
theorem t79583_ok : checkTreeNode 12 85 11 [1,2,10,9,8,4,0,7,0,5,6] [] [] t79583 = true := by
  decide +kernel
def t79582 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79582_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,0,7,0,5,6] [10] [] t79582 = true := by
  decide +kernel
def t79581 : CertTree := (.conflictDup 5 7 8 10)
theorem t79581_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,10,7,9,5,6] [] [] t79581 = true := by
  decide +kernel
def t79580 : CertTree := (.conflictDup 4 6 8 10)
theorem t79580_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,0,7,9,5,6] [] [] t79580 = true := by
  decide +kernel
def t79579 : CertTree := (.conflictDup 1 4 8 11)
theorem t79579_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,0,7,9,5,6] [] [] t79579 = true := by
  decide +kernel
def t79578 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79578_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,0,7,9,5,6] [10] [] t79578 = true := by
  decide +kernel
def t79577 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79577_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,7,10,5,6] [] [] t79577 = true := by
  decide +kernel
def t79576 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79576_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,9,7,0,5,6] [] [] t79576 = true := by
  decide +kernel
def t79575 : CertTree := (.conflictDup 1 4 5 8)
theorem t79575_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,9,7,0,5,6] [] [] t79575 = true := by
  decide +kernel
def t79574 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79574_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,7,0,5,6] [10] [] t79574 = true := by
  decide +kernel
def t79573 : CertTree := (.conflictDup 3 6 8 11)
theorem t79573_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,7,10,5,6] [] [] t79573 = true := by
  decide +kernel
def t79572 : CertTree := (.conflictDup 3 5 6 8)
theorem t79572_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,10,7,0,5,6] [] [] t79572 = true := by
  decide +kernel
def t79571 : CertTree := (.conflictDup 0 3 4 6)
theorem t79571_ok : checkTreeNode 12 85 11 [1,2,10,8,9,4,0,7,0,5,6] [] [] t79571 = true := by
  decide +kernel
def t79570 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79570_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,7,0,5,6] [10] [] t79570 = true := by
  decide +kernel
def t79569 : CertTree := (.conflictDup 6 8 8 11)
theorem t79569_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,10,9,8,5,6] [] [] t79569 = true := by
  decide +kernel
def t79568 : CertTree := (.conflictDup 3 5 7 9)
theorem t79568_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,0,9,8,5,6] [] [] t79568 = true := by
  decide +kernel
def t79567 : CertTree := (.conflictDup 1 4 8 11)
theorem t79567_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,0,9,8,5,6] [] [] t79567 = true := by
  decide +kernel
def t79566 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79566_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,0,9,8,5,6] [10] [] t79566 = true := by
  decide +kernel
def t79565 : CertTree := (.conflictDup 5 7 8 10)
theorem t79565_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,10,8,9,5,6] [] [] t79565 = true := by
  decide +kernel
def t79564 : CertTree := (.conflictDup 4 6 8 10)
theorem t79564_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,0,8,9,5,6] [] [] t79564 = true := by
  decide +kernel
def t79563 : CertTree := (.conflictDup 0 4 8 11)
theorem t79563_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,0,8,9,5,6] [] [] t79563 = true := by
  decide +kernel
def t79562 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79562_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,0,8,9,5,6] [10] [] t79562 = true := by
  decide +kernel
def t79561 : CertTree := (.conflictDup 5 8 8 11)
theorem t79561_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,9,8,10,5,6] [] [] t79561 = true := by
  decide +kernel
def t79560 : CertTree := (.conflictDup 3 5 6 8)
theorem t79560_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,9,8,0,5,6] [] [] t79560 = true := by
  decide +kernel
def t79559 : CertTree := (.conflictDup 2 4 6 8)
theorem t79559_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,9,8,0,5,6] [] [] t79559 = true := by
  decide +kernel
def t79558 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79558_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,9,8,0,5,6] [10] [] t79558 = true := by
  decide +kernel
def t79557 : CertTree := (.advance 9 11 t117832)
theorem t79557_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,0,8,10,5,6] [] [] t79557 = true := by
  dsimp only [t79557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117832_ok]
  decide +kernel
def t79556 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79556_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,10,8,0,5,6] [] [] t79556 = true := by
  decide +kernel
def t79555 : CertTree := (.conflictDup 0 3 4 6)
theorem t79555_ok : checkTreeNode 12 85 11 [1,2,10,7,9,4,0,8,0,5,6] [] [] t79555 = true := by
  decide +kernel
def t79554 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79554_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,0,8,0,5,6] [10] [] t79554 = true := by
  decide +kernel
def t79553 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79553_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,10,9,5,6] [] [] t79553 = true := by
  decide +kernel
def t79552 : CertTree := (.conflictDup 4 6 8 10)
theorem t79552_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,8,0,9,5,6] [] [] t79552 = true := by
  decide +kernel
def t79551 : CertTree := (.conflictDup 0 4 8 11)
theorem t79551_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,8,0,9,5,6] [] [] t79551 = true := by
  decide +kernel
def t79550 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79550_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,0,9,5,6] [10] [] t79550 = true := by
  decide +kernel
def t79549 : CertTree := (.conflictDup 5 8 8 11)
theorem t79549_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,9,10,5,6] [] [] t79549 = true := by
  decide +kernel
def t79548 : CertTree := (.conflictDup 3 5 6 8)
theorem t79548_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,8,9,0,5,6] [] [] t79548 = true := by
  decide +kernel
def t79547 : CertTree := (.conflictDup 2 4 6 8)
theorem t79547_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,8,9,0,5,6] [] [] t79547 = true := by
  decide +kernel
def t79546 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79546_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,9,0,5,6] [10] [] t79546 = true := by
  decide +kernel
def t79545 : CertTree := (.conflictDup 4 7 8 11)
theorem t79545_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,8,0,10,5,6] [] [] t79545 = true := by
  decide +kernel
def t79544 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79544_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,8,10,0,5,6] [] [] t79544 = true := by
  decide +kernel
def t79543 : CertTree := (.conflictDup 1 3 5 7)
theorem t79543_ok : checkTreeNode 12 85 11 [1,2,10,7,9,4,8,0,0,5,6] [] [] t79543 = true := by
  decide +kernel
def t79542 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79542_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,8,0,0,5,6] [10] [] t79542 = true := by
  decide +kernel
def t79541 : CertTree := (.conflictDup 3 6 7 9)
theorem t79541_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,0,10,9,5,6] [] [] t79541 = true := by
  decide +kernel
def t79540 : CertTree := (.conflictDup 5 7 8 10)
theorem t79540_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,10,0,9,5,6] [] [] t79540 = true := by
  decide +kernel
def t79539 : CertTree := (.conflictDup 0 4 8 11)
theorem t79539_ok : checkTreeNode 12 85 11 [1,2,10,7,8,4,0,0,9,5,6] [] [] t79539 = true := by
  decide +kernel
def t79538 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79538_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,0,0,9,5,6] [10] [] t79538 = true := by
  decide +kernel
def t79537 : CertTree := (.conflictDup 3 5 8 10)
theorem t79537_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,0,9,10,5,6] [] [] t79537 = true := by
  decide +kernel
def t79536 : CertTree := (.conflictDup 3 6 6 8)
theorem t79536_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,10,9,0,5,6] [] [] t79536 = true := by
  decide +kernel
def t79535 : CertTree := (.conflictDup 1 3 4 6)
theorem t79535_ok : checkTreeNode 12 85 11 [1,2,10,7,8,4,0,9,0,5,6] [] [] t79535 = true := by
  decide +kernel
def t79534 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79534_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,0,9,0,5,6] [10] [] t79534 = true := by
  decide +kernel
def t79533 : CertTree := (.conflictDup 4 7 8 11)
theorem t79533_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,9,0,10,5,6] [] [] t79533 = true := by
  decide +kernel
def t79532 : CertTree := (.conflictDup 3 6 6 8)
theorem t79532_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,9,10,0,5,6] [] [] t79532 = true := by
  decide +kernel
def t79531 : CertTree := (.conflictDup 0 3 5 7)
theorem t79531_ok : checkTreeNode 12 85 11 [1,2,10,7,8,4,9,0,0,5,6] [] [] t79531 = true := by
  decide +kernel
def t79530 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79530_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,9,0,0,5,6] [10] [] t79530 = true := by
  decide +kernel
def t79529 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t79529_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,10,6,5,7] [] [] t79529 = true := by
  decide +kernel
def t79528 : CertTree := (.conflictDup 3 5 8 11)
theorem t79528_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,9,0,6,5,7] [] [] t79528 = true := by
  decide +kernel
def t79527 : CertTree := (.conflictDup 1 3 9 11)
theorem t79527_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,9,0,6,5,7] [] [] t79527 = true := by
  decide +kernel
def t79526 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79526_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,0,6,5,7] [10] [] t79526 = true := by
  decide +kernel
def t79525 : CertTree := (.conflictDup 3 6 7 10)
theorem t79525_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,10,6,5,7] [] [] t79525 = true := by
  decide +kernel
def t79524 : CertTree := (.advance 8 10 t117831)
theorem t79524_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,10,0,6,5,7] [] [] t79524 = true := by
  dsimp only [t79524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117831_ok]
  decide +kernel
def t79523 : CertTree := (.conflictDup 1 3 9 11)
theorem t79523_ok : checkTreeNode 12 85 11 [1,2,10,8,9,4,0,0,6,5,7] [] [] t79523 = true := by
  decide +kernel
def t79522 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79522_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,0,6,5,7] [10] [] t79522 = true := by
  decide +kernel
def t43694 : CertTree := (.branch false t79606 [(2,t79607),(4,t79608),(6,t79609)])
theorem t43694_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,9,7,5,6] [] [] t43694 = true := by
  dsimp only [t43694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79606_ok,t79607_ok,t79608_ok,t79609_ok]
  decide +kernel
def t43693 : CertTree := (.branch false t79602 [(2,t79603),(4,t79604),(7,t79605)])
theorem t43693_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,0,7,5,6] [] [] t43693 = true := by
  dsimp only [t43693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79602_ok,t79603_ok,t79604_ok,t79605_ok]
  decide +kernel
def t43692 : CertTree := (.branch false t79598 [(2,t79599),(6,t79600),(7,t79601)])
theorem t43692_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,0,7,5,6] [] [] t43692 = true := by
  dsimp only [t43692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79598_ok,t79599_ok,t79600_ok,t79601_ok]
  decide +kernel
def t43691 : CertTree := (.conflictDup 1 3 9 11)
theorem t43691_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,0,7,5,6] [] [] t43691 = true := by
  decide +kernel
def t43690 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43690_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,0,7,5,6] [9] [] t43690 = true := by
  decide +kernel
def t43689 : CertTree := (.conflictDup 5 7 8 10)
theorem t43689_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,9,7,8,5,6] [] [] t43689 = true := by
  decide +kernel
def t43688 : CertTree := (.conflictDup 4 6 8 10)
theorem t43688_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,0,7,8,5,6] [] [] t43688 = true := by
  decide +kernel
def t43687 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t43687_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,0,7,8,5,6] [] [] t43687 = true := by
  decide +kernel
def t43686 : CertTree := (.conflictDup 1 3 9 11)
theorem t43686_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,0,7,8,5,6] [] [] t43686 = true := by
  decide +kernel
def t43685 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t43685_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,0,7,8,5,6] [9] [] t43685 = true := by
  decide +kernel
def t43684 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t43684_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,8,7,9,5,6] [] [] t43684 = true := by
  decide +kernel
def t43683 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43683_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,8,7,0,5,6] [] [] t43683 = true := by
  decide +kernel
def t43682 : CertTree := (.branch false t79594 [(2,t79595),(4,t79596),(8,t79597)])
theorem t43682_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,8,7,0,5,6] [] [] t43682 = true := by
  dsimp only [t43682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79594_ok,t79595_ok,t79596_ok,t79597_ok]
  decide +kernel
def t43681 : CertTree := (.conflictDup 1 3 9 11)
theorem t43681_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,8,7,0,5,6] [] [] t43681 = true := by
  decide +kernel
def t43680 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t43680_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,8,7,0,5,6] [9] [] t43680 = true := by
  decide +kernel
def t43679 : CertTree := (.branch false t79590 [(2,t79591),(3,t79592),(6,t79593)])
theorem t43679_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,7,9,5,6] [] [] t43679 = true := by
  dsimp only [t43679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79590_ok,t79591_ok,t79592_ok,t79593_ok]
  decide +kernel
def t43678 : CertTree := (.branch false t79586 [(2,t79587),(3,t79588),(8,t79589)])
theorem t43678_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,9,7,0,5,6] [] [] t43678 = true := by
  dsimp only [t43678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79586_ok,t79587_ok,t79588_ok,t79589_ok]
  decide +kernel
def t43677 : CertTree := (.branch false t79582 [(2,t79583),(6,t79584),(8,t79585)])
theorem t43677_ok : checkTreeNode 12 85 10 [1,2,0,9,8,4,0,7,0,5,6] [] [] t43677 = true := by
  dsimp only [t43677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79582_ok,t79583_ok,t79584_ok,t79585_ok]
  decide +kernel
def t43676 : CertTree := (.conflictDup 1 3 9 11)
theorem t43676_ok : checkTreeNode 12 85 10 [1,2,9,0,8,4,0,7,0,5,6] [] [] t43676 = true := by
  decide +kernel
def t43675 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43675_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,7,0,5,6] [9] [] t43675 = true := by
  decide +kernel
def t43674 : CertTree := (.branch false t79578 [(2,t79579),(4,t79580),(6,t79581)])
theorem t43674_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,7,9,5,6] [] [] t43674 = true := by
  dsimp only [t43674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79578_ok,t79579_ok,t79580_ok,t79581_ok]
  decide +kernel
def t43673 : CertTree := (.branch false t79574 [(2,t79575),(4,t79576),(8,t79577)])
theorem t43673_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,7,0,5,6] [] [] t43673 = true := by
  dsimp only [t43673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79574_ok,t79575_ok,t79576_ok,t79577_ok]
  decide +kernel
def t43672 : CertTree := (.branch false t79570 [(2,t79571),(6,t79572),(8,t79573)])
theorem t43672_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,7,0,5,6] [] [] t43672 = true := by
  dsimp only [t43672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79570_ok,t79571_ok,t79572_ok,t79573_ok]
  decide +kernel
def t43671 : CertTree := (.conflictDup 1 3 9 11)
theorem t43671_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,7,0,5,6] [] [] t43671 = true := by
  decide +kernel
def t43670 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43670_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,7,0,5,6] [9] [] t43670 = true := by
  decide +kernel
def t43669 : CertTree := (.branch false t79566 [(2,t79567),(4,t79568),(6,t79569)])
theorem t43669_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,9,8,5,6] [] [] t43669 = true := by
  dsimp only [t43669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79566_ok,t79567_ok,t79568_ok,t79569_ok]
  decide +kernel
def t43668 : CertTree := (.conflictDup 5 7 8 10)
theorem t43668_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,0,8,5,6] [] [] t43668 = true := by
  decide +kernel
def t43667 : CertTree := (.conflictDup 4 6 8 10)
theorem t43667_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,0,8,5,6] [] [] t43667 = true := by
  decide +kernel
def t43666 : CertTree := (.conflictDup 1 3 9 11)
theorem t43666_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,0,8,5,6] [] [] t43666 = true := by
  decide +kernel
def t43665 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43665_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,0,8,5,6] [9] [] t43665 = true := by
  decide +kernel
def t43664 : CertTree := (.branch false t79562 [(2,t79563),(4,t79564),(6,t79565)])
theorem t43664_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,8,9,5,6] [] [] t43664 = true := by
  dsimp only [t43664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79562_ok,t79563_ok,t79564_ok,t79565_ok]
  decide +kernel
def t43663 : CertTree := (.branch false t79558 [(2,t79559),(4,t79560),(8,t79561)])
theorem t43663_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,8,0,5,6] [] [] t43663 = true := by
  dsimp only [t43663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79558_ok,t79559_ok,t79560_ok,t79561_ok]
  decide +kernel
def t43662 : CertTree := (.branch false t79554 [(2,t79555),(6,t79556),(8,t79557)])
theorem t43662_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,8,0,5,6] [] [] t43662 = true := by
  dsimp only [t43662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79554_ok,t79555_ok,t79556_ok,t79557_ok]
  decide +kernel
def t43661 : CertTree := (.conflictDup 1 3 9 11)
theorem t43661_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,8,0,5,6] [] [] t43661 = true := by
  decide +kernel
def t43660 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43660_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,8,0,5,6] [9] [] t43660 = true := by
  decide +kernel
def t43659 : CertTree := (.branch false t79550 [(2,t79551),(4,t79552),(7,t79553)])
theorem t43659_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,0,9,5,6] [] [] t43659 = true := by
  dsimp only [t43659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79550_ok,t79551_ok,t79552_ok,t79553_ok]
  decide +kernel
def t43658 : CertTree := (.branch false t79546 [(2,t79547),(4,t79548),(8,t79549)])
theorem t43658_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,9,0,5,6] [] [] t43658 = true := by
  dsimp only [t43658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79546_ok,t79547_ok,t79548_ok,t79549_ok]
  decide +kernel
def t43657 : CertTree := (.branch false t79542 [(2,t79543),(7,t79544),(8,t79545)])
theorem t43657_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,8,0,0,5,6] [] [] t43657 = true := by
  dsimp only [t43657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79542_ok,t79543_ok,t79544_ok,t79545_ok]
  decide +kernel
def t43656 : CertTree := (.conflictDup 1 3 9 11)
theorem t43656_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,8,0,0,5,6] [] [] t43656 = true := by
  decide +kernel
def t43655 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43655_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,0,0,5,6] [9] [] t43655 = true := by
  decide +kernel
def t43654 : CertTree := (.branch false t79538 [(2,t79539),(6,t79540),(7,t79541)])
theorem t43654_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,0,9,5,6] [] [] t43654 = true := by
  dsimp only [t43654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79538_ok,t79539_ok,t79540_ok,t79541_ok]
  decide +kernel
def t43653 : CertTree := (.branch false t79534 [(2,t79535),(6,t79536),(8,t79537)])
theorem t43653_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,9,0,5,6] [] [] t43653 = true := by
  dsimp only [t43653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79534_ok,t79535_ok,t79536_ok,t79537_ok]
  decide +kernel
def t43652 : CertTree := (.branch false t79530 [(2,t79531),(7,t79532),(8,t79533)])
theorem t43652_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,9,0,0,5,6] [] [] t43652 = true := by
  dsimp only [t43652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79530_ok,t79531_ok,t79532_ok,t79533_ok]
  decide +kernel
def t43651 : CertTree := (.conflictDup 1 3 9 11)
theorem t43651_ok : checkTreeNode 12 85 10 [1,2,9,7,8,4,0,0,0,5,6] [] [] t43651 = true := by
  decide +kernel
def t43650 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t43650_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,0,0,5,6] [9] [] t43650 = true := by
  decide +kernel
def t43649 : CertTree := (.dual 10002 [(833,p 0x1324e61e314824418820c2),(834,p 0x1120e61e314824418820c2)] [])
theorem t43649_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,9,6,5,7] [] [] t43649 = true := by
  decide +kernel
def t43648 : CertTree := (.branch false t79526 [(2,t79527),(4,t79528),(7,t79529)])
theorem t43648_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,0,6,5,7] [] [] t43648 = true := by
  dsimp only [t43648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79526_ok,t79527_ok,t79528_ok,t79529_ok]
  decide +kernel
def t43647 : CertTree := (.branch false t79522 [(2,t79523),(6,t79524),(7,t79525)])
theorem t43647_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,0,6,5,7] [] [] t43647 = true := by
  dsimp only [t43647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79522_ok,t79523_ok,t79524_ok,t79525_ok]
  decide +kernel
def t43646 : CertTree := (.conflictDup 0 3 9 11)
theorem t43646_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,0,6,5,7] [] [] t43646 = true := by
  decide +kernel
def t43645 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43645_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,0,6,5,7] [9] [] t43645 = true := by
  decide +kernel
def t43644 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t43644_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,6,9,8,5,7] [] [] t43644 = true := by
  decide +kernel
def t43643 : CertTree := (.conflictDup 4 6 8 10)
theorem t43643_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,6,0,8,5,7] [] [] t43643 = true := by
  decide +kernel
def t43642 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e394824418820c2)] [])
theorem t43642_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,6,0,8,5,7] [] [] t43642 = true := by
  decide +kernel
def t43641 : CertTree := (.conflictDup 0 3 9 11)
theorem t43641_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,6,0,8,5,7] [] [] t43641 = true := by
  decide +kernel
def t43640 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43640_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,6,0,8,5,7] [9] [] t43640 = true := by
  decide +kernel
def t22058 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22058_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,8,7,5,6] [] [] t22058 = true := by
  decide +kernel
def t22057 : CertTree := (.conflictDup 5 7 8 10)
theorem t22057_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,0,7,5,6] [] [] t22057 = true := by
  decide +kernel
def t22056 : CertTree := (.conflictDup 4 6 8 10)
theorem t22056_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,0,7,5,6] [] [] t22056 = true := by
  decide +kernel
def t22055 : CertTree := (.branch false t43690 [(2,t43691),(4,t43692),(6,t43693),(7,t43694)])
theorem t22055_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,0,7,5,6] [] [] t22055 = true := by
  dsimp only [t22055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43690_ok,t43691_ok,t43692_ok,t43693_ok,t43694_ok]
  decide +kernel
def t22054 : CertTree := (.conflictDup 0 3 9 11)
theorem t22054_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,0,7,5,6] [] [] t22054 = true := by
  decide +kernel
def t22053 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22053_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,0,7,5,6] [8] [] t22053 = true := by
  decide +kernel
def t22052 : CertTree := (.branch false t43685 [(2,t43686),(3,t43687),(4,t43688),(6,t43689)])
theorem t22052_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,7,8,5,6] [] [] t22052 = true := by
  dsimp only [t22052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43685_ok,t43686_ok,t43687_ok,t43688_ok,t43689_ok]
  decide +kernel
def t22051 : CertTree := (.branch false t43680 [(2,t43681),(3,t43682),(4,t43683),(8,t43684)])
theorem t22051_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,7,0,5,6] [] [] t22051 = true := by
  dsimp only [t22051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43680_ok,t43681_ok,t43682_ok,t43683_ok,t43684_ok]
  decide +kernel
def t22050 : CertTree := (.branch false t43675 [(2,t43676),(3,t43677),(6,t43678),(8,t43679)])
theorem t22050_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,7,0,5,6] [] [] t22050 = true := by
  dsimp only [t22050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43675_ok,t43676_ok,t43677_ok,t43678_ok,t43679_ok]
  decide +kernel
def t22049 : CertTree := (.branch false t43670 [(2,t43671),(4,t43672),(6,t43673),(8,t43674)])
theorem t22049_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,7,0,5,6] [] [] t22049 = true := by
  dsimp only [t22049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43670_ok,t43671_ok,t43672_ok,t43673_ok,t43674_ok]
  decide +kernel
def t22048 : CertTree := (.conflictDup 0 3 9 11)
theorem t22048_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,7,0,5,6] [] [] t22048 = true := by
  decide +kernel
def t22047 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22047_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,7,0,5,6] [8] [] t22047 = true := by
  decide +kernel
def t22046 : CertTree := (.branch false t43665 [(2,t43666),(4,t43667),(6,t43668),(7,t43669)])
theorem t22046_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,0,8,5,6] [] [] t22046 = true := by
  dsimp only [t22046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43665_ok,t43666_ok,t43667_ok,t43668_ok,t43669_ok]
  decide +kernel
def t22045 : CertTree := (.branch false t43660 [(2,t43661),(4,t43662),(6,t43663),(8,t43664)])
theorem t22045_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,8,0,5,6] [] [] t22045 = true := by
  dsimp only [t22045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43660_ok,t43661_ok,t43662_ok,t43663_ok,t43664_ok]
  decide +kernel
def t22044 : CertTree := (.branch false t43655 [(2,t43656),(4,t43657),(7,t43658),(8,t43659)])
theorem t22044_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,8,0,0,5,6] [] [] t22044 = true := by
  dsimp only [t22044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43655_ok,t43656_ok,t43657_ok,t43658_ok,t43659_ok]
  decide +kernel
def t22043 : CertTree := (.branch false t43650 [(2,t43651),(6,t43652),(7,t43653),(8,t43654)])
theorem t22043_ok : checkTreeNode 12 85 9 [1,2,0,7,8,4,0,0,0,5,6] [] [] t22043 = true := by
  dsimp only [t22043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43650_ok,t43651_ok,t43652_ok,t43653_ok,t43654_ok]
  decide +kernel
def t22042 : CertTree := (.conflictDup 0 3 9 11)
theorem t22042_ok : checkTreeNode 12 85 9 [1,2,8,7,0,4,0,0,0,5,6] [] [] t22042 = true := by
  decide +kernel
def t22041 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t22041_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,0,0,5,6] [8] [] t22041 = true := by
  decide +kernel
def t22040 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t22040_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,8,6,5,7] [] [] t22040 = true := by
  decide +kernel
def t22039 : CertTree := (.conflictDup 5 7 9 11)
theorem t22039_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,0,6,5,7] [] [] t22039 = true := by
  decide +kernel
def t22038 : CertTree := (.conflictDup 4 6 9 11)
theorem t22038_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,0,6,5,7] [] [] t22038 = true := by
  decide +kernel
def t22037 : CertTree := (.branch false t43645 [(2,t43646),(4,t43647),(6,t43648),(7,t43649)])
theorem t22037_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,0,6,5,7] [] [] t22037 = true := by
  dsimp only [t22037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43645_ok,t43646_ok,t43647_ok,t43648_ok,t43649_ok]
  decide +kernel
def t22036 : CertTree := (.conflictDup 0 3 8 10)
theorem t22036_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,0,6,5,7] [] [] t22036 = true := by
  decide +kernel
def t22035 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22035_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,0,6,5,7] [8] [] t22035 = true := by
  decide +kernel
def t22034 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t22034_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,6,8,5,7] [] [] t22034 = true := by
  decide +kernel
def t22033 : CertTree := (.conflictDup 5 7 9 11)
theorem t22033_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,6,0,5,7] [] [] t22033 = true := by
  decide +kernel
def t22032 : CertTree := (.conflictDup 4 6 9 11)
theorem t22032_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,6,0,5,7] [] [] t22032 = true := by
  decide +kernel
def t22031 : CertTree := (.dual 10003 [(417,p 0xb96941728e622414834618830c2),(416,p 0xb96941320e61e314824418820c2),(417,p 0xb96941120e61e314824418820c2)] [])
theorem t22031_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,6,0,5,7] [] [] t22031 = true := by
  decide +kernel
def t22030 : CertTree := (.dual 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0xa9294111ce61a2108),(714,p 0x4a521ce71a2108)] [])
theorem t22030_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,6,0,5,7] [] [] t22030 = true := by
  decide +kernel
def t22029 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22029_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,6,0,5,7] [8] [] t22029 = true := by
  decide +kernel
def t22028 : CertTree := (.branch false t43640 [(2,t43641),(3,t43642),(4,t43643),(7,t43644)])
theorem t22028_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,0,8,5,7] [] [] t22028 = true := by
  dsimp only [t22028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43640_ok,t43641_ok,t43642_ok,t43643_ok,t43644_ok]
  decide +kernel
def t22027 : CertTree := (.dual 6 [(1,p 0x5ca4a04a4e44d24418820c2)] [])
theorem t22027_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,8,0,5,7] [] [] t22027 = true := by
  decide +kernel
def t22026 : CertTree := (.conflictDup 4 6 9 11)
theorem t22026_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,6,0,0,5,7] [] [] t22026 = true := by
  decide +kernel
def t22025 : CertTree := (.dual 6 [(1,p 0xbaa4a0e21061e394824418820c2)] [])
theorem t22025_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,6,0,0,5,7] [] [] t22025 = true := by
  decide +kernel
def t22024 : CertTree := (.conflictDup 1 3 5 7)
theorem t22024_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,6,0,0,5,7] [] [] t22024 = true := by
  decide +kernel
def t22023 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t22023_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,0,0,5,7] [8] [] t22023 = true := by
  decide +kernel
def t10685 : CertTree := (.branch false t22053 [(2,t22054),(3,t22055),(4,t22056),(6,t22057),(7,t22058)])
theorem t10685_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,7,5,6] [] [] t10685 = true := by
  dsimp only [t10685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22053_ok,t22054_ok,t22055_ok,t22056_ok,t22057_ok,t22058_ok]
  decide +kernel
def t10684 : CertTree := (.branch false t22047 [(2,t22048),(3,t22049),(4,t22050),(6,t22051),(8,t22052)])
theorem t10684_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,7,0,5,6] [] [] t10684 = true := by
  dsimp only [t10684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22047_ok,t22048_ok,t22049_ok,t22050_ok,t22051_ok,t22052_ok]
  decide +kernel
def t10683 : CertTree := (.conflictDup 5 7 9 11)
theorem t10683_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,0,0,5,6] [] [] t10683 = true := by
  decide +kernel
def t10682 : CertTree := (.conflictDup 4 6 9 11)
theorem t10682_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,0,0,5,6] [] [] t10682 = true := by
  decide +kernel
def t10681 : CertTree := (.branch false t22041 [(2,t22042),(4,t22043),(6,t22044),(7,t22045),(8,t22046)])
theorem t10681_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,0,0,5,6] [] [] t10681 = true := by
  dsimp only [t10681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22041_ok,t22042_ok,t22043_ok,t22044_ok,t22045_ok,t22046_ok]
  decide +kernel
def t10680 : CertTree := (.dual 8 [(1,p 0x175d120e61e68841842082102),(1,p 0x1544f1ce61a2108),(1,p 0x111ce7162108)] [])
theorem t10680_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,0,0,5,6] [] [] t10680 = true := by
  decide +kernel
def t10679 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t10679_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,0,5,6] [7] [] t10679 = true := by
  decide +kernel
def t10678 : CertTree := (.branch false t22035 [(2,t22036),(3,t22037),(4,t22038),(6,t22039),(7,t22040)])
theorem t10678_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,6,5,7] [] [] t10678 = true := by
  dsimp only [t10678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22035_ok,t22036_ok,t22037_ok,t22038_ok,t22039_ok,t22040_ok]
  decide +kernel
def t10677 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t10677_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,7,6,5,0] [] [] t10677 = true := by
  decide +kernel
def t10676 : CertTree := (.conflictDup 5 7 8 10)
theorem t10676_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,0,6,5,0] [] [] t10676 = true := by
  decide +kernel
def t10675 : CertTree := (.conflictDup 4 6 8 10)
theorem t10675_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,0,6,5,0] [] [] t10675 = true := by
  decide +kernel
def t10674 : CertTree := (.dual 9999 [(217,p 0x5cb5a85ad25d728e622394834618830c2),(218,p 0x5cb5a85ad25d524e622394834518828c2),(435,p 0x5cb5a85ad25d320e61e394824418820c2),(434,p 0x5cb5a85ad255120e61e314824418820c2)] [])
theorem t10674_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,0,6,5,0] [] [] t10674 = true := by
  decide +kernel
def t10673 : CertTree := (.dual 10001 [(127,p 0x5cb5a85ad25d72ce62a98e41872083902),(126,p 0x5cb5a85ad25d72ce62678c41862083102),(253,p 0x5cb5a85ad25d320e61e68a41842082102),(633,p 0x5cb5a85ad25d120e61e68841842082102),(507,p 0x5cb5a85ad244f1ce61a2108),(3417,p 0x5ad6)] [])
theorem t10673_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,0,6,5,0] [] [] t10673 = true := by
  decide +kernel
def t10672 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae49cc44f34518828c2),(1,p 0xb96b50b5a4ba641cc3cd2c418820c2),(2,p 0xb96b50b5a4ba241cc3cd24418820c2),(3,p 0xb96b50b5a48a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t10672_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,6,5,0] [7] [] t10672 = true := by
  decide +kernel
def t10671 : CertTree := (.branch false t22029 [(2,t22030),(3,t22031),(4,t22032),(6,t22033),(8,t22034)])
theorem t10671_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,6,0,5,7] [] [] t10671 = true := by
  dsimp only [t10671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22029_ok,t22030_ok,t22031_ok,t22032_ok,t22033_ok,t22034_ok]
  decide +kernel
def t10670 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t10670_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,6,7,5,0] [] [] t10670 = true := by
  decide +kernel
def t10669 : CertTree := (.dual 9999 [(476,p 0x5cb5a8b96940b49c524c44f34618830c2),(476,p 0x5cb5a8b94940a49c4a4c44d24418820c2),(477,p 0x5cb5a852523491c318818c2)] [])
theorem t10669_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,6,0,5,0] [] [] t10669 = true := by
  decide +kernel
def t10668 : CertTree := (.dual 10000 [(356,p 0x5cb5a8b9694172ce614728f34618830c2),(88,p 0x5cb5a8b96941524e610728f34618830c2),(667,p 0x5cb5a8b96941120e60e728d24418820c2),(222,p 0xb96b5094a478e73091c318818c2)] [])
theorem t10668_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,6,0,5,0] [] [] t10668 = true := by
  decide +kernel
def t10667 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t10667_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,6,0,5,0] [] [] t10667 = true := by
  decide +kernel
def t10666 : CertTree := (.dual 10000 [(1538,p 0x5cb5a8b94941120e61e68841842082102),(770,p 0x5cb5a8a9294111ce61a2108),(769,p 0xb5ac294a)] [])
theorem t10666_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,6,0,5,0] [] [] t10666 = true := by
  decide +kernel
def t10665 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t10665_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,6,0,5,0] [7] [] t10665 = true := by
  decide +kernel
def t10664 : CertTree := (.branch false t22023 [(2,t22024),(3,t22025),(4,t22026),(7,t22027),(8,t22028)])
theorem t10664_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,6,0,0,5,7] [] [] t10664 = true := by
  dsimp only [t10664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22023_ok,t22024_ok,t22025_ok,t22026_ok,t22027_ok,t22028_ok]
  decide +kernel
def t10663 : CertTree := (.dual 10006 [(426,p 0x5cb5a85ad25cb41c5a0c4cf3c618830c2),(638,p 0x5cb5a85ad254941c420c3cd24418820c2),(213,p 0x5cb5a842103491c318818c2)] [])
theorem t10663_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,6,0,7,5,0] [] [] t10663 = true := by
  decide +kernel
def t10662 : CertTree := (.dual 9999 [(476,p 0x5cb5a8b96940b49c524c44f34618830c2),(476,p 0x5cb5a8b94940a49c4a4c44d24418820c2),(477,p 0x5cb5a852523491c318818c2)] [])
theorem t10662_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,6,7,0,5,0] [] [] t10662 = true := by
  decide +kernel
def t10661 : CertTree := (.dual 9997 [(294,p 0x5cb5a8bae5a0e29061482913c618830c2),(294,p 0x5cb5a8bae520e250612828f34618830c2),(294,p 0x172d6a2e990838d1c318818c2),(294,p 0x5cb5a8b92840d1c318818c2),(883,p 0x2e5ad44c842018c6),(882,p 0x5ad6)] [])
theorem t10661_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,6,0,0,5,0] [] [] t10661 = true := by
  decide +kernel
def t10660 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t10660_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,6,0,0,5,0] [] [] t10660 = true := by
  decide +kernel
def t10659 : CertTree := (.conflictDup 0 3 5 7)
theorem t10659_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,6,0,0,5,0] [] [] t10659 = true := by
  decide +kernel
def t10658 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t10658_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,6,0,0,5,0] [7] [] t10658 = true := by
  decide +kernel
def t4373 : CertTree := (.dual 9999 [(357,p 0x5d75d324e62268c41862083102),(714,p 0x5d74d120e61a48841842082102),(715,p 0x175533c73986922106),(714,p 0x5d34cf1ce61a2108),(714,p 0x5d344f1ce61a2108),(357,p 0x4210)] [])
theorem t4373_ok : checkTreeNode 12 85 7 [1,2,6,0,0,4,0,0,0,0,5] [] [] t4373 = true := by
  decide +kernel
def t4372 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t4372_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,0,0,5] [6] [] t4372 = true := by
  decide +kernel
def t4371 : CertTree := (.branch false t10679 [(2,t10680),(3,t10681),(4,t10682),(6,t10683),(7,t10684),(8,t10685)])
theorem t4371_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,0,5,6] [] [] t4371 = true := by
  dsimp only [t4371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10679_ok,t10680_ok,t10681_ok,t10682_ok,t10683_ok,t10684_ok,t10685_ok]
  decide +kernel
def t4370 : CertTree := (.branch false t10672 [(2,t10673),(3,t10674),(4,t10675),(6,t10676),(7,t10677),(10,t10678)])
theorem t4370_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,6,5,0] [] [] t4370 = true := by
  dsimp only [t4370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10672_ok,t10673_ok,t10674_ok,t10675_ok,t10676_ok,t10677_ok,t10678_ok]
  decide +kernel
def t4369 : CertTree := (.branch false t10665 [(2,t10666),(3,t10667),(4,t10668),(6,t10669),(8,t10670),(10,t10671)])
theorem t4369_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,6,0,5,0] [] [] t4369 = true := by
  dsimp only [t4369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10665_ok,t10666_ok,t10667_ok,t10668_ok,t10669_ok,t10670_ok,t10671_ok]
  decide +kernel
def t4368 : CertTree := (.branch false t10658 [(2,t10659),(3,t10660),(4,t10661),(7,t10662),(8,t10663),(10,t10664)])
theorem t4368_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,6,0,0,5,0] [] [] t4368 = true := by
  dsimp only [t4368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10658_ok,t10659_ok,t10660_ok,t10661_ok,t10662_ok,t10663_ok,t10664_ok]
  decide +kernel
end Pure12L85
