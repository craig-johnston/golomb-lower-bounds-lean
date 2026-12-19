import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209488 : CertTree := (.conflictDup 0 3 8 10)
theorem t209488_ok : checkTreeNode 12 85 16 [1,4,15,11,7,6,3,14,12,8,2] [] [] t209488 = true := by
  decide +kernel
def t209487 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209487_ok : checkTreeNode 12 85 16 [1,4,0,11,7,6,3,14,12,8,2] [15] [] t209487 = true := by
  decide +kernel
def t205654 : CertTree := (.branch false t209487 [(2,t209488)])
theorem t205654_ok : checkTreeNode 12 85 15 [1,4,0,11,7,6,3,14,12,8,2] [] [] t205654 = true := by
  dsimp only [t205654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209487_ok,t209488_ok]
  decide +kernel
def t205653 : CertTree := (.conflictDup 1 3 3 5)
theorem t205653_ok : checkTreeNode 12 85 15 [1,4,14,11,7,6,3,0,12,8,2] [] [] t205653 = true := by
  decide +kernel
def t205652 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205652_ok : checkTreeNode 12 85 15 [1,4,0,11,7,6,3,0,12,8,2] [14] [] t205652 = true := by
  decide +kernel
def t205651 : CertTree := (.conflictDup 4 7 8 10)
theorem t205651_ok : checkTreeNode 12 85 15 [1,4,0,7,14,6,3,8,13,10,2] [] [] t205651 = true := by
  decide +kernel
def t205650 : CertTree := (.conflictDup 1 4 8 11)
theorem t205650_ok : checkTreeNode 12 85 15 [1,4,14,7,0,6,3,8,13,10,2] [] [] t205650 = true := by
  decide +kernel
def t205649 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205649_ok : checkTreeNode 12 85 15 [1,4,0,7,0,6,3,8,13,10,2] [14] [] t205649 = true := by
  decide +kernel
def t205648 : CertTree := (.conflictDup 3 6 8 11)
theorem t205648_ok : checkTreeNode 12 85 15 [1,4,0,7,13,6,3,8,14,10,2] [] [] t205648 = true := by
  decide +kernel
def t205647 : CertTree := (.conflictDup 0 3 4 6)
theorem t205647_ok : checkTreeNode 12 85 15 [1,4,14,7,13,6,3,8,0,10,2] [] [] t205647 = true := by
  decide +kernel
def t205646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205646_ok : checkTreeNode 12 85 15 [1,4,0,7,13,6,3,8,0,10,2] [14] [] t205646 = true := by
  decide +kernel
def t205604 : CertTree := (.conflictDup 4 6 8 10)
theorem t205604_ok : checkTreeNode 12 85 15 [1,4,6,0,7,14,3,9,8,13,2] [] [] t205604 = true := by
  decide +kernel
def t205603 : CertTree := (.conflictDup 3 5 8 10)
theorem t205603_ok : checkTreeNode 12 85 15 [1,4,6,14,7,0,3,9,8,13,2] [] [] t205603 = true := by
  decide +kernel
def t205602 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205602_ok : checkTreeNode 12 85 15 [1,4,6,0,7,0,3,9,8,13,2] [14] [] t205602 = true := by
  decide +kernel
def t205601 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t205601_ok : checkTreeNode 12 85 15 [1,4,6,0,7,9,3,14,8,13,2] [] [] t205601 = true := by
  decide +kernel
def t205600 : CertTree := (.conflictDup 3 5 8 10)
theorem t205600_ok : checkTreeNode 12 85 15 [1,4,6,14,7,9,3,0,8,13,2] [] [] t205600 = true := by
  decide +kernel
def t205599 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t205599_ok : checkTreeNode 12 85 15 [1,4,6,0,7,9,3,0,8,13,2] [14] [] t205599 = true := by
  decide +kernel
def t195522 : CertTree := (.conflictDup 3 5 6 9)
theorem t195522_ok : checkTreeNode 12 85 14 [1,4,0,11,12,6,3,13,7,8,2] [] [] t195522 = true := by
  decide +kernel
def t195521 : CertTree := (.conflictDup 1 3 8 11)
theorem t195521_ok : checkTreeNode 12 85 14 [1,4,13,11,12,6,3,0,7,8,2] [] [] t195521 = true := by
  decide +kernel
def t195520 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195520_ok : checkTreeNode 12 85 14 [1,4,0,11,12,6,3,0,7,8,2] [13] [] t195520 = true := by
  decide +kernel
def t195519 : CertTree := (.branch false t205652 [(2,t205653),(7,t205654)])
theorem t195519_ok : checkTreeNode 12 85 14 [1,4,0,11,7,6,3,0,12,8,2] [] [] t195519 = true := by
  dsimp only [t195519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205652_ok,t205653_ok,t205654_ok]
  decide +kernel
def t195518 : CertTree := (.conflictDup 4 7 8 10)
theorem t195518_ok : checkTreeNode 12 85 14 [1,4,0,7,12,6,3,11,13,8,2] [] [] t195518 = true := by
  decide +kernel
def t195517 : CertTree := (.conflictDup 2 4 5 8)
theorem t195517_ok : checkTreeNode 12 85 14 [1,4,13,7,12,6,3,11,0,8,2] [] [] t195517 = true := by
  decide +kernel
def t195516 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195516_ok : checkTreeNode 12 85 14 [1,4,0,7,12,6,3,11,0,8,2] [13] [] t195516 = true := by
  decide +kernel
def t195515 : CertTree := (.conflictDup 1 4 8 11)
theorem t195515_ok : checkTreeNode 12 85 14 [1,4,12,7,0,6,3,11,13,8,2] [] [] t195515 = true := by
  decide +kernel
def t195514 : CertTree := (.conflictDup 3 5 5 8)
theorem t195514_ok : checkTreeNode 12 85 14 [1,4,12,7,13,6,3,11,0,8,2] [] [] t195514 = true := by
  decide +kernel
def t195513 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195513_ok : checkTreeNode 12 85 14 [1,4,12,7,0,6,3,11,0,8,2] [13] [] t195513 = true := by
  decide +kernel
def t195512 : CertTree := (.conflictDup 5 8 8 10)
theorem t195512_ok : checkTreeNode 12 85 14 [1,4,0,7,11,6,3,12,13,8,2] [] [] t195512 = true := by
  decide +kernel
def t195511 : CertTree := (.conflictDup 2 4 4 7)
theorem t195511_ok : checkTreeNode 12 85 14 [1,4,13,7,11,6,3,12,0,8,2] [] [] t195511 = true := by
  decide +kernel
def t195510 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195510_ok : checkTreeNode 12 85 14 [1,4,0,7,11,6,3,12,0,8,2] [13] [] t195510 = true := by
  decide +kernel
def t195509 : CertTree := (.branch false t205649 [(2,t205650),(4,t205651)])
theorem t195509_ok : checkTreeNode 12 85 14 [1,4,0,7,0,6,3,8,13,10,2] [] [] t195509 = true := by
  dsimp only [t195509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205649_ok,t205650_ok,t205651_ok]
  decide +kernel
def t195508 : CertTree := (.branch false t205646 [(2,t205647),(8,t205648)])
theorem t195508_ok : checkTreeNode 12 85 14 [1,4,0,7,13,6,3,8,0,10,2] [] [] t195508 = true := by
  dsimp only [t195508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205646_ok,t205647_ok,t205648_ok]
  decide +kernel
def t195507 : CertTree := (.conflictDup 1 3 5 8)
theorem t195507_ok : checkTreeNode 12 85 14 [1,4,13,7,0,6,3,8,0,10,2] [] [] t195507 = true := by
  decide +kernel
def t195506 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t195506_ok : checkTreeNode 12 85 14 [1,4,0,7,0,6,3,8,0,10,2] [13] [] t195506 = true := by
  decide +kernel
def t195445 : CertTree := (.conflictDup 4 7 8 10)
theorem t195445_ok : checkTreeNode 12 85 14 [1,4,6,0,8,9,3,0,7,13,2] [] [] t195445 = true := by
  decide +kernel
def t195444 : CertTree := (.conflictDup 4 7 7 9)
theorem t195444_ok : checkTreeNode 12 85 14 [1,4,6,0,8,9,3,13,7,0,2] [] [] t195444 = true := by
  decide +kernel
def t195443 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t195443_ok : checkTreeNode 12 85 14 [1,4,6,13,8,9,3,0,7,0,2] [] [] t195443 = true := by
  decide +kernel
def t195442 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t195442_ok : checkTreeNode 12 85 14 [1,4,6,0,8,9,3,0,7,0,2] [13] [] t195442 = true := by
  decide +kernel
def t195441 : CertTree := (.branch false t205602 [(3,t205603),(5,t205604)])
theorem t195441_ok : checkTreeNode 12 85 14 [1,4,6,0,7,0,3,9,8,13,2] [] [] t195441 = true := by
  dsimp only [t195441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205602_ok,t205603_ok,t205604_ok]
  decide +kernel
def t195440 : CertTree := (.conflictDup 4 6 6 9)
theorem t195440_ok : checkTreeNode 12 85 14 [1,4,6,0,7,13,3,9,8,0,2] [] [] t195440 = true := by
  decide +kernel
def t195439 : CertTree := (.conflictDup 3 5 6 9)
theorem t195439_ok : checkTreeNode 12 85 14 [1,4,6,13,7,0,3,9,8,0,2] [] [] t195439 = true := by
  decide +kernel
def t195438 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t195438_ok : checkTreeNode 12 85 14 [1,4,6,0,7,0,3,9,8,0,2] [13] [] t195438 = true := by
  decide +kernel
def t195437 : CertTree := (.branch false t205599 [(3,t205600),(7,t205601)])
theorem t195437_ok : checkTreeNode 12 85 14 [1,4,6,0,7,9,3,0,8,13,2] [] [] t195437 = true := by
  dsimp only [t195437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205599_ok,t205600_ok,t205601_ok]
  decide +kernel
def t195436 : CertTree := (.conflictDup 4 6 6 8)
theorem t195436_ok : checkTreeNode 12 85 14 [1,4,6,0,7,9,3,13,8,0,2] [] [] t195436 = true := by
  decide +kernel
def t195435 : CertTree := (.conflictDup 2 4 4 7)
theorem t195435_ok : checkTreeNode 12 85 14 [1,4,6,13,7,9,3,0,8,0,2] [] [] t195435 = true := by
  decide +kernel
def t195434 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t195434_ok : checkTreeNode 12 85 14 [1,4,6,0,7,9,3,0,8,0,2] [13] [] t195434 = true := by
  decide +kernel
def t174829 : CertTree := (.conflictDup 6 8 8 10)
theorem t174829_ok : checkTreeNode 12 85 13 [1,4,0,11,0,6,3,12,7,8,2] [] [] t174829 = true := by
  decide +kernel
def t174828 : CertTree := (.branch false t195520 [(2,t195521),(7,t195522)])
theorem t174828_ok : checkTreeNode 12 85 13 [1,4,0,11,12,6,3,0,7,8,2] [] [] t174828 = true := by
  dsimp only [t174828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195520_ok,t195521_ok,t195522_ok]
  decide +kernel
def t174827 : CertTree := (.conflictDup 0 3 8 11)
theorem t174827_ok : checkTreeNode 12 85 13 [1,4,12,11,0,6,3,0,7,8,2] [] [] t174827 = true := by
  decide +kernel
def t174826 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174826_ok : checkTreeNode 12 85 13 [1,4,0,11,0,6,3,0,7,8,2] [12] [] t174826 = true := by
  decide +kernel
def t174825 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t174825_ok : checkTreeNode 12 85 13 [1,4,0,8,0,6,3,7,12,11,2] [] [] t174825 = true := by
  decide +kernel
def t174824 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t174824_ok : checkTreeNode 12 85 13 [1,4,0,8,12,6,3,7,0,11,2] [] [] t174824 = true := by
  decide +kernel
def t174823 : CertTree := (.conflictDup 1 3 5 8)
theorem t174823_ok : checkTreeNode 12 85 13 [1,4,12,8,0,6,3,7,0,11,2] [] [] t174823 = true := by
  decide +kernel
def t174822 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174822_ok : checkTreeNode 12 85 13 [1,4,0,8,0,6,3,7,0,11,2] [12] [] t174822 = true := by
  decide +kernel
def t174821 : CertTree := (.conflictDup 5 8 8 11)
theorem t174821_ok : checkTreeNode 12 85 13 [1,4,0,0,7,6,3,12,11,8,2] [] [] t174821 = true := by
  decide +kernel
def t174820 : CertTree := (.conflictDup 3 5 8 10)
theorem t174820_ok : checkTreeNode 12 85 13 [1,4,0,12,7,6,3,0,11,8,2] [] [] t174820 = true := by
  decide +kernel
def t174819 : CertTree := (.conflictDup 1 3 4 7)
theorem t174819_ok : checkTreeNode 12 85 13 [1,4,12,0,7,6,3,0,11,8,2] [] [] t174819 = true := by
  decide +kernel
def t174818 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t174818_ok : checkTreeNode 12 85 13 [1,4,0,0,7,6,3,0,11,8,2] [12] [] t174818 = true := by
  decide +kernel
def t174817 : CertTree := (.advance 4 6 t195519)
theorem t174817_ok : checkTreeNode 12 85 13 [1,4,0,11,7,6,3,0,12,8,2] [] [] t174817 = true := by
  dsimp only [t174817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195519_ok]
  decide +kernel
def t174816 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t174816_ok : checkTreeNode 12 85 13 [1,4,0,11,7,6,3,12,0,8,2] [] [] t174816 = true := by
  decide +kernel
def t174815 : CertTree := (.conflictDup 1 3 4 7)
theorem t174815_ok : checkTreeNode 12 85 13 [1,4,12,11,7,6,3,0,0,8,2] [] [] t174815 = true := by
  decide +kernel
def t174814 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174814_ok : checkTreeNode 12 85 13 [1,4,0,11,7,6,3,0,0,8,2] [12] [] t174814 = true := by
  decide +kernel
def t174813 : CertTree := (.conflictDup 5 8 8 11)
theorem t174813_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,3,12,11,8,2] [] [] t174813 = true := by
  decide +kernel
def t174812 : CertTree := (.conflictDup 4 7 8 11)
theorem t174812_ok : checkTreeNode 12 85 13 [1,4,0,7,12,6,3,0,11,8,2] [] [] t174812 = true := by
  decide +kernel
def t174811 : CertTree := (.conflictDup 2 4 8 10)
theorem t174811_ok : checkTreeNode 12 85 13 [1,4,12,7,0,6,3,0,11,8,2] [] [] t174811 = true := by
  decide +kernel
def t174810 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174810_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,3,0,11,8,2] [12] [] t174810 = true := by
  decide +kernel
def t174809 : CertTree := (.conflictDup 5 8 8 10)
theorem t174809_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,3,11,12,8,2] [] [] t174809 = true := by
  decide +kernel
def t174808 : CertTree := (.branch false t195516 [(2,t195517),(8,t195518)])
theorem t174808_ok : checkTreeNode 12 85 13 [1,4,0,7,12,6,3,11,0,8,2] [] [] t174808 = true := by
  dsimp only [t174808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195516_ok,t195517_ok,t195518_ok]
  decide +kernel
def t174807 : CertTree := (.branch false t195513 [(4,t195514),(8,t195515)])
theorem t174807_ok : checkTreeNode 12 85 13 [1,4,12,7,0,6,3,11,0,8,2] [] [] t174807 = true := by
  dsimp only [t174807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195513_ok,t195514_ok,t195515_ok]
  decide +kernel
def t174806 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174806_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,3,11,0,8,2] [12] [] t174806 = true := by
  decide +kernel
def t174805 : CertTree := (.conflictDup 4 7 8 10)
theorem t174805_ok : checkTreeNode 12 85 13 [1,4,0,7,11,6,3,0,12,8,2] [] [] t174805 = true := by
  decide +kernel
def t174804 : CertTree := (.branch false t195510 [(2,t195511),(8,t195512)])
theorem t174804_ok : checkTreeNode 12 85 13 [1,4,0,7,11,6,3,12,0,8,2] [] [] t174804 = true := by
  dsimp only [t174804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195510_ok,t195511_ok,t195512_ok]
  decide +kernel
def t174803 : CertTree := (.conflictDup 0 3 4 6)
theorem t174803_ok : checkTreeNode 12 85 13 [1,4,12,7,11,6,3,0,0,8,2] [] [] t174803 = true := by
  decide +kernel
def t174802 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174802_ok : checkTreeNode 12 85 13 [1,4,0,7,11,6,3,0,0,8,2] [12] [] t174802 = true := by
  decide +kernel
def t174801 : CertTree := (.conflictDup 1 4 8 11)
theorem t174801_ok : checkTreeNode 12 85 13 [1,4,11,7,0,6,3,0,12,8,2] [] [] t174801 = true := by
  decide +kernel
def t174800 : CertTree := (.conflictDup 1 3 6 8)
theorem t174800_ok : checkTreeNode 12 85 13 [1,4,11,7,0,6,3,12,0,8,2] [] [] t174800 = true := by
  decide +kernel
def t174799 : CertTree := (.conflictDup 2 4 4 6)
theorem t174799_ok : checkTreeNode 12 85 13 [1,4,11,7,12,6,3,0,0,8,2] [] [] t174799 = true := by
  decide +kernel
def t174798 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174798_ok : checkTreeNode 12 85 13 [1,4,11,7,0,6,3,0,0,8,2] [12] [] t174798 = true := by
  decide +kernel
def t174797 : CertTree := (.branch false t195506 [(2,t195507),(4,t195508),(8,t195509)])
theorem t174797_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,3,8,0,10,2] [] [] t174797 = true := by
  dsimp only [t174797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195506_ok,t195507_ok,t195508_ok,t195509_ok]
  decide +kernel
def t174685 : CertTree := (.branch false t195442 [(3,t195443),(7,t195444),(9,t195445)])
theorem t174685_ok : checkTreeNode 12 85 13 [1,4,6,0,8,9,3,0,7,0,2] [] [] t174685 = true := by
  dsimp only [t174685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195442_ok,t195443_ok,t195444_ok,t195445_ok]
  decide +kernel
def t174684 : CertTree := (.branch false t195438 [(3,t195439),(5,t195440),(9,t195441)])
theorem t174684_ok : checkTreeNode 12 85 13 [1,4,6,0,7,0,3,9,8,0,2] [] [] t174684 = true := by
  dsimp only [t174684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195438_ok,t195439_ok,t195440_ok,t195441_ok]
  decide +kernel
def t174683 : CertTree := (.branch false t195434 [(3,t195435),(7,t195436),(9,t195437)])
theorem t174683_ok : checkTreeNode 12 85 13 [1,4,6,0,7,9,3,0,8,0,2] [] [] t174683 = true := by
  dsimp only [t174683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195434_ok,t195435_ok,t195436_ok,t195437_ok]
  decide +kernel
def t141106 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t141106_ok : checkTreeNode 12 85 12 [1,4,0,0,0,6,3,11,7,8,2] [] [] t141106 = true := by
  decide +kernel
def t141105 : CertTree := (.conflictDup 4 6 8 11)
theorem t141105_ok : checkTreeNode 12 85 12 [1,4,0,0,11,6,3,0,7,8,2] [] [] t141105 = true := by
  decide +kernel
def t141104 : CertTree := (.branch false t174826 [(2,t174827),(4,t174828),(7,t174829)])
theorem t141104_ok : checkTreeNode 12 85 12 [1,4,0,11,0,6,3,0,7,8,2] [] [] t141104 = true := by
  dsimp only [t141104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174826_ok,t174827_ok,t174828_ok,t174829_ok]
  decide +kernel
def t141103 : CertTree := (.conflictDup 1 3 8 10)
theorem t141103_ok : checkTreeNode 12 85 12 [1,4,11,0,0,6,3,0,7,8,2] [] [] t141103 = true := by
  decide +kernel
def t141102 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t141102_ok : checkTreeNode 12 85 12 [1,4,0,0,0,6,3,0,7,8,2] [11] [] t141102 = true := by
  decide +kernel
def t141101 : CertTree := (.conflictDup 3 5 8 10)
theorem t141101_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,3,0,7,11,2] [] [] t141101 = true := by
  decide +kernel
def t141100 : CertTree := (.conflictDup 3 5 7 9)
theorem t141100_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,3,11,7,0,2] [] [] t141100 = true := by
  decide +kernel
def t141099 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c),(1,p 0x172d4926420e)] [])
theorem t141099_ok : checkTreeNode 12 85 12 [1,4,11,10,8,6,3,0,7,0,2] [] [] t141099 = true := by
  decide +kernel
def t141098 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141098_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,3,0,7,0,2] [11] [] t141098 = true := by
  decide +kernel
def t141097 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t141097_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,3,11,7,10,2] [] [] t141097 = true := by
  decide +kernel
def t141096 : CertTree := (.conflictDup 3 5 8 11)
theorem t141096_ok : checkTreeNode 12 85 12 [1,4,0,8,11,6,3,0,7,10,2] [] [] t141096 = true := by
  decide +kernel
def t141095 : CertTree := (.conflictDup 2 4 8 11)
theorem t141095_ok : checkTreeNode 12 85 12 [1,4,11,8,0,6,3,0,7,10,2] [] [] t141095 = true := by
  decide +kernel
def t141094 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141094_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,3,0,7,10,2] [11] [] t141094 = true := by
  decide +kernel
def t141093 : CertTree := (.conflictDup 3 5 8 10)
theorem t141093_ok : checkTreeNode 12 85 12 [1,4,0,8,10,6,3,0,7,11,2] [] [] t141093 = true := by
  decide +kernel
def t141092 : CertTree := (.conflictDup 3 5 7 9)
theorem t141092_ok : checkTreeNode 12 85 12 [1,4,0,8,10,6,3,11,7,0,2] [] [] t141092 = true := by
  decide +kernel
def t141091 : CertTree := (.conflictDup 2 4 4 7)
theorem t141091_ok : checkTreeNode 12 85 12 [1,4,11,8,10,6,3,0,7,0,2] [] [] t141091 = true := by
  decide +kernel
def t141090 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141090_ok : checkTreeNode 12 85 12 [1,4,0,8,10,6,3,0,7,0,2] [11] [] t141090 = true := by
  decide +kernel
def t141089 : CertTree := (.conflictDup 2 4 8 10)
theorem t141089_ok : checkTreeNode 12 85 12 [1,4,10,8,0,6,3,0,7,11,2] [] [] t141089 = true := by
  decide +kernel
def t141088 : CertTree := (.conflictDup 2 4 7 9)
theorem t141088_ok : checkTreeNode 12 85 12 [1,4,10,8,0,6,3,11,7,0,2] [] [] t141088 = true := by
  decide +kernel
def t141087 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c),(1,p 0x172d4926420e)] [])
theorem t141087_ok : checkTreeNode 12 85 12 [1,4,10,8,11,6,3,0,7,0,2] [] [] t141087 = true := by
  decide +kernel
def t141086 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t141086_ok : checkTreeNode 12 85 12 [1,4,10,8,0,6,3,0,7,0,2] [11] [] t141086 = true := by
  decide +kernel
def t141085 : CertTree := (.conflictDup 0 3 9 11)
theorem t141085_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,3,0,7,11,2] [] [] t141085 = true := by
  decide +kernel
def t141084 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t141084_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,3,11,7,0,2] [] [] t141084 = true := by
  decide +kernel
def t141083 : CertTree := (.conflictDup 2 4 4 7)
theorem t141083_ok : checkTreeNode 12 85 12 [1,4,8,11,10,6,3,0,7,0,2] [] [] t141083 = true := by
  decide +kernel
def t141082 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t141082_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,3,0,7,0,2] [11] [] t141082 = true := by
  decide +kernel
def t141081 : CertTree := (.branch false t174822 [(2,t174823),(4,t174824),(8,t174825)])
theorem t141081_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,3,7,0,11,2] [] [] t141081 = true := by
  dsimp only [t141081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174822_ok,t174823_ok,t174824_ok,t174825_ok]
  decide +kernel
def t141080 : CertTree := (.dual 10002 [(714,p 0x5cb5245a902d472241482c418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t141080_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,3,7,11,0,2] [] [] t141080 = true := by
  decide +kernel
def t141079 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t141079_ok : checkTreeNode 12 85 12 [1,4,0,8,11,6,3,7,0,0,2] [] [] t141079 = true := by
  decide +kernel
def t141078 : CertTree := (.conflictDup 0 3 5 8)
theorem t141078_ok : checkTreeNode 12 85 12 [1,4,11,8,0,6,3,7,0,0,2] [] [] t141078 = true := by
  decide +kernel
def t141077 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t141077_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,3,7,0,0,2] [11] [] t141077 = true := by
  decide +kernel
def t141076 : CertTree := (.branch false t174818 [(2,t174819),(3,t174820),(7,t174821)])
theorem t141076_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,3,0,11,8,2] [] [] t141076 = true := by
  dsimp only [t141076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174818_ok,t174819_ok,t174820_ok,t174821_ok]
  decide +kernel
def t141075 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t141075_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,3,11,0,8,2] [] [] t141075 = true := by
  decide +kernel
def t141074 : CertTree := (.branch false t174814 [(2,t174815),(7,t174816),(8,t174817)])
theorem t141074_ok : checkTreeNode 12 85 12 [1,4,0,11,7,6,3,0,0,8,2] [] [] t141074 = true := by
  dsimp only [t141074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174814_ok,t174815_ok,t174816_ok,t174817_ok]
  decide +kernel
def t141073 : CertTree := (.conflictDup 0 3 4 7)
theorem t141073_ok : checkTreeNode 12 85 12 [1,4,11,0,7,6,3,0,0,8,2] [] [] t141073 = true := by
  decide +kernel
def t141072 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t141072_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,3,0,0,8,2] [11] [] t141072 = true := by
  decide +kernel
def t141071 : CertTree := (.conflictDup 5 8 8 11)
theorem t141071_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,3,11,8,10,2] [] [] t141071 = true := by
  decide +kernel
def t141070 : CertTree := (.conflictDup 3 5 8 10)
theorem t141070_ok : checkTreeNode 12 85 12 [1,4,0,11,7,6,3,0,8,10,2] [] [] t141070 = true := by
  decide +kernel
def t141069 : CertTree := (.conflictDup 0 3 4 7)
theorem t141069_ok : checkTreeNode 12 85 12 [1,4,11,0,7,6,3,0,8,10,2] [] [] t141069 = true := by
  decide +kernel
def t141068 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t141068_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,3,0,8,10,2] [11] [] t141068 = true := by
  decide +kernel
def t141067 : CertTree := (.conflictDup 4 6 9 11)
theorem t141067_ok : checkTreeNode 12 85 12 [1,4,0,10,7,6,3,0,8,11,2] [] [] t141067 = true := by
  decide +kernel
def t141066 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t141066_ok : checkTreeNode 12 85 12 [1,4,0,10,7,6,3,11,8,0,2] [] [] t141066 = true := by
  decide +kernel
def t141065 : CertTree := (.conflictDup 0 3 4 7)
theorem t141065_ok : checkTreeNode 12 85 12 [1,4,11,10,7,6,3,0,8,0,2] [] [] t141065 = true := by
  decide +kernel
def t141064 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141064_ok : checkTreeNode 12 85 12 [1,4,0,10,7,6,3,0,8,0,2] [11] [] t141064 = true := by
  decide +kernel
def t141063 : CertTree := (.branch false t174810 [(2,t174811),(4,t174812),(7,t174813)])
theorem t141063_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,3,0,11,8,2] [] [] t141063 = true := by
  dsimp only [t141063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174810_ok,t174811_ok,t174812_ok,t174813_ok]
  decide +kernel
def t141062 : CertTree := (.branch false t174806 [(2,t174807),(4,t174808),(8,t174809)])
theorem t141062_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,3,11,0,8,2] [] [] t141062 = true := by
  dsimp only [t141062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174806_ok,t174807_ok,t174808_ok,t174809_ok]
  decide +kernel
def t141061 : CertTree := (.branch false t174802 [(2,t174803),(7,t174804),(8,t174805)])
theorem t141061_ok : checkTreeNode 12 85 12 [1,4,0,7,11,6,3,0,0,8,2] [] [] t141061 = true := by
  dsimp only [t141061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174802_ok,t174803_ok,t174804_ok,t174805_ok]
  decide +kernel
def t141060 : CertTree := (.branch false t174798 [(4,t174799),(7,t174800),(8,t174801)])
theorem t141060_ok : checkTreeNode 12 85 12 [1,4,11,7,0,6,3,0,0,8,2] [] [] t141060 = true := by
  dsimp only [t141060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174798_ok,t174799_ok,t174800_ok,t174801_ok]
  decide +kernel
def t141059 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141059_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,3,0,0,8,2] [11] [] t141059 = true := by
  decide +kernel
def t141058 : CertTree := (.conflictDup 5 8 8 11)
theorem t141058_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,3,11,8,10,2] [] [] t141058 = true := by
  decide +kernel
def t141057 : CertTree := (.conflictDup 4 7 8 11)
theorem t141057_ok : checkTreeNode 12 85 12 [1,4,0,7,11,6,3,0,8,10,2] [] [] t141057 = true := by
  decide +kernel
def t141056 : CertTree := (.conflictDup 2 4 8 10)
theorem t141056_ok : checkTreeNode 12 85 12 [1,4,11,7,0,6,3,0,8,10,2] [] [] t141056 = true := by
  decide +kernel
def t141055 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141055_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,3,0,8,10,2] [11] [] t141055 = true := by
  decide +kernel
def t141054 : CertTree := (.conflictDup 4 7 8 10)
theorem t141054_ok : checkTreeNode 12 85 12 [1,4,0,7,10,6,3,0,8,11,2] [] [] t141054 = true := by
  decide +kernel
def t141053 : CertTree := (.conflictDup 4 7 7 9)
theorem t141053_ok : checkTreeNode 12 85 12 [1,4,0,7,10,6,3,11,8,0,2] [] [] t141053 = true := by
  decide +kernel
def t141052 : CertTree := (.conflictDup 0 3 4 6)
theorem t141052_ok : checkTreeNode 12 85 12 [1,4,11,7,10,6,3,0,8,0,2] [] [] t141052 = true := by
  decide +kernel
def t141051 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141051_ok : checkTreeNode 12 85 12 [1,4,0,7,10,6,3,0,8,0,2] [11] [] t141051 = true := by
  decide +kernel
def t141050 : CertTree := (.advance 9 11 t174797)
theorem t141050_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,3,8,0,10,2] [] [] t141050 = true := by
  dsimp only [t141050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174797_ok]
  decide +kernel
def t140935 : CertTree := (.advance 5 7 t174685)
theorem t140935_ok : checkTreeNode 12 85 12 [1,4,6,0,8,9,3,0,7,0,2] [] [] t140935 = true := by
  dsimp only [t140935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174685_ok]
  decide +kernel
def t140934 : CertTree := (.advance 6 8 t174684)
theorem t140934_ok : checkTreeNode 12 85 12 [1,4,6,0,7,0,3,9,8,0,2] [] [] t140934 = true := by
  dsimp only [t140934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174684_ok]
  decide +kernel
def t140933 : CertTree := (.advance 5 7 t174683)
theorem t140933_ok : checkTreeNode 12 85 12 [1,4,6,0,7,9,3,0,8,0,2] [] [] t140933 = true := by
  dsimp only [t140933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174683_ok]
  decide +kernel
def t102163 : CertTree := (.branch false t141102 [(2,t141103),(3,t141104),(4,t141105),(7,t141106)])
theorem t102163_ok : checkTreeNode 12 85 11 [1,4,0,0,0,6,3,0,7,8,2] [] [] t102163 = true := by
  dsimp only [t102163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141102_ok,t141103_ok,t141104_ok,t141105_ok,t141106_ok]
  decide +kernel
def t102162 : CertTree := (.conflictDup 4 7 8 10)
theorem t102162_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,3,0,7,10,2] [] [] t102162 = true := by
  decide +kernel
def t102161 : CertTree := (.conflictDup 4 7 7 9)
theorem t102161_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,3,10,7,0,2] [] [] t102161 = true := by
  decide +kernel
def t102160 : CertTree := (.branch false t141098 [(2,t141099),(7,t141100),(9,t141101)])
theorem t102160_ok : checkTreeNode 12 85 11 [1,4,0,10,8,6,3,0,7,0,2] [] [] t102160 = true := by
  dsimp only [t102160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141098_ok,t141099_ok,t141100_ok,t141101_ok]
  decide +kernel
def t102159 : CertTree := (.conflictDup 1 3 4 6)
theorem t102159_ok : checkTreeNode 12 85 11 [1,4,10,0,8,6,3,0,7,0,2] [] [] t102159 = true := by
  decide +kernel
def t102158 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t102158_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,3,0,7,0,2] [10] [] t102158 = true := by
  decide +kernel
def t102157 : CertTree := (.branch false t141094 [(2,t141095),(4,t141096),(7,t141097)])
theorem t102157_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,3,0,7,10,2] [] [] t102157 = true := by
  dsimp only [t102157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141094_ok,t141095_ok,t141096_ok,t141097_ok]
  decide +kernel
def t102156 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102156_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,3,10,7,0,2] [] [] t102156 = true := by
  decide +kernel
def t102155 : CertTree := (.branch false t141090 [(2,t141091),(7,t141092),(9,t141093)])
theorem t102155_ok : checkTreeNode 12 85 11 [1,4,0,8,10,6,3,0,7,0,2] [] [] t102155 = true := by
  dsimp only [t102155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141090_ok,t141091_ok,t141092_ok,t141093_ok]
  decide +kernel
def t102154 : CertTree := (.branch false t141086 [(4,t141087),(7,t141088),(9,t141089)])
theorem t102154_ok : checkTreeNode 12 85 11 [1,4,10,8,0,6,3,0,7,0,2] [] [] t102154 = true := by
  dsimp only [t102154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141086_ok,t141087_ok,t141088_ok,t141089_ok]
  decide +kernel
def t102153 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102153_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,3,0,7,0,2] [10] [] t102153 = true := by
  decide +kernel
def t102152 : CertTree := (.conflictDup 1 3 9 11)
theorem t102152_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,3,0,7,10,2] [] [] t102152 = true := by
  decide +kernel
def t102151 : CertTree := (.conflictDup 0 3 6 8)
theorem t102151_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,3,10,7,0,2] [] [] t102151 = true := by
  decide +kernel
def t102150 : CertTree := (.branch false t141082 [(3,t141083),(7,t141084),(9,t141085)])
theorem t102150_ok : checkTreeNode 12 85 11 [1,4,8,0,10,6,3,0,7,0,2] [] [] t102150 = true := by
  dsimp only [t102150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141082_ok,t141083_ok,t141084_ok,t141085_ok]
  decide +kernel
def t102149 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t102149_ok : checkTreeNode 12 85 11 [1,4,8,10,0,6,3,0,7,0,2] [] [] t102149 = true := by
  decide +kernel
def t102148 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t102148_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,3,0,7,0,2] [10] [] t102148 = true := by
  decide +kernel
def t102147 : CertTree := (.branch false t141077 [(2,t141078),(4,t141079),(8,t141080),(9,t141081)])
theorem t102147_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,3,7,0,0,2] [] [] t102147 = true := by
  dsimp only [t102147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141077_ok,t141078_ok,t141079_ok,t141080_ok,t141081_ok]
  decide +kernel
def t102146 : CertTree := (.branch false t141072 [(2,t141073),(3,t141074),(7,t141075),(8,t141076)])
theorem t102146_ok : checkTreeNode 12 85 11 [1,4,0,0,7,6,3,0,0,8,2] [] [] t102146 = true := by
  dsimp only [t102146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141072_ok,t141073_ok,t141074_ok,t141075_ok,t141076_ok]
  decide +kernel
def t102145 : CertTree := (.branch false t141068 [(2,t141069),(3,t141070),(7,t141071)])
theorem t102145_ok : checkTreeNode 12 85 11 [1,4,0,0,7,6,3,0,8,10,2] [] [] t102145 = true := by
  dsimp only [t102145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141068_ok,t141069_ok,t141070_ok,t141071_ok]
  decide +kernel
def t102144 : CertTree := (.conflictDup 4 6 6 8)
theorem t102144_ok : checkTreeNode 12 85 11 [1,4,0,0,7,6,3,10,8,0,2] [] [] t102144 = true := by
  decide +kernel
def t102143 : CertTree := (.branch false t141064 [(2,t141065),(7,t141066),(9,t141067)])
theorem t102143_ok : checkTreeNode 12 85 11 [1,4,0,10,7,6,3,0,8,0,2] [] [] t102143 = true := by
  dsimp only [t102143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141064_ok,t141065_ok,t141066_ok,t141067_ok]
  decide +kernel
def t102142 : CertTree := (.dual 10005 [(417,p 0xb96a4972d0716830941488e41872083902),(833,p 0x5a9444841c2108),(2083,p 0x16a5084202108)] [])
theorem t102142_ok : checkTreeNode 12 85 11 [1,4,10,0,7,6,3,0,8,0,2] [] [] t102142 = true := by
  decide +kernel
def t102141 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t102141_ok : checkTreeNode 12 85 11 [1,4,0,0,7,6,3,0,8,0,2] [10] [] t102141 = true := by
  decide +kernel
def t102140 : CertTree := (.branch false t141059 [(2,t141060),(4,t141061),(7,t141062),(8,t141063)])
theorem t102140_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,3,0,0,8,2] [] [] t102140 = true := by
  dsimp only [t102140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141059_ok,t141060_ok,t141061_ok,t141062_ok,t141063_ok]
  decide +kernel
def t102139 : CertTree := (.branch false t141055 [(2,t141056),(4,t141057),(7,t141058)])
theorem t102139_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,3,0,8,10,2] [] [] t102139 = true := by
  dsimp only [t102139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141055_ok,t141056_ok,t141057_ok,t141058_ok]
  decide +kernel
def t102138 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102138_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,3,10,8,0,2] [] [] t102138 = true := by
  decide +kernel
def t102137 : CertTree := (.branch false t141051 [(2,t141052),(7,t141053),(9,t141054)])
theorem t102137_ok : checkTreeNode 12 85 11 [1,4,0,7,10,6,3,0,8,0,2] [] [] t102137 = true := by
  dsimp only [t102137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141051_ok,t141052_ok,t141053_ok,t141054_ok]
  decide +kernel
def t102136 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t102136_ok : checkTreeNode 12 85 11 [1,4,10,7,0,6,3,0,8,0,2] [] [] t102136 = true := by
  decide +kernel
def t102135 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102135_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,3,0,8,0,2] [10] [] t102135 = true := by
  decide +kernel
def t102134 : CertTree := (.advance 6 8 t141050)
theorem t102134_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,3,8,0,10,2] [] [] t102134 = true := by
  dsimp only [t102134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141050_ok]
  decide +kernel
def t102133 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t102133_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,3,8,10,0,2] [] [] t102133 = true := by
  decide +kernel
def t102132 : CertTree := (.conflictDup 3 5 5 8)
theorem t102132_ok : checkTreeNode 12 85 11 [1,4,0,7,10,6,3,8,0,0,2] [] [] t102132 = true := by
  decide +kernel
def t102131 : CertTree := (.conflictDup 2 4 5 8)
theorem t102131_ok : checkTreeNode 12 85 11 [1,4,10,7,0,6,3,8,0,0,2] [] [] t102131 = true := by
  decide +kernel
def t102130 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t102130_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,3,8,0,0,2] [10] [] t102130 = true := by
  decide +kernel
def t102018 : CertTree := (.advance 0 3 t140935)
theorem t102018_ok : checkTreeNode 12 85 11 [1,4,6,0,8,9,3,0,7,0,2] [] [] t102018 = true := by
  dsimp only [t102018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140935_ok]
  decide +kernel
def t102017 : CertTree := (.advance 0 3 t140934)
theorem t102017_ok : checkTreeNode 12 85 11 [1,4,6,0,7,0,3,9,8,0,2] [] [] t102017 = true := by
  dsimp only [t102017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140934_ok]
  decide +kernel
def t102016 : CertTree := (.advance 0 3 t140933)
theorem t102016_ok : checkTreeNode 12 85 11 [1,4,6,0,7,9,3,0,8,0,2] [] [] t102016 = true := by
  dsimp only [t102016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140933_ok]
  decide +kernel
def t64149 : CertTree := (.advance 9 11 t102163)
theorem t64149_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,3,0,7,8,2] [] [] t64149 = true := by
  dsimp only [t64149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102163_ok]
  decide +kernel
def t64148 : CertTree := (.branch false t102158 [(2,t102159),(3,t102160),(7,t102161),(9,t102162)])
theorem t64148_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,3,0,7,0,2] [] [] t64148 = true := by
  dsimp only [t64148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102158_ok,t102159_ok,t102160_ok,t102161_ok,t102162_ok]
  decide +kernel
def t64147 : CertTree := (.branch false t102153 [(2,t102154),(4,t102155),(7,t102156),(9,t102157)])
theorem t64147_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,3,0,7,0,2] [] [] t64147 = true := by
  dsimp only [t64147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102153_ok,t102154_ok,t102155_ok,t102156_ok,t102157_ok]
  decide +kernel
def t64146 : CertTree := (.branch false t102148 [(3,t102149),(4,t102150),(7,t102151),(9,t102152)])
theorem t64146_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,3,0,7,0,2] [] [] t64146 = true := by
  dsimp only [t64146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102148_ok,t102149_ok,t102150_ok,t102151_ok,t102152_ok]
  decide +kernel
def t64145 : CertTree := (.advance 6 8 t102147)
theorem t64145_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,3,7,0,0,2] [] [] t64145 = true := by
  dsimp only [t64145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102147_ok]
  decide +kernel
def t64144 : CertTree := (.advance 9 11 t102146)
theorem t64144_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,3,0,0,8,2] [] [] t64144 = true := by
  dsimp only [t64144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102146_ok]
  decide +kernel
def t64143 : CertTree := (.branch false t102141 [(2,t102142),(3,t102143),(7,t102144),(9,t102145)])
theorem t64143_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,3,0,8,0,2] [] [] t64143 = true := by
  dsimp only [t64143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102141_ok,t102142_ok,t102143_ok,t102144_ok,t102145_ok]
  decide +kernel
def t64142 : CertTree := (.advance 9 11 t102140)
theorem t64142_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,3,0,0,8,2] [] [] t64142 = true := by
  dsimp only [t64142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102140_ok]
  decide +kernel
def t64141 : CertTree := (.branch false t102135 [(2,t102136),(4,t102137),(7,t102138),(9,t102139)])
theorem t64141_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,3,0,8,0,2] [] [] t64141 = true := by
  dsimp only [t64141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102135_ok,t102136_ok,t102137_ok,t102138_ok,t102139_ok]
  decide +kernel
def t64140 : CertTree := (.branch false t102130 [(2,t102131),(4,t102132),(8,t102133),(9,t102134)])
theorem t64140_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,3,8,0,0,2] [] [] t64140 = true := by
  dsimp only [t64140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102130_ok,t102131_ok,t102132_ok,t102133_ok,t102134_ok]
  decide +kernel
def t64025 : CertTree := (.conflictDup 0 3 9 11)
theorem t64025_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,3,0,7,9,2] [] [] t64025 = true := by
  decide +kernel
def t64024 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0x16a5073182108)] [])
theorem t64024_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,3,9,7,0,2] [] [] t64024 = true := by
  decide +kernel
def t64023 : CertTree := (.advance 1 3 t102018)
theorem t64023_ok : checkTreeNode 12 85 10 [1,4,6,0,8,9,3,0,7,0,2] [] [] t64023 = true := by
  dsimp only [t64023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102018_ok]
  decide +kernel
def t64022 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t64022_ok : checkTreeNode 12 85 10 [1,4,6,9,8,0,3,0,7,0,2] [] [] t64022 = true := by
  decide +kernel
def t64021 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64021_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,3,0,7,0,2] [9] [] t64021 = true := by
  decide +kernel
def t64020 : CertTree := (.conflictDup 0 3 9 11)
theorem t64020_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,3,0,8,9,2] [] [] t64020 = true := by
  decide +kernel
def t64019 : CertTree := (.advance 1 3 t102017)
theorem t64019_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,3,9,8,0,2] [] [] t64019 = true := by
  dsimp only [t64019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102017_ok]
  decide +kernel
def t64018 : CertTree := (.advance 1 3 t102016)
theorem t64018_ok : checkTreeNode 12 85 10 [1,4,6,0,7,9,3,0,8,0,2] [] [] t64018 = true := by
  dsimp only [t64018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102016_ok]
  decide +kernel
def t64017 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64017_ok : checkTreeNode 12 85 10 [1,4,6,9,7,0,3,0,8,0,2] [] [] t64017 = true := by
  decide +kernel
def t64016 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64016_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,3,0,8,0,2] [9] [] t64016 = true := by
  decide +kernel
def t34272 : CertTree := (.advance 5 7 t64149)
theorem t34272_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,3,0,7,8,2] [] [] t34272 = true := by
  dsimp only [t34272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64149_ok]
  decide +kernel
def t34271 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t34271_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,3,8,7,0,2] [] [] t34271 = true := by
  decide +kernel
def t34270 : CertTree := (.advance 5 7 t64148)
theorem t34270_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,3,0,7,0,2] [] [] t34270 = true := by
  dsimp only [t34270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64148_ok]
  decide +kernel
def t34269 : CertTree := (.advance 5 7 t64147)
theorem t34269_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,3,0,7,0,2] [] [] t34269 = true := by
  dsimp only [t34269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64147_ok]
  decide +kernel
def t34268 : CertTree := (.advance 5 7 t64146)
theorem t34268_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,3,0,7,0,2] [] [] t34268 = true := by
  dsimp only [t34268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64146_ok]
  decide +kernel
def t34267 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t34267_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,3,0,7,0,2] [8] [] t34267 = true := by
  decide +kernel
def t34266 : CertTree := (.conflictDup 6 8 9 11)
theorem t34266_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,3,7,0,8,2] [] [] t34266 = true := by
  decide +kernel
def t34265 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t34265_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,3,7,8,0,2] [] [] t34265 = true := by
  decide +kernel
def t34264 : CertTree := (.dual 9998 [(89,p 0x175cb4a05a4e2d2616929344718838c2),(268,p 0x175cb4a05a4e2d2612929134518828c2),(1964,p 0x2e992940b1c318818c2),(1161,p 0x5c94a42108)] [])
theorem t34264_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,3,7,0,0,2] [] [] t34264 = true := by
  decide +kernel
def t34263 : CertTree := (.advance 5 7 t64145)
theorem t34263_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,3,7,0,0,2] [] [] t34263 = true := by
  dsimp only [t34263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64145_ok]
  decide +kernel
def t34262 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t34262_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,3,7,0,0,2] [] [] t34262 = true := by
  decide +kernel
def t34261 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34261_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,3,7,0,0,2] [8] [] t34261 = true := by
  decide +kernel
def t34260 : CertTree := (.advance 5 7 t64144)
theorem t34260_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,3,0,0,8,2] [] [] t34260 = true := by
  dsimp only [t34260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64144_ok]
  decide +kernel
def t34259 : CertTree := (.advance 5 7 t64143)
theorem t34259_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,3,0,8,0,2] [] [] t34259 = true := by
  dsimp only [t34259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64143_ok]
  decide +kernel
def t34258 : CertTree := (.dual 9998 [(89,p 0x175cb4a05a4e2d2616929344718838c2),(268,p 0x175cb4a05a4e2d2612929134518828c2),(1964,p 0x2e992940b1c318818c2),(1161,p 0x5c94a42108)] [])
theorem t34258_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,3,8,0,0,2] [] [] t34258 = true := by
  decide +kernel
def t34257 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t34257_ok : checkTreeNode 12 85 9 [1,4,0,8,7,6,3,0,0,0,2] [] [] t34257 = true := by
  decide +kernel
def t34256 : CertTree := (.conflictDup 0 3 4 6)
theorem t34256_ok : checkTreeNode 12 85 9 [1,4,8,0,7,6,3,0,0,0,2] [] [] t34256 = true := by
  decide +kernel
def t34255 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t34255_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,3,0,0,0,2] [8] [] t34255 = true := by
  decide +kernel
def t34254 : CertTree := (.advance 5 7 t64142)
theorem t34254_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,3,0,0,8,2] [] [] t34254 = true := by
  dsimp only [t34254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64142_ok]
  decide +kernel
def t34253 : CertTree := (.advance 5 7 t64141)
theorem t34253_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,3,0,8,0,2] [] [] t34253 = true := by
  dsimp only [t34253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64141_ok]
  decide +kernel
def t34252 : CertTree := (.advance 5 7 t64140)
theorem t34252_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,3,8,0,0,2] [] [] t34252 = true := by
  dsimp only [t34252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64140_ok]
  decide +kernel
def t34251 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t34251_ok : checkTreeNode 12 85 9 [1,4,0,7,8,6,3,0,0,0,2] [] [] t34251 = true := by
  decide +kernel
def t34250 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t34250_ok : checkTreeNode 12 85 9 [1,4,8,7,0,6,3,0,0,0,2] [] [] t34250 = true := by
  decide +kernel
def t34249 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t34249_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,3,0,0,0,2] [8] [] t34249 = true := by
  decide +kernel
def t34182 : CertTree := (.conflictDup 1 3 9 11)
theorem t34182_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,3,0,7,8,2] [] [] t34182 = true := by
  decide +kernel
def t34181 : CertTree := (.conflictDup 0 3 6 8)
theorem t34181_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,3,8,7,0,2] [] [] t34181 = true := by
  decide +kernel
def t34180 : CertTree := (.conflictDup 0 3 5 7)
theorem t34180_ok : checkTreeNode 12 85 9 [1,4,6,0,0,8,3,0,7,0,2] [] [] t34180 = true := by
  decide +kernel
def t34179 : CertTree := (.branch false t64021 [(3,t64022),(5,t64023),(7,t64024),(9,t64025)])
theorem t34179_ok : checkTreeNode 12 85 9 [1,4,6,0,8,0,3,0,7,0,2] [] [] t34179 = true := by
  dsimp only [t34179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64021_ok,t64022_ok,t64023_ok,t64024_ok,t64025_ok]
  decide +kernel
def t34178 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34178_ok : checkTreeNode 12 85 9 [1,4,6,8,0,0,3,0,7,0,2] [] [] t34178 = true := by
  decide +kernel
def t34177 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t34177_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,3,0,7,0,2] [8] [] t34177 = true := by
  decide +kernel
def t34176 : CertTree := (.conflictDup 1 3 9 11)
theorem t34176_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,3,0,0,8,2] [] [] t34176 = true := by
  decide +kernel
def t34175 : CertTree := (.branch false t64016 [(3,t64017),(5,t64018),(7,t64019),(9,t64020)])
theorem t34175_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,3,0,8,0,2] [] [] t34175 = true := by
  dsimp only [t34175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64016_ok,t64017_ok,t64018_ok,t64019_ok,t64020_ok]
  decide +kernel
def t34174 : CertTree := (.conflictDup 0 3 6 8)
theorem t34174_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,3,8,0,0,2] [] [] t34174 = true := by
  decide +kernel
def t34173 : CertTree := (.conflictDup 0 3 5 7)
theorem t34173_ok : checkTreeNode 12 85 9 [1,4,6,0,7,8,3,0,0,0,2] [] [] t34173 = true := by
  decide +kernel
def t34172 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t34172_ok : checkTreeNode 12 85 9 [1,4,6,8,7,0,3,0,0,0,2] [] [] t34172 = true := by
  decide +kernel
def t34171 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t34171_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,3,0,0,0,2] [8] [] t34171 = true := by
  decide +kernel
def t17269 : CertTree := (.conflictDup 5 7 9 11)
theorem t17269_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,3,0,0,7,2] [] [] t17269 = true := by
  decide +kernel
def t17268 : CertTree := (.branch false t34267 [(2,t34268),(3,t34269),(4,t34270),(7,t34271),(9,t34272)])
theorem t17268_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,3,0,7,0,2] [] [] t17268 = true := by
  dsimp only [t17268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34267_ok,t34268_ok,t34269_ok,t34270_ok,t34271_ok,t34272_ok]
  decide +kernel
def t17267 : CertTree := (.branch false t34261 [(2,t34262),(3,t34263),(4,t34264),(8,t34265),(9,t34266)])
theorem t17267_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,3,7,0,0,2] [] [] t17267 = true := by
  dsimp only [t17267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34261_ok,t34262_ok,t34263_ok,t34264_ok,t34265_ok,t34266_ok]
  decide +kernel
def t17266 : CertTree := (.branch false t34255 [(2,t34256),(3,t34257),(7,t34258),(8,t34259),(9,t34260)])
theorem t17266_ok : checkTreeNode 12 85 8 [1,4,0,0,7,6,3,0,0,0,2] [] [] t17266 = true := by
  dsimp only [t17266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34255_ok,t34256_ok,t34257_ok,t34258_ok,t34259_ok,t34260_ok]
  decide +kernel
def t17265 : CertTree := (.branch false t34249 [(2,t34250),(4,t34251),(7,t34252),(8,t34253),(9,t34254)])
theorem t17265_ok : checkTreeNode 12 85 8 [1,4,0,7,0,6,3,0,0,0,2] [] [] t17265 = true := by
  dsimp only [t17265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34249_ok,t34250_ok,t34251_ok,t34252_ok,t34253_ok,t34254_ok]
  decide +kernel
def t17264 : CertTree := (.dual 10001 [(1667,p 0x2eba64a0e21061e58841842082102),(1666,p 0x5d321081a2108)] [])
theorem t17264_ok : checkTreeNode 12 85 8 [1,4,7,0,0,6,3,0,0,0,2] [] [] t17264 = true := by
  decide +kernel
def t17263 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t17263_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,3,0,0,0,2] [7] [] t17263 = true := by
  decide +kernel
def t17248 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t17248_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,3,0,0,7,2] [] [] t17248 = true := by
  decide +kernel
def t17247 : CertTree := (.branch false t34177 [(3,t34178),(4,t34179),(5,t34180),(7,t34181),(9,t34182)])
theorem t17247_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,3,0,7,0,2] [] [] t17247 = true := by
  dsimp only [t17247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34177_ok,t34178_ok,t34179_ok,t34180_ok,t34181_ok,t34182_ok]
  decide +kernel
def t17246 : CertTree := (.conflictDup 1 3 6 8)
theorem t17246_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,3,7,0,0,2] [] [] t17246 = true := by
  decide +kernel
def t17245 : CertTree := (.conflictDup 1 3 5 7)
theorem t17245_ok : checkTreeNode 12 85 8 [1,4,6,0,0,7,3,0,0,0,2] [] [] t17245 = true := by
  decide +kernel
def t17244 : CertTree := (.branch false t34171 [(3,t34172),(5,t34173),(7,t34174),(8,t34175),(9,t34176)])
theorem t17244_ok : checkTreeNode 12 85 8 [1,4,6,0,7,0,3,0,0,0,2] [] [] t17244 = true := by
  dsimp only [t17244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34171_ok,t34172_ok,t34173_ok,t34174_ok,t34175_ok,t34176_ok]
  decide +kernel
def t17243 : CertTree := (.dual 10000 [(357,p 0x2ebae5a0e4d11ca40c51852882942),(357,p 0xbaeb9283913c62902946),(357,p 0x5d74c841c89a2948),(715,p 0x5d744841c79a2948),(357,p 0x5d344841c7962948)] [])
theorem t17243_ok : checkTreeNode 12 85 8 [1,4,6,7,0,0,3,0,0,0,2] [] [] t17243 = true := by
  decide +kernel
def t17242 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a278c41852082902),(1,p 0x5d75c941c89e68a41842082102),(2,p 0x5d75c841c89e68841842082102),(3,p 0x5d744841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t17242_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,3,0,0,0,2] [7] [] t17242 = true := by
  decide +kernel
def t8039 : CertTree := (.branch false t17263 [(2,t17264),(3,t17265),(4,t17266),(7,t17267),(8,t17268),(9,t17269)])
theorem t8039_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,3,0,0,0,2] [] [] t8039 = true := by
  dsimp only [t8039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17263_ok,t17264_ok,t17265_ok,t17266_ok,t17267_ok,t17268_ok,t17269_ok]
  decide +kernel
def t8036 : CertTree := (.branch false t17242 [(3,t17243),(4,t17244),(5,t17245),(7,t17246),(8,t17247),(9,t17248)])
theorem t8036_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,3,0,0,0,2] [] [] t8036 = true := by
  dsimp only [t8036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17242_ok,t17243_ok,t17244_ok,t17245_ok,t17246_ok,t17247_ok,t17248_ok]
  decide +kernel
end Pure12L85
