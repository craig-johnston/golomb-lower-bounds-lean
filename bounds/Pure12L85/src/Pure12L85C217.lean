import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202953 : CertTree := (.conflictDup 5 7 8 10)
theorem t202953_ok : checkTreeNode 12 85 15 [1,6,0,11,4,9,10,2,14,5,3] [] [] t202953 = true := by
  decide +kernel
def t202952 : CertTree := (.conflictDup 0 3 5 8)
theorem t202952_ok : checkTreeNode 12 85 15 [1,6,14,11,4,9,10,2,0,5,3] [] [] t202952 = true := by
  decide +kernel
def t202951 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202951_ok : checkTreeNode 12 85 15 [1,6,0,11,4,9,10,2,0,5,3] [14] [] t202951 = true := by
  decide +kernel
def t202950 : CertTree := (.conflictDup 5 7 8 10)
theorem t202950_ok : checkTreeNode 12 85 15 [1,6,11,0,4,9,10,2,14,5,3] [] [] t202950 = true := by
  decide +kernel
def t202949 : CertTree := (.conflictDup 2 4 4 8)
theorem t202949_ok : checkTreeNode 12 85 15 [1,6,11,14,4,9,10,2,0,5,3] [] [] t202949 = true := by
  decide +kernel
def t202948 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202948_ok : checkTreeNode 12 85 15 [1,6,11,0,4,9,10,2,0,5,3] [14] [] t202948 = true := by
  decide +kernel
def t202947 : CertTree := (.conflictDup 5 8 8 11)
theorem t202947_ok : checkTreeNode 12 85 15 [1,6,0,13,4,5,14,2,10,8,3] [] [] t202947 = true := by
  decide +kernel
def t202946 : CertTree := (.conflictDup 0 3 8 11)
theorem t202946_ok : checkTreeNode 12 85 15 [1,6,14,13,4,5,0,2,10,8,3] [] [] t202946 = true := by
  decide +kernel
def t202945 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202945_ok : checkTreeNode 12 85 15 [1,6,0,13,4,5,0,2,10,8,3] [14] [] t202945 = true := by
  decide +kernel
def t189821 : CertTree := (.conflictDup 5 7 8 11)
theorem t189821_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,13,2,12,5,3] [] [] t189821 = true := by
  decide +kernel
def t189820 : CertTree := (.conflictDup 3 5 8 10)
theorem t189820_ok : checkTreeNode 12 85 14 [1,9,6,13,4,7,0,2,12,5,3] [] [] t189820 = true := by
  decide +kernel
def t189819 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t189819_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,0,2,12,5,3] [13] [] t189819 = true := by
  decide +kernel
def t189818 : CertTree := (.conflictDup 5 8 8 11)
theorem t189818_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,12,2,13,5,3] [] [] t189818 = true := by
  decide +kernel
def t189817 : CertTree := (.conflictDup 2 4 5 7)
theorem t189817_ok : checkTreeNode 12 85 14 [1,9,6,13,4,7,12,2,0,5,3] [] [] t189817 = true := by
  decide +kernel
def t189816 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189816_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,12,2,0,5,3] [13] [] t189816 = true := by
  decide +kernel
def t189815 : CertTree := (.conflictDup 5 8 8 11)
theorem t189815_ok : checkTreeNode 12 85 14 [1,6,0,12,4,10,9,2,13,5,3] [] [] t189815 = true := by
  decide +kernel
def t189814 : CertTree := (.conflictDup 1 3 5 7)
theorem t189814_ok : checkTreeNode 12 85 14 [1,6,13,12,4,10,9,2,0,5,3] [] [] t189814 = true := by
  decide +kernel
def t189813 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189813_ok : checkTreeNode 12 85 14 [1,6,0,12,4,10,9,2,0,5,3] [13] [] t189813 = true := by
  decide +kernel
def t189812 : CertTree := (.branch false t202951 [(2,t202952),(8,t202953)])
theorem t189812_ok : checkTreeNode 12 85 14 [1,6,0,11,4,9,10,2,0,5,3] [] [] t189812 = true := by
  dsimp only [t189812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202951_ok,t202952_ok,t202953_ok]
  decide +kernel
def t189811 : CertTree := (.branch false t202948 [(3,t202949),(8,t202950)])
theorem t189811_ok : checkTreeNode 12 85 14 [1,6,11,0,4,9,10,2,0,5,3] [] [] t189811 = true := by
  dsimp only [t189811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202948_ok,t202949_ok,t202950_ok]
  decide +kernel
def t189810 : CertTree := (.conflictDup 5 7 8 10)
theorem t189810_ok : checkTreeNode 12 85 14 [1,6,0,0,4,5,13,2,10,8,3] [] [] t189810 = true := by
  decide +kernel
def t189809 : CertTree := (.branch false t202945 [(2,t202946),(6,t202947)])
theorem t189809_ok : checkTreeNode 12 85 14 [1,6,0,13,4,5,0,2,10,8,3] [] [] t189809 = true := by
  dsimp only [t189809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202945_ok,t202946_ok,t202947_ok]
  decide +kernel
def t189808 : CertTree := (.conflictDup 0 3 7 10)
theorem t189808_ok : checkTreeNode 12 85 14 [1,6,13,0,4,5,0,2,10,8,3] [] [] t189808 = true := by
  decide +kernel
def t189807 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t189807_ok : checkTreeNode 12 85 14 [1,6,0,0,4,5,0,2,10,8,3] [13] [] t189807 = true := by
  decide +kernel
def t189806 : CertTree := (.conflictDup 5 8 8 10)
theorem t189806_ok : checkTreeNode 12 85 14 [1,6,10,0,4,5,13,2,12,8,3] [] [] t189806 = true := by
  decide +kernel
def t189805 : CertTree := (.conflictDup 2 4 8 11)
theorem t189805_ok : checkTreeNode 12 85 14 [1,6,10,13,4,5,0,2,12,8,3] [] [] t189805 = true := by
  decide +kernel
def t189804 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t189804_ok : checkTreeNode 12 85 14 [1,6,10,0,4,5,0,2,12,8,3] [13] [] t189804 = true := by
  decide +kernel
def t163643 : CertTree := (.branch false t189819 [(3,t189820),(6,t189821)])
theorem t163643_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,0,2,12,5,3] [] [] t163643 = true := by
  dsimp only [t163643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189819_ok,t189820_ok,t189821_ok]
  decide +kernel
def t163642 : CertTree := (.branch false t189816 [(3,t189817),(8,t189818)])
theorem t163642_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,12,2,0,5,3] [] [] t163642 = true := by
  dsimp only [t163642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189816_ok,t189817_ok,t189818_ok]
  decide +kernel
def t163641 : CertTree := (.conflictDup 0 3 3 5)
theorem t163641_ok : checkTreeNode 12 85 13 [1,9,6,12,4,7,0,2,0,5,3] [] [] t163641 = true := by
  decide +kernel
def t163640 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163640_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,0,2,0,5,3] [12] [] t163640 = true := by
  decide +kernel
def t163639 : CertTree := (.conflictDup 5 7 7 10)
theorem t163639_ok : checkTreeNode 12 85 13 [1,6,0,0,4,10,9,2,12,5,3] [] [] t163639 = true := by
  decide +kernel
def t163638 : CertTree := (.branch false t189813 [(2,t189814),(8,t189815)])
theorem t163638_ok : checkTreeNode 12 85 13 [1,6,0,12,4,10,9,2,0,5,3] [] [] t163638 = true := by
  dsimp only [t163638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189813_ok,t189814_ok,t189815_ok]
  decide +kernel
def t163637 : CertTree := (.conflictDup 0 3 5 7)
theorem t163637_ok : checkTreeNode 12 85 13 [1,6,12,0,4,10,9,2,0,5,3] [] [] t163637 = true := by
  decide +kernel
def t163636 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163636_ok : checkTreeNode 12 85 13 [1,6,0,0,4,10,9,2,0,5,3] [12] [] t163636 = true := by
  decide +kernel
def t163635 : CertTree := (.conflictDup 0 3 8 10)
theorem t163635_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,9,2,12,5,3] [] [] t163635 = true := by
  decide +kernel
def t163634 : CertTree := (.conflictDup 1 3 4 6)
theorem t163634_ok : checkTreeNode 12 85 13 [1,6,10,0,4,12,9,2,0,5,3] [] [] t163634 = true := by
  decide +kernel
def t163633 : CertTree := (.conflictDup 1 3 3 5)
theorem t163633_ok : checkTreeNode 12 85 13 [1,6,10,12,4,0,9,2,0,5,3] [] [] t163633 = true := by
  decide +kernel
def t163632 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163632_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,9,2,0,5,3] [12] [] t163632 = true := by
  decide +kernel
def t163631 : CertTree := (.advance 4 6 t189812)
theorem t163631_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,10,2,0,5,3] [] [] t163631 = true := by
  dsimp only [t163631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189812_ok]
  decide +kernel
def t163630 : CertTree := (.advance 4 6 t189811)
theorem t163630_ok : checkTreeNode 12 85 13 [1,6,11,0,4,9,10,2,0,5,3] [] [] t163630 = true := by
  dsimp only [t163630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189811_ok]
  decide +kernel
def t163629 : CertTree := (.conflictDup 4 6 7 9)
theorem t163629_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,11,2,12,5,3] [] [] t163629 = true := by
  decide +kernel
def t163628 : CertTree := (.conflictDup 2 4 5 7)
theorem t163628_ok : checkTreeNode 12 85 13 [1,6,9,12,4,10,11,2,0,5,3] [] [] t163628 = true := by
  decide +kernel
def t163627 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163627_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,11,2,0,5,3] [12] [] t163627 = true := by
  decide +kernel
def t163626 : CertTree := (.branch false t189807 [(2,t189808),(3,t189809),(6,t189810)])
theorem t163626_ok : checkTreeNode 12 85 13 [1,6,0,0,4,5,0,2,10,8,3] [] [] t163626 = true := by
  dsimp only [t163626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189807_ok,t189808_ok,t189809_ok,t189810_ok]
  decide +kernel
def t163625 : CertTree := (.branch false t189804 [(3,t189805),(6,t189806)])
theorem t163625_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,0,2,12,8,3] [] [] t163625 = true := by
  dsimp only [t163625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189804_ok,t189805_ok,t189806_ok]
  decide +kernel
def t163624 : CertTree := (.conflictDup 0 3 5 7)
theorem t163624_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,12,2,0,8,3] [] [] t163624 = true := by
  decide +kernel
def t163623 : CertTree := (.conflictDup 1 3 3 5)
theorem t163623_ok : checkTreeNode 12 85 13 [1,6,10,12,4,5,0,2,0,8,3] [] [] t163623 = true := by
  decide +kernel
def t163622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163622_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,0,2,0,8,3] [12] [] t163622 = true := by
  decide +kernel
def t126053 : CertTree := (.branch false t163640 [(3,t163641),(6,t163642),(8,t163643)])
theorem t126053_ok : checkTreeNode 12 85 12 [1,9,6,0,4,7,0,2,0,5,3] [] [] t126053 = true := by
  dsimp only [t126053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163640_ok,t163641_ok,t163642_ok,t163643_ok]
  decide +kernel
def t126052 : CertTree := (.branch false t163636 [(2,t163637),(3,t163638),(8,t163639)])
theorem t126052_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,9,2,0,5,3] [] [] t126052 = true := by
  dsimp only [t126052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163636_ok,t163637_ok,t163638_ok,t163639_ok]
  decide +kernel
def t126051 : CertTree := (.branch false t163632 [(3,t163633),(5,t163634),(8,t163635)])
theorem t126051_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,9,2,0,5,3] [] [] t126051 = true := by
  dsimp only [t126051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163632_ok,t163633_ok,t163634_ok,t163635_ok]
  decide +kernel
def t126050 : CertTree := (.conflictDup 5 7 8 11)
theorem t126050_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,10,2,11,5,3] [] [] t126050 = true := by
  decide +kernel
def t126049 : CertTree := (.advance 6 8 t163631)
theorem t126049_ok : checkTreeNode 12 85 12 [1,6,0,11,4,9,10,2,0,5,3] [] [] t126049 = true := by
  dsimp only [t126049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163631_ok]
  decide +kernel
def t126048 : CertTree := (.advance 6 8 t163630)
theorem t126048_ok : checkTreeNode 12 85 12 [1,6,11,0,4,9,10,2,0,5,3] [] [] t126048 = true := by
  dsimp only [t126048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163630_ok]
  decide +kernel
def t126047 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126047_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,10,2,0,5,3] [11] [] t126047 = true := by
  decide +kernel
def t126046 : CertTree := (.conflictDup 4 6 7 9)
theorem t126046_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,2,11,5,3] [] [] t126046 = true := by
  decide +kernel
def t126045 : CertTree := (.conflictDup 4 6 6 8)
theorem t126045_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,11,2,0,5,3] [] [] t126045 = true := by
  decide +kernel
def t126044 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126044_ok : checkTreeNode 12 85 12 [1,6,11,10,4,9,0,2,0,5,3] [] [] t126044 = true := by
  decide +kernel
def t126043 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126043_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,2,0,5,3] [11] [] t126043 = true := by
  decide +kernel
def t126042 : CertTree := (.conflictDup 1 3 8 10)
theorem t126042_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,2,11,5,3] [] [] t126042 = true := by
  decide +kernel
def t126041 : CertTree := (.conflictDup 4 6 6 8)
theorem t126041_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,11,2,0,5,3] [] [] t126041 = true := by
  decide +kernel
def t126040 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126040_ok : checkTreeNode 12 85 12 [1,6,10,11,4,9,0,2,0,5,3] [] [] t126040 = true := by
  decide +kernel
def t126039 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126039_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,2,0,5,3] [11] [] t126039 = true := by
  decide +kernel
def t126038 : CertTree := (.conflictDup 3 5 7 9)
theorem t126038_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,2,11,5,3] [] [] t126038 = true := by
  decide +kernel
def t126037 : CertTree := (.conflictDup 3 5 6 8)
theorem t126037_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,11,2,0,5,3] [] [] t126037 = true := by
  decide +kernel
def t126036 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126036_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,0,2,0,5,3] [] [] t126036 = true := by
  decide +kernel
def t126035 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126035_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,2,0,5,3] [11] [] t126035 = true := by
  decide +kernel
def t126034 : CertTree := (.conflictDup 0 3 8 10)
theorem t126034_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,10,2,11,5,3] [] [] t126034 = true := by
  decide +kernel
def t126033 : CertTree := (.conflictDup 1 3 4 6)
theorem t126033_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,10,2,0,5,3] [] [] t126033 = true := by
  decide +kernel
def t126032 : CertTree := (.conflictDup 1 3 3 5)
theorem t126032_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,10,2,0,5,3] [] [] t126032 = true := by
  decide +kernel
def t126031 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t126031_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,10,2,0,5,3] [11] [] t126031 = true := by
  decide +kernel
def t126030 : CertTree := (.conflictDup 0 3 8 10)
theorem t126030_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,2,11,5,3] [] [] t126030 = true := by
  decide +kernel
def t126029 : CertTree := (.branch false t163627 [(3,t163628),(8,t163629)])
theorem t126029_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,11,2,0,5,3] [] [] t126029 = true := by
  dsimp only [t126029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163627_ok,t163628_ok,t163629_ok]
  decide +kernel
def t126028 : CertTree := (.conflictDup 1 3 3 5)
theorem t126028_ok : checkTreeNode 12 85 12 [1,6,9,11,4,10,0,2,0,5,3] [] [] t126028 = true := by
  decide +kernel
def t126027 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126027_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,2,0,5,3] [11] [] t126027 = true := by
  decide +kernel
def t126026 : CertTree := (.advance 7 9 t163626)
theorem t126026_ok : checkTreeNode 12 85 12 [1,6,0,0,4,5,0,2,10,8,3] [] [] t126026 = true := by
  dsimp only [t126026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163626_ok]
  decide +kernel
def t126025 : CertTree := (.branch false t163622 [(3,t163623),(6,t163624),(8,t163625)])
theorem t126025_ok : checkTreeNode 12 85 12 [1,6,10,0,4,5,0,2,0,8,3] [] [] t126025 = true := by
  dsimp only [t126025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163622_ok,t163623_ok,t163624_ok,t163625_ok]
  decide +kernel
def t126024 : CertTree := (.conflictDup 7 9 9 11)
theorem t126024_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,0,2,11,10,3] [] [] t126024 = true := by
  decide +kernel
def t126023 : CertTree := (.conflictDup 6 8 9 11)
theorem t126023_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,11,2,0,10,3] [] [] t126023 = true := by
  decide +kernel
def t126022 : CertTree := (.conflictDup 0 3 3 5)
theorem t126022_ok : checkTreeNode 12 85 12 [1,6,8,11,4,5,0,2,0,10,3] [] [] t126022 = true := by
  decide +kernel
def t126021 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126021_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,0,2,0,10,3] [11] [] t126021 = true := by
  decide +kernel
def t89060 : CertTree := (.advance 4 6 t126053)
theorem t89060_ok : checkTreeNode 12 85 11 [1,9,6,0,4,7,0,2,0,5,3] [] [] t89060 = true := by
  dsimp only [t89060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126053_ok]
  decide +kernel
def t89059 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89059_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,2,10,5,3] [] [] t89059 = true := by
  decide +kernel
def t89058 : CertTree := (.advance 6 8 t126052)
theorem t89058_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,9,2,0,5,3] [] [] t89058 = true := by
  dsimp only [t89058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126052_ok]
  decide +kernel
def t89057 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t89057_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,9,2,0,5,3] [] [] t89057 = true := by
  decide +kernel
def t89056 : CertTree := (.advance 6 8 t126051)
theorem t89056_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,9,2,0,5,3] [] [] t89056 = true := by
  dsimp only [t89056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126051_ok]
  decide +kernel
def t89055 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89055_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,2,0,5,3] [10] [] t89055 = true := by
  decide +kernel
def t89054 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t89054_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,2,10,5,3] [] [] t89054 = true := by
  decide +kernel
def t89053 : CertTree := (.branch false t126047 [(2,t126048),(3,t126049),(8,t126050)])
theorem t89053_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,10,2,0,5,3] [] [] t89053 = true := by
  dsimp only [t89053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126047_ok,t126048_ok,t126049_ok,t126050_ok]
  decide +kernel
def t89052 : CertTree := (.branch false t126043 [(2,t126044),(6,t126045),(8,t126046)])
theorem t89052_ok : checkTreeNode 12 85 11 [1,6,0,10,4,9,0,2,0,5,3] [] [] t89052 = true := by
  dsimp only [t89052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126043_ok,t126044_ok,t126045_ok,t126046_ok]
  decide +kernel
def t89051 : CertTree := (.branch false t126039 [(3,t126040),(6,t126041),(8,t126042)])
theorem t89051_ok : checkTreeNode 12 85 11 [1,6,10,0,4,9,0,2,0,5,3] [] [] t89051 = true := by
  dsimp only [t89051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126039_ok,t126040_ok,t126041_ok,t126042_ok]
  decide +kernel
def t89050 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t89050_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,2,0,5,3] [10] [] t89050 = true := by
  decide +kernel
def t89049 : CertTree := (.dual 16 [(1,p 0x1544831431882c518828c2),(1,p 0x11346314318824318818c2),(3,p 0x1134631418c6)] [])
theorem t89049_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,2,10,5,3] [] [] t89049 = true := by
  decide +kernel
def t89048 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t89048_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,10,2,0,5,3] [] [] t89048 = true := by
  decide +kernel
def t89047 : CertTree := (.branch false t126035 [(2,t126036),(6,t126037),(8,t126038)])
theorem t89047_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,0,2,0,5,3] [] [] t89047 = true := by
  dsimp only [t89047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126035_ok,t126036_ok,t126037_ok,t126038_ok]
  decide +kernel
def t89046 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t89046_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,0,2,0,5,3] [] [] t89046 = true := by
  decide +kernel
def t89045 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t89045_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,2,0,5,3] [10] [] t89045 = true := by
  decide +kernel
def t89044 : CertTree := (.conflictDup 1 3 8 10)
theorem t89044_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,2,10,5,3] [] [] t89044 = true := by
  decide +kernel
def t89043 : CertTree := (.branch false t126031 [(3,t126032),(5,t126033),(8,t126034)])
theorem t89043_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,10,2,0,5,3] [] [] t89043 = true := by
  dsimp only [t89043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126031_ok,t126032_ok,t126033_ok,t126034_ok]
  decide +kernel
def t89042 : CertTree := (.branch false t126027 [(3,t126028),(6,t126029),(8,t126030)])
theorem t89042_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,0,2,0,5,3] [] [] t89042 = true := by
  dsimp only [t89042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126027_ok,t126028_ok,t126029_ok,t126030_ok]
  decide +kernel
def t89041 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t89041_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,0,2,0,5,3] [] [] t89041 = true := by
  decide +kernel
def t89040 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t89040_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,2,0,5,3] [10] [] t89040 = true := by
  decide +kernel
def t89039 : CertTree := (.advance 9 11 t126026)
theorem t89039_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,0,2,10,8,3] [] [] t89039 = true := by
  dsimp only [t89039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126026_ok]
  decide +kernel
def t89038 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t89038_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,10,2,0,8,3] [] [] t89038 = true := by
  decide +kernel
def t89037 : CertTree := (.dual 9997 [(588,p 0x5cb4a0b92730939441c834618830c2),(294,p 0x5cb4a0990730839439c834518828c2),(1471,p 0x4a52)] [])
theorem t89037_ok : checkTreeNode 12 85 11 [1,6,0,10,4,5,0,2,0,8,3] [] [] t89037 = true := by
  decide +kernel
def t89036 : CertTree := (.advance 9 11 t126025)
theorem t89036_ok : checkTreeNode 12 85 11 [1,6,10,0,4,5,0,2,0,8,3] [] [] t89036 = true := by
  dsimp only [t89036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126025_ok]
  decide +kernel
def t89035 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t89035_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,0,2,0,8,3] [10] [] t89035 = true := by
  decide +kernel
def t89034 : CertTree := (.branch false t126021 [(3,t126022),(6,t126023),(8,t126024)])
theorem t89034_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,2,0,10,3] [] [] t89034 = true := by
  dsimp only [t89034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126021_ok,t126022_ok,t126023_ok,t126024_ok]
  decide +kernel
def t89033 : CertTree := (.dual 10 [(1,p 0xb96a48b520a92730939468c41852082902)] [])
theorem t89033_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,2,10,0,3] [] [] t89033 = true := by
  decide +kernel
def t89032 : CertTree := (.conflictDup 0 3 5 7)
theorem t89032_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,10,2,0,0,3] [] [] t89032 = true := by
  decide +kernel
def t89031 : CertTree := (.conflictDup 1 3 3 5)
theorem t89031_ok : checkTreeNode 12 85 11 [1,6,8,10,4,5,0,2,0,0,3] [] [] t89031 = true := by
  decide +kernel
def t89030 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t89030_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,2,0,0,3] [10] [] t89030 = true := by
  decide +kernel
def t53011 : CertTree := (.dual 10001 [(1667,p 0x1120e60e728d10830e1882),(833,p 0x78e730d10830e1882)] [])
theorem t53011_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,0,2,9,5,3] [] [] t53011 = true := by
  decide +kernel
def t53010 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t53010_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,9,2,0,5,3] [] [] t53010 = true := by
  decide +kernel
def t53009 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t53009_ok : checkTreeNode 12 85 10 [1,0,7,9,4,6,0,2,0,5,3] [] [] t53009 = true := by
  decide +kernel
def t53008 : CertTree := (.conflictDup 0 2 4 6)
theorem t53008_ok : checkTreeNode 12 85 10 [1,9,7,0,4,6,0,2,0,5,3] [] [] t53008 = true := by
  decide +kernel
def t53007 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53007_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,0,2,0,5,3] [9] [] t53007 = true := by
  decide +kernel
def t53006 : CertTree := (.conflictDup 4 6 7 9)
theorem t53006_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,0,2,9,5,3] [] [] t53006 = true := by
  decide +kernel
def t53005 : CertTree := (.conflictDup 4 6 6 8)
theorem t53005_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,9,2,0,5,3] [] [] t53005 = true := by
  decide +kernel
def t53004 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t53004_ok : checkTreeNode 12 85 10 [1,0,6,9,4,7,0,2,0,5,3] [] [] t53004 = true := by
  decide +kernel
def t53003 : CertTree := (.advance 0 2 t89060)
theorem t53003_ok : checkTreeNode 12 85 10 [1,9,6,0,4,7,0,2,0,5,3] [] [] t53003 = true := by
  dsimp only [t53003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89060_ok]
  decide +kernel
def t53002 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53002_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,0,2,0,5,3] [9] [] t53002 = true := by
  decide +kernel
def t53001 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t53001_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,2,9,5,3] [] [] t53001 = true := by
  decide +kernel
def t53000 : CertTree := (.branch false t89055 [(2,t89056),(3,t89057),(5,t89058),(8,t89059)])
theorem t53000_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,9,2,0,5,3] [] [] t53000 = true := by
  dsimp only [t53000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89055_ok,t89056_ok,t89057_ok,t89058_ok,t89059_ok]
  decide +kernel
def t52999 : CertTree := (.branch false t89050 [(2,t89051),(3,t89052),(6,t89053),(8,t89054)])
theorem t52999_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,0,2,0,5,3] [] [] t52999 = true := by
  dsimp only [t52999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89050_ok,t89051_ok,t89052_ok,t89053_ok,t89054_ok]
  decide +kernel
def t52998 : CertTree := (.branch false t89045 [(2,t89046),(5,t89047),(6,t89048),(8,t89049)])
theorem t52998_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,0,2,0,5,3] [] [] t52998 = true := by
  dsimp only [t52998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89045_ok,t89046_ok,t89047_ok,t89048_ok,t89049_ok]
  decide +kernel
def t52997 : CertTree := (.branch false t89040 [(3,t89041),(5,t89042),(6,t89043),(8,t89044)])
theorem t52997_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,0,2,0,5,3] [] [] t52997 = true := by
  dsimp only [t52997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89040_ok,t89041_ok,t89042_ok,t89043_ok,t89044_ok]
  decide +kernel
def t52996 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t52996_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,2,0,5,3] [9] [] t52996 = true := by
  decide +kernel
def t52995 : CertTree := (.branch false t89035 [(2,t89036),(3,t89037),(6,t89038),(8,t89039)])
theorem t52995_ok : checkTreeNode 12 85 10 [1,6,0,0,4,5,0,2,0,8,3] [] [] t52995 = true := by
  dsimp only [t52995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89035_ok,t89036_ok,t89037_ok,t89038_ok,t89039_ok]
  decide +kernel
def t52994 : CertTree := (.branch false t89030 [(3,t89031),(6,t89032),(8,t89033),(9,t89034)])
theorem t52994_ok : checkTreeNode 12 85 10 [1,6,8,0,4,5,0,2,0,0,3] [] [] t52994 = true := by
  dsimp only [t52994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89030_ok,t89031_ok,t89032_ok,t89033_ok,t89034_ok]
  decide +kernel
def t28098 : CertTree := (.branch false t53007 [(1,t53008),(3,t53009),(6,t53010),(8,t53011)])
theorem t28098_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,0,2,0,5,3] [] [] t28098 = true := by
  dsimp only [t28098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53007_ok,t53008_ok,t53009_ok,t53010_ok,t53011_ok]
  decide +kernel
def t28097 : CertTree := (.branch false t53002 [(1,t53003),(3,t53004),(6,t53005),(8,t53006)])
theorem t28097_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,0,2,0,5,3] [] [] t28097 = true := by
  dsimp only [t28097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53002_ok,t53003_ok,t53004_ok,t53005_ok,t53006_ok]
  decide +kernel
def t28096 : CertTree := (.branch false t52996 [(2,t52997),(3,t52998),(5,t52999),(6,t53000),(8,t53001)])
theorem t28096_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,2,0,5,3] [] [] t28096 = true := by
  dsimp only [t28096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52996_ok,t52997_ok,t52998_ok,t52999_ok,t53000_ok,t53001_ok]
  decide +kernel
def t28095 : CertTree := (.advance 4 6 t52995)
theorem t28095_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,2,0,8,3] [] [] t28095 = true := by
  dsimp only [t28095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52995_ok]
  decide +kernel
def t28094 : CertTree := (.dual 9999 [(649,p 0x172d4916a41728e612729134618830c2),(130,p 0x172d4916a41320e610728d24318818c2),(195,p 0x2d4a1618c6),(1494,p 0xb52818c6)] [])
theorem t28094_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,2,8,0,3] [] [] t28094 = true := by
  decide +kernel
def t28093 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t28093_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,8,2,0,0,3] [] [] t28093 = true := by
  decide +kernel
def t28092 : CertTree := (.dual 10001 [(645,p 0x175cb4a0b92730939441c834618830c2),(323,p 0x5d72d282641cc2c418820c2),(322,p 0xba64a50)] [])
theorem t28092_ok : checkTreeNode 12 85 9 [1,6,0,8,4,5,0,2,0,0,3] [] [] t28092 = true := by
  decide +kernel
def t28091 : CertTree := (.advance 4 6 t52994)
theorem t28091_ok : checkTreeNode 12 85 9 [1,6,8,0,4,5,0,2,0,0,3] [] [] t28091 = true := by
  dsimp only [t28091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52994_ok]
  decide +kernel
def t28090 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t28090_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,2,0,0,3] [8] [] t28090 = true := by
  decide +kernel
def t14194 : CertTree := (.dual 9998 [(205,p 0x2e59cc2ce52279a3082),(137,p 0x2239cc1ce51a58e1882),(206,p 0x2239cc1ce51a48e1882),(890,p 0x1e39cc1ce51a48e1882),(343,p 0x1e39cc1ce51a38e1882),(411,p 0x1e39cc1ce51638e1882)] [])
theorem t14194_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,2,7,5,3] [] [] t14194 = true := by
  decide +kernel
def t14193 : CertTree := (.dual 10006 [(385,p 0xb96940b49c5a4c2d252a79e3882),(1153,p 0x2d291638e1882),(385,p 0x10840a1082)] [])
theorem t14193_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,7,2,0,5,3] [] [] t14193 = true := by
  decide +kernel
def t14192 : CertTree := (.dual 9998 [(833,p 0xb96941724e610728839069a3082),(834,p 0x1325280a1082)] [])
theorem t14192_ok : checkTreeNode 12 85 8 [1,0,0,7,4,6,0,2,0,5,3] [] [] t14192 = true := by
  decide +kernel
def t14191 : CertTree := (.advance 9 11 t28098)
theorem t14191_ok : checkTreeNode 12 85 8 [1,0,7,0,4,6,0,2,0,5,3] [] [] t14191 = true := by
  dsimp only [t14191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28098_ok]
  decide +kernel
def t14190 : CertTree := (.conflictDup 0 2 9 11)
theorem t14190_ok : checkTreeNode 12 85 8 [1,7,0,0,4,6,0,2,0,5,3] [] [] t14190 = true := by
  decide +kernel
def t14189 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t14189_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,2,0,5,3] [7] [] t14189 = true := by
  decide +kernel
def t14188 : CertTree := (.dual 10001 [(234,p 0x2eb8e62873106922082),(351,p 0x2a78e62863105922082),(351,p 0x2678e628631058e1882),(204,p 0x2678e628631048e1882),(410,p 0xf3c631448e1882),(146,p 0xf3c631448a1082),(29,p 0xf3c631438a1082),(1140,p 0x3c631838a1082)] [])
theorem t14188_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,2,7,5,3] [] [] t14188 = true := by
  decide +kernel
def t14187 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t14187_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,7,2,0,5,3] [] [] t14187 = true := by
  decide +kernel
def t14186 : CertTree := (.dual 9998 [(833,p 0xb96941724e610728839069a3082),(834,p 0x1325280a1082)] [])
theorem t14186_ok : checkTreeNode 12 85 8 [1,0,0,6,4,7,0,2,0,5,3] [] [] t14186 = true := by
  decide +kernel
def t14185 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t14185_ok : checkTreeNode 12 85 8 [1,0,7,6,4,0,0,2,0,5,3] [] [] t14185 = true := by
  decide +kernel
def t14184 : CertTree := (.conflictDup 0 2 9 11)
theorem t14184_ok : checkTreeNode 12 85 8 [1,7,0,6,4,0,0,2,0,5,3] [] [] t14184 = true := by
  decide +kernel
def t14183 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t14183_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,2,0,5,3] [7] [] t14183 = true := by
  decide +kernel
def t14182 : CertTree := (.dual 10001 [(417,p 0x2e992628d1883162882),(416,p 0x2278e628d14830e1882),(625,p 0x2278c628b14830e1882),(625,p 0x89e318a14840e1882)] [])
theorem t14182_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,2,7,5,3] [] [] t14182 = true := by
  decide +kernel
def t14181 : CertTree := (.dual 10001 [(811,p 0xb96940b49c990628f1883162882),(270,p 0xb96940949c890628b14830e1882),(135,p 0xd18c50a1082),(1081,p 0xa1082)] [])
theorem t14181_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,7,2,0,5,3] [] [] t14181 = true := by
  decide +kernel
def t14180 : CertTree := (.advance 9 11 t28097)
theorem t14180_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,0,2,0,5,3] [] [] t14180 = true := by
  dsimp only [t14180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28097_ok]
  decide +kernel
def t14179 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t14179_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,0,2,0,5,3] [] [] t14179 = true := by
  decide +kernel
def t14178 : CertTree := (.conflictDup 0 2 9 11)
theorem t14178_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,0,2,0,5,3] [] [] t14178 = true := by
  decide +kernel
def t14177 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14177_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,2,0,5,3] [7] [] t14177 = true := by
  decide +kernel
def t14176 : CertTree := (.advance 9 11 t28096)
theorem t14176_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,0,2,0,5,3] [] [] t14176 = true := by
  dsimp only [t14176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28096_ok]
  decide +kernel
def t14175 : CertTree := (.dual 9998 [(769,p 0xb96941320e610728d1883122082),(769,p 0xb96941120e610728d14830e1882),(1154,p 0xa1082)] [])
theorem t14175_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,2,0,7,3] [] [] t14175 = true := by
  decide +kernel
def t14174 : CertTree := (.conflictDup 4 6 7 9)
theorem t14174_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,2,7,0,3] [] [] t14174 = true := by
  decide +kernel
def t14173 : CertTree := (.conflictDup 4 6 6 8)
theorem t14173_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,7,2,0,0,3] [] [] t14173 = true := by
  decide +kernel
def t14172 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t14172_ok : checkTreeNode 12 85 8 [1,0,6,7,4,5,0,2,0,0,3] [] [] t14172 = true := by
  decide +kernel
def t14171 : CertTree := (.dual 10000 [(667,p 0x175cb4a0992730839468c41852082902),(666,p 0x5d72d282641cc20e51a2906),(2000,p 0x5294)] [])
theorem t14171_ok : checkTreeNode 12 85 8 [1,7,6,0,4,5,0,2,0,0,3] [] [] t14171 = true := by
  decide +kernel
def t14170 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t14170_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,2,0,0,3] [7] [] t14170 = true := by
  decide +kernel
def t14169 : CertTree := (.branch false t28090 [(2,t28091),(3,t28092),(6,t28093),(8,t28094),(9,t28095)])
theorem t14169_ok : checkTreeNode 12 85 8 [1,6,0,0,4,5,0,2,0,0,3] [] [] t14169 = true := by
  dsimp only [t14169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28090_ok,t28091_ok,t28092_ok,t28093_ok,t28094_ok,t28095_ok]
  decide +kernel
def t6504 : CertTree := (.conflictDup 7 9 9 11)
theorem t6504_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,2,6,5,3] [] [] t6504 = true := by
  decide +kernel
def t6503 : CertTree := (.conflictDup 6 8 9 11)
theorem t6503_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,6,2,0,5,3] [] [] t6503 = true := by
  decide +kernel
def t6502 : CertTree := (.branch false t14189 [(1,t14190),(2,t14191),(3,t14192),(6,t14193),(8,t14194)])
theorem t6502_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,2,0,5,3] [] [] t6502 = true := by
  dsimp only [t6502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14189_ok,t14190_ok,t14191_ok,t14192_ok,t14193_ok,t14194_ok]
  decide +kernel
def t6501 : CertTree := (.branch false t14183 [(1,t14184),(2,t14185),(5,t14186),(6,t14187),(8,t14188)])
theorem t6501_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,2,0,5,3] [] [] t6501 = true := by
  dsimp only [t6501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14183_ok,t14184_ok,t14185_ok,t14186_ok,t14187_ok,t14188_ok]
  decide +kernel
def t6500 : CertTree := (.branch false t14177 [(1,t14178),(3,t14179),(5,t14180),(6,t14181),(8,t14182)])
theorem t6500_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,2,0,5,3] [] [] t6500 = true := by
  dsimp only [t6500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14177_ok,t14178_ok,t14179_ok,t14180_ok,t14181_ok,t14182_ok]
  decide +kernel
def t6499 : CertTree := (.advance 0 2 t14176)
theorem t6499_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,2,0,5,3] [] [] t6499 = true := by
  dsimp only [t6499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14176_ok]
  decide +kernel
def t6498 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6498_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,2,0,5,3] [6] [] t6498 = true := by
  decide +kernel
def t6497 : CertTree := (.conflictDup 4 6 9 11)
theorem t6497_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,2,0,6,3] [] [] t6497 = true := by
  decide +kernel
def t6496 : CertTree := (.dual 8 [(1,p 0x2e5a922d482649cc20e51a6922082),(1,p 0x2d4a0a1082)] [])
theorem t6496_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,2,6,0,3] [] [] t6496 = true := by
  decide +kernel
def t6495 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e25261e6962882),(1,p 0xbae5a5025271a5922082),(2,p 0x5d72d281a4922082),(3,p 0x172d291638e1882),(1,p 0x5a9410840a1082)] [])
theorem t6495_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,6,2,0,0,3] [] [] t6495 = true := by
  decide +kernel
def t6494 : CertTree := (.dual 9998 [(446,p 0x2eb9694172ce614728939069a3082),(268,p 0x2eb96941320e610728839069a3082),(1429,p 0x5c94a438a1082)] [])
theorem t6494_ok : checkTreeNode 12 85 7 [1,0,0,6,4,5,0,2,0,0,3] [] [] t6494 = true := by
  decide +kernel
def t6493 : CertTree := (.branch false t14170 [(1,t14171),(3,t14172),(6,t14173),(8,t14174),(9,t14175)])
theorem t6493_ok : checkTreeNode 12 85 7 [1,0,6,0,4,5,0,2,0,0,3] [] [] t6493 = true := by
  dsimp only [t6493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14170_ok,t14171_ok,t14172_ok,t14173_ok,t14174_ok,t14175_ok]
  decide +kernel
def t6492 : CertTree := (.advance 0 2 t14169)
theorem t6492_ok : checkTreeNode 12 85 7 [1,6,0,0,4,5,0,2,0,0,3] [] [] t6492 = true := by
  dsimp only [t6492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14169_ok]
  decide +kernel
def t6491 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t6491_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,2,0,0,3] [6] [] t6491 = true := by
  decide +kernel
def t2448 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e6962882),(1,p 0xbae5a504c839879a5922082),(2,p 0xbae5a5044839879a4922082),(3,p 0x2e5a5244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t2448_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,2,0,0,3] [5] [] t2448 = true := by
  decide +kernel
def t2447 : CertTree := (.branch false t6498 [(1,t6499),(2,t6500),(3,t6501),(5,t6502),(6,t6503),(8,t6504)])
theorem t2447_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,2,0,5,3] [] [] t2447 = true := by
  dsimp only [t2447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6498_ok,t6499_ok,t6500_ok,t6501_ok,t6502_ok,t6503_ok,t6504_ok]
  decide +kernel
def t2446 : CertTree := (.dual 10002 [(612,p 0x5cb5245a905d324c51a6962882),(204,p 0x5cb5245a9055324c51a6962882),(613,p 0x5cb5245a9044d18c51a38e1882)] [])
theorem t2446_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,2,5,0,3] [] [] t2446 = true := by
  decide +kernel
def t2445 : CertTree := (.dual 10000 [(310,p 0x5d72d2816939324c5226962882),(266,p 0x5d72d2816939324c5225962882),(311,p 0x5d72d2816939320c51e5962882),(55,p 0x5d72d2814939120c51658e1882),(11,p 0x2ea92941120c51638e1882),(78,p 0x2e4a5234631438e1882),(1164,p 0xb52838a1082)] [])
theorem t2445_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,5,2,0,0,3] [] [] t2445 = true := by
  decide +kernel
def t2444 : CertTree := (.branch false t6491 [(1,t6492),(2,t6493),(3,t6494),(6,t6495),(8,t6496),(9,t6497)])
theorem t2444_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,0,2,0,0,3] [] [] t2444 = true := by
  dsimp only [t2444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6491_ok,t6492_ok,t6493_ok,t6494_ok,t6495_ok,t6496_ok,t6497_ok]
  decide +kernel
end Pure12L85
