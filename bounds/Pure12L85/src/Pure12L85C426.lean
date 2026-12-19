import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208136 : CertTree := (.conflictDup 1 5 7 10)
theorem t208136_ok : checkTreeNode 12 85 16 [1,2,8,15,4,14,6,13,9,7,5] [] [] t208136 = true := by
  decide +kernel
def t208135 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208135_ok : checkTreeNode 12 85 16 [1,2,8,0,4,14,6,13,9,7,5] [15] [] t208135 = true := by
  decide +kernel
def t201631 : CertTree := (.branch false t208135 [(3,t208136)])
theorem t201631_ok : checkTreeNode 12 85 15 [1,2,8,0,4,14,6,13,9,7,5] [] [] t201631 = true := by
  dsimp only [t201631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208135_ok,t208136_ok]
  decide +kernel
def t201630 : CertTree := (.conflictDup 0 5 7 10)
theorem t201630_ok : checkTreeNode 12 85 15 [1,2,8,14,4,0,6,13,9,7,5] [] [] t201630 = true := by
  decide +kernel
def t201629 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201629_ok : checkTreeNode 12 85 15 [1,2,8,0,4,0,6,13,9,7,5] [14] [] t201629 = true := by
  decide +kernel
def t201628 : CertTree := (.conflictDup 4 7 7 9)
theorem t201628_ok : checkTreeNode 12 85 15 [1,2,8,0,4,13,6,14,9,7,5] [] [] t201628 = true := by
  decide +kernel
def t201627 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t201627_ok : checkTreeNode 12 85 15 [1,2,8,14,4,13,6,0,9,7,5] [] [] t201627 = true := by
  decide +kernel
def t201626 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t201626_ok : checkTreeNode 12 85 15 [1,2,8,0,4,13,6,0,9,7,5] [14] [] t201626 = true := by
  decide +kernel
def t186581 : CertTree := (.branch false t201629 [(3,t201630),(5,t201631)])
theorem t186581_ok : checkTreeNode 12 85 14 [1,2,8,0,4,0,6,13,9,7,5] [] [] t186581 = true := by
  dsimp only [t186581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201629_ok,t201630_ok,t201631_ok]
  decide +kernel
def t186580 : CertTree := (.branch false t201626 [(3,t201627),(7,t201628)])
theorem t186580_ok : checkTreeNode 12 85 14 [1,2,8,0,4,13,6,0,9,7,5] [] [] t186580 = true := by
  dsimp only [t186580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201626_ok,t201627_ok,t201628_ok]
  decide +kernel
def t186579 : CertTree := (.conflictDup 2 4 8 11)
theorem t186579_ok : checkTreeNode 12 85 14 [1,2,8,13,4,0,6,0,9,7,5] [] [] t186579 = true := by
  decide +kernel
def t186578 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t186578_ok : checkTreeNode 12 85 14 [1,2,8,0,4,0,6,0,9,7,5] [13] [] t186578 = true := by
  decide +kernel
def t186577 : CertTree := (.conflictDup 5 7 7 9)
theorem t186577_ok : checkTreeNode 12 85 14 [1,2,8,0,4,13,6,12,7,9,5] [] [] t186577 = true := by
  decide +kernel
def t186576 : CertTree := (.conflictDup 2 4 8 11)
theorem t186576_ok : checkTreeNode 12 85 14 [1,2,8,13,4,0,6,12,7,9,5] [] [] t186576 = true := by
  decide +kernel
def t186575 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186575_ok : checkTreeNode 12 85 14 [1,2,8,0,4,0,6,12,7,9,5] [13] [] t186575 = true := by
  decide +kernel
def t157743 : CertTree := (.branch false t186578 [(3,t186579),(5,t186580),(7,t186581)])
theorem t157743_ok : checkTreeNode 12 85 13 [1,2,8,0,4,0,6,0,9,7,5] [] [] t157743 = true := by
  dsimp only [t157743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186578_ok,t186579_ok,t186580_ok,t186581_ok]
  decide +kernel
def t157742 : CertTree := (.branch false t186575 [(3,t186576),(5,t186577)])
theorem t157742_ok : checkTreeNode 12 85 13 [1,2,8,0,4,0,6,12,7,9,5] [] [] t157742 = true := by
  dsimp only [t157742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186575_ok,t186576_ok,t186577_ok]
  decide +kernel
def t157741 : CertTree := (.conflictDup 4 6 8 10)
theorem t157741_ok : checkTreeNode 12 85 13 [1,2,8,0,4,12,6,0,7,9,5] [] [] t157741 = true := by
  decide +kernel
def t157740 : CertTree := (.conflictDup 3 5 8 10)
theorem t157740_ok : checkTreeNode 12 85 13 [1,2,8,12,4,0,6,0,7,9,5] [] [] t157740 = true := by
  decide +kernel
def t157739 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157739_ok : checkTreeNode 12 85 13 [1,2,8,0,4,0,6,0,7,9,5] [12] [] t157739 = true := by
  decide +kernel
def t157738 : CertTree := (.conflictDup 4 7 8 11)
theorem t157738_ok : checkTreeNode 12 85 13 [1,2,0,11,4,6,12,7,9,8,5] [] [] t157738 = true := by
  decide +kernel
def t157737 : CertTree := (.conflictDup 1 5 7 11)
theorem t157737_ok : checkTreeNode 12 85 13 [1,2,12,11,4,6,0,7,9,8,5] [] [] t157737 = true := by
  decide +kernel
def t157736 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157736_ok : checkTreeNode 12 85 13 [1,2,0,11,4,6,0,7,9,8,5] [12] [] t157736 = true := by
  decide +kernel
def t117802 : CertTree := (.advance 9 11 t157743)
theorem t117802_ok : checkTreeNode 12 85 12 [1,2,8,0,4,0,6,0,9,7,5] [] [] t117802 = true := by
  dsimp only [t117802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157743_ok]
  decide +kernel
def t117801 : CertTree := (.branch false t157739 [(3,t157740),(5,t157741),(7,t157742)])
theorem t117801_ok : checkTreeNode 12 85 12 [1,2,8,0,4,0,6,0,7,9,5] [] [] t117801 = true := by
  dsimp only [t117801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157739_ok,t157740_ok,t157741_ok,t157742_ok]
  decide +kernel
def t117800 : CertTree := (.conflictDup 6 8 8 11)
theorem t117800_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,11,9,8,7,5] [] [] t117800 = true := by
  decide +kernel
def t117799 : CertTree := (.conflictDup 3 5 8 10)
theorem t117799_ok : checkTreeNode 12 85 12 [1,2,0,11,4,6,0,9,8,7,5] [] [] t117799 = true := by
  decide +kernel
def t117798 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t117798_ok : checkTreeNode 12 85 12 [1,2,11,0,4,6,0,9,8,7,5] [] [] t117798 = true := by
  decide +kernel
def t117797 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117797_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,0,9,8,7,5] [11] [] t117797 = true := by
  decide +kernel
def t117796 : CertTree := (.conflictDup 3 6 7 9)
theorem t117796_ok : checkTreeNode 12 85 12 [1,2,0,9,4,6,0,11,8,7,5] [] [] t117796 = true := by
  decide +kernel
def t117795 : CertTree := (.dual 10000 [(3333,p 0x4a101c318818c2),(3334,p 0x4210)] [])
theorem t117795_ok : checkTreeNode 12 85 12 [1,2,0,9,4,6,11,0,8,7,5] [] [] t117795 = true := by
  decide +kernel
def t117794 : CertTree := (.conflictDup 2 4 8 11)
theorem t117794_ok : checkTreeNode 12 85 12 [1,2,11,9,4,6,0,0,8,7,5] [] [] t117794 = true := by
  decide +kernel
def t117793 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t117793_ok : checkTreeNode 12 85 12 [1,2,0,9,4,6,0,0,8,7,5] [11] [] t117793 = true := by
  decide +kernel
def t117792 : CertTree := (.conflictDup 4 7 8 11)
theorem t117792_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,11,8,9,7,5] [] [] t117792 = true := by
  decide +kernel
def t117791 : CertTree := (.conflictDup 3 6 8 11)
theorem t117791_ok : checkTreeNode 12 85 12 [1,2,0,11,4,6,0,8,9,7,5] [] [] t117791 = true := by
  decide +kernel
def t117790 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t117790_ok : checkTreeNode 12 85 12 [1,2,11,0,4,6,0,8,9,7,5] [] [] t117790 = true := by
  decide +kernel
def t117789 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117789_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,0,8,9,7,5] [11] [] t117789 = true := by
  decide +kernel
def t117788 : CertTree := (.conflictDup 5 8 8 11)
theorem t117788_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,9,8,11,7,5] [] [] t117788 = true := by
  decide +kernel
def t117787 : CertTree := (.conflictDup 3 5 5 7)
theorem t117787_ok : checkTreeNode 12 85 12 [1,2,0,11,4,6,9,8,0,7,5] [] [] t117787 = true := by
  decide +kernel
def t117786 : CertTree := (.dual 9998 [(588,p 0x172d2812938949878c41862083102),(2353,p 0x94a42108),(2941,p 0x4a52)] [])
theorem t117786_ok : checkTreeNode 12 85 12 [1,2,11,0,4,6,9,8,0,7,5] [] [] t117786 = true := by
  decide +kernel
def t117785 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t117785_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,9,8,0,7,5] [11] [] t117785 = true := by
  decide +kernel
def t117784 : CertTree := (.conflictDup 6 8 8 11)
theorem t117784_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,11,9,7,8,5] [] [] t117784 = true := by
  decide +kernel
def t117783 : CertTree := (.conflictDup 3 5 8 10)
theorem t117783_ok : checkTreeNode 12 85 12 [1,2,0,11,4,6,0,9,7,8,5] [] [] t117783 = true := by
  decide +kernel
def t117782 : CertTree := (.conflictDup 1 3 9 11)
theorem t117782_ok : checkTreeNode 12 85 12 [1,2,11,0,4,6,0,9,7,8,5] [] [] t117782 = true := by
  decide +kernel
def t117781 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117781_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,0,9,7,8,5] [11] [] t117781 = true := by
  decide +kernel
def t117780 : CertTree := (.conflictDup 4 7 8 11)
theorem t117780_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,11,8,7,9,5] [] [] t117780 = true := by
  decide +kernel
def t117779 : CertTree := (.conflictDup 3 6 8 11)
theorem t117779_ok : checkTreeNode 12 85 12 [1,2,0,11,4,6,0,8,7,9,5] [] [] t117779 = true := by
  decide +kernel
def t117778 : CertTree := (.conflictDup 0 3 9 11)
theorem t117778_ok : checkTreeNode 12 85 12 [1,2,11,0,4,6,0,8,7,9,5] [] [] t117778 = true := by
  decide +kernel
def t117777 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117777_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,0,8,7,9,5] [11] [] t117777 = true := by
  decide +kernel
def t117776 : CertTree := (.conflictDup 5 7 8 10)
theorem t117776_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,11,7,9,8,5] [] [] t117776 = true := by
  decide +kernel
def t117775 : CertTree := (.branch false t157736 [(2,t157737),(6,t157738)])
theorem t117775_ok : checkTreeNode 12 85 12 [1,2,0,11,4,6,0,7,9,8,5] [] [] t117775 = true := by
  dsimp only [t117775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157736_ok,t157737_ok,t157738_ok]
  decide +kernel
def t117774 : CertTree := (.conflictDup 1 3 9 11)
theorem t117774_ok : checkTreeNode 12 85 12 [1,2,11,0,4,6,0,7,9,8,5] [] [] t117774 = true := by
  decide +kernel
def t117773 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117773_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,0,7,9,8,5] [11] [] t117773 = true := by
  decide +kernel
def t117772 : CertTree := (.conflictDup 5 7 8 10)
theorem t117772_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,11,7,8,9,5] [] [] t117772 = true := by
  decide +kernel
def t117771 : CertTree := (.conflictDup 3 5 7 9)
theorem t117771_ok : checkTreeNode 12 85 12 [1,2,0,11,4,6,0,7,8,9,5] [] [] t117771 = true := by
  decide +kernel
def t117770 : CertTree := (.conflictDup 0 3 9 11)
theorem t117770_ok : checkTreeNode 12 85 12 [1,2,11,0,4,6,0,7,8,9,5] [] [] t117770 = true := by
  decide +kernel
def t117769 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117769_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,0,7,8,9,5] [11] [] t117769 = true := by
  decide +kernel
def t79347 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79347_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,6,10,8,7,5] [] [] t79347 = true := by
  decide +kernel
def t79346 : CertTree := (.conflictDup 4 7 8 11)
theorem t79346_ok : checkTreeNode 12 85 11 [1,2,0,9,4,10,6,0,8,7,5] [] [] t79346 = true := by
  decide +kernel
def t79345 : CertTree := (.conflictDup 1 3 9 11)
theorem t79345_ok : checkTreeNode 12 85 11 [1,2,10,9,4,0,6,0,8,7,5] [] [] t79345 = true := by
  decide +kernel
def t79344 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79344_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,6,0,8,7,5] [10] [] t79344 = true := by
  decide +kernel
def t79343 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t79343_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,6,8,10,7,5] [] [] t79343 = true := by
  decide +kernel
def t79342 : CertTree := (.conflictDup 3 5 6 8)
theorem t79342_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,6,8,0,7,5] [] [] t79342 = true := by
  decide +kernel
def t79341 : CertTree := (.conflictDup 1 3 9 11)
theorem t79341_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,6,8,0,7,5] [] [] t79341 = true := by
  decide +kernel
def t79340 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79340_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,6,8,0,7,5] [10] [] t79340 = true := by
  decide +kernel
def t79339 : CertTree := (.advance 0 3 t117802)
theorem t79339_ok : checkTreeNode 12 85 11 [1,2,8,0,4,0,6,0,9,7,5] [] [] t79339 = true := by
  dsimp only [t79339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117802_ok]
  decide +kernel
def t79338 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t79338_ok : checkTreeNode 12 85 11 [1,2,9,0,4,0,6,10,7,8,5] [] [] t79338 = true := by
  decide +kernel
def t79337 : CertTree := (.conflictDup 4 7 8 11)
theorem t79337_ok : checkTreeNode 12 85 11 [1,2,9,0,4,10,6,0,7,8,5] [] [] t79337 = true := by
  decide +kernel
def t79336 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t79336_ok : checkTreeNode 12 85 11 [1,2,9,10,4,0,6,0,7,8,5] [] [] t79336 = true := by
  decide +kernel
def t79335 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t79335_ok : checkTreeNode 12 85 11 [1,2,9,0,4,0,6,0,7,8,5] [10] [] t79335 = true := by
  decide +kernel
def t79334 : CertTree := (.advance 0 3 t117801)
theorem t79334_ok : checkTreeNode 12 85 11 [1,2,8,0,4,0,6,0,7,9,5] [] [] t79334 = true := by
  dsimp only [t79334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117801_ok]
  decide +kernel
def t79333 : CertTree := (.branch false t117797 [(2,t117798),(3,t117799),(6,t117800)])
theorem t79333_ok : checkTreeNode 12 85 11 [1,2,0,0,4,6,0,9,8,7,5] [] [] t79333 = true := by
  dsimp only [t79333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117797_ok,t117798_ok,t117799_ok,t117800_ok]
  decide +kernel
def t79332 : CertTree := (.branch false t117793 [(2,t117794),(6,t117795),(7,t117796)])
theorem t79332_ok : checkTreeNode 12 85 11 [1,2,0,9,4,6,0,0,8,7,5] [] [] t79332 = true := by
  dsimp only [t79332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117793_ok,t117794_ok,t117795_ok,t117796_ok]
  decide +kernel
def t79331 : CertTree := (.branch false t117789 [(2,t117790),(3,t117791),(6,t117792)])
theorem t79331_ok : checkTreeNode 12 85 11 [1,2,0,0,4,6,0,8,9,7,5] [] [] t79331 = true := by
  dsimp only [t79331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117789_ok,t117790_ok,t117791_ok,t117792_ok]
  decide +kernel
def t79330 : CertTree := (.branch false t117785 [(2,t117786),(3,t117787),(8,t117788)])
theorem t79330_ok : checkTreeNode 12 85 11 [1,2,0,0,4,6,9,8,0,7,5] [] [] t79330 = true := by
  dsimp only [t79330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117785_ok,t117786_ok,t117787_ok,t117788_ok]
  decide +kernel
def t79329 : CertTree := (.branch false t117781 [(2,t117782),(3,t117783),(6,t117784)])
theorem t79329_ok : checkTreeNode 12 85 11 [1,2,0,0,4,6,0,9,7,8,5] [] [] t79329 = true := by
  dsimp only [t79329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117781_ok,t117782_ok,t117783_ok,t117784_ok]
  decide +kernel
def t79328 : CertTree := (.branch false t117777 [(2,t117778),(3,t117779),(6,t117780)])
theorem t79328_ok : checkTreeNode 12 85 11 [1,2,0,0,4,6,0,8,7,9,5] [] [] t79328 = true := by
  dsimp only [t79328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117777_ok,t117778_ok,t117779_ok,t117780_ok]
  decide +kernel
def t79327 : CertTree := (.branch false t117773 [(2,t117774),(3,t117775),(6,t117776)])
theorem t79327_ok : checkTreeNode 12 85 11 [1,2,0,0,4,6,0,7,9,8,5] [] [] t79327 = true := by
  dsimp only [t79327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117773_ok,t117774_ok,t117775_ok,t117776_ok]
  decide +kernel
def t79326 : CertTree := (.branch false t117769 [(2,t117770),(3,t117771),(6,t117772)])
theorem t79326_ok : checkTreeNode 12 85 11 [1,2,0,0,4,6,0,7,8,9,5] [] [] t79326 = true := by
  dsimp only [t79326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117769_ok,t117770_ok,t117771_ok,t117772_ok]
  decide +kernel
def t43450 : CertTree := (.conflictDup 6 8 8 10)
theorem t43450_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,6,9,8,7,5] [] [] t43450 = true := by
  decide +kernel
def t43449 : CertTree := (.conflictDup 5 7 8 10)
theorem t43449_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,6,0,8,7,5] [] [] t43449 = true := by
  decide +kernel
def t43448 : CertTree := (.branch false t79344 [(2,t79345),(5,t79346),(7,t79347)])
theorem t43448_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,6,0,8,7,5] [] [] t43448 = true := by
  dsimp only [t43448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79344_ok,t79345_ok,t79346_ok,t79347_ok]
  decide +kernel
def t43447 : CertTree := (.conflictDup 0 3 9 11)
theorem t43447_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,6,0,8,7,5] [] [] t43447 = true := by
  decide +kernel
def t43446 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43446_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,6,0,8,7,5] [9] [] t43446 = true := by
  decide +kernel
def t43445 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t43445_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,6,8,9,7,5] [] [] t43445 = true := by
  decide +kernel
def t43444 : CertTree := (.branch false t79340 [(2,t79341),(3,t79342),(8,t79343)])
theorem t43444_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,6,8,0,7,5] [] [] t43444 = true := by
  dsimp only [t43444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79340_ok,t79341_ok,t79342_ok,t79343_ok]
  decide +kernel
def t43443 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43443_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,6,8,0,7,5] [] [] t43443 = true := by
  decide +kernel
def t43442 : CertTree := (.conflictDup 0 3 9 11)
theorem t43442_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,6,8,0,7,5] [] [] t43442 = true := by
  decide +kernel
def t43441 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43441_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,6,8,0,7,5] [9] [] t43441 = true := by
  decide +kernel
def t43440 : CertTree := (.advance 1 3 t79339)
theorem t43440_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,6,0,9,7,5] [] [] t43440 = true := by
  dsimp only [t43440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79339_ok]
  decide +kernel
def t43439 : CertTree := (.dual 10003 [(1053,p 0x5cb4a0524e44831468a41852082902),(526,p 0x4a523c63142108),(1053,p 0x94a4318c)] [])
theorem t43439_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,6,9,0,7,5] [] [] t43439 = true := by
  decide +kernel
def t43438 : CertTree := (.dual 9999 [(833,p 0x5d7210710830841468c41852082902),(417,p 0x172108162906),(3750,p 0x264210)] [])
theorem t43438_ok : checkTreeNode 12 85 10 [1,2,8,0,4,9,6,0,0,7,5] [] [] t43438 = true := by
  decide +kernel
def t43437 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t43437_ok : checkTreeNode 12 85 10 [1,2,8,9,4,0,6,0,0,7,5] [] [] t43437 = true := by
  decide +kernel
def t43436 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t43436_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,6,0,0,7,5] [9] [] t43436 = true := by
  decide +kernel
def t43435 : CertTree := (.conflictDup 6 8 8 10)
theorem t43435_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,6,9,7,8,5] [] [] t43435 = true := by
  decide +kernel
def t43434 : CertTree := (.conflictDup 4 6 9 11)
theorem t43434_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,6,0,7,8,5] [] [] t43434 = true := by
  decide +kernel
def t43433 : CertTree := (.conflictDup 3 5 9 11)
theorem t43433_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,6,0,7,8,5] [] [] t43433 = true := by
  decide +kernel
def t43432 : CertTree := (.branch false t79335 [(3,t79336),(5,t79337),(7,t79338)])
theorem t43432_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,6,0,7,8,5] [] [] t43432 = true := by
  dsimp only [t43432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79335_ok,t79336_ok,t79337_ok,t79338_ok]
  decide +kernel
def t43431 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43431_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,6,0,7,8,5] [9] [] t43431 = true := by
  decide +kernel
def t43430 : CertTree := (.conflictDup 5 7 9 11)
theorem t43430_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,6,0,7,9,5] [] [] t43430 = true := by
  decide +kernel
def t43429 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43429_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,6,9,7,0,5] [] [] t43429 = true := by
  decide +kernel
def t43428 : CertTree := (.dual 20 [(1,p 0x5cb524b9683894184a0a34618828c2),(1,p 0x5cb524b928388418420a2c518828c2),(6,p 0x5294)] [])
theorem t43428_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,6,0,7,0,5] [] [] t43428 = true := by
  decide +kernel
def t43427 : CertTree := (.conflictDup 0 3 4 6)
theorem t43427_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,6,0,7,0,5] [] [] t43427 = true := by
  decide +kernel
def t43426 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t43426_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,6,0,7,0,5] [9] [] t43426 = true := by
  decide +kernel
def t43425 : CertTree := (.advance 1 3 t79334)
theorem t43425_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,6,0,7,9,5] [] [] t43425 = true := by
  dsimp only [t43425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79334_ok]
  decide +kernel
def t43424 : CertTree := (.dual 20 [(2,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0x2e5a923c63142908)] [])
theorem t43424_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,6,9,7,0,5] [] [] t43424 = true := by
  decide +kernel
def t43423 : CertTree := (.dual 9999 [(357,p 0xb96a4972d0712830941478e41872083902),(1429,p 0x2e52924c841c2908),(1428,p 0x16a5084202108)] [])
theorem t43423_ok : checkTreeNode 12 85 10 [1,2,8,0,4,9,6,0,7,0,5] [] [] t43423 = true := by
  decide +kernel
def t43422 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t43422_ok : checkTreeNode 12 85 10 [1,2,8,9,4,0,6,0,7,0,5] [] [] t43422 = true := by
  decide +kernel
def t43421 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t43421_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,6,0,7,0,5] [9] [] t43421 = true := by
  decide +kernel
def t43420 : CertTree := (.advance 4 6 t79333)
theorem t43420_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,9,8,7,5] [] [] t43420 = true := by
  dsimp only [t43420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79333_ok]
  decide +kernel
def t43419 : CertTree := (.conflictDup 5 7 8 10)
theorem t43419_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,9,0,8,7,5] [] [] t43419 = true := by
  decide +kernel
def t43418 : CertTree := (.advance 4 6 t79332)
theorem t43418_ok : checkTreeNode 12 85 10 [1,2,0,9,4,6,0,0,8,7,5] [] [] t43418 = true := by
  dsimp only [t43418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79332_ok]
  decide +kernel
def t43417 : CertTree := (.conflictDup 0 3 9 11)
theorem t43417_ok : checkTreeNode 12 85 10 [1,2,9,0,4,6,0,0,8,7,5] [] [] t43417 = true := by
  decide +kernel
def t43416 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43416_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,0,8,7,5] [9] [] t43416 = true := by
  decide +kernel
def t43415 : CertTree := (.advance 4 6 t79331)
theorem t43415_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,8,9,7,5] [] [] t43415 = true := by
  dsimp only [t43415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79331_ok]
  decide +kernel
def t43414 : CertTree := (.advance 4 6 t79330)
theorem t43414_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,9,8,0,7,5] [] [] t43414 = true := by
  dsimp only [t43414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79330_ok]
  decide +kernel
def t43413 : CertTree := (.dual 10000 [(556,p 0x5cb4a0b94730939441c834618830c2),(277,p 0x5cb4a0990730839439c834618830c2),(1389,p 0x4a52)] [])
theorem t43413_ok : checkTreeNode 12 85 10 [1,2,0,9,4,6,0,8,0,7,5] [] [] t43413 = true := by
  decide +kernel
def t43412 : CertTree := (.conflictDup 0 3 9 11)
theorem t43412_ok : checkTreeNode 12 85 10 [1,2,9,0,4,6,0,8,0,7,5] [] [] t43412 = true := by
  decide +kernel
def t43411 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43411_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,8,0,7,5] [9] [] t43411 = true := by
  decide +kernel
def t43410 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t43410_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,8,0,9,7,5] [] [] t43410 = true := by
  decide +kernel
def t43409 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43409_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,8,9,0,7,5] [] [] t43409 = true := by
  decide +kernel
def t43408 : CertTree := (.dual 9998 [(833,p 0x2eb928389418420a34618830c2),(2500,p 0x264210),(834,p 0x4a52)] [])
theorem t43408_ok : checkTreeNode 12 85 10 [1,2,0,9,4,6,8,0,0,7,5] [] [] t43408 = true := by
  decide +kernel
def t43407 : CertTree := (.conflictDup 0 3 9 11)
theorem t43407_ok : checkTreeNode 12 85 10 [1,2,9,0,4,6,8,0,0,7,5] [] [] t43407 = true := by
  decide +kernel
def t43406 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t43406_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,8,0,0,7,5] [9] [] t43406 = true := by
  decide +kernel
def t43405 : CertTree := (.advance 4 6 t79329)
theorem t43405_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,9,7,8,5] [] [] t43405 = true := by
  dsimp only [t43405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79329_ok]
  decide +kernel
def t43404 : CertTree := (.conflictDup 5 7 8 10)
theorem t43404_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,9,0,7,8,5] [] [] t43404 = true := by
  decide +kernel
def t43403 : CertTree := (.conflictDup 3 5 9 11)
theorem t43403_ok : checkTreeNode 12 85 10 [1,2,0,9,4,6,0,0,7,8,5] [] [] t43403 = true := by
  decide +kernel
def t43402 : CertTree := (.dual 9999 [(833,p 0x2e890730839468c41852082902),(417,p 0x89e39cc1ce5162906),(3750,p 0x2239ce)] [])
theorem t43402_ok : checkTreeNode 12 85 10 [1,2,9,0,4,6,0,0,7,8,5] [] [] t43402 = true := by
  decide +kernel
def t43401 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43401_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,0,7,8,5] [9] [] t43401 = true := by
  decide +kernel
def t43400 : CertTree := (.advance 4 6 t79328)
theorem t43400_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,8,7,9,5] [] [] t43400 = true := by
  dsimp only [t43400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79328_ok]
  decide +kernel
def t43399 : CertTree := (.conflictDup 5 7 7 9)
theorem t43399_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,9,8,7,0,5] [] [] t43399 = true := by
  decide +kernel
def t43398 : CertTree := (.dual 9999 [(521,p 0xb96a48b520b96730939441c834618830c2),(312,p 0xb96a48b520890730839439c834618830c2),(1355,p 0x5294)] [])
theorem t43398_ok : checkTreeNode 12 85 10 [1,2,0,9,4,6,0,8,7,0,5] [] [] t43398 = true := by
  decide +kernel
def t43397 : CertTree := (.dual 10003 [(185,p 0xb96a48b520b96730939478c41862083102),(556,p 0xb96a48b520a94730939478c41862083102),(370,p 0x2e52923c73982108),(2593,p 0x5294)] [])
theorem t43397_ok : checkTreeNode 12 85 10 [1,2,9,0,4,6,0,8,7,0,5] [] [] t43397 = true := by
  decide +kernel
def t43396 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43396_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,8,7,0,5] [9] [] t43396 = true := by
  decide +kernel
def t43395 : CertTree := (.advance 4 6 t79327)
theorem t43395_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,7,9,8,5] [] [] t43395 = true := by
  dsimp only [t43395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79327_ok]
  decide +kernel
def t43394 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43394_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,9,7,0,8,5] [] [] t43394 = true := by
  decide +kernel
def t43393 : CertTree := (.conflictDup 3 5 9 11)
theorem t43393_ok : checkTreeNode 12 85 10 [1,2,0,9,4,6,0,7,0,8,5] [] [] t43393 = true := by
  decide +kernel
def t43392 : CertTree := (.dual 9999 [(833,p 0x5cb4a0890730839468c41852082902),(417,p 0x2d291e39cc1ce5162906),(3750,p 0x94a439ce)] [])
theorem t43392_ok : checkTreeNode 12 85 10 [1,2,9,0,4,6,0,7,0,8,5] [] [] t43392 = true := by
  decide +kernel
def t43391 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43391_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,7,0,8,5] [9] [] t43391 = true := by
  decide +kernel
def t43390 : CertTree := (.advance 4 6 t79326)
theorem t43390_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,7,8,9,5] [] [] t43390 = true := by
  dsimp only [t43390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79326_ok]
  decide +kernel
def t43389 : CertTree := (.conflictDup 5 7 7 9)
theorem t43389_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,9,7,8,0,5] [] [] t43389 = true := by
  decide +kernel
def t43388 : CertTree := (.dual 9999 [(521,p 0xb96a48b520b96730939441c834618830c2),(312,p 0xb96a48b520890730839439c834618830c2),(1355,p 0x5294)] [])
theorem t43388_ok : checkTreeNode 12 85 10 [1,2,0,9,4,6,0,7,8,0,5] [] [] t43388 = true := by
  decide +kernel
def t43387 : CertTree := (.dual 10003 [(185,p 0xb96a48b520b96730939478c41862083102),(556,p 0xb96a48b520a94730939478c41862083102),(370,p 0x2e52923c73982108),(2593,p 0x5294)] [])
theorem t43387_ok : checkTreeNode 12 85 10 [1,2,9,0,4,6,0,7,8,0,5] [] [] t43387 = true := by
  decide +kernel
def t43386 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43386_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,7,8,0,5] [9] [] t43386 = true := by
  decide +kernel
def t21878 : CertTree := (.branch false t43446 [(2,t43447),(3,t43448),(5,t43449),(7,t43450)])
theorem t21878_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,0,8,7,5] [] [] t21878 = true := by
  dsimp only [t21878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43446_ok,t43447_ok,t43448_ok,t43449_ok,t43450_ok]
  decide +kernel
def t21877 : CertTree := (.branch false t43441 [(2,t43442),(3,t43443),(5,t43444),(8,t43445)])
theorem t21877_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,8,0,7,5] [] [] t21877 = true := by
  dsimp only [t21877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43441_ok,t43442_ok,t43443_ok,t43444_ok,t43445_ok]
  decide +kernel
def t21876 : CertTree := (.conflictDup 4 6 9 11)
theorem t21876_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,6,0,0,7,5] [] [] t21876 = true := by
  decide +kernel
def t21875 : CertTree := (.conflictDup 3 5 9 11)
theorem t21875_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,6,0,0,7,5] [] [] t21875 = true := by
  decide +kernel
def t21874 : CertTree := (.branch false t43436 [(3,t43437),(5,t43438),(7,t43439),(8,t43440)])
theorem t21874_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,6,0,0,7,5] [] [] t21874 = true := by
  dsimp only [t21874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43436_ok,t43437_ok,t43438_ok,t43439_ok,t43440_ok]
  decide +kernel
def t21873 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t21873_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,0,0,7,5] [8] [] t21873 = true := by
  decide +kernel
def t21872 : CertTree := (.branch false t43431 [(2,t43432),(3,t43433),(5,t43434),(7,t43435)])
theorem t21872_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,0,7,8,5] [] [] t21872 = true := by
  dsimp only [t21872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43431_ok,t43432_ok,t43433_ok,t43434_ok,t43435_ok]
  decide +kernel
def t21871 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t21871_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,8,7,0,5] [] [] t21871 = true := by
  decide +kernel
def t21870 : CertTree := (.branch false t43426 [(2,t43427),(3,t43428),(7,t43429),(9,t43430)])
theorem t21870_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,6,0,7,0,5] [] [] t21870 = true := by
  dsimp only [t21870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43426_ok,t43427_ok,t43428_ok,t43429_ok,t43430_ok]
  decide +kernel
def t21869 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t21869_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,6,0,7,0,5] [] [] t21869 = true := by
  decide +kernel
def t21868 : CertTree := (.branch false t43421 [(3,t43422),(5,t43423),(7,t43424),(9,t43425)])
theorem t21868_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,6,0,7,0,5] [] [] t21868 = true := by
  dsimp only [t21868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43421_ok,t43422_ok,t43423_ok,t43424_ok,t43425_ok]
  decide +kernel
def t21867 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21867_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,0,7,0,5] [8] [] t21867 = true := by
  decide +kernel
def t21866 : CertTree := (.conflictDup 6 8 9 11)
theorem t21866_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,7,0,8,5] [] [] t21866 = true := by
  decide +kernel
def t21865 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t21865_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,7,8,0,5] [] [] t21865 = true := by
  decide +kernel
def t21864 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t21864_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,6,7,0,0,5] [] [] t21864 = true := by
  decide +kernel
def t21863 : CertTree := (.dual 42 [(3,p 0x175cb4a05a4e4c9314398834518828c2),(1,p 0x175cb4a0524e44831431882c518828c2),(1,p 0x1725291a318a1c318818c2)] [])
theorem t21863_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,6,7,0,0,5] [] [] t21863 = true := by
  decide +kernel
def t21862 : CertTree := (.dual 9999 [(435,p 0x175cb4a05a4e4c831478c41852082902),(543,p 0x175cb4a05a4e44831468a41852082902),(326,p 0x2e4a523463142108),(435,p 0x1725291a318a),(326,p 0xb528318c)] [])
theorem t21862_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,6,7,0,0,5] [] [] t21862 = true := by
  decide +kernel
def t21861 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t21861_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,6,7,0,0,5] [8] [] t21861 = true := by
  decide +kernel
def t21860 : CertTree := (.branch false t43416 [(2,t43417),(3,t43418),(6,t43419),(7,t43420)])
theorem t21860_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,0,8,7,5] [] [] t21860 = true := by
  dsimp only [t21860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43416_ok,t43417_ok,t43418_ok,t43419_ok,t43420_ok]
  decide +kernel
def t21859 : CertTree := (.branch false t43411 [(2,t43412),(3,t43413),(6,t43414),(8,t43415)])
theorem t21859_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,8,0,7,5] [] [] t21859 = true := by
  dsimp only [t21859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43411_ok,t43412_ok,t43413_ok,t43414_ok,t43415_ok]
  decide +kernel
def t21858 : CertTree := (.branch false t43406 [(2,t43407),(3,t43408),(7,t43409),(8,t43410)])
theorem t21858_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,8,0,0,7,5] [] [] t21858 = true := by
  dsimp only [t21858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43406_ok,t43407_ok,t43408_ok,t43409_ok,t43410_ok]
  decide +kernel
def t21857 : CertTree := (.conflictDup 3 5 9 11)
theorem t21857_ok : checkTreeNode 12 85 9 [1,2,0,8,4,6,0,0,0,7,5] [] [] t21857 = true := by
  decide +kernel
def t21856 : CertTree := (.conflictDup 1 3 4 6)
theorem t21856_ok : checkTreeNode 12 85 9 [1,2,8,0,4,6,0,0,0,7,5] [] [] t21856 = true := by
  decide +kernel
def t21855 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t21855_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,0,0,7,5] [8] [] t21855 = true := by
  decide +kernel
def t21854 : CertTree := (.branch false t43401 [(2,t43402),(3,t43403),(6,t43404),(7,t43405)])
theorem t21854_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,0,7,8,5] [] [] t21854 = true := by
  dsimp only [t21854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43401_ok,t43402_ok,t43403_ok,t43404_ok,t43405_ok]
  decide +kernel
def t21853 : CertTree := (.branch false t43396 [(2,t43397),(3,t43398),(6,t43399),(9,t43400)])
theorem t21853_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,8,7,0,5] [] [] t21853 = true := by
  dsimp only [t21853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43396_ok,t43397_ok,t43398_ok,t43399_ok,t43400_ok]
  decide +kernel
def t21852 : CertTree := (.dual 10002 [(192,p 0x172d492e5a0e29061282913c618830c2),(193,p 0x172d492e520e250612828f34618830c2),(1153,p 0x5cb524990838d1c318818c2),(577,p 0x5cb524990838b1c318818c2)] [])
theorem t21852_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,8,0,7,0,5] [] [] t21852 = true := by
  decide +kernel
def t21851 : CertTree := (.dual 21 [(1,p 0x172d492eb94730939441c834618830c2),(1,p 0x172d492e990730739439c82c518828c2)] [])
theorem t21851_ok : checkTreeNode 12 85 9 [1,2,0,8,4,6,0,0,7,0,5] [] [] t21851 = true := by
  decide +kernel
def t21850 : CertTree := (.conflictDup 1 3 4 6)
theorem t21850_ok : checkTreeNode 12 85 9 [1,2,8,0,4,6,0,0,7,0,5] [] [] t21850 = true := by
  decide +kernel
def t21849 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t21849_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,0,7,0,5] [8] [] t21849 = true := by
  decide +kernel
def t21848 : CertTree := (.branch false t43391 [(2,t43392),(3,t43393),(6,t43394),(8,t43395)])
theorem t21848_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,7,0,8,5] [] [] t21848 = true := by
  dsimp only [t21848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43391_ok,t43392_ok,t43393_ok,t43394_ok,t43395_ok]
  decide +kernel
def t21847 : CertTree := (.branch false t43386 [(2,t43387),(3,t43388),(6,t43389),(9,t43390)])
theorem t21847_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,7,8,0,5] [] [] t21847 = true := by
  dsimp only [t21847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43386_ok,t43387_ok,t43388_ok,t43389_ok,t43390_ok]
  decide +kernel
def t21846 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t21846_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,8,7,0,0,5] [] [] t21846 = true := by
  decide +kernel
def t21845 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t21845_ok : checkTreeNode 12 85 9 [1,2,0,8,4,6,0,7,0,0,5] [] [] t21845 = true := by
  decide +kernel
def t21844 : CertTree := (.conflictDup 1 3 4 6)
theorem t21844_ok : checkTreeNode 12 85 9 [1,2,8,0,4,6,0,7,0,0,5] [] [] t21844 = true := by
  decide +kernel
def t21843 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t21843_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,7,0,0,5] [8] [] t21843 = true := by
  decide +kernel
def t10580 : CertTree := (.branch false t21873 [(2,t21874),(3,t21875),(5,t21876),(7,t21877),(8,t21878)])
theorem t10580_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,6,0,0,7,5] [] [] t10580 = true := by
  dsimp only [t10580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21873_ok,t21874_ok,t21875_ok,t21876_ok,t21877_ok,t21878_ok]
  decide +kernel
def t10579 : CertTree := (.branch false t21867 [(2,t21868),(3,t21869),(5,t21870),(7,t21871),(9,t21872)])
theorem t10579_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,6,0,7,0,5] [] [] t10579 = true := by
  dsimp only [t10579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21867_ok,t21868_ok,t21869_ok,t21870_ok,t21871_ok,t21872_ok]
  decide +kernel
def t10578 : CertTree := (.branch false t21861 [(2,t21862),(3,t21863),(5,t21864),(8,t21865),(9,t21866)])
theorem t10578_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,6,7,0,0,5] [] [] t10578 = true := by
  dsimp only [t10578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21861_ok,t21862_ok,t21863_ok,t21864_ok,t21865_ok,t21866_ok]
  decide +kernel
def t10577 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10577_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,6,0,0,0,5] [] [] t10577 = true := by
  decide +kernel
def t10576 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5494a4318c)] [])
theorem t10576_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,6,0,0,0,5] [] [] t10576 = true := by
  decide +kernel
def t10575 : CertTree := (.dual 9 [(1,p 0x2ebaa4a0e44831468a41852082902),(1,p 0x174c8420318c),(1,p 0x154c8420318c),(1,p 0x2a4a52)] [])
theorem t10575_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,6,0,0,0,5] [] [] t10575 = true := by
  decide +kernel
def t10574 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t10574_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,6,0,0,0,5] [7] [] t10574 = true := by
  decide +kernel
def t10573 : CertTree := (.branch false t21855 [(2,t21856),(3,t21857),(6,t21858),(7,t21859),(8,t21860)])
theorem t10573_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,0,0,0,7,5] [] [] t10573 = true := by
  dsimp only [t10573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21855_ok,t21856_ok,t21857_ok,t21858_ok,t21859_ok,t21860_ok]
  decide +kernel
def t10572 : CertTree := (.branch false t21849 [(2,t21850),(3,t21851),(6,t21852),(7,t21853),(9,t21854)])
theorem t10572_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,0,0,7,0,5] [] [] t10572 = true := by
  dsimp only [t10572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21849_ok,t21850_ok,t21851_ok,t21852_ok,t21853_ok,t21854_ok]
  decide +kernel
def t10571 : CertTree := (.branch false t21843 [(2,t21844),(3,t21845),(6,t21846),(8,t21847),(9,t21848)])
theorem t10571_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,0,7,0,0,5] [] [] t10571 = true := by
  dsimp only [t10571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21843_ok,t21844_ok,t21845_ok,t21846_ok,t21847_ok,t21848_ok]
  decide +kernel
def t10570 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10570_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,7,0,0,0,5] [] [] t10570 = true := by
  decide +kernel
def t10569 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0xaa64210),(1666,p 0x2a4a52)] [])
theorem t10569_ok : checkTreeNode 12 85 8 [1,2,0,7,4,6,0,0,0,0,5] [] [] t10569 = true := by
  decide +kernel
def t10568 : CertTree := (.conflictDup 0 3 4 6)
theorem t10568_ok : checkTreeNode 12 85 8 [1,2,7,0,4,6,0,0,0,0,5] [] [] t10568 = true := by
  decide +kernel
def t10567 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t10567_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,0,0,0,0,5] [7] [] t10567 = true := by
  decide +kernel
def t4320 : CertTree := (.branch false t10574 [(2,t10575),(3,t10576),(5,t10577),(7,t10578),(8,t10579),(9,t10580)])
theorem t4320_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,6,0,0,0,5] [] [] t4320 = true := by
  dsimp only [t4320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10574_ok,t10575_ok,t10576_ok,t10577_ok,t10578_ok,t10579_ok,t10580_ok]
  decide +kernel
def t4319 : CertTree := (.branch false t10567 [(2,t10568),(3,t10569),(6,t10570),(7,t10571),(8,t10572),(9,t10573)])
theorem t4319_ok : checkTreeNode 12 85 7 [1,2,0,0,4,6,0,0,0,0,5] [] [] t4319 = true := by
  dsimp only [t4319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10567_ok,t10568_ok,t10569_ok,t10570_ok,t10571_ok,t10572_ok,t10573_ok]
  decide +kernel
end Pure12L85
