import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209293 : CertTree := (.conflictDup 5 7 7 10)
theorem t209293_ok : checkTreeNode 12 85 16 [1,9,4,0,3,8,15,6,12,5,2] [] [] t209293 = true := by
  decide +kernel
def t209292 : CertTree := (.conflictDup 2 4 8 11)
theorem t209292_ok : checkTreeNode 12 85 16 [1,9,4,15,3,8,0,6,12,5,2] [] [] t209292 = true := by
  decide +kernel
def t209291 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209291_ok : checkTreeNode 12 85 16 [1,9,4,0,3,8,0,6,12,5,2] [15] [] t209291 = true := by
  decide +kernel
def t209290 : CertTree := (.conflictDup 5 7 8 10)
theorem t209290_ok : checkTreeNode 12 85 16 [1,9,4,0,3,8,12,6,15,5,2] [] [] t209290 = true := by
  decide +kernel
def t209289 : CertTree := (.conflictDup 3 5 6 8)
theorem t209289_ok : checkTreeNode 12 85 16 [1,9,4,15,3,8,12,6,0,5,2] [] [] t209289 = true := by
  decide +kernel
def t209288 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209288_ok : checkTreeNode 12 85 16 [1,9,4,0,3,8,12,6,0,5,2] [15] [] t209288 = true := by
  decide +kernel
def t209287 : CertTree := (.conflictDup 5 7 7 9)
theorem t209287_ok : checkTreeNode 12 85 16 [1,8,4,0,3,11,10,6,15,5,2] [] [] t209287 = true := by
  decide +kernel
def t209286 : CertTree := (.conflictDup 1 4 5 8)
theorem t209286_ok : checkTreeNode 12 85 16 [1,8,4,15,3,11,10,6,0,5,2] [] [] t209286 = true := by
  decide +kernel
def t209285 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209285_ok : checkTreeNode 12 85 16 [1,8,4,0,3,11,10,6,0,5,2] [15] [] t209285 = true := by
  decide +kernel
def t209284 : CertTree := (.conflictDup 4 7 8 10)
theorem t209284_ok : checkTreeNode 12 85 16 [1,8,4,0,3,11,6,10,15,5,2] [] [] t209284 = true := by
  decide +kernel
def t209283 : CertTree := (.conflictDup 1 4 5 8)
theorem t209283_ok : checkTreeNode 12 85 16 [1,8,4,15,3,11,6,10,0,5,2] [] [] t209283 = true := by
  decide +kernel
def t209282 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209282_ok : checkTreeNode 12 85 16 [1,8,4,0,3,11,6,10,0,5,2] [15] [] t209282 = true := by
  decide +kernel
def t205250 : CertTree := (.branch false t209291 [(3,t209292),(6,t209293)])
theorem t205250_ok : checkTreeNode 12 85 15 [1,9,4,0,3,8,0,6,12,5,2] [] [] t205250 = true := by
  dsimp only [t205250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209291_ok,t209292_ok,t209293_ok]
  decide +kernel
def t205249 : CertTree := (.branch false t209288 [(3,t209289),(8,t209290)])
theorem t205249_ok : checkTreeNode 12 85 15 [1,9,4,0,3,8,12,6,0,5,2] [] [] t205249 = true := by
  dsimp only [t205249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209288_ok,t209289_ok,t209290_ok]
  decide +kernel
def t205248 : CertTree := (.branch false t209285 [(3,t209286),(8,t209287)])
theorem t205248_ok : checkTreeNode 12 85 15 [1,8,4,0,3,11,10,6,0,5,2] [] [] t205248 = true := by
  dsimp only [t205248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209285_ok,t209286_ok,t209287_ok]
  decide +kernel
def t205247 : CertTree := (.branch false t209282 [(3,t209283),(8,t209284)])
theorem t205247_ok : checkTreeNode 12 85 15 [1,8,4,0,3,11,6,10,0,5,2] [] [] t205247 = true := by
  dsimp only [t205247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209282_ok,t209283_ok,t209284_ok]
  decide +kernel
def t194577 : CertTree := (.advance 0 3 t205250)
theorem t194577_ok : checkTreeNode 12 85 14 [1,9,4,0,3,8,0,6,12,5,2] [] [] t194577 = true := by
  dsimp only [t194577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205250_ok]
  decide +kernel
def t194576 : CertTree := (.advance 0 3 t205249)
theorem t194576_ok : checkTreeNode 12 85 14 [1,9,4,0,3,8,12,6,0,5,2] [] [] t194576 = true := by
  dsimp only [t194576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205249_ok]
  decide +kernel
def t194575 : CertTree := (.advance 4 6 t205248)
theorem t194575_ok : checkTreeNode 12 85 14 [1,8,4,0,3,11,10,6,0,5,2] [] [] t194575 = true := by
  dsimp only [t194575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205248_ok]
  decide +kernel
def t194574 : CertTree := (.advance 4 6 t205247)
theorem t194574_ok : checkTreeNode 12 85 14 [1,8,4,0,3,11,6,10,0,5,2] [] [] t194574 = true := by
  dsimp only [t194574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205247_ok]
  decide +kernel
def t194573 : CertTree := (.conflictDup 5 7 8 11)
theorem t194573_ok : checkTreeNode 12 85 14 [1,10,4,0,3,6,13,8,12,5,2] [] [] t194573 = true := by
  decide +kernel
def t194572 : CertTree := (.conflictDup 2 4 8 10)
theorem t194572_ok : checkTreeNode 12 85 14 [1,10,4,13,3,6,0,8,12,5,2] [] [] t194572 = true := by
  decide +kernel
def t194571 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194571_ok : checkTreeNode 12 85 14 [1,10,4,0,3,6,0,8,12,5,2] [13] [] t194571 = true := by
  decide +kernel
def t194570 : CertTree := (.conflictDup 6 8 8 11)
theorem t194570_ok : checkTreeNode 12 85 14 [1,10,4,0,3,6,12,8,13,5,2] [] [] t194570 = true := by
  decide +kernel
def t194569 : CertTree := (.conflictDup 2 5 6 8)
theorem t194569_ok : checkTreeNode 12 85 14 [1,10,4,13,3,6,12,8,0,5,2] [] [] t194569 = true := by
  decide +kernel
def t194568 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194568_ok : checkTreeNode 12 85 14 [1,10,4,0,3,6,12,8,0,5,2] [13] [] t194568 = true := by
  decide +kernel
def t194567 : CertTree := (.conflictDup 6 8 8 10)
theorem t194567_ok : checkTreeNode 12 85 14 [1,11,4,0,3,6,8,10,13,5,2] [] [] t194567 = true := by
  decide +kernel
def t194566 : CertTree := (.conflictDup 2 4 4 7)
theorem t194566_ok : checkTreeNode 12 85 14 [1,11,4,13,3,6,8,10,0,5,2] [] [] t194566 = true := by
  decide +kernel
def t194565 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194565_ok : checkTreeNode 12 85 14 [1,11,4,0,3,6,8,10,0,5,2] [13] [] t194565 = true := by
  decide +kernel
def t173057 : CertTree := (.advance 1 3 t194577)
theorem t173057_ok : checkTreeNode 12 85 13 [1,9,4,0,3,8,0,6,12,5,2] [] [] t173057 = true := by
  dsimp only [t173057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194577_ok]
  decide +kernel
def t173056 : CertTree := (.advance 1 3 t194576)
theorem t173056_ok : checkTreeNode 12 85 13 [1,9,4,0,3,8,12,6,0,5,2] [] [] t173056 = true := by
  dsimp only [t173056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194576_ok]
  decide +kernel
def t173055 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t173055_ok : checkTreeNode 12 85 13 [1,9,4,12,3,8,0,6,0,5,2] [] [] t173055 = true := by
  decide +kernel
def t173054 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173054_ok : checkTreeNode 12 85 13 [1,9,4,0,3,8,0,6,0,5,2] [12] [] t173054 = true := by
  decide +kernel
def t173053 : CertTree := (.advance 0 3 t194575)
theorem t173053_ok : checkTreeNode 12 85 13 [1,8,4,0,3,11,10,6,0,5,2] [] [] t173053 = true := by
  dsimp only [t173053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194575_ok]
  decide +kernel
def t173052 : CertTree := (.advance 0 3 t194574)
theorem t173052_ok : checkTreeNode 12 85 13 [1,8,4,0,3,11,6,10,0,5,2] [] [] t173052 = true := by
  dsimp only [t173052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194574_ok]
  decide +kernel
def t173051 : CertTree := (.branch false t194571 [(3,t194572),(6,t194573)])
theorem t173051_ok : checkTreeNode 12 85 13 [1,10,4,0,3,6,0,8,12,5,2] [] [] t173051 = true := by
  dsimp only [t173051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194571_ok,t194572_ok,t194573_ok]
  decide +kernel
def t173050 : CertTree := (.branch false t194568 [(3,t194569),(8,t194570)])
theorem t173050_ok : checkTreeNode 12 85 13 [1,10,4,0,3,6,12,8,0,5,2] [] [] t173050 = true := by
  dsimp only [t173050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194568_ok,t194569_ok,t194570_ok]
  decide +kernel
def t173049 : CertTree := (.conflictDup 0 3 3 5)
theorem t173049_ok : checkTreeNode 12 85 13 [1,10,4,12,3,6,0,8,0,5,2] [] [] t173049 = true := by
  decide +kernel
def t173048 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173048_ok : checkTreeNode 12 85 13 [1,10,4,0,3,6,0,8,0,5,2] [12] [] t173048 = true := by
  decide +kernel
def t173047 : CertTree := (.branch false t194565 [(3,t194566),(8,t194567)])
theorem t173047_ok : checkTreeNode 12 85 13 [1,11,4,0,3,6,8,10,0,5,2] [] [] t173047 = true := by
  dsimp only [t173047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194565_ok,t194566_ok,t194567_ok]
  decide +kernel
def t138837 : CertTree := (.branch false t173054 [(3,t173055),(6,t173056),(8,t173057)])
theorem t138837_ok : checkTreeNode 12 85 12 [1,9,4,0,3,8,0,6,0,5,2] [] [] t138837 = true := by
  dsimp only [t138837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173054_ok,t173055_ok,t173056_ok,t173057_ok]
  decide +kernel
def t138836 : CertTree := (.conflictDup 6 8 8 10)
theorem t138836_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,10,6,11,5,2] [] [] t138836 = true := by
  decide +kernel
def t138835 : CertTree := (.advance 1 3 t173053)
theorem t138835_ok : checkTreeNode 12 85 12 [1,8,4,0,3,11,10,6,0,5,2] [] [] t138835 = true := by
  dsimp only [t138835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173053_ok]
  decide +kernel
def t138834 : CertTree := (.dual 4 [(1,p 0x1725281e398a)] [])
theorem t138834_ok : checkTreeNode 12 85 12 [1,8,4,11,3,0,10,6,0,5,2] [] [] t138834 = true := by
  decide +kernel
def t138833 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138833_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,10,6,0,5,2] [11] [] t138833 = true := by
  decide +kernel
def t138832 : CertTree := (.conflictDup 6 8 8 11)
theorem t138832_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,6,11,10,5,2] [] [] t138832 = true := by
  decide +kernel
def t138831 : CertTree := (.conflictDup 5 7 8 11)
theorem t138831_ok : checkTreeNode 12 85 12 [1,8,4,0,3,11,6,0,10,5,2] [] [] t138831 = true := by
  decide +kernel
def t138830 : CertTree := (.conflictDup 2 4 8 10)
theorem t138830_ok : checkTreeNode 12 85 12 [1,8,4,11,3,0,6,0,10,5,2] [] [] t138830 = true := by
  decide +kernel
def t138829 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t138829_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,6,0,10,5,2] [11] [] t138829 = true := by
  decide +kernel
def t138828 : CertTree := (.conflictDup 6 8 8 10)
theorem t138828_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,6,10,11,5,2] [] [] t138828 = true := by
  decide +kernel
def t138827 : CertTree := (.advance 1 3 t173052)
theorem t138827_ok : checkTreeNode 12 85 12 [1,8,4,0,3,11,6,10,0,5,2] [] [] t138827 = true := by
  dsimp only [t138827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173052_ok]
  decide +kernel
def t138826 : CertTree := (.dual 4 [(1,p 0x1725281e398a)] [])
theorem t138826_ok : checkTreeNode 12 85 12 [1,8,4,11,3,0,6,10,0,5,2] [] [] t138826 = true := by
  decide +kernel
def t138825 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138825_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,6,10,0,5,2] [11] [] t138825 = true := by
  decide +kernel
def t138824 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t138824_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,11,10,8,5,2] [] [] t138824 = true := by
  decide +kernel
def t138823 : CertTree := (.conflictDup 2 4 8 11)
theorem t138823_ok : checkTreeNode 12 85 12 [1,0,4,11,3,6,0,10,8,5,2] [] [] t138823 = true := by
  decide +kernel
def t138822 : CertTree := (.conflictDup 1 3 8 11)
theorem t138822_ok : checkTreeNode 12 85 12 [1,11,4,0,3,6,0,10,8,5,2] [] [] t138822 = true := by
  decide +kernel
def t138821 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t138821_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,0,10,8,5,2] [11] [] t138821 = true := by
  decide +kernel
def t138820 : CertTree := (.conflictDup 4 7 7 9)
theorem t138820_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,10,11,8,5,2] [] [] t138820 = true := by
  decide +kernel
def t138819 : CertTree := (.conflictDup 2 4 8 11)
theorem t138819_ok : checkTreeNode 12 85 12 [1,0,4,11,3,6,10,0,8,5,2] [] [] t138819 = true := by
  decide +kernel
def t138818 : CertTree := (.conflictDup 1 3 8 11)
theorem t138818_ok : checkTreeNode 12 85 12 [1,11,4,0,3,6,10,0,8,5,2] [] [] t138818 = true := by
  decide +kernel
def t138817 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t138817_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,10,0,8,5,2] [11] [] t138817 = true := by
  decide +kernel
def t138816 : CertTree := (.conflictDup 5 7 8 11)
theorem t138816_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,11,8,10,5,2] [] [] t138816 = true := by
  decide +kernel
def t138815 : CertTree := (.conflictDup 2 4 8 10)
theorem t138815_ok : checkTreeNode 12 85 12 [1,0,4,11,3,6,0,8,10,5,2] [] [] t138815 = true := by
  decide +kernel
def t138814 : CertTree := (.conflictDup 1 3 8 10)
theorem t138814_ok : checkTreeNode 12 85 12 [1,11,4,0,3,6,0,8,10,5,2] [] [] t138814 = true := by
  decide +kernel
def t138813 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t138813_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,0,8,10,5,2] [11] [] t138813 = true := by
  decide +kernel
def t138812 : CertTree := (.conflictDup 6 8 8 11)
theorem t138812_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,10,8,11,5,2] [] [] t138812 = true := by
  decide +kernel
def t138811 : CertTree := (.conflictDup 2 5 6 8)
theorem t138811_ok : checkTreeNode 12 85 12 [1,0,4,11,3,6,10,8,0,5,2] [] [] t138811 = true := by
  decide +kernel
def t138810 : CertTree := (.conflictDup 0 3 5 7)
theorem t138810_ok : checkTreeNode 12 85 12 [1,11,4,0,3,6,10,8,0,5,2] [] [] t138810 = true := by
  decide +kernel
def t138809 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t138809_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,10,8,0,5,2] [11] [] t138809 = true := by
  decide +kernel
def t138808 : CertTree := (.branch false t173048 [(3,t173049),(6,t173050),(8,t173051)])
theorem t138808_ok : checkTreeNode 12 85 12 [1,10,4,0,3,6,0,8,0,5,2] [] [] t138808 = true := by
  dsimp only [t138808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173048_ok,t173049_ok,t173050_ok,t173051_ok]
  decide +kernel
def t138807 : CertTree := (.conflictDup 6 8 8 11)
theorem t138807_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,8,10,11,5,2] [] [] t138807 = true := by
  decide +kernel
def t138806 : CertTree := (.conflictDup 2 5 6 8)
theorem t138806_ok : checkTreeNode 12 85 12 [1,0,4,11,3,6,8,10,0,5,2] [] [] t138806 = true := by
  decide +kernel
def t138805 : CertTree := (.advance 0 2 t173047)
theorem t138805_ok : checkTreeNode 12 85 12 [1,11,4,0,3,6,8,10,0,5,2] [] [] t138805 = true := by
  dsimp only [t138805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173047_ok]
  decide +kernel
def t138804 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t138804_ok : checkTreeNode 12 85 12 [1,0,4,0,3,6,8,10,0,5,2] [11] [] t138804 = true := by
  decide +kernel
def t100084 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t100084_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,8,10,6,5,2] [] [] t100084 = true := by
  decide +kernel
def t100083 : CertTree := (.conflictDup 3 5 8 11)
theorem t100083_ok : checkTreeNode 12 85 11 [1,0,4,10,3,9,8,0,6,5,2] [] [] t100083 = true := by
  decide +kernel
def t100082 : CertTree := (.conflictDup 0 2 8 10)
theorem t100082_ok : checkTreeNode 12 85 11 [1,10,4,0,3,9,8,0,6,5,2] [] [] t100082 = true := by
  decide +kernel
def t100081 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100081_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,8,0,6,5,2] [10] [] t100081 = true := by
  decide +kernel
def t100080 : CertTree := (.conflictDup 5 7 8 11)
theorem t100080_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,8,6,10,5,2] [] [] t100080 = true := by
  decide +kernel
def t100079 : CertTree := (.conflictDup 2 4 6 8)
theorem t100079_ok : checkTreeNode 12 85 11 [1,0,4,10,3,9,8,6,0,5,2] [] [] t100079 = true := by
  decide +kernel
def t100078 : CertTree := (.conflictDup 1 3 6 8)
theorem t100078_ok : checkTreeNode 12 85 11 [1,10,4,0,3,9,8,6,0,5,2] [] [] t100078 = true := by
  decide +kernel
def t100077 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100077_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,8,6,0,5,2] [10] [] t100077 = true := by
  decide +kernel
def t100076 : CertTree := (.conflictDup 5 7 8 11)
theorem t100076_ok : checkTreeNode 12 85 11 [1,0,4,0,3,8,9,6,10,5,2] [] [] t100076 = true := by
  decide +kernel
def t100075 : CertTree := (.conflictDup 2 5 5 7)
theorem t100075_ok : checkTreeNode 12 85 11 [1,0,4,10,3,8,9,6,0,5,2] [] [] t100075 = true := by
  decide +kernel
def t100074 : CertTree := (.conflictDup 0 3 6 8)
theorem t100074_ok : checkTreeNode 12 85 11 [1,10,4,0,3,8,9,6,0,5,2] [] [] t100074 = true := by
  decide +kernel
def t100073 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100073_ok : checkTreeNode 12 85 11 [1,0,4,0,3,8,9,6,0,5,2] [10] [] t100073 = true := by
  decide +kernel
def t100072 : CertTree := (.advance 4 6 t138837)
theorem t100072_ok : checkTreeNode 12 85 11 [1,9,4,0,3,8,0,6,0,5,2] [] [] t100072 = true := by
  dsimp only [t100072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138837_ok]
  decide +kernel
def t100071 : CertTree := (.dual 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] [])
theorem t100071_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,0,6,10,5,2] [] [] t100071 = true := by
  decide +kernel
def t100070 : CertTree := (.branch false t138833 [(3,t138834),(5,t138835),(8,t138836)])
theorem t100070_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,10,6,0,5,2] [] [] t100070 = true := by
  dsimp only [t100070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138833_ok,t138834_ok,t138835_ok,t138836_ok]
  decide +kernel
def t100069 : CertTree := (.conflictDup 0 3 4 6)
theorem t100069_ok : checkTreeNode 12 85 11 [1,8,4,0,3,10,0,6,0,5,2] [] [] t100069 = true := by
  decide +kernel
def t100068 : CertTree := (.conflictDup 0 3 3 5)
theorem t100068_ok : checkTreeNode 12 85 11 [1,8,4,10,3,0,0,6,0,5,2] [] [] t100068 = true := by
  decide +kernel
def t100067 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t100067_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,0,6,0,5,2] [10] [] t100067 = true := by
  decide +kernel
def t100066 : CertTree := (.conflictDup 5 7 8 10)
theorem t100066_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,6,8,10,5,2] [] [] t100066 = true := by
  decide +kernel
def t100065 : CertTree := (.conflictDup 2 4 6 8)
theorem t100065_ok : checkTreeNode 12 85 11 [1,0,4,10,3,9,6,8,0,5,2] [] [] t100065 = true := by
  decide +kernel
def t100064 : CertTree := (.conflictDup 1 3 6 8)
theorem t100064_ok : checkTreeNode 12 85 11 [1,10,4,0,3,9,6,8,0,5,2] [] [] t100064 = true := by
  decide +kernel
def t100063 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100063_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,6,8,0,5,2] [10] [] t100063 = true := by
  decide +kernel
def t100062 : CertTree := (.conflictDup 4 7 8 11)
theorem t100062_ok : checkTreeNode 12 85 11 [1,0,4,0,3,8,6,9,10,5,2] [] [] t100062 = true := by
  decide +kernel
def t100061 : CertTree := (.conflictDup 2 4 5 7)
theorem t100061_ok : checkTreeNode 12 85 11 [1,0,4,10,3,8,6,9,0,5,2] [] [] t100061 = true := by
  decide +kernel
def t100060 : CertTree := (.conflictDup 0 3 6 8)
theorem t100060_ok : checkTreeNode 12 85 11 [1,10,4,0,3,8,6,9,0,5,2] [] [] t100060 = true := by
  decide +kernel
def t100059 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100059_ok : checkTreeNode 12 85 11 [1,0,4,0,3,8,6,9,0,5,2] [10] [] t100059 = true := by
  decide +kernel
def t100058 : CertTree := (.branch false t138829 [(3,t138830),(5,t138831),(7,t138832)])
theorem t100058_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,6,0,10,5,2] [] [] t100058 = true := by
  dsimp only [t100058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138829_ok,t138830_ok,t138831_ok,t138832_ok]
  decide +kernel
def t100057 : CertTree := (.branch false t138825 [(3,t138826),(5,t138827),(8,t138828)])
theorem t100057_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,6,10,0,5,2] [] [] t100057 = true := by
  dsimp only [t100057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138825_ok,t138826_ok,t138827_ok,t138828_ok]
  decide +kernel
def t100056 : CertTree := (.conflictDup 0 3 4 6)
theorem t100056_ok : checkTreeNode 12 85 11 [1,8,4,0,3,10,6,0,0,5,2] [] [] t100056 = true := by
  decide +kernel
def t100055 : CertTree := (.conflictDup 0 3 3 5)
theorem t100055_ok : checkTreeNode 12 85 11 [1,8,4,10,3,0,6,0,0,5,2] [] [] t100055 = true := by
  decide +kernel
def t100054 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100054_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,6,0,0,5,2] [10] [] t100054 = true := by
  decide +kernel
def t100053 : CertTree := (.branch false t138821 [(1,t138822),(3,t138823),(6,t138824)])
theorem t100053_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,0,10,8,5,2] [] [] t100053 = true := by
  dsimp only [t100053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138821_ok,t138822_ok,t138823_ok,t138824_ok]
  decide +kernel
def t100052 : CertTree := (.branch false t138817 [(1,t138818),(3,t138819),(7,t138820)])
theorem t100052_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,10,0,8,5,2] [] [] t100052 = true := by
  dsimp only [t100052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138817_ok,t138818_ok,t138819_ok,t138820_ok]
  decide +kernel
def t100051 : CertTree := (.conflictDup 3 5 8 10)
theorem t100051_ok : checkTreeNode 12 85 11 [1,0,4,10,3,6,0,0,8,5,2] [] [] t100051 = true := by
  decide +kernel
def t100050 : CertTree := (.conflictDup 0 3 8 11)
theorem t100050_ok : checkTreeNode 12 85 11 [1,10,4,0,3,6,0,0,8,5,2] [] [] t100050 = true := by
  decide +kernel
def t100049 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t100049_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,0,0,8,5,2] [10] [] t100049 = true := by
  decide +kernel
def t100048 : CertTree := (.branch false t138813 [(1,t138814),(3,t138815),(6,t138816)])
theorem t100048_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,0,8,10,5,2] [] [] t100048 = true := by
  dsimp only [t100048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138813_ok,t138814_ok,t138815_ok,t138816_ok]
  decide +kernel
def t100047 : CertTree := (.branch false t138809 [(1,t138810),(3,t138811),(8,t138812)])
theorem t100047_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,10,8,0,5,2] [] [] t100047 = true := by
  dsimp only [t100047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138809_ok,t138810_ok,t138811_ok,t138812_ok]
  decide +kernel
def t100046 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t100046_ok : checkTreeNode 12 85 11 [1,0,4,10,3,6,0,8,0,5,2] [] [] t100046 = true := by
  decide +kernel
def t100045 : CertTree := (.advance 0 2 t138808)
theorem t100045_ok : checkTreeNode 12 85 11 [1,10,4,0,3,6,0,8,0,5,2] [] [] t100045 = true := by
  dsimp only [t100045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138808_ok]
  decide +kernel
def t100044 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100044_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,0,8,0,5,2] [10] [] t100044 = true := by
  decide +kernel
def t100043 : CertTree := (.conflictDup 4 7 8 11)
theorem t100043_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,8,0,10,5,2] [] [] t100043 = true := by
  decide +kernel
def t100042 : CertTree := (.branch false t138804 [(1,t138805),(3,t138806),(8,t138807)])
theorem t100042_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,8,10,0,5,2] [] [] t100042 = true := by
  dsimp only [t100042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138804_ok,t138805_ok,t138806_ok,t138807_ok]
  decide +kernel
def t100041 : CertTree := (.conflictDup 2 4 5 7)
theorem t100041_ok : checkTreeNode 12 85 11 [1,0,4,10,3,6,8,0,0,5,2] [] [] t100041 = true := by
  decide +kernel
def t100040 : CertTree := (.conflictDup 1 3 5 7)
theorem t100040_ok : checkTreeNode 12 85 11 [1,10,4,0,3,6,8,0,0,5,2] [] [] t100040 = true := by
  decide +kernel
def t100039 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100039_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,8,0,0,5,2] [10] [] t100039 = true := by
  decide +kernel
def t62165 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62165_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,8,9,6,5,2] [] [] t62165 = true := by
  decide +kernel
def t62164 : CertTree := (.branch false t100081 [(1,t100082),(3,t100083),(7,t100084)])
theorem t62164_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,8,0,6,5,2] [] [] t62164 = true := by
  dsimp only [t62164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100081_ok,t100082_ok,t100083_ok,t100084_ok]
  decide +kernel
def t62163 : CertTree := (.conflictDup 2 4 8 11)
theorem t62163_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,8,0,6,5,2] [] [] t62163 = true := by
  decide +kernel
def t62162 : CertTree := (.conflictDup 1 3 8 11)
theorem t62162_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,8,0,6,5,2] [] [] t62162 = true := by
  decide +kernel
def t62161 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62161_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,8,0,6,5,2] [9] [] t62161 = true := by
  decide +kernel
def t62160 : CertTree := (.conflictDup 6 8 8 10)
theorem t62160_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,8,6,9,5,2] [] [] t62160 = true := by
  decide +kernel
def t62159 : CertTree := (.branch false t100077 [(1,t100078),(3,t100079),(8,t100080)])
theorem t62159_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,8,6,0,5,2] [] [] t62159 = true := by
  dsimp only [t62159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100077_ok,t100078_ok,t100079_ok,t100080_ok]
  decide +kernel
def t62158 : CertTree := (.dual 10001 [(278,p 0x5cb4a05a4e4c8314398818c3162882),(555,p 0x5cb4a04a4e447314318818c3162882),(556,p 0x172d2822398a18c4122082)] [])
theorem t62158_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,8,6,0,5,2] [] [] t62158 = true := by
  decide +kernel
def t62157 : CertTree := (.conflictDup 0 3 6 8)
theorem t62157_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,8,6,0,5,2] [] [] t62157 = true := by
  decide +kernel
def t62156 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62156_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,8,6,0,5,2] [9] [] t62156 = true := by
  decide +kernel
def t62155 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t62155_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,0,6,9,5,2] [] [] t62155 = true := by
  decide +kernel
def t62154 : CertTree := (.branch false t100073 [(1,t100074),(3,t100075),(8,t100076)])
theorem t62154_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,9,6,0,5,2] [] [] t62154 = true := by
  dsimp only [t62154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100073_ok,t100074_ok,t100075_ok,t100076_ok]
  decide +kernel
def t62153 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t62153_ok : checkTreeNode 12 85 10 [1,0,4,9,3,8,0,6,0,5,2] [] [] t62153 = true := by
  decide +kernel
def t62152 : CertTree := (.advance 0 2 t100072)
theorem t62152_ok : checkTreeNode 12 85 10 [1,9,4,0,3,8,0,6,0,5,2] [] [] t62152 = true := by
  dsimp only [t62152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100072_ok]
  decide +kernel
def t62151 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62151_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,0,6,0,5,2] [9] [] t62151 = true := by
  decide +kernel
def t62150 : CertTree := (.branch false t100067 [(3,t100068),(5,t100069),(6,t100070),(8,t100071)])
theorem t62150_ok : checkTreeNode 12 85 10 [1,8,4,0,3,0,0,6,0,5,2] [] [] t62150 = true := by
  dsimp only [t62150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100067_ok,t100068_ok,t100069_ok,t100070_ok,t100071_ok]
  decide +kernel
def t62149 : CertTree := (.conflictDup 6 8 8 11)
theorem t62149_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,6,9,8,5,2] [] [] t62149 = true := by
  decide +kernel
def t62148 : CertTree := (.conflictDup 5 7 8 11)
theorem t62148_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,6,0,8,5,2] [] [] t62148 = true := by
  decide +kernel
def t62147 : CertTree := (.conflictDup 2 4 8 10)
theorem t62147_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,6,0,8,5,2] [] [] t62147 = true := by
  decide +kernel
def t62146 : CertTree := (.conflictDup 1 3 8 10)
theorem t62146_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,6,0,8,5,2] [] [] t62146 = true := by
  decide +kernel
def t62145 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62145_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,6,0,8,5,2] [9] [] t62145 = true := by
  decide +kernel
def t62144 : CertTree := (.conflictDup 6 8 8 10)
theorem t62144_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,6,8,9,5,2] [] [] t62144 = true := by
  decide +kernel
def t62143 : CertTree := (.branch false t100063 [(1,t100064),(3,t100065),(8,t100066)])
theorem t62143_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,6,8,0,5,2] [] [] t62143 = true := by
  dsimp only [t62143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100063_ok,t100064_ok,t100065_ok,t100066_ok]
  decide +kernel
def t62142 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t62142_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,6,8,0,5,2] [] [] t62142 = true := by
  decide +kernel
def t62141 : CertTree := (.conflictDup 0 3 6 8)
theorem t62141_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,6,8,0,5,2] [] [] t62141 = true := by
  decide +kernel
def t62140 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62140_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,6,8,0,5,2] [9] [] t62140 = true := by
  decide +kernel
def t62139 : CertTree := (.conflictDup 5 7 8 10)
theorem t62139_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,6,0,9,5,2] [] [] t62139 = true := by
  decide +kernel
def t62138 : CertTree := (.branch false t100059 [(1,t100060),(3,t100061),(8,t100062)])
theorem t62138_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,6,9,0,5,2] [] [] t62138 = true := by
  dsimp only [t62138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100059_ok,t100060_ok,t100061_ok,t100062_ok]
  decide +kernel
def t62137 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t62137_ok : checkTreeNode 12 85 10 [1,0,4,9,3,8,6,0,0,5,2] [] [] t62137 = true := by
  decide +kernel
def t62136 : CertTree := (.conflictDup 0 3 5 7)
theorem t62136_ok : checkTreeNode 12 85 10 [1,9,4,0,3,8,6,0,0,5,2] [] [] t62136 = true := by
  decide +kernel
def t62135 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t62135_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,6,0,0,5,2] [9] [] t62135 = true := by
  decide +kernel
def t62134 : CertTree := (.branch false t100054 [(3,t100055),(5,t100056),(7,t100057),(8,t100058)])
theorem t62134_ok : checkTreeNode 12 85 10 [1,8,4,0,3,0,6,0,0,5,2] [] [] t62134 = true := by
  dsimp only [t62134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100054_ok,t100055_ok,t100056_ok,t100057_ok,t100058_ok]
  decide +kernel
def t62133 : CertTree := (.branch false t100049 [(1,t100050),(3,t100051),(6,t100052),(7,t100053)])
theorem t62133_ok : checkTreeNode 12 85 10 [1,0,4,0,3,6,0,0,8,5,2] [] [] t62133 = true := by
  dsimp only [t62133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100049_ok,t100050_ok,t100051_ok,t100052_ok,t100053_ok]
  decide +kernel
def t62132 : CertTree := (.branch false t100044 [(1,t100045),(3,t100046),(6,t100047),(8,t100048)])
theorem t62132_ok : checkTreeNode 12 85 10 [1,0,4,0,3,6,0,8,0,5,2] [] [] t62132 = true := by
  dsimp only [t62132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100044_ok,t100045_ok,t100046_ok,t100047_ok,t100048_ok]
  decide +kernel
def t62131 : CertTree := (.branch false t100039 [(1,t100040),(3,t100041),(7,t100042),(8,t100043)])
theorem t62131_ok : checkTreeNode 12 85 10 [1,0,4,0,3,6,8,0,0,5,2] [] [] t62131 = true := by
  dsimp only [t62131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100039_ok,t100040_ok,t100041_ok,t100042_ok,t100043_ok]
  decide +kernel
def t33059 : CertTree := (.dual 50 [(1,p 0x2678e628d1483122082),(6,p 0x2678e628d14830e1882),(1,p 0x2278c628d14830e1882),(3,p 0x89e318a14840e1882),(1,p 0x79a318a14840e1882)] [])
theorem t33059_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,0,8,6,5,2] [] [] t33059 = true := by
  decide +kernel
def t33058 : CertTree := (.branch false t62161 [(1,t62162),(3,t62163),(5,t62164),(7,t62165)])
theorem t33058_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,8,0,6,5,2] [] [] t33058 = true := by
  dsimp only [t33058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62161_ok,t62162_ok,t62163_ok,t62164_ok,t62165_ok]
  decide +kernel
def t33057 : CertTree := (.conflictDup 4 6 8 10)
theorem t33057_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,0,0,6,5,2] [] [] t33057 = true := by
  decide +kernel
def t33056 : CertTree := (.conflictDup 3 5 8 10)
theorem t33056_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,0,0,6,5,2] [] [] t33056 = true := by
  decide +kernel
def t33055 : CertTree := (.conflictDup 0 3 8 11)
theorem t33055_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,0,0,6,5,2] [] [] t33055 = true := by
  decide +kernel
def t33054 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t33054_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,0,0,6,5,2] [8] [] t33054 = true := by
  decide +kernel
def t33053 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t33053_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,0,6,8,5,2] [] [] t33053 = true := by
  decide +kernel
def t33052 : CertTree := (.branch false t62156 [(1,t62157),(3,t62158),(5,t62159),(8,t62160)])
theorem t33052_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,8,6,0,5,2] [] [] t33052 = true := by
  dsimp only [t33052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62156_ok,t62157_ok,t62158_ok,t62159_ok,t62160_ok]
  decide +kernel
def t33051 : CertTree := (.branch false t62151 [(1,t62152),(3,t62153),(6,t62154),(8,t62155)])
theorem t33051_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,0,6,0,5,2] [] [] t33051 = true := by
  dsimp only [t33051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62151_ok,t62152_ok,t62153_ok,t62154_ok,t62155_ok]
  decide +kernel
def t33050 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t33050_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,0,6,0,5,2] [] [] t33050 = true := by
  decide +kernel
def t33049 : CertTree := (.advance 0 2 t62150)
theorem t33049_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,0,6,0,5,2] [] [] t33049 = true := by
  dsimp only [t33049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62150_ok]
  decide +kernel
def t33048 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33048_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,0,6,0,5,2] [8] [] t33048 = true := by
  decide +kernel
def t33047 : CertTree := (.branch false t62145 [(1,t62146),(3,t62147),(5,t62148),(7,t62149)])
theorem t33047_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,0,8,5,2] [] [] t33047 = true := by
  dsimp only [t33047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62145_ok,t62146_ok,t62147_ok,t62148_ok,t62149_ok]
  decide +kernel
def t33046 : CertTree := (.branch false t62140 [(1,t62141),(3,t62142),(5,t62143),(8,t62144)])
theorem t33046_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,8,0,5,2] [] [] t33046 = true := by
  dsimp only [t33046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62140_ok,t62141_ok,t62142_ok,t62143_ok,t62144_ok]
  decide +kernel
def t33045 : CertTree := (.branch false t62135 [(1,t62136),(3,t62137),(7,t62138),(8,t62139)])
theorem t33045_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,6,0,0,5,2] [] [] t33045 = true := by
  dsimp only [t33045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62135_ok,t62136_ok,t62137_ok,t62138_ok,t62139_ok]
  decide +kernel
def t33044 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t33044_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,6,0,0,5,2] [] [] t33044 = true := by
  decide +kernel
def t33043 : CertTree := (.advance 0 2 t62134)
theorem t33043_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,6,0,0,5,2] [] [] t33043 = true := by
  dsimp only [t33043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62134_ok]
  decide +kernel
def t33042 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33042_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,0,0,5,2] [8] [] t33042 = true := by
  decide +kernel
def t33041 : CertTree := (.advance 4 6 t62133)
theorem t33041_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,0,8,5,2] [] [] t33041 = true := by
  dsimp only [t33041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62133_ok]
  decide +kernel
def t33040 : CertTree := (.advance 4 6 t62132)
theorem t33040_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,8,0,5,2] [] [] t33040 = true := by
  dsimp only [t33040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62132_ok]
  decide +kernel
def t33039 : CertTree := (.advance 4 6 t62131)
theorem t33039_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,8,0,0,5,2] [] [] t33039 = true := by
  dsimp only [t33039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62131_ok]
  decide +kernel
def t33038 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t33038_ok : checkTreeNode 12 85 9 [1,0,4,8,3,6,0,0,0,5,2] [] [] t33038 = true := by
  decide +kernel
def t33037 : CertTree := (.conflictDup 0 2 4 6)
theorem t33037_ok : checkTreeNode 12 85 9 [1,8,4,0,3,6,0,0,0,5,2] [] [] t33037 = true := by
  decide +kernel
def t33036 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t33036_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,0,0,5,2] [8] [] t33036 = true := by
  decide +kernel
def t16578 : CertTree := (.branch false t33054 [(1,t33055),(3,t33056),(5,t33057),(6,t33058),(7,t33059)])
theorem t16578_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,0,6,5,2] [] [] t16578 = true := by
  dsimp only [t16578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33054_ok,t33055_ok,t33056_ok,t33057_ok,t33058_ok,t33059_ok]
  decide +kernel
def t16577 : CertTree := (.branch false t33048 [(1,t33049),(3,t33050),(5,t33051),(6,t33052),(8,t33053)])
theorem t16577_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,6,0,5,2] [] [] t16577 = true := by
  dsimp only [t16577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33048_ok,t33049_ok,t33050_ok,t33051_ok,t33052_ok,t33053_ok]
  decide +kernel
def t16576 : CertTree := (.branch false t33042 [(1,t33043),(3,t33044),(5,t33045),(7,t33046),(8,t33047)])
theorem t16576_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,6,0,0,5,2] [] [] t16576 = true := by
  dsimp only [t16576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33042_ok,t33043_ok,t33044_ok,t33045_ok,t33046_ok,t33047_ok]
  decide +kernel
def t16575 : CertTree := (.branch false t33036 [(1,t33037),(3,t33038),(6,t33039),(7,t33040),(8,t33041)])
theorem t16575_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,0,0,0,5,2] [] [] t16575 = true := by
  dsimp only [t16575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33036_ok,t33037_ok,t33038_ok,t33039_ok,t33040_ok,t33041_ok]
  decide +kernel
def t7661 : CertTree := (.advance 9 11 t16578)
theorem t7661_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,0,6,5,2] [] [] t7661 = true := by
  dsimp only [t7661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16578_ok]
  decide +kernel
def t7660 : CertTree := (.advance 9 11 t16577)
theorem t7660_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,6,0,5,2] [] [] t7660 = true := by
  dsimp only [t7660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16577_ok]
  decide +kernel
def t7659 : CertTree := (.advance 9 11 t16576)
theorem t7659_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,6,0,0,5,2] [] [] t7659 = true := by
  dsimp only [t7659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16576_ok]
  decide +kernel
def t7658 : CertTree := (.advance 9 11 t16575)
theorem t7658_ok : checkTreeNode 12 85 7 [1,0,4,0,3,6,0,0,0,5,2] [] [] t7658 = true := by
  dsimp only [t7658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16575_ok]
  decide +kernel
def t7657 : CertTree := (.dual 10002 [(531,p 0x175d74c8314398818c3162882),(439,p 0x175d3447314398818c3162882),(151,p 0xbaa79a318a18c40a1082),(19,p 0xba679a318a18c40a1082),(15,p 0xaa679a318a18c40a1082),(19,p 0xaa279a318a18c40a1082),(351,p 0x1544f18c60a1082),(195,p 0x44f18c60a1082),(20,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t7657_ok : checkTreeNode 12 85 7 [1,0,4,6,3,0,0,0,0,5,2] [] [] t7657 = true := by
  decide +kernel
def t7656 : CertTree := (.conflictDup 0 2 9 11)
theorem t7656_ok : checkTreeNode 12 85 7 [1,6,4,0,3,0,0,0,0,5,2] [] [] t7656 = true := by
  decide +kernel
def t7655 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t7655_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,0,0,5,2] [6] [] t7655 = true := by
  decide +kernel
def t2970 : CertTree := (.dual 48 [(2,p 0xbaebae49cc20e51e6962882),(1,p 0xbaeba641cc1ce51a5922082),(2,p 0xbaeba241cc1ce51a4922082),(3,p 0x5d74511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t2970_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,0,0,0,0,2] [5] [] t2970 = true := by
  decide +kernel
def t2961 : CertTree := (.branch false t7655 [(1,t7656),(3,t7657),(5,t7658),(6,t7659),(7,t7660),(8,t7661)])
theorem t2961_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,0,0,0,5,2] [] [] t2961 = true := by
  dsimp only [t2961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7655_ok,t7656_ok,t7657_ok,t7658_ok,t7659_ok,t7660_ok,t7661_ok]
  decide +kernel
end Pure12L85
