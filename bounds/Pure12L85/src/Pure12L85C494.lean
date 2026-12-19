import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210257 : CertTree := (.conflictDup 1 5 7 11)
theorem t210257_ok : checkTreeNode 12 85 17 [1,4,10,16,2,6,11,7,13,9,3] [] [] t210257 = true := by
  decide +kernel
def t210256 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210256_ok : checkTreeNode 12 85 17 [1,4,10,0,2,6,11,7,13,9,3] [16] [] t210256 = true := by
  decide +kernel
def t208399 : CertTree := (.branch false t210256 [(3,t210257)])
theorem t208399_ok : checkTreeNode 12 85 16 [1,4,10,0,2,6,11,7,13,9,3] [] [] t208399 = true := by
  dsimp only [t208399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210256_ok,t210257_ok]
  decide +kernel
def t202144 : CertTree := (.conflictDup 6 8 8 10)
theorem t202144_ok : checkTreeNode 12 85 15 [1,4,0,11,2,6,12,9,14,7,3] [] [] t202144 = true := by
  decide +kernel
def t202143 : CertTree := (.conflictDup 2 5 5 8)
theorem t202143_ok : checkTreeNode 12 85 15 [1,4,14,11,2,6,12,9,0,7,3] [] [] t202143 = true := by
  decide +kernel
def t202142 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202142_ok : checkTreeNode 12 85 15 [1,4,0,11,2,6,12,9,0,7,3] [14] [] t202142 = true := by
  decide +kernel
def t202141 : CertTree := (.advance 0 3 t208399)
theorem t202141_ok : checkTreeNode 12 85 15 [1,4,10,0,2,6,11,7,13,9,3] [] [] t202141 = true := by
  dsimp only [t202141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208399_ok]
  decide +kernel
def t188071 : CertTree := (.conflictDup 4 7 8 11)
theorem t188071_ok : checkTreeNode 12 85 14 [1,4,12,0,2,6,13,9,11,7,3] [] [] t188071 = true := by
  decide +kernel
def t188070 : CertTree := (.conflictDup 3 6 8 11)
theorem t188070_ok : checkTreeNode 12 85 14 [1,4,12,13,2,6,0,9,11,7,3] [] [] t188070 = true := by
  decide +kernel
def t188069 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188069_ok : checkTreeNode 12 85 14 [1,4,12,0,2,6,0,9,11,7,3] [13] [] t188069 = true := by
  decide +kernel
def t188068 : CertTree := (.branch false t202142 [(2,t202143),(8,t202144)])
theorem t188068_ok : checkTreeNode 12 85 14 [1,4,0,11,2,6,12,9,0,7,3] [] [] t188068 = true := by
  dsimp only [t188068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202142_ok,t202143_ok,t202144_ok]
  decide +kernel
def t188067 : CertTree := (.conflictDup 6 8 8 11)
theorem t188067_ok : checkTreeNode 12 85 14 [1,4,11,0,2,6,13,9,12,7,3] [] [] t188067 = true := by
  decide +kernel
def t188066 : CertTree := (.conflictDup 0 5 7 11)
theorem t188066_ok : checkTreeNode 12 85 14 [1,4,11,13,2,6,0,9,12,7,3] [] [] t188066 = true := by
  decide +kernel
def t188065 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188065_ok : checkTreeNode 12 85 14 [1,4,11,0,2,6,0,9,12,7,3] [13] [] t188065 = true := by
  decide +kernel
def t188064 : CertTree := (.conflictDup 4 7 8 10)
theorem t188064_ok : checkTreeNode 12 85 14 [1,4,11,0,2,6,12,9,13,7,3] [] [] t188064 = true := by
  decide +kernel
def t188063 : CertTree := (.conflictDup 3 6 6 8)
theorem t188063_ok : checkTreeNode 12 85 14 [1,4,11,13,2,6,12,9,0,7,3] [] [] t188063 = true := by
  decide +kernel
def t188062 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188062_ok : checkTreeNode 12 85 14 [1,4,11,0,2,6,12,9,0,7,3] [13] [] t188062 = true := by
  decide +kernel
def t188061 : CertTree := (.conflictDup 3 7 7 10)
theorem t188061_ok : checkTreeNode 12 85 14 [1,4,0,13,2,6,9,11,12,7,3] [] [] t188061 = true := by
  decide +kernel
def t188060 : CertTree := (.conflictDup 1 3 4 7)
theorem t188060_ok : checkTreeNode 12 85 14 [1,4,13,0,2,6,9,11,12,7,3] [] [] t188060 = true := by
  decide +kernel
def t188059 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t188059_ok : checkTreeNode 12 85 14 [1,4,0,0,2,6,9,11,12,7,3] [13] [] t188059 = true := by
  decide +kernel
def t188058 : CertTree := (.conflictDup 5 7 8 10)
theorem t188058_ok : checkTreeNode 12 85 14 [1,4,11,0,2,6,13,7,10,9,3] [] [] t188058 = true := by
  decide +kernel
def t188057 : CertTree := (.conflictDup 0 4 7 11)
theorem t188057_ok : checkTreeNode 12 85 14 [1,4,11,13,2,6,0,7,10,9,3] [] [] t188057 = true := by
  decide +kernel
def t188056 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188056_ok : checkTreeNode 12 85 14 [1,4,11,0,2,6,0,7,10,9,3] [13] [] t188056 = true := by
  decide +kernel
def t188055 : CertTree := (.conflictDup 6 8 8 10)
theorem t188055_ok : checkTreeNode 12 85 14 [1,4,10,0,2,6,13,7,11,9,3] [] [] t188055 = true := by
  decide +kernel
def t188054 : CertTree := (.conflictDup 2 4 8 11)
theorem t188054_ok : checkTreeNode 12 85 14 [1,4,10,13,2,6,0,7,11,9,3] [] [] t188054 = true := by
  decide +kernel
def t188053 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188053_ok : checkTreeNode 12 85 14 [1,4,10,0,2,6,0,7,11,9,3] [13] [] t188053 = true := by
  decide +kernel
def t188052 : CertTree := (.advance 1 3 t202141)
theorem t188052_ok : checkTreeNode 12 85 14 [1,4,10,0,2,6,11,7,13,9,3] [] [] t188052 = true := by
  dsimp only [t188052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202141_ok]
  decide +kernel
def t188051 : CertTree := (.conflictDup 0 3 3 5)
theorem t188051_ok : checkTreeNode 12 85 14 [1,4,10,13,2,6,11,7,0,9,3] [] [] t188051 = true := by
  decide +kernel
def t188050 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188050_ok : checkTreeNode 12 85 14 [1,4,10,0,2,6,11,7,0,9,3] [13] [] t188050 = true := by
  decide +kernel
def t160837 : CertTree := (.conflictDup 4 7 7 9)
theorem t160837_ok : checkTreeNode 12 85 13 [1,4,0,0,2,6,12,11,9,7,3] [] [] t160837 = true := by
  decide +kernel
def t160836 : CertTree := (.conflictDup 3 6 7 9)
theorem t160836_ok : checkTreeNode 12 85 13 [1,4,0,12,2,6,0,11,9,7,3] [] [] t160836 = true := by
  decide +kernel
def t160835 : CertTree := (.conflictDup 1 3 8 10)
theorem t160835_ok : checkTreeNode 12 85 13 [1,4,12,0,2,6,0,11,9,7,3] [] [] t160835 = true := by
  decide +kernel
def t160834 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160834_ok : checkTreeNode 12 85 13 [1,4,0,0,2,6,0,11,9,7,3] [12] [] t160834 = true := by
  decide +kernel
def t160833 : CertTree := (.conflictDup 6 8 8 11)
theorem t160833_ok : checkTreeNode 12 85 13 [1,4,0,0,2,6,12,9,11,7,3] [] [] t160833 = true := by
  decide +kernel
def t160832 : CertTree := (.conflictDup 3 6 7 9)
theorem t160832_ok : checkTreeNode 12 85 13 [1,4,0,12,2,6,0,9,11,7,3] [] [] t160832 = true := by
  decide +kernel
def t160831 : CertTree := (.branch false t188069 [(3,t188070),(6,t188071)])
theorem t160831_ok : checkTreeNode 12 85 13 [1,4,12,0,2,6,0,9,11,7,3] [] [] t160831 = true := by
  dsimp only [t160831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188069_ok,t188070_ok,t188071_ok]
  decide +kernel
def t160830 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160830_ok : checkTreeNode 12 85 13 [1,4,0,0,2,6,0,9,11,7,3] [12] [] t160830 = true := by
  decide +kernel
def t160829 : CertTree := (.conflictDup 4 7 8 10)
theorem t160829_ok : checkTreeNode 12 85 13 [1,4,0,0,2,6,11,9,12,7,3] [] [] t160829 = true := by
  decide +kernel
def t160828 : CertTree := (.conflictDup 3 6 6 8)
theorem t160828_ok : checkTreeNode 12 85 13 [1,4,0,12,2,6,11,9,0,7,3] [] [] t160828 = true := by
  decide +kernel
def t160827 : CertTree := (.conflictDup 0 3 5 7)
theorem t160827_ok : checkTreeNode 12 85 13 [1,4,12,0,2,6,11,9,0,7,3] [] [] t160827 = true := by
  decide +kernel
def t160826 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160826_ok : checkTreeNode 12 85 13 [1,4,0,0,2,6,11,9,0,7,3] [12] [] t160826 = true := by
  decide +kernel
def t160825 : CertTree := (.conflictDup 3 6 8 10)
theorem t160825_ok : checkTreeNode 12 85 13 [1,4,0,11,2,6,0,9,12,7,3] [] [] t160825 = true := by
  decide +kernel
def t160824 : CertTree := (.advance 3 5 t188068)
theorem t160824_ok : checkTreeNode 12 85 13 [1,4,0,11,2,6,12,9,0,7,3] [] [] t160824 = true := by
  dsimp only [t160824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188068_ok]
  decide +kernel
def t160823 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c8),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t160823_ok : checkTreeNode 12 85 13 [1,4,12,11,2,6,0,9,0,7,3] [] [] t160823 = true := by
  decide +kernel
def t160822 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160822_ok : checkTreeNode 12 85 13 [1,4,0,11,2,6,0,9,0,7,3] [12] [] t160822 = true := by
  decide +kernel
def t160821 : CertTree := (.branch false t188065 [(3,t188066),(6,t188067)])
theorem t160821_ok : checkTreeNode 12 85 13 [1,4,11,0,2,6,0,9,12,7,3] [] [] t160821 = true := by
  dsimp only [t160821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188065_ok,t188066_ok,t188067_ok]
  decide +kernel
def t160820 : CertTree := (.branch false t188062 [(3,t188063),(8,t188064)])
theorem t160820_ok : checkTreeNode 12 85 13 [1,4,11,0,2,6,12,9,0,7,3] [] [] t160820 = true := by
  dsimp only [t160820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188062_ok,t188063_ok,t188064_ok]
  decide +kernel
def t160819 : CertTree := (.dual 1 [(1,p 0x94a439ce)] [])
theorem t160819_ok : checkTreeNode 12 85 13 [1,4,11,12,2,6,0,9,0,7,3] [] [] t160819 = true := by
  decide +kernel
def t160818 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160818_ok : checkTreeNode 12 85 13 [1,4,11,0,2,6,0,9,0,7,3] [12] [] t160818 = true := by
  decide +kernel
def t160817 : CertTree := (.branch false t188059 [(2,t188060),(3,t188061)])
theorem t160817_ok : checkTreeNode 12 85 13 [1,4,0,0,2,6,9,11,12,7,3] [] [] t160817 = true := by
  dsimp only [t160817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188059_ok,t188060_ok,t188061_ok]
  decide +kernel
def t160816 : CertTree := (.conflictDup 3 6 6 8)
theorem t160816_ok : checkTreeNode 12 85 13 [1,4,0,12,2,6,9,11,0,7,3] [] [] t160816 = true := by
  decide +kernel
def t160815 : CertTree := (.conflictDup 0 3 4 7)
theorem t160815_ok : checkTreeNode 12 85 13 [1,4,12,0,2,6,9,11,0,7,3] [] [] t160815 = true := by
  decide +kernel
def t160814 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160814_ok : checkTreeNode 12 85 13 [1,4,0,0,2,6,9,11,0,7,3] [12] [] t160814 = true := by
  decide +kernel
def t160813 : CertTree := (.branch false t188056 [(3,t188057),(6,t188058)])
theorem t160813_ok : checkTreeNode 12 85 13 [1,4,11,0,2,6,0,7,10,9,3] [] [] t160813 = true := by
  dsimp only [t160813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188056_ok,t188057_ok,t188058_ok]
  decide +kernel
def t160812 : CertTree := (.branch false t188053 [(3,t188054),(6,t188055)])
theorem t160812_ok : checkTreeNode 12 85 13 [1,4,10,0,2,6,0,7,11,9,3] [] [] t160812 = true := by
  dsimp only [t160812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188053_ok,t188054_ok,t188055_ok]
  decide +kernel
def t160811 : CertTree := (.branch false t188050 [(3,t188051),(8,t188052)])
theorem t160811_ok : checkTreeNode 12 85 13 [1,4,10,0,2,6,11,7,0,9,3] [] [] t160811 = true := by
  dsimp only [t160811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188050_ok,t188051_ok,t188052_ok]
  decide +kernel
def t122538 : CertTree := (.branch false t160834 [(2,t160835),(3,t160836),(6,t160837)])
theorem t122538_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,0,11,9,7,3] [] [] t122538 = true := by
  dsimp only [t122538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160834_ok,t160835_ok,t160836_ok,t160837_ok]
  decide +kernel
def t122537 : CertTree := (.conflictDup 4 7 8 11)
theorem t122537_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,11,0,9,7,3] [] [] t122537 = true := by
  decide +kernel
def t122536 : CertTree := (.conflictDup 3 6 8 11)
theorem t122536_ok : checkTreeNode 12 85 12 [1,4,0,11,2,6,0,0,9,7,3] [] [] t122536 = true := by
  decide +kernel
def t122535 : CertTree := (.conflictDup 0 3 8 10)
theorem t122535_ok : checkTreeNode 12 85 12 [1,4,11,0,2,6,0,0,9,7,3] [] [] t122535 = true := by
  decide +kernel
def t122534 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t122534_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,0,0,9,7,3] [11] [] t122534 = true := by
  decide +kernel
def t122533 : CertTree := (.branch false t160830 [(2,t160831),(3,t160832),(6,t160833)])
theorem t122533_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,0,9,11,7,3] [] [] t122533 = true := by
  dsimp only [t122533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160830_ok,t160831_ok,t160832_ok,t160833_ok]
  decide +kernel
def t122532 : CertTree := (.branch false t160826 [(2,t160827),(3,t160828),(8,t160829)])
theorem t122532_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,11,9,0,7,3] [] [] t122532 = true := by
  dsimp only [t122532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160826_ok,t160827_ok,t160828_ok,t160829_ok]
  decide +kernel
def t122531 : CertTree := (.branch false t160822 [(2,t160823),(6,t160824),(8,t160825)])
theorem t122531_ok : checkTreeNode 12 85 12 [1,4,0,11,2,6,0,9,0,7,3] [] [] t122531 = true := by
  dsimp only [t122531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160822_ok,t160823_ok,t160824_ok,t160825_ok]
  decide +kernel
def t122530 : CertTree := (.branch false t160818 [(3,t160819),(6,t160820),(8,t160821)])
theorem t122530_ok : checkTreeNode 12 85 12 [1,4,11,0,2,6,0,9,0,7,3] [] [] t122530 = true := by
  dsimp only [t122530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160818_ok,t160819_ok,t160820_ok,t160821_ok]
  decide +kernel
def t122529 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122529_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,0,9,0,7,3] [11] [] t122529 = true := by
  decide +kernel
def t122528 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t122528_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,9,0,11,7,3] [] [] t122528 = true := by
  decide +kernel
def t122527 : CertTree := (.branch false t160814 [(2,t160815),(3,t160816),(8,t160817)])
theorem t122527_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,9,11,0,7,3] [] [] t122527 = true := by
  dsimp only [t122527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160814_ok,t160815_ok,t160816_ok,t160817_ok]
  decide +kernel
def t122526 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t122526_ok : checkTreeNode 12 85 12 [1,4,0,11,2,6,9,0,0,7,3] [] [] t122526 = true := by
  decide +kernel
def t122525 : CertTree := (.conflictDup 1 3 5 7)
theorem t122525_ok : checkTreeNode 12 85 12 [1,4,11,0,2,6,9,0,0,7,3] [] [] t122525 = true := by
  decide +kernel
def t122524 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t122524_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,9,0,0,7,3] [11] [] t122524 = true := by
  decide +kernel
def t122523 : CertTree := (.conflictDup 4 7 8 11)
theorem t122523_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,11,10,7,9,3] [] [] t122523 = true := by
  decide +kernel
def t122522 : CertTree := (.conflictDup 3 6 8 11)
theorem t122522_ok : checkTreeNode 12 85 12 [1,4,0,11,2,6,0,10,7,9,3] [] [] t122522 = true := by
  decide +kernel
def t122521 : CertTree := (.conflictDup 0 3 8 10)
theorem t122521_ok : checkTreeNode 12 85 12 [1,4,11,0,2,6,0,10,7,9,3] [] [] t122521 = true := by
  decide +kernel
def t122520 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122520_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,0,10,7,9,3] [11] [] t122520 = true := by
  decide +kernel
def t122519 : CertTree := (.conflictDup 6 8 8 11)
theorem t122519_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,11,9,7,10,3] [] [] t122519 = true := by
  decide +kernel
def t122518 : CertTree := (.conflictDup 3 5 9 11)
theorem t122518_ok : checkTreeNode 12 85 12 [1,4,0,11,2,6,0,9,7,10,3] [] [] t122518 = true := by
  decide +kernel
def t122517 : CertTree := (.conflictDup 0 3 7 9)
theorem t122517_ok : checkTreeNode 12 85 12 [1,4,11,0,2,6,0,9,7,10,3] [] [] t122517 = true := by
  decide +kernel
def t122516 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122516_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,0,9,7,10,3] [11] [] t122516 = true := by
  decide +kernel
def t122515 : CertTree := (.conflictDup 1 3 9 11)
theorem t122515_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,0,9,7,11,3] [] [] t122515 = true := by
  decide +kernel
def t122514 : CertTree := (.dual 2501 [(139,p 0x172d4916a40b51c78c41862083102),(347,p 0x5cb5242908)] [])
theorem t122514_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,11,9,7,0,3] [] [] t122514 = true := by
  decide +kernel
def t122513 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t122513_ok : checkTreeNode 12 85 12 [1,4,10,11,2,6,0,9,7,0,3] [] [] t122513 = true := by
  decide +kernel
def t122512 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t122512_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,0,9,7,0,3] [11] [] t122512 = true := by
  decide +kernel
def t122511 : CertTree := (.conflictDup 0 3 9 11)
theorem t122511_ok : checkTreeNode 12 85 12 [1,4,9,0,2,6,0,10,7,11,3] [] [] t122511 = true := by
  decide +kernel
def t122510 : CertTree := (.conflictDup 5 7 7 9)
theorem t122510_ok : checkTreeNode 12 85 12 [1,4,9,0,2,6,11,10,7,0,3] [] [] t122510 = true := by
  decide +kernel
def t122509 : CertTree := (.conflictDup 1 3 3 5)
theorem t122509_ok : checkTreeNode 12 85 12 [1,4,9,11,2,6,0,10,7,0,3] [] [] t122509 = true := by
  decide +kernel
def t122508 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t122508_ok : checkTreeNode 12 85 12 [1,4,9,0,2,6,0,10,7,0,3] [11] [] t122508 = true := by
  decide +kernel
def t122507 : CertTree := (.conflictDup 4 7 8 10)
theorem t122507_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,11,7,10,9,3] [] [] t122507 = true := by
  decide +kernel
def t122506 : CertTree := (.conflictDup 3 6 8 10)
theorem t122506_ok : checkTreeNode 12 85 12 [1,4,0,11,2,6,0,7,10,9,3] [] [] t122506 = true := by
  decide +kernel
def t122505 : CertTree := (.advance 9 11 t160813)
theorem t122505_ok : checkTreeNode 12 85 12 [1,4,11,0,2,6,0,7,10,9,3] [] [] t122505 = true := by
  dsimp only [t122505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160813_ok]
  decide +kernel
def t122504 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122504_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,0,7,10,9,3] [11] [] t122504 = true := by
  decide +kernel
def t122503 : CertTree := (.conflictDup 5 8 8 11)
theorem t122503_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,10,7,11,9,3] [] [] t122503 = true := by
  decide +kernel
def t122502 : CertTree := (.dual 9998 [(769,p 0xb96940b49c524c3c618830c2),(1539,p 0x4a52)] [])
theorem t122502_ok : checkTreeNode 12 85 12 [1,4,0,11,2,6,10,7,0,9,3] [] [] t122502 = true := by
  decide +kernel
def t122501 : CertTree := (.conflictDup 0 3 5 7)
theorem t122501_ok : checkTreeNode 12 85 12 [1,4,11,0,2,6,10,7,0,9,3] [] [] t122501 = true := by
  decide +kernel
def t122500 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122500_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,10,7,0,9,3] [11] [] t122500 = true := by
  decide +kernel
def t122499 : CertTree := (.advance 9 11 t160812)
theorem t122499_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,0,7,11,9,3] [] [] t122499 = true := by
  dsimp only [t122499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160812_ok]
  decide +kernel
def t122498 : CertTree := (.advance 9 11 t160811)
theorem t122498_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,11,7,0,9,3] [] [] t122498 = true := by
  dsimp only [t122498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160811_ok]
  decide +kernel
def t122497 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t122497_ok : checkTreeNode 12 85 12 [1,4,10,11,2,6,0,7,0,9,3] [] [] t122497 = true := by
  decide +kernel
def t122496 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122496_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,0,7,0,9,3] [11] [] t122496 = true := by
  decide +kernel
def t122495 : CertTree := (.conflictDup 4 7 8 10)
theorem t122495_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,11,7,9,10,3] [] [] t122495 = true := by
  decide +kernel
def t122494 : CertTree := (.conflictDup 3 5 9 11)
theorem t122494_ok : checkTreeNode 12 85 12 [1,4,0,11,2,6,0,7,9,10,3] [] [] t122494 = true := by
  decide +kernel
def t122493 : CertTree := (.conflictDup 0 3 7 9)
theorem t122493_ok : checkTreeNode 12 85 12 [1,4,11,0,2,6,0,7,9,10,3] [] [] t122493 = true := by
  decide +kernel
def t122492 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122492_ok : checkTreeNode 12 85 12 [1,4,0,0,2,6,0,7,9,10,3] [11] [] t122492 = true := by
  decide +kernel
def t122491 : CertTree := (.conflictDup 1 3 9 11)
theorem t122491_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,0,7,9,11,3] [] [] t122491 = true := by
  decide +kernel
def t122490 : CertTree := (.dual 13 [(1,p 0x172d4916a40b51c78c41862083102)] [])
theorem t122490_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,11,7,9,0,3] [] [] t122490 = true := by
  decide +kernel
def t122489 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t122489_ok : checkTreeNode 12 85 12 [1,4,10,11,2,6,0,7,9,0,3] [] [] t122489 = true := by
  decide +kernel
def t122488 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t122488_ok : checkTreeNode 12 85 12 [1,4,10,0,2,6,0,7,9,0,3] [11] [] t122488 = true := by
  decide +kernel
def t122487 : CertTree := (.conflictDup 0 3 9 11)
theorem t122487_ok : checkTreeNode 12 85 12 [1,4,9,0,2,6,0,7,10,11,3] [] [] t122487 = true := by
  decide +kernel
def t122486 : CertTree := (.conflictDup 5 7 7 9)
theorem t122486_ok : checkTreeNode 12 85 12 [1,4,9,0,2,6,11,7,10,0,3] [] [] t122486 = true := by
  decide +kernel
def t122485 : CertTree := (.conflictDup 1 3 3 5)
theorem t122485_ok : checkTreeNode 12 85 12 [1,4,9,11,2,6,0,7,10,0,3] [] [] t122485 = true := by
  decide +kernel
def t122484 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t122484_ok : checkTreeNode 12 85 12 [1,4,9,0,2,6,0,7,10,0,3] [11] [] t122484 = true := by
  decide +kernel
def t85525 : CertTree := (.branch false t122534 [(2,t122535),(3,t122536),(6,t122537),(7,t122538)])
theorem t85525_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,0,9,7,3] [] [] t85525 = true := by
  dsimp only [t85525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122534_ok,t122535_ok,t122536_ok,t122537_ok,t122538_ok]
  decide +kernel
def t85524 : CertTree := (.branch false t122529 [(2,t122530),(3,t122531),(6,t122532),(8,t122533)])
theorem t85524_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,9,0,7,3] [] [] t85524 = true := by
  dsimp only [t85524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122529_ok,t122530_ok,t122531_ok,t122532_ok,t122533_ok]
  decide +kernel
def t85523 : CertTree := (.branch false t122524 [(2,t122525),(3,t122526),(7,t122527),(8,t122528)])
theorem t85523_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,9,0,0,7,3] [] [] t85523 = true := by
  dsimp only [t85523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122524_ok,t122525_ok,t122526_ok,t122527_ok,t122528_ok]
  decide +kernel
def t85522 : CertTree := (.branch false t122520 [(2,t122521),(3,t122522),(6,t122523)])
theorem t85522_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,10,7,9,3] [] [] t85522 = true := by
  dsimp only [t85522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122520_ok,t122521_ok,t122522_ok,t122523_ok]
  decide +kernel
def t85521 : CertTree := (.conflictDup 5 7 8 10)
theorem t85521_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,10,0,7,9,3] [] [] t85521 = true := by
  decide +kernel
def t85520 : CertTree := (.conflictDup 3 5 9 11)
theorem t85520_ok : checkTreeNode 12 85 11 [1,4,0,10,2,6,0,0,7,9,3] [] [] t85520 = true := by
  decide +kernel
def t85519 : CertTree := (.dual 4 [(1,p 0x2678e73073942908),(1,p 0x4c739c2908)] [])
theorem t85519_ok : checkTreeNode 12 85 11 [1,4,10,0,2,6,0,0,7,9,3] [] [] t85519 = true := by
  decide +kernel
def t85518 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t85518_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,0,7,9,3] [10] [] t85518 = true := by
  decide +kernel
def t85517 : CertTree := (.branch false t122516 [(2,t122517),(3,t122518),(6,t122519)])
theorem t85517_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,9,7,10,3] [] [] t85517 = true := by
  dsimp only [t85517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122516_ok,t122517_ok,t122518_ok,t122519_ok]
  decide +kernel
def t85516 : CertTree := (.conflictDup 5 7 7 9)
theorem t85516_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,10,9,7,0,3] [] [] t85516 = true := by
  decide +kernel
def t85515 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t85515_ok : checkTreeNode 12 85 11 [1,4,0,10,2,6,0,9,7,0,3] [] [] t85515 = true := by
  decide +kernel
def t85514 : CertTree := (.branch false t122512 [(3,t122513),(6,t122514),(9,t122515)])
theorem t85514_ok : checkTreeNode 12 85 11 [1,4,10,0,2,6,0,9,7,0,3] [] [] t85514 = true := by
  dsimp only [t85514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122512_ok,t122513_ok,t122514_ok,t122515_ok]
  decide +kernel
def t85513 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t85513_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,9,7,0,3] [10] [] t85513 = true := by
  decide +kernel
def t85512 : CertTree := (.conflictDup 1 3 9 11)
theorem t85512_ok : checkTreeNode 12 85 11 [1,4,9,0,2,6,0,0,7,10,3] [] [] t85512 = true := by
  decide +kernel
def t85511 : CertTree := (.branch false t122508 [(3,t122509),(6,t122510),(9,t122511)])
theorem t85511_ok : checkTreeNode 12 85 11 [1,4,9,0,2,6,0,10,7,0,3] [] [] t85511 = true := by
  dsimp only [t85511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122508_ok,t122509_ok,t122510_ok,t122511_ok]
  decide +kernel
def t85510 : CertTree := (.dual 9999 [(588,p 0xb96a497290712830941478c41862083102),(1177,p 0x2e5a924c841c2908)] [])
theorem t85510_ok : checkTreeNode 12 85 11 [1,4,9,0,2,6,10,0,7,0,3] [] [] t85510 = true := by
  decide +kernel
def t85509 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t85509_ok : checkTreeNode 12 85 11 [1,4,9,10,2,6,0,0,7,0,3] [] [] t85509 = true := by
  decide +kernel
def t85508 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t85508_ok : checkTreeNode 12 85 11 [1,4,9,0,2,6,0,0,7,0,3] [10] [] t85508 = true := by
  decide +kernel
def t85507 : CertTree := (.branch false t122504 [(2,t122505),(3,t122506),(6,t122507)])
theorem t85507_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,7,10,9,3] [] [] t85507 = true := by
  dsimp only [t85507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122504_ok,t122505_ok,t122506_ok,t122507_ok]
  decide +kernel
def t85506 : CertTree := (.branch false t122500 [(2,t122501),(3,t122502),(8,t122503)])
theorem t85506_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,10,7,0,9,3] [] [] t85506 = true := by
  dsimp only [t85506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122500_ok,t122501_ok,t122502_ok,t122503_ok]
  decide +kernel
def t85505 : CertTree := (.conflictDup 3 5 9 11)
theorem t85505_ok : checkTreeNode 12 85 11 [1,4,0,10,2,6,0,7,0,9,3] [] [] t85505 = true := by
  decide +kernel
def t85504 : CertTree := (.branch false t122496 [(3,t122497),(6,t122498),(8,t122499)])
theorem t85504_ok : checkTreeNode 12 85 11 [1,4,10,0,2,6,0,7,0,9,3] [] [] t85504 = true := by
  dsimp only [t85504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122496_ok,t122497_ok,t122498_ok,t122499_ok]
  decide +kernel
def t85503 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85503_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,7,0,9,3] [10] [] t85503 = true := by
  decide +kernel
def t85502 : CertTree := (.branch false t122492 [(2,t122493),(3,t122494),(6,t122495)])
theorem t85502_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,7,9,10,3] [] [] t85502 = true := by
  dsimp only [t85502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122492_ok,t122493_ok,t122494_ok,t122495_ok]
  decide +kernel
def t85501 : CertTree := (.conflictDup 5 7 7 9)
theorem t85501_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,10,7,9,0,3] [] [] t85501 = true := by
  decide +kernel
def t85500 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t85500_ok : checkTreeNode 12 85 11 [1,4,0,10,2,6,0,7,9,0,3] [] [] t85500 = true := by
  decide +kernel
def t85499 : CertTree := (.branch false t122488 [(3,t122489),(6,t122490),(9,t122491)])
theorem t85499_ok : checkTreeNode 12 85 11 [1,4,10,0,2,6,0,7,9,0,3] [] [] t85499 = true := by
  dsimp only [t85499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122488_ok,t122489_ok,t122490_ok,t122491_ok]
  decide +kernel
def t85498 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t85498_ok : checkTreeNode 12 85 11 [1,4,0,0,2,6,0,7,9,0,3] [10] [] t85498 = true := by
  decide +kernel
def t85497 : CertTree := (.conflictDup 1 3 9 11)
theorem t85497_ok : checkTreeNode 12 85 11 [1,4,9,0,2,6,0,7,0,10,3] [] [] t85497 = true := by
  decide +kernel
def t85496 : CertTree := (.branch false t122484 [(3,t122485),(6,t122486),(9,t122487)])
theorem t85496_ok : checkTreeNode 12 85 11 [1,4,9,0,2,6,0,7,10,0,3] [] [] t85496 = true := by
  dsimp only [t85496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122484_ok,t122485_ok,t122486_ok,t122487_ok]
  decide +kernel
def t85495 : CertTree := (.dual 10004 [(667,p 0xbae5a502d2712930949478c41862083102),(1333,p 0x174c94a02108)] [])
theorem t85495_ok : checkTreeNode 12 85 11 [1,4,9,0,2,6,10,7,0,0,3] [] [] t85495 = true := by
  decide +kernel
def t85494 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t85494_ok : checkTreeNode 12 85 11 [1,4,9,10,2,6,0,7,0,0,3] [] [] t85494 = true := by
  decide +kernel
def t85493 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t85493_ok : checkTreeNode 12 85 11 [1,4,9,0,2,6,0,7,0,0,3] [10] [] t85493 = true := by
  decide +kernel
def t49576 : CertTree := (.advance 9 11 t85525)
theorem t49576_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,0,9,7,3] [] [] t49576 = true := by
  dsimp only [t49576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85525_ok]
  decide +kernel
def t49575 : CertTree := (.advance 9 11 t85524)
theorem t49575_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,9,0,7,3] [] [] t49575 = true := by
  dsimp only [t49575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85524_ok]
  decide +kernel
def t49574 : CertTree := (.advance 9 11 t85523)
theorem t49574_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,9,0,0,7,3] [] [] t49574 = true := by
  dsimp only [t49574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85523_ok]
  decide +kernel
def t49573 : CertTree := (.dual 9998 [(833,p 0xbae990730839439c834618830c2),(3334,p 0x9a239ce)] [])
theorem t49573_ok : checkTreeNode 12 85 10 [1,4,0,9,2,6,0,0,0,7,3] [] [] t49573 = true := by
  decide +kernel
def t49572 : CertTree := (.dual 10000 [(3333,p 0x1544739c2908),(3334,p 0x1344739c2108),(3333,p 0x2239ce)] [])
theorem t49572_ok : checkTreeNode 12 85 10 [1,4,9,0,2,6,0,0,0,7,3] [] [] t49572 = true := by
  decide +kernel
def t49571 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t49571_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,0,0,7,3] [9] [] t49571 = true := by
  decide +kernel
def t49570 : CertTree := (.branch false t85518 [(2,t85519),(3,t85520),(6,t85521),(7,t85522)])
theorem t49570_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,0,7,9,3] [] [] t49570 = true := by
  dsimp only [t49570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85518_ok,t85519_ok,t85520_ok,t85521_ok,t85522_ok]
  decide +kernel
def t49569 : CertTree := (.branch false t85513 [(2,t85514),(3,t85515),(6,t85516),(9,t85517)])
theorem t49569_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,9,7,0,3] [] [] t49569 = true := by
  dsimp only [t49569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85513_ok,t85514_ok,t85515_ok,t85516_ok,t85517_ok]
  decide +kernel
def t49568 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t49568_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,9,0,7,0,3] [] [] t49568 = true := by
  decide +kernel
def t49567 : CertTree := (.dual 9998 [(294,p 0x172d492eb92730839439c834618830c2),(294,p 0x172d492e990730839439c834618830c2),(294,p 0x172d492e990730839439c834518828c2),(2059,p 0x2d4a2239ce)] [])
theorem t49567_ok : checkTreeNode 12 85 10 [1,4,0,9,2,6,0,0,7,0,3] [] [] t49567 = true := by
  decide +kernel
def t49566 : CertTree := (.branch false t85508 [(3,t85509),(6,t85510),(7,t85511),(9,t85512)])
theorem t49566_ok : checkTreeNode 12 85 10 [1,4,9,0,2,6,0,0,7,0,3] [] [] t49566 = true := by
  dsimp only [t49566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85508_ok,t85509_ok,t85510_ok,t85511_ok,t85512_ok]
  decide +kernel
def t49565 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t49565_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,0,7,0,3] [9] [] t49565 = true := by
  decide +kernel
def t49564 : CertTree := (.branch false t85503 [(2,t85504),(3,t85505),(6,t85506),(8,t85507)])
theorem t49564_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,7,0,9,3] [] [] t49564 = true := by
  dsimp only [t49564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85503_ok,t85504_ok,t85505_ok,t85506_ok,t85507_ok]
  decide +kernel
def t49563 : CertTree := (.branch false t85498 [(2,t85499),(3,t85500),(6,t85501),(9,t85502)])
theorem t49563_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,7,9,0,3] [] [] t49563 = true := by
  dsimp only [t49563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85498_ok,t85499_ok,t85500_ok,t85501_ok,t85502_ok]
  decide +kernel
def t49562 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(351,p 0x2eb92940b1c318818c2),(702,p 0xb92948b1c318818c2)] [])
theorem t49562_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,9,7,0,0,3] [] [] t49562 = true := by
  decide +kernel
def t49561 : CertTree := (.dual 9999 [(667,p 0x175cb4a0b92730939441c834618830c2),(166,p 0x175cb4a0990730839439c834618830c2),(1500,p 0x2a4a52)] [])
theorem t49561_ok : checkTreeNode 12 85 10 [1,4,0,9,2,6,0,7,0,0,3] [] [] t49561 = true := by
  decide +kernel
def t49560 : CertTree := (.branch false t85493 [(3,t85494),(6,t85495),(8,t85496),(9,t85497)])
theorem t49560_ok : checkTreeNode 12 85 10 [1,4,9,0,2,6,0,7,0,0,3] [] [] t49560 = true := by
  dsimp only [t49560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85493_ok,t85494_ok,t85495_ok,t85496_ok,t85497_ok]
  decide +kernel
def t49559 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t49559_ok : checkTreeNode 12 85 10 [1,4,0,0,2,6,0,7,0,0,3] [9] [] t49559 = true := by
  decide +kernel
def t25619 : CertTree := (.branch false t49571 [(2,t49572),(3,t49573),(6,t49574),(7,t49575),(8,t49576)])
theorem t25619_ok : checkTreeNode 12 85 9 [1,4,0,0,2,6,0,0,0,7,3] [] [] t25619 = true := by
  dsimp only [t25619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49571_ok,t49572_ok,t49573_ok,t49574_ok,t49575_ok,t49576_ok]
  decide +kernel
def t25618 : CertTree := (.branch false t49565 [(2,t49566),(3,t49567),(6,t49568),(7,t49569),(9,t49570)])
theorem t25618_ok : checkTreeNode 12 85 9 [1,4,0,0,2,6,0,0,7,0,3] [] [] t25618 = true := by
  dsimp only [t25618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49565_ok,t49566_ok,t49567_ok,t49568_ok,t49569_ok,t49570_ok]
  decide +kernel
def t25617 : CertTree := (.branch false t49559 [(2,t49560),(3,t49561),(6,t49562),(8,t49563),(9,t49564)])
theorem t25617_ok : checkTreeNode 12 85 9 [1,4,0,0,2,6,0,7,0,0,3] [] [] t25617 = true := by
  dsimp only [t25617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49559_ok,t49560_ok,t49561_ok,t49562_ok,t49563_ok,t49564_ok]
  decide +kernel
def t12601 : CertTree := (.advance 4 6 t25619)
theorem t12601_ok : checkTreeNode 12 85 8 [1,4,0,0,2,6,0,0,0,7,3] [] [] t12601 = true := by
  dsimp only [t12601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25619_ok]
  decide +kernel
def t12600 : CertTree := (.advance 4 6 t25618)
theorem t12600_ok : checkTreeNode 12 85 8 [1,4,0,0,2,6,0,0,7,0,3] [] [] t12600 = true := by
  dsimp only [t12600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25618_ok]
  decide +kernel
def t12599 : CertTree := (.advance 4 6 t25617)
theorem t12599_ok : checkTreeNode 12 85 8 [1,4,0,0,2,6,0,7,0,0,3] [] [] t12599 = true := by
  dsimp only [t12599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25617_ok]
  decide +kernel
def t12598 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d061682933c718838c2),(1041,p 0xbae890838b1c318818c2),(209,p 0xba6890838b1c318818c2),(416,p 0x5294)] [])
theorem t12598_ok : checkTreeNode 12 85 8 [1,4,0,0,2,6,7,0,0,0,3] [] [] t12598 = true := by
  decide +kernel
def t12597 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12597_ok : checkTreeNode 12 85 8 [1,4,0,7,2,6,0,0,0,0,3] [] [] t12597 = true := by
  decide +kernel
def t12596 : CertTree := (.dual 20 [(1,p 0x2ebae992730839478c41862083102),(7,p 0x5d344739c2108),(4,p 0x9a239ce)] [])
theorem t12596_ok : checkTreeNode 12 85 8 [1,4,7,0,2,6,0,0,0,0,3] [] [] t12596 = true := by
  decide +kernel
def t12595 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t12595_ok : checkTreeNode 12 85 8 [1,4,0,0,2,6,0,0,0,0,3] [7] [] t12595 = true := by
  decide +kernel
def t5427 : CertTree := (.branch false t12595 [(2,t12596),(3,t12597),(6,t12598),(7,t12599),(8,t12600),(9,t12601)])
theorem t5427_ok : checkTreeNode 12 85 7 [1,4,0,0,2,6,0,0,0,0,3] [] [] t5427 = true := by
  dsimp only [t5427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12595_ok,t12596_ok,t12597_ok,t12598_ok,t12599_ok,t12600_ok,t12601_ok]
  decide +kernel
end Pure12L85
