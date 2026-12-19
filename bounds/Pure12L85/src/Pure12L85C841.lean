import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210679 : CertTree := (.conflictDup 1 3 7 10)
theorem t210679_ok : checkTreeNode 12 85 17 [1,4,16,7,6,15,11,3,9,8,2] [] [] t210679 = true := by
  decide +kernel
def t210678 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210678_ok : checkTreeNode 12 85 17 [1,4,0,7,6,15,11,3,9,8,2] [16] [] t210678 = true := by
  decide +kernel
def t209600 : CertTree := (.conflictDup 6 8 8 10)
theorem t209600_ok : checkTreeNode 12 85 16 [1,4,8,0,6,10,15,3,11,7,2] [] [] t209600 = true := by
  decide +kernel
def t209599 : CertTree := (.conflictDup 2 4 7 11)
theorem t209599_ok : checkTreeNode 12 85 16 [1,4,8,15,6,10,0,3,11,7,2] [] [] t209599 = true := by
  decide +kernel
def t209598 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209598_ok : checkTreeNode 12 85 16 [1,4,8,0,6,10,0,3,11,7,2] [15] [] t209598 = true := by
  decide +kernel
def t209597 : CertTree := (.conflictDup 5 8 8 11)
theorem t209597_ok : checkTreeNode 12 85 16 [1,4,8,0,6,10,11,3,15,7,2] [] [] t209597 = true := by
  decide +kernel
def t209596 : CertTree := (.conflictDup 3 5 5 7)
theorem t209596_ok : checkTreeNode 12 85 16 [1,4,8,15,6,10,11,3,0,7,2] [] [] t209596 = true := by
  decide +kernel
def t209595 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209595_ok : checkTreeNode 12 85 16 [1,4,8,0,6,10,11,3,0,7,2] [15] [] t209595 = true := by
  decide +kernel
def t209594 : CertTree := (.branch false t210678 [(2,t210679)])
theorem t209594_ok : checkTreeNode 12 85 16 [1,4,0,7,6,15,11,3,9,8,2] [] [] t209594 = true := by
  dsimp only [t209594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210678_ok,t210679_ok]
  decide +kernel
def t209593 : CertTree := (.conflictDup 1 3 8 11)
theorem t209593_ok : checkTreeNode 12 85 16 [1,4,15,7,6,0,11,3,9,8,2] [] [] t209593 = true := by
  decide +kernel
def t209592 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209592_ok : checkTreeNode 12 85 16 [1,4,0,7,6,0,11,3,9,8,2] [15] [] t209592 = true := by
  decide +kernel
def t209591 : CertTree := (.conflictDup 4 6 8 11)
theorem t209591_ok : checkTreeNode 12 85 16 [1,4,0,7,6,15,9,3,11,8,2] [] [] t209591 = true := by
  decide +kernel
def t209590 : CertTree := (.conflictDup 1 3 8 10)
theorem t209590_ok : checkTreeNode 12 85 16 [1,4,15,7,6,0,9,3,11,8,2] [] [] t209590 = true := by
  decide +kernel
def t209589 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209589_ok : checkTreeNode 12 85 16 [1,4,0,7,6,0,9,3,11,8,2] [15] [] t209589 = true := by
  decide +kernel
def t205932 : CertTree := (.branch false t209598 [(3,t209599),(6,t209600)])
theorem t205932_ok : checkTreeNode 12 85 15 [1,4,8,0,6,10,0,3,11,7,2] [] [] t205932 = true := by
  dsimp only [t205932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209598_ok,t209599_ok,t209600_ok]
  decide +kernel
def t205931 : CertTree := (.branch false t209595 [(3,t209596),(8,t209597)])
theorem t205931_ok : checkTreeNode 12 85 15 [1,4,8,0,6,10,11,3,0,7,2] [] [] t205931 = true := by
  dsimp only [t205931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209595_ok,t209596_ok,t209597_ok]
  decide +kernel
def t205930 : CertTree := (.conflictDup 3 6 8 11)
theorem t205930_ok : checkTreeNode 12 85 15 [1,4,0,11,6,7,9,3,14,8,2] [] [] t205930 = true := by
  decide +kernel
def t205929 : CertTree := (.conflictDup 0 3 5 8)
theorem t205929_ok : checkTreeNode 12 85 15 [1,4,14,11,6,7,9,3,0,8,2] [] [] t205929 = true := by
  decide +kernel
def t205928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205928_ok : checkTreeNode 12 85 15 [1,4,0,11,6,7,9,3,0,8,2] [14] [] t205928 = true := by
  decide +kernel
def t205927 : CertTree := (.conflictDup 5 7 7 10)
theorem t205927_ok : checkTreeNode 12 85 15 [1,4,0,9,6,7,14,3,8,10,2] [] [] t205927 = true := by
  decide +kernel
def t205926 : CertTree := (.conflictDup 1 3 8 10)
theorem t205926_ok : checkTreeNode 12 85 15 [1,4,14,9,6,7,0,3,8,10,2] [] [] t205926 = true := by
  decide +kernel
def t205925 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205925_ok : checkTreeNode 12 85 15 [1,4,0,9,6,7,0,3,8,10,2] [14] [] t205925 = true := by
  decide +kernel
def t205924 : CertTree := (.branch false t209592 [(2,t209593),(5,t209594)])
theorem t205924_ok : checkTreeNode 12 85 15 [1,4,0,7,6,0,11,3,9,8,2] [] [] t205924 = true := by
  dsimp only [t205924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209592_ok,t209593_ok,t209594_ok]
  decide +kernel
def t205923 : CertTree := (.branch false t209589 [(2,t209590),(5,t209591)])
theorem t205923_ok : checkTreeNode 12 85 15 [1,4,0,7,6,0,9,3,11,8,2] [] [] t205923 = true := by
  dsimp only [t205923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209589_ok,t209590_ok,t209591_ok]
  decide +kernel
def t205922 : CertTree := (.conflictDup 3 6 8 11)
theorem t205922_ok : checkTreeNode 12 85 15 [1,4,0,7,6,11,9,3,14,8,2] [] [] t205922 = true := by
  decide +kernel
def t205921 : CertTree := (.conflictDup 0 4 4 7)
theorem t205921_ok : checkTreeNode 12 85 15 [1,4,14,7,6,11,9,3,0,8,2] [] [] t205921 = true := by
  decide +kernel
def t205920 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205920_ok : checkTreeNode 12 85 15 [1,4,0,7,6,11,9,3,0,8,2] [14] [] t205920 = true := by
  decide +kernel
def t205919 : CertTree := (.conflictDup 5 7 7 11)
theorem t205919_ok : checkTreeNode 12 85 15 [1,4,0,7,6,9,14,3,8,10,2] [] [] t205919 = true := by
  decide +kernel
def t205918 : CertTree := (.conflictDup 1 3 8 10)
theorem t205918_ok : checkTreeNode 12 85 15 [1,4,14,7,6,9,0,3,8,10,2] [] [] t205918 = true := by
  decide +kernel
def t205917 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205917_ok : checkTreeNode 12 85 15 [1,4,0,7,6,9,0,3,8,10,2] [14] [] t205917 = true := by
  decide +kernel
def t196121 : CertTree := (.conflictDup 5 7 8 11)
theorem t196121_ok : checkTreeNode 12 85 14 [1,4,0,10,6,13,8,3,12,7,2] [] [] t196121 = true := by
  decide +kernel
def t196120 : CertTree := (.conflictDup 2 4 6 9)
theorem t196120_ok : checkTreeNode 12 85 14 [1,4,13,10,6,0,8,3,12,7,2] [] [] t196120 = true := by
  decide +kernel
def t196119 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196119_ok : checkTreeNode 12 85 14 [1,4,0,10,6,0,8,3,12,7,2] [13] [] t196119 = true := by
  decide +kernel
def t196118 : CertTree := (.conflictDup 5 7 8 10)
theorem t196118_ok : checkTreeNode 12 85 14 [1,4,0,10,6,12,8,3,13,7,2] [] [] t196118 = true := by
  decide +kernel
def t196117 : CertTree := (.conflictDup 2 4 5 8)
theorem t196117_ok : checkTreeNode 12 85 14 [1,4,13,10,6,12,8,3,0,7,2] [] [] t196117 = true := by
  decide +kernel
def t196116 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196116_ok : checkTreeNode 12 85 14 [1,4,0,10,6,12,8,3,0,7,2] [13] [] t196116 = true := by
  decide +kernel
def t196115 : CertTree := (.conflictDup 5 7 8 10)
theorem t196115_ok : checkTreeNode 12 85 14 [1,4,10,0,6,12,8,3,13,7,2] [] [] t196115 = true := by
  decide +kernel
def t196114 : CertTree := (.conflictDup 2 4 5 8)
theorem t196114_ok : checkTreeNode 12 85 14 [1,4,10,13,6,12,8,3,0,7,2] [] [] t196114 = true := by
  decide +kernel
def t196113 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196113_ok : checkTreeNode 12 85 14 [1,4,10,0,6,12,8,3,0,7,2] [13] [] t196113 = true := by
  decide +kernel
def t196112 : CertTree := (.conflictDup 2 4 8 11)
theorem t196112_ok : checkTreeNode 12 85 14 [1,4,10,12,6,0,8,3,13,7,2] [] [] t196112 = true := by
  decide +kernel
def t196111 : CertTree := (.conflictDup 0 4 4 7)
theorem t196111_ok : checkTreeNode 12 85 14 [1,4,10,12,6,13,8,3,0,7,2] [] [] t196111 = true := by
  decide +kernel
def t196110 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196110_ok : checkTreeNode 12 85 14 [1,4,10,12,6,0,8,3,0,7,2] [13] [] t196110 = true := by
  decide +kernel
def t196109 : CertTree := (.advance 7 9 t205932)
theorem t196109_ok : checkTreeNode 12 85 14 [1,4,8,0,6,10,0,3,11,7,2] [] [] t196109 = true := by
  dsimp only [t196109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205932_ok]
  decide +kernel
def t196108 : CertTree := (.advance 6 8 t205931)
theorem t196108_ok : checkTreeNode 12 85 14 [1,4,8,0,6,10,11,3,0,7,2] [] [] t196108 = true := by
  dsimp only [t196108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205931_ok]
  decide +kernel
def t196107 : CertTree := (.conflictDup 4 6 7 10)
theorem t196107_ok : checkTreeNode 12 85 14 [1,4,0,8,6,13,12,3,7,9,2] [] [] t196107 = true := by
  decide +kernel
def t196106 : CertTree := (.conflictDup 0 3 8 11)
theorem t196106_ok : checkTreeNode 12 85 14 [1,4,13,8,6,0,12,3,7,9,2] [] [] t196106 = true := by
  decide +kernel
def t196105 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196105_ok : checkTreeNode 12 85 14 [1,4,0,8,6,0,12,3,7,9,2] [13] [] t196105 = true := by
  decide +kernel
def t196104 : CertTree := (.branch false t205928 [(2,t205929),(8,t205930)])
theorem t196104_ok : checkTreeNode 12 85 14 [1,4,0,11,6,7,9,3,0,8,2] [] [] t196104 = true := by
  dsimp only [t196104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205928_ok,t205929_ok,t205930_ok]
  decide +kernel
def t196103 : CertTree := (.branch false t205925 [(2,t205926),(6,t205927)])
theorem t196103_ok : checkTreeNode 12 85 14 [1,4,0,9,6,7,0,3,8,10,2] [] [] t196103 = true := by
  dsimp only [t196103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205925_ok,t205926_ok,t205927_ok]
  decide +kernel
def t196102 : CertTree := (.advance 6 8 t205924)
theorem t196102_ok : checkTreeNode 12 85 14 [1,4,0,7,6,0,11,3,9,8,2] [] [] t196102 = true := by
  dsimp only [t196102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205924_ok]
  decide +kernel
def t196101 : CertTree := (.advance 7 9 t205923)
theorem t196101_ok : checkTreeNode 12 85 14 [1,4,0,7,6,0,9,3,11,8,2] [] [] t196101 = true := by
  dsimp only [t196101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205923_ok]
  decide +kernel
def t196100 : CertTree := (.branch false t205920 [(2,t205921),(8,t205922)])
theorem t196100_ok : checkTreeNode 12 85 14 [1,4,0,7,6,11,9,3,0,8,2] [] [] t196100 = true := by
  dsimp only [t196100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205920_ok,t205921_ok,t205922_ok]
  decide +kernel
def t196099 : CertTree := (.branch false t205917 [(2,t205918),(6,t205919)])
theorem t196099_ok : checkTreeNode 12 85 14 [1,4,0,7,6,9,0,3,8,10,2] [] [] t196099 = true := by
  dsimp only [t196099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205917_ok,t205918_ok,t205919_ok]
  decide +kernel
def t175826 : CertTree := (.conflictDup 5 8 8 11)
theorem t175826_ok : checkTreeNode 12 85 13 [1,4,0,0,6,10,8,3,12,7,2] [] [] t175826 = true := by
  decide +kernel
def t175825 : CertTree := (.conflictDup 3 5 5 7)
theorem t175825_ok : checkTreeNode 12 85 13 [1,4,0,12,6,10,8,3,0,7,2] [] [] t175825 = true := by
  decide +kernel
def t175824 : CertTree := (.conflictDup 1 3 4 6)
theorem t175824_ok : checkTreeNode 12 85 13 [1,4,12,0,6,10,8,3,0,7,2] [] [] t175824 = true := by
  decide +kernel
def t175823 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175823_ok : checkTreeNode 12 85 13 [1,4,0,0,6,10,8,3,0,7,2] [12] [] t175823 = true := by
  decide +kernel
def t175822 : CertTree := (.branch false t196119 [(2,t196120),(5,t196121)])
theorem t175822_ok : checkTreeNode 12 85 13 [1,4,0,10,6,0,8,3,12,7,2] [] [] t175822 = true := by
  dsimp only [t175822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196119_ok,t196120_ok,t196121_ok]
  decide +kernel
def t175821 : CertTree := (.branch false t196116 [(2,t196117),(8,t196118)])
theorem t175821_ok : checkTreeNode 12 85 13 [1,4,0,10,6,12,8,3,0,7,2] [] [] t175821 = true := by
  dsimp only [t175821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196116_ok,t196117_ok,t196118_ok]
  decide +kernel
def t175820 : CertTree := (.conflictDup 1 3 3 5)
theorem t175820_ok : checkTreeNode 12 85 13 [1,4,12,10,6,0,8,3,0,7,2] [] [] t175820 = true := by
  decide +kernel
def t175819 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175819_ok : checkTreeNode 12 85 13 [1,4,0,10,6,0,8,3,0,7,2] [12] [] t175819 = true := by
  decide +kernel
def t175818 : CertTree := (.conflictDup 0 3 7 9)
theorem t175818_ok : checkTreeNode 12 85 13 [1,4,10,0,6,0,8,3,12,7,2] [] [] t175818 = true := by
  decide +kernel
def t175817 : CertTree := (.branch false t196113 [(3,t196114),(8,t196115)])
theorem t175817_ok : checkTreeNode 12 85 13 [1,4,10,0,6,12,8,3,0,7,2] [] [] t175817 = true := by
  dsimp only [t175817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196113_ok,t196114_ok,t196115_ok]
  decide +kernel
def t175816 : CertTree := (.branch false t196110 [(5,t196111),(8,t196112)])
theorem t175816_ok : checkTreeNode 12 85 13 [1,4,10,12,6,0,8,3,0,7,2] [] [] t175816 = true := by
  dsimp only [t175816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196110_ok,t196111_ok,t196112_ok]
  decide +kernel
def t175815 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175815_ok : checkTreeNode 12 85 13 [1,4,10,0,6,0,8,3,0,7,2] [12] [] t175815 = true := by
  decide +kernel
def t175814 : CertTree := (.conflictDup 5 8 8 11)
theorem t175814_ok : checkTreeNode 12 85 13 [1,4,0,11,6,8,10,3,12,7,2] [] [] t175814 = true := by
  decide +kernel
def t175813 : CertTree := (.conflictDup 1 4 4 8)
theorem t175813_ok : checkTreeNode 12 85 13 [1,4,12,11,6,8,10,3,0,7,2] [] [] t175813 = true := by
  decide +kernel
def t175812 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175812_ok : checkTreeNode 12 85 13 [1,4,0,11,6,8,10,3,0,7,2] [12] [] t175812 = true := by
  decide +kernel
def t175811 : CertTree := (.conflictDup 5 8 8 11)
theorem t175811_ok : checkTreeNode 12 85 13 [1,4,11,0,6,8,10,3,12,7,2] [] [] t175811 = true := by
  decide +kernel
def t175810 : CertTree := (.conflictDup 3 5 5 7)
theorem t175810_ok : checkTreeNode 12 85 13 [1,4,11,12,6,8,10,3,0,7,2] [] [] t175810 = true := by
  decide +kernel
def t175809 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t175809_ok : checkTreeNode 12 85 13 [1,4,11,0,6,8,10,3,0,7,2] [12] [] t175809 = true := by
  decide +kernel
def t175808 : CertTree := (.conflictDup 5 7 8 11)
theorem t175808_ok : checkTreeNode 12 85 13 [1,4,0,8,6,11,10,3,12,7,2] [] [] t175808 = true := by
  decide +kernel
def t175807 : CertTree := (.conflictDup 1 4 5 8)
theorem t175807_ok : checkTreeNode 12 85 13 [1,4,12,8,6,11,10,3,0,7,2] [] [] t175807 = true := by
  decide +kernel
def t175806 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175806_ok : checkTreeNode 12 85 13 [1,4,0,8,6,11,10,3,0,7,2] [12] [] t175806 = true := by
  decide +kernel
def t175805 : CertTree := (.conflictDup 2 4 8 10)
theorem t175805_ok : checkTreeNode 12 85 13 [1,4,11,8,6,0,10,3,12,7,2] [] [] t175805 = true := by
  decide +kernel
def t175804 : CertTree := (.conflictDup 2 5 5 8)
theorem t175804_ok : checkTreeNode 12 85 13 [1,4,11,8,6,12,10,3,0,7,2] [] [] t175804 = true := by
  decide +kernel
def t175803 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t175803_ok : checkTreeNode 12 85 13 [1,4,11,8,6,0,10,3,0,7,2] [12] [] t175803 = true := by
  decide +kernel
def t175802 : CertTree := (.advance 0 3 t196109)
theorem t175802_ok : checkTreeNode 12 85 13 [1,4,8,0,6,10,0,3,11,7,2] [] [] t175802 = true := by
  dsimp only [t175802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196109_ok]
  decide +kernel
def t175801 : CertTree := (.advance 0 3 t196108)
theorem t175801_ok : checkTreeNode 12 85 13 [1,4,8,0,6,10,11,3,0,7,2] [] [] t175801 = true := by
  dsimp only [t175801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196108_ok]
  decide +kernel
def t175800 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t175800_ok : checkTreeNode 12 85 13 [1,4,0,0,6,8,12,3,7,9,2] [] [] t175800 = true := by
  decide +kernel
def t175799 : CertTree := (.conflictDup 3 5 8 11)
theorem t175799_ok : checkTreeNode 12 85 13 [1,4,0,12,6,8,0,3,7,9,2] [] [] t175799 = true := by
  decide +kernel
def t175798 : CertTree := (.conflictDup 1 3 8 10)
theorem t175798_ok : checkTreeNode 12 85 13 [1,4,12,0,6,8,0,3,7,9,2] [] [] t175798 = true := by
  decide +kernel
def t175797 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t175797_ok : checkTreeNode 12 85 13 [1,4,0,0,6,8,0,3,7,9,2] [12] [] t175797 = true := by
  decide +kernel
def t175796 : CertTree := (.branch false t196105 [(2,t196106),(5,t196107)])
theorem t175796_ok : checkTreeNode 12 85 13 [1,4,0,8,6,0,12,3,7,9,2] [] [] t175796 = true := by
  dsimp only [t175796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196105_ok,t196106_ok,t196107_ok]
  decide +kernel
def t175795 : CertTree := (.conflictDup 4 6 8 11)
theorem t175795_ok : checkTreeNode 12 85 13 [1,4,0,8,6,12,0,3,7,9,2] [] [] t175795 = true := by
  decide +kernel
def t175794 : CertTree := (.conflictDup 1 3 8 10)
theorem t175794_ok : checkTreeNode 12 85 13 [1,4,12,8,6,0,0,3,7,9,2] [] [] t175794 = true := by
  decide +kernel
def t175793 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t175793_ok : checkTreeNode 12 85 13 [1,4,0,8,6,0,0,3,7,9,2] [12] [] t175793 = true := by
  decide +kernel
def t175792 : CertTree := (.conflictDup 4 7 8 10)
theorem t175792_ok : checkTreeNode 12 85 13 [1,4,0,0,6,8,7,3,12,9,2] [] [] t175792 = true := by
  decide +kernel
def t175791 : CertTree := (.conflictDup 3 5 5 8)
theorem t175791_ok : checkTreeNode 12 85 13 [1,4,0,12,6,8,7,3,0,9,2] [] [] t175791 = true := by
  decide +kernel
def t175790 : CertTree := (.dual 2 [(1,p 0x4c94a02908)] [])
theorem t175790_ok : checkTreeNode 12 85 13 [1,4,12,0,6,8,7,3,0,9,2] [] [] t175790 = true := by
  decide +kernel
def t175789 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175789_ok : checkTreeNode 12 85 13 [1,4,0,0,6,8,7,3,0,9,2] [12] [] t175789 = true := by
  decide +kernel
def t175788 : CertTree := (.advance 4 6 t196104)
theorem t175788_ok : checkTreeNode 12 85 13 [1,4,0,11,6,7,9,3,0,8,2] [] [] t175788 = true := by
  dsimp only [t175788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196104_ok]
  decide +kernel
def t175787 : CertTree := (.conflictDup 3 6 8 11)
theorem t175787_ok : checkTreeNode 12 85 13 [1,4,0,9,6,7,11,3,12,8,2] [] [] t175787 = true := by
  decide +kernel
def t175786 : CertTree := (.conflictDup 2 4 5 8)
theorem t175786_ok : checkTreeNode 12 85 13 [1,4,12,9,6,7,11,3,0,8,2] [] [] t175786 = true := by
  decide +kernel
def t175785 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175785_ok : checkTreeNode 12 85 13 [1,4,0,9,6,7,11,3,0,8,2] [12] [] t175785 = true := by
  decide +kernel
def t175784 : CertTree := (.advance 4 6 t196103)
theorem t175784_ok : checkTreeNode 12 85 13 [1,4,0,9,6,7,0,3,8,10,2] [] [] t175784 = true := by
  dsimp only [t175784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196103_ok]
  decide +kernel
def t175783 : CertTree := (.advance 3 5 t196102)
theorem t175783_ok : checkTreeNode 12 85 13 [1,4,0,7,6,0,11,3,9,8,2] [] [] t175783 = true := by
  dsimp only [t175783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196102_ok]
  decide +kernel
def t175782 : CertTree := (.advance 3 5 t196101)
theorem t175782_ok : checkTreeNode 12 85 13 [1,4,0,7,6,0,9,3,11,8,2] [] [] t175782 = true := by
  dsimp only [t175782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196101_ok]
  decide +kernel
def t175781 : CertTree := (.advance 3 5 t196100)
theorem t175781_ok : checkTreeNode 12 85 13 [1,4,0,7,6,11,9,3,0,8,2] [] [] t175781 = true := by
  dsimp only [t175781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196100_ok]
  decide +kernel
def t175780 : CertTree := (.conflictDup 3 6 8 11)
theorem t175780_ok : checkTreeNode 12 85 13 [1,4,0,7,6,9,11,3,12,8,2] [] [] t175780 = true := by
  decide +kernel
def t175779 : CertTree := (.conflictDup 1 4 5 8)
theorem t175779_ok : checkTreeNode 12 85 13 [1,4,12,7,6,9,11,3,0,8,2] [] [] t175779 = true := by
  decide +kernel
def t175778 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175778_ok : checkTreeNode 12 85 13 [1,4,0,7,6,9,11,3,0,8,2] [12] [] t175778 = true := by
  decide +kernel
def t175777 : CertTree := (.advance 3 5 t196099)
theorem t175777_ok : checkTreeNode 12 85 13 [1,4,0,7,6,9,0,3,8,10,2] [] [] t175777 = true := by
  dsimp only [t175777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196099_ok]
  decide +kernel
def t142176 : CertTree := (.branch false t175823 [(2,t175824),(3,t175825),(8,t175826)])
theorem t142176_ok : checkTreeNode 12 85 12 [1,4,0,0,6,10,8,3,0,7,2] [] [] t142176 = true := by
  dsimp only [t142176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175823_ok,t175824_ok,t175825_ok,t175826_ok]
  decide +kernel
def t142175 : CertTree := (.branch false t175819 [(2,t175820),(5,t175821),(8,t175822)])
theorem t142175_ok : checkTreeNode 12 85 12 [1,4,0,10,6,0,8,3,0,7,2] [] [] t142175 = true := by
  dsimp only [t142175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175819_ok,t175820_ok,t175821_ok,t175822_ok]
  decide +kernel
def t142174 : CertTree := (.branch false t175815 [(3,t175816),(5,t175817),(8,t175818)])
theorem t142174_ok : checkTreeNode 12 85 12 [1,4,10,0,6,0,8,3,0,7,2] [] [] t142174 = true := by
  dsimp only [t142174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175815_ok,t175816_ok,t175817_ok,t175818_ok]
  decide +kernel
def t142173 : CertTree := (.conflictDup 5 7 8 11)
theorem t142173_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,11,3,10,7,2] [] [] t142173 = true := by
  decide +kernel
def t142172 : CertTree := (.conflictDup 3 5 8 10)
theorem t142172_ok : checkTreeNode 12 85 12 [1,4,0,11,6,8,0,3,10,7,2] [] [] t142172 = true := by
  decide +kernel
def t142171 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t142171_ok : checkTreeNode 12 85 12 [1,4,11,0,6,8,0,3,10,7,2] [] [] t142171 = true := by
  decide +kernel
def t142170 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142170_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,0,3,10,7,2] [11] [] t142170 = true := by
  decide +kernel
def t142169 : CertTree := (.conflictDup 5 7 8 10)
theorem t142169_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,10,3,11,7,2] [] [] t142169 = true := by
  decide +kernel
def t142168 : CertTree := (.branch false t175812 [(2,t175813),(8,t175814)])
theorem t142168_ok : checkTreeNode 12 85 12 [1,4,0,11,6,8,10,3,0,7,2] [] [] t142168 = true := by
  dsimp only [t142168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175812_ok,t175813_ok,t175814_ok]
  decide +kernel
def t142167 : CertTree := (.branch false t175809 [(3,t175810),(8,t175811)])
theorem t142167_ok : checkTreeNode 12 85 12 [1,4,11,0,6,8,10,3,0,7,2] [] [] t142167 = true := by
  dsimp only [t142167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175809_ok,t175810_ok,t175811_ok]
  decide +kernel
def t142166 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142166_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,10,3,0,7,2] [11] [] t142166 = true := by
  decide +kernel
def t142165 : CertTree := (.conflictDup 4 6 7 9)
theorem t142165_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,0,3,11,7,2] [] [] t142165 = true := by
  decide +kernel
def t142164 : CertTree := (.conflictDup 4 6 6 8)
theorem t142164_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,11,3,0,7,2] [] [] t142164 = true := by
  decide +kernel
def t142163 : CertTree := (.conflictDup 0 3 3 5)
theorem t142163_ok : checkTreeNode 12 85 12 [1,4,11,10,6,8,0,3,0,7,2] [] [] t142163 = true := by
  decide +kernel
def t142162 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142162_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,0,3,0,7,2] [11] [] t142162 = true := by
  decide +kernel
def t142161 : CertTree := (.conflictDup 3 5 6 8)
theorem t142161_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,11,3,10,7,2] [] [] t142161 = true := by
  decide +kernel
def t142160 : CertTree := (.conflictDup 4 6 8 10)
theorem t142160_ok : checkTreeNode 12 85 12 [1,4,0,8,6,11,0,3,10,7,2] [] [] t142160 = true := by
  decide +kernel
def t142159 : CertTree := (.conflictDup 2 4 8 11)
theorem t142159_ok : checkTreeNode 12 85 12 [1,4,11,8,6,0,0,3,10,7,2] [] [] t142159 = true := by
  decide +kernel
def t142158 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142158_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,0,3,10,7,2] [11] [] t142158 = true := by
  decide +kernel
def t142157 : CertTree := (.conflictDup 3 5 7 9)
theorem t142157_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,10,3,11,7,2] [] [] t142157 = true := by
  decide +kernel
def t142156 : CertTree := (.branch false t175806 [(2,t175807),(8,t175808)])
theorem t142156_ok : checkTreeNode 12 85 12 [1,4,0,8,6,11,10,3,0,7,2] [] [] t142156 = true := by
  dsimp only [t142156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175806_ok,t175807_ok,t175808_ok]
  decide +kernel
def t142155 : CertTree := (.branch false t175803 [(5,t175804),(8,t175805)])
theorem t142155_ok : checkTreeNode 12 85 12 [1,4,11,8,6,0,10,3,0,7,2] [] [] t142155 = true := by
  dsimp only [t142155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175803_ok,t175804_ok,t175805_ok]
  decide +kernel
def t142154 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142154_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,10,3,0,7,2] [11] [] t142154 = true := by
  decide +kernel
def t142153 : CertTree := (.conflictDup 3 5 7 9)
theorem t142153_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,0,3,11,7,2] [] [] t142153 = true := by
  decide +kernel
def t142152 : CertTree := (.conflictDup 3 5 6 8)
theorem t142152_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,11,3,0,7,2] [] [] t142152 = true := by
  decide +kernel
def t142151 : CertTree := (.conflictDup 0 3 4 6)
theorem t142151_ok : checkTreeNode 12 85 12 [1,4,11,8,6,10,0,3,0,7,2] [] [] t142151 = true := by
  decide +kernel
def t142150 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142150_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,0,3,0,7,2] [11] [] t142150 = true := by
  decide +kernel
def t142149 : CertTree := (.advance 1 3 t175802)
theorem t142149_ok : checkTreeNode 12 85 12 [1,4,8,0,6,10,0,3,11,7,2] [] [] t142149 = true := by
  dsimp only [t142149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175802_ok]
  decide +kernel
def t142148 : CertTree := (.advance 1 3 t175801)
theorem t142148_ok : checkTreeNode 12 85 12 [1,4,8,0,6,10,11,3,0,7,2] [] [] t142148 = true := by
  dsimp only [t142148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175801_ok]
  decide +kernel
def t142147 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t142147_ok : checkTreeNode 12 85 12 [1,4,8,11,6,10,0,3,0,7,2] [] [] t142147 = true := by
  decide +kernel
def t142146 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142146_ok : checkTreeNode 12 85 12 [1,4,8,0,6,10,0,3,0,7,2] [11] [] t142146 = true := by
  decide +kernel
def t142145 : CertTree := (.branch false t175797 [(2,t175798),(3,t175799),(6,t175800)])
theorem t142145_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,0,3,7,9,2] [] [] t142145 = true := by
  dsimp only [t142145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175797_ok,t175798_ok,t175799_ok,t175800_ok]
  decide +kernel
def t142144 : CertTree := (.conflictDup 3 6 7 11)
theorem t142144_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,0,3,7,11,2] [] [] t142144 = true := by
  decide +kernel
def t142143 : CertTree := (.conflictDup 4 6 6 8)
theorem t142143_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,11,3,7,0,2] [] [] t142143 = true := by
  decide +kernel
def t142142 : CertTree := (.conflictDup 1 3 3 5)
theorem t142142_ok : checkTreeNode 12 85 12 [1,4,11,9,6,8,0,3,7,0,2] [] [] t142142 = true := by
  decide +kernel
def t142141 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142141_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,0,3,7,0,2] [11] [] t142141 = true := by
  decide +kernel
def t142140 : CertTree := (.branch false t175793 [(2,t175794),(5,t175795),(6,t175796)])
theorem t142140_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,0,3,7,9,2] [] [] t142140 = true := by
  dsimp only [t142140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175793_ok,t175794_ok,t175795_ok,t175796_ok]
  decide +kernel
def t142139 : CertTree := (.conflictDup 3 6 7 11)
theorem t142139_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,0,3,7,11,2] [] [] t142139 = true := by
  decide +kernel
def t142138 : CertTree := (.conflictDup 3 5 6 8)
theorem t142138_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,11,3,7,0,2] [] [] t142138 = true := by
  decide +kernel
def t142137 : CertTree := (.conflictDup 1 3 4 6)
theorem t142137_ok : checkTreeNode 12 85 12 [1,4,11,8,6,9,0,3,7,0,2] [] [] t142137 = true := by
  decide +kernel
def t142136 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142136_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,0,3,7,0,2] [11] [] t142136 = true := by
  decide +kernel
def t142135 : CertTree := (.conflictDup 0 3 9 11)
theorem t142135_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,0,3,7,11,2] [] [] t142135 = true := by
  decide +kernel
def t142134 : CertTree := (.dual 9998 [(714,p 0xb96a48b52068c41852082902),(2857,p 0xb5282108)] [])
theorem t142134_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,11,3,7,0,2] [] [] t142134 = true := by
  decide +kernel
def t142133 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t142133_ok : checkTreeNode 12 85 12 [1,4,8,11,6,9,0,3,7,0,2] [] [] t142133 = true := by
  decide +kernel
def t142132 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142132_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,0,3,7,0,2] [11] [] t142132 = true := by
  decide +kernel
def t142131 : CertTree := (.branch false t175789 [(2,t175790),(3,t175791),(8,t175792)])
theorem t142131_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,7,3,0,9,2] [] [] t142131 = true := by
  dsimp only [t142131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175789_ok,t175790_ok,t175791_ok,t175792_ok]
  decide +kernel
def t142130 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t142130_ok : checkTreeNode 12 85 12 [1,4,0,0,6,7,11,3,9,8,2] [] [] t142130 = true := by
  decide +kernel
def t142129 : CertTree := (.conflictDup 3 5 8 10)
theorem t142129_ok : checkTreeNode 12 85 12 [1,4,0,11,6,7,0,3,9,8,2] [] [] t142129 = true := by
  decide +kernel
def t142128 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t142128_ok : checkTreeNode 12 85 12 [1,4,11,0,6,7,0,3,9,8,2] [] [] t142128 = true := by
  decide +kernel
def t142127 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142127_ok : checkTreeNode 12 85 12 [1,4,0,0,6,7,0,3,9,8,2] [11] [] t142127 = true := by
  decide +kernel
def t142126 : CertTree := (.conflictDup 5 8 8 10)
theorem t142126_ok : checkTreeNode 12 85 12 [1,4,0,0,6,7,9,3,11,8,2] [] [] t142126 = true := by
  decide +kernel
def t142125 : CertTree := (.advance 6 8 t175788)
theorem t142125_ok : checkTreeNode 12 85 12 [1,4,0,11,6,7,9,3,0,8,2] [] [] t142125 = true := by
  dsimp only [t142125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175788_ok]
  decide +kernel
def t142124 : CertTree := (.conflictDup 0 3 5 7)
theorem t142124_ok : checkTreeNode 12 85 12 [1,4,11,0,6,7,9,3,0,8,2] [] [] t142124 = true := by
  decide +kernel
def t142123 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142123_ok : checkTreeNode 12 85 12 [1,4,0,0,6,7,9,3,0,8,2] [11] [] t142123 = true := by
  decide +kernel
def t142122 : CertTree := (.conflictDup 3 6 7 10)
theorem t142122_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,0,3,11,8,2] [] [] t142122 = true := by
  decide +kernel
def t142121 : CertTree := (.branch false t175785 [(2,t175786),(8,t175787)])
theorem t142121_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,11,3,0,8,2] [] [] t142121 = true := by
  dsimp only [t142121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175785_ok,t175786_ok,t175787_ok]
  decide +kernel
def t142120 : CertTree := (.conflictDup 1 3 3 5)
theorem t142120_ok : checkTreeNode 12 85 12 [1,4,11,9,6,7,0,3,0,8,2] [] [] t142120 = true := by
  decide +kernel
def t142119 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142119_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,0,3,0,8,2] [11] [] t142119 = true := by
  decide +kernel
def t142118 : CertTree := (.advance 9 11 t175784)
theorem t142118_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,0,3,8,10,2] [] [] t142118 = true := by
  dsimp only [t142118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175784_ok]
  decide +kernel
def t142117 : CertTree := (.advance 7 9 t175783)
theorem t142117_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,11,3,9,8,2] [] [] t142117 = true := by
  dsimp only [t142117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175783_ok]
  decide +kernel
def t142116 : CertTree := (.conflictDup 4 6 8 10)
theorem t142116_ok : checkTreeNode 12 85 12 [1,4,0,7,6,11,0,3,9,8,2] [] [] t142116 = true := by
  decide +kernel
def t142115 : CertTree := (.conflictDup 1 4 7 11)
theorem t142115_ok : checkTreeNode 12 85 12 [1,4,11,7,6,0,0,3,9,8,2] [] [] t142115 = true := by
  decide +kernel
def t142114 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142114_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,0,3,9,8,2] [11] [] t142114 = true := by
  decide +kernel
def t142113 : CertTree := (.advance 6 8 t175782)
theorem t142113_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,9,3,11,8,2] [] [] t142113 = true := by
  dsimp only [t142113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175782_ok]
  decide +kernel
def t142112 : CertTree := (.advance 6 8 t175781)
theorem t142112_ok : checkTreeNode 12 85 12 [1,4,0,7,6,11,9,3,0,8,2] [] [] t142112 = true := by
  dsimp only [t142112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175781_ok]
  decide +kernel
def t142111 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t142111_ok : checkTreeNode 12 85 12 [1,4,11,7,6,0,9,3,0,8,2] [] [] t142111 = true := by
  decide +kernel
def t142110 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142110_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,9,3,0,8,2] [11] [] t142110 = true := by
  decide +kernel
def t142109 : CertTree := (.conflictDup 3 6 7 10)
theorem t142109_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,0,3,11,8,2] [] [] t142109 = true := by
  decide +kernel
def t142108 : CertTree := (.branch false t175778 [(2,t175779),(8,t175780)])
theorem t142108_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,11,3,0,8,2] [] [] t142108 = true := by
  dsimp only [t142108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175778_ok,t175779_ok,t175780_ok]
  decide +kernel
def t142107 : CertTree := (.conflictDup 1 3 4 6)
theorem t142107_ok : checkTreeNode 12 85 12 [1,4,11,7,6,9,0,3,0,8,2] [] [] t142107 = true := by
  decide +kernel
def t142106 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142106_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,0,3,0,8,2] [11] [] t142106 = true := by
  decide +kernel
def t142105 : CertTree := (.advance 9 11 t175777)
theorem t142105_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,0,3,8,10,2] [] [] t142105 = true := by
  dsimp only [t142105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175777_ok]
  decide +kernel
def t103205 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t103205_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,8,3,10,7,2] [] [] t103205 = true := by
  decide +kernel
def t103204 : CertTree := (.advance 6 8 t142176)
theorem t103204_ok : checkTreeNode 12 85 11 [1,4,0,0,6,10,8,3,0,7,2] [] [] t103204 = true := by
  dsimp only [t103204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142176_ok]
  decide +kernel
def t103203 : CertTree := (.advance 6 8 t142175)
theorem t103203_ok : checkTreeNode 12 85 11 [1,4,0,10,6,0,8,3,0,7,2] [] [] t103203 = true := by
  dsimp only [t103203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142175_ok]
  decide +kernel
def t103202 : CertTree := (.advance 6 8 t142174)
theorem t103202_ok : checkTreeNode 12 85 11 [1,4,10,0,6,0,8,3,0,7,2] [] [] t103202 = true := by
  dsimp only [t103202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142174_ok]
  decide +kernel
def t103201 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t103201_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,8,3,0,7,2] [10] [] t103201 = true := by
  decide +kernel
def t103200 : CertTree := (.branch false t142170 [(2,t142171),(3,t142172),(6,t142173)])
theorem t103200_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,0,3,10,7,2] [] [] t103200 = true := by
  dsimp only [t103200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142170_ok,t142171_ok,t142172_ok,t142173_ok]
  decide +kernel
def t103199 : CertTree := (.branch false t142166 [(2,t142167),(3,t142168),(8,t142169)])
theorem t103199_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,10,3,0,7,2] [] [] t103199 = true := by
  dsimp only [t103199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142166_ok,t142167_ok,t142168_ok,t142169_ok]
  decide +kernel
def t103198 : CertTree := (.branch false t142162 [(2,t142163),(6,t142164),(8,t142165)])
theorem t103198_ok : checkTreeNode 12 85 11 [1,4,0,10,6,8,0,3,0,7,2] [] [] t103198 = true := by
  dsimp only [t103198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142162_ok,t142163_ok,t142164_ok,t142165_ok]
  decide +kernel
def t103197 : CertTree := (.conflictDup 1 3 4 6)
theorem t103197_ok : checkTreeNode 12 85 11 [1,4,10,0,6,8,0,3,0,7,2] [] [] t103197 = true := by
  decide +kernel
def t103196 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103196_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,0,3,0,7,2] [10] [] t103196 = true := by
  decide +kernel
def t103195 : CertTree := (.branch false t142158 [(2,t142159),(5,t142160),(6,t142161)])
theorem t103195_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,0,3,10,7,2] [] [] t103195 = true := by
  dsimp only [t103195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142158_ok,t142159_ok,t142160_ok,t142161_ok]
  decide +kernel
def t103194 : CertTree := (.branch false t142154 [(2,t142155),(5,t142156),(8,t142157)])
theorem t103194_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,10,3,0,7,2] [] [] t103194 = true := by
  dsimp only [t103194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142154_ok,t142155_ok,t142156_ok,t142157_ok]
  decide +kernel
def t103193 : CertTree := (.branch false t142150 [(2,t142151),(6,t142152),(8,t142153)])
theorem t103193_ok : checkTreeNode 12 85 11 [1,4,0,8,6,10,0,3,0,7,2] [] [] t103193 = true := by
  dsimp only [t103193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142150_ok,t142151_ok,t142152_ok,t142153_ok]
  decide +kernel
def t103192 : CertTree := (.conflictDup 1 3 3 5)
theorem t103192_ok : checkTreeNode 12 85 11 [1,4,10,8,6,0,0,3,0,7,2] [] [] t103192 = true := by
  decide +kernel
def t103191 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103191_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,0,3,0,7,2] [10] [] t103191 = true := by
  decide +kernel
def t103190 : CertTree := (.conflictDup 0 3 7 9)
theorem t103190_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,0,3,10,7,2] [] [] t103190 = true := by
  decide +kernel
def t103189 : CertTree := (.conflictDup 0 3 6 8)
theorem t103189_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,10,3,0,7,2] [] [] t103189 = true := by
  decide +kernel
def t103188 : CertTree := (.branch false t142146 [(3,t142147),(6,t142148),(8,t142149)])
theorem t103188_ok : checkTreeNode 12 85 11 [1,4,8,0,6,10,0,3,0,7,2] [] [] t103188 = true := by
  dsimp only [t103188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142146_ok,t142147_ok,t142148_ok,t142149_ok]
  decide +kernel
def t103187 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t103187_ok : checkTreeNode 12 85 11 [1,4,8,10,6,0,0,3,0,7,2] [] [] t103187 = true := by
  decide +kernel
def t103186 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103186_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,0,3,0,7,2] [10] [] t103186 = true := by
  decide +kernel
def t103185 : CertTree := (.advance 9 11 t142145)
theorem t103185_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,0,3,7,9,2] [] [] t103185 = true := by
  dsimp only [t103185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142145_ok]
  decide +kernel
def t103184 : CertTree := (.branch false t142141 [(2,t142142),(6,t142143),(9,t142144)])
theorem t103184_ok : checkTreeNode 12 85 11 [1,4,0,9,6,8,0,3,7,0,2] [] [] t103184 = true := by
  dsimp only [t103184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142141_ok,t142142_ok,t142143_ok,t142144_ok]
  decide +kernel
def t103183 : CertTree := (.advance 9 11 t142140)
theorem t103183_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,0,3,7,9,2] [] [] t103183 = true := by
  dsimp only [t103183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142140_ok]
  decide +kernel
def t103182 : CertTree := (.branch false t142136 [(2,t142137),(6,t142138),(9,t142139)])
theorem t103182_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,0,3,7,0,2] [] [] t103182 = true := by
  dsimp only [t103182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142136_ok,t142137_ok,t142138_ok,t142139_ok]
  decide +kernel
def t103181 : CertTree := (.branch false t142132 [(3,t142133),(6,t142134),(9,t142135)])
theorem t103181_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,0,3,7,0,2] [] [] t103181 = true := by
  dsimp only [t103181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142132_ok,t142133_ok,t142134_ok,t142135_ok]
  decide +kernel
def t103180 : CertTree := (.advance 9 11 t142131)
theorem t103180_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,7,3,0,9,2] [] [] t103180 = true := by
  dsimp only [t103180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142131_ok]
  decide +kernel
def t103179 : CertTree := (.branch false t142127 [(2,t142128),(3,t142129),(6,t142130)])
theorem t103179_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,0,3,9,8,2] [] [] t103179 = true := by
  dsimp only [t103179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142127_ok,t142128_ok,t142129_ok,t142130_ok]
  decide +kernel
def t103178 : CertTree := (.branch false t142123 [(2,t142124),(3,t142125),(8,t142126)])
theorem t103178_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,9,3,0,8,2] [] [] t103178 = true := by
  dsimp only [t103178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142123_ok,t142124_ok,t142125_ok,t142126_ok]
  decide +kernel
def t103177 : CertTree := (.branch false t142119 [(2,t142120),(6,t142121),(8,t142122)])
theorem t103177_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,3,0,8,2] [] [] t103177 = true := by
  dsimp only [t103177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142119_ok,t142120_ok,t142121_ok,t142122_ok]
  decide +kernel
def t103176 : CertTree := (.advance 7 9 t142118)
theorem t103176_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,3,8,10,2] [] [] t103176 = true := by
  dsimp only [t103176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142118_ok]
  decide +kernel
def t103175 : CertTree := (.conflictDup 4 6 6 8)
theorem t103175_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,10,3,8,0,2] [] [] t103175 = true := by
  decide +kernel
def t103174 : CertTree := (.conflictDup 0 3 3 5)
theorem t103174_ok : checkTreeNode 12 85 11 [1,4,10,9,6,7,0,3,8,0,2] [] [] t103174 = true := by
  decide +kernel
def t103173 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103173_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,3,8,0,2] [10] [] t103173 = true := by
  decide +kernel
def t103172 : CertTree := (.conflictDup 3 6 8 11)
theorem t103172_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,3,10,9,2] [] [] t103172 = true := by
  decide +kernel
def t103171 : CertTree := (.conflictDup 4 6 6 8)
theorem t103171_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,10,3,0,9,2] [] [] t103171 = true := by
  decide +kernel
def t103170 : CertTree := (.conflictDup 1 3 3 5)
theorem t103170_ok : checkTreeNode 12 85 11 [1,4,10,8,6,7,0,3,0,9,2] [] [] t103170 = true := by
  decide +kernel
def t103169 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103169_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,3,0,9,2] [10] [] t103169 = true := by
  decide +kernel
def t103168 : CertTree := (.conflictDup 7 9 9 11)
theorem t103168_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,3,9,10,2] [] [] t103168 = true := by
  decide +kernel
def t103167 : CertTree := (.conflictDup 4 6 6 8)
theorem t103167_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,10,3,9,0,2] [] [] t103167 = true := by
  decide +kernel
def t103166 : CertTree := (.conflictDup 1 3 3 5)
theorem t103166_ok : checkTreeNode 12 85 11 [1,4,10,8,6,7,0,3,9,0,2] [] [] t103166 = true := by
  decide +kernel
def t103165 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103165_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,3,9,0,2] [10] [] t103165 = true := by
  decide +kernel
def t103164 : CertTree := (.branch false t142114 [(2,t142115),(5,t142116),(6,t142117)])
theorem t103164_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,0,3,9,8,2] [] [] t103164 = true := by
  dsimp only [t103164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142114_ok,t142115_ok,t142116_ok,t142117_ok]
  decide +kernel
def t103163 : CertTree := (.branch false t142110 [(2,t142111),(5,t142112),(8,t142113)])
theorem t103163_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,9,3,0,8,2] [] [] t103163 = true := by
  dsimp only [t103163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142110_ok,t142111_ok,t142112_ok,t142113_ok]
  decide +kernel
def t103162 : CertTree := (.branch false t142106 [(2,t142107),(6,t142108),(8,t142109)])
theorem t103162_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,3,0,8,2] [] [] t103162 = true := by
  dsimp only [t103162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142106_ok,t142107_ok,t142108_ok,t142109_ok]
  decide +kernel
def t103161 : CertTree := (.advance 7 9 t142105)
theorem t103161_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,3,8,10,2] [] [] t103161 = true := by
  dsimp only [t103161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142105_ok]
  decide +kernel
def t103160 : CertTree := (.conflictDup 3 5 6 8)
theorem t103160_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,10,3,8,0,2] [] [] t103160 = true := by
  decide +kernel
def t103159 : CertTree := (.conflictDup 0 3 4 6)
theorem t103159_ok : checkTreeNode 12 85 11 [1,4,10,7,6,9,0,3,8,0,2] [] [] t103159 = true := by
  decide +kernel
def t103158 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103158_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,3,8,0,2] [10] [] t103158 = true := by
  decide +kernel
def t103157 : CertTree := (.conflictDup 3 6 8 11)
theorem t103157_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,3,10,9,2] [] [] t103157 = true := by
  decide +kernel
def t103156 : CertTree := (.conflictDup 3 5 6 8)
theorem t103156_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,10,3,0,9,2] [] [] t103156 = true := by
  decide +kernel
def t103155 : CertTree := (.conflictDup 1 3 4 6)
theorem t103155_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,0,3,0,9,2] [] [] t103155 = true := by
  decide +kernel
def t103154 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103154_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,3,0,9,2] [10] [] t103154 = true := by
  decide +kernel
def t103153 : CertTree := (.conflictDup 7 9 9 11)
theorem t103153_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,3,9,10,2] [] [] t103153 = true := by
  decide +kernel
def t103152 : CertTree := (.conflictDup 3 5 6 8)
theorem t103152_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,10,3,9,0,2] [] [] t103152 = true := by
  decide +kernel
def t103151 : CertTree := (.conflictDup 1 3 4 6)
theorem t103151_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,0,3,9,0,2] [] [] t103151 = true := by
  decide +kernel
def t103150 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103150_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,3,9,0,2] [10] [] t103150 = true := by
  decide +kernel
def t65269 : CertTree := (.branch false t103201 [(2,t103202),(3,t103203),(5,t103204),(8,t103205)])
theorem t65269_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,8,3,0,7,2] [] [] t65269 = true := by
  dsimp only [t65269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103201_ok,t103202_ok,t103203_ok,t103204_ok,t103205_ok]
  decide +kernel
def t65268 : CertTree := (.branch false t103196 [(2,t103197),(3,t103198),(6,t103199),(8,t103200)])
theorem t65268_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,3,0,7,2] [] [] t65268 = true := by
  dsimp only [t65268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103196_ok,t103197_ok,t103198_ok,t103199_ok,t103200_ok]
  decide +kernel
def t65267 : CertTree := (.branch false t103191 [(2,t103192),(5,t103193),(6,t103194),(8,t103195)])
theorem t65267_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,3,0,7,2] [] [] t65267 = true := by
  dsimp only [t65267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103191_ok,t103192_ok,t103193_ok,t103194_ok,t103195_ok]
  decide +kernel
def t65266 : CertTree := (.branch false t103186 [(3,t103187),(5,t103188),(6,t103189),(8,t103190)])
theorem t65266_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,0,3,0,7,2] [] [] t65266 = true := by
  dsimp only [t65266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103186_ok,t103187_ok,t103188_ok,t103189_ok,t103190_ok]
  decide +kernel
def t65265 : CertTree := (.advance 7 9 t103185)
theorem t65265_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,3,7,9,2] [] [] t65265 = true := by
  dsimp only [t65265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103185_ok]
  decide +kernel
def t65264 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t65264_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,9,3,7,0,2] [] [] t65264 = true := by
  decide +kernel
def t65263 : CertTree := (.advance 7 9 t103184)
theorem t65263_ok : checkTreeNode 12 85 10 [1,4,0,9,6,8,0,3,7,0,2] [] [] t65263 = true := by
  dsimp only [t65263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103184_ok]
  decide +kernel
def t65262 : CertTree := (.conflictDup 0 3 4 6)
theorem t65262_ok : checkTreeNode 12 85 10 [1,4,9,0,6,8,0,3,7,0,2] [] [] t65262 = true := by
  decide +kernel
def t65261 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t65261_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,3,7,0,2] [9] [] t65261 = true := by
  decide +kernel
def t65260 : CertTree := (.advance 7 9 t103183)
theorem t65260_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,3,7,9,2] [] [] t65260 = true := by
  dsimp only [t65260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103183_ok]
  decide +kernel
def t65259 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931431882c518828c2)] [])
theorem t65259_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,9,3,7,0,2] [] [] t65259 = true := by
  decide +kernel
def t65258 : CertTree := (.advance 7 9 t103182)
theorem t65258_ok : checkTreeNode 12 85 10 [1,4,0,8,6,9,0,3,7,0,2] [] [] t65258 = true := by
  dsimp only [t65258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103182_ok]
  decide +kernel
def t65257 : CertTree := (.conflictDup 0 3 3 5)
theorem t65257_ok : checkTreeNode 12 85 10 [1,4,9,8,6,0,0,3,7,0,2] [] [] t65257 = true := by
  decide +kernel
def t65256 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t65256_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,3,7,0,2] [9] [] t65256 = true := by
  decide +kernel
def t65255 : CertTree := (.dual 10 [(1,p 0x4cf18c5162906),(3,p 0x113463142908)] [])
theorem t65255_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,0,3,7,9,2] [] [] t65255 = true := by
  decide +kernel
def t65254 : CertTree := (.conflictDup 1 3 6 8)
theorem t65254_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,9,3,7,0,2] [] [] t65254 = true := by
  decide +kernel
def t65253 : CertTree := (.advance 7 9 t103181)
theorem t65253_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,0,3,7,0,2] [] [] t65253 = true := by
  dsimp only [t65253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103181_ok]
  decide +kernel
def t65252 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t65252_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,0,3,7,0,2] [] [] t65252 = true := by
  decide +kernel
def t65251 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t65251_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,0,3,7,0,2] [9] [] t65251 = true := by
  decide +kernel
def t65250 : CertTree := (.advance 6 8 t103180)
theorem t65250_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,3,0,9,2] [] [] t65250 = true := by
  dsimp only [t65250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103180_ok]
  decide +kernel
def t65249 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t65249_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,3,9,0,2] [] [] t65249 = true := by
  decide +kernel
def t65248 : CertTree := (.conflictDup 3 5 5 7)
theorem t65248_ok : checkTreeNode 12 85 10 [1,4,0,9,6,8,7,3,0,0,2] [] [] t65248 = true := by
  decide +kernel
def t65247 : CertTree := (.conflictDup 0 3 4 6)
theorem t65247_ok : checkTreeNode 12 85 10 [1,4,9,0,6,8,7,3,0,0,2] [] [] t65247 = true := by
  decide +kernel
def t65246 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t65246_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,3,0,0,2] [9] [] t65246 = true := by
  decide +kernel
def t65245 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t65245_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,3,0,9,2] [] [] t65245 = true := by
  decide +kernel
def t65244 : CertTree := (.conflictDup 1 3 7 9)
theorem t65244_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,3,9,0,2] [] [] t65244 = true := by
  decide +kernel
def t65243 : CertTree := (.dual 9998 [(714,p 0x5d72d2812938949868c41852082902),(2143,p 0x174c94a02108),(714,p 0xb5282108)] [])
theorem t65243_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,7,3,0,0,2] [] [] t65243 = true := by
  decide +kernel
def t65242 : CertTree := (.dual 10000 [(1250,p 0x175cb4a0524e4483143188),(1250,p 0xa528318c)] [])
theorem t65242_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,7,3,0,0,2] [] [] t65242 = true := by
  decide +kernel
def t65241 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t65241_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,3,0,0,2] [9] [] t65241 = true := by
  decide +kernel
def t65240 : CertTree := (.advance 9 11 t103179)
theorem t65240_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,3,9,8,2] [] [] t65240 = true := by
  dsimp only [t65240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103179_ok]
  decide +kernel
def t65239 : CertTree := (.advance 9 11 t103178)
theorem t65239_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,9,3,0,8,2] [] [] t65239 = true := by
  dsimp only [t65239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103178_ok]
  decide +kernel
def t65238 : CertTree := (.advance 9 11 t103177)
theorem t65238_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,0,3,0,8,2] [] [] t65238 = true := by
  dsimp only [t65238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103177_ok]
  decide +kernel
def t65237 : CertTree := (.conflictDup 1 3 4 6)
theorem t65237_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,0,3,0,8,2] [] [] t65237 = true := by
  decide +kernel
def t65236 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t65236_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,3,0,8,2] [9] [] t65236 = true := by
  decide +kernel
def t65235 : CertTree := (.conflictDup 7 9 9 11)
theorem t65235_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,3,8,9,2] [] [] t65235 = true := by
  decide +kernel
def t65234 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t65234_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,9,3,8,0,2] [] [] t65234 = true := by
  decide +kernel
def t65233 : CertTree := (.branch false t103173 [(2,t103174),(6,t103175),(9,t103176)])
theorem t65233_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,0,3,8,0,2] [] [] t65233 = true := by
  dsimp only [t65233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103173_ok,t103174_ok,t103175_ok,t103176_ok]
  decide +kernel
def t65232 : CertTree := (.conflictDup 1 3 4 6)
theorem t65232_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,0,3,8,0,2] [] [] t65232 = true := by
  decide +kernel
def t65231 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t65231_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,3,8,0,2] [9] [] t65231 = true := by
  decide +kernel
def t65230 : CertTree := (.conflictDup 6 8 9 11)
theorem t65230_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,3,0,9,2] [] [] t65230 = true := by
  decide +kernel
def t65229 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t65229_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,3,9,0,2] [] [] t65229 = true := by
  decide +kernel
def t65228 : CertTree := (.conflictDup 3 5 5 7)
theorem t65228_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,8,3,0,0,2] [] [] t65228 = true := by
  decide +kernel
def t65227 : CertTree := (.conflictDup 1 3 4 6)
theorem t65227_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,8,3,0,0,2] [] [] t65227 = true := by
  decide +kernel
def t65226 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t65226_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,3,0,0,2] [9] [] t65226 = true := by
  decide +kernel
def t65225 : CertTree := (.branch false t103169 [(2,t103170),(6,t103171),(8,t103172)])
theorem t65225_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,3,0,9,2] [] [] t65225 = true := by
  dsimp only [t65225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103169_ok,t103170_ok,t103171_ok,t103172_ok]
  decide +kernel
def t65224 : CertTree := (.branch false t103165 [(2,t103166),(6,t103167),(9,t103168)])
theorem t65224_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,3,9,0,2] [] [] t65224 = true := by
  dsimp only [t65224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103165_ok,t103166_ok,t103167_ok,t103168_ok]
  decide +kernel
def t65223 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t65223_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,9,3,0,0,2] [] [] t65223 = true := by
  decide +kernel
def t65222 : CertTree := (.conflictDup 1 3 4 6)
theorem t65222_ok : checkTreeNode 12 85 10 [1,4,9,8,6,7,0,3,0,0,2] [] [] t65222 = true := by
  decide +kernel
def t65221 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65221_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,3,0,0,2] [9] [] t65221 = true := by
  decide +kernel
def t65220 : CertTree := (.advance 9 11 t103164)
theorem t65220_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,3,9,8,2] [] [] t65220 = true := by
  dsimp only [t65220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103164_ok]
  decide +kernel
def t65219 : CertTree := (.advance 9 11 t103163)
theorem t65219_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,9,3,0,8,2] [] [] t65219 = true := by
  dsimp only [t65219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103163_ok]
  decide +kernel
def t65218 : CertTree := (.advance 9 11 t103162)
theorem t65218_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,0,3,0,8,2] [] [] t65218 = true := by
  dsimp only [t65218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103162_ok]
  decide +kernel
def t65217 : CertTree := (.conflictDup 1 3 3 5)
theorem t65217_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,0,3,0,8,2] [] [] t65217 = true := by
  decide +kernel
def t65216 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t65216_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,3,0,8,2] [9] [] t65216 = true := by
  decide +kernel
def t65215 : CertTree := (.conflictDup 7 9 9 11)
theorem t65215_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,3,8,9,2] [] [] t65215 = true := by
  decide +kernel
def t65214 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931431882c518828c2)] [])
theorem t65214_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,9,3,8,0,2] [] [] t65214 = true := by
  decide +kernel
def t65213 : CertTree := (.branch false t103158 [(2,t103159),(6,t103160),(9,t103161)])
theorem t65213_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,0,3,8,0,2] [] [] t65213 = true := by
  dsimp only [t65213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103158_ok,t103159_ok,t103160_ok,t103161_ok]
  decide +kernel
def t65212 : CertTree := (.conflictDup 1 3 3 5)
theorem t65212_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,0,3,8,0,2] [] [] t65212 = true := by
  decide +kernel
def t65211 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t65211_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,3,8,0,2] [9] [] t65211 = true := by
  decide +kernel
def t65210 : CertTree := (.branch false t103154 [(2,t103155),(6,t103156),(8,t103157)])
theorem t65210_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,3,0,9,2] [] [] t65210 = true := by
  dsimp only [t65210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103154_ok,t103155_ok,t103156_ok,t103157_ok]
  decide +kernel
def t65209 : CertTree := (.branch false t103150 [(2,t103151),(6,t103152),(9,t103153)])
theorem t65209_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,3,9,0,2] [] [] t65209 = true := by
  dsimp only [t65209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103150_ok,t103151_ok,t103152_ok,t103153_ok]
  decide +kernel
def t65208 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t65208_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,9,3,0,0,2] [] [] t65208 = true := by
  decide +kernel
def t65207 : CertTree := (.conflictDup 0 3 4 6)
theorem t65207_ok : checkTreeNode 12 85 10 [1,4,9,7,6,8,0,3,0,0,2] [] [] t65207 = true := by
  decide +kernel
def t65206 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65206_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,3,0,0,2] [9] [] t65206 = true := by
  decide +kernel
def t34967 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t34967_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,3,8,7,2] [] [] t34967 = true := by
  decide +kernel
def t34966 : CertTree := (.advance 9 11 t65269)
theorem t34966_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,8,3,0,7,2] [] [] t34966 = true := by
  dsimp only [t34966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65269_ok]
  decide +kernel
def t34965 : CertTree := (.advance 9 11 t65268)
theorem t34965_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,0,3,0,7,2] [] [] t34965 = true := by
  dsimp only [t34965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65268_ok]
  decide +kernel
def t34964 : CertTree := (.advance 9 11 t65267)
theorem t34964_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,0,3,0,7,2] [] [] t34964 = true := by
  dsimp only [t34964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65267_ok]
  decide +kernel
def t34963 : CertTree := (.advance 9 11 t65266)
theorem t34963_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,0,3,0,7,2] [] [] t34963 = true := by
  dsimp only [t34963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65266_ok]
  decide +kernel
def t34962 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t34962_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,3,0,7,2] [8] [] t34962 = true := by
  decide +kernel
def t34961 : CertTree := (.conflictDup 7 9 9 11)
theorem t34961_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,3,7,8,2] [] [] t34961 = true := by
  decide +kernel
def t34960 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t34960_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,8,3,7,0,2] [] [] t34960 = true := by
  decide +kernel
def t34959 : CertTree := (.branch false t65261 [(2,t65262),(3,t65263),(6,t65264),(9,t65265)])
theorem t34959_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,0,3,7,0,2] [] [] t34959 = true := by
  dsimp only [t34959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65261_ok,t65262_ok,t65263_ok,t65264_ok,t65265_ok]
  decide +kernel
def t34958 : CertTree := (.branch false t65256 [(2,t65257),(5,t65258),(6,t65259),(9,t65260)])
theorem t34958_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,0,3,7,0,2] [] [] t34958 = true := by
  dsimp only [t34958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65256_ok,t65257_ok,t65258_ok,t65259_ok,t65260_ok]
  decide +kernel
def t34957 : CertTree := (.branch false t65251 [(3,t65252),(5,t65253),(6,t65254),(9,t65255)])
theorem t34957_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,0,3,7,0,2] [] [] t34957 = true := by
  dsimp only [t34957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65251_ok,t65252_ok,t65253_ok,t65254_ok,t65255_ok]
  decide +kernel
def t34956 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t34956_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,3,7,0,2] [8] [] t34956 = true := by
  decide +kernel
def t34955 : CertTree := (.conflictDup 6 8 9 11)
theorem t34955_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,3,0,8,2] [] [] t34955 = true := by
  decide +kernel
def t34954 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t34954_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,3,8,0,2] [] [] t34954 = true := by
  decide +kernel
def t34953 : CertTree := (.branch false t65246 [(2,t65247),(3,t65248),(8,t65249),(9,t65250)])
theorem t34953_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,7,3,0,0,2] [] [] t34953 = true := by
  dsimp only [t34953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65246_ok,t65247_ok,t65248_ok,t65249_ok,t65250_ok]
  decide +kernel
def t34952 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34952_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,7,3,0,0,2] [] [] t34952 = true := by
  decide +kernel
def t34951 : CertTree := (.branch false t65241 [(3,t65242),(5,t65243),(8,t65244),(9,t65245)])
theorem t34951_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,7,3,0,0,2] [] [] t34951 = true := by
  dsimp only [t34951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65241_ok,t65242_ok,t65243_ok,t65244_ok,t65245_ok]
  decide +kernel
def t34950 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t34950_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,3,0,0,2] [8] [] t34950 = true := by
  decide +kernel
def t34949 : CertTree := (.branch false t65236 [(2,t65237),(3,t65238),(6,t65239),(8,t65240)])
theorem t34949_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,3,0,8,2] [] [] t34949 = true := by
  dsimp only [t34949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65236_ok,t65237_ok,t65238_ok,t65239_ok,t65240_ok]
  decide +kernel
def t34948 : CertTree := (.branch false t65231 [(2,t65232),(3,t65233),(6,t65234),(9,t65235)])
theorem t34948_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,3,8,0,2] [] [] t34948 = true := by
  dsimp only [t34948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65231_ok,t65232_ok,t65233_ok,t65234_ok,t65235_ok]
  decide +kernel
def t34947 : CertTree := (.branch false t65226 [(2,t65227),(3,t65228),(8,t65229),(9,t65230)])
theorem t34947_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,8,3,0,0,2] [] [] t34947 = true := by
  dsimp only [t34947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65226_ok,t65227_ok,t65228_ok,t65229_ok,t65230_ok]
  decide +kernel
def t34946 : CertTree := (.branch false t65221 [(2,t65222),(6,t65223),(8,t65224),(9,t65225)])
theorem t34946_ok : checkTreeNode 12 85 9 [1,4,0,8,6,7,0,3,0,0,2] [] [] t34946 = true := by
  dsimp only [t34946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65221_ok,t65222_ok,t65223_ok,t65224_ok,t65225_ok]
  decide +kernel
def t34945 : CertTree := (.conflictDup 0 3 4 6)
theorem t34945_ok : checkTreeNode 12 85 9 [1,4,8,0,6,7,0,3,0,0,2] [] [] t34945 = true := by
  decide +kernel
def t34944 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t34944_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,3,0,0,2] [8] [] t34944 = true := by
  decide +kernel
def t34943 : CertTree := (.branch false t65216 [(2,t65217),(5,t65218),(6,t65219),(8,t65220)])
theorem t34943_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,3,0,8,2] [] [] t34943 = true := by
  dsimp only [t34943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65216_ok,t65217_ok,t65218_ok,t65219_ok,t65220_ok]
  decide +kernel
def t34942 : CertTree := (.branch false t65211 [(2,t65212),(5,t65213),(6,t65214),(9,t65215)])
theorem t34942_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,3,8,0,2] [] [] t34942 = true := by
  dsimp only [t34942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65211_ok,t65212_ok,t65213_ok,t65214_ok,t65215_ok]
  decide +kernel
def t34941 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34941_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,8,3,0,0,2] [] [] t34941 = true := by
  decide +kernel
def t34940 : CertTree := (.branch false t65206 [(2,t65207),(6,t65208),(8,t65209),(9,t65210)])
theorem t34940_ok : checkTreeNode 12 85 9 [1,4,0,7,6,8,0,3,0,0,2] [] [] t34940 = true := by
  dsimp only [t34940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65206_ok,t65207_ok,t65208_ok,t65209_ok,t65210_ok]
  decide +kernel
def t34939 : CertTree := (.conflictDup 0 3 3 5)
theorem t34939_ok : checkTreeNode 12 85 9 [1,4,8,7,6,0,0,3,0,0,2] [] [] t34939 = true := by
  decide +kernel
def t34938 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t34938_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,3,0,0,2] [8] [] t34938 = true := by
  decide +kernel
def t17677 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t17677_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,3,0,0,2] [7] [] t17677 = true := by
  decide +kernel
def t17676 : CertTree := (.branch false t34962 [(2,t34963),(3,t34964),(5,t34965),(6,t34966),(8,t34967)])
theorem t17676_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,3,0,7,2] [] [] t17676 = true := by
  dsimp only [t17676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34962_ok,t34963_ok,t34964_ok,t34965_ok,t34966_ok,t34967_ok]
  decide +kernel
def t17675 : CertTree := (.branch false t34956 [(2,t34957),(3,t34958),(5,t34959),(6,t34960),(9,t34961)])
theorem t17675_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,3,7,0,2] [] [] t17675 = true := by
  dsimp only [t17675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34956_ok,t34957_ok,t34958_ok,t34959_ok,t34960_ok,t34961_ok]
  decide +kernel
def t17674 : CertTree := (.branch false t34950 [(2,t34951),(3,t34952),(5,t34953),(8,t34954),(9,t34955)])
theorem t17674_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,7,3,0,0,2] [] [] t17674 = true := by
  dsimp only [t17674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34950_ok,t34951_ok,t34952_ok,t34953_ok,t34954_ok,t34955_ok]
  decide +kernel
def t17673 : CertTree := (.branch false t34944 [(2,t34945),(3,t34946),(6,t34947),(8,t34948),(9,t34949)])
theorem t17673_ok : checkTreeNode 12 85 8 [1,4,0,0,6,7,0,3,0,0,2] [] [] t17673 = true := by
  dsimp only [t17673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34944_ok,t34945_ok,t34946_ok,t34947_ok,t34948_ok,t34949_ok]
  decide +kernel
def t17672 : CertTree := (.branch false t34938 [(2,t34939),(5,t34940),(6,t34941),(8,t34942),(9,t34943)])
theorem t17672_ok : checkTreeNode 12 85 8 [1,4,0,7,6,0,0,3,0,0,2] [] [] t17672 = true := by
  dsimp only [t17672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34938_ok,t34939_ok,t34940_ok,t34941_ok,t34942_ok,t34943_ok]
  decide +kernel
end Pure12L85
