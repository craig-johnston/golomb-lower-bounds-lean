import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208402 : CertTree := (.conflictDup 4 6 7 9)
theorem t208402_ok : checkTreeNode 12 85 16 [1,4,7,0,2,15,6,8,9,10,3] [] [] t208402 = true := by
  decide +kernel
def t208401 : CertTree := (.conflictDup 2 4 8 11)
theorem t208401_ok : checkTreeNode 12 85 16 [1,4,7,15,2,0,6,8,9,10,3] [] [] t208401 = true := by
  decide +kernel
def t208400 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208400_ok : checkTreeNode 12 85 16 [1,4,7,0,2,0,6,8,9,10,3] [15] [] t208400 = true := by
  decide +kernel
def t202154 : CertTree := (.conflictDup 4 6 8 10)
theorem t202154_ok : checkTreeNode 12 85 15 [1,4,8,0,2,14,6,11,9,7,3] [] [] t202154 = true := by
  decide +kernel
def t202153 : CertTree := (.conflictDup 3 5 8 10)
theorem t202153_ok : checkTreeNode 12 85 15 [1,4,8,14,2,0,6,11,9,7,3] [] [] t202153 = true := by
  decide +kernel
def t202152 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202152_ok : checkTreeNode 12 85 15 [1,4,8,0,2,0,6,11,9,7,3] [14] [] t202152 = true := by
  decide +kernel
def t202151 : CertTree := (.conflictDup 5 7 7 9)
theorem t202151_ok : checkTreeNode 12 85 15 [1,4,8,0,2,14,6,9,11,7,3] [] [] t202151 = true := by
  decide +kernel
def t202150 : CertTree := (.conflictDup 0 4 7 10)
theorem t202150_ok : checkTreeNode 12 85 15 [1,4,8,14,2,0,6,9,11,7,3] [] [] t202150 = true := by
  decide +kernel
def t202149 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202149_ok : checkTreeNode 12 85 15 [1,4,8,0,2,0,6,9,11,7,3] [14] [] t202149 = true := by
  decide +kernel
def t202148 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t202148_ok : checkTreeNode 12 85 15 [1,4,7,0,2,14,6,9,8,10,3] [] [] t202148 = true := by
  decide +kernel
def t202147 : CertTree := (.conflictDup 2 4 8 11)
theorem t202147_ok : checkTreeNode 12 85 15 [1,4,7,14,2,0,6,9,8,10,3] [] [] t202147 = true := by
  decide +kernel
def t202146 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202146_ok : checkTreeNode 12 85 15 [1,4,7,0,2,0,6,9,8,10,3] [14] [] t202146 = true := by
  decide +kernel
def t202145 : CertTree := (.branch false t208400 [(3,t208401),(5,t208402)])
theorem t202145_ok : checkTreeNode 12 85 15 [1,4,7,0,2,0,6,8,9,10,3] [] [] t202145 = true := by
  dsimp only [t202145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208400_ok,t208401_ok,t208402_ok]
  decide +kernel
def t188075 : CertTree := (.branch false t202152 [(3,t202153),(5,t202154)])
theorem t188075_ok : checkTreeNode 12 85 14 [1,4,8,0,2,0,6,11,9,7,3] [] [] t188075 = true := by
  dsimp only [t188075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202152_ok,t202153_ok,t202154_ok]
  decide +kernel
def t188074 : CertTree := (.branch false t202149 [(3,t202150),(5,t202151)])
theorem t188074_ok : checkTreeNode 12 85 14 [1,4,8,0,2,0,6,9,11,7,3] [] [] t188074 = true := by
  dsimp only [t188074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202149_ok,t202150_ok,t202151_ok]
  decide +kernel
def t188073 : CertTree := (.branch false t202146 [(3,t202147),(5,t202148)])
theorem t188073_ok : checkTreeNode 12 85 14 [1,4,7,0,2,0,6,9,8,10,3] [] [] t188073 = true := by
  dsimp only [t188073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202146_ok,t202147_ok,t202148_ok]
  decide +kernel
def t188072 : CertTree := (.advance 6 8 t202145)
theorem t188072_ok : checkTreeNode 12 85 14 [1,4,7,0,2,0,6,8,9,10,3] [] [] t188072 = true := by
  dsimp only [t188072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202145_ok]
  decide +kernel
def t160862 : CertTree := (.conflictDup 6 8 8 11)
theorem t160862_ok : checkTreeNode 12 85 13 [1,4,0,9,2,0,6,12,8,7,3] [] [] t160862 = true := by
  decide +kernel
def t160861 : CertTree := (.conflictDup 5 7 8 11)
theorem t160861_ok : checkTreeNode 12 85 13 [1,4,0,9,2,12,6,0,8,7,3] [] [] t160861 = true := by
  decide +kernel
def t160860 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t160860_ok : checkTreeNode 12 85 13 [1,4,12,9,2,0,6,0,8,7,3] [] [] t160860 = true := by
  decide +kernel
def t160859 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160859_ok : checkTreeNode 12 85 13 [1,4,0,9,2,0,6,0,8,7,3] [12] [] t160859 = true := by
  decide +kernel
def t160858 : CertTree := (.conflictDup 5 7 8 11)
theorem t160858_ok : checkTreeNode 12 85 13 [1,4,9,0,2,12,6,11,8,7,3] [] [] t160858 = true := by
  decide +kernel
def t160857 : CertTree := (.conflictDup 0 4 7 10)
theorem t160857_ok : checkTreeNode 12 85 13 [1,4,9,12,2,0,6,11,8,7,3] [] [] t160857 = true := by
  decide +kernel
def t160856 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160856_ok : checkTreeNode 12 85 13 [1,4,9,0,2,0,6,11,8,7,3] [12] [] t160856 = true := by
  decide +kernel
def t160855 : CertTree := (.dual 9999 [(3333,p 0xd1c318818c2)] [])
theorem t160855_ok : checkTreeNode 12 85 13 [1,4,0,0,2,9,6,8,12,7,3] [] [] t160855 = true := by
  decide +kernel
def t160854 : CertTree := (.conflictDup 3 5 6 8)
theorem t160854_ok : checkTreeNode 12 85 13 [1,4,0,12,2,9,6,8,0,7,3] [] [] t160854 = true := by
  decide +kernel
def t160853 : CertTree := (.conflictDup 0 3 4 7)
theorem t160853_ok : checkTreeNode 12 85 13 [1,4,12,0,2,9,6,8,0,7,3] [] [] t160853 = true := by
  decide +kernel
def t160852 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160852_ok : checkTreeNode 12 85 13 [1,4,0,0,2,9,6,8,0,7,3] [12] [] t160852 = true := by
  decide +kernel
def t160851 : CertTree := (.advance 0 3 t188075)
theorem t160851_ok : checkTreeNode 12 85 13 [1,4,8,0,2,0,6,11,9,7,3] [] [] t160851 = true := by
  dsimp only [t160851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188075_ok]
  decide +kernel
def t160850 : CertTree := (.advance 0 3 t188074)
theorem t160850_ok : checkTreeNode 12 85 13 [1,4,8,0,2,0,6,9,11,7,3] [] [] t160850 = true := by
  dsimp only [t160850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188074_ok]
  decide +kernel
def t160849 : CertTree := (.conflictDup 5 7 8 11)
theorem t160849_ok : checkTreeNode 12 85 13 [1,4,9,0,2,12,6,10,7,8,3] [] [] t160849 = true := by
  decide +kernel
def t160848 : CertTree := (.conflictDup 0 5 7 11)
theorem t160848_ok : checkTreeNode 12 85 13 [1,4,9,12,2,0,6,10,7,8,3] [] [] t160848 = true := by
  decide +kernel
def t160847 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160847_ok : checkTreeNode 12 85 13 [1,4,9,0,2,0,6,10,7,8,3] [12] [] t160847 = true := by
  decide +kernel
def t160846 : CertTree := (.conflictDup 4 7 8 11)
theorem t160846_ok : checkTreeNode 12 85 13 [1,4,10,0,2,12,6,7,9,8,3] [] [] t160846 = true := by
  decide +kernel
def t160845 : CertTree := (.conflictDup 0 4 7 11)
theorem t160845_ok : checkTreeNode 12 85 13 [1,4,10,12,2,0,6,7,9,8,3] [] [] t160845 = true := by
  decide +kernel
def t160844 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160844_ok : checkTreeNode 12 85 13 [1,4,10,0,2,0,6,7,9,8,3] [12] [] t160844 = true := by
  decide +kernel
def t160843 : CertTree := (.conflictDup 6 8 8 10)
theorem t160843_ok : checkTreeNode 12 85 13 [1,4,0,7,2,0,6,12,10,8,3] [] [] t160843 = true := by
  decide +kernel
def t160842 : CertTree := (.conflictDup 3 6 8 11)
theorem t160842_ok : checkTreeNode 12 85 13 [1,4,0,7,2,12,6,0,10,8,3] [] [] t160842 = true := by
  decide +kernel
def t160841 : CertTree := (.conflictDup 2 5 8 11)
theorem t160841_ok : checkTreeNode 12 85 13 [1,4,12,7,2,0,6,0,10,8,3] [] [] t160841 = true := by
  decide +kernel
def t160840 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160840_ok : checkTreeNode 12 85 13 [1,4,0,7,2,0,6,0,10,8,3] [12] [] t160840 = true := by
  decide +kernel
def t160839 : CertTree := (.advance 9 11 t188073)
theorem t160839_ok : checkTreeNode 12 85 13 [1,4,7,0,2,0,6,9,8,10,3] [] [] t160839 = true := by
  dsimp only [t160839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188073_ok]
  decide +kernel
def t160838 : CertTree := (.advance 9 11 t188072)
theorem t160838_ok : checkTreeNode 12 85 13 [1,4,7,0,2,0,6,8,9,10,3] [] [] t160838 = true := by
  dsimp only [t160838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188072_ok]
  decide +kernel
def t122565 : CertTree := (.branch false t160859 [(2,t160860),(5,t160861),(7,t160862)])
theorem t122565_ok : checkTreeNode 12 85 12 [1,4,0,9,2,0,6,0,8,7,3] [] [] t122565 = true := by
  dsimp only [t122565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160859_ok,t160860_ok,t160861_ok,t160862_ok]
  decide +kernel
def t122564 : CertTree := (.branch false t160856 [(3,t160857),(5,t160858)])
theorem t122564_ok : checkTreeNode 12 85 12 [1,4,9,0,2,0,6,11,8,7,3] [] [] t122564 = true := by
  dsimp only [t122564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160856_ok,t160857_ok,t160858_ok]
  decide +kernel
def t122563 : CertTree := (.conflictDup 1 3 4 6)
theorem t122563_ok : checkTreeNode 12 85 12 [1,4,9,0,2,11,6,0,8,7,3] [] [] t122563 = true := by
  decide +kernel
def t122562 : CertTree := (.conflictDup 1 3 3 5)
theorem t122562_ok : checkTreeNode 12 85 12 [1,4,9,11,2,0,6,0,8,7,3] [] [] t122562 = true := by
  decide +kernel
def t122561 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122561_ok : checkTreeNode 12 85 12 [1,4,9,0,2,0,6,0,8,7,3] [11] [] t122561 = true := by
  decide +kernel
def t122560 : CertTree := (.conflictDup 4 7 8 11)
theorem t122560_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,6,8,9,7,3] [] [] t122560 = true := by
  decide +kernel
def t122559 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t122559_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,6,8,9,7,3] [] [] t122559 = true := by
  decide +kernel
def t122558 : CertTree := (.conflictDup 0 3 8 10)
theorem t122558_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,6,8,9,7,3] [] [] t122558 = true := by
  decide +kernel
def t122557 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122557_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,6,8,9,7,3] [11] [] t122557 = true := by
  decide +kernel
def t122556 : CertTree := (.branch false t160852 [(2,t160853),(3,t160854),(8,t160855)])
theorem t122556_ok : checkTreeNode 12 85 12 [1,4,0,0,2,9,6,8,0,7,3] [] [] t122556 = true := by
  dsimp only [t122556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160852_ok,t160853_ok,t160854_ok,t160855_ok]
  decide +kernel
def t122555 : CertTree := (.advance 1 3 t160851)
theorem t122555_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,6,11,9,7,3] [] [] t122555 = true := by
  dsimp only [t122555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160851_ok]
  decide +kernel
def t122554 : CertTree := (.conflictDup 4 7 8 11)
theorem t122554_ok : checkTreeNode 12 85 12 [1,4,8,0,2,11,6,0,9,7,3] [] [] t122554 = true := by
  decide +kernel
def t122553 : CertTree := (.conflictDup 2 4 8 11)
theorem t122553_ok : checkTreeNode 12 85 12 [1,4,8,11,2,0,6,0,9,7,3] [] [] t122553 = true := by
  decide +kernel
def t122552 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122552_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,6,0,9,7,3] [11] [] t122552 = true := by
  decide +kernel
def t122551 : CertTree := (.advance 1 3 t160850)
theorem t122551_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,6,9,11,7,3] [] [] t122551 = true := by
  dsimp only [t122551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160850_ok]
  decide +kernel
def t122550 : CertTree := (.conflictDup 0 3 4 6)
theorem t122550_ok : checkTreeNode 12 85 12 [1,4,8,0,2,11,6,9,0,7,3] [] [] t122550 = true := by
  decide +kernel
def t122549 : CertTree := (.conflictDup 0 3 3 5)
theorem t122549_ok : checkTreeNode 12 85 12 [1,4,8,11,2,0,6,9,0,7,3] [] [] t122549 = true := by
  decide +kernel
def t122548 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122548_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,6,9,0,7,3] [11] [] t122548 = true := by
  decide +kernel
def t122547 : CertTree := (.branch false t160847 [(3,t160848),(5,t160849)])
theorem t122547_ok : checkTreeNode 12 85 12 [1,4,9,0,2,0,6,10,7,8,3] [] [] t122547 = true := by
  dsimp only [t122547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160847_ok,t160848_ok,t160849_ok]
  decide +kernel
def t122546 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t122546_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,6,11,7,9,3] [] [] t122546 = true := by
  decide +kernel
def t122545 : CertTree := (.conflictDup 4 7 8 11)
theorem t122545_ok : checkTreeNode 12 85 12 [1,4,0,8,2,11,6,0,7,9,3] [] [] t122545 = true := by
  decide +kernel
def t122544 : CertTree := (.conflictDup 2 4 8 11)
theorem t122544_ok : checkTreeNode 12 85 12 [1,4,11,8,2,0,6,0,7,9,3] [] [] t122544 = true := by
  decide +kernel
def t122543 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122543_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,6,0,7,9,3] [11] [] t122543 = true := by
  decide +kernel
def t122542 : CertTree := (.branch false t160844 [(3,t160845),(5,t160846)])
theorem t122542_ok : checkTreeNode 12 85 12 [1,4,10,0,2,0,6,7,9,8,3] [] [] t122542 = true := by
  dsimp only [t122542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160844_ok,t160845_ok,t160846_ok]
  decide +kernel
def t122541 : CertTree := (.branch false t160840 [(2,t160841),(5,t160842),(7,t160843)])
theorem t122541_ok : checkTreeNode 12 85 12 [1,4,0,7,2,0,6,0,10,8,3] [] [] t122541 = true := by
  dsimp only [t122541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160840_ok,t160841_ok,t160842_ok,t160843_ok]
  decide +kernel
def t122540 : CertTree := (.advance 0 3 t160839)
theorem t122540_ok : checkTreeNode 12 85 12 [1,4,7,0,2,0,6,9,8,10,3] [] [] t122540 = true := by
  dsimp only [t122540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160839_ok]
  decide +kernel
def t122539 : CertTree := (.advance 0 3 t160838)
theorem t122539_ok : checkTreeNode 12 85 12 [1,4,7,0,2,0,6,8,9,10,3] [] [] t122539 = true := by
  dsimp only [t122539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160838_ok]
  decide +kernel
def t85557 : CertTree := (.advance 3 5 t122565)
theorem t85557_ok : checkTreeNode 12 85 11 [1,4,0,9,2,0,6,0,8,7,3] [] [] t85557 = true := by
  dsimp only [t85557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122565_ok]
  decide +kernel
def t85556 : CertTree := (.branch false t122561 [(3,t122562),(5,t122563),(7,t122564)])
theorem t85556_ok : checkTreeNode 12 85 11 [1,4,9,0,2,0,6,0,8,7,3] [] [] t85556 = true := by
  dsimp only [t85556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122561_ok,t122562_ok,t122563_ok,t122564_ok]
  decide +kernel
def t85555 : CertTree := (.branch false t122557 [(2,t122558),(3,t122559),(5,t122560)])
theorem t85555_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,6,8,9,7,3] [] [] t85555 = true := by
  dsimp only [t85555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122557_ok,t122558_ok,t122559_ok,t122560_ok]
  decide +kernel
def t85554 : CertTree := (.advance 4 6 t122556)
theorem t85554_ok : checkTreeNode 12 85 11 [1,4,0,0,2,9,6,8,0,7,3] [] [] t85554 = true := by
  dsimp only [t85554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122556_ok]
  decide +kernel
def t85553 : CertTree := (.branch false t122552 [(3,t122553),(5,t122554),(7,t122555)])
theorem t85553_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,6,0,9,7,3] [] [] t85553 = true := by
  dsimp only [t85553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122552_ok,t122553_ok,t122554_ok,t122555_ok]
  decide +kernel
def t85552 : CertTree := (.branch false t122548 [(3,t122549),(5,t122550),(8,t122551)])
theorem t85552_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,6,9,0,7,3] [] [] t85552 = true := by
  dsimp only [t85552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122548_ok,t122549_ok,t122550_ok,t122551_ok]
  decide +kernel
def t85551 : CertTree := (.advance 9 11 t122547)
theorem t85551_ok : checkTreeNode 12 85 11 [1,4,9,0,2,0,6,10,7,8,3] [] [] t85551 = true := by
  dsimp only [t85551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122547_ok]
  decide +kernel
def t85550 : CertTree := (.conflictDup 4 7 8 11)
theorem t85550_ok : checkTreeNode 12 85 11 [1,4,9,0,2,10,6,0,7,8,3] [] [] t85550 = true := by
  decide +kernel
def t85549 : CertTree := (.dual 9998 [(256,p 0x5ca41c89062873103186),(257,p 0x2e4a0e4473143988),(513,p 0x2e4a0e4473143188),(256,p 0x2a4a0e4473143188),(256,p 0x26420e3c73143188)] [])
theorem t85549_ok : checkTreeNode 12 85 11 [1,4,9,10,2,0,6,0,7,8,3] [] [] t85549 = true := by
  decide +kernel
def t85548 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85548_ok : checkTreeNode 12 85 11 [1,4,9,0,2,0,6,0,7,8,3] [10] [] t85548 = true := by
  decide +kernel
def t85547 : CertTree := (.branch false t122543 [(2,t122544),(5,t122545),(7,t122546)])
theorem t85547_ok : checkTreeNode 12 85 11 [1,4,0,8,2,0,6,0,7,9,3] [] [] t85547 = true := by
  dsimp only [t85547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122543_ok,t122544_ok,t122545_ok,t122546_ok]
  decide +kernel
def t85546 : CertTree := (.conflictDup 0 3 9 11)
theorem t85546_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,6,9,7,10,3] [] [] t85546 = true := by
  decide +kernel
def t85545 : CertTree := (.conflictDup 5 7 7 9)
theorem t85545_ok : checkTreeNode 12 85 11 [1,4,8,0,2,10,6,9,7,0,3] [] [] t85545 = true := by
  decide +kernel
def t85544 : CertTree := (.conflictDup 1 4 6 9)
theorem t85544_ok : checkTreeNode 12 85 11 [1,4,8,10,2,0,6,9,7,0,3] [] [] t85544 = true := by
  decide +kernel
def t85543 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t85543_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,6,9,7,0,3] [10] [] t85543 = true := by
  decide +kernel
def t85542 : CertTree := (.conflictDup 5 7 7 9)
theorem t85542_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,6,7,9,8,3] [] [] t85542 = true := by
  decide +kernel
def t85541 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t85541_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,6,7,9,8,3] [] [] t85541 = true := by
  decide +kernel
def t85540 : CertTree := (.advance 9 11 t122542)
theorem t85540_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,6,7,9,8,3] [] [] t85540 = true := by
  dsimp only [t85540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122542_ok]
  decide +kernel
def t85539 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85539_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,6,7,9,8,3] [10] [] t85539 = true := by
  decide +kernel
def t85538 : CertTree := (.advance 9 11 t122541)
theorem t85538_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,6,0,10,8,3] [] [] t85538 = true := by
  dsimp only [t85538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122541_ok]
  decide +kernel
def t85537 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e44831439882c518828c2),(555,p 0x5cb4a04a4e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t85537_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,6,10,0,8,3] [] [] t85537 = true := by
  decide +kernel
def t85536 : CertTree := (.dual 10 [(1,p 0x2ea928388418420a34518828c2),(3,p 0x264210),(1,p 0x4a52)] [])
theorem t85536_ok : checkTreeNode 12 85 11 [1,4,0,7,2,10,6,0,0,8,3] [] [] t85536 = true := by
  decide +kernel
def t85535 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85535_ok : checkTreeNode 12 85 11 [1,4,10,7,2,0,6,0,0,8,3] [] [] t85535 = true := by
  decide +kernel
def t85534 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85534_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,6,0,0,8,3] [10] [] t85534 = true := by
  decide +kernel
def t85533 : CertTree := (.advance 1 3 t122540)
theorem t85533_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,6,9,8,10,3] [] [] t85533 = true := by
  dsimp only [t85533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122540_ok]
  decide +kernel
def t85532 : CertTree := (.conflictDup 0 3 4 6)
theorem t85532_ok : checkTreeNode 12 85 11 [1,4,7,0,2,10,6,9,8,0,3] [] [] t85532 = true := by
  decide +kernel
def t85531 : CertTree := (.conflictDup 2 4 7 9)
theorem t85531_ok : checkTreeNode 12 85 11 [1,4,7,10,2,0,6,9,8,0,3] [] [] t85531 = true := by
  decide +kernel
def t85530 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t85530_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,6,9,8,0,3] [10] [] t85530 = true := by
  decide +kernel
def t85529 : CertTree := (.advance 1 3 t122539)
theorem t85529_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,6,8,9,10,3] [] [] t85529 = true := by
  dsimp only [t85529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122539_ok]
  decide +kernel
def t85528 : CertTree := (.conflictDup 0 3 4 6)
theorem t85528_ok : checkTreeNode 12 85 11 [1,4,7,0,2,10,6,8,9,0,3] [] [] t85528 = true := by
  decide +kernel
def t85527 : CertTree := (.conflictDup 2 4 7 9)
theorem t85527_ok : checkTreeNode 12 85 11 [1,4,7,10,2,0,6,8,9,0,3] [] [] t85527 = true := by
  decide +kernel
def t85526 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t85526_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,6,8,9,0,3] [10] [] t85526 = true := by
  decide +kernel
def t49627 : CertTree := (.conflictDup 6 8 8 10)
theorem t49627_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,6,9,8,7,3] [] [] t49627 = true := by
  decide +kernel
def t49626 : CertTree := (.conflictDup 5 7 8 10)
theorem t49626_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,6,0,8,7,3] [] [] t49626 = true := by
  decide +kernel
def t49625 : CertTree := (.advance 9 11 t85557)
theorem t49625_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,6,0,8,7,3] [] [] t49625 = true := by
  dsimp only [t49625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85557_ok]
  decide +kernel
def t49624 : CertTree := (.advance 9 11 t85556)
theorem t49624_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,6,0,8,7,3] [] [] t49624 = true := by
  dsimp only [t49624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85556_ok]
  decide +kernel
def t49623 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49623_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,6,0,8,7,3] [9] [] t49623 = true := by
  decide +kernel
def t49622 : CertTree := (.advance 9 11 t85555)
theorem t49622_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,6,8,9,7,3] [] [] t49622 = true := by
  dsimp only [t49622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85555_ok]
  decide +kernel
def t49621 : CertTree := (.advance 9 11 t85554)
theorem t49621_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,6,8,0,7,3] [] [] t49621 = true := by
  dsimp only [t49621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85554_ok]
  decide +kernel
def t49620 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t49620_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,6,8,0,7,3] [] [] t49620 = true := by
  decide +kernel
def t49619 : CertTree := (.conflictDup 0 3 6 8)
theorem t49619_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,6,8,0,7,3] [] [] t49619 = true := by
  decide +kernel
def t49618 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49618_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,6,8,0,7,3] [9] [] t49618 = true := by
  decide +kernel
def t49617 : CertTree := (.advance 9 11 t85553)
theorem t49617_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,6,0,9,7,3] [] [] t49617 = true := by
  dsimp only [t49617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85553_ok]
  decide +kernel
def t49616 : CertTree := (.advance 9 11 t85552)
theorem t49616_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,6,9,0,7,3] [] [] t49616 = true := by
  dsimp only [t49616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85552_ok]
  decide +kernel
def t49615 : CertTree := (.dual 10000 [(3333,p 0x5484202908),(3334,p 0x4c84202108),(3333,p 0x4210)] [])
theorem t49615_ok : checkTreeNode 12 85 10 [1,4,8,0,2,9,6,0,0,7,3] [] [] t49615 = true := by
  decide +kernel
def t49614 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t49614_ok : checkTreeNode 12 85 10 [1,4,8,9,2,0,6,0,0,7,3] [] [] t49614 = true := by
  decide +kernel
def t49613 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t49613_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,6,0,0,7,3] [9] [] t49613 = true := by
  decide +kernel
def t49612 : CertTree := (.conflictDup 6 8 8 10)
theorem t49612_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,6,9,7,8,3] [] [] t49612 = true := by
  decide +kernel
def t49611 : CertTree := (.conflictDup 4 6 9 11)
theorem t49611_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,6,0,7,8,3] [] [] t49611 = true := by
  decide +kernel
def t49610 : CertTree := (.conflictDup 3 5 9 11)
theorem t49610_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,6,0,7,8,3] [] [] t49610 = true := by
  decide +kernel
def t49609 : CertTree := (.branch false t85548 [(3,t85549),(5,t85550),(7,t85551)])
theorem t49609_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,6,0,7,8,3] [] [] t49609 = true := by
  dsimp only [t49609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85548_ok,t85549_ok,t85550_ok,t85551_ok]
  decide +kernel
def t49608 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49608_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,6,0,7,8,3] [9] [] t49608 = true := by
  decide +kernel
def t49607 : CertTree := (.conflictDup 4 7 8 10)
theorem t49607_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,6,0,7,9,3] [] [] t49607 = true := by
  decide +kernel
def t49606 : CertTree := (.conflictDup 4 7 7 9)
theorem t49606_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,6,9,7,0,3] [] [] t49606 = true := by
  decide +kernel
def t49605 : CertTree := (.dual 33 [(1,p 0xb96a4972d071483094144a083c618830c2),(2,p 0x2e5a925ca41c4a0c34518828c2),(10,p 0x5294)] [])
theorem t49605_ok : checkTreeNode 12 85 10 [1,4,0,9,2,8,6,0,7,0,3] [] [] t49605 = true := by
  decide +kernel
def t49604 : CertTree := (.conflictDup 0 3 5 7)
theorem t49604_ok : checkTreeNode 12 85 10 [1,4,9,0,2,8,6,0,7,0,3] [] [] t49604 = true := by
  decide +kernel
def t49603 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t49603_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,6,0,7,0,3] [9] [] t49603 = true := by
  decide +kernel
def t49602 : CertTree := (.advance 3 5 t85547)
theorem t49602_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,6,0,7,9,3] [] [] t49602 = true := by
  dsimp only [t49602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85547_ok]
  decide +kernel
def t49601 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49601_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,6,9,7,0,3] [] [] t49601 = true := by
  decide +kernel
def t49600 : CertTree := (.dual 33 [(1,p 0xb96a4972d071483094144a083c618830c2),(2,p 0x2e5a925ca41c4a0c34518828c2),(10,p 0x5294)] [])
theorem t49600_ok : checkTreeNode 12 85 10 [1,4,0,8,2,9,6,0,7,0,3] [] [] t49600 = true := by
  decide +kernel
def t49599 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49599_ok : checkTreeNode 12 85 10 [1,4,9,8,2,0,6,0,7,0,3] [] [] t49599 = true := by
  decide +kernel
def t49598 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t49598_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,6,0,7,0,3] [9] [] t49598 = true := by
  decide +kernel
def t49597 : CertTree := (.conflictDup 1 3 9 11)
theorem t49597_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,6,0,7,9,3] [] [] t49597 = true := by
  decide +kernel
def t49596 : CertTree := (.branch false t85543 [(3,t85544),(5,t85545),(9,t85546)])
theorem t49596_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,6,9,7,0,3] [] [] t49596 = true := by
  dsimp only [t49596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85543_ok,t85544_ok,t85545_ok,t85546_ok]
  decide +kernel
def t49595 : CertTree := (.dual 10002 [(484,p 0xb96a4972d0712830941478e41862083102),(1290,p 0x2e5a924c841c2908),(323,p 0xb94a4884202908)] [])
theorem t49595_ok : checkTreeNode 12 85 10 [1,4,8,0,2,9,6,0,7,0,3] [] [] t49595 = true := by
  decide +kernel
def t49594 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49594_ok : checkTreeNode 12 85 10 [1,4,8,9,2,0,6,0,7,0,3] [] [] t49594 = true := by
  decide +kernel
def t49593 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49593_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,6,0,7,0,3] [9] [] t49593 = true := by
  decide +kernel
def t49592 : CertTree := (.branch false t85539 [(2,t85540),(3,t85541),(5,t85542)])
theorem t49592_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,6,7,9,8,3] [] [] t49592 = true := by
  dsimp only [t49592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85539_ok,t85540_ok,t85541_ok,t85542_ok]
  decide +kernel
def t49591 : CertTree := (.conflictDup 4 6 9 11)
theorem t49591_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,6,7,0,8,3] [] [] t49591 = true := by
  decide +kernel
def t49590 : CertTree := (.conflictDup 3 5 9 11)
theorem t49590_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,6,7,0,8,3] [] [] t49590 = true := by
  decide +kernel
def t49589 : CertTree := (.conflictDup 1 3 6 8)
theorem t49589_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,6,7,0,8,3] [] [] t49589 = true := by
  decide +kernel
def t49588 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49588_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,6,7,0,8,3] [9] [] t49588 = true := by
  decide +kernel
def t49587 : CertTree := (.branch false t85534 [(2,t85535),(5,t85536),(7,t85537),(8,t85538)])
theorem t49587_ok : checkTreeNode 12 85 10 [1,4,0,7,2,0,6,0,0,8,3] [] [] t49587 = true := by
  dsimp only [t49587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85534_ok,t85535_ok,t85536_ok,t85537_ok,t85538_ok]
  decide +kernel
def t49586 : CertTree := (.conflictDup 0 3 9 11)
theorem t49586_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,6,0,8,9,3] [] [] t49586 = true := by
  decide +kernel
def t49585 : CertTree := (.branch false t85530 [(3,t85531),(5,t85532),(9,t85533)])
theorem t49585_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,6,9,8,0,3] [] [] t49585 = true := by
  dsimp only [t49585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85530_ok,t85531_ok,t85532_ok,t85533_ok]
  decide +kernel
def t49584 : CertTree := (.conflictDup 1 3 4 6)
theorem t49584_ok : checkTreeNode 12 85 10 [1,4,7,0,2,9,6,0,8,0,3] [] [] t49584 = true := by
  decide +kernel
def t49583 : CertTree := (.conflictDup 1 3 3 5)
theorem t49583_ok : checkTreeNode 12 85 10 [1,4,7,9,2,0,6,0,8,0,3] [] [] t49583 = true := by
  decide +kernel
def t49582 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49582_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,6,0,8,0,3] [9] [] t49582 = true := by
  decide +kernel
def t49581 : CertTree := (.conflictDup 0 3 9 11)
theorem t49581_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,6,8,0,9,3] [] [] t49581 = true := by
  decide +kernel
def t49580 : CertTree := (.branch false t85526 [(3,t85527),(5,t85528),(9,t85529)])
theorem t49580_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,6,8,9,0,3] [] [] t49580 = true := by
  dsimp only [t49580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85526_ok,t85527_ok,t85528_ok,t85529_ok]
  decide +kernel
def t49579 : CertTree := (.conflictDup 1 3 4 6)
theorem t49579_ok : checkTreeNode 12 85 10 [1,4,7,0,2,9,6,8,0,0,3] [] [] t49579 = true := by
  decide +kernel
def t49578 : CertTree := (.conflictDup 1 3 3 5)
theorem t49578_ok : checkTreeNode 12 85 10 [1,4,7,9,2,0,6,8,0,0,3] [] [] t49578 = true := by
  decide +kernel
def t49577 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t49577_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,6,8,0,0,3] [9] [] t49577 = true := by
  decide +kernel
def t25649 : CertTree := (.branch false t49623 [(2,t49624),(3,t49625),(5,t49626),(7,t49627)])
theorem t25649_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,0,8,7,3] [] [] t25649 = true := by
  dsimp only [t25649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49623_ok,t49624_ok,t49625_ok,t49626_ok,t49627_ok]
  decide +kernel
def t25648 : CertTree := (.branch false t49618 [(2,t49619),(3,t49620),(5,t49621),(8,t49622)])
theorem t25648_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,8,0,7,3] [] [] t25648 = true := by
  dsimp only [t25648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49618_ok,t49619_ok,t49620_ok,t49621_ok,t49622_ok]
  decide +kernel
def t25647 : CertTree := (.conflictDup 4 6 9 11)
theorem t25647_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,6,0,0,7,3] [] [] t25647 = true := by
  decide +kernel
def t25646 : CertTree := (.conflictDup 3 5 9 11)
theorem t25646_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,6,0,0,7,3] [] [] t25646 = true := by
  decide +kernel
def t25645 : CertTree := (.branch false t49613 [(3,t49614),(5,t49615),(7,t49616),(8,t49617)])
theorem t25645_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,6,0,0,7,3] [] [] t25645 = true := by
  dsimp only [t25645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49613_ok,t49614_ok,t49615_ok,t49616_ok,t49617_ok]
  decide +kernel
def t25644 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25644_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,0,0,7,3] [8] [] t25644 = true := by
  decide +kernel
def t25643 : CertTree := (.branch false t49608 [(2,t49609),(3,t49610),(5,t49611),(7,t49612)])
theorem t25643_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,0,7,8,3] [] [] t25643 = true := by
  dsimp only [t25643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49608_ok,t49609_ok,t49610_ok,t49611_ok,t49612_ok]
  decide +kernel
def t25642 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25642_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,8,7,0,3] [] [] t25642 = true := by
  decide +kernel
def t25641 : CertTree := (.branch false t49603 [(2,t49604),(3,t49605),(7,t49606),(9,t49607)])
theorem t25641_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,6,0,7,0,3] [] [] t25641 = true := by
  dsimp only [t25641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49603_ok,t49604_ok,t49605_ok,t49606_ok,t49607_ok]
  decide +kernel
def t25640 : CertTree := (.branch false t49598 [(2,t49599),(5,t49600),(7,t49601),(9,t49602)])
theorem t25640_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,6,0,7,0,3] [] [] t25640 = true := by
  dsimp only [t25640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49598_ok,t49599_ok,t49600_ok,t49601_ok,t49602_ok]
  decide +kernel
def t25639 : CertTree := (.branch false t49593 [(3,t49594),(5,t49595),(7,t49596),(9,t49597)])
theorem t25639_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,6,0,7,0,3] [] [] t25639 = true := by
  dsimp only [t25639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49593_ok,t49594_ok,t49595_ok,t49596_ok,t49597_ok]
  decide +kernel
def t25638 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25638_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,0,7,0,3] [8] [] t25638 = true := by
  decide +kernel
def t25637 : CertTree := (.branch false t49588 [(2,t49589),(3,t49590),(5,t49591),(8,t49592)])
theorem t25637_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,7,0,8,3] [] [] t25637 = true := by
  dsimp only [t25637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49588_ok,t49589_ok,t49590_ok,t49591_ok,t49592_ok]
  decide +kernel
def t25636 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25636_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,7,8,0,3] [] [] t25636 = true := by
  decide +kernel
def t25635 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t25635_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,6,7,0,0,3] [] [] t25635 = true := by
  decide +kernel
def t25634 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25634_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,6,7,0,0,3] [] [] t25634 = true := by
  decide +kernel
def t25633 : CertTree := (.conflictDup 0 3 6 8)
theorem t25633_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,6,7,0,0,3] [] [] t25633 = true := by
  decide +kernel
def t25632 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t25632_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,6,7,0,0,3] [8] [] t25632 = true := by
  decide +kernel
def t25631 : CertTree := (.advance 3 5 t49587)
theorem t25631_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,6,0,0,8,3] [] [] t25631 = true := by
  dsimp only [t25631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49587_ok]
  decide +kernel
def t25630 : CertTree := (.dual 4999 [(98,p 0x172d492e5a0e4c931441883c618830c2),(196,p 0x172d492e5a0e4c8314398834518828c2),(196,p 0x172d492e4a0e44831439882c518828c2),(1471,p 0x5294)] [])
theorem t25630_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,6,0,8,0,3] [] [] t25630 = true := by
  decide +kernel
def t25629 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25629_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,6,8,0,0,3] [] [] t25629 = true := by
  decide +kernel
def t25628 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t25628_ok : checkTreeNode 12 85 9 [1,4,0,7,2,8,6,0,0,0,3] [] [] t25628 = true := by
  decide +kernel
def t25627 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t25627_ok : checkTreeNode 12 85 9 [1,4,8,7,2,0,6,0,0,0,3] [] [] t25627 = true := by
  decide +kernel
def t25626 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t25626_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,6,0,0,0,3] [8] [] t25626 = true := by
  decide +kernel
def t25625 : CertTree := (.conflictDup 1 3 9 11)
theorem t25625_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,6,0,0,8,3] [] [] t25625 = true := by
  decide +kernel
def t25624 : CertTree := (.branch false t49582 [(3,t49583),(5,t49584),(7,t49585),(9,t49586)])
theorem t25624_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,6,0,8,0,3] [] [] t25624 = true := by
  dsimp only [t25624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49582_ok,t49583_ok,t49584_ok,t49585_ok,t49586_ok]
  decide +kernel
def t25623 : CertTree := (.branch false t49577 [(3,t49578),(5,t49579),(8,t49580),(9,t49581)])
theorem t25623_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,6,8,0,0,3] [] [] t25623 = true := by
  dsimp only [t25623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49577_ok,t49578_ok,t49579_ok,t49580_ok,t49581_ok]
  decide +kernel
def t25622 : CertTree := (.dual 3335 [(139,p 0x175d72d0712830941478e41872083902),(1111,p 0x174c84202108)] [])
theorem t25622_ok : checkTreeNode 12 85 9 [1,4,7,0,2,8,6,0,0,0,3] [] [] t25622 = true := by
  decide +kernel
def t25621 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t25621_ok : checkTreeNode 12 85 9 [1,4,7,8,2,0,6,0,0,0,3] [] [] t25621 = true := by
  decide +kernel
def t25620 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25620_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,6,0,0,0,3] [8] [] t25620 = true := by
  decide +kernel
def t12608 : CertTree := (.branch false t25644 [(2,t25645),(3,t25646),(5,t25647),(7,t25648),(8,t25649)])
theorem t12608_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,6,0,0,7,3] [] [] t12608 = true := by
  dsimp only [t12608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25644_ok,t25645_ok,t25646_ok,t25647_ok,t25648_ok,t25649_ok]
  decide +kernel
def t12607 : CertTree := (.branch false t25638 [(2,t25639),(3,t25640),(5,t25641),(7,t25642),(9,t25643)])
theorem t12607_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,6,0,7,0,3] [] [] t12607 = true := by
  dsimp only [t12607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25638_ok,t25639_ok,t25640_ok,t25641_ok,t25642_ok,t25643_ok]
  decide +kernel
def t12606 : CertTree := (.branch false t25632 [(2,t25633),(3,t25634),(5,t25635),(8,t25636),(9,t25637)])
theorem t12606_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,6,7,0,0,3] [] [] t12606 = true := by
  dsimp only [t12606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25632_ok,t25633_ok,t25634_ok,t25635_ok,t25636_ok,t25637_ok]
  decide +kernel
def t12605 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t12605_ok : checkTreeNode 12 85 8 [1,4,0,0,2,7,6,0,0,0,3] [] [] t12605 = true := by
  decide +kernel
def t12604 : CertTree := (.branch false t25626 [(2,t25627),(5,t25628),(7,t25629),(8,t25630),(9,t25631)])
theorem t12604_ok : checkTreeNode 12 85 8 [1,4,0,7,2,0,6,0,0,0,3] [] [] t12604 = true := by
  dsimp only [t12604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25626_ok,t25627_ok,t25628_ok,t25629_ok,t25630_ok,t25631_ok]
  decide +kernel
def t12603 : CertTree := (.branch false t25620 [(3,t25621),(5,t25622),(7,t25623),(8,t25624),(9,t25625)])
theorem t12603_ok : checkTreeNode 12 85 8 [1,4,7,0,2,0,6,0,0,0,3] [] [] t12603 = true := by
  dsimp only [t12603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25620_ok,t25621_ok,t25622_ok,t25623_ok,t25624_ok,t25625_ok]
  decide +kernel
def t12602 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t12602_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,6,0,0,0,3] [7] [] t12602 = true := by
  decide +kernel
def t5428 : CertTree := (.branch false t12602 [(2,t12603),(3,t12604),(5,t12605),(7,t12606),(8,t12607),(9,t12608)])
theorem t5428_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,6,0,0,0,3] [] [] t5428 = true := by
  dsimp only [t5428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12602_ok,t12603_ok,t12604_ok,t12605_ok,t12606_ok,t12607_ok,t12608_ok]
  decide +kernel
end Pure12L85
