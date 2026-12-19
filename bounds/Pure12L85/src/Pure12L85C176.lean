import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188221 : CertTree := (.conflictDup 5 7 8 11)
theorem t188221_ok : checkTreeNode 12 85 14 [1,6,0,10,2,13,4,11,9,5,3] [] [] t188221 = true := by
  decide +kernel
def t188220 : CertTree := (.conflictDup 2 5 7 10)
theorem t188220_ok : checkTreeNode 12 85 14 [1,6,13,10,2,0,4,11,9,5,3] [] [] t188220 = true := by
  decide +kernel
def t188219 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188219_ok : checkTreeNode 12 85 14 [1,6,0,10,2,0,4,11,9,5,3] [13] [] t188219 = true := by
  decide +kernel
def t188218 : CertTree := (.conflictDup 4 6 8 10)
theorem t188218_ok : checkTreeNode 12 85 14 [1,6,0,9,2,13,4,12,10,5,3] [] [] t188218 = true := by
  decide +kernel
def t188217 : CertTree := (.conflictDup 1 5 7 11)
theorem t188217_ok : checkTreeNode 12 85 14 [1,6,13,9,2,0,4,12,10,5,3] [] [] t188217 = true := by
  decide +kernel
def t188216 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188216_ok : checkTreeNode 12 85 14 [1,6,0,9,2,0,4,12,10,5,3] [13] [] t188216 = true := by
  decide +kernel
def t161067 : CertTree := (.conflictDup 1 3 6 8)
theorem t161067_ok : checkTreeNode 12 85 13 [1,9,7,0,2,0,4,12,6,5,3] [] [] t161067 = true := by
  decide +kernel
def t161066 : CertTree := (.conflictDup 4 6 8 11)
theorem t161066_ok : checkTreeNode 12 85 13 [1,9,7,0,2,12,4,0,6,5,3] [] [] t161066 = true := by
  decide +kernel
def t161065 : CertTree := (.conflictDup 3 5 8 11)
theorem t161065_ok : checkTreeNode 12 85 13 [1,9,7,12,2,0,4,0,6,5,3] [] [] t161065 = true := by
  decide +kernel
def t161064 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t161064_ok : checkTreeNode 12 85 13 [1,9,7,0,2,0,4,0,6,5,3] [12] [] t161064 = true := by
  decide +kernel
def t161063 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t161063_ok : checkTreeNode 12 85 13 [1,9,6,0,2,0,4,7,12,5,3] [] [] t161063 = true := by
  decide +kernel
def t161062 : CertTree := (.conflictDup 0 3 5 7)
theorem t161062_ok : checkTreeNode 12 85 13 [1,9,6,0,2,12,4,7,0,5,3] [] [] t161062 = true := by
  decide +kernel
def t161061 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873103186)] [])
theorem t161061_ok : checkTreeNode 12 85 13 [1,9,6,12,2,0,4,7,0,5,3] [] [] t161061 = true := by
  decide +kernel
def t161060 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t161060_ok : checkTreeNode 12 85 13 [1,9,6,0,2,0,4,7,0,5,3] [12] [] t161060 = true := by
  decide +kernel
def t161059 : CertTree := (.branch false t188219 [(2,t188220),(5,t188221)])
theorem t161059_ok : checkTreeNode 12 85 13 [1,6,0,10,2,0,4,11,9,5,3] [] [] t161059 = true := by
  dsimp only [t161059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188219_ok,t188220_ok,t188221_ok]
  decide +kernel
def t161058 : CertTree := (.branch false t188216 [(2,t188217),(5,t188218)])
theorem t161058_ok : checkTreeNode 12 85 13 [1,6,0,9,2,0,4,12,10,5,3] [] [] t161058 = true := by
  dsimp only [t161058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188216_ok,t188217_ok,t188218_ok]
  decide +kernel
def t161057 : CertTree := (.conflictDup 4 7 8 11)
theorem t161057_ok : checkTreeNode 12 85 13 [1,6,0,9,2,12,4,0,10,5,3] [] [] t161057 = true := by
  decide +kernel
def t161056 : CertTree := (.conflictDup 1 3 8 11)
theorem t161056_ok : checkTreeNode 12 85 13 [1,6,12,9,2,0,4,0,10,5,3] [] [] t161056 = true := by
  decide +kernel
def t161055 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t161055_ok : checkTreeNode 12 85 13 [1,6,0,9,2,0,4,0,10,5,3] [12] [] t161055 = true := by
  decide +kernel
def t122825 : CertTree := (.branch false t161064 [(3,t161065),(5,t161066),(7,t161067)])
theorem t122825_ok : checkTreeNode 12 85 12 [1,9,7,0,2,0,4,0,6,5,3] [] [] t122825 = true := by
  dsimp only [t122825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161064_ok,t161065_ok,t161066_ok,t161067_ok]
  decide +kernel
def t122824 : CertTree := (.branch false t161060 [(3,t161061),(5,t161062),(8,t161063)])
theorem t122824_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,4,7,0,5,3] [] [] t122824 = true := by
  dsimp only [t122824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161060_ok,t161061_ok,t161062_ok,t161063_ok]
  decide +kernel
def t122823 : CertTree := (.advance 3 5 t161059)
theorem t122823_ok : checkTreeNode 12 85 12 [1,6,0,10,2,0,4,11,9,5,3] [] [] t122823 = true := by
  dsimp only [t122823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161059_ok]
  decide +kernel
def t122822 : CertTree := (.conflictDup 4 7 8 11)
theorem t122822_ok : checkTreeNode 12 85 12 [1,6,0,10,2,11,4,0,9,5,3] [] [] t122822 = true := by
  decide +kernel
def t122821 : CertTree := (.conflictDup 1 3 8 11)
theorem t122821_ok : checkTreeNode 12 85 12 [1,6,11,10,2,0,4,0,9,5,3] [] [] t122821 = true := by
  decide +kernel
def t122820 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122820_ok : checkTreeNode 12 85 12 [1,6,0,10,2,0,4,0,9,5,3] [11] [] t122820 = true := by
  decide +kernel
def t122819 : CertTree := (.conflictDup 5 7 8 10)
theorem t122819_ok : checkTreeNode 12 85 12 [1,6,0,0,2,11,4,9,10,5,3] [] [] t122819 = true := by
  decide +kernel
def t122818 : CertTree := (.conflictDup 3 5 6 8)
theorem t122818_ok : checkTreeNode 12 85 12 [1,6,0,11,2,0,4,9,10,5,3] [] [] t122818 = true := by
  decide +kernel
def t122817 : CertTree := (.conflictDup 0 3 8 11)
theorem t122817_ok : checkTreeNode 12 85 12 [1,6,11,0,2,0,4,9,10,5,3] [] [] t122817 = true := by
  decide +kernel
def t122816 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122816_ok : checkTreeNode 12 85 12 [1,6,0,0,2,0,4,9,10,5,3] [11] [] t122816 = true := by
  decide +kernel
def t122815 : CertTree := (.conflictDup 4 7 8 10)
theorem t122815_ok : checkTreeNode 12 85 12 [1,6,0,0,2,10,4,9,11,5,3] [] [] t122815 = true := by
  decide +kernel
def t122814 : CertTree := (.conflictDup 3 5 6 8)
theorem t122814_ok : checkTreeNode 12 85 12 [1,6,0,11,2,10,4,9,0,5,3] [] [] t122814 = true := by
  decide +kernel
def t122813 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t122813_ok : checkTreeNode 12 85 12 [1,6,11,0,2,10,4,9,0,5,3] [] [] t122813 = true := by
  decide +kernel
def t122812 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122812_ok : checkTreeNode 12 85 12 [1,6,0,0,2,10,4,9,0,5,3] [11] [] t122812 = true := by
  decide +kernel
def t122811 : CertTree := (.conflictDup 1 3 8 10)
theorem t122811_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,4,9,11,5,3] [] [] t122811 = true := by
  decide +kernel
def t122810 : CertTree := (.conflictDup 4 6 6 8)
theorem t122810_ok : checkTreeNode 12 85 12 [1,6,10,0,2,11,4,9,0,5,3] [] [] t122810 = true := by
  decide +kernel
def t122809 : CertTree := (.conflictDup 3 5 6 8)
theorem t122809_ok : checkTreeNode 12 85 12 [1,6,10,11,2,0,4,9,0,5,3] [] [] t122809 = true := by
  decide +kernel
def t122808 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122808_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,4,9,0,5,3] [11] [] t122808 = true := by
  decide +kernel
def t122807 : CertTree := (.branch false t161055 [(2,t161056),(5,t161057),(7,t161058)])
theorem t122807_ok : checkTreeNode 12 85 12 [1,6,0,9,2,0,4,0,10,5,3] [] [] t122807 = true := by
  dsimp only [t122807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161055_ok,t161056_ok,t161057_ok,t161058_ok]
  decide +kernel
def t122806 : CertTree := (.conflictDup 0 3 8 10)
theorem t122806_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,4,10,11,5,3] [] [] t122806 = true := by
  decide +kernel
def t122805 : CertTree := (.conflictDup 1 3 5 7)
theorem t122805_ok : checkTreeNode 12 85 12 [1,6,9,0,2,11,4,10,0,5,3] [] [] t122805 = true := by
  decide +kernel
def t122804 : CertTree := (.dual 33 [(1,p 0xb96940b49c89062873103186),(2,p 0x5cb4a05a4e4483143988),(1,p 0x5ca4a04a4e4483143988)] [])
theorem t122804_ok : checkTreeNode 12 85 12 [1,6,9,11,2,0,4,10,0,5,3] [] [] t122804 = true := by
  decide +kernel
def t122803 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122803_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,4,10,0,5,3] [11] [] t122803 = true := by
  decide +kernel
def t85795 : CertTree := (.advance 8 10 t122825)
theorem t85795_ok : checkTreeNode 12 85 11 [1,9,7,0,2,0,4,0,6,5,3] [] [] t85795 = true := by
  dsimp only [t85795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122825_ok]
  decide +kernel
def t85794 : CertTree := (.advance 6 8 t122824)
theorem t85794_ok : checkTreeNode 12 85 11 [1,9,6,0,2,0,4,7,0,5,3] [] [] t85794 = true := by
  dsimp only [t85794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122824_ok]
  decide +kernel
def t85793 : CertTree := (.conflictDup 6 8 8 10)
theorem t85793_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,4,10,9,5,3] [] [] t85793 = true := by
  decide +kernel
def t85792 : CertTree := (.conflictDup 5 7 8 10)
theorem t85792_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,4,0,9,5,3] [] [] t85792 = true := by
  decide +kernel
def t85791 : CertTree := (.branch false t122820 [(2,t122821),(5,t122822),(7,t122823)])
theorem t85791_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,4,0,9,5,3] [] [] t85791 = true := by
  dsimp only [t85791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122820_ok,t122821_ok,t122822_ok,t122823_ok]
  decide +kernel
def t85790 : CertTree := (.conflictDup 0 3 8 11)
theorem t85790_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,4,0,9,5,3] [] [] t85790 = true := by
  decide +kernel
def t85789 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85789_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,4,0,9,5,3] [10] [] t85789 = true := by
  decide +kernel
def t85788 : CertTree := (.branch false t122816 [(2,t122817),(3,t122818),(5,t122819)])
theorem t85788_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,4,9,10,5,3] [] [] t85788 = true := by
  dsimp only [t85788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122816_ok,t122817_ok,t122818_ok,t122819_ok]
  decide +kernel
def t85787 : CertTree := (.branch false t122812 [(2,t122813),(3,t122814),(8,t122815)])
theorem t85787_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,4,9,0,5,3] [] [] t85787 = true := by
  dsimp only [t85787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122812_ok,t122813_ok,t122814_ok,t122815_ok]
  decide +kernel
def t85786 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t85786_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,4,9,0,5,3] [] [] t85786 = true := by
  decide +kernel
def t85785 : CertTree := (.branch false t122808 [(3,t122809),(5,t122810),(8,t122811)])
theorem t85785_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,4,9,0,5,3] [] [] t85785 = true := by
  dsimp only [t85785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122808_ok,t122809_ok,t122810_ok,t122811_ok]
  decide +kernel
def t85784 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85784_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,4,9,0,5,3] [10] [] t85784 = true := by
  decide +kernel
def t85783 : CertTree := (.advance 3 5 t122807)
theorem t85783_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,4,0,10,5,3] [] [] t85783 = true := by
  dsimp only [t85783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122807_ok]
  decide +kernel
def t85782 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t85782_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,4,10,0,5,3] [] [] t85782 = true := by
  decide +kernel
def t85781 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t85781_ok : checkTreeNode 12 85 11 [1,6,0,9,2,10,4,0,0,5,3] [] [] t85781 = true := by
  decide +kernel
def t85780 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t85780_ok : checkTreeNode 12 85 11 [1,6,10,9,2,0,4,0,0,5,3] [] [] t85780 = true := by
  decide +kernel
def t85779 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85779_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,4,0,0,5,3] [10] [] t85779 = true := by
  decide +kernel
def t85778 : CertTree := (.conflictDup 1 3 8 10)
theorem t85778_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,4,0,10,5,3] [] [] t85778 = true := by
  decide +kernel
def t85777 : CertTree := (.branch false t122803 [(3,t122804),(5,t122805),(8,t122806)])
theorem t85777_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,4,10,0,5,3] [] [] t85777 = true := by
  dsimp only [t85777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122803_ok,t122804_ok,t122805_ok,t122806_ok]
  decide +kernel
def t85776 : CertTree := (.conflictDup 0 3 4 7)
theorem t85776_ok : checkTreeNode 12 85 11 [1,6,9,0,2,10,4,0,0,5,3] [] [] t85776 = true := by
  decide +kernel
def t85775 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t85775_ok : checkTreeNode 12 85 11 [1,6,9,10,2,0,4,0,0,5,3] [] [] t85775 = true := by
  decide +kernel
def t85774 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85774_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,4,0,0,5,3] [10] [] t85774 = true := by
  decide +kernel
def t49926 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49926_ok : checkTreeNode 12 85 10 [1,0,7,0,2,0,4,9,6,5,3] [] [] t49926 = true := by
  decide +kernel
def t49925 : CertTree := (.conflictDup 4 6 8 10)
theorem t49925_ok : checkTreeNode 12 85 10 [1,0,7,0,2,9,4,0,6,5,3] [] [] t49925 = true := by
  decide +kernel
def t49924 : CertTree := (.conflictDup 3 5 8 10)
theorem t49924_ok : checkTreeNode 12 85 10 [1,0,7,9,2,0,4,0,6,5,3] [] [] t49924 = true := by
  decide +kernel
def t49923 : CertTree := (.advance 0 2 t85795)
theorem t49923_ok : checkTreeNode 12 85 10 [1,9,7,0,2,0,4,0,6,5,3] [] [] t49923 = true := by
  dsimp only [t49923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85795_ok]
  decide +kernel
def t49922 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t49922_ok : checkTreeNode 12 85 10 [1,0,7,0,2,0,4,0,6,5,3] [9] [] t49922 = true := by
  decide +kernel
def t49921 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49921_ok : checkTreeNode 12 85 10 [1,0,7,0,2,0,4,6,9,5,3] [] [] t49921 = true := by
  decide +kernel
def t49920 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1333,p 0xa1082)] [])
theorem t49920_ok : checkTreeNode 12 85 10 [1,0,7,0,2,9,4,6,0,5,3] [] [] t49920 = true := by
  decide +kernel
def t49919 : CertTree := (.dual 20 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xe1882)] [])
theorem t49919_ok : checkTreeNode 12 85 10 [1,0,7,9,2,0,4,6,0,5,3] [] [] t49919 = true := by
  decide +kernel
def t49918 : CertTree := (.conflictDup 0 2 6 8)
theorem t49918_ok : checkTreeNode 12 85 10 [1,9,7,0,2,0,4,6,0,5,3] [] [] t49918 = true := by
  decide +kernel
def t49917 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49917_ok : checkTreeNode 12 85 10 [1,0,7,0,2,0,4,6,0,5,3] [9] [] t49917 = true := by
  decide +kernel
def t49916 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49916_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,4,9,7,5,3] [] [] t49916 = true := by
  decide +kernel
def t49915 : CertTree := (.conflictDup 4 7 8 11)
theorem t49915_ok : checkTreeNode 12 85 10 [1,0,6,0,2,9,4,0,7,5,3] [] [] t49915 = true := by
  decide +kernel
def t49914 : CertTree := (.conflictDup 2 4 8 11)
theorem t49914_ok : checkTreeNode 12 85 10 [1,0,6,9,2,0,4,0,7,5,3] [] [] t49914 = true := by
  decide +kernel
def t49913 : CertTree := (.conflictDup 1 3 8 11)
theorem t49913_ok : checkTreeNode 12 85 10 [1,9,6,0,2,0,4,0,7,5,3] [] [] t49913 = true := by
  decide +kernel
def t49912 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t49912_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,4,0,7,5,3] [9] [] t49912 = true := by
  decide +kernel
def t49911 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49911_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,4,7,9,5,3] [] [] t49911 = true := by
  decide +kernel
def t49910 : CertTree := (.conflictDup 4 6 6 8)
theorem t49910_ok : checkTreeNode 12 85 10 [1,0,6,0,2,9,4,7,0,5,3] [] [] t49910 = true := by
  decide +kernel
def t49909 : CertTree := (.conflictDup 3 5 6 8)
theorem t49909_ok : checkTreeNode 12 85 10 [1,0,6,9,2,0,4,7,0,5,3] [] [] t49909 = true := by
  decide +kernel
def t49908 : CertTree := (.advance 0 2 t85794)
theorem t49908_ok : checkTreeNode 12 85 10 [1,9,6,0,2,0,4,7,0,5,3] [] [] t49908 = true := by
  dsimp only [t49908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85794_ok]
  decide +kernel
def t49907 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49907_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,4,7,0,5,3] [9] [] t49907 = true := by
  decide +kernel
def t49906 : CertTree := (.branch false t85789 [(2,t85790),(3,t85791),(5,t85792),(7,t85793)])
theorem t49906_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,4,0,9,5,3] [] [] t49906 = true := by
  dsimp only [t49906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85789_ok,t85790_ok,t85791_ok,t85792_ok,t85793_ok]
  decide +kernel
def t49905 : CertTree := (.branch false t85784 [(2,t85785),(3,t85786),(5,t85787),(8,t85788)])
theorem t49905_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,4,9,0,5,3] [] [] t49905 = true := by
  dsimp only [t49905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85784_ok,t85785_ok,t85786_ok,t85787_ok,t85788_ok]
  decide +kernel
def t49904 : CertTree := (.dual 4 [(1,p 0x2e890838b1c318818c2),(1,p 0x4d121071618c6)] [])
theorem t49904_ok : checkTreeNode 12 85 10 [1,6,0,0,2,9,4,0,0,5,3] [] [] t49904 = true := by
  decide +kernel
def t49903 : CertTree := (.branch false t85779 [(2,t85780),(5,t85781),(7,t85782),(8,t85783)])
theorem t49903_ok : checkTreeNode 12 85 10 [1,6,0,9,2,0,4,0,0,5,3] [] [] t49903 = true := by
  dsimp only [t49903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85779_ok,t85780_ok,t85781_ok,t85782_ok,t85783_ok]
  decide +kernel
def t49902 : CertTree := (.branch false t85774 [(3,t85775),(5,t85776),(7,t85777),(8,t85778)])
theorem t49902_ok : checkTreeNode 12 85 10 [1,6,9,0,2,0,4,0,0,5,3] [] [] t49902 = true := by
  dsimp only [t49902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85774_ok,t85775_ok,t85776_ok,t85777_ok,t85778_ok]
  decide +kernel
def t49901 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49901_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,4,0,0,5,3] [9] [] t49901 = true := by
  decide +kernel
def t25882 : CertTree := (.branch false t49922 [(1,t49923),(3,t49924),(5,t49925),(7,t49926)])
theorem t25882_ok : checkTreeNode 12 85 9 [1,0,7,0,2,0,4,0,6,5,3] [] [] t25882 = true := by
  dsimp only [t25882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49922_ok,t49923_ok,t49924_ok,t49925_ok,t49926_ok]
  decide +kernel
def t25881 : CertTree := (.branch false t49917 [(1,t49918),(3,t49919),(5,t49920),(8,t49921)])
theorem t25881_ok : checkTreeNode 12 85 9 [1,0,7,0,2,0,4,6,0,5,3] [] [] t25881 = true := by
  dsimp only [t25881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49917_ok,t49918_ok,t49919_ok,t49920_ok,t49921_ok]
  decide +kernel
def t25880 : CertTree := (.branch false t49912 [(1,t49913),(3,t49914),(5,t49915),(7,t49916)])
theorem t25880_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,4,0,7,5,3] [] [] t25880 = true := by
  dsimp only [t25880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49912_ok,t49913_ok,t49914_ok,t49915_ok,t49916_ok]
  decide +kernel
def t25879 : CertTree := (.branch false t49907 [(1,t49908),(3,t49909),(5,t49910),(8,t49911)])
theorem t25879_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,4,7,0,5,3] [] [] t25879 = true := by
  dsimp only [t25879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49907_ok,t49908_ok,t49909_ok,t49910_ok,t49911_ok]
  decide +kernel
def t25878 : CertTree := (.branch false t49901 [(2,t49902),(3,t49903),(5,t49904),(7,t49905),(8,t49906)])
theorem t25878_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,4,0,0,5,3] [] [] t25878 = true := by
  dsimp only [t25878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49901_ok,t49902_ok,t49903_ok,t49904_ok,t49905_ok,t49906_ok]
  decide +kernel
def t12750 : CertTree := (.conflictDup 6 8 8 10)
theorem t12750_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,7,6,5,3] [] [] t12750 = true := by
  decide +kernel
def t12749 : CertTree := (.conflictDup 5 7 8 10)
theorem t12749_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,4,0,6,5,3] [] [] t12749 = true := by
  decide +kernel
def t12748 : CertTree := (.dual 10002 [(968,p 0x5cb41c89062873106962882),(322,p 0x42103c731438a1082),(807,p 0xa1082)] [])
theorem t12748_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,4,0,6,5,3] [] [] t12748 = true := by
  decide +kernel
def t12747 : CertTree := (.advance 9 11 t25882)
theorem t12747_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,4,0,6,5,3] [] [] t12747 = true := by
  dsimp only [t12747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25882_ok]
  decide +kernel
def t12746 : CertTree := (.conflictDup 0 2 9 11)
theorem t12746_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,4,0,6,5,3] [] [] t12746 = true := by
  decide +kernel
def t12745 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12745_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,0,6,5,3] [7] [] t12745 = true := by
  decide +kernel
def t12744 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12744_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,6,7,5,3] [] [] t12744 = true := by
  decide +kernel
def t12743 : CertTree := (.dual 10000 [(526,p 0xb96940b49c524c29252269a3082),(527,p 0x172d281a58e1882),(1052,p 0x38a1082),(263,p 0xa1082)] [])
theorem t12743_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,4,6,0,5,3] [] [] t12743 = true := by
  decide +kernel
def t12742 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t12742_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,4,6,0,5,3] [] [] t12742 = true := by
  decide +kernel
def t12741 : CertTree := (.advance 9 11 t25881)
theorem t12741_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,4,6,0,5,3] [] [] t12741 = true := by
  dsimp only [t12741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25881_ok]
  decide +kernel
def t12740 : CertTree := (.conflictDup 0 2 9 11)
theorem t12740_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,4,6,0,5,3] [] [] t12740 = true := by
  decide +kernel
def t12739 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12739_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,6,0,5,3] [7] [] t12739 = true := by
  decide +kernel
def t12738 : CertTree := (.advance 9 11 t25880)
theorem t12738_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,4,0,7,5,3] [] [] t12738 = true := by
  dsimp only [t12738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25880_ok]
  decide +kernel
def t12737 : CertTree := (.advance 9 11 t25879)
theorem t12737_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,4,7,0,5,3] [] [] t12737 = true := by
  dsimp only [t12737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25879_ok]
  decide +kernel
def t12736 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t12736_ok : checkTreeNode 12 85 8 [1,0,6,0,2,7,4,0,0,5,3] [] [] t12736 = true := by
  decide +kernel
def t12735 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t12735_ok : checkTreeNode 12 85 8 [1,0,6,7,2,0,4,0,0,5,3] [] [] t12735 = true := by
  decide +kernel
def t12734 : CertTree := (.conflictDup 0 2 9 11)
theorem t12734_ok : checkTreeNode 12 85 8 [1,7,6,0,2,0,4,0,0,5,3] [] [] t12734 = true := by
  decide +kernel
def t12733 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12733_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,4,0,0,5,3] [7] [] t12733 = true := by
  decide +kernel
def t12732 : CertTree := (.advance 9 11 t25878)
theorem t12732_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,4,0,0,5,3] [] [] t12732 = true := by
  dsimp only [t12732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25878_ok]
  decide +kernel
def t5492 : CertTree := (.branch false t12745 [(1,t12746),(2,t12747),(3,t12748),(5,t12749),(7,t12750)])
theorem t5492_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,0,6,5,3] [] [] t5492 = true := by
  dsimp only [t5492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12745_ok,t12746_ok,t12747_ok,t12748_ok,t12749_ok,t12750_ok]
  decide +kernel
def t5491 : CertTree := (.branch false t12739 [(1,t12740),(2,t12741),(3,t12742),(5,t12743),(8,t12744)])
theorem t5491_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,6,0,5,3] [] [] t5491 = true := by
  dsimp only [t5491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12739_ok,t12740_ok,t12741_ok,t12742_ok,t12743_ok,t12744_ok]
  decide +kernel
def t5490 : CertTree := (.conflictDup 4 6 9 11)
theorem t5490_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,4,0,0,5,3] [] [] t5490 = true := by
  decide +kernel
def t5489 : CertTree := (.conflictDup 3 5 9 11)
theorem t5489_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,4,0,0,5,3] [] [] t5489 = true := by
  decide +kernel
def t5488 : CertTree := (.branch false t12733 [(1,t12734),(3,t12735),(5,t12736),(7,t12737),(8,t12738)])
theorem t5488_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,4,0,0,5,3] [] [] t5488 = true := by
  dsimp only [t5488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12733_ok,t12734_ok,t12735_ok,t12736_ok,t12737_ok,t12738_ok]
  decide +kernel
def t5487 : CertTree := (.advance 0 2 t12732)
theorem t5487_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,4,0,0,5,3] [] [] t5487 = true := by
  dsimp only [t5487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12732_ok]
  decide +kernel
def t5486 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t5486_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,0,0,5,3] [6] [] t5486 = true := by
  decide +kernel
def t1988 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t1988_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,4,0,0,3] [5] [] t1988 = true := by
  decide +kernel
def t1987 : CertTree := (.branch false t5486 [(1,t5487),(2,t5488),(3,t5489),(5,t5490),(7,t5491),(8,t5492)])
theorem t1987_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,0,5,3] [] [] t1987 = true := by
  dsimp only [t1987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5486_ok,t5487_ok,t5488_ok,t5489_ok,t5490_ok,t5491_ok,t5492_ok]
  decide +kernel
end Pure12L85
