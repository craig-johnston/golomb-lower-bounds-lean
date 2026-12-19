import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185674 : CertTree := (.dual 10000 [(1333,p 0x44731458a41842082102),(667,p 0x111cc5162106)] [])
theorem t185674_ok : checkTreeNode 12 85 13 [2,7,10,0,1,0,4,12,6,5,3] [] [] t185674 = true := by
  decide +kernel
def t185673 : CertTree := (.conflictDup 1 3 4 7)
theorem t185673_ok : checkTreeNode 12 85 13 [2,7,10,0,1,12,4,0,6,5,3] [] [] t185673 = true := by
  decide +kernel
def t185672 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t185672_ok : checkTreeNode 12 85 13 [2,7,10,12,1,0,4,0,6,5,3] [] [] t185672 = true := by
  decide +kernel
def t185671 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t185671_ok : checkTreeNode 12 85 13 [2,7,10,0,1,0,4,0,6,5,3] [12] [] t185671 = true := by
  decide +kernel
def t185670 : CertTree := (.conflictDup 5 7 8 10)
theorem t185670_ok : checkTreeNode 12 85 13 [2,7,6,0,1,12,4,10,11,5,3] [] [] t185670 = true := by
  decide +kernel
def t185669 : CertTree := (.conflictDup 2 5 8 11)
theorem t185669_ok : checkTreeNode 12 85 13 [2,7,6,12,1,0,4,10,11,5,3] [] [] t185669 = true := by
  decide +kernel
def t185668 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185668_ok : checkTreeNode 12 85 13 [2,7,6,0,1,0,4,10,11,5,3] [12] [] t185668 = true := by
  decide +kernel
def t185667 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185667_ok : checkTreeNode 12 85 13 [2,5,0,10,1,0,4,12,8,6,3] [] [] t185667 = true := by
  decide +kernel
def t185666 : CertTree := (.conflictDup 4 7 8 11)
theorem t185666_ok : checkTreeNode 12 85 13 [2,5,0,10,1,12,4,0,8,6,3] [] [] t185666 = true := by
  decide +kernel
def t185665 : CertTree := (.conflictDup 1 3 8 11)
theorem t185665_ok : checkTreeNode 12 85 13 [2,5,12,10,1,0,4,0,8,6,3] [] [] t185665 = true := by
  decide +kernel
def t185664 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185664_ok : checkTreeNode 12 85 13 [2,5,0,10,1,0,4,0,8,6,3] [12] [] t185664 = true := by
  decide +kernel
def t185663 : CertTree := (.conflictDup 4 7 8 10)
theorem t185663_ok : checkTreeNode 12 85 13 [2,5,8,0,1,12,4,10,11,6,3] [] [] t185663 = true := by
  decide +kernel
def t185662 : CertTree := (.conflictDup 2 4 8 11)
theorem t185662_ok : checkTreeNode 12 85 13 [2,5,8,12,1,0,4,10,11,6,3] [] [] t185662 = true := by
  decide +kernel
def t185661 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185661_ok : checkTreeNode 12 85 13 [2,5,8,0,1,0,4,10,11,6,3] [12] [] t185661 = true := by
  decide +kernel
def t185660 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185660_ok : checkTreeNode 12 85 13 [2,5,0,9,1,0,4,12,6,8,3] [] [] t185660 = true := by
  decide +kernel
def t185659 : CertTree := (.conflictDup 4 7 8 11)
theorem t185659_ok : checkTreeNode 12 85 13 [2,5,0,9,1,12,4,0,6,8,3] [] [] t185659 = true := by
  decide +kernel
def t185658 : CertTree := (.conflictDup 1 3 8 11)
theorem t185658_ok : checkTreeNode 12 85 13 [2,5,12,9,1,0,4,0,6,8,3] [] [] t185658 = true := by
  decide +kernel
def t185657 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185657_ok : checkTreeNode 12 85 13 [2,5,0,9,1,0,4,0,6,8,3] [12] [] t185657 = true := by
  decide +kernel
def t156855 : CertTree := (.branch false t185671 [(3,t185672),(5,t185673),(7,t185674)])
theorem t156855_ok : checkTreeNode 12 85 12 [2,7,10,0,1,0,4,0,6,5,3] [] [] t156855 = true := by
  dsimp only [t156855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185671_ok,t185672_ok,t185673_ok,t185674_ok]
  decide +kernel
def t156854 : CertTree := (.branch false t185668 [(3,t185669),(5,t185670)])
theorem t156854_ok : checkTreeNode 12 85 12 [2,7,6,0,1,0,4,10,11,5,3] [] [] t156854 = true := by
  dsimp only [t156854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185668_ok,t185669_ok,t185670_ok]
  decide +kernel
def t156853 : CertTree := (.conflictDup 0 3 5 7)
theorem t156853_ok : checkTreeNode 12 85 12 [2,7,6,0,1,11,4,10,0,5,3] [] [] t156853 = true := by
  decide +kernel
def t156852 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t156852_ok : checkTreeNode 12 85 12 [2,7,6,11,1,0,4,10,0,5,3] [] [] t156852 = true := by
  decide +kernel
def t156851 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156851_ok : checkTreeNode 12 85 12 [2,7,6,0,1,0,4,10,0,5,3] [11] [] t156851 = true := by
  decide +kernel
def t156850 : CertTree := (.branch false t185664 [(2,t185665),(5,t185666),(7,t185667)])
theorem t156850_ok : checkTreeNode 12 85 12 [2,5,0,10,1,0,4,0,8,6,3] [] [] t156850 = true := by
  dsimp only [t156850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185664_ok,t185665_ok,t185666_ok,t185667_ok]
  decide +kernel
def t156849 : CertTree := (.conflictDup 0 3 8 10)
theorem t156849_ok : checkTreeNode 12 85 12 [2,5,10,0,1,0,4,8,11,6,3] [] [] t156849 = true := by
  decide +kernel
def t156848 : CertTree := (.conflictDup 4 6 6 8)
theorem t156848_ok : checkTreeNode 12 85 12 [2,5,10,0,1,11,4,8,0,6,3] [] [] t156848 = true := by
  decide +kernel
def t156847 : CertTree := (.conflictDup 3 5 6 8)
theorem t156847_ok : checkTreeNode 12 85 12 [2,5,10,11,1,0,4,8,0,6,3] [] [] t156847 = true := by
  decide +kernel
def t156846 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156846_ok : checkTreeNode 12 85 12 [2,5,10,0,1,0,4,8,0,6,3] [11] [] t156846 = true := by
  decide +kernel
def t156845 : CertTree := (.conflictDup 0 3 6 8)
theorem t156845_ok : checkTreeNode 12 85 12 [2,5,8,0,1,0,4,11,10,6,3] [] [] t156845 = true := by
  decide +kernel
def t156844 : CertTree := (.conflictDup 4 7 8 10)
theorem t156844_ok : checkTreeNode 12 85 12 [2,5,8,0,1,11,4,0,10,6,3] [] [] t156844 = true := by
  decide +kernel
def t156843 : CertTree := (.conflictDup 2 4 8 11)
theorem t156843_ok : checkTreeNode 12 85 12 [2,5,8,11,1,0,4,0,10,6,3] [] [] t156843 = true := by
  decide +kernel
def t156842 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t156842_ok : checkTreeNode 12 85 12 [2,5,8,0,1,0,4,0,10,6,3] [11] [] t156842 = true := by
  decide +kernel
def t156841 : CertTree := (.branch false t185661 [(3,t185662),(5,t185663)])
theorem t156841_ok : checkTreeNode 12 85 12 [2,5,8,0,1,0,4,10,11,6,3] [] [] t156841 = true := by
  dsimp only [t156841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185661_ok,t185662_ok,t185663_ok]
  decide +kernel
def t156840 : CertTree := (.conflictDup 0 3 5 7)
theorem t156840_ok : checkTreeNode 12 85 12 [2,5,8,0,1,11,4,10,0,6,3] [] [] t156840 = true := by
  decide +kernel
def t156839 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t156839_ok : checkTreeNode 12 85 12 [2,5,8,11,1,0,4,10,0,6,3] [] [] t156839 = true := by
  decide +kernel
def t156838 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156838_ok : checkTreeNode 12 85 12 [2,5,8,0,1,0,4,10,0,6,3] [11] [] t156838 = true := by
  decide +kernel
def t156837 : CertTree := (.branch false t185657 [(2,t185658),(5,t185659),(7,t185660)])
theorem t156837_ok : checkTreeNode 12 85 12 [2,5,0,9,1,0,4,0,6,8,3] [] [] t156837 = true := by
  dsimp only [t156837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185657_ok,t185658_ok,t185659_ok,t185660_ok]
  decide +kernel
def t116873 : CertTree := (.conflictDup 6 8 8 11)
theorem t116873_ok : checkTreeNode 12 85 11 [2,7,0,0,1,0,4,10,6,5,3] [] [] t116873 = true := by
  decide +kernel
def t116872 : CertTree := (.conflictDup 5 7 8 11)
theorem t116872_ok : checkTreeNode 12 85 11 [2,7,0,0,1,10,4,0,6,5,3] [] [] t116872 = true := by
  decide +kernel
def t116871 : CertTree := (.conflictDup 3 5 8 10)
theorem t116871_ok : checkTreeNode 12 85 11 [2,7,0,10,1,0,4,0,6,5,3] [] [] t116871 = true := by
  decide +kernel
def t116870 : CertTree := (.advance 8 10 t156855)
theorem t116870_ok : checkTreeNode 12 85 11 [2,7,10,0,1,0,4,0,6,5,3] [] [] t116870 = true := by
  dsimp only [t116870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156855_ok]
  decide +kernel
def t116869 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116869_ok : checkTreeNode 12 85 11 [2,7,0,0,1,0,4,0,6,5,3] [10] [] t116869 = true := by
  decide +kernel
def t116868 : CertTree := (.conflictDup 0 3 8 10)
theorem t116868_ok : checkTreeNode 12 85 11 [2,7,6,0,1,0,4,0,10,5,3] [] [] t116868 = true := by
  decide +kernel
def t116867 : CertTree := (.branch false t156851 [(3,t156852),(5,t156853),(8,t156854)])
theorem t116867_ok : checkTreeNode 12 85 11 [2,7,6,0,1,0,4,10,0,5,3] [] [] t116867 = true := by
  dsimp only [t116867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156851_ok,t156852_ok,t156853_ok,t156854_ok]
  decide +kernel
def t116866 : CertTree := (.conflictDup 0 3 4 7)
theorem t116866_ok : checkTreeNode 12 85 11 [2,7,6,0,1,10,4,0,0,5,3] [] [] t116866 = true := by
  decide +kernel
def t116865 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t116865_ok : checkTreeNode 12 85 11 [2,7,6,10,1,0,4,0,0,5,3] [] [] t116865 = true := by
  decide +kernel
def t116864 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116864_ok : checkTreeNode 12 85 11 [2,7,6,0,1,0,4,0,0,5,3] [10] [] t116864 = true := by
  decide +kernel
def t116863 : CertTree := (.conflictDup 6 8 8 10)
theorem t116863_ok : checkTreeNode 12 85 11 [2,5,0,0,1,0,4,10,8,6,3] [] [] t116863 = true := by
  decide +kernel
def t116862 : CertTree := (.conflictDup 5 7 8 10)
theorem t116862_ok : checkTreeNode 12 85 11 [2,5,0,0,1,10,4,0,8,6,3] [] [] t116862 = true := by
  decide +kernel
def t116861 : CertTree := (.advance 3 5 t156850)
theorem t116861_ok : checkTreeNode 12 85 11 [2,5,0,10,1,0,4,0,8,6,3] [] [] t116861 = true := by
  dsimp only [t116861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156850_ok]
  decide +kernel
def t116860 : CertTree := (.conflictDup 0 3 8 11)
theorem t116860_ok : checkTreeNode 12 85 11 [2,5,10,0,1,0,4,0,8,6,3] [] [] t116860 = true := by
  decide +kernel
def t116859 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116859_ok : checkTreeNode 12 85 11 [2,5,0,0,1,0,4,0,8,6,3] [10] [] t116859 = true := by
  decide +kernel
def t116858 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t116858_ok : checkTreeNode 12 85 11 [2,5,0,0,1,0,4,8,10,6,3] [] [] t116858 = true := by
  decide +kernel
def t116857 : CertTree := (.dual 2 [(1,p 0xa4a458e18c4)] [])
theorem t116857_ok : checkTreeNode 12 85 11 [2,5,0,0,1,10,4,8,0,6,3] [] [] t116857 = true := by
  decide +kernel
def t116856 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116856_ok : checkTreeNode 12 85 11 [2,5,0,10,1,0,4,8,0,6,3] [] [] t116856 = true := by
  decide +kernel
def t116855 : CertTree := (.branch false t156846 [(3,t156847),(5,t156848),(8,t156849)])
theorem t116855_ok : checkTreeNode 12 85 11 [2,5,10,0,1,0,4,8,0,6,3] [] [] t116855 = true := by
  dsimp only [t116855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156846_ok,t156847_ok,t156848_ok,t156849_ok]
  decide +kernel
def t116854 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116854_ok : checkTreeNode 12 85 11 [2,5,0,0,1,0,4,8,0,6,3] [10] [] t116854 = true := by
  decide +kernel
def t116853 : CertTree := (.branch false t156842 [(3,t156843),(5,t156844),(7,t156845)])
theorem t116853_ok : checkTreeNode 12 85 11 [2,5,8,0,1,0,4,0,10,6,3] [] [] t116853 = true := by
  dsimp only [t116853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156842_ok,t156843_ok,t156844_ok,t156845_ok]
  decide +kernel
def t116852 : CertTree := (.branch false t156838 [(3,t156839),(5,t156840),(8,t156841)])
theorem t116852_ok : checkTreeNode 12 85 11 [2,5,8,0,1,0,4,10,0,6,3] [] [] t116852 = true := by
  dsimp only [t116852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156838_ok,t156839_ok,t156840_ok,t156841_ok]
  decide +kernel
def t116851 : CertTree := (.conflictDup 0 3 4 7)
theorem t116851_ok : checkTreeNode 12 85 11 [2,5,8,0,1,10,4,0,0,6,3] [] [] t116851 = true := by
  decide +kernel
def t116850 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t116850_ok : checkTreeNode 12 85 11 [2,5,8,10,1,0,4,0,0,6,3] [] [] t116850 = true := by
  decide +kernel
def t116849 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116849_ok : checkTreeNode 12 85 11 [2,5,8,0,1,0,4,0,0,6,3] [10] [] t116849 = true := by
  decide +kernel
def t116848 : CertTree := (.advance 9 11 t156837)
theorem t116848_ok : checkTreeNode 12 85 11 [2,5,0,9,1,0,4,0,6,8,3] [] [] t116848 = true := by
  dsimp only [t116848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156837_ok]
  decide +kernel
def t77823 : CertTree := (.branch false t116869 [(2,t116870),(3,t116871),(5,t116872),(7,t116873)])
theorem t77823_ok : checkTreeNode 12 85 10 [2,7,0,0,1,0,4,0,6,5,3] [] [] t77823 = true := by
  dsimp only [t77823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116869_ok,t116870_ok,t116871_ok,t116872_ok,t116873_ok]
  decide +kernel
def t77822 : CertTree := (.branch false t116864 [(3,t116865),(5,t116866),(7,t116867),(8,t116868)])
theorem t77822_ok : checkTreeNode 12 85 10 [2,7,6,0,1,0,4,0,0,5,3] [] [] t77822 = true := by
  dsimp only [t77822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116864_ok,t116865_ok,t116866_ok,t116867_ok,t116868_ok]
  decide +kernel
def t77821 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77821_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,4,9,5,7,3] [] [] t77821 = true := by
  decide +kernel
def t77820 : CertTree := (.conflictDup 4 6 9 11)
theorem t77820_ok : checkTreeNode 12 85 10 [2,6,0,0,1,9,4,0,5,7,3] [] [] t77820 = true := by
  decide +kernel
def t77819 : CertTree := (.conflictDup 3 5 9 11)
theorem t77819_ok : checkTreeNode 12 85 10 [2,6,0,9,1,0,4,0,5,7,3] [] [] t77819 = true := by
  decide +kernel
def t77818 : CertTree := (.conflictDup 1 3 8 11)
theorem t77818_ok : checkTreeNode 12 85 10 [2,6,9,0,1,0,4,0,5,7,3] [] [] t77818 = true := by
  decide +kernel
def t77817 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77817_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,4,0,5,7,3] [9] [] t77817 = true := by
  decide +kernel
def t77816 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162906)] [])
theorem t77816_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,4,0,9,7,3] [] [] t77816 = true := by
  decide +kernel
def t77815 : CertTree := (.conflictDup 0 3 6 8)
theorem t77815_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,4,9,0,7,3] [] [] t77815 = true := by
  decide +kernel
def t77814 : CertTree := (.conflictDup 4 6 9 11)
theorem t77814_ok : checkTreeNode 12 85 10 [2,6,5,0,1,9,4,0,0,7,3] [] [] t77814 = true := by
  decide +kernel
def t77813 : CertTree := (.conflictDup 3 5 9 11)
theorem t77813_ok : checkTreeNode 12 85 10 [2,6,5,9,1,0,4,0,0,7,3] [] [] t77813 = true := by
  decide +kernel
def t77812 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77812_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,4,0,0,7,3] [9] [] t77812 = true := by
  decide +kernel
def t77811 : CertTree := (.branch false t116859 [(2,t116860),(3,t116861),(5,t116862),(7,t116863)])
theorem t77811_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,4,0,8,6,3] [] [] t77811 = true := by
  dsimp only [t77811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116859_ok,t116860_ok,t116861_ok,t116862_ok,t116863_ok]
  decide +kernel
def t77810 : CertTree := (.branch false t116854 [(2,t116855),(3,t116856),(5,t116857),(8,t116858)])
theorem t77810_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,4,8,0,6,3] [] [] t77810 = true := by
  dsimp only [t77810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116854_ok,t116855_ok,t116856_ok,t116857_ok,t116858_ok]
  decide +kernel
def t77809 : CertTree := (.branch false t116849 [(3,t116850),(5,t116851),(7,t116852),(8,t116853)])
theorem t77809_ok : checkTreeNode 12 85 10 [2,5,8,0,1,0,4,0,0,6,3] [] [] t77809 = true := by
  dsimp only [t77809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116849_ok,t116850_ok,t116851_ok,t116852_ok,t116853_ok]
  decide +kernel
def t77808 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t77808_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,4,9,6,8,3] [] [] t77808 = true := by
  decide +kernel
def t77807 : CertTree := (.conflictDup 4 7 8 10)
theorem t77807_ok : checkTreeNode 12 85 10 [2,5,0,0,1,9,4,0,6,8,3] [] [] t77807 = true := by
  decide +kernel
def t77806 : CertTree := (.advance 3 5 t116848)
theorem t77806_ok : checkTreeNode 12 85 10 [2,5,0,9,1,0,4,0,6,8,3] [] [] t77806 = true := by
  dsimp only [t77806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116848_ok]
  decide +kernel
def t77805 : CertTree := (.conflictDup 1 3 8 10)
theorem t77805_ok : checkTreeNode 12 85 10 [2,5,9,0,1,0,4,0,6,8,3] [] [] t77805 = true := by
  decide +kernel
def t77804 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77804_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,4,0,6,8,3] [9] [] t77804 = true := by
  decide +kernel
def t42194 : CertTree := (.advance 0 2 t77823)
theorem t42194_ok : checkTreeNode 12 85 9 [2,7,0,0,1,0,4,0,6,5,3] [] [] t42194 = true := by
  dsimp only [t42194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77823_ok]
  decide +kernel
def t42193 : CertTree := (.advance 0 2 t77822)
theorem t42193_ok : checkTreeNode 12 85 9 [2,7,6,0,1,0,4,0,0,5,3] [] [] t42193 = true := by
  dsimp only [t42193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77822_ok]
  decide +kernel
def t42192 : CertTree := (.branch false t77817 [(2,t77818),(3,t77819),(5,t77820),(7,t77821)])
theorem t42192_ok : checkTreeNode 12 85 9 [2,6,0,0,1,0,4,0,5,7,3] [] [] t42192 = true := by
  dsimp only [t42192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77817_ok,t77818_ok,t77819_ok,t77820_ok,t77821_ok]
  decide +kernel
def t42191 : CertTree := (.branch false t77812 [(3,t77813),(5,t77814),(7,t77815),(8,t77816)])
theorem t42191_ok : checkTreeNode 12 85 9 [2,6,5,0,1,0,4,0,0,7,3] [] [] t42191 = true := by
  dsimp only [t42191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77812_ok,t77813_ok,t77814_ok,t77815_ok,t77816_ok]
  decide +kernel
def t42190 : CertTree := (.advance 9 11 t77811)
theorem t42190_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,4,0,8,6,3] [] [] t42190 = true := by
  dsimp only [t42190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77811_ok]
  decide +kernel
def t42189 : CertTree := (.advance 9 11 t77810)
theorem t42189_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,4,8,0,6,3] [] [] t42189 = true := by
  dsimp only [t42189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77810_ok]
  decide +kernel
def t42188 : CertTree := (.conflictDup 4 6 9 11)
theorem t42188_ok : checkTreeNode 12 85 9 [2,5,0,0,1,8,4,0,0,6,3] [] [] t42188 = true := by
  decide +kernel
def t42187 : CertTree := (.conflictDup 3 5 9 11)
theorem t42187_ok : checkTreeNode 12 85 9 [2,5,0,8,1,0,4,0,0,6,3] [] [] t42187 = true := by
  decide +kernel
def t42186 : CertTree := (.advance 9 11 t77809)
theorem t42186_ok : checkTreeNode 12 85 9 [2,5,8,0,1,0,4,0,0,6,3] [] [] t42186 = true := by
  dsimp only [t42186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77809_ok]
  decide +kernel
def t42185 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42185_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,4,0,0,6,3] [8] [] t42185 = true := by
  decide +kernel
def t42184 : CertTree := (.branch false t77804 [(2,t77805),(3,t77806),(5,t77807),(7,t77808)])
theorem t42184_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,4,0,6,8,3] [] [] t42184 = true := by
  dsimp only [t42184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77804_ok,t77805_ok,t77806_ok,t77807_ok,t77808_ok]
  decide +kernel
def t42183 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42183_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,4,8,6,0,3] [] [] t42183 = true := by
  decide +kernel
def t42182 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42182_ok : checkTreeNode 12 85 9 [2,5,0,0,1,8,4,0,6,0,3] [] [] t42182 = true := by
  decide +kernel
def t42181 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e4c9314398834618828c2),(1,p 0x172d492e4a0e44831439882c518828c2),(6,p 0x5294)] [])
theorem t42181_ok : checkTreeNode 12 85 9 [2,5,0,8,1,0,4,0,6,0,3] [] [] t42181 = true := by
  decide +kernel
def t42180 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t42180_ok : checkTreeNode 12 85 9 [2,5,8,0,1,0,4,0,6,0,3] [] [] t42180 = true := by
  decide +kernel
def t42179 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42179_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,4,0,6,0,3] [8] [] t42179 = true := by
  decide +kernel
def t42178 : CertTree := (.conflictDup 1 3 9 11)
theorem t42178_ok : checkTreeNode 12 85 9 [2,5,6,0,1,0,4,0,0,8,3] [] [] t42178 = true := by
  decide +kernel
def t42177 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t42177_ok : checkTreeNode 12 85 9 [2,5,6,0,1,0,4,0,8,0,3] [] [] t42177 = true := by
  decide +kernel
def t42176 : CertTree := (.dual 11 [(1,p 0x175cb4a05a4e4c931478c41852082902)] [])
theorem t42176_ok : checkTreeNode 12 85 9 [2,5,6,0,1,0,4,8,0,0,3] [] [] t42176 = true := by
  decide +kernel
def t42175 : CertTree := (.conflictDup 0 3 4 7)
theorem t42175_ok : checkTreeNode 12 85 9 [2,5,6,0,1,8,4,0,0,0,3] [] [] t42175 = true := by
  decide +kernel
def t42174 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t42174_ok : checkTreeNode 12 85 9 [2,5,6,8,1,0,4,0,0,0,3] [] [] t42174 = true := by
  decide +kernel
def t42173 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t42173_ok : checkTreeNode 12 85 9 [2,5,6,0,1,0,4,0,0,0,3] [8] [] t42173 = true := by
  decide +kernel
def t21025 : CertTree := (.conflictDup 6 8 8 10)
theorem t21025_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,4,7,6,5,3] [] [] t21025 = true := by
  decide +kernel
def t21024 : CertTree := (.conflictDup 4 6 9 11)
theorem t21024_ok : checkTreeNode 12 85 8 [2,0,0,0,1,7,4,0,6,5,3] [] [] t21024 = true := by
  decide +kernel
def t21023 : CertTree := (.conflictDup 3 5 9 11)
theorem t21023_ok : checkTreeNode 12 85 8 [2,0,0,7,1,0,4,0,6,5,3] [] [] t21023 = true := by
  decide +kernel
def t21022 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21022_ok : checkTreeNode 12 85 8 [2,0,7,0,1,0,4,0,6,5,3] [] [] t21022 = true := by
  decide +kernel
def t21021 : CertTree := (.advance 9 11 t42194)
theorem t21021_ok : checkTreeNode 12 85 8 [2,7,0,0,1,0,4,0,6,5,3] [] [] t21021 = true := by
  dsimp only [t21021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42194_ok]
  decide +kernel
def t21020 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21020_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,4,0,6,5,3] [7] [] t21020 = true := by
  decide +kernel
def t21019 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21019_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,4,0,7,5,3] [] [] t21019 = true := by
  decide +kernel
def t21018 : CertTree := (.dual 9998 [(72,p 0xb96940b49cb96629120831e3082),(719,p 0xb96940b49c990628f1883162882),(216,p 0xb96940a49c890628b14830e1882),(2590,p 0x1084)] [])
theorem t21018_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,4,7,0,5,3] [] [] t21018 = true := by
  decide +kernel
def t21017 : CertTree := (.conflictDup 4 6 9 11)
theorem t21017_ok : checkTreeNode 12 85 8 [2,0,6,0,1,7,4,0,0,5,3] [] [] t21017 = true := by
  decide +kernel
def t21016 : CertTree := (.conflictDup 3 5 9 11)
theorem t21016_ok : checkTreeNode 12 85 8 [2,0,6,7,1,0,4,0,0,5,3] [] [] t21016 = true := by
  decide +kernel
def t21015 : CertTree := (.advance 9 11 t42193)
theorem t21015_ok : checkTreeNode 12 85 8 [2,7,6,0,1,0,4,0,0,5,3] [] [] t21015 = true := by
  dsimp only [t21015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42193_ok]
  decide +kernel
def t21014 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21014_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,4,0,0,5,3] [7] [] t21014 = true := by
  decide +kernel
def t21013 : CertTree := (.conflictDup 6 8 8 10)
theorem t21013_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,4,7,5,6,3] [] [] t21013 = true := by
  decide +kernel
def t21012 : CertTree := (.conflictDup 5 7 8 10)
theorem t21012_ok : checkTreeNode 12 85 8 [2,0,0,0,1,7,4,0,5,6,3] [] [] t21012 = true := by
  decide +kernel
def t21011 : CertTree := (.dual 5000 [(284,p 0x5cb41c99062873106962882),(199,p 0x5cb41c88e62873106962882),(85,p 0x842078e628731048a1082),(57,p 0x18c60a1082)] [])
theorem t21011_ok : checkTreeNode 12 85 8 [2,0,0,7,1,0,4,0,5,6,3] [] [] t21011 = true := by
  decide +kernel
def t21010 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21010_ok : checkTreeNode 12 85 8 [2,0,7,0,1,0,4,0,5,6,3] [] [] t21010 = true := by
  decide +kernel
def t21009 : CertTree := (.conflictDup 0 2 9 11)
theorem t21009_ok : checkTreeNode 12 85 8 [2,7,0,0,1,0,4,0,5,6,3] [] [] t21009 = true := by
  decide +kernel
def t21008 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21008_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,4,0,5,6,3] [7] [] t21008 = true := by
  decide +kernel
def t21007 : CertTree := (.advance 0 2 t42192)
theorem t21007_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,4,0,5,7,3] [] [] t21007 = true := by
  dsimp only [t21007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42192_ok]
  decide +kernel
def t21006 : CertTree := (.dual 42 [(3,p 0x172d4916a40b51c992628f34518828c2),(1,p 0x172d4916a40a51c890628d2c518828c2),(1,p 0x2d4a1a318a1c318818c2)] [])
theorem t21006_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,4,7,5,0,3] [] [] t21006 = true := by
  decide +kernel
def t21005 : CertTree := (.conflictDup 0 2 4 6)
theorem t21005_ok : checkTreeNode 12 85 8 [2,6,0,0,1,7,4,0,5,0,3] [] [] t21005 = true := by
  decide +kernel
def t21004 : CertTree := (.conflictDup 0 2 3 5)
theorem t21004_ok : checkTreeNode 12 85 8 [2,6,0,7,1,0,4,0,5,0,3] [] [] t21004 = true := by
  decide +kernel
def t21003 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21003_ok : checkTreeNode 12 85 8 [2,6,7,0,1,0,4,0,5,0,3] [] [] t21003 = true := by
  decide +kernel
def t21002 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21002_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,4,0,5,0,3] [7] [] t21002 = true := by
  decide +kernel
def t21001 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21001_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,4,0,7,6,3] [] [] t21001 = true := by
  decide +kernel
def t21000 : CertTree := (.dual 10001 [(660,p 0xb96940b49c990628f1883162882),(283,p 0xb96940b49c890628d1483162882),(48,p 0xb94940949c890628b14830e1882),(566,p 0x12948d18c50e1882)] [])
theorem t21000_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,4,7,0,6,3] [] [] t21000 = true := by
  decide +kernel
def t20999 : CertTree := (.dual 10000 [(588,p 0xbae5a0e2d0610828f1c831a2882),(294,p 0x5d1210710830910830e1882),(294,p 0x2e890838910830e1882),(295,p 0x2a890838910830e1882),(294,p 0xa90840910830e1882)] [])
theorem t20999_ok : checkTreeNode 12 85 8 [2,0,5,0,1,7,4,0,0,6,3] [] [] t20999 = true := by
  decide +kernel
def t20998 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t20998_ok : checkTreeNode 12 85 8 [2,0,5,7,1,0,4,0,0,6,3] [] [] t20998 = true := by
  decide +kernel
def t20997 : CertTree := (.conflictDup 0 2 9 11)
theorem t20997_ok : checkTreeNode 12 85 8 [2,7,5,0,1,0,4,0,0,6,3] [] [] t20997 = true := by
  decide +kernel
def t20996 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20996_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,4,0,0,6,3] [7] [] t20996 = true := by
  decide +kernel
def t20995 : CertTree := (.advance 0 2 t42191)
theorem t20995_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,4,0,0,7,3] [] [] t20995 = true := by
  dsimp only [t20995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42191_ok]
  decide +kernel
def t20994 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t20994_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,4,0,7,0,3] [] [] t20994 = true := by
  decide +kernel
def t20993 : CertTree := (.conflictDup 1 3 6 8)
theorem t20993_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,4,7,0,0,3] [] [] t20993 = true := by
  decide +kernel
def t20992 : CertTree := (.conflictDup 1 3 5 7)
theorem t20992_ok : checkTreeNode 12 85 8 [2,6,5,0,1,7,4,0,0,0,3] [] [] t20992 = true := by
  decide +kernel
def t20991 : CertTree := (.conflictDup 0 2 3 5)
theorem t20991_ok : checkTreeNode 12 85 8 [2,6,5,7,1,0,4,0,0,0,3] [] [] t20991 = true := by
  decide +kernel
def t20990 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t20990_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,4,0,0,0,3] [7] [] t20990 = true := by
  decide +kernel
def t20989 : CertTree := (.branch false t42185 [(2,t42186),(3,t42187),(5,t42188),(7,t42189),(8,t42190)])
theorem t20989_ok : checkTreeNode 12 85 8 [2,5,0,0,1,0,4,0,0,6,3] [] [] t20989 = true := by
  dsimp only [t20989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42185_ok,t42186_ok,t42187_ok,t42188_ok,t42189_ok,t42190_ok]
  decide +kernel
def t20988 : CertTree := (.branch false t42179 [(2,t42180),(3,t42181),(5,t42182),(7,t42183),(9,t42184)])
theorem t20988_ok : checkTreeNode 12 85 8 [2,5,0,0,1,0,4,0,6,0,3] [] [] t20988 = true := by
  dsimp only [t20988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42179_ok,t42180_ok,t42181_ok,t42182_ok,t42183_ok,t42184_ok]
  decide +kernel
def t20987 : CertTree := (.branch false t42173 [(3,t42174),(5,t42175),(7,t42176),(8,t42177),(9,t42178)])
theorem t20987_ok : checkTreeNode 12 85 8 [2,5,6,0,1,0,4,0,0,0,3] [] [] t20987 = true := by
  dsimp only [t20987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42173_ok,t42174_ok,t42175_ok,t42176_ok,t42177_ok,t42178_ok]
  decide +kernel
def t9940 : CertTree := (.branch false t21020 [(1,t21021),(2,t21022),(3,t21023),(5,t21024),(7,t21025)])
theorem t9940_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,4,0,6,5,3] [] [] t9940 = true := by
  dsimp only [t9940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21020_ok,t21021_ok,t21022_ok,t21023_ok,t21024_ok,t21025_ok]
  decide +kernel
def t9939 : CertTree := (.dual 10003 [(163,p 0x172d281693972cc52289e3882),(598,p 0x172d2816939120c51e5962882),(272,p 0x172d2814939120c51658e1882),(652,p 0x38a1082)] [])
theorem t9939_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,4,6,0,5,3] [] [] t9939 = true := by
  decide +kernel
def t9938 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t9938_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,4,0,0,5,3] [] [] t9938 = true := by
  decide +kernel
def t9937 : CertTree := (.dual 10001 [(73,p 0x175cb41cb92628931079e3882),(752,p 0x175cb41c99062873106962882),(154,p 0x174c841c78e62873105962882),(97,p 0x26421018c60a1082),(744,p 0x25290a1082),(97,p 0xa1082)] [])
theorem t9937_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,4,0,0,5,3] [] [] t9937 = true := by
  decide +kernel
def t9936 : CertTree := (.branch false t21014 [(1,t21015),(3,t21016),(5,t21017),(7,t21018),(8,t21019)])
theorem t9936_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,4,0,0,5,3] [] [] t9936 = true := by
  dsimp only [t9936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21014_ok,t21015_ok,t21016_ok,t21017_ok,t21018_ok,t21019_ok]
  decide +kernel
def t9935 : CertTree := (.conflictDup 0 2 9 11)
theorem t9935_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,4,0,0,5,3] [] [] t9935 = true := by
  decide +kernel
def t9934 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t9934_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,4,0,0,5,3] [6] [] t9934 = true := by
  decide +kernel
def t9933 : CertTree := (.branch false t21008 [(1,t21009),(2,t21010),(3,t21011),(5,t21012),(7,t21013)])
theorem t9933_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,4,0,5,6,3] [] [] t9933 = true := by
  dsimp only [t9933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21008_ok,t21009_ok,t21010_ok,t21011_ok,t21012_ok,t21013_ok]
  decide +kernel
def t9932 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t9932_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,4,6,5,0,3] [] [] t9932 = true := by
  decide +kernel
def t9931 : CertTree := (.dual 9998 [(294,p 0x2e5a925cb41c520c29052279a3082),(294,p 0x2e5a925ca41c4a0c25051e69a3082),(294,p 0xb96a49321071a38e1882),(294,p 0x2e5a9225081a38e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t9931_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,4,0,5,0,3] [] [] t9931 = true := by
  decide +kernel
def t9930 : CertTree := (.dual 9998 [(188,p 0x2e5a925cb41c99062873107962882),(601,p 0x2e5a925cb41c99062873106962882),(188,p 0x2e5a9254941c89062873106962882),(38,p 0x5cb52478e628731038a1082)] [])
theorem t9930_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,4,0,5,0,3] [] [] t9930 = true := by
  decide +kernel
def t9929 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t9929_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,4,0,5,0,3] [] [] t9929 = true := by
  decide +kernel
def t9928 : CertTree := (.branch false t21002 [(2,t21003),(3,t21004),(5,t21005),(7,t21006),(9,t21007)])
theorem t9928_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,4,0,5,0,3] [] [] t9928 = true := by
  dsimp only [t9928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21002_ok,t21003_ok,t21004_ok,t21005_ok,t21006_ok,t21007_ok]
  decide +kernel
def t9927 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9927_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,4,0,5,0,3] [6] [] t9927 = true := by
  decide +kernel
def t9926 : CertTree := (.branch false t20996 [(1,t20997),(3,t20998),(5,t20999),(7,t21000),(8,t21001)])
theorem t9926_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,4,0,0,6,3] [] [] t9926 = true := by
  dsimp only [t9926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20996_ok,t20997_ok,t20998_ok,t20999_ok,t21000_ok,t21001_ok]
  decide +kernel
def t9925 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9925_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,4,0,6,0,3] [] [] t9925 = true := by
  decide +kernel
def t9924 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9924_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,4,6,0,0,3] [] [] t9924 = true := by
  decide +kernel
def t9923 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482911c831a3082),(294,p 0x2ebae520e250612828f18831a3082),(294,p 0x2eba6420e18840e1882),(294,p 0xbae4a1018840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t9923_ok : checkTreeNode 12 85 7 [2,0,5,0,1,6,4,0,0,0,3] [] [] t9923 = true := by
  decide +kernel
def t9922 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t9922_ok : checkTreeNode 12 85 7 [2,0,5,6,1,0,4,0,0,0,3] [] [] t9922 = true := by
  decide +kernel
def t9921 : CertTree := (.branch false t20990 [(3,t20991),(5,t20992),(7,t20993),(8,t20994),(9,t20995)])
theorem t9921_ok : checkTreeNode 12 85 7 [2,6,5,0,1,0,4,0,0,0,3] [] [] t9921 = true := by
  dsimp only [t9921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20990_ok,t20991_ok,t20992_ok,t20993_ok,t20994_ok,t20995_ok]
  decide +kernel
def t9920 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9920_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,4,0,0,0,3] [6] [] t9920 = true := by
  decide +kernel
def t9919 : CertTree := (.advance 0 2 t20989)
theorem t9919_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,4,0,0,6,3] [] [] t9919 = true := by
  dsimp only [t9919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20989_ok]
  decide +kernel
def t9918 : CertTree := (.advance 0 2 t20988)
theorem t9918_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,4,0,6,0,3] [] [] t9918 = true := by
  dsimp only [t9918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20988_ok]
  decide +kernel
def t9917 : CertTree := (.dual 10002 [(76,p 0x2eb96940b49cb96629144718838c2),(303,p 0x2eb96940b49c992628f34518828c2),(227,p 0x2eb96940b49c992628f2c518828c2),(303,p 0x2eb96940b49c990628f2c518828c2),(985,p 0xb52818c6)] [])
theorem t9917_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,4,6,0,0,3] [] [] t9917 = true := by
  decide +kernel
def t9916 : CertTree := (.conflictDup 0 2 4 6)
theorem t9916_ok : checkTreeNode 12 85 7 [2,5,0,0,1,6,4,0,0,0,3] [] [] t9916 = true := by
  decide +kernel
def t9915 : CertTree := (.conflictDup 0 2 3 5)
theorem t9915_ok : checkTreeNode 12 85 7 [2,5,0,6,1,0,4,0,0,0,3] [] [] t9915 = true := by
  decide +kernel
def t9914 : CertTree := (.advance 0 2 t20987)
theorem t9914_ok : checkTreeNode 12 85 7 [2,5,6,0,1,0,4,0,0,0,3] [] [] t9914 = true := by
  dsimp only [t9914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20987_ok]
  decide +kernel
def t9913 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t9913_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,4,0,0,0,3] [6] [] t9913 = true := by
  decide +kernel
def t3995 : CertTree := (.branch false t9934 [(1,t9935),(2,t9936),(3,t9937),(5,t9938),(7,t9939),(8,t9940)])
theorem t3995_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,4,0,0,5,3] [] [] t3995 = true := by
  dsimp only [t3995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9934_ok,t9935_ok,t9936_ok,t9937_ok,t9938_ok,t9939_ok,t9940_ok]
  decide +kernel
def t3994 : CertTree := (.branch false t9927 [(1,t9928),(2,t9929),(3,t9930),(5,t9931),(7,t9932),(9,t9933)])
theorem t3994_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,4,0,5,0,3] [] [] t3994 = true := by
  dsimp only [t3994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9927_ok,t9928_ok,t9929_ok,t9930_ok,t9931_ok,t9932_ok,t9933_ok]
  decide +kernel
def t3993 : CertTree := (.dual 10000 [(60,p 0x5d72d281693972cc5228a23882),(718,p 0x5d72d2816939320c51e6962882),(240,p 0x5d72d2814939120c51658e1882),(599,p 0xb52838a1082)] [])
theorem t3993_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,4,5,0,0,3] [] [] t3993 = true := by
  decide +kernel
def t3992 : CertTree := (.dual 9998 [(185,p 0x5d75cb41c5a0c2d052e8a24082),(185,p 0x5d75cb41c5a0c2d052279e3882),(1297,p 0x175d121071638e1882)] [])
theorem t3992_ok : checkTreeNode 12 85 6 [2,0,0,0,1,5,4,0,0,0,3] [] [] t3992 = true := by
  decide +kernel
def t3991 : CertTree := (.dual 10003 [(29,p 0x5d75cb41cb96628b31079e3882),(683,p 0x5d75cb41c99062873106962882),(269,p 0x5d754941c89062873106962882),(9,p 0x5d74c841c78e628731058e1882),(1000,p 0x1725290a1082)] [])
theorem t3991_ok : checkTreeNode 12 85 6 [2,0,0,5,1,0,4,0,0,0,3] [] [] t3991 = true := by
  decide +kernel
def t3990 : CertTree := (.branch false t9920 [(1,t9921),(3,t9922),(5,t9923),(7,t9924),(8,t9925),(9,t9926)])
theorem t3990_ok : checkTreeNode 12 85 6 [2,0,5,0,1,0,4,0,0,0,3] [] [] t3990 = true := by
  dsimp only [t3990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9920_ok,t9921_ok,t9922_ok,t9923_ok,t9924_ok,t9925_ok,t9926_ok]
  decide +kernel
def t3989 : CertTree := (.branch false t9913 [(2,t9914),(3,t9915),(5,t9916),(7,t9917),(8,t9918),(9,t9919)])
theorem t3989_ok : checkTreeNode 12 85 6 [2,5,0,0,1,0,4,0,0,0,3] [] [] t3989 = true := by
  dsimp only [t3989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9913_ok,t9914_ok,t9915_ok,t9916_ok,t9917_ok,t9918_ok,t9919_ok]
  decide +kernel
def t3988 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e6962882),(1,p 0xbaeb9283911cc51a5922082),(2,p 0xbaeb9083911cc51a4922082),(3,p 0xbae890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t3988_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,4,0,0,0,3] [5] [] t3988 = true := by
  decide +kernel
def t1336 : CertTree := (.branch false t3988 [(1,t3989),(2,t3990),(3,t3991),(5,t3992),(7,t3993),(8,t3994),(9,t3995)])
theorem t1336_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,4,0,0,0,3] [] [] t1336 = true := by
  dsimp only [t1336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3988_ok,t3989_ok,t3990_ok,t3991_ok,t3992_ok,t3993_ok,t3994_ok,t3995_ok]
  decide +kernel
end Pure12L85
