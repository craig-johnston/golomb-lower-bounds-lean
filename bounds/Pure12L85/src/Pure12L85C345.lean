import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t195866 : CertTree := (.conflictDup 4 7 8 11)
theorem t195866_ok : checkTreeNode 12 85 14 [1,5,0,12,9,11,3,4,13,8,2] [] [] t195866 = true := by
  decide +kernel
def t195865 : CertTree := (.conflictDup 1 3 5 8)
theorem t195865_ok : checkTreeNode 12 85 14 [1,5,13,12,9,11,3,4,0,8,2] [] [] t195865 = true := by
  decide +kernel
def t195864 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195864_ok : checkTreeNode 12 85 14 [1,5,0,12,9,11,3,4,0,8,2] [13] [] t195864 = true := by
  decide +kernel
def t195863 : CertTree := (.conflictDup 4 6 8 10)
theorem t195863_ok : checkTreeNode 12 85 14 [1,5,0,11,9,12,3,4,13,8,2] [] [] t195863 = true := by
  decide +kernel
def t195862 : CertTree := (.conflictDup 0 3 5 8)
theorem t195862_ok : checkTreeNode 12 85 14 [1,5,13,11,9,12,3,4,0,8,2] [] [] t195862 = true := by
  decide +kernel
def t195861 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195861_ok : checkTreeNode 12 85 14 [1,5,0,11,9,12,3,4,0,8,2] [13] [] t195861 = true := by
  decide +kernel
def t195860 : CertTree := (.conflictDup 2 4 8 11)
theorem t195860_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,3,4,13,8,2] [] [] t195860 = true := by
  decide +kernel
def t195859 : CertTree := (.conflictDup 3 5 5 8)
theorem t195859_ok : checkTreeNode 12 85 14 [1,5,12,11,9,13,3,4,0,8,2] [] [] t195859 = true := by
  decide +kernel
def t195858 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195858_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,3,4,0,8,2] [13] [] t195858 = true := by
  decide +kernel
def t195857 : CertTree := (.conflictDup 4 6 8 10)
theorem t195857_ok : checkTreeNode 12 85 14 [1,5,11,0,9,12,3,4,13,8,2] [] [] t195857 = true := by
  decide +kernel
def t195856 : CertTree := (.conflictDup 2 4 4 7)
theorem t195856_ok : checkTreeNode 12 85 14 [1,5,11,13,9,12,3,4,0,8,2] [] [] t195856 = true := by
  decide +kernel
def t195855 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195855_ok : checkTreeNode 12 85 14 [1,5,11,0,9,12,3,4,0,8,2] [13] [] t195855 = true := by
  decide +kernel
def t195854 : CertTree := (.conflictDup 2 4 8 11)
theorem t195854_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,3,4,13,8,2] [] [] t195854 = true := by
  decide +kernel
def t195853 : CertTree := (.conflictDup 1 3 5 7)
theorem t195853_ok : checkTreeNode 12 85 14 [1,5,11,12,9,13,3,4,0,8,2] [] [] t195853 = true := by
  decide +kernel
def t195852 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195852_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,3,4,0,8,2] [13] [] t195852 = true := by
  decide +kernel
def t195851 : CertTree := (.conflictDup 4 6 8 11)
theorem t195851_ok : checkTreeNode 12 85 14 [1,5,0,9,12,11,3,4,13,8,2] [] [] t195851 = true := by
  decide +kernel
def t195850 : CertTree := (.conflictDup 1 3 5 8)
theorem t195850_ok : checkTreeNode 12 85 14 [1,5,13,9,12,11,3,4,0,8,2] [] [] t195850 = true := by
  decide +kernel
def t195849 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195849_ok : checkTreeNode 12 85 14 [1,5,0,9,12,11,3,4,0,8,2] [13] [] t195849 = true := by
  decide +kernel
def t195848 : CertTree := (.conflictDup 4 6 8 11)
theorem t195848_ok : checkTreeNode 12 85 14 [1,5,0,9,11,12,3,4,13,8,2] [] [] t195848 = true := by
  decide +kernel
def t195847 : CertTree := (.conflictDup 0 3 5 8)
theorem t195847_ok : checkTreeNode 12 85 14 [1,5,13,9,11,12,3,4,0,8,2] [] [] t195847 = true := by
  decide +kernel
def t195846 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195846_ok : checkTreeNode 12 85 14 [1,5,0,9,11,12,3,4,0,8,2] [13] [] t195846 = true := by
  decide +kernel
def t195845 : CertTree := (.conflictDup 2 4 8 10)
theorem t195845_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,3,4,13,8,2] [] [] t195845 = true := by
  decide +kernel
def t195844 : CertTree := (.conflictDup 3 5 5 8)
theorem t195844_ok : checkTreeNode 12 85 14 [1,5,12,9,11,13,3,4,0,8,2] [] [] t195844 = true := by
  decide +kernel
def t195843 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195843_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,3,4,0,8,2] [13] [] t195843 = true := by
  decide +kernel
def t195842 : CertTree := (.conflictDup 1 4 7 10)
theorem t195842_ok : checkTreeNode 12 85 14 [1,5,11,9,0,12,3,4,13,8,2] [] [] t195842 = true := by
  decide +kernel
def t195841 : CertTree := (.conflictDup 1 4 4 6)
theorem t195841_ok : checkTreeNode 12 85 14 [1,5,11,9,13,12,3,4,0,8,2] [] [] t195841 = true := by
  decide +kernel
def t195840 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195840_ok : checkTreeNode 12 85 14 [1,5,11,9,0,12,3,4,0,8,2] [13] [] t195840 = true := by
  decide +kernel
def t195839 : CertTree := (.conflictDup 3 5 8 10)
theorem t195839_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,3,4,13,8,2] [] [] t195839 = true := by
  decide +kernel
def t195838 : CertTree := (.conflictDup 2 4 5 8)
theorem t195838_ok : checkTreeNode 12 85 14 [1,5,11,9,12,13,3,4,0,8,2] [] [] t195838 = true := by
  decide +kernel
def t195837 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195837_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,3,4,0,8,2] [13] [] t195837 = true := by
  decide +kernel
def t195836 : CertTree := (.conflictDup 3 5 8 11)
theorem t195836_ok : checkTreeNode 12 85 14 [1,5,9,12,11,0,3,4,13,8,2] [] [] t195836 = true := by
  decide +kernel
def t195835 : CertTree := (.conflictDup 0 4 4 7)
theorem t195835_ok : checkTreeNode 12 85 14 [1,5,9,12,11,13,3,4,0,8,2] [] [] t195835 = true := by
  decide +kernel
def t195834 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195834_ok : checkTreeNode 12 85 14 [1,5,9,12,11,0,3,4,0,8,2] [13] [] t195834 = true := by
  decide +kernel
def t195833 : CertTree := (.conflictDup 3 5 8 11)
theorem t195833_ok : checkTreeNode 12 85 14 [1,5,9,11,12,0,3,4,13,8,2] [] [] t195833 = true := by
  decide +kernel
def t195832 : CertTree := (.conflictDup 2 4 5 8)
theorem t195832_ok : checkTreeNode 12 85 14 [1,5,9,11,12,13,3,4,0,8,2] [] [] t195832 = true := by
  decide +kernel
def t195831 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195831_ok : checkTreeNode 12 85 14 [1,5,9,11,12,0,3,4,0,8,2] [13] [] t195831 = true := by
  decide +kernel
def t195830 : CertTree := (.conflictDup 2 4 8 10)
theorem t195830_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,3,4,13,9,2] [] [] t195830 = true := by
  decide +kernel
def t195829 : CertTree := (.conflictDup 3 5 5 8)
theorem t195829_ok : checkTreeNode 12 85 14 [1,5,10,12,8,13,3,4,0,9,2] [] [] t195829 = true := by
  decide +kernel
def t195828 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195828_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,3,4,0,9,2] [13] [] t195828 = true := by
  decide +kernel
def t195827 : CertTree := (.conflictDup 0 4 8 11)
theorem t195827_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,3,4,13,9,2] [] [] t195827 = true := by
  decide +kernel
def t195826 : CertTree := (.conflictDup 3 5 5 8)
theorem t195826_ok : checkTreeNode 12 85 14 [1,5,10,8,12,13,3,4,0,9,2] [] [] t195826 = true := by
  decide +kernel
def t195825 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195825_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,3,4,0,9,2] [13] [] t195825 = true := by
  decide +kernel
def t175400 : CertTree := (.conflictDup 4 6 8 10)
theorem t175400_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,3,4,12,8,2] [] [] t175400 = true := by
  decide +kernel
def t175399 : CertTree := (.branch false t195864 [(2,t195865),(8,t195866)])
theorem t175399_ok : checkTreeNode 12 85 13 [1,5,0,12,9,11,3,4,0,8,2] [] [] t175399 = true := by
  dsimp only [t175399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195864_ok,t195865_ok,t195866_ok]
  decide +kernel
def t175398 : CertTree := (.conflictDup 0 3 5 8)
theorem t175398_ok : checkTreeNode 12 85 13 [1,5,12,0,9,11,3,4,0,8,2] [] [] t175398 = true := by
  decide +kernel
def t175397 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175397_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,3,4,0,8,2] [12] [] t175397 = true := by
  decide +kernel
def t175396 : CertTree := (.conflictDup 3 5 8 10)
theorem t175396_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,3,4,12,8,2] [] [] t175396 = true := by
  decide +kernel
def t175395 : CertTree := (.branch false t195861 [(2,t195862),(8,t195863)])
theorem t175395_ok : checkTreeNode 12 85 13 [1,5,0,11,9,12,3,4,0,8,2] [] [] t175395 = true := by
  dsimp only [t175395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195861_ok,t195862_ok,t195863_ok]
  decide +kernel
def t175394 : CertTree := (.branch false t195858 [(5,t195859),(8,t195860)])
theorem t175394_ok : checkTreeNode 12 85 13 [1,5,12,11,9,0,3,4,0,8,2] [] [] t175394 = true := by
  dsimp only [t175394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195858_ok,t195859_ok,t195860_ok]
  decide +kernel
def t175393 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175393_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,3,4,0,8,2] [12] [] t175393 = true := by
  decide +kernel
def t175392 : CertTree := (.conflictDup 1 3 7 9)
theorem t175392_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,3,4,12,8,2] [] [] t175392 = true := by
  decide +kernel
def t175391 : CertTree := (.branch false t195855 [(3,t195856),(8,t195857)])
theorem t175391_ok : checkTreeNode 12 85 13 [1,5,11,0,9,12,3,4,0,8,2] [] [] t175391 = true := by
  dsimp only [t175391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195855_ok,t195856_ok,t195857_ok]
  decide +kernel
def t175390 : CertTree := (.branch false t195852 [(5,t195853),(8,t195854)])
theorem t175390_ok : checkTreeNode 12 85 13 [1,5,11,12,9,0,3,4,0,8,2] [] [] t175390 = true := by
  dsimp only [t175390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195852_ok,t195853_ok,t195854_ok]
  decide +kernel
def t175389 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175389_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,3,4,0,8,2] [12] [] t175389 = true := by
  decide +kernel
def t175388 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175388_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,3,4,12,8,2] [] [] t175388 = true := by
  decide +kernel
def t175387 : CertTree := (.branch false t195849 [(2,t195850),(8,t195851)])
theorem t175387_ok : checkTreeNode 12 85 13 [1,5,0,9,12,11,3,4,0,8,2] [] [] t175387 = true := by
  dsimp only [t175387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195849_ok,t195850_ok,t195851_ok]
  decide +kernel
def t175386 : CertTree := (.conflictDup 0 3 5 8)
theorem t175386_ok : checkTreeNode 12 85 13 [1,5,12,9,0,11,3,4,0,8,2] [] [] t175386 = true := by
  decide +kernel
def t175385 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175385_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,3,4,0,8,2] [12] [] t175385 = true := by
  decide +kernel
def t175384 : CertTree := (.conflictDup 3 5 8 10)
theorem t175384_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,3,4,12,8,2] [] [] t175384 = true := by
  decide +kernel
def t175383 : CertTree := (.branch false t195846 [(2,t195847),(8,t195848)])
theorem t175383_ok : checkTreeNode 12 85 13 [1,5,0,9,11,12,3,4,0,8,2] [] [] t175383 = true := by
  dsimp only [t175383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195846_ok,t195847_ok,t195848_ok]
  decide +kernel
def t175382 : CertTree := (.branch false t195843 [(5,t195844),(8,t195845)])
theorem t175382_ok : checkTreeNode 12 85 13 [1,5,12,9,11,0,3,4,0,8,2] [] [] t175382 = true := by
  dsimp only [t175382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195843_ok,t195844_ok,t195845_ok]
  decide +kernel
def t175381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175381_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,3,4,0,8,2] [12] [] t175381 = true := by
  decide +kernel
def t175380 : CertTree := (.conflictDup 2 4 8 10)
theorem t175380_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,3,4,12,8,2] [] [] t175380 = true := by
  decide +kernel
def t175379 : CertTree := (.branch false t195840 [(4,t195841),(8,t195842)])
theorem t175379_ok : checkTreeNode 12 85 13 [1,5,11,9,0,12,3,4,0,8,2] [] [] t175379 = true := by
  dsimp only [t175379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195840_ok,t195841_ok,t195842_ok]
  decide +kernel
def t175378 : CertTree := (.branch false t195837 [(5,t195838),(8,t195839)])
theorem t175378_ok : checkTreeNode 12 85 13 [1,5,11,9,12,0,3,4,0,8,2] [] [] t175378 = true := by
  dsimp only [t175378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195837_ok,t195838_ok,t195839_ok]
  decide +kernel
def t175377 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175377_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,3,4,0,8,2] [12] [] t175377 = true := by
  decide +kernel
def t175376 : CertTree := (.dual 10002 [(909,p 0x44831468a41852082102),(455,p 0x44831468841842082102),(454,p 0x318c)] [])
theorem t175376_ok : checkTreeNode 12 85 13 [1,5,9,0,11,0,3,4,12,8,2] [] [] t175376 = true := by
  decide +kernel
def t175375 : CertTree := (.conflictDup 0 3 5 7)
theorem t175375_ok : checkTreeNode 12 85 13 [1,5,9,0,11,12,3,4,0,8,2] [] [] t175375 = true := by
  decide +kernel
def t175374 : CertTree := (.branch false t195834 [(5,t195835),(8,t195836)])
theorem t175374_ok : checkTreeNode 12 85 13 [1,5,9,12,11,0,3,4,0,8,2] [] [] t175374 = true := by
  dsimp only [t175374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195834_ok,t195835_ok,t195836_ok]
  decide +kernel
def t175373 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175373_ok : checkTreeNode 12 85 13 [1,5,9,0,11,0,3,4,0,8,2] [12] [] t175373 = true := by
  decide +kernel
def t175372 : CertTree := (.conflictDup 2 4 8 10)
theorem t175372_ok : checkTreeNode 12 85 13 [1,5,9,11,0,0,3,4,12,8,2] [] [] t175372 = true := by
  decide +kernel
def t175371 : CertTree := (.conflictDup 0 3 5 7)
theorem t175371_ok : checkTreeNode 12 85 13 [1,5,9,11,0,12,3,4,0,8,2] [] [] t175371 = true := by
  decide +kernel
def t175370 : CertTree := (.branch false t195831 [(5,t195832),(8,t195833)])
theorem t175370_ok : checkTreeNode 12 85 13 [1,5,9,11,12,0,3,4,0,8,2] [] [] t175370 = true := by
  dsimp only [t175370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195831_ok,t195832_ok,t195833_ok]
  decide +kernel
def t175369 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175369_ok : checkTreeNode 12 85 13 [1,5,9,11,0,0,3,4,0,8,2] [12] [] t175369 = true := by
  decide +kernel
def t175368 : CertTree := (.conflictDup 4 7 8 10)
theorem t175368_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,3,4,12,9,2] [] [] t175368 = true := by
  decide +kernel
def t175367 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c418820c2),(3,p 0x18c6)] [])
theorem t175367_ok : checkTreeNode 12 85 13 [1,5,0,12,8,10,3,4,0,9,2] [] [] t175367 = true := by
  decide +kernel
def t175366 : CertTree := (.conflictDup 1 3 5 8)
theorem t175366_ok : checkTreeNode 12 85 13 [1,5,12,0,8,10,3,4,0,9,2] [] [] t175366 = true := by
  decide +kernel
def t175365 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175365_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,3,4,0,9,2] [12] [] t175365 = true := by
  decide +kernel
def t175364 : CertTree := (.conflictDup 0 3 7 9)
theorem t175364_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,3,4,12,9,2] [] [] t175364 = true := by
  decide +kernel
def t175363 : CertTree := (.conflictDup 1 3 5 7)
theorem t175363_ok : checkTreeNode 12 85 13 [1,5,10,0,8,12,3,4,0,9,2] [] [] t175363 = true := by
  decide +kernel
def t175362 : CertTree := (.branch false t195828 [(5,t195829),(8,t195830)])
theorem t175362_ok : checkTreeNode 12 85 13 [1,5,10,12,8,0,3,4,0,9,2] [] [] t175362 = true := by
  dsimp only [t175362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195828_ok,t195829_ok,t195830_ok]
  decide +kernel
def t175361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175361_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,3,4,0,9,2] [12] [] t175361 = true := by
  decide +kernel
def t175360 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175360_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,3,4,12,9,2] [] [] t175360 = true := by
  decide +kernel
def t175359 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c418820c2),(3,p 0x18c6)] [])
theorem t175359_ok : checkTreeNode 12 85 13 [1,5,0,8,12,10,3,4,0,9,2] [] [] t175359 = true := by
  decide +kernel
def t175358 : CertTree := (.conflictDup 1 3 5 8)
theorem t175358_ok : checkTreeNode 12 85 13 [1,5,12,8,0,10,3,4,0,9,2] [] [] t175358 = true := by
  decide +kernel
def t175357 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175357_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,3,4,0,9,2] [12] [] t175357 = true := by
  decide +kernel
def t175356 : CertTree := (.conflictDup 1 4 8 11)
theorem t175356_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,3,4,12,9,2] [] [] t175356 = true := by
  decide +kernel
def t175355 : CertTree := (.conflictDup 1 3 5 7)
theorem t175355_ok : checkTreeNode 12 85 13 [1,5,10,8,0,12,3,4,0,9,2] [] [] t175355 = true := by
  decide +kernel
def t175354 : CertTree := (.branch false t195825 [(5,t195826),(8,t195827)])
theorem t175354_ok : checkTreeNode 12 85 13 [1,5,10,8,12,0,3,4,0,9,2] [] [] t175354 = true := by
  dsimp only [t175354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195825_ok,t195826_ok,t195827_ok]
  decide +kernel
def t175353 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175353_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,3,4,0,9,2] [12] [] t175353 = true := by
  decide +kernel
def t141660 : CertTree := (.dual 9998 [(312,p 0x992628f2c518828c2),(625,p 0x990628d2c518828c2),(313,p 0x890628b2c318818c2)] [])
theorem t141660_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,3,4,11,8,2] [] [] t141660 = true := by
  decide +kernel
def t141659 : CertTree := (.branch false t175397 [(2,t175398),(3,t175399),(8,t175400)])
theorem t141659_ok : checkTreeNode 12 85 12 [1,5,0,0,9,11,3,4,0,8,2] [] [] t141659 = true := by
  dsimp only [t141659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175397_ok,t175398_ok,t175399_ok,t175400_ok]
  decide +kernel
def t141658 : CertTree := (.branch false t175393 [(2,t175394),(5,t175395),(8,t175396)])
theorem t141658_ok : checkTreeNode 12 85 12 [1,5,0,11,9,0,3,4,0,8,2] [] [] t141658 = true := by
  dsimp only [t141658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175393_ok,t175394_ok,t175395_ok,t175396_ok]
  decide +kernel
def t141657 : CertTree := (.branch false t175389 [(3,t175390),(5,t175391),(8,t175392)])
theorem t141657_ok : checkTreeNode 12 85 12 [1,5,11,0,9,0,3,4,0,8,2] [] [] t141657 = true := by
  dsimp only [t141657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175389_ok,t175390_ok,t175391_ok,t175392_ok]
  decide +kernel
def t141656 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141656_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,3,4,0,8,2] [11] [] t141656 = true := by
  decide +kernel
def t141655 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t141655_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,3,4,11,8,2] [] [] t141655 = true := by
  decide +kernel
def t141654 : CertTree := (.branch false t175385 [(2,t175386),(4,t175387),(8,t175388)])
theorem t141654_ok : checkTreeNode 12 85 12 [1,5,0,9,0,11,3,4,0,8,2] [] [] t141654 = true := by
  dsimp only [t141654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175385_ok,t175386_ok,t175387_ok,t175388_ok]
  decide +kernel
def t141653 : CertTree := (.branch false t175381 [(2,t175382),(5,t175383),(8,t175384)])
theorem t141653_ok : checkTreeNode 12 85 12 [1,5,0,9,11,0,3,4,0,8,2] [] [] t141653 = true := by
  dsimp only [t141653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175381_ok,t175382_ok,t175383_ok,t175384_ok]
  decide +kernel
def t141652 : CertTree := (.branch false t175377 [(4,t175378),(5,t175379),(8,t175380)])
theorem t141652_ok : checkTreeNode 12 85 12 [1,5,11,9,0,0,3,4,0,8,2] [] [] t141652 = true := by
  dsimp only [t141652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175377_ok,t175378_ok,t175379_ok,t175380_ok]
  decide +kernel
def t141651 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141651_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,3,4,0,8,2] [11] [] t141651 = true := by
  decide +kernel
def t141650 : CertTree := (.conflictDup 0 3 7 9)
theorem t141650_ok : checkTreeNode 12 85 12 [1,5,9,0,0,0,3,4,11,8,2] [] [] t141650 = true := by
  decide +kernel
def t141649 : CertTree := (.conflictDup 1 3 5 7)
theorem t141649_ok : checkTreeNode 12 85 12 [1,5,9,0,0,11,3,4,0,8,2] [] [] t141649 = true := by
  decide +kernel
def t141648 : CertTree := (.branch false t175373 [(3,t175374),(5,t175375),(8,t175376)])
theorem t141648_ok : checkTreeNode 12 85 12 [1,5,9,0,11,0,3,4,0,8,2] [] [] t141648 = true := by
  dsimp only [t141648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175373_ok,t175374_ok,t175375_ok,t175376_ok]
  decide +kernel
def t141647 : CertTree := (.branch false t175369 [(4,t175370),(5,t175371),(8,t175372)])
theorem t141647_ok : checkTreeNode 12 85 12 [1,5,9,11,0,0,3,4,0,8,2] [] [] t141647 = true := by
  dsimp only [t141647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175369_ok,t175370_ok,t175371_ok,t175372_ok]
  decide +kernel
def t141646 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t141646_ok : checkTreeNode 12 85 12 [1,5,9,0,0,0,3,4,0,8,2] [11] [] t141646 = true := by
  decide +kernel
def t141645 : CertTree := (.branch false t175365 [(2,t175366),(3,t175367),(8,t175368)])
theorem t141645_ok : checkTreeNode 12 85 12 [1,5,0,0,8,10,3,4,0,9,2] [] [] t141645 = true := by
  dsimp only [t141645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175365_ok,t175366_ok,t175367_ok,t175368_ok]
  decide +kernel
def t141644 : CertTree := (.branch false t175361 [(3,t175362),(5,t175363),(8,t175364)])
theorem t141644_ok : checkTreeNode 12 85 12 [1,5,10,0,8,0,3,4,0,9,2] [] [] t141644 = true := by
  dsimp only [t141644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175361_ok,t175362_ok,t175363_ok,t175364_ok]
  decide +kernel
def t141643 : CertTree := (.conflictDup 0 3 7 9)
theorem t141643_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,3,4,11,10,2] [] [] t141643 = true := by
  decide +kernel
def t141642 : CertTree := (.conflictDup 1 3 5 7)
theorem t141642_ok : checkTreeNode 12 85 12 [1,5,9,0,8,11,3,4,0,10,2] [] [] t141642 = true := by
  decide +kernel
def t141641 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c83144188)] [])
theorem t141641_ok : checkTreeNode 12 85 12 [1,5,9,11,8,0,3,4,0,10,2] [] [] t141641 = true := by
  decide +kernel
def t141640 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t141640_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,3,4,0,10,2] [11] [] t141640 = true := by
  decide +kernel
def t141639 : CertTree := (.branch false t175357 [(2,t175358),(4,t175359),(8,t175360)])
theorem t141639_ok : checkTreeNode 12 85 12 [1,5,0,8,0,10,3,4,0,9,2] [] [] t141639 = true := by
  dsimp only [t141639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175357_ok,t175358_ok,t175359_ok,t175360_ok]
  decide +kernel
def t141638 : CertTree := (.branch false t175353 [(4,t175354),(5,t175355),(8,t175356)])
theorem t141638_ok : checkTreeNode 12 85 12 [1,5,10,8,0,0,3,4,0,9,2] [] [] t141638 = true := by
  dsimp only [t141638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175353_ok,t175354_ok,t175355_ok,t175356_ok]
  decide +kernel
def t141637 : CertTree := (.conflictDup 0 4 8 11)
theorem t141637_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,3,4,11,10,2] [] [] t141637 = true := by
  decide +kernel
def t141636 : CertTree := (.conflictDup 1 3 5 7)
theorem t141636_ok : checkTreeNode 12 85 12 [1,5,9,8,0,11,3,4,0,10,2] [] [] t141636 = true := by
  decide +kernel
def t141635 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c83144188)] [])
theorem t141635_ok : checkTreeNode 12 85 12 [1,5,9,8,11,0,3,4,0,10,2] [] [] t141635 = true := by
  decide +kernel
def t141634 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t141634_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,3,4,0,10,2] [11] [] t141634 = true := by
  decide +kernel
def t141633 : CertTree := (.dual 9998 [(312,p 0x4c931478a41852082902),(625,p 0x4c831468a41852082902),(313,p 0x1120c5162906)] [])
theorem t141633_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,3,4,11,10,2] [] [] t141633 = true := by
  decide +kernel
def t141632 : CertTree := (.conflictDup 0 3 5 7)
theorem t141632_ok : checkTreeNode 12 85 12 [1,5,8,0,9,11,3,4,0,10,2] [] [] t141632 = true := by
  decide +kernel
def t141631 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c83143988),(1,p 0x318c)] [])
theorem t141631_ok : checkTreeNode 12 85 12 [1,5,8,11,9,0,3,4,0,10,2] [] [] t141631 = true := by
  decide +kernel
def t141630 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t141630_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,3,4,0,10,2] [11] [] t141630 = true := by
  decide +kernel
def t102730 : CertTree := (.branch false t141656 [(2,t141657),(3,t141658),(5,t141659),(8,t141660)])
theorem t102730_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,3,4,0,8,2] [] [] t102730 = true := by
  dsimp only [t102730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141656_ok,t141657_ok,t141658_ok,t141659_ok,t141660_ok]
  decide +kernel
def t102729 : CertTree := (.branch false t141651 [(2,t141652),(4,t141653),(5,t141654),(8,t141655)])
theorem t102729_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,3,4,0,8,2] [] [] t102729 = true := by
  dsimp only [t102729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141651_ok,t141652_ok,t141653_ok,t141654_ok,t141655_ok]
  decide +kernel
def t102728 : CertTree := (.branch false t141646 [(3,t141647),(4,t141648),(5,t141649),(8,t141650)])
theorem t102728_ok : checkTreeNode 12 85 11 [1,5,9,0,0,0,3,4,0,8,2] [] [] t102728 = true := by
  dsimp only [t102728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141646_ok,t141647_ok,t141648_ok,t141649_ok,t141650_ok]
  decide +kernel
def t102727 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t102727_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,3,4,10,9,2] [] [] t102727 = true := by
  decide +kernel
def t102726 : CertTree := (.advance 9 11 t141645)
theorem t102726_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,3,4,0,9,2] [] [] t102726 = true := by
  dsimp only [t102726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141645_ok]
  decide +kernel
def t102725 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t102725_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,3,4,0,9,2] [] [] t102725 = true := by
  decide +kernel
def t102724 : CertTree := (.advance 9 11 t141644)
theorem t102724_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,3,4,0,9,2] [] [] t102724 = true := by
  dsimp only [t102724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141644_ok]
  decide +kernel
def t102723 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102723_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,3,4,0,9,2] [10] [] t102723 = true := by
  decide +kernel
def t102722 : CertTree := (.branch false t141640 [(3,t141641),(5,t141642),(8,t141643)])
theorem t102722_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,3,4,0,10,2] [] [] t102722 = true := by
  dsimp only [t102722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141640_ok,t141641_ok,t141642_ok,t141643_ok]
  decide +kernel
def t102721 : CertTree := (.conflictDup 1 3 7 9)
theorem t102721_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,3,4,10,0,2] [] [] t102721 = true := by
  decide +kernel
def t102720 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t102720_ok : checkTreeNode 12 85 11 [1,5,9,0,8,10,3,4,0,0,2] [] [] t102720 = true := by
  decide +kernel
def t102719 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t102719_ok : checkTreeNode 12 85 11 [1,5,9,10,8,0,3,4,0,0,2] [] [] t102719 = true := by
  decide +kernel
def t102718 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t102718_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,3,4,0,0,2] [10] [] t102718 = true := by
  decide +kernel
def t102717 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t102717_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,3,4,10,9,2] [] [] t102717 = true := by
  decide +kernel
def t102716 : CertTree := (.advance 9 11 t141639)
theorem t102716_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,3,4,0,9,2] [] [] t102716 = true := by
  dsimp only [t102716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141639_ok]
  decide +kernel
def t102715 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t102715_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,3,4,0,9,2] [] [] t102715 = true := by
  decide +kernel
def t102714 : CertTree := (.advance 9 11 t141638)
theorem t102714_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,3,4,0,9,2] [] [] t102714 = true := by
  dsimp only [t102714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141638_ok]
  decide +kernel
def t102713 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102713_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,3,4,0,9,2] [10] [] t102713 = true := by
  decide +kernel
def t102712 : CertTree := (.branch false t141634 [(4,t141635),(5,t141636),(8,t141637)])
theorem t102712_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,3,4,0,10,2] [] [] t102712 = true := by
  dsimp only [t102712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141634_ok,t141635_ok,t141636_ok,t141637_ok]
  decide +kernel
def t102711 : CertTree := (.conflictDup 1 3 7 9)
theorem t102711_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,3,4,10,0,2] [] [] t102711 = true := by
  decide +kernel
def t102710 : CertTree := (.conflictDup 2 4 5 8)
theorem t102710_ok : checkTreeNode 12 85 11 [1,5,9,8,0,10,3,4,0,0,2] [] [] t102710 = true := by
  decide +kernel
def t102709 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t102709_ok : checkTreeNode 12 85 11 [1,5,9,8,10,0,3,4,0,0,2] [] [] t102709 = true := by
  decide +kernel
def t102708 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4d11ca40c51852882942),(1,p 0x5d72d281293913c62902946),(2,p 0x175cb4a089e3148),(3,p 0x5cb4a479a2948),(1,p 0x2d4a1a294a)] [])
theorem t102708_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,3,4,0,0,2] [10] [] t102708 = true := by
  decide +kernel
def t102707 : CertTree := (.branch false t141630 [(3,t141631),(5,t141632),(8,t141633)])
theorem t102707_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,3,4,0,10,2] [] [] t102707 = true := by
  dsimp only [t102707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141630_ok,t141631_ok,t141632_ok,t141633_ok]
  decide +kernel
def t102706 : CertTree := (.conflictDup 0 3 7 9)
theorem t102706_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,3,4,10,0,2] [] [] t102706 = true := by
  decide +kernel
def t102705 : CertTree := (.conflictDup 1 3 5 7)
theorem t102705_ok : checkTreeNode 12 85 11 [1,5,8,0,9,10,3,4,0,0,2] [] [] t102705 = true := by
  decide +kernel
def t102704 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t102704_ok : checkTreeNode 12 85 11 [1,5,8,10,9,0,3,4,0,0,2] [] [] t102704 = true := by
  decide +kernel
def t102703 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t102703_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,3,4,0,0,2] [10] [] t102703 = true := by
  decide +kernel
def t64749 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t64749_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,3,4,9,8,2] [] [] t64749 = true := by
  decide +kernel
def t64748 : CertTree := (.dual 10004 [(870,p 0xb96940b49c4a4c44f2c418820c2),(1304,p 0x4a522c91c318818c2),(1739,p 0x162108)] [])
theorem t64748_ok : checkTreeNode 12 85 10 [1,5,0,0,0,9,3,4,0,8,2] [] [] t64748 = true := by
  decide +kernel
def t64747 : CertTree := (.advance 9 11 t102730)
theorem t64747_ok : checkTreeNode 12 85 10 [1,5,0,0,9,0,3,4,0,8,2] [] [] t64747 = true := by
  dsimp only [t64747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102730_ok]
  decide +kernel
def t64746 : CertTree := (.advance 9 11 t102729)
theorem t64746_ok : checkTreeNode 12 85 10 [1,5,0,9,0,0,3,4,0,8,2] [] [] t64746 = true := by
  dsimp only [t64746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102729_ok]
  decide +kernel
def t64745 : CertTree := (.advance 9 11 t102728)
theorem t64745_ok : checkTreeNode 12 85 10 [1,5,9,0,0,0,3,4,0,8,2] [] [] t64745 = true := by
  dsimp only [t64745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102728_ok]
  decide +kernel
def t64744 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t64744_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,3,4,0,8,2] [9] [] t64744 = true := by
  decide +kernel
def t64743 : CertTree := (.branch false t102723 [(2,t102724),(3,t102725),(5,t102726),(8,t102727)])
theorem t64743_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,3,4,0,9,2] [] [] t64743 = true := by
  dsimp only [t64743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102723_ok,t102724_ok,t102725_ok,t102726_ok,t102727_ok]
  decide +kernel
def t64742 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c992628d2c518828c2)] [])
theorem t64742_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,3,4,9,0,2] [] [] t64742 = true := by
  decide +kernel
def t64741 : CertTree := (.dual 9999 [(147,p 0x175cb4a05a4e292612929134518828c2),(441,p 0x175cb4a05a4e29261292912c518828c2),(147,p 0xbae5a502d271293112c518828c2),(736,p 0x2e99294091c318818c2),(1029,p 0x2d4a1218c6)] [])
theorem t64741_ok : checkTreeNode 12 85 10 [1,5,0,0,8,9,3,4,0,0,2] [] [] t64741 = true := by
  decide +kernel
def t64740 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t64740_ok : checkTreeNode 12 85 10 [1,5,0,9,8,0,3,4,0,0,2] [] [] t64740 = true := by
  decide +kernel
def t64739 : CertTree := (.branch false t102718 [(3,t102719),(5,t102720),(8,t102721),(9,t102722)])
theorem t64739_ok : checkTreeNode 12 85 10 [1,5,9,0,8,0,3,4,0,0,2] [] [] t64739 = true := by
  dsimp only [t64739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102718_ok,t102719_ok,t102720_ok,t102721_ok,t102722_ok]
  decide +kernel
def t64738 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t64738_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,3,4,0,0,2] [9] [] t64738 = true := by
  decide +kernel
def t64737 : CertTree := (.branch false t102713 [(2,t102714),(4,t102715),(5,t102716),(8,t102717)])
theorem t64737_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,3,4,0,9,2] [] [] t64737 = true := by
  dsimp only [t64737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102713_ok,t102714_ok,t102715_ok,t102716_ok,t102717_ok]
  decide +kernel
def t64736 : CertTree := (.dual 10002 [(680,p 0x172d4916a40b51c9a2394834518828c2),(194,p 0x172d4916a40b51c9a239482c418820c2),(97,p 0x172d4916a40b51c99a29482c418820c2),(194,p 0x172d4916a40b51c99a294824418820c2)] [])
theorem t64736_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,3,4,9,0,2] [] [] t64736 = true := by
  decide +kernel
def t64735 : CertTree := (.dual 9998 [(714,p 0x175cb4a05a4e25262241482c518828c2),(238,p 0x175cb4a05a4e25262239482c418820c2),(238,p 0x174c94a0294a24318818c2),(953,p 0xb52818c6)] [])
theorem t64735_ok : checkTreeNode 12 85 10 [1,5,0,8,0,9,3,4,0,0,2] [] [] t64735 = true := by
  decide +kernel
def t64734 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t64734_ok : checkTreeNode 12 85 10 [1,5,0,8,9,0,3,4,0,0,2] [] [] t64734 = true := by
  decide +kernel
def t64733 : CertTree := (.branch false t102708 [(4,t102709),(5,t102710),(8,t102711),(9,t102712)])
theorem t64733_ok : checkTreeNode 12 85 10 [1,5,9,8,0,0,3,4,0,0,2] [] [] t64733 = true := by
  dsimp only [t64733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102708_ok,t102709_ok,t102710_ok,t102711_ok,t102712_ok]
  decide +kernel
def t64732 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t64732_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,3,4,0,0,2] [9] [] t64732 = true := by
  decide +kernel
def t64731 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t64731_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,3,4,0,9,2] [] [] t64731 = true := by
  decide +kernel
def t64730 : CertTree := (.conflictDup 1 3 7 9)
theorem t64730_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,3,4,9,0,2] [] [] t64730 = true := by
  decide +kernel
def t64729 : CertTree := (.dual 10003 [(625,p 0x175cb4a05a4e25262278c41852082902),(313,p 0x175c94a04a4e25261e48841842082102),(1875,p 0x172529162108)] [])
theorem t64729_ok : checkTreeNode 12 85 10 [1,5,8,0,0,9,3,4,0,0,2] [] [] t64729 = true := by
  decide +kernel
def t64728 : CertTree := (.branch false t102703 [(3,t102704),(5,t102705),(8,t102706),(9,t102707)])
theorem t64728_ok : checkTreeNode 12 85 10 [1,5,8,0,9,0,3,4,0,0,2] [] [] t64728 = true := by
  dsimp only [t64728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102703_ok,t102704_ok,t102705_ok,t102706_ok,t102707_ok]
  decide +kernel
def t64727 : CertTree := (.dual 11 [(1,p 0x175cb4a05a4e4d11ca40a51852882942),(1,p 0x1725291e294a)] [])
theorem t64727_ok : checkTreeNode 12 85 10 [1,5,8,9,0,0,3,4,0,0,2] [] [] t64727 = true := by
  decide +kernel
def t64726 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a278c41852082902),(1,p 0x2eb96940949c89e68a41842082102),(2,p 0x175cb4a089e68841842082102),(3,p 0x5cb4a479a2908),(1,p 0xb5286962108)] [])
theorem t64726_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,3,4,0,0,2] [9] [] t64726 = true := by
  decide +kernel
def t34657 : CertTree := (.branch false t64744 [(2,t64745),(3,t64746),(4,t64747),(5,t64748),(8,t64749)])
theorem t34657_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,3,4,0,8,2] [] [] t34657 = true := by
  dsimp only [t34657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64744_ok,t64745_ok,t64746_ok,t64747_ok,t64748_ok,t64749_ok]
  decide +kernel
def t34656 : CertTree := (.dual 10001 [(88,p 0x2e5a922d4816a3974d134518828c2),(131,p 0x2e5a922d4816a3934cf34518828c2),(307,p 0x2e5a922d4816a39344f34518828c2),(88,p 0x2e5a922d4816a39344f2c418820c2),(132,p 0x2e5a922d4816a39344d2c418820c2),(350,p 0x2e5a922d4816a3913cb2c418820c2),(132,p 0x2e5a922d4816a3913cb24318818c2)] [])
theorem t34656_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,3,4,8,0,2] [] [] t34656 = true := by
  decide +kernel
def t34655 : CertTree := (.dual 10001 [(417,p 0x2eb96940b49c4a4c4512c518828c2),(512,p 0x2eb96940b49c4a4c44f2c418820c2),(33,p 0xba64a5034924318818c2),(609,p 0x2e4a523491c318818c2),(32,p 0x2e4a522c91c318818c2),(609,p 0x2d4a1218c6)] [])
theorem t34655_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,3,4,0,0,2] [] [] t34655 = true := by
  decide +kernel
def t34654 : CertTree := (.branch false t64738 [(2,t64739),(3,t64740),(5,t64741),(8,t64742),(9,t64743)])
theorem t34654_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,3,4,0,0,2] [] [] t34654 = true := by
  dsimp only [t34654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64738_ok,t64739_ok,t64740_ok,t64741_ok,t64742_ok,t64743_ok]
  decide +kernel
def t34653 : CertTree := (.branch false t64732 [(2,t64733),(4,t64734),(5,t64735),(8,t64736),(9,t64737)])
theorem t34653_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,3,4,0,0,2] [] [] t34653 = true := by
  dsimp only [t34653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64732_ok,t64733_ok,t64734_ok,t64735_ok,t64736_ok,t64737_ok]
  decide +kernel
def t34652 : CertTree := (.branch false t64726 [(3,t64727),(4,t64728),(5,t64729),(8,t64730),(9,t64731)])
theorem t34652_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,3,4,0,0,2] [] [] t34652 = true := by
  dsimp only [t34652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64726_ok,t64727_ok,t64728_ok,t64729_ok,t64730_ok,t64731_ok]
  decide +kernel
def t34651 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t34651_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,3,4,0,0,2] [8] [] t34651 = true := by
  decide +kernel
def t17519 : CertTree := (.branch false t34651 [(2,t34652),(3,t34653),(4,t34654),(5,t34655),(8,t34656),(9,t34657)])
theorem t17519_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,3,4,0,0,2] [] [] t17519 = true := by
  dsimp only [t17519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34651_ok,t34652_ok,t34653_ok,t34654_ok,t34655_ok,t34656_ok,t34657_ok]
  decide +kernel
def t8187 : CertTree := (.advance 6 8 t17519)
theorem t8187_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,3,4,0,0,2] [] [] t8187 = true := by
  dsimp only [t8187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17519_ok]
  decide +kernel
def t3101 : CertTree := (.advance 0 2 t8187)
theorem t3101_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,3,4,0,0,2] [] [] t3101 = true := by
  dsimp only [t3101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8187_ok]
  decide +kernel
end Pure12L85
