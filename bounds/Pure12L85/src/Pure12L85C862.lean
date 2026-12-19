import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210792 : CertTree := (.conflictDup 3 6 8 11)
theorem t210792_ok : checkTreeNode 12 85 17 [1,9,0,7,6,8,4,11,16,3,2] [] [] t210792 = true := by
  decide +kernel
def t210791 : CertTree := (.conflictDup 2 4 5 8)
theorem t210791_ok : checkTreeNode 12 85 17 [1,9,16,7,6,8,4,11,0,3,2] [] [] t210791 = true := by
  decide +kernel
def t210790 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210790_ok : checkTreeNode 12 85 17 [1,9,0,7,6,8,4,11,0,3,2] [16] [] t210790 = true := by
  decide +kernel
def t210789 : CertTree := (.conflictDup 1 4 7 9)
theorem t210789_ok : checkTreeNode 12 85 17 [1,10,8,7,6,0,4,16,9,3,2] [] [] t210789 = true := by
  decide +kernel
def t210788 : CertTree := (.conflictDup 0 4 4 7)
theorem t210788_ok : checkTreeNode 12 85 17 [1,10,8,7,6,16,4,0,9,3,2] [] [] t210788 = true := by
  decide +kernel
def t210787 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t210787_ok : checkTreeNode 12 85 17 [1,10,8,7,6,0,4,0,9,3,2] [16] [] t210787 = true := by
  decide +kernel
def t209905 : CertTree := (.conflictDup 3 5 8 10)
theorem t209905_ok : checkTreeNode 12 85 16 [1,8,0,12,6,7,4,10,15,3,2] [] [] t209905 = true := by
  decide +kernel
def t209904 : CertTree := (.conflictDup 2 4 4 8)
theorem t209904_ok : checkTreeNode 12 85 16 [1,8,15,12,6,7,4,10,0,3,2] [] [] t209904 = true := by
  decide +kernel
def t209903 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209903_ok : checkTreeNode 12 85 16 [1,8,0,12,6,7,4,10,0,3,2] [15] [] t209903 = true := by
  decide +kernel
def t209902 : CertTree := (.conflictDup 3 5 8 11)
theorem t209902_ok : checkTreeNode 12 85 16 [1,8,10,14,6,7,4,12,15,3,2] [] [] t209902 = true := by
  decide +kernel
def t209901 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209901_ok : checkTreeNode 12 85 16 [1,8,10,14,6,7,4,12,0,3,2] [15] [] t209901 = true := by
  decide +kernel
def t209900 : CertTree := (.branch false t210790 [(2,t210791),(8,t210792)])
theorem t209900_ok : checkTreeNode 12 85 16 [1,9,0,7,6,8,4,11,0,3,2] [] [] t209900 = true := by
  dsimp only [t209900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210790_ok,t210791_ok,t210792_ok]
  decide +kernel
def t209899 : CertTree := (.branch false t210787 [(5,t210788),(7,t210789)])
theorem t209899_ok : checkTreeNode 12 85 16 [1,10,8,7,6,0,4,0,9,3,2] [] [] t209899 = true := by
  dsimp only [t209899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210787_ok,t210788_ok,t210789_ok]
  decide +kernel
def t206922 : CertTree := (.branch false t209903 [(2,t209904),(8,t209905)])
theorem t206922_ok : checkTreeNode 12 85 15 [1,8,0,12,6,7,4,10,0,3,2] [] [] t206922 = true := by
  dsimp only [t206922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209903_ok,t209904_ok,t209905_ok]
  decide +kernel
def t206921 : CertTree := (.conflictDup 4 7 8 10)
theorem t206921_ok : checkTreeNode 12 85 15 [1,8,12,10,6,7,4,0,14,3,2] [] [] t206921 = true := by
  decide +kernel
def t206920 : CertTree := (.conflictDup 0 4 4 8)
theorem t206920_ok : checkTreeNode 12 85 15 [1,8,12,10,6,7,4,14,0,3,2] [] [] t206920 = true := by
  decide +kernel
def t206919 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t206919_ok : checkTreeNode 12 85 15 [1,8,12,10,6,7,4,0,0,3,2] [14] [] t206919 = true := by
  decide +kernel
def t206918 : CertTree := (.conflictDup 0 3 8 11)
theorem t206918_ok : checkTreeNode 12 85 15 [1,8,10,0,6,7,4,12,14,3,2] [] [] t206918 = true := by
  decide +kernel
def t206917 : CertTree := (.branch false t209901 [(8,t209902)])
theorem t206917_ok : checkTreeNode 12 85 15 [1,8,10,14,6,7,4,12,0,3,2] [] [] t206917 = true := by
  dsimp only [t206917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209901_ok,t209902_ok]
  decide +kernel
def t206916 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206916_ok : checkTreeNode 12 85 15 [1,8,10,0,6,7,4,12,0,3,2] [14] [] t206916 = true := by
  decide +kernel
def t206915 : CertTree := (.conflictDup 4 6 8 10)
theorem t206915_ok : checkTreeNode 12 85 15 [1,9,0,7,6,11,4,8,14,3,2] [] [] t206915 = true := by
  decide +kernel
def t206914 : CertTree := (.conflictDup 1 3 5 8)
theorem t206914_ok : checkTreeNode 12 85 15 [1,9,14,7,6,11,4,8,0,3,2] [] [] t206914 = true := by
  decide +kernel
def t206913 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206913_ok : checkTreeNode 12 85 15 [1,9,0,7,6,11,4,8,0,3,2] [14] [] t206913 = true := by
  decide +kernel
def t206912 : CertTree := (.conflictDup 1 4 7 11)
theorem t206912_ok : checkTreeNode 12 85 15 [1,9,11,7,6,0,4,8,14,3,2] [] [] t206912 = true := by
  decide +kernel
def t206911 : CertTree := (.conflictDup 2 4 5 7)
theorem t206911_ok : checkTreeNode 12 85 15 [1,9,11,7,6,14,4,8,0,3,2] [] [] t206911 = true := by
  decide +kernel
def t206910 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206910_ok : checkTreeNode 12 85 15 [1,9,11,7,6,0,4,8,0,3,2] [14] [] t206910 = true := by
  decide +kernel
def t206909 : CertTree := (.advance 6 8 t209900)
theorem t206909_ok : checkTreeNode 12 85 15 [1,9,0,7,6,8,4,11,0,3,2] [] [] t206909 = true := by
  dsimp only [t206909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209900_ok]
  decide +kernel
def t206908 : CertTree := (.advance 2 4 t209899)
theorem t206908_ok : checkTreeNode 12 85 15 [1,10,8,7,6,0,4,0,9,3,2] [] [] t206908 = true := by
  dsimp only [t206908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209899_ok]
  decide +kernel
def t206907 : CertTree := (.conflictDup 2 5 7 10)
theorem t206907_ok : checkTreeNode 12 85 15 [1,9,7,12,6,0,4,14,8,3,2] [] [] t206907 = true := by
  decide +kernel
def t206906 : CertTree := (.conflictDup 3 5 5 7)
theorem t206906_ok : checkTreeNode 12 85 15 [1,9,7,12,6,14,4,0,8,3,2] [] [] t206906 = true := by
  decide +kernel
def t206905 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206905_ok : checkTreeNode 12 85 15 [1,9,7,12,6,0,4,0,8,3,2] [14] [] t206905 = true := by
  decide +kernel
def t206904 : CertTree := (.conflictDup 4 7 8 11)
theorem t206904_ok : checkTreeNode 12 85 15 [1,10,7,0,6,9,4,8,14,3,2] [] [] t206904 = true := by
  decide +kernel
def t206903 : CertTree := (.conflictDup 2 4 5 8)
theorem t206903_ok : checkTreeNode 12 85 15 [1,10,7,14,6,9,4,8,0,3,2] [] [] t206903 = true := by
  decide +kernel
def t206902 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206902_ok : checkTreeNode 12 85 15 [1,10,7,0,6,9,4,8,0,3,2] [14] [] t206902 = true := by
  decide +kernel
def t198159 : CertTree := (.conflictDup 4 6 8 11)
theorem t198159_ok : checkTreeNode 12 85 14 [1,9,0,8,6,12,4,7,13,3,2] [] [] t198159 = true := by
  decide +kernel
def t198158 : CertTree := (.conflictDup 0 3 5 8)
theorem t198158_ok : checkTreeNode 12 85 14 [1,9,13,8,6,12,4,7,0,3,2] [] [] t198158 = true := by
  decide +kernel
def t198157 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198157_ok : checkTreeNode 12 85 14 [1,9,0,8,6,12,4,7,0,3,2] [13] [] t198157 = true := by
  decide +kernel
def t198156 : CertTree := (.conflictDup 2 4 7 9)
theorem t198156_ok : checkTreeNode 12 85 14 [1,9,12,8,6,0,4,7,13,3,2] [] [] t198156 = true := by
  decide +kernel
def t198155 : CertTree := (.conflictDup 0 4 4 8)
theorem t198155_ok : checkTreeNode 12 85 14 [1,9,12,8,6,13,4,7,0,3,2] [] [] t198155 = true := by
  decide +kernel
def t198154 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198154_ok : checkTreeNode 12 85 14 [1,9,12,8,6,0,4,7,0,3,2] [13] [] t198154 = true := by
  decide +kernel
def t198153 : CertTree := (.conflictDup 3 5 8 11)
theorem t198153_ok : checkTreeNode 12 85 14 [1,8,0,12,6,10,4,7,13,3,2] [] [] t198153 = true := by
  decide +kernel
def t198152 : CertTree := (.conflictDup 1 3 5 8)
theorem t198152_ok : checkTreeNode 12 85 14 [1,8,13,12,6,10,4,7,0,3,2] [] [] t198152 = true := by
  decide +kernel
def t198151 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198151_ok : checkTreeNode 12 85 14 [1,8,0,12,6,10,4,7,0,3,2] [13] [] t198151 = true := by
  decide +kernel
def t198150 : CertTree := (.conflictDup 3 5 8 10)
theorem t198150_ok : checkTreeNode 12 85 14 [1,8,12,10,6,0,4,7,13,3,2] [] [] t198150 = true := by
  decide +kernel
def t198149 : CertTree := (.conflictDup 1 4 4 8)
theorem t198149_ok : checkTreeNode 12 85 14 [1,8,12,10,6,13,4,7,0,3,2] [] [] t198149 = true := by
  decide +kernel
def t198148 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198148_ok : checkTreeNode 12 85 14 [1,8,12,10,6,0,4,7,0,3,2] [13] [] t198148 = true := by
  decide +kernel
def t198147 : CertTree := (.advance 6 8 t206922)
theorem t198147_ok : checkTreeNode 12 85 14 [1,8,0,12,6,7,4,10,0,3,2] [] [] t198147 = true := by
  dsimp only [t198147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206922_ok]
  decide +kernel
def t198146 : CertTree := (.branch false t206919 [(7,t206920),(8,t206921)])
theorem t198146_ok : checkTreeNode 12 85 14 [1,8,12,10,6,7,4,0,0,3,2] [] [] t198146 = true := by
  dsimp only [t198146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206919_ok,t206920_ok,t206921_ok]
  decide +kernel
def t198145 : CertTree := (.branch false t206916 [(3,t206917),(8,t206918)])
theorem t198145_ok : checkTreeNode 12 85 14 [1,8,10,0,6,7,4,12,0,3,2] [] [] t198145 = true := by
  dsimp only [t198145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206916_ok,t206917_ok,t206918_ok]
  decide +kernel
def t198144 : CertTree := (.branch false t206913 [(2,t206914),(8,t206915)])
theorem t198144_ok : checkTreeNode 12 85 14 [1,9,0,7,6,11,4,8,0,3,2] [] [] t198144 = true := by
  dsimp only [t198144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206913_ok,t206914_ok,t206915_ok]
  decide +kernel
def t198143 : CertTree := (.branch false t206910 [(5,t206911),(8,t206912)])
theorem t198143_ok : checkTreeNode 12 85 14 [1,9,11,7,6,0,4,8,0,3,2] [] [] t198143 = true := by
  dsimp only [t198143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206910_ok,t206911_ok,t206912_ok]
  decide +kernel
def t198142 : CertTree := (.advance 4 6 t206909)
theorem t198142_ok : checkTreeNode 12 85 14 [1,9,0,7,6,8,4,11,0,3,2] [] [] t198142 = true := by
  dsimp only [t198142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206909_ok]
  decide +kernel
def t198141 : CertTree := (.advance 8 11 t206908)
theorem t198141_ok : checkTreeNode 12 85 14 [1,10,8,7,6,0,4,0,9,3,2] [] [] t198141 = true := by
  dsimp only [t198141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206908_ok]
  decide +kernel
def t198140 : CertTree := (.branch false t206905 [(5,t206906),(7,t206907)])
theorem t198140_ok : checkTreeNode 12 85 14 [1,9,7,12,6,0,4,0,8,3,2] [] [] t198140 = true := by
  dsimp only [t198140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206905_ok,t206906_ok,t206907_ok]
  decide +kernel
def t198139 : CertTree := (.branch false t206902 [(3,t206903),(8,t206904)])
theorem t198139_ok : checkTreeNode 12 85 14 [1,10,7,0,6,9,4,8,0,3,2] [] [] t198139 = true := by
  dsimp only [t198139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206902_ok,t206903_ok,t206904_ok]
  decide +kernel
def t198138 : CertTree := (.conflictDup 0 3 8 11)
theorem t198138_ok : checkTreeNode 12 85 14 [1,10,7,9,6,0,4,8,13,3,2] [] [] t198138 = true := by
  decide +kernel
def t198137 : CertTree := (.conflictDup 1 3 5 7)
theorem t198137_ok : checkTreeNode 12 85 14 [1,10,7,9,6,13,4,8,0,3,2] [] [] t198137 = true := by
  decide +kernel
def t198136 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198136_ok : checkTreeNode 12 85 14 [1,10,7,9,6,0,4,8,0,3,2] [13] [] t198136 = true := by
  decide +kernel
def t198135 : CertTree := (.conflictDup 4 7 8 11)
theorem t198135_ok : checkTreeNode 12 85 14 [1,9,7,0,6,8,4,11,13,3,2] [] [] t198135 = true := by
  decide +kernel
def t198134 : CertTree := (.conflictDup 1 4 4 8)
theorem t198134_ok : checkTreeNode 12 85 14 [1,9,7,13,6,8,4,11,0,3,2] [] [] t198134 = true := by
  decide +kernel
def t198133 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198133_ok : checkTreeNode 12 85 14 [1,9,7,0,6,8,4,11,0,3,2] [13] [] t198133 = true := by
  decide +kernel
def t178858 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t178858_ok : checkTreeNode 12 85 13 [1,9,0,8,6,0,4,7,12,3,2] [] [] t178858 = true := by
  decide +kernel
def t178857 : CertTree := (.branch false t198157 [(2,t198158),(8,t198159)])
theorem t178857_ok : checkTreeNode 12 85 13 [1,9,0,8,6,12,4,7,0,3,2] [] [] t178857 = true := by
  dsimp only [t178857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198157_ok,t198158_ok,t198159_ok]
  decide +kernel
def t178856 : CertTree := (.branch false t198154 [(5,t198155),(8,t198156)])
theorem t178856_ok : checkTreeNode 12 85 13 [1,9,12,8,6,0,4,7,0,3,2] [] [] t178856 = true := by
  dsimp only [t178856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198154_ok,t198155_ok,t198156_ok]
  decide +kernel
def t178855 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t178855_ok : checkTreeNode 12 85 13 [1,9,0,8,6,0,4,7,0,3,2] [12] [] t178855 = true := by
  decide +kernel
def t178854 : CertTree := (.conflictDup 1 3 8 11)
theorem t178854_ok : checkTreeNode 12 85 13 [1,9,8,0,6,0,4,7,12,3,2] [] [] t178854 = true := by
  decide +kernel
def t178853 : CertTree := (.conflictDup 0 3 4 6)
theorem t178853_ok : checkTreeNode 12 85 13 [1,9,8,0,6,12,4,7,0,3,2] [] [] t178853 = true := by
  decide +kernel
def t178852 : CertTree := (.conflictDup 0 3 3 5)
theorem t178852_ok : checkTreeNode 12 85 13 [1,9,8,12,6,0,4,7,0,3,2] [] [] t178852 = true := by
  decide +kernel
def t178851 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t178851_ok : checkTreeNode 12 85 13 [1,9,8,0,6,0,4,7,0,3,2] [12] [] t178851 = true := by
  decide +kernel
def t178850 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t178850_ok : checkTreeNode 12 85 13 [1,8,0,0,6,10,4,7,12,3,2] [] [] t178850 = true := by
  decide +kernel
def t178849 : CertTree := (.branch false t198151 [(2,t198152),(8,t198153)])
theorem t178849_ok : checkTreeNode 12 85 13 [1,8,0,12,6,10,4,7,0,3,2] [] [] t178849 = true := by
  dsimp only [t178849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198151_ok,t198152_ok,t198153_ok]
  decide +kernel
def t178848 : CertTree := (.conflictDup 0 3 5 8)
theorem t178848_ok : checkTreeNode 12 85 13 [1,8,12,0,6,10,4,7,0,3,2] [] [] t178848 = true := by
  decide +kernel
def t178847 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178847_ok : checkTreeNode 12 85 13 [1,8,0,0,6,10,4,7,0,3,2] [12] [] t178847 = true := by
  decide +kernel
def t178846 : CertTree := (.dual 7 [(1,p 0x44831431882c418820c2)] [])
theorem t178846_ok : checkTreeNode 12 85 13 [1,8,0,10,6,0,4,7,12,3,2] [] [] t178846 = true := by
  decide +kernel
def t178845 : CertTree := (.conflictDup 3 5 5 7)
theorem t178845_ok : checkTreeNode 12 85 13 [1,8,0,10,6,12,4,7,0,3,2] [] [] t178845 = true := by
  decide +kernel
def t178844 : CertTree := (.branch false t198148 [(5,t198149),(8,t198150)])
theorem t178844_ok : checkTreeNode 12 85 13 [1,8,12,10,6,0,4,7,0,3,2] [] [] t178844 = true := by
  dsimp only [t178844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198148_ok,t198149_ok,t198150_ok]
  decide +kernel
def t178843 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t178843_ok : checkTreeNode 12 85 13 [1,8,0,10,6,0,4,7,0,3,2] [12] [] t178843 = true := by
  decide +kernel
def t178842 : CertTree := (.conflictDup 0 3 7 9)
theorem t178842_ok : checkTreeNode 12 85 13 [1,8,10,0,6,0,4,7,12,3,2] [] [] t178842 = true := by
  decide +kernel
def t178841 : CertTree := (.conflictDup 1 3 4 6)
theorem t178841_ok : checkTreeNode 12 85 13 [1,8,10,0,6,12,4,7,0,3,2] [] [] t178841 = true := by
  decide +kernel
def t178840 : CertTree := (.conflictDup 1 3 3 5)
theorem t178840_ok : checkTreeNode 12 85 13 [1,8,10,12,6,0,4,7,0,3,2] [] [] t178840 = true := by
  decide +kernel
def t178839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t178839_ok : checkTreeNode 12 85 13 [1,8,10,0,6,0,4,7,0,3,2] [12] [] t178839 = true := by
  decide +kernel
def t178838 : CertTree := (.conflictDup 4 7 8 11)
theorem t178838_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,4,0,12,3,2] [] [] t178838 = true := by
  decide +kernel
def t178837 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t178837_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,4,12,0,3,2] [] [] t178837 = true := by
  decide +kernel
def t178836 : CertTree := (.conflictDup 1 3 3 6)
theorem t178836_ok : checkTreeNode 12 85 13 [1,9,12,8,6,7,4,0,0,3,2] [] [] t178836 = true := by
  decide +kernel
def t178835 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178835_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,4,0,0,3,2] [12] [] t178835 = true := by
  decide +kernel
def t178834 : CertTree := (.conflictDup 4 7 8 11)
theorem t178834_ok : checkTreeNode 12 85 13 [1,8,0,0,6,7,4,10,12,3,2] [] [] t178834 = true := by
  decide +kernel
def t178833 : CertTree := (.advance 4 6 t198147)
theorem t178833_ok : checkTreeNode 12 85 13 [1,8,0,12,6,7,4,10,0,3,2] [] [] t178833 = true := by
  dsimp only [t178833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198147_ok]
  decide +kernel
def t178832 : CertTree := (.conflictDup 0 3 5 8)
theorem t178832_ok : checkTreeNode 12 85 13 [1,8,12,0,6,7,4,10,0,3,2] [] [] t178832 = true := by
  decide +kernel
def t178831 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178831_ok : checkTreeNode 12 85 13 [1,8,0,0,6,7,4,10,0,3,2] [12] [] t178831 = true := by
  decide +kernel
def t178830 : CertTree := (.conflictDup 4 7 8 11)
theorem t178830_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,4,0,12,3,2] [] [] t178830 = true := by
  decide +kernel
def t178829 : CertTree := (.conflictDup 3 5 6 8)
theorem t178829_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,4,12,0,3,2] [] [] t178829 = true := by
  decide +kernel
def t178828 : CertTree := (.advance 4 6 t198146)
theorem t178828_ok : checkTreeNode 12 85 13 [1,8,12,10,6,7,4,0,0,3,2] [] [] t178828 = true := by
  dsimp only [t178828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198146_ok]
  decide +kernel
def t178827 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178827_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,4,0,0,3,2] [12] [] t178827 = true := by
  decide +kernel
def t178826 : CertTree := (.conflictDup 4 7 8 11)
theorem t178826_ok : checkTreeNode 12 85 13 [1,8,10,0,6,7,4,0,12,3,2] [] [] t178826 = true := by
  decide +kernel
def t178825 : CertTree := (.advance 4 6 t198145)
theorem t178825_ok : checkTreeNode 12 85 13 [1,8,10,0,6,7,4,12,0,3,2] [] [] t178825 = true := by
  dsimp only [t178825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198145_ok]
  decide +kernel
def t178824 : CertTree := (.conflictDup 1 3 3 5)
theorem t178824_ok : checkTreeNode 12 85 13 [1,8,10,12,6,7,4,0,0,3,2] [] [] t178824 = true := by
  decide +kernel
def t178823 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t178823_ok : checkTreeNode 12 85 13 [1,8,10,0,6,7,4,0,0,3,2] [12] [] t178823 = true := by
  decide +kernel
def t178822 : CertTree := (.advance 3 5 t198144)
theorem t178822_ok : checkTreeNode 12 85 13 [1,9,0,7,6,11,4,8,0,3,2] [] [] t178822 = true := by
  dsimp only [t178822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198144_ok]
  decide +kernel
def t178821 : CertTree := (.advance 3 5 t198143)
theorem t178821_ok : checkTreeNode 12 85 13 [1,9,11,7,6,0,4,8,0,3,2] [] [] t178821 = true := by
  dsimp only [t178821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198143_ok]
  decide +kernel
def t178820 : CertTree := (.advance 3 5 t198142)
theorem t178820_ok : checkTreeNode 12 85 13 [1,9,0,7,6,8,4,11,0,3,2] [] [] t178820 = true := by
  dsimp only [t178820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198142_ok]
  decide +kernel
def t178819 : CertTree := (.advance 3 5 t198141)
theorem t178819_ok : checkTreeNode 12 85 13 [1,10,8,7,6,0,4,0,9,3,2] [] [] t178819 = true := by
  dsimp only [t178819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198141_ok]
  decide +kernel
def t178818 : CertTree := (.conflictDup 6 8 8 11)
theorem t178818_ok : checkTreeNode 12 85 13 [1,9,8,7,6,0,4,12,11,3,2] [] [] t178818 = true := by
  decide +kernel
def t178817 : CertTree := (.conflictDup 5 7 8 11)
theorem t178817_ok : checkTreeNode 12 85 13 [1,9,8,7,6,12,4,0,11,3,2] [] [] t178817 = true := by
  decide +kernel
def t178816 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t178816_ok : checkTreeNode 12 85 13 [1,9,8,7,6,0,4,0,11,3,2] [12] [] t178816 = true := by
  decide +kernel
def t178815 : CertTree := (.conflictDup 4 6 8 11)
theorem t178815_ok : checkTreeNode 12 85 13 [1,8,0,7,6,11,4,10,12,3,2] [] [] t178815 = true := by
  decide +kernel
def t178814 : CertTree := (.conflictDup 2 5 5 8)
theorem t178814_ok : checkTreeNode 12 85 13 [1,8,12,7,6,11,4,10,0,3,2] [] [] t178814 = true := by
  decide +kernel
def t178813 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178813_ok : checkTreeNode 12 85 13 [1,8,0,7,6,11,4,10,0,3,2] [12] [] t178813 = true := by
  decide +kernel
def t178812 : CertTree := (.conflictDup 0 4 7 11)
theorem t178812_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,4,10,12,3,2] [] [] t178812 = true := by
  decide +kernel
def t178811 : CertTree := (.conflictDup 1 4 5 8)
theorem t178811_ok : checkTreeNode 12 85 13 [1,8,11,7,6,12,4,10,0,3,2] [] [] t178811 = true := by
  decide +kernel
def t178810 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178810_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,4,10,0,3,2] [12] [] t178810 = true := by
  decide +kernel
def t178809 : CertTree := (.conflictDup 6 8 8 10)
theorem t178809_ok : checkTreeNode 12 85 13 [1,8,0,7,6,10,4,11,12,3,2] [] [] t178809 = true := by
  decide +kernel
def t178808 : CertTree := (.conflictDup 2 5 5 8)
theorem t178808_ok : checkTreeNode 12 85 13 [1,8,12,7,6,10,4,11,0,3,2] [] [] t178808 = true := by
  decide +kernel
def t178807 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178807_ok : checkTreeNode 12 85 13 [1,8,0,7,6,10,4,11,0,3,2] [12] [] t178807 = true := by
  decide +kernel
def t178806 : CertTree := (.conflictDup 6 8 8 11)
theorem t178806_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,4,12,11,3,2] [] [] t178806 = true := by
  decide +kernel
def t178805 : CertTree := (.conflictDup 5 7 8 11)
theorem t178805_ok : checkTreeNode 12 85 13 [1,8,10,7,6,12,4,0,11,3,2] [] [] t178805 = true := by
  decide +kernel
def t178804 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t178804_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,4,0,11,3,2] [12] [] t178804 = true := by
  decide +kernel
def t178803 : CertTree := (.conflictDup 2 4 8 11)
theorem t178803_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,4,11,12,3,2] [] [] t178803 = true := by
  decide +kernel
def t178802 : CertTree := (.conflictDup 1 3 4 6)
theorem t178802_ok : checkTreeNode 12 85 13 [1,8,10,7,6,12,4,11,0,3,2] [] [] t178802 = true := by
  decide +kernel
def t178801 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178801_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,4,11,0,3,2] [12] [] t178801 = true := by
  decide +kernel
def t178800 : CertTree := (.conflictDup 1 3 6 8)
theorem t178800_ok : checkTreeNode 12 85 13 [1,9,7,0,6,0,4,12,8,3,2] [] [] t178800 = true := by
  decide +kernel
def t178799 : CertTree := (.conflictDup 1 3 5 7)
theorem t178799_ok : checkTreeNode 12 85 13 [1,9,7,0,6,12,4,0,8,3,2] [] [] t178799 = true := by
  decide +kernel
def t178798 : CertTree := (.advance 8 11 t198140)
theorem t178798_ok : checkTreeNode 12 85 13 [1,9,7,12,6,0,4,0,8,3,2] [] [] t178798 = true := by
  dsimp only [t178798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198140_ok]
  decide +kernel
def t178797 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t178797_ok : checkTreeNode 12 85 13 [1,9,7,0,6,0,4,0,8,3,2] [12] [] t178797 = true := by
  decide +kernel
def t178796 : CertTree := (.advance 5 7 t198139)
theorem t178796_ok : checkTreeNode 12 85 13 [1,10,7,0,6,9,4,8,0,3,2] [] [] t178796 = true := by
  dsimp only [t178796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198139_ok]
  decide +kernel
def t178795 : CertTree := (.branch false t198136 [(5,t198137),(8,t198138)])
theorem t178795_ok : checkTreeNode 12 85 13 [1,10,7,9,6,0,4,8,0,3,2] [] [] t178795 = true := by
  dsimp only [t178795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198136_ok,t198137_ok,t198138_ok]
  decide +kernel
def t178794 : CertTree := (.branch false t198133 [(3,t198134),(8,t198135)])
theorem t178794_ok : checkTreeNode 12 85 13 [1,9,7,0,6,8,4,11,0,3,2] [] [] t178794 = true := by
  dsimp only [t178794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198133_ok,t198134_ok,t198135_ok]
  decide +kernel
def t178793 : CertTree := (.conflictDup 3 5 8 11)
theorem t178793_ok : checkTreeNode 12 85 13 [1,8,7,11,6,0,4,10,12,3,2] [] [] t178793 = true := by
  decide +kernel
def t178792 : CertTree := (.conflictDup 1 4 5 8)
theorem t178792_ok : checkTreeNode 12 85 13 [1,8,7,11,6,12,4,10,0,3,2] [] [] t178792 = true := by
  decide +kernel
def t178791 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178791_ok : checkTreeNode 12 85 13 [1,8,7,11,6,0,4,10,0,3,2] [12] [] t178791 = true := by
  decide +kernel
def t146282 : CertTree := (.branch false t178855 [(2,t178856),(5,t178857),(8,t178858)])
theorem t146282_ok : checkTreeNode 12 85 12 [1,9,0,8,6,0,4,7,0,3,2] [] [] t146282 = true := by
  dsimp only [t146282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178855_ok,t178856_ok,t178857_ok,t178858_ok]
  decide +kernel
def t146281 : CertTree := (.branch false t178851 [(3,t178852),(5,t178853),(8,t178854)])
theorem t146281_ok : checkTreeNode 12 85 12 [1,9,8,0,6,0,4,7,0,3,2] [] [] t146281 = true := by
  dsimp only [t146281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178851_ok,t178852_ok,t178853_ok,t178854_ok]
  decide +kernel
def t146280 : CertTree := (.branch false t178847 [(2,t178848),(3,t178849),(8,t178850)])
theorem t146280_ok : checkTreeNode 12 85 12 [1,8,0,0,6,10,4,7,0,3,2] [] [] t146280 = true := by
  dsimp only [t146280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178847_ok,t178848_ok,t178849_ok,t178850_ok]
  decide +kernel
def t146279 : CertTree := (.branch false t178843 [(2,t178844),(5,t178845),(8,t178846)])
theorem t146279_ok : checkTreeNode 12 85 12 [1,8,0,10,6,0,4,7,0,3,2] [] [] t146279 = true := by
  dsimp only [t146279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178843_ok,t178844_ok,t178845_ok,t178846_ok]
  decide +kernel
def t146278 : CertTree := (.branch false t178839 [(3,t178840),(5,t178841),(8,t178842)])
theorem t146278_ok : checkTreeNode 12 85 12 [1,8,10,0,6,0,4,7,0,3,2] [] [] t146278 = true := by
  dsimp only [t146278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178839_ok,t178840_ok,t178841_ok,t178842_ok]
  decide +kernel
def t146277 : CertTree := (.branch false t178835 [(2,t178836),(7,t178837),(8,t178838)])
theorem t146277_ok : checkTreeNode 12 85 12 [1,9,0,8,6,7,4,0,0,3,2] [] [] t146277 = true := by
  dsimp only [t146277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178835_ok,t178836_ok,t178837_ok,t178838_ok]
  decide +kernel
def t146276 : CertTree := (.branch false t178831 [(2,t178832),(3,t178833),(8,t178834)])
theorem t146276_ok : checkTreeNode 12 85 12 [1,8,0,0,6,7,4,10,0,3,2] [] [] t146276 = true := by
  dsimp only [t146276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178831_ok,t178832_ok,t178833_ok,t178834_ok]
  decide +kernel
def t146275 : CertTree := (.branch false t178827 [(2,t178828),(7,t178829),(8,t178830)])
theorem t146275_ok : checkTreeNode 12 85 12 [1,8,0,10,6,7,4,0,0,3,2] [] [] t146275 = true := by
  dsimp only [t146275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178827_ok,t178828_ok,t178829_ok,t178830_ok]
  decide +kernel
def t146274 : CertTree := (.branch false t178823 [(3,t178824),(7,t178825),(8,t178826)])
theorem t146274_ok : checkTreeNode 12 85 12 [1,8,10,0,6,7,4,0,0,3,2] [] [] t146274 = true := by
  dsimp only [t146274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178823_ok,t178824_ok,t178825_ok,t178826_ok]
  decide +kernel
def t146273 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t146273_ok : checkTreeNode 12 85 12 [1,9,0,7,6,0,4,8,11,3,2] [] [] t146273 = true := by
  decide +kernel
def t146272 : CertTree := (.advance 6 8 t178822)
theorem t146272_ok : checkTreeNode 12 85 12 [1,9,0,7,6,11,4,8,0,3,2] [] [] t146272 = true := by
  dsimp only [t146272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178822_ok]
  decide +kernel
def t146271 : CertTree := (.advance 6 8 t178821)
theorem t146271_ok : checkTreeNode 12 85 12 [1,9,11,7,6,0,4,8,0,3,2] [] [] t146271 = true := by
  dsimp only [t146271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178821_ok]
  decide +kernel
def t146270 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146270_ok : checkTreeNode 12 85 12 [1,9,0,7,6,0,4,8,0,3,2] [11] [] t146270 = true := by
  decide +kernel
def t146269 : CertTree := (.conflictDup 4 6 8 10)
theorem t146269_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,4,0,11,3,2] [] [] t146269 = true := by
  decide +kernel
def t146268 : CertTree := (.advance 5 7 t178820)
theorem t146268_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,4,11,0,3,2] [] [] t146268 = true := by
  dsimp only [t146268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178820_ok]
  decide +kernel
def t146267 : CertTree := (.conflictDup 2 4 4 7)
theorem t146267_ok : checkTreeNode 12 85 12 [1,9,11,7,6,8,4,0,0,3,2] [] [] t146267 = true := by
  decide +kernel
def t146266 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t146266_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,4,0,0,3,2] [11] [] t146266 = true := by
  decide +kernel
def t146265 : CertTree := (.advance 8 10 t178819)
theorem t146265_ok : checkTreeNode 12 85 12 [1,10,8,7,6,0,4,0,9,3,2] [] [] t146265 = true := by
  dsimp only [t146265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178819_ok]
  decide +kernel
def t146264 : CertTree := (.branch false t178816 [(5,t178817),(7,t178818)])
theorem t146264_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,4,0,11,3,2] [] [] t146264 = true := by
  dsimp only [t146264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178816_ok,t178817_ok,t178818_ok]
  decide +kernel
def t146263 : CertTree := (.conflictDup 2 4 6 8)
theorem t146263_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,4,11,0,3,2] [] [] t146263 = true := by
  decide +kernel
def t146262 : CertTree := (.conflictDup 2 4 5 7)
theorem t146262_ok : checkTreeNode 12 85 12 [1,9,8,7,6,11,4,0,0,3,2] [] [] t146262 = true := by
  decide +kernel
def t146261 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146261_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,4,0,0,3,2] [11] [] t146261 = true := by
  decide +kernel
def t146260 : CertTree := (.conflictDup 6 8 8 10)
theorem t146260_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,4,10,11,3,2] [] [] t146260 = true := by
  decide +kernel
def t146259 : CertTree := (.branch false t178813 [(2,t178814),(8,t178815)])
theorem t146259_ok : checkTreeNode 12 85 12 [1,8,0,7,6,11,4,10,0,3,2] [] [] t146259 = true := by
  dsimp only [t146259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178813_ok,t178814_ok,t178815_ok]
  decide +kernel
def t146258 : CertTree := (.branch false t178810 [(5,t178811),(8,t178812)])
theorem t146258_ok : checkTreeNode 12 85 12 [1,8,11,7,6,0,4,10,0,3,2] [] [] t146258 = true := by
  dsimp only [t146258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178810_ok,t178811_ok,t178812_ok]
  decide +kernel
def t146257 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146257_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,4,10,0,3,2] [11] [] t146257 = true := by
  decide +kernel
def t146256 : CertTree := (.conflictDup 4 6 8 11)
theorem t146256_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,4,0,11,3,2] [] [] t146256 = true := by
  decide +kernel
def t146255 : CertTree := (.branch false t178807 [(2,t178808),(8,t178809)])
theorem t146255_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,4,11,0,3,2] [] [] t146255 = true := by
  dsimp only [t146255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178807_ok,t178808_ok,t178809_ok]
  decide +kernel
def t146254 : CertTree := (.conflictDup 0 3 4 7)
theorem t146254_ok : checkTreeNode 12 85 12 [1,8,11,7,6,10,4,0,0,3,2] [] [] t146254 = true := by
  decide +kernel
def t146253 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t146253_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,4,0,0,3,2] [11] [] t146253 = true := by
  decide +kernel
def t146252 : CertTree := (.branch false t178804 [(5,t178805),(7,t178806)])
theorem t146252_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,4,0,11,3,2] [] [] t146252 = true := by
  dsimp only [t146252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178804_ok,t178805_ok,t178806_ok]
  decide +kernel
def t146251 : CertTree := (.branch false t178801 [(5,t178802),(8,t178803)])
theorem t146251_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,4,11,0,3,2] [] [] t146251 = true := by
  dsimp only [t146251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178801_ok,t178802_ok,t178803_ok]
  decide +kernel
def t146250 : CertTree := (.conflictDup 2 4 4 6)
theorem t146250_ok : checkTreeNode 12 85 12 [1,8,10,7,6,11,4,0,0,3,2] [] [] t146250 = true := by
  decide +kernel
def t146249 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146249_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,4,0,0,3,2] [11] [] t146249 = true := by
  decide +kernel
def t146248 : CertTree := (.branch false t178797 [(3,t178798),(5,t178799),(7,t178800)])
theorem t146248_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,4,0,8,3,2] [] [] t146248 = true := by
  dsimp only [t146248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178797_ok,t178798_ok,t178799_ok,t178800_ok]
  decide +kernel
def t146247 : CertTree := (.advance 6 8 t178796)
theorem t146247_ok : checkTreeNode 12 85 12 [1,10,7,0,6,9,4,8,0,3,2] [] [] t146247 = true := by
  dsimp only [t146247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178796_ok]
  decide +kernel
def t146246 : CertTree := (.advance 6 8 t178795)
theorem t146246_ok : checkTreeNode 12 85 12 [1,10,7,9,6,0,4,8,0,3,2] [] [] t146246 = true := by
  dsimp only [t146246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178795_ok]
  decide +kernel
def t146245 : CertTree := (.conflictDup 1 3 8 11)
theorem t146245_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,4,8,11,3,2] [] [] t146245 = true := by
  decide +kernel
def t146244 : CertTree := (.conflictDup 0 3 4 6)
theorem t146244_ok : checkTreeNode 12 85 12 [1,9,7,0,6,11,4,8,0,3,2] [] [] t146244 = true := by
  decide +kernel
def t146243 : CertTree := (.conflictDup 0 3 3 5)
theorem t146243_ok : checkTreeNode 12 85 12 [1,9,7,11,6,0,4,8,0,3,2] [] [] t146243 = true := by
  decide +kernel
def t146242 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146242_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,4,8,0,3,2] [11] [] t146242 = true := by
  decide +kernel
def t146241 : CertTree := (.conflictDup 1 3 8 11)
theorem t146241_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,4,0,11,3,2] [] [] t146241 = true := by
  decide +kernel
def t146240 : CertTree := (.advance 5 7 t178794)
theorem t146240_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,4,11,0,3,2] [] [] t146240 = true := by
  dsimp only [t146240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178794_ok]
  decide +kernel
def t146239 : CertTree := (.conflictDup 2 4 4 7)
theorem t146239_ok : checkTreeNode 12 85 12 [1,9,7,11,6,8,4,0,0,3,2] [] [] t146239 = true := by
  decide +kernel
def t146238 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t146238_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,4,0,0,3,2] [11] [] t146238 = true := by
  decide +kernel
def t146237 : CertTree := (.conflictDup 1 3 8 11)
theorem t146237_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,4,0,11,3,2] [] [] t146237 = true := by
  decide +kernel
def t146236 : CertTree := (.conflictDup 2 4 6 8)
theorem t146236_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,4,11,0,3,2] [] [] t146236 = true := by
  decide +kernel
def t146235 : CertTree := (.conflictDup 2 4 5 7)
theorem t146235_ok : checkTreeNode 12 85 12 [1,9,7,8,6,11,4,0,0,3,2] [] [] t146235 = true := by
  decide +kernel
def t146234 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146234_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,4,0,0,3,2] [11] [] t146234 = true := by
  decide +kernel
def t146233 : CertTree := (.conflictDup 0 3 8 11)
theorem t146233_ok : checkTreeNode 12 85 12 [1,8,7,0,6,0,4,10,11,3,2] [] [] t146233 = true := by
  decide +kernel
def t146232 : CertTree := (.conflictDup 1 3 5 7)
theorem t146232_ok : checkTreeNode 12 85 12 [1,8,7,0,6,11,4,10,0,3,2] [] [] t146232 = true := by
  decide +kernel
def t146231 : CertTree := (.branch false t178791 [(5,t178792),(8,t178793)])
theorem t146231_ok : checkTreeNode 12 85 12 [1,8,7,11,6,0,4,10,0,3,2] [] [] t146231 = true := by
  dsimp only [t146231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178791_ok,t178792_ok,t178793_ok]
  decide +kernel
def t146230 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146230_ok : checkTreeNode 12 85 12 [1,8,7,0,6,0,4,10,0,3,2] [11] [] t146230 = true := by
  decide +kernel
def t106632 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t106632_ok : checkTreeNode 12 85 11 [1,0,9,0,6,8,4,7,10,3,2] [] [] t106632 = true := by
  decide +kernel
def t106631 : CertTree := (.conflictDup 2 4 5 8)
theorem t106631_ok : checkTreeNode 12 85 11 [1,0,9,10,6,8,4,7,0,3,2] [] [] t106631 = true := by
  decide +kernel
def t106630 : CertTree := (.conflictDup 0 2 6 8)
theorem t106630_ok : checkTreeNode 12 85 11 [1,10,9,0,6,8,4,7,0,3,2] [] [] t106630 = true := by
  decide +kernel
def t106629 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106629_ok : checkTreeNode 12 85 11 [1,0,9,0,6,8,4,7,0,3,2] [10] [] t106629 = true := by
  decide +kernel
def t106628 : CertTree := (.advance 6 8 t146282)
theorem t106628_ok : checkTreeNode 12 85 11 [1,9,0,8,6,0,4,7,0,3,2] [] [] t106628 = true := by
  dsimp only [t106628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146282_ok]
  decide +kernel
def t106627 : CertTree := (.conflictDup 4 6 8 11)
theorem t106627_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,4,7,10,3,2] [] [] t106627 = true := by
  decide +kernel
def t106626 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106626_ok : checkTreeNode 12 85 11 [1,0,8,10,6,9,4,7,0,3,2] [] [] t106626 = true := by
  decide +kernel
def t106625 : CertTree := (.conflictDup 0 2 6 8)
theorem t106625_ok : checkTreeNode 12 85 11 [1,10,8,0,6,9,4,7,0,3,2] [] [] t106625 = true := by
  decide +kernel
def t106624 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106624_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,4,7,0,3,2] [10] [] t106624 = true := by
  decide +kernel
def t106623 : CertTree := (.advance 6 8 t146281)
theorem t106623_ok : checkTreeNode 12 85 11 [1,9,8,0,6,0,4,7,0,3,2] [] [] t106623 = true := by
  dsimp only [t106623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146281_ok]
  decide +kernel
def t106622 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t106622_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,4,7,10,3,2] [] [] t106622 = true := by
  decide +kernel
def t106621 : CertTree := (.advance 6 8 t146280)
theorem t106621_ok : checkTreeNode 12 85 11 [1,8,0,0,6,10,4,7,0,3,2] [] [] t106621 = true := by
  dsimp only [t106621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146280_ok]
  decide +kernel
def t106620 : CertTree := (.advance 6 8 t146279)
theorem t106620_ok : checkTreeNode 12 85 11 [1,8,0,10,6,0,4,7,0,3,2] [] [] t106620 = true := by
  dsimp only [t106620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146279_ok]
  decide +kernel
def t106619 : CertTree := (.advance 6 8 t146278)
theorem t106619_ok : checkTreeNode 12 85 11 [1,8,10,0,6,0,4,7,0,3,2] [] [] t106619 = true := by
  dsimp only [t106619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146278_ok]
  decide +kernel
def t106618 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t106618_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,4,7,0,3,2] [10] [] t106618 = true := by
  decide +kernel
def t106617 : CertTree := (.advance 5 7 t146277)
theorem t106617_ok : checkTreeNode 12 85 11 [1,9,0,8,6,7,4,0,0,3,2] [] [] t106617 = true := by
  dsimp only [t106617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146277_ok]
  decide +kernel
def t106616 : CertTree := (.conflictDup 6 8 8 11)
theorem t106616_ok : checkTreeNode 12 85 11 [1,0,8,0,6,7,4,10,9,3,2] [] [] t106616 = true := by
  decide +kernel
def t106615 : CertTree := (.dual 9998 [(833,p 0x2e5a0e2106122082),(2500,p 0x21080a1082)] [])
theorem t106615_ok : checkTreeNode 12 85 11 [1,0,8,10,6,7,4,0,9,3,2] [] [] t106615 = true := by
  decide +kernel
def t106614 : CertTree := (.conflictDup 0 2 5 7)
theorem t106614_ok : checkTreeNode 12 85 11 [1,10,8,0,6,7,4,0,9,3,2] [] [] t106614 = true := by
  decide +kernel
def t106613 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t106613_ok : checkTreeNode 12 85 11 [1,0,8,0,6,7,4,0,9,3,2] [10] [] t106613 = true := by
  decide +kernel
def t106612 : CertTree := (.conflictDup 4 6 8 10)
theorem t106612_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,4,0,10,3,2] [] [] t106612 = true := by
  decide +kernel
def t106611 : CertTree := (.advance 5 7 t146276)
theorem t106611_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,4,10,0,3,2] [] [] t106611 = true := by
  dsimp only [t106611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146276_ok]
  decide +kernel
def t106610 : CertTree := (.advance 5 7 t146275)
theorem t106610_ok : checkTreeNode 12 85 11 [1,8,0,10,6,7,4,0,0,3,2] [] [] t106610 = true := by
  dsimp only [t106610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146275_ok]
  decide +kernel
def t106609 : CertTree := (.advance 5 7 t146274)
theorem t106609_ok : checkTreeNode 12 85 11 [1,8,10,0,6,7,4,0,0,3,2] [] [] t106609 = true := by
  dsimp only [t106609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146274_ok]
  decide +kernel
def t106608 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t106608_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,4,0,0,3,2] [10] [] t106608 = true := by
  decide +kernel
def t106607 : CertTree := (.branch false t146270 [(2,t146271),(5,t146272),(8,t146273)])
theorem t106607_ok : checkTreeNode 12 85 11 [1,9,0,7,6,0,4,8,0,3,2] [] [] t106607 = true := by
  dsimp only [t106607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146270_ok,t146271_ok,t146272_ok,t146273_ok]
  decide +kernel
def t106606 : CertTree := (.branch false t146266 [(2,t146267),(7,t146268),(8,t146269)])
theorem t106606_ok : checkTreeNode 12 85 11 [1,9,0,7,6,8,4,0,0,3,2] [] [] t106606 = true := by
  dsimp only [t106606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146266_ok,t146267_ok,t146268_ok,t146269_ok]
  decide +kernel
def t106605 : CertTree := (.conflictDup 6 8 8 11)
theorem t106605_ok : checkTreeNode 12 85 11 [1,0,8,7,6,0,4,10,9,3,2] [] [] t106605 = true := by
  decide +kernel
def t106604 : CertTree := (.conflictDup 5 7 8 11)
theorem t106604_ok : checkTreeNode 12 85 11 [1,0,8,7,6,10,4,0,9,3,2] [] [] t106604 = true := by
  decide +kernel
def t106603 : CertTree := (.advance 0 2 t146265)
theorem t106603_ok : checkTreeNode 12 85 11 [1,10,8,7,6,0,4,0,9,3,2] [] [] t106603 = true := by
  dsimp only [t106603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146265_ok]
  decide +kernel
def t106602 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t106602_ok : checkTreeNode 12 85 11 [1,0,8,7,6,0,4,0,9,3,2] [10] [] t106602 = true := by
  decide +kernel
def t106601 : CertTree := (.branch false t146261 [(5,t146262),(7,t146263),(8,t146264)])
theorem t106601_ok : checkTreeNode 12 85 11 [1,9,8,7,6,0,4,0,0,3,2] [] [] t106601 = true := by
  dsimp only [t106601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146261_ok,t146262_ok,t146263_ok,t146264_ok]
  decide +kernel
def t106600 : CertTree := (.conflictDup 3 5 8 10)
theorem t106600_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,4,0,10,3,2] [] [] t106600 = true := by
  decide +kernel
def t106599 : CertTree := (.branch false t146257 [(2,t146258),(5,t146259),(8,t146260)])
theorem t106599_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,4,10,0,3,2] [] [] t106599 = true := by
  dsimp only [t106599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146257_ok,t146258_ok,t146259_ok,t146260_ok]
  decide +kernel
def t106598 : CertTree := (.branch false t146253 [(2,t146254),(7,t146255),(8,t146256)])
theorem t106598_ok : checkTreeNode 12 85 11 [1,8,0,7,6,10,4,0,0,3,2] [] [] t106598 = true := by
  dsimp only [t106598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146253_ok,t146254_ok,t146255_ok,t146256_ok]
  decide +kernel
def t106597 : CertTree := (.branch false t146249 [(5,t146250),(7,t146251),(8,t146252)])
theorem t106597_ok : checkTreeNode 12 85 11 [1,8,10,7,6,0,4,0,0,3,2] [] [] t106597 = true := by
  dsimp only [t106597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146249_ok,t146250_ok,t146251_ok,t146252_ok]
  decide +kernel
def t106596 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t106596_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,4,0,0,3,2] [10] [] t106596 = true := by
  decide +kernel
def t106595 : CertTree := (.conflictDup 2 5 6 9)
theorem t106595_ok : checkTreeNode 12 85 11 [1,0,7,9,6,0,4,10,8,3,2] [] [] t106595 = true := by
  decide +kernel
def t106594 : CertTree := (.conflictDup 2 4 4 6)
theorem t106594_ok : checkTreeNode 12 85 11 [1,0,7,9,6,10,4,0,8,3,2] [] [] t106594 = true := by
  decide +kernel
def t106593 : CertTree := (.conflictDup 0 2 8 10)
theorem t106593_ok : checkTreeNode 12 85 11 [1,10,7,9,6,0,4,0,8,3,2] [] [] t106593 = true := by
  decide +kernel
def t106592 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t106592_ok : checkTreeNode 12 85 11 [1,0,7,9,6,0,4,0,8,3,2] [10] [] t106592 = true := by
  decide +kernel
def t106591 : CertTree := (.advance 8 10 t146248)
theorem t106591_ok : checkTreeNode 12 85 11 [1,9,7,0,6,0,4,0,8,3,2] [] [] t106591 = true := by
  dsimp only [t106591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146248_ok]
  decide +kernel
def t106590 : CertTree := (.conflictDup 4 6 8 11)
theorem t106590_ok : checkTreeNode 12 85 11 [1,0,7,0,6,9,4,8,10,3,2] [] [] t106590 = true := by
  decide +kernel
def t106589 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106589_ok : checkTreeNode 12 85 11 [1,0,7,10,6,9,4,8,0,3,2] [] [] t106589 = true := by
  decide +kernel
def t106588 : CertTree := (.advance 0 2 t146247)
theorem t106588_ok : checkTreeNode 12 85 11 [1,10,7,0,6,9,4,8,0,3,2] [] [] t106588 = true := by
  dsimp only [t106588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146247_ok]
  decide +kernel
def t106587 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106587_ok : checkTreeNode 12 85 11 [1,0,7,0,6,9,4,8,0,3,2] [10] [] t106587 = true := by
  decide +kernel
def t106586 : CertTree := (.conflictDup 3 5 8 11)
theorem t106586_ok : checkTreeNode 12 85 11 [1,0,7,9,6,0,4,8,10,3,2] [] [] t106586 = true := by
  decide +kernel
def t106585 : CertTree := (.conflictDup 2 5 5 8)
theorem t106585_ok : checkTreeNode 12 85 11 [1,0,7,9,6,10,4,8,0,3,2] [] [] t106585 = true := by
  decide +kernel
def t106584 : CertTree := (.advance 0 2 t146246)
theorem t106584_ok : checkTreeNode 12 85 11 [1,10,7,9,6,0,4,8,0,3,2] [] [] t106584 = true := by
  dsimp only [t106584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146246_ok]
  decide +kernel
def t106583 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106583_ok : checkTreeNode 12 85 11 [1,0,7,9,6,0,4,8,0,3,2] [10] [] t106583 = true := by
  decide +kernel
def t106582 : CertTree := (.branch false t146242 [(3,t146243),(5,t146244),(8,t146245)])
theorem t106582_ok : checkTreeNode 12 85 11 [1,9,7,0,6,0,4,8,0,3,2] [] [] t106582 = true := by
  dsimp only [t106582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146242_ok,t146243_ok,t146244_ok,t146245_ok]
  decide +kernel
def t106581 : CertTree := (.conflictDup 6 8 8 10)
theorem t106581_ok : checkTreeNode 12 85 11 [1,0,7,0,6,8,4,9,10,3,2] [] [] t106581 = true := by
  decide +kernel
def t106580 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t106580_ok : checkTreeNode 12 85 11 [1,0,7,10,6,8,4,9,0,3,2] [] [] t106580 = true := by
  decide +kernel
def t106579 : CertTree := (.conflictDup 0 3 4 7)
theorem t106579_ok : checkTreeNode 12 85 11 [1,10,7,0,6,8,4,9,0,3,2] [] [] t106579 = true := by
  decide +kernel
def t106578 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106578_ok : checkTreeNode 12 85 11 [1,0,7,0,6,8,4,9,0,3,2] [10] [] t106578 = true := by
  decide +kernel
def t106577 : CertTree := (.branch false t146238 [(3,t146239),(7,t146240),(8,t146241)])
theorem t106577_ok : checkTreeNode 12 85 11 [1,9,7,0,6,8,4,0,0,3,2] [] [] t106577 = true := by
  dsimp only [t106577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146238_ok,t146239_ok,t146240_ok,t146241_ok]
  decide +kernel
def t106576 : CertTree := (.branch false t146234 [(5,t146235),(7,t146236),(8,t146237)])
theorem t106576_ok : checkTreeNode 12 85 11 [1,9,7,8,6,0,4,0,0,3,2] [] [] t106576 = true := by
  dsimp only [t106576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146234_ok,t146235_ok,t146236_ok,t146237_ok]
  decide +kernel
def t106575 : CertTree := (.conflictDup 1 3 8 11)
theorem t106575_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,4,0,10,3,2] [] [] t106575 = true := by
  decide +kernel
def t106574 : CertTree := (.branch false t146230 [(3,t146231),(5,t146232),(8,t146233)])
theorem t106574_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,4,10,0,3,2] [] [] t106574 = true := by
  dsimp only [t106574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146230_ok,t146231_ok,t146232_ok,t146233_ok]
  decide +kernel
def t106573 : CertTree := (.conflictDup 0 3 4 6)
theorem t106573_ok : checkTreeNode 12 85 11 [1,8,7,0,6,10,4,0,0,3,2] [] [] t106573 = true := by
  decide +kernel
def t106572 : CertTree := (.conflictDup 0 3 3 5)
theorem t106572_ok : checkTreeNode 12 85 11 [1,8,7,10,6,0,4,0,0,3,2] [] [] t106572 = true := by
  decide +kernel
def t106571 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t106571_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,4,0,0,3,2] [10] [] t106571 = true := by
  decide +kernel
def t68595 : CertTree := (.conflictDup 4 6 8 11)
theorem t68595_ok : checkTreeNode 12 85 10 [1,0,0,0,6,8,4,7,9,3,2] [] [] t68595 = true := by
  decide +kernel
def t68594 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68594_ok : checkTreeNode 12 85 10 [1,0,0,9,6,8,4,7,0,3,2] [] [] t68594 = true := by
  decide +kernel
def t68593 : CertTree := (.branch false t106629 [(1,t106630),(3,t106631),(8,t106632)])
theorem t68593_ok : checkTreeNode 12 85 10 [1,0,9,0,6,8,4,7,0,3,2] [] [] t68593 = true := by
  dsimp only [t68593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106629_ok,t106630_ok,t106631_ok,t106632_ok]
  decide +kernel
def t68592 : CertTree := (.dual 8 [(1,p 0x172d2814938d24318818c2),(4,p 0x1218c6)] [])
theorem t68592_ok : checkTreeNode 12 85 10 [1,9,0,0,6,8,4,7,0,3,2] [] [] t68592 = true := by
  decide +kernel
def t68591 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t68591_ok : checkTreeNode 12 85 10 [1,0,0,0,6,8,4,7,0,3,2] [9] [] t68591 = true := by
  decide +kernel
def t68590 : CertTree := (.conflictDup 3 5 8 11)
theorem t68590_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,4,7,9,3,2] [] [] t68590 = true := by
  decide +kernel
def t68589 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68589_ok : checkTreeNode 12 85 10 [1,0,0,8,6,9,4,7,0,3,2] [] [] t68589 = true := by
  decide +kernel
def t68588 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68588_ok : checkTreeNode 12 85 10 [1,0,9,8,6,0,4,7,0,3,2] [] [] t68588 = true := by
  decide +kernel
def t68587 : CertTree := (.advance 0 2 t106628)
theorem t68587_ok : checkTreeNode 12 85 10 [1,9,0,8,6,0,4,7,0,3,2] [] [] t68587 = true := by
  dsimp only [t68587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106628_ok]
  decide +kernel
def t68586 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68586_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,4,7,0,3,2] [9] [] t68586 = true := by
  decide +kernel
def t68585 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68585_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,4,7,9,3,2] [] [] t68585 = true := by
  decide +kernel
def t68584 : CertTree := (.branch false t106624 [(1,t106625),(3,t106626),(8,t106627)])
theorem t68584_ok : checkTreeNode 12 85 10 [1,0,8,0,6,9,4,7,0,3,2] [] [] t68584 = true := by
  dsimp only [t68584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106624_ok,t106625_ok,t106626_ok,t106627_ok]
  decide +kernel
def t68583 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t68583_ok : checkTreeNode 12 85 10 [1,0,8,9,6,0,4,7,0,3,2] [] [] t68583 = true := by
  decide +kernel
def t68582 : CertTree := (.advance 0 2 t106623)
theorem t68582_ok : checkTreeNode 12 85 10 [1,9,8,0,6,0,4,7,0,3,2] [] [] t68582 = true := by
  dsimp only [t68582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106623_ok]
  decide +kernel
def t68581 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68581_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,4,7,0,3,2] [9] [] t68581 = true := by
  decide +kernel
def t68580 : CertTree := (.branch false t106618 [(2,t106619),(3,t106620),(5,t106621),(8,t106622)])
theorem t68580_ok : checkTreeNode 12 85 10 [1,8,0,0,6,0,4,7,0,3,2] [] [] t68580 = true := by
  dsimp only [t68580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106618_ok,t106619_ok,t106620_ok,t106621_ok,t106622_ok]
  decide +kernel
def t68579 : CertTree := (.conflictDup 3 5 8 11)
theorem t68579_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,4,0,9,3,2] [] [] t68579 = true := by
  decide +kernel
def t68578 : CertTree := (.conflictDup 4 6 6 8)
theorem t68578_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,4,9,0,3,2] [] [] t68578 = true := by
  decide +kernel
def t68577 : CertTree := (.conflictDup 2 4 4 7)
theorem t68577_ok : checkTreeNode 12 85 10 [1,0,9,8,6,7,4,0,0,3,2] [] [] t68577 = true := by
  decide +kernel
def t68576 : CertTree := (.advance 0 2 t106617)
theorem t68576_ok : checkTreeNode 12 85 10 [1,9,0,8,6,7,4,0,0,3,2] [] [] t68576 = true := by
  dsimp only [t68576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106617_ok]
  decide +kernel
def t68575 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68575_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,4,0,0,3,2] [9] [] t68575 = true := by
  decide +kernel
def t68574 : CertTree := (.branch false t106613 [(1,t106614),(3,t106615),(7,t106616)])
theorem t68574_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,4,0,9,3,2] [] [] t68574 = true := by
  dsimp only [t68574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106613_ok,t106614_ok,t106615_ok,t106616_ok]
  decide +kernel
def t68573 : CertTree := (.conflictDup 4 6 6 8)
theorem t68573_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,4,9,0,3,2] [] [] t68573 = true := by
  decide +kernel
def t68572 : CertTree := (.conflictDup 2 4 4 7)
theorem t68572_ok : checkTreeNode 12 85 10 [1,0,8,9,6,7,4,0,0,3,2] [] [] t68572 = true := by
  decide +kernel
def t68571 : CertTree := (.conflictDup 1 3 4 7)
theorem t68571_ok : checkTreeNode 12 85 10 [1,9,8,0,6,7,4,0,0,3,2] [] [] t68571 = true := by
  decide +kernel
def t68570 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68570_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,4,0,0,3,2] [9] [] t68570 = true := by
  decide +kernel
def t68569 : CertTree := (.branch false t106608 [(2,t106609),(3,t106610),(7,t106611),(8,t106612)])
theorem t68569_ok : checkTreeNode 12 85 10 [1,8,0,0,6,7,4,0,0,3,2] [] [] t68569 = true := by
  dsimp only [t68569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106608_ok,t106609_ok,t106610_ok,t106611_ok,t106612_ok]
  decide +kernel
def t68568 : CertTree := (.conflictDup 6 8 8 10)
theorem t68568_ok : checkTreeNode 12 85 10 [1,0,0,7,6,0,4,8,9,3,2] [] [] t68568 = true := by
  decide +kernel
def t68567 : CertTree := (.conflictDup 3 5 5 7)
theorem t68567_ok : checkTreeNode 12 85 10 [1,0,0,7,6,9,4,8,0,3,2] [] [] t68567 = true := by
  decide +kernel
def t68566 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68566_ok : checkTreeNode 12 85 10 [1,0,9,7,6,0,4,8,0,3,2] [] [] t68566 = true := by
  decide +kernel
def t68565 : CertTree := (.advance 0 2 t106607)
theorem t68565_ok : checkTreeNode 12 85 10 [1,9,0,7,6,0,4,8,0,3,2] [] [] t68565 = true := by
  dsimp only [t68565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106607_ok]
  decide +kernel
def t68564 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68564_ok : checkTreeNode 12 85 10 [1,0,0,7,6,0,4,8,0,3,2] [9] [] t68564 = true := by
  decide +kernel
def t68563 : CertTree := (.conflictDup 4 6 8 11)
theorem t68563_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,4,0,9,3,2] [] [] t68563 = true := by
  decide +kernel
def t68562 : CertTree := (.conflictDup 3 5 6 8)
theorem t68562_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,4,9,0,3,2] [] [] t68562 = true := by
  decide +kernel
def t68561 : CertTree := (.dual 10000 [(833,p 0x175cb41c420c2105162882),(834,p 0x5d121070e1882)] [])
theorem t68561_ok : checkTreeNode 12 85 10 [1,0,9,7,6,8,4,0,0,3,2] [] [] t68561 = true := by
  decide +kernel
def t68560 : CertTree := (.advance 0 2 t106606)
theorem t68560_ok : checkTreeNode 12 85 10 [1,9,0,7,6,8,4,0,0,3,2] [] [] t68560 = true := by
  dsimp only [t68560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106606_ok]
  decide +kernel
def t68559 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68559_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,4,0,0,3,2] [9] [] t68559 = true := by
  decide +kernel
def t68558 : CertTree := (.branch false t106602 [(1,t106603),(5,t106604),(7,t106605)])
theorem t68558_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,4,0,9,3,2] [] [] t68558 = true := by
  dsimp only [t68558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106602_ok,t106603_ok,t106604_ok,t106605_ok]
  decide +kernel
def t68557 : CertTree := (.conflictDup 3 5 6 8)
theorem t68557_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,4,9,0,3,2] [] [] t68557 = true := by
  decide +kernel
def t68556 : CertTree := (.conflictDup 3 5 5 7)
theorem t68556_ok : checkTreeNode 12 85 10 [1,0,8,7,6,9,4,0,0,3,2] [] [] t68556 = true := by
  decide +kernel
def t68555 : CertTree := (.advance 0 2 t106601)
theorem t68555_ok : checkTreeNode 12 85 10 [1,9,8,7,6,0,4,0,0,3,2] [] [] t68555 = true := by
  dsimp only [t68555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106601_ok]
  decide +kernel
def t68554 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t68554_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,4,0,0,3,2] [9] [] t68554 = true := by
  decide +kernel
def t68553 : CertTree := (.branch false t106596 [(2,t106597),(5,t106598),(7,t106599),(8,t106600)])
theorem t68553_ok : checkTreeNode 12 85 10 [1,8,0,7,6,0,4,0,0,3,2] [] [] t68553 = true := by
  dsimp only [t68553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106596_ok,t106597_ok,t106598_ok,t106599_ok,t106600_ok]
  decide +kernel
def t68552 : CertTree := (.conflictDup 6 8 8 11)
theorem t68552_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,4,9,8,3,2] [] [] t68552 = true := by
  decide +kernel
def t68551 : CertTree := (.conflictDup 5 7 8 11)
theorem t68551_ok : checkTreeNode 12 85 10 [1,0,7,0,6,9,4,0,8,3,2] [] [] t68551 = true := by
  decide +kernel
def t68550 : CertTree := (.branch false t106592 [(1,t106593),(5,t106594),(7,t106595)])
theorem t68550_ok : checkTreeNode 12 85 10 [1,0,7,9,6,0,4,0,8,3,2] [] [] t68550 = true := by
  dsimp only [t68550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106592_ok,t106593_ok,t106594_ok,t106595_ok]
  decide +kernel
def t68549 : CertTree := (.advance 0 2 t106591)
theorem t68549_ok : checkTreeNode 12 85 10 [1,9,7,0,6,0,4,0,8,3,2] [] [] t68549 = true := by
  dsimp only [t68549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106591_ok]
  decide +kernel
def t68548 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t68548_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,4,0,8,3,2] [9] [] t68548 = true := by
  decide +kernel
def t68547 : CertTree := (.conflictDup 6 8 8 10)
theorem t68547_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,4,8,9,3,2] [] [] t68547 = true := by
  decide +kernel
def t68546 : CertTree := (.branch false t106587 [(1,t106588),(3,t106589),(8,t106590)])
theorem t68546_ok : checkTreeNode 12 85 10 [1,0,7,0,6,9,4,8,0,3,2] [] [] t68546 = true := by
  dsimp only [t68546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106587_ok,t106588_ok,t106589_ok,t106590_ok]
  decide +kernel
def t68545 : CertTree := (.branch false t106583 [(1,t106584),(5,t106585),(8,t106586)])
theorem t68545_ok : checkTreeNode 12 85 10 [1,0,7,9,6,0,4,8,0,3,2] [] [] t68545 = true := by
  dsimp only [t68545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106583_ok,t106584_ok,t106585_ok,t106586_ok]
  decide +kernel
def t68544 : CertTree := (.advance 0 2 t106582)
theorem t68544_ok : checkTreeNode 12 85 10 [1,9,7,0,6,0,4,8,0,3,2] [] [] t68544 = true := by
  dsimp only [t68544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106582_ok]
  decide +kernel
def t68543 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68543_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,4,8,0,3,2] [9] [] t68543 = true := by
  decide +kernel
def t68542 : CertTree := (.conflictDup 4 6 8 11)
theorem t68542_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,4,0,9,3,2] [] [] t68542 = true := by
  decide +kernel
def t68541 : CertTree := (.branch false t106578 [(1,t106579),(3,t106580),(8,t106581)])
theorem t68541_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,4,9,0,3,2] [] [] t68541 = true := by
  dsimp only [t68541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106578_ok,t106579_ok,t106580_ok,t106581_ok]
  decide +kernel
def t68540 : CertTree := (.dual 10000 [(833,p 0x175cb41c420c2105162882),(834,p 0x5d121070e1882)] [])
theorem t68540_ok : checkTreeNode 12 85 10 [1,0,7,9,6,8,4,0,0,3,2] [] [] t68540 = true := by
  decide +kernel
def t68539 : CertTree := (.advance 0 2 t106577)
theorem t68539_ok : checkTreeNode 12 85 10 [1,9,7,0,6,8,4,0,0,3,2] [] [] t68539 = true := by
  dsimp only [t68539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106577_ok]
  decide +kernel
def t68538 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68538_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,4,0,0,3,2] [9] [] t68538 = true := by
  decide +kernel
def t68537 : CertTree := (.conflictDup 3 5 8 11)
theorem t68537_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,4,0,9,3,2] [] [] t68537 = true := by
  decide +kernel
def t68536 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68536_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,4,9,0,3,2] [] [] t68536 = true := by
  decide +kernel
def t68535 : CertTree := (.conflictDup 2 4 4 6)
theorem t68535_ok : checkTreeNode 12 85 10 [1,0,7,8,6,9,4,0,0,3,2] [] [] t68535 = true := by
  decide +kernel
def t68534 : CertTree := (.advance 0 2 t106576)
theorem t68534_ok : checkTreeNode 12 85 10 [1,9,7,8,6,0,4,0,0,3,2] [] [] t68534 = true := by
  dsimp only [t68534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106576_ok]
  decide +kernel
def t68533 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t68533_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,4,0,0,3,2] [9] [] t68533 = true := by
  decide +kernel
def t68532 : CertTree := (.branch false t106571 [(3,t106572),(5,t106573),(7,t106574),(8,t106575)])
theorem t68532_ok : checkTreeNode 12 85 10 [1,8,7,0,6,0,4,0,0,3,2] [] [] t68532 = true := by
  dsimp only [t68532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106571_ok,t106572_ok,t106573_ok,t106574_ok,t106575_ok]
  decide +kernel
def t36781 : CertTree := (.conflictDup 6 8 8 10)
theorem t36781_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,7,8,3,2] [] [] t36781 = true := by
  decide +kernel
def t36780 : CertTree := (.branch false t68591 [(1,t68592),(2,t68593),(3,t68594),(8,t68595)])
theorem t36780_ok : checkTreeNode 12 85 9 [1,0,0,0,6,8,4,7,0,3,2] [] [] t36780 = true := by
  dsimp only [t36780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68591_ok,t68592_ok,t68593_ok,t68594_ok,t68595_ok]
  decide +kernel
def t36779 : CertTree := (.branch false t68586 [(1,t68587),(2,t68588),(5,t68589),(8,t68590)])
theorem t36779_ok : checkTreeNode 12 85 9 [1,0,0,8,6,0,4,7,0,3,2] [] [] t36779 = true := by
  dsimp only [t36779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68586_ok,t68587_ok,t68588_ok,t68589_ok,t68590_ok]
  decide +kernel
def t36778 : CertTree := (.branch false t68581 [(1,t68582),(3,t68583),(5,t68584),(8,t68585)])
theorem t36778_ok : checkTreeNode 12 85 9 [1,0,8,0,6,0,4,7,0,3,2] [] [] t36778 = true := by
  dsimp only [t36778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68581_ok,t68582_ok,t68583_ok,t68584_ok,t68585_ok]
  decide +kernel
def t36777 : CertTree := (.advance 0 2 t68580)
theorem t36777_ok : checkTreeNode 12 85 9 [1,8,0,0,6,0,4,7,0,3,2] [] [] t36777 = true := by
  dsimp only [t36777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68580_ok]
  decide +kernel
def t36776 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36776_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,7,0,3,2] [8] [] t36776 = true := by
  decide +kernel
def t36775 : CertTree := (.conflictDup 4 6 8 11)
theorem t36775_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,4,0,8,3,2] [] [] t36775 = true := by
  decide +kernel
def t36774 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d25227962882),(1333,p 0x1238a1082),(1000,p 0x38a1082)] [])
theorem t36774_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,4,8,0,3,2] [] [] t36774 = true := by
  decide +kernel
def t36773 : CertTree := (.branch false t68575 [(1,t68576),(2,t68577),(7,t68578),(8,t68579)])
theorem t36773_ok : checkTreeNode 12 85 9 [1,0,0,8,6,7,4,0,0,3,2] [] [] t36773 = true := by
  dsimp only [t36773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68575_ok,t68576_ok,t68577_ok,t68578_ok,t68579_ok]
  decide +kernel
def t36772 : CertTree := (.branch false t68570 [(1,t68571),(3,t68572),(7,t68573),(8,t68574)])
theorem t36772_ok : checkTreeNode 12 85 9 [1,0,8,0,6,7,4,0,0,3,2] [] [] t36772 = true := by
  dsimp only [t36772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68570_ok,t68571_ok,t68572_ok,t68573_ok,t68574_ok]
  decide +kernel
def t36771 : CertTree := (.advance 0 2 t68569)
theorem t36771_ok : checkTreeNode 12 85 9 [1,8,0,0,6,7,4,0,0,3,2] [] [] t36771 = true := by
  dsimp only [t36771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68569_ok]
  decide +kernel
def t36770 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t36770_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,4,0,0,3,2] [8] [] t36770 = true := by
  decide +kernel
def t36769 : CertTree := (.conflictDup 3 5 8 11)
theorem t36769_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,4,0,8,3,2] [] [] t36769 = true := by
  decide +kernel
def t36768 : CertTree := (.branch false t68564 [(1,t68565),(2,t68566),(5,t68567),(8,t68568)])
theorem t36768_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,4,8,0,3,2] [] [] t36768 = true := by
  dsimp only [t36768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68564_ok,t68565_ok,t68566_ok,t68567_ok,t68568_ok]
  decide +kernel
def t36767 : CertTree := (.branch false t68559 [(1,t68560),(2,t68561),(7,t68562),(8,t68563)])
theorem t36767_ok : checkTreeNode 12 85 9 [1,0,0,7,6,8,4,0,0,3,2] [] [] t36767 = true := by
  dsimp only [t36767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68559_ok,t68560_ok,t68561_ok,t68562_ok,t68563_ok]
  decide +kernel
def t36766 : CertTree := (.branch false t68554 [(1,t68555),(5,t68556),(7,t68557),(8,t68558)])
theorem t36766_ok : checkTreeNode 12 85 9 [1,0,8,7,6,0,4,0,0,3,2] [] [] t36766 = true := by
  dsimp only [t36766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68554_ok,t68555_ok,t68556_ok,t68557_ok,t68558_ok]
  decide +kernel
def t36765 : CertTree := (.advance 0 2 t68553)
theorem t36765_ok : checkTreeNode 12 85 9 [1,8,0,7,6,0,4,0,0,3,2] [] [] t36765 = true := by
  dsimp only [t36765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68553_ok]
  decide +kernel
def t36764 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t36764_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,4,0,0,3,2] [8] [] t36764 = true := by
  decide +kernel
def t36763 : CertTree := (.branch false t68548 [(1,t68549),(3,t68550),(5,t68551),(7,t68552)])
theorem t36763_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,4,0,8,3,2] [] [] t36763 = true := by
  dsimp only [t36763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68548_ok,t68549_ok,t68550_ok,t68551_ok,t68552_ok]
  decide +kernel
def t36762 : CertTree := (.branch false t68543 [(1,t68544),(3,t68545),(5,t68546),(8,t68547)])
theorem t36762_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,4,8,0,3,2] [] [] t36762 = true := by
  dsimp only [t36762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68543_ok,t68544_ok,t68545_ok,t68546_ok,t68547_ok]
  decide +kernel
def t36761 : CertTree := (.branch false t68538 [(1,t68539),(3,t68540),(7,t68541),(8,t68542)])
theorem t36761_ok : checkTreeNode 12 85 9 [1,0,7,0,6,8,4,0,0,3,2] [] [] t36761 = true := by
  dsimp only [t36761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68538_ok,t68539_ok,t68540_ok,t68541_ok,t68542_ok]
  decide +kernel
def t36760 : CertTree := (.branch false t68533 [(1,t68534),(5,t68535),(7,t68536),(8,t68537)])
theorem t36760_ok : checkTreeNode 12 85 9 [1,0,7,8,6,0,4,0,0,3,2] [] [] t36760 = true := by
  dsimp only [t36760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68533_ok,t68534_ok,t68535_ok,t68536_ok,t68537_ok]
  decide +kernel
def t36759 : CertTree := (.advance 0 2 t68532)
theorem t36759_ok : checkTreeNode 12 85 9 [1,8,7,0,6,0,4,0,0,3,2] [] [] t36759 = true := by
  dsimp only [t36759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68532_ok]
  decide +kernel
def t36758 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36758_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,4,0,0,3,2] [8] [] t36758 = true := by
  decide +kernel
def t18557 : CertTree := (.branch false t36776 [(1,t36777),(2,t36778),(3,t36779),(5,t36780),(8,t36781)])
theorem t18557_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,4,7,0,3,2] [] [] t18557 = true := by
  dsimp only [t18557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36776_ok,t36777_ok,t36778_ok,t36779_ok,t36780_ok,t36781_ok]
  decide +kernel
def t18556 : CertTree := (.branch false t36770 [(1,t36771),(2,t36772),(3,t36773),(7,t36774),(8,t36775)])
theorem t18556_ok : checkTreeNode 12 85 8 [1,0,0,0,6,7,4,0,0,3,2] [] [] t18556 = true := by
  dsimp only [t18556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36770_ok,t36771_ok,t36772_ok,t36773_ok,t36774_ok,t36775_ok]
  decide +kernel
def t18555 : CertTree := (.branch false t36764 [(1,t36765),(2,t36766),(5,t36767),(7,t36768),(8,t36769)])
theorem t18555_ok : checkTreeNode 12 85 8 [1,0,0,7,6,0,4,0,0,3,2] [] [] t18555 = true := by
  dsimp only [t18555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36764_ok,t36765_ok,t36766_ok,t36767_ok,t36768_ok,t36769_ok]
  decide +kernel
def t18554 : CertTree := (.branch false t36758 [(1,t36759),(3,t36760),(5,t36761),(7,t36762),(8,t36763)])
theorem t18554_ok : checkTreeNode 12 85 8 [1,0,7,0,6,0,4,0,0,3,2] [] [] t18554 = true := by
  dsimp only [t18554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36758_ok,t36759_ok,t36760_ok,t36761_ok,t36762_ok,t36763_ok]
  decide +kernel
end Pure12L85
