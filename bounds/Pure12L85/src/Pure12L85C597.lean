import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205973 : CertTree := (.conflictDup 4 7 8 11)
theorem t205973_ok : checkTreeNode 12 85 15 [1,4,0,12,11,7,6,3,14,8,2] [] [] t205973 = true := by
  decide +kernel
def t205972 : CertTree := (.conflictDup 1 3 4 6)
theorem t205972_ok : checkTreeNode 12 85 15 [1,4,14,12,11,7,6,3,0,8,2] [] [] t205972 = true := by
  decide +kernel
def t205971 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205971_ok : checkTreeNode 12 85 15 [1,4,0,12,11,7,6,3,0,8,2] [14] [] t205971 = true := by
  decide +kernel
def t205970 : CertTree := (.conflictDup 4 7 7 10)
theorem t205970_ok : checkTreeNode 12 85 15 [1,4,0,11,12,7,6,3,14,8,2] [] [] t205970 = true := by
  decide +kernel
def t205969 : CertTree := (.conflictDup 2 4 4 7)
theorem t205969_ok : checkTreeNode 12 85 15 [1,4,14,11,12,7,6,3,0,8,2] [] [] t205969 = true := by
  decide +kernel
def t205968 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205968_ok : checkTreeNode 12 85 15 [1,4,0,11,12,7,6,3,0,8,2] [14] [] t205968 = true := by
  decide +kernel
def t205967 : CertTree := (.conflictDup 5 8 8 10)
theorem t205967_ok : checkTreeNode 12 85 15 [1,4,12,11,7,13,6,3,14,8,2] [] [] t205967 = true := by
  decide +kernel
def t205966 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t205966_ok : checkTreeNode 12 85 15 [1,4,12,11,7,13,6,3,0,8,2] [14] [] t205966 = true := by
  decide +kernel
def t196182 : CertTree := (.branch false t205971 [(2,t205972),(8,t205973)])
theorem t196182_ok : checkTreeNode 12 85 14 [1,4,0,12,11,7,6,3,0,8,2] [] [] t196182 = true := by
  dsimp only [t196182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205971_ok,t205972_ok,t205973_ok]
  decide +kernel
def t196181 : CertTree := (.branch false t205968 [(2,t205969),(8,t205970)])
theorem t196181_ok : checkTreeNode 12 85 14 [1,4,0,11,12,7,6,3,0,8,2] [] [] t196181 = true := by
  dsimp only [t196181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205968_ok,t205969_ok,t205970_ok]
  decide +kernel
def t196180 : CertTree := (.conflictDup 4 7 7 10)
theorem t196180_ok : checkTreeNode 12 85 14 [1,4,0,12,7,11,6,3,13,8,2] [] [] t196180 = true := by
  decide +kernel
def t196179 : CertTree := (.conflictDup 1 3 5 7)
theorem t196179_ok : checkTreeNode 12 85 14 [1,4,13,12,7,11,6,3,0,8,2] [] [] t196179 = true := by
  decide +kernel
def t196178 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196178_ok : checkTreeNode 12 85 14 [1,4,0,12,7,11,6,3,0,8,2] [13] [] t196178 = true := by
  decide +kernel
def t196177 : CertTree := (.conflictDup 5 8 8 11)
theorem t196177_ok : checkTreeNode 12 85 14 [1,4,0,11,7,13,6,3,12,8,2] [] [] t196177 = true := by
  decide +kernel
def t196176 : CertTree := (.conflictDup 2 5 6 11)
theorem t196176_ok : checkTreeNode 12 85 14 [1,4,13,11,7,0,6,3,12,8,2] [] [] t196176 = true := by
  decide +kernel
def t196175 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196175_ok : checkTreeNode 12 85 14 [1,4,0,11,7,0,6,3,12,8,2] [13] [] t196175 = true := by
  decide +kernel
def t196174 : CertTree := (.conflictDup 2 4 8 11)
theorem t196174_ok : checkTreeNode 12 85 14 [1,4,12,11,7,0,6,3,13,8,2] [] [] t196174 = true := by
  decide +kernel
def t196173 : CertTree := (.branch false t205966 [(8,t205967)])
theorem t196173_ok : checkTreeNode 12 85 14 [1,4,12,11,7,13,6,3,0,8,2] [] [] t196173 = true := by
  dsimp only [t196173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205966_ok,t205967_ok]
  decide +kernel
def t196172 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196172_ok : checkTreeNode 12 85 14 [1,4,12,11,7,0,6,3,0,8,2] [13] [] t196172 = true := by
  decide +kernel
def t196171 : CertTree := (.conflictDup 5 8 8 10)
theorem t196171_ok : checkTreeNode 12 85 14 [1,4,11,0,7,12,6,3,13,8,2] [] [] t196171 = true := by
  decide +kernel
def t196170 : CertTree := (.conflictDup 1 4 4 8)
theorem t196170_ok : checkTreeNode 12 85 14 [1,4,11,13,7,12,6,3,0,8,2] [] [] t196170 = true := by
  decide +kernel
def t196169 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196169_ok : checkTreeNode 12 85 14 [1,4,11,0,7,12,6,3,0,8,2] [13] [] t196169 = true := by
  decide +kernel
def t196168 : CertTree := (.conflictDup 2 4 8 11)
theorem t196168_ok : checkTreeNode 12 85 14 [1,4,11,12,7,0,6,3,13,8,2] [] [] t196168 = true := by
  decide +kernel
def t196167 : CertTree := (.conflictDup 3 5 5 7)
theorem t196167_ok : checkTreeNode 12 85 14 [1,4,11,12,7,13,6,3,0,8,2] [] [] t196167 = true := by
  decide +kernel
def t196166 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196166_ok : checkTreeNode 12 85 14 [1,4,11,12,7,0,6,3,0,8,2] [13] [] t196166 = true := by
  decide +kernel
def t196165 : CertTree := (.conflictDup 4 6 8 11)
theorem t196165_ok : checkTreeNode 12 85 14 [1,4,0,7,12,11,6,3,13,8,2] [] [] t196165 = true := by
  decide +kernel
def t196164 : CertTree := (.conflictDup 2 4 5 8)
theorem t196164_ok : checkTreeNode 12 85 14 [1,4,13,7,12,11,6,3,0,8,2] [] [] t196164 = true := by
  decide +kernel
def t196163 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196163_ok : checkTreeNode 12 85 14 [1,4,0,7,12,11,6,3,0,8,2] [13] [] t196163 = true := by
  decide +kernel
def t196162 : CertTree := (.conflictDup 5 8 8 11)
theorem t196162_ok : checkTreeNode 12 85 14 [1,4,0,7,11,13,6,3,12,8,2] [] [] t196162 = true := by
  decide +kernel
def t196161 : CertTree := (.conflictDup 2 4 8 10)
theorem t196161_ok : checkTreeNode 12 85 14 [1,4,13,7,11,0,6,3,12,8,2] [] [] t196161 = true := by
  decide +kernel
def t196160 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196160_ok : checkTreeNode 12 85 14 [1,4,0,7,11,0,6,3,12,8,2] [13] [] t196160 = true := by
  decide +kernel
def t196159 : CertTree := (.conflictDup 1 4 8 11)
theorem t196159_ok : checkTreeNode 12 85 14 [1,4,12,7,11,0,6,3,13,8,2] [] [] t196159 = true := by
  decide +kernel
def t196158 : CertTree := (.conflictDup 2 4 5 7)
theorem t196158_ok : checkTreeNode 12 85 14 [1,4,12,7,11,13,6,3,0,8,2] [] [] t196158 = true := by
  decide +kernel
def t196157 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196157_ok : checkTreeNode 12 85 14 [1,4,12,7,11,0,6,3,0,8,2] [13] [] t196157 = true := by
  decide +kernel
def t196156 : CertTree := (.conflictDup 0 4 8 11)
theorem t196156_ok : checkTreeNode 12 85 14 [1,4,11,7,12,0,6,3,13,8,2] [] [] t196156 = true := by
  decide +kernel
def t196155 : CertTree := (.conflictDup 1 4 5 8)
theorem t196155_ok : checkTreeNode 12 85 14 [1,4,11,7,12,13,6,3,0,8,2] [] [] t196155 = true := by
  decide +kernel
def t196154 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196154_ok : checkTreeNode 12 85 14 [1,4,11,7,12,0,6,3,0,8,2] [13] [] t196154 = true := by
  decide +kernel
def t196153 : CertTree := (.conflictDup 0 4 8 10)
theorem t196153_ok : checkTreeNode 12 85 14 [1,4,11,7,0,8,6,3,13,10,2] [] [] t196153 = true := by
  decide +kernel
def t196152 : CertTree := (.dual 2 [(1,p 0x264a50)] [])
theorem t196152_ok : checkTreeNode 12 85 14 [1,4,11,7,13,8,6,3,0,10,2] [] [] t196152 = true := by
  decide +kernel
def t196151 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196151_ok : checkTreeNode 12 85 14 [1,4,11,7,0,8,6,3,0,10,2] [13] [] t196151 = true := by
  decide +kernel
def t175913 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t175913_ok : checkTreeNode 12 85 13 [1,4,0,0,11,7,6,3,12,8,2] [] [] t175913 = true := by
  decide +kernel
def t175912 : CertTree := (.advance 5 7 t196182)
theorem t175912_ok : checkTreeNode 12 85 13 [1,4,0,12,11,7,6,3,0,8,2] [] [] t175912 = true := by
  dsimp only [t175912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196182_ok]
  decide +kernel
def t175911 : CertTree := (.conflictDup 1 3 5 8)
theorem t175911_ok : checkTreeNode 12 85 13 [1,4,12,0,11,7,6,3,0,8,2] [] [] t175911 = true := by
  decide +kernel
def t175910 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175910_ok : checkTreeNode 12 85 13 [1,4,0,0,11,7,6,3,0,8,2] [12] [] t175910 = true := by
  decide +kernel
def t175909 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175909_ok : checkTreeNode 12 85 13 [1,4,0,11,0,7,6,3,12,8,2] [] [] t175909 = true := by
  decide +kernel
def t175908 : CertTree := (.advance 5 7 t196181)
theorem t175908_ok : checkTreeNode 12 85 13 [1,4,0,11,12,7,6,3,0,8,2] [] [] t175908 = true := by
  dsimp only [t175908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196181_ok]
  decide +kernel
def t175907 : CertTree := (.conflictDup 1 3 5 8)
theorem t175907_ok : checkTreeNode 12 85 13 [1,4,12,11,0,7,6,3,0,8,2] [] [] t175907 = true := by
  decide +kernel
def t175906 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175906_ok : checkTreeNode 12 85 13 [1,4,0,11,0,7,6,3,0,8,2] [12] [] t175906 = true := by
  decide +kernel
def t175905 : CertTree := (.conflictDup 5 8 8 10)
theorem t175905_ok : checkTreeNode 12 85 13 [1,4,0,0,7,11,6,3,12,8,2] [] [] t175905 = true := by
  decide +kernel
def t175904 : CertTree := (.branch false t196178 [(2,t196179),(8,t196180)])
theorem t175904_ok : checkTreeNode 12 85 13 [1,4,0,12,7,11,6,3,0,8,2] [] [] t175904 = true := by
  dsimp only [t175904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196178_ok,t196179_ok,t196180_ok]
  decide +kernel
def t175903 : CertTree := (.conflictDup 0 3 5 7)
theorem t175903_ok : checkTreeNode 12 85 13 [1,4,12,0,7,11,6,3,0,8,2] [] [] t175903 = true := by
  decide +kernel
def t175902 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175902_ok : checkTreeNode 12 85 13 [1,4,0,0,7,11,6,3,0,8,2] [12] [] t175902 = true := by
  decide +kernel
def t175901 : CertTree := (.branch false t196175 [(2,t196176),(5,t196177)])
theorem t175901_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,6,3,12,8,2] [] [] t175901 = true := by
  dsimp only [t175901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196175_ok,t196176_ok,t196177_ok]
  decide +kernel
def t175900 : CertTree := (.conflictDup 3 5 5 7)
theorem t175900_ok : checkTreeNode 12 85 13 [1,4,0,11,7,12,6,3,0,8,2] [] [] t175900 = true := by
  decide +kernel
def t175899 : CertTree := (.branch false t196172 [(5,t196173),(8,t196174)])
theorem t175899_ok : checkTreeNode 12 85 13 [1,4,12,11,7,0,6,3,0,8,2] [] [] t175899 = true := by
  dsimp only [t175899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196172_ok,t196173_ok,t196174_ok]
  decide +kernel
def t175898 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175898_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,6,3,0,8,2] [12] [] t175898 = true := by
  decide +kernel
def t175897 : CertTree := (.conflictDup 1 3 7 9)
theorem t175897_ok : checkTreeNode 12 85 13 [1,4,11,0,7,0,6,3,12,8,2] [] [] t175897 = true := by
  decide +kernel
def t175896 : CertTree := (.branch false t196169 [(3,t196170),(8,t196171)])
theorem t175896_ok : checkTreeNode 12 85 13 [1,4,11,0,7,12,6,3,0,8,2] [] [] t175896 = true := by
  dsimp only [t175896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196169_ok,t196170_ok,t196171_ok]
  decide +kernel
def t175895 : CertTree := (.branch false t196166 [(5,t196167),(8,t196168)])
theorem t175895_ok : checkTreeNode 12 85 13 [1,4,11,12,7,0,6,3,0,8,2] [] [] t175895 = true := by
  dsimp only [t175895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196166_ok,t196167_ok,t196168_ok]
  decide +kernel
def t175894 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175894_ok : checkTreeNode 12 85 13 [1,4,11,0,7,0,6,3,0,8,2] [12] [] t175894 = true := by
  decide +kernel
def t175893 : CertTree := (.conflictDup 5 8 8 10)
theorem t175893_ok : checkTreeNode 12 85 13 [1,4,0,7,0,11,6,3,12,8,2] [] [] t175893 = true := by
  decide +kernel
def t175892 : CertTree := (.branch false t196163 [(2,t196164),(8,t196165)])
theorem t175892_ok : checkTreeNode 12 85 13 [1,4,0,7,12,11,6,3,0,8,2] [] [] t175892 = true := by
  dsimp only [t175892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196163_ok,t196164_ok,t196165_ok]
  decide +kernel
def t175891 : CertTree := (.conflictDup 0 3 5 7)
theorem t175891_ok : checkTreeNode 12 85 13 [1,4,12,7,0,11,6,3,0,8,2] [] [] t175891 = true := by
  decide +kernel
def t175890 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175890_ok : checkTreeNode 12 85 13 [1,4,0,7,0,11,6,3,0,8,2] [12] [] t175890 = true := by
  decide +kernel
def t175889 : CertTree := (.branch false t196160 [(2,t196161),(5,t196162)])
theorem t175889_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,6,3,12,8,2] [] [] t175889 = true := by
  dsimp only [t175889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196160_ok,t196161_ok,t196162_ok]
  decide +kernel
def t175888 : CertTree := (.conflictDup 3 5 5 7)
theorem t175888_ok : checkTreeNode 12 85 13 [1,4,0,7,11,12,6,3,0,8,2] [] [] t175888 = true := by
  decide +kernel
def t175887 : CertTree := (.branch false t196157 [(5,t196158),(8,t196159)])
theorem t175887_ok : checkTreeNode 12 85 13 [1,4,12,7,11,0,6,3,0,8,2] [] [] t175887 = true := by
  dsimp only [t175887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196157_ok,t196158_ok,t196159_ok]
  decide +kernel
def t175886 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175886_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,6,3,0,8,2] [12] [] t175886 = true := by
  decide +kernel
def t175885 : CertTree := (.conflictDup 1 4 8 11)
theorem t175885_ok : checkTreeNode 12 85 13 [1,4,11,7,0,0,6,3,12,8,2] [] [] t175885 = true := by
  decide +kernel
def t175884 : CertTree := (.conflictDup 2 4 5 7)
theorem t175884_ok : checkTreeNode 12 85 13 [1,4,11,7,0,12,6,3,0,8,2] [] [] t175884 = true := by
  decide +kernel
def t175883 : CertTree := (.branch false t196154 [(5,t196155),(8,t196156)])
theorem t175883_ok : checkTreeNode 12 85 13 [1,4,11,7,12,0,6,3,0,8,2] [] [] t175883 = true := by
  dsimp only [t175883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196154_ok,t196155_ok,t196156_ok]
  decide +kernel
def t175882 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175882_ok : checkTreeNode 12 85 13 [1,4,11,7,0,0,6,3,0,8,2] [12] [] t175882 = true := by
  decide +kernel
def t175881 : CertTree := (.branch false t196151 [(4,t196152),(8,t196153)])
theorem t175881_ok : checkTreeNode 12 85 13 [1,4,11,7,0,8,6,3,0,10,2] [] [] t175881 = true := by
  dsimp only [t175881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196151_ok,t196152_ok,t196153_ok]
  decide +kernel
def t142289 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t142289_ok : checkTreeNode 12 85 12 [1,4,0,0,0,7,6,3,11,8,2] [] [] t142289 = true := by
  decide +kernel
def t142288 : CertTree := (.branch false t175910 [(2,t175911),(3,t175912),(8,t175913)])
theorem t142288_ok : checkTreeNode 12 85 12 [1,4,0,0,11,7,6,3,0,8,2] [] [] t142288 = true := by
  dsimp only [t142288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175910_ok,t175911_ok,t175912_ok,t175913_ok]
  decide +kernel
def t142287 : CertTree := (.branch false t175906 [(2,t175907),(4,t175908),(8,t175909)])
theorem t142287_ok : checkTreeNode 12 85 12 [1,4,0,11,0,7,6,3,0,8,2] [] [] t142287 = true := by
  dsimp only [t142287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175906_ok,t175907_ok,t175908_ok,t175909_ok]
  decide +kernel
def t142286 : CertTree := (.conflictDup 0 3 5 8)
theorem t142286_ok : checkTreeNode 12 85 12 [1,4,11,0,0,7,6,3,0,8,2] [] [] t142286 = true := by
  decide +kernel
def t142285 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t142285_ok : checkTreeNode 12 85 12 [1,4,0,0,0,7,6,3,0,8,2] [11] [] t142285 = true := by
  decide +kernel
def t142284 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t142284_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,6,3,11,10,2] [] [] t142284 = true := by
  decide +kernel
def t142283 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t142283_ok : checkTreeNode 12 85 12 [1,4,0,8,11,7,6,3,0,10,2] [] [] t142283 = true := by
  decide +kernel
def t142282 : CertTree := (.conflictDup 0 3 5 8)
theorem t142282_ok : checkTreeNode 12 85 12 [1,4,11,8,0,7,6,3,0,10,2] [] [] t142282 = true := by
  decide +kernel
def t142281 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142281_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,6,3,0,10,2] [11] [] t142281 = true := by
  decide +kernel
def t142280 : CertTree := (.dual 10003 [(714,p 0x990628d2c418820c2),(715,p 0x88e628d2c418820c2)] [])
theorem t142280_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,6,3,11,8,2] [] [] t142280 = true := by
  decide +kernel
def t142279 : CertTree := (.branch false t175902 [(2,t175903),(3,t175904),(8,t175905)])
theorem t142279_ok : checkTreeNode 12 85 12 [1,4,0,0,7,11,6,3,0,8,2] [] [] t142279 = true := by
  dsimp only [t142279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175902_ok,t175903_ok,t175904_ok,t175905_ok]
  decide +kernel
def t142278 : CertTree := (.branch false t175898 [(2,t175899),(5,t175900),(8,t175901)])
theorem t142278_ok : checkTreeNode 12 85 12 [1,4,0,11,7,0,6,3,0,8,2] [] [] t142278 = true := by
  dsimp only [t142278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175898_ok,t175899_ok,t175900_ok,t175901_ok]
  decide +kernel
def t142277 : CertTree := (.branch false t175894 [(3,t175895),(5,t175896),(8,t175897)])
theorem t142277_ok : checkTreeNode 12 85 12 [1,4,11,0,7,0,6,3,0,8,2] [] [] t142277 = true := by
  dsimp only [t142277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175894_ok,t175895_ok,t175896_ok,t175897_ok]
  decide +kernel
def t142276 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t142276_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,6,3,0,8,2] [11] [] t142276 = true := by
  decide +kernel
def t142275 : CertTree := (.conflictDup 4 7 8 10)
theorem t142275_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,6,3,11,10,2] [] [] t142275 = true := by
  decide +kernel
def t142274 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t142274_ok : checkTreeNode 12 85 12 [1,4,0,11,7,8,6,3,0,10,2] [] [] t142274 = true := by
  decide +kernel
def t142273 : CertTree := (.conflictDup 1 3 4 6)
theorem t142273_ok : checkTreeNode 12 85 12 [1,4,11,0,7,8,6,3,0,10,2] [] [] t142273 = true := by
  decide +kernel
def t142272 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142272_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,6,3,0,10,2] [11] [] t142272 = true := by
  decide +kernel
def t142271 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t142271_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,6,3,11,8,2] [] [] t142271 = true := by
  decide +kernel
def t142270 : CertTree := (.branch false t175890 [(2,t175891),(4,t175892),(8,t175893)])
theorem t142270_ok : checkTreeNode 12 85 12 [1,4,0,7,0,11,6,3,0,8,2] [] [] t142270 = true := by
  dsimp only [t142270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175890_ok,t175891_ok,t175892_ok,t175893_ok]
  decide +kernel
def t142269 : CertTree := (.branch false t175886 [(2,t175887),(5,t175888),(8,t175889)])
theorem t142269_ok : checkTreeNode 12 85 12 [1,4,0,7,11,0,6,3,0,8,2] [] [] t142269 = true := by
  dsimp only [t142269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175886_ok,t175887_ok,t175888_ok,t175889_ok]
  decide +kernel
def t142268 : CertTree := (.branch false t175882 [(4,t175883),(5,t175884),(8,t175885)])
theorem t142268_ok : checkTreeNode 12 85 12 [1,4,11,7,0,0,6,3,0,8,2] [] [] t142268 = true := by
  dsimp only [t142268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175882_ok,t175883_ok,t175884_ok,t175885_ok]
  decide +kernel
def t142267 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t142267_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,6,3,0,8,2] [11] [] t142267 = true := by
  decide +kernel
def t142266 : CertTree := (.conflictDup 5 7 7 9)
theorem t142266_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,6,3,11,10,2] [] [] t142266 = true := by
  decide +kernel
def t142265 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t142265_ok : checkTreeNode 12 85 12 [1,4,0,7,11,8,6,3,0,10,2] [] [] t142265 = true := by
  decide +kernel
def t142264 : CertTree := (.advance 9 11 t175881)
theorem t142264_ok : checkTreeNode 12 85 12 [1,4,11,7,0,8,6,3,0,10,2] [] [] t142264 = true := by
  dsimp only [t142264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175881_ok]
  decide +kernel
def t142263 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142263_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,6,3,0,10,2] [11] [] t142263 = true := by
  decide +kernel
def t103292 : CertTree := (.branch false t142285 [(2,t142286),(3,t142287),(4,t142288),(8,t142289)])
theorem t103292_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,6,3,0,8,2] [] [] t103292 = true := by
  dsimp only [t103292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142285_ok,t142286_ok,t142287_ok,t142288_ok,t142289_ok]
  decide +kernel
def t103291 : CertTree := (.branch false t142281 [(2,t142282),(4,t142283),(8,t142284)])
theorem t103291_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,6,3,0,10,2] [] [] t103291 = true := by
  dsimp only [t103291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142281_ok,t142282_ok,t142283_ok,t142284_ok]
  decide +kernel
def t103290 : CertTree := (.conflictDup 5 7 7 9)
theorem t103290_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,6,3,10,0,2] [] [] t103290 = true := by
  decide +kernel
def t103289 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t103289_ok : checkTreeNode 12 85 11 [1,4,0,8,10,7,6,3,0,0,2] [] [] t103289 = true := by
  decide +kernel
def t103288 : CertTree := (.dual 2 [(1,p 0x174c94a0314a)] [])
theorem t103288_ok : checkTreeNode 12 85 11 [1,4,10,8,0,7,6,3,0,0,2] [] [] t103288 = true := by
  decide +kernel
def t103287 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t103287_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,6,3,0,0,2] [10] [] t103287 = true := by
  decide +kernel
def t103286 : CertTree := (.branch false t142276 [(2,t142277),(3,t142278),(5,t142279),(8,t142280)])
theorem t103286_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,6,3,0,8,2] [] [] t103286 = true := by
  dsimp only [t103286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142276_ok,t142277_ok,t142278_ok,t142279_ok,t142280_ok]
  decide +kernel
def t103285 : CertTree := (.branch false t142272 [(2,t142273),(3,t142274),(8,t142275)])
theorem t103285_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,6,3,0,10,2] [] [] t103285 = true := by
  dsimp only [t103285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142272_ok,t142273_ok,t142274_ok,t142275_ok]
  decide +kernel
def t103284 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t103284_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,6,3,10,0,2] [] [] t103284 = true := by
  decide +kernel
def t103283 : CertTree := (.conflictDup 3 5 5 8)
theorem t103283_ok : checkTreeNode 12 85 11 [1,4,0,10,7,8,6,3,0,0,2] [] [] t103283 = true := by
  decide +kernel
def t103282 : CertTree := (.conflictDup 1 3 5 7)
theorem t103282_ok : checkTreeNode 12 85 11 [1,4,10,0,7,8,6,3,0,0,2] [] [] t103282 = true := by
  decide +kernel
def t103281 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t103281_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,6,3,0,0,2] [10] [] t103281 = true := by
  decide +kernel
def t103280 : CertTree := (.conflictDup 1 3 9 11)
theorem t103280_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,6,3,0,10,2] [] [] t103280 = true := by
  decide +kernel
def t103279 : CertTree := (.conflictDup 0 3 7 9)
theorem t103279_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,6,3,10,0,2] [] [] t103279 = true := by
  decide +kernel
def t103278 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t103278_ok : checkTreeNode 12 85 11 [1,4,8,0,7,10,6,3,0,0,2] [] [] t103278 = true := by
  decide +kernel
def t103277 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t103277_ok : checkTreeNode 12 85 11 [1,4,8,10,7,0,6,3,0,0,2] [] [] t103277 = true := by
  decide +kernel
def t103276 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t103276_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,6,3,0,0,2] [10] [] t103276 = true := by
  decide +kernel
def t103275 : CertTree := (.branch false t142267 [(2,t142268),(4,t142269),(5,t142270),(8,t142271)])
theorem t103275_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,6,3,0,8,2] [] [] t103275 = true := by
  dsimp only [t103275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142267_ok,t142268_ok,t142269_ok,t142270_ok,t142271_ok]
  decide +kernel
def t103274 : CertTree := (.branch false t142263 [(2,t142264),(4,t142265),(8,t142266)])
theorem t103274_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,6,3,0,10,2] [] [] t103274 = true := by
  dsimp only [t103274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142263_ok,t142264_ok,t142265_ok,t142266_ok]
  decide +kernel
def t103273 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t103273_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,6,3,10,0,2] [] [] t103273 = true := by
  decide +kernel
def t103272 : CertTree := (.conflictDup 3 5 5 8)
theorem t103272_ok : checkTreeNode 12 85 11 [1,4,0,7,10,8,6,3,0,0,2] [] [] t103272 = true := by
  decide +kernel
def t103271 : CertTree := (.conflictDup 2 4 5 8)
theorem t103271_ok : checkTreeNode 12 85 11 [1,4,10,7,0,8,6,3,0,0,2] [] [] t103271 = true := by
  decide +kernel
def t103270 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t103270_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,6,3,0,0,2] [10] [] t103270 = true := by
  decide +kernel
def t103269 : CertTree := (.conflictDup 0 3 9 11)
theorem t103269_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,6,3,0,10,2] [] [] t103269 = true := by
  decide +kernel
def t103268 : CertTree := (.dual 10000 [(1111,p 0xb96a48b5205a8e4c831468a41852082902),(556,p 0xb528398c)] [])
theorem t103268_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,6,3,10,0,2] [] [] t103268 = true := by
  decide +kernel
def t103267 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t103267_ok : checkTreeNode 12 85 11 [1,4,7,0,8,10,6,3,0,0,2] [] [] t103267 = true := by
  decide +kernel
def t103266 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t103266_ok : checkTreeNode 12 85 11 [1,4,7,10,8,0,6,3,0,0,2] [] [] t103266 = true := by
  decide +kernel
def t103265 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t103265_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,6,3,0,0,2] [10] [] t103265 = true := by
  decide +kernel
def t65356 : CertTree := (.advance 9 11 t103292)
theorem t65356_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,6,3,0,8,2] [] [] t65356 = true := by
  dsimp only [t65356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103292_ok]
  decide +kernel
def t65355 : CertTree := (.branch false t103287 [(2,t103288),(4,t103289),(8,t103290),(9,t103291)])
theorem t65355_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,6,3,0,0,2] [] [] t65355 = true := by
  dsimp only [t65355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103287_ok,t103288_ok,t103289_ok,t103290_ok,t103291_ok]
  decide +kernel
def t65354 : CertTree := (.advance 9 11 t103286)
theorem t65354_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,6,3,0,8,2] [] [] t65354 = true := by
  dsimp only [t65354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103286_ok]
  decide +kernel
def t65353 : CertTree := (.branch false t103281 [(2,t103282),(3,t103283),(8,t103284),(9,t103285)])
theorem t65353_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,6,3,0,0,2] [] [] t65353 = true := by
  dsimp only [t65353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103281_ok,t103282_ok,t103283_ok,t103284_ok,t103285_ok]
  decide +kernel
def t65352 : CertTree := (.branch false t103276 [(3,t103277),(5,t103278),(8,t103279),(9,t103280)])
theorem t65352_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,6,3,0,0,2] [] [] t65352 = true := by
  dsimp only [t65352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103276_ok,t103277_ok,t103278_ok,t103279_ok,t103280_ok]
  decide +kernel
def t65351 : CertTree := (.advance 9 11 t103275)
theorem t65351_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,6,3,0,8,2] [] [] t65351 = true := by
  dsimp only [t65351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103275_ok]
  decide +kernel
def t65350 : CertTree := (.branch false t103270 [(2,t103271),(4,t103272),(8,t103273),(9,t103274)])
theorem t65350_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,6,3,0,0,2] [] [] t65350 = true := by
  dsimp only [t65350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103270_ok,t103271_ok,t103272_ok,t103273_ok,t103274_ok]
  decide +kernel
def t65349 : CertTree := (.branch false t103265 [(3,t103266),(5,t103267),(8,t103268),(9,t103269)])
theorem t65349_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,6,3,0,0,2] [] [] t65349 = true := by
  dsimp only [t65349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103265_ok,t103266_ok,t103267_ok,t103268_ok,t103269_ok]
  decide +kernel
def t35027 : CertTree := (.advance 6 8 t65356)
theorem t35027_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,3,0,8,2] [] [] t35027 = true := by
  dsimp only [t35027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65356_ok]
  decide +kernel
def t35026 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t35026_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,3,8,0,2] [] [] t35026 = true := by
  decide +kernel
def t35025 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t35025_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,6,3,0,0,2] [] [] t35025 = true := by
  decide +kernel
def t35024 : CertTree := (.advance 6 8 t65355)
theorem t35024_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,6,3,0,0,2] [] [] t35024 = true := by
  dsimp only [t35024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65355_ok]
  decide +kernel
def t35023 : CertTree := (.conflictDup 0 3 5 7)
theorem t35023_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,6,3,0,0,2] [] [] t35023 = true := by
  decide +kernel
def t35022 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t35022_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,3,0,0,2] [8] [] t35022 = true := by
  decide +kernel
def t35021 : CertTree := (.advance 6 8 t65354)
theorem t35021_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,3,0,8,2] [] [] t35021 = true := by
  dsimp only [t35021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65354_ok]
  decide +kernel
def t35020 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35020_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,3,8,0,2] [] [] t35020 = true := by
  decide +kernel
def t35019 : CertTree := (.advance 6 8 t65353)
theorem t35019_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,6,3,0,0,2] [] [] t35019 = true := by
  dsimp only [t35019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65353_ok]
  decide +kernel
def t35018 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t35018_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,6,3,0,0,2] [] [] t35018 = true := by
  decide +kernel
def t35017 : CertTree := (.advance 6 8 t65352)
theorem t35017_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,6,3,0,0,2] [] [] t35017 = true := by
  dsimp only [t35017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65352_ok]
  decide +kernel
def t35016 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t35016_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,3,0,0,2] [8] [] t35016 = true := by
  decide +kernel
def t35015 : CertTree := (.advance 6 8 t65351)
theorem t35015_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,3,0,8,2] [] [] t35015 = true := by
  dsimp only [t35015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65351_ok]
  decide +kernel
def t35014 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35014_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,3,8,0,2] [] [] t35014 = true := by
  decide +kernel
def t35013 : CertTree := (.advance 6 8 t65350)
theorem t35013_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,6,3,0,0,2] [] [] t35013 = true := by
  dsimp only [t35013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65350_ok]
  decide +kernel
def t35012 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t35012_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,6,3,0,0,2] [] [] t35012 = true := by
  decide +kernel
def t35011 : CertTree := (.dual 2 [(1,p 0x174c94a07962948)] [])
theorem t35011_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,6,3,0,0,2] [] [] t35011 = true := by
  decide +kernel
def t35010 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t35010_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,3,0,0,2] [8] [] t35010 = true := by
  decide +kernel
def t35009 : CertTree := (.dual 10002 [(667,p 0xb96940b49c89e58a41842082102),(333,p 0xb96940a49c89e2108),(667,p 0x4c94a06962108),(4333,p 0x6962108),(667,p 0x162108)] [])
theorem t35009_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,3,0,8,2] [] [] t35009 = true := by
  decide +kernel
def t35008 : CertTree := (.conflictDup 1 3 7 9)
theorem t35008_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,3,8,0,2] [] [] t35008 = true := by
  decide +kernel
def t35007 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t35007_ok : checkTreeNode 12 85 9 [1,4,7,0,0,8,6,3,0,0,2] [] [] t35007 = true := by
  decide +kernel
def t35006 : CertTree := (.advance 6 8 t65349)
theorem t35006_ok : checkTreeNode 12 85 9 [1,4,7,0,8,0,6,3,0,0,2] [] [] t35006 = true := by
  dsimp only [t35006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65349_ok]
  decide +kernel
def t35005 : CertTree := (.dual 2 [(1,p 0x174c94a07962948)] [])
theorem t35005_ok : checkTreeNode 12 85 9 [1,4,7,8,0,0,6,3,0,0,2] [] [] t35005 = true := by
  decide +kernel
def t35004 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a278c41852082902),(1,p 0x2eb96940949c89e68a41842082102),(2,p 0x175cb4a089e68841842082102),(3,p 0x5cb4a479a2908),(1,p 0xb5286962108)] [])
theorem t35004_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,3,0,0,2] [8] [] t35004 = true := by
  decide +kernel
def t17690 : CertTree := (.conflictDup 6 8 9 11)
theorem t17690_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,3,0,7,2] [] [] t17690 = true := by
  decide +kernel
def t17689 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t17689_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,3,7,0,2] [] [] t17689 = true := by
  decide +kernel
def t17688 : CertTree := (.branch false t35022 [(2,t35023),(3,t35024),(4,t35025),(8,t35026),(9,t35027)])
theorem t17688_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,6,3,0,0,2] [] [] t17688 = true := by
  dsimp only [t17688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35022_ok,t35023_ok,t35024_ok,t35025_ok,t35026_ok,t35027_ok]
  decide +kernel
def t17687 : CertTree := (.branch false t35016 [(2,t35017),(3,t35018),(5,t35019),(8,t35020),(9,t35021)])
theorem t17687_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,6,3,0,0,2] [] [] t17687 = true := by
  dsimp only [t17687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35016_ok,t35017_ok,t35018_ok,t35019_ok,t35020_ok,t35021_ok]
  decide +kernel
def t17686 : CertTree := (.branch false t35010 [(2,t35011),(4,t35012),(5,t35013),(8,t35014),(9,t35015)])
theorem t17686_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,6,3,0,0,2] [] [] t17686 = true := by
  dsimp only [t17686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35010_ok,t35011_ok,t35012_ok,t35013_ok,t35014_ok,t35015_ok]
  decide +kernel
def t17685 : CertTree := (.branch false t35004 [(3,t35005),(4,t35006),(5,t35007),(8,t35008),(9,t35009)])
theorem t17685_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,6,3,0,0,2] [] [] t17685 = true := by
  dsimp only [t17685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35004_ok,t35005_ok,t35006_ok,t35007_ok,t35008_ok,t35009_ok]
  decide +kernel
def t17684 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t17684_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,3,0,0,2] [7] [] t17684 = true := by
  decide +kernel
def t8242 : CertTree := (.branch false t17684 [(2,t17685),(3,t17686),(4,t17687),(5,t17688),(8,t17689),(9,t17690)])
theorem t8242_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,6,3,0,0,2] [] [] t8242 = true := by
  dsimp only [t8242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17684_ok,t17685_ok,t17686_ok,t17687_ok,t17688_ok,t17689_ok,t17690_ok]
  decide +kernel
end Pure12L85
