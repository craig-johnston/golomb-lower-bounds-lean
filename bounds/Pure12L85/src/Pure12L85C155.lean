import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208314 : CertTree := (.conflictDup 4 6 8 11)
theorem t208314_ok : checkTreeNode 12 85 16 [1,9,2,0,6,15,5,8,14,4,3] [] [] t208314 = true := by
  decide +kernel
def t208313 : CertTree := (.conflictDup 3 5 8 11)
theorem t208313_ok : checkTreeNode 12 85 16 [1,9,2,15,6,0,5,8,14,4,3] [] [] t208313 = true := by
  decide +kernel
def t208312 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208312_ok : checkTreeNode 12 85 16 [1,9,2,0,6,0,5,8,14,4,3] [15] [] t208312 = true := by
  decide +kernel
def t208311 : CertTree := (.conflictDup 5 7 8 10)
theorem t208311_ok : checkTreeNode 12 85 16 [1,9,2,0,6,14,5,8,15,4,3] [] [] t208311 = true := by
  decide +kernel
def t208310 : CertTree := (.conflictDup 0 4 5 8)
theorem t208310_ok : checkTreeNode 12 85 16 [1,9,2,15,6,14,5,8,0,4,3] [] [] t208310 = true := by
  decide +kernel
def t208309 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208309_ok : checkTreeNode 12 85 16 [1,9,2,0,6,14,5,8,0,4,3] [15] [] t208309 = true := by
  decide +kernel
def t208308 : CertTree := (.conflictDup 2 5 8 11)
theorem t208308_ok : checkTreeNode 12 85 16 [1,9,2,14,6,0,5,8,15,4,3] [] [] t208308 = true := by
  decide +kernel
def t208307 : CertTree := (.conflictDup 3 5 5 7)
theorem t208307_ok : checkTreeNode 12 85 16 [1,9,2,14,6,15,5,8,0,4,3] [] [] t208307 = true := by
  decide +kernel
def t208306 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t208306_ok : checkTreeNode 12 85 16 [1,9,2,14,6,0,5,8,0,4,3] [15] [] t208306 = true := by
  decide +kernel
def t201949 : CertTree := (.branch false t208312 [(3,t208313),(5,t208314)])
theorem t201949_ok : checkTreeNode 12 85 15 [1,9,2,0,6,0,5,8,14,4,3] [] [] t201949 = true := by
  dsimp only [t201949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208312_ok,t208313_ok,t208314_ok]
  decide +kernel
def t201948 : CertTree := (.branch false t208309 [(3,t208310),(8,t208311)])
theorem t201948_ok : checkTreeNode 12 85 15 [1,9,2,0,6,14,5,8,0,4,3] [] [] t201948 = true := by
  dsimp only [t201948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208309_ok,t208310_ok,t208311_ok]
  decide +kernel
def t201947 : CertTree := (.branch false t208306 [(5,t208307),(8,t208308)])
theorem t201947_ok : checkTreeNode 12 85 15 [1,9,2,14,6,0,5,8,0,4,3] [] [] t201947 = true := by
  dsimp only [t201947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208306_ok,t208307_ok,t208308_ok]
  decide +kernel
def t201946 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t201946_ok : checkTreeNode 12 85 15 [1,9,2,0,6,0,5,8,0,4,3] [14] [] t201946 = true := by
  decide +kernel
def t201945 : CertTree := (.conflictDup 5 7 8 11)
theorem t201945_ok : checkTreeNode 12 85 15 [1,8,2,0,6,14,5,13,12,4,3] [] [] t201945 = true := by
  decide +kernel
def t201944 : CertTree := (.conflictDup 2 4 8 10)
theorem t201944_ok : checkTreeNode 12 85 15 [1,8,2,14,6,0,5,13,12,4,3] [] [] t201944 = true := by
  decide +kernel
def t201943 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201943_ok : checkTreeNode 12 85 15 [1,8,2,0,6,0,5,13,12,4,3] [14] [] t201943 = true := by
  decide +kernel
def t201942 : CertTree := (.conflictDup 5 7 8 10)
theorem t201942_ok : checkTreeNode 12 85 15 [1,8,2,0,6,13,5,12,14,4,3] [] [] t201942 = true := by
  decide +kernel
def t201941 : CertTree := (.conflictDup 1 5 5 8)
theorem t201941_ok : checkTreeNode 12 85 15 [1,8,2,14,6,13,5,12,0,4,3] [] [] t201941 = true := by
  decide +kernel
def t201940 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201940_ok : checkTreeNode 12 85 15 [1,8,2,0,6,13,5,12,0,4,3] [14] [] t201940 = true := by
  decide +kernel
def t187463 : CertTree := (.branch false t201946 [(3,t201947),(5,t201948),(8,t201949)])
theorem t187463_ok : checkTreeNode 12 85 14 [1,9,2,0,6,0,5,8,0,4,3] [] [] t187463 = true := by
  dsimp only [t187463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201946_ok,t201947_ok,t201948_ok,t201949_ok]
  decide +kernel
def t187462 : CertTree := (.branch false t201943 [(3,t201944),(5,t201945)])
theorem t187462_ok : checkTreeNode 12 85 14 [1,8,2,0,6,0,5,13,12,4,3] [] [] t187462 = true := by
  dsimp only [t187462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201943_ok,t201944_ok,t201945_ok]
  decide +kernel
def t187461 : CertTree := (.conflictDup 4 6 8 11)
theorem t187461_ok : checkTreeNode 12 85 14 [1,8,2,0,6,13,5,0,12,4,3] [] [] t187461 = true := by
  decide +kernel
def t187460 : CertTree := (.conflictDup 3 5 8 11)
theorem t187460_ok : checkTreeNode 12 85 14 [1,8,2,13,6,0,5,0,12,4,3] [] [] t187460 = true := by
  decide +kernel
def t187459 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t187459_ok : checkTreeNode 12 85 14 [1,8,2,0,6,0,5,0,12,4,3] [13] [] t187459 = true := by
  decide +kernel
def t187458 : CertTree := (.conflictDup 6 8 8 10)
theorem t187458_ok : checkTreeNode 12 85 14 [1,8,2,0,6,0,5,12,13,4,3] [] [] t187458 = true := by
  decide +kernel
def t187457 : CertTree := (.branch false t201940 [(3,t201941),(8,t201942)])
theorem t187457_ok : checkTreeNode 12 85 14 [1,8,2,0,6,13,5,12,0,4,3] [] [] t187457 = true := by
  dsimp only [t187457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201940_ok,t201941_ok,t201942_ok]
  decide +kernel
def t187456 : CertTree := (.dual 3 [(1,p 0x2d291e318a)] [])
theorem t187456_ok : checkTreeNode 12 85 14 [1,8,2,13,6,0,5,12,0,4,3] [] [] t187456 = true := by
  decide +kernel
def t187455 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187455_ok : checkTreeNode 12 85 14 [1,8,2,0,6,0,5,12,0,4,3] [13] [] t187455 = true := by
  decide +kernel
def t187454 : CertTree := (.conflictDup 5 7 8 10)
theorem t187454_ok : checkTreeNode 12 85 14 [1,8,2,0,6,12,5,0,13,4,3] [] [] t187454 = true := by
  decide +kernel
def t187453 : CertTree := (.conflictDup 4 6 6 8)
theorem t187453_ok : checkTreeNode 12 85 14 [1,8,2,0,6,12,5,13,0,4,3] [] [] t187453 = true := by
  decide +kernel
def t187452 : CertTree := (.conflictDup 1 4 4 7)
theorem t187452_ok : checkTreeNode 12 85 14 [1,8,2,13,6,12,5,0,0,4,3] [] [] t187452 = true := by
  decide +kernel
def t187451 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t187451_ok : checkTreeNode 12 85 14 [1,8,2,0,6,12,5,0,0,4,3] [13] [] t187451 = true := by
  decide +kernel
def t159866 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t159866_ok : checkTreeNode 12 85 13 [1,0,2,8,0,6,5,12,9,4,3] [] [] t159866 = true := by
  decide +kernel
def t159865 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t159865_ok : checkTreeNode 12 85 13 [1,0,2,8,12,6,5,0,9,4,3] [] [] t159865 = true := by
  decide +kernel
def t159864 : CertTree := (.conflictDup 0 2 8 10)
theorem t159864_ok : checkTreeNode 12 85 13 [1,12,2,8,0,6,5,0,9,4,3] [] [] t159864 = true := by
  decide +kernel
def t159863 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t159863_ok : checkTreeNode 12 85 13 [1,0,2,8,0,6,5,0,9,4,3] [12] [] t159863 = true := by
  decide +kernel
def t159862 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t159862_ok : checkTreeNode 12 85 13 [1,0,2,8,0,6,5,9,12,4,3] [] [] t159862 = true := by
  decide +kernel
def t159861 : CertTree := (.conflictDup 3 5 5 8)
theorem t159861_ok : checkTreeNode 12 85 13 [1,0,2,8,12,6,5,9,0,4,3] [] [] t159861 = true := by
  decide +kernel
def t159860 : CertTree := (.conflictDup 1 3 6 8)
theorem t159860_ok : checkTreeNode 12 85 13 [1,12,2,8,0,6,5,9,0,4,3] [] [] t159860 = true := by
  decide +kernel
def t159859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t159859_ok : checkTreeNode 12 85 13 [1,0,2,8,0,6,5,9,0,4,3] [12] [] t159859 = true := by
  decide +kernel
def t159858 : CertTree := (.advance 6 8 t187463)
theorem t159858_ok : checkTreeNode 12 85 13 [1,9,2,0,6,0,5,8,0,4,3] [] [] t159858 = true := by
  dsimp only [t159858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187463_ok]
  decide +kernel
def t159857 : CertTree := (.branch false t187459 [(3,t187460),(5,t187461),(7,t187462)])
theorem t159857_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,5,0,12,4,3] [] [] t159857 = true := by
  dsimp only [t159857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187459_ok,t187460_ok,t187461_ok,t187462_ok]
  decide +kernel
def t159856 : CertTree := (.branch false t187455 [(3,t187456),(5,t187457),(8,t187458)])
theorem t159856_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,5,12,0,4,3] [] [] t159856 = true := by
  dsimp only [t159856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187455_ok,t187456_ok,t187457_ok,t187458_ok]
  decide +kernel
def t159855 : CertTree := (.branch false t187451 [(3,t187452),(7,t187453),(8,t187454)])
theorem t159855_ok : checkTreeNode 12 85 13 [1,8,2,0,6,12,5,0,0,4,3] [] [] t159855 = true := by
  dsimp only [t159855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187451_ok,t187452_ok,t187453_ok,t187454_ok]
  decide +kernel
def t159854 : CertTree := (.dual 10000 [(64,p 0x175c941c88e62863103186),(1019,p 0xbae4a0e4473143188),(63,p 0xba64a0e4473143188),(128,p 0x5d3210722398a),(382,p 0x5d121071e318a),(446,p 0x1321081a318a),(382,p 0x8420318c)] [])
theorem t159854_ok : checkTreeNode 12 85 13 [1,8,2,12,6,0,5,0,0,4,3] [] [] t159854 = true := by
  decide +kernel
def t159853 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t159853_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,5,0,0,4,3] [12] [] t159853 = true := by
  decide +kernel
def t121185 : CertTree := (.conflictDup 4 6 7 9)
theorem t121185_ok : checkTreeNode 12 85 12 [1,0,2,0,8,9,5,11,6,4,3] [] [] t121185 = true := by
  decide +kernel
def t121184 : CertTree := (.conflictDup 2 4 8 11)
theorem t121184_ok : checkTreeNode 12 85 12 [1,0,2,11,8,9,5,0,6,4,3] [] [] t121184 = true := by
  decide +kernel
def t121183 : CertTree := (.conflictDup 1 3 8 11)
theorem t121183_ok : checkTreeNode 12 85 12 [1,11,2,0,8,9,5,0,6,4,3] [] [] t121183 = true := by
  decide +kernel
def t121182 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t121182_ok : checkTreeNode 12 85 12 [1,0,2,0,8,9,5,0,6,4,3] [11] [] t121182 = true := by
  decide +kernel
def t121181 : CertTree := (.branch false t159863 [(1,t159864),(4,t159865),(7,t159866)])
theorem t121181_ok : checkTreeNode 12 85 12 [1,0,2,8,0,6,5,0,9,4,3] [] [] t121181 = true := by
  dsimp only [t121181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159863_ok,t159864_ok,t159865_ok,t159866_ok]
  decide +kernel
def t121180 : CertTree := (.branch false t159859 [(1,t159860),(4,t159861),(8,t159862)])
theorem t121180_ok : checkTreeNode 12 85 12 [1,0,2,8,0,6,5,9,0,4,3] [] [] t121180 = true := by
  dsimp only [t121180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159859_ok,t159860_ok,t159861_ok,t159862_ok]
  decide +kernel
def t121179 : CertTree := (.advance 0 3 t159858)
theorem t121179_ok : checkTreeNode 12 85 12 [1,9,2,0,6,0,5,8,0,4,3] [] [] t121179 = true := by
  dsimp only [t121179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159858_ok]
  decide +kernel
def t121178 : CertTree := (.branch false t159853 [(3,t159854),(5,t159855),(7,t159856),(8,t159857)])
theorem t121178_ok : checkTreeNode 12 85 12 [1,8,2,0,6,0,5,0,0,4,3] [] [] t121178 = true := by
  dsimp only [t121178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159853_ok,t159854_ok,t159855_ok,t159856_ok,t159857_ok]
  decide +kernel
def t83987 : CertTree := (.branch false t121182 [(1,t121183),(3,t121184),(7,t121185)])
theorem t83987_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,5,0,6,4,3] [] [] t83987 = true := by
  dsimp only [t83987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121182_ok,t121183_ok,t121184_ok,t121185_ok]
  decide +kernel
def t83986 : CertTree := (.conflictDup 4 6 8 11)
theorem t83986_ok : checkTreeNode 12 85 11 [1,0,2,0,9,8,5,6,10,4,3] [] [] t83986 = true := by
  decide +kernel
def t83985 : CertTree := (.conflictDup 3 5 5 8)
theorem t83985_ok : checkTreeNode 12 85 11 [1,0,2,10,9,8,5,6,0,4,3] [] [] t83985 = true := by
  decide +kernel
def t83984 : CertTree := (.conflictDup 0 2 6 8)
theorem t83984_ok : checkTreeNode 12 85 11 [1,10,2,0,9,8,5,6,0,4,3] [] [] t83984 = true := by
  decide +kernel
def t83983 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83983_ok : checkTreeNode 12 85 11 [1,0,2,0,9,8,5,6,0,4,3] [10] [] t83983 = true := by
  decide +kernel
def t83982 : CertTree := (.conflictDup 4 6 8 11)
theorem t83982_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,5,6,10,4,3] [] [] t83982 = true := by
  decide +kernel
def t83981 : CertTree := (.conflictDup 2 5 5 8)
theorem t83981_ok : checkTreeNode 12 85 11 [1,0,2,10,8,9,5,6,0,4,3] [] [] t83981 = true := by
  decide +kernel
def t83980 : CertTree := (.conflictDup 0 2 6 8)
theorem t83980_ok : checkTreeNode 12 85 11 [1,10,2,0,8,9,5,6,0,4,3] [] [] t83980 = true := by
  decide +kernel
def t83979 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83979_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,5,6,0,4,3] [10] [] t83979 = true := by
  decide +kernel
def t83978 : CertTree := (.advance 5 7 t121181)
theorem t83978_ok : checkTreeNode 12 85 11 [1,0,2,8,0,6,5,0,9,4,3] [] [] t83978 = true := by
  dsimp only [t83978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121181_ok]
  decide +kernel
def t83977 : CertTree := (.advance 5 7 t121180)
theorem t83977_ok : checkTreeNode 12 85 11 [1,0,2,8,0,6,5,9,0,4,3] [] [] t83977 = true := by
  dsimp only [t83977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121180_ok]
  decide +kernel
def t83976 : CertTree := (.conflictDup 5 7 8 10)
theorem t83976_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,5,8,10,4,3] [] [] t83976 = true := by
  decide +kernel
def t83975 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83975_ok : checkTreeNode 12 85 11 [1,0,2,10,6,9,5,8,0,4,3] [] [] t83975 = true := by
  decide +kernel
def t83974 : CertTree := (.conflictDup 0 3 6 8)
theorem t83974_ok : checkTreeNode 12 85 11 [1,10,2,0,6,9,5,8,0,4,3] [] [] t83974 = true := by
  decide +kernel
def t83973 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83973_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,5,8,0,4,3] [10] [] t83973 = true := by
  decide +kernel
def t83972 : CertTree := (.advance 1 3 t121179)
theorem t83972_ok : checkTreeNode 12 85 11 [1,9,2,0,6,0,5,8,0,4,3] [] [] t83972 = true := by
  dsimp only [t83972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121179_ok]
  decide +kernel
def t83971 : CertTree := (.advance 0 3 t121178)
theorem t83971_ok : checkTreeNode 12 85 11 [1,8,2,0,6,0,5,0,0,4,3] [] [] t83971 = true := by
  dsimp only [t83971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121178_ok]
  decide +kernel
def t83970 : CertTree := (.conflictDup 5 7 8 10)
theorem t83970_ok : checkTreeNode 12 85 11 [1,0,2,6,0,9,5,0,10,4,3] [] [] t83970 = true := by
  decide +kernel
def t83969 : CertTree := (.dual 10000 [(263,p 0x5cb4a05a4e25262239481ca3162882),(526,p 0x2e5a5029271e314818a3122082),(790,p 0x1725281a294814a3122082)] [])
theorem t83969_ok : checkTreeNode 12 85 11 [1,0,2,6,0,9,5,10,0,4,3] [] [] t83969 = true := by
  decide +kernel
def t83968 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t83968_ok : checkTreeNode 12 85 11 [1,0,2,6,10,9,5,0,0,4,3] [] [] t83968 = true := by
  decide +kernel
def t83967 : CertTree := (.dual 10000 [(3333,p 0x548420314a),(3334,p 0x4c8420294a),(3333,p 0x4210)] [])
theorem t83967_ok : checkTreeNode 12 85 11 [1,10,2,6,0,9,5,0,0,4,3] [] [] t83967 = true := by
  decide +kernel
def t83966 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t83966_ok : checkTreeNode 12 85 11 [1,0,2,6,0,9,5,0,0,4,3] [10] [] t83966 = true := by
  decide +kernel
def t48129 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t48129_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,5,9,6,4,3] [] [] t48129 = true := by
  decide +kernel
def t48128 : CertTree := (.advance 8 10 t83987)
theorem t48128_ok : checkTreeNode 12 85 10 [1,0,2,0,8,9,5,0,6,4,3] [] [] t48128 = true := by
  dsimp only [t48128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83987_ok]
  decide +kernel
def t48127 : CertTree := (.dual 10000 [(117,p 0x2e5a0e4c831439881cc3162882),(430,p 0x2e5a0e4c8314398818c3162882),(117,p 0x2e5a0e448314398818c3162882),(78,p 0xb9683911cc5122082),(860,p 0x890838f18c50e1882),(195,p 0x22420e1cc60e1882)] [])
theorem t48127_ok : checkTreeNode 12 85 10 [1,0,2,9,8,0,5,0,6,4,3] [] [] t48127 = true := by
  decide +kernel
def t48126 : CertTree := (.conflictDup 0 2 8 10)
theorem t48126_ok : checkTreeNode 12 85 10 [1,9,2,0,8,0,5,0,6,4,3] [] [] t48126 = true := by
  decide +kernel
def t48125 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t48125_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,5,0,6,4,3] [9] [] t48125 = true := by
  decide +kernel
def t48124 : CertTree := (.conflictDup 5 7 8 10)
theorem t48124_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,5,6,9,4,3] [] [] t48124 = true := by
  decide +kernel
def t48123 : CertTree := (.branch false t83983 [(1,t83984),(3,t83985),(8,t83986)])
theorem t48123_ok : checkTreeNode 12 85 10 [1,0,2,0,9,8,5,6,0,4,3] [] [] t48123 = true := by
  dsimp only [t48123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83983_ok,t83984_ok,t83985_ok,t83986_ok]
  decide +kernel
def t48122 : CertTree := (.conflictDup 2 4 6 8)
theorem t48122_ok : checkTreeNode 12 85 10 [1,0,2,9,0,8,5,6,0,4,3] [] [] t48122 = true := by
  decide +kernel
def t48121 : CertTree := (.conflictDup 1 3 6 8)
theorem t48121_ok : checkTreeNode 12 85 10 [1,9,2,0,0,8,5,6,0,4,3] [] [] t48121 = true := by
  decide +kernel
def t48120 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48120_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,5,6,0,4,3] [9] [] t48120 = true := by
  decide +kernel
def t48119 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t48119_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,5,6,9,4,3] [] [] t48119 = true := by
  decide +kernel
def t48118 : CertTree := (.branch false t83979 [(1,t83980),(3,t83981),(8,t83982)])
theorem t48118_ok : checkTreeNode 12 85 10 [1,0,2,0,8,9,5,6,0,4,3] [] [] t48118 = true := by
  dsimp only [t48118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83979_ok,t83980_ok,t83981_ok,t83982_ok]
  decide +kernel
def t48117 : CertTree := (.conflictDup 2 4 6 8)
theorem t48117_ok : checkTreeNode 12 85 10 [1,0,2,9,8,0,5,6,0,4,3] [] [] t48117 = true := by
  decide +kernel
def t48116 : CertTree := (.conflictDup 1 3 6 8)
theorem t48116_ok : checkTreeNode 12 85 10 [1,9,2,0,8,0,5,6,0,4,3] [] [] t48116 = true := by
  decide +kernel
def t48115 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t48115_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,5,6,0,4,3] [9] [] t48115 = true := by
  decide +kernel
def t48114 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48114_ok : checkTreeNode 12 85 10 [1,0,2,8,0,0,5,6,9,4,3] [] [] t48114 = true := by
  decide +kernel
def t48113 : CertTree := (.dual 2501 [(168,p 0x5cb4a05a4e29262239481ca3162882),(56,p 0x2e5a5029271e294814a3122082),(205,p 0x4a5214a50e1882)] [])
theorem t48113_ok : checkTreeNode 12 85 10 [1,0,2,8,0,9,5,6,0,4,3] [] [] t48113 = true := by
  decide +kernel
def t48112 : CertTree := (.dual 20 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xe1882)] [])
theorem t48112_ok : checkTreeNode 12 85 10 [1,0,2,8,9,0,5,6,0,4,3] [] [] t48112 = true := by
  decide +kernel
def t48111 : CertTree := (.conflictDup 1 3 6 8)
theorem t48111_ok : checkTreeNode 12 85 10 [1,9,2,8,0,0,5,6,0,4,3] [] [] t48111 = true := by
  decide +kernel
def t48110 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48110_ok : checkTreeNode 12 85 10 [1,0,2,8,0,0,5,6,0,4,3] [9] [] t48110 = true := by
  decide +kernel
def t48109 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t48109_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,5,9,8,4,3] [] [] t48109 = true := by
  decide +kernel
def t48108 : CertTree := (.conflictDup 4 6 8 11)
theorem t48108_ok : checkTreeNode 12 85 10 [1,0,2,0,9,6,5,0,8,4,3] [] [] t48108 = true := by
  decide +kernel
def t48107 : CertTree := (.conflictDup 2 4 5 7)
theorem t48107_ok : checkTreeNode 12 85 10 [1,0,2,9,0,6,5,0,8,4,3] [] [] t48107 = true := by
  decide +kernel
def t48106 : CertTree := (.conflictDup 0 3 8 10)
theorem t48106_ok : checkTreeNode 12 85 10 [1,9,2,0,0,6,5,0,8,4,3] [] [] t48106 = true := by
  decide +kernel
def t48105 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t48105_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,5,0,8,4,3] [9] [] t48105 = true := by
  decide +kernel
def t48104 : CertTree := (.conflictDup 6 8 8 10)
theorem t48104_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,5,8,9,4,3] [] [] t48104 = true := by
  decide +kernel
def t48103 : CertTree := (.dual 9998 [(143,p 0x5cb4a05a4e2d2612929120831a3082),(428,p 0x5cb4a05a4e2d2612928f1c83162882),(1286,p 0x14948910830e1882)] [])
theorem t48103_ok : checkTreeNode 12 85 10 [1,0,2,0,9,6,5,8,0,4,3] [] [] t48103 = true := by
  decide +kernel
def t48102 : CertTree := (.conflictDup 2 4 5 7)
theorem t48102_ok : checkTreeNode 12 85 10 [1,0,2,9,0,6,5,8,0,4,3] [] [] t48102 = true := by
  decide +kernel
def t48101 : CertTree := (.conflictDup 1 3 5 7)
theorem t48101_ok : checkTreeNode 12 85 10 [1,9,2,0,0,6,5,8,0,4,3] [] [] t48101 = true := by
  decide +kernel
def t48100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48100_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,5,8,0,4,3] [9] [] t48100 = true := by
  decide +kernel
def t48099 : CertTree := (.dual 16 [(1,p 0x2e5a0e290610828f1c83162882),(2,p 0x890838910830e1882)] [])
theorem t48099_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,5,0,9,4,3] [] [] t48099 = true := by
  decide +kernel
def t48098 : CertTree := (.conflictDup 4 6 6 8)
theorem t48098_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,5,9,0,4,3] [] [] t48098 = true := by
  decide +kernel
def t48097 : CertTree := (.conflictDup 2 4 5 7)
theorem t48097_ok : checkTreeNode 12 85 10 [1,0,2,9,8,6,5,0,0,4,3] [] [] t48097 = true := by
  decide +kernel
def t48096 : CertTree := (.conflictDup 1 3 5 7)
theorem t48096_ok : checkTreeNode 12 85 10 [1,9,2,0,8,6,5,0,0,4,3] [] [] t48096 = true := by
  decide +kernel
def t48095 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t48095_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,5,0,0,4,3] [9] [] t48095 = true := by
  decide +kernel
def t48094 : CertTree := (.advance 2 4 t83978)
theorem t48094_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,5,0,9,4,3] [] [] t48094 = true := by
  dsimp only [t48094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83978_ok]
  decide +kernel
def t48093 : CertTree := (.advance 2 4 t83977)
theorem t48093_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,5,9,0,4,3] [] [] t48093 = true := by
  dsimp only [t48093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83977_ok]
  decide +kernel
def t48092 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t48092_ok : checkTreeNode 12 85 10 [1,0,2,8,9,6,5,0,0,4,3] [] [] t48092 = true := by
  decide +kernel
def t48091 : CertTree := (.conflictDup 1 3 5 7)
theorem t48091_ok : checkTreeNode 12 85 10 [1,9,2,8,0,6,5,0,0,4,3] [] [] t48091 = true := by
  decide +kernel
def t48090 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t48090_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,5,0,0,4,3] [9] [] t48090 = true := by
  decide +kernel
def t48089 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t48089_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,5,9,8,4,3] [] [] t48089 = true := by
  decide +kernel
def t48088 : CertTree := (.conflictDup 4 6 8 11)
theorem t48088_ok : checkTreeNode 12 85 10 [1,0,2,0,6,9,5,0,8,4,3] [] [] t48088 = true := by
  decide +kernel
def t48087 : CertTree := (.conflictDup 3 5 8 11)
theorem t48087_ok : checkTreeNode 12 85 10 [1,0,2,9,6,0,5,0,8,4,3] [] [] t48087 = true := by
  decide +kernel
def t48086 : CertTree := (.conflictDup 0 3 8 10)
theorem t48086_ok : checkTreeNode 12 85 10 [1,9,2,0,6,0,5,0,8,4,3] [] [] t48086 = true := by
  decide +kernel
def t48085 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t48085_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,5,0,8,4,3] [9] [] t48085 = true := by
  decide +kernel
def t48084 : CertTree := (.conflictDup 6 8 8 10)
theorem t48084_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,5,8,9,4,3] [] [] t48084 = true := by
  decide +kernel
def t48083 : CertTree := (.branch false t83973 [(1,t83974),(3,t83975),(8,t83976)])
theorem t48083_ok : checkTreeNode 12 85 10 [1,0,2,0,6,9,5,8,0,4,3] [] [] t48083 = true := by
  dsimp only [t48083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83973_ok,t83974_ok,t83975_ok,t83976_ok]
  decide +kernel
def t48082 : CertTree := (.dual 10000 [(117,p 0x5cb4a05a4e4c831439881cc3162882),(430,p 0x5cb4a05a4e4c8314398818c3162882),(117,p 0x5cb4a05a4e448314398818c3162882),(78,p 0x172d281693911cc5122082),(860,p 0x16948f18c50e1882),(195,p 0x4a521cc60e1882)] [])
theorem t48082_ok : checkTreeNode 12 85 10 [1,0,2,9,6,0,5,8,0,4,3] [] [] t48082 = true := by
  decide +kernel
def t48081 : CertTree := (.advance 0 2 t83972)
theorem t48081_ok : checkTreeNode 12 85 10 [1,9,2,0,6,0,5,8,0,4,3] [] [] t48081 = true := by
  dsimp only [t48081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83972_ok]
  decide +kernel
def t48080 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t48080_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,5,8,0,4,3] [9] [] t48080 = true := by
  decide +kernel
def t48079 : CertTree := (.conflictDup 5 7 8 10)
theorem t48079_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,5,0,9,4,3] [] [] t48079 = true := by
  decide +kernel
def t48078 : CertTree := (.conflictDup 4 6 6 8)
theorem t48078_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,5,9,0,4,3] [] [] t48078 = true := by
  decide +kernel
def t48077 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t48077_ok : checkTreeNode 12 85 10 [1,0,2,9,6,8,5,0,0,4,3] [] [] t48077 = true := by
  decide +kernel
def t48076 : CertTree := (.dual 5 [(1,p 0x5d12107162906),(1,p 0x4c84202108),(1,p 0x264210),(1,p 0x4210)] [])
theorem t48076_ok : checkTreeNode 12 85 10 [1,9,2,0,6,8,5,0,0,4,3] [] [] t48076 = true := by
  decide +kernel
def t48075 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t48075_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,5,0,0,4,3] [9] [] t48075 = true := by
  decide +kernel
def t48074 : CertTree := (.advance 1 3 t83971)
theorem t48074_ok : checkTreeNode 12 85 10 [1,8,2,0,6,0,5,0,0,4,3] [] [] t48074 = true := by
  dsimp only [t48074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83971_ok]
  decide +kernel
def t48073 : CertTree := (.dual 10003 [(213,p 0x5cb41c89e39481ca3162882),(1064,p 0x5c941c89e314814a3122082),(319,p 0x44841c79a294814a3122082)] [])
theorem t48073_ok : checkTreeNode 12 85 10 [1,0,2,6,0,0,5,0,9,4,3] [] [] t48073 = true := by
  decide +kernel
def t48072 : CertTree := (.dual 10004 [(313,p 0xb96940b49c9a239481ca3162882),(624,p 0xb96940949c89e314814a3122082),(626,p 0x5c94a089a294814a3122082)] [])
theorem t48072_ok : checkTreeNode 12 85 10 [1,0,2,6,0,0,5,9,0,4,3] [] [] t48072 = true := by
  decide +kernel
def t48071 : CertTree := (.branch false t83966 [(1,t83967),(4,t83968),(7,t83969),(8,t83970)])
theorem t48071_ok : checkTreeNode 12 85 10 [1,0,2,6,0,9,5,0,0,4,3] [] [] t48071 = true := by
  dsimp only [t48071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83966_ok,t83967_ok,t83968_ok,t83969_ok,t83970_ok]
  decide +kernel
def t48070 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t48070_ok : checkTreeNode 12 85 10 [1,0,2,6,9,0,5,0,0,4,3] [] [] t48070 = true := by
  decide +kernel
def t48069 : CertTree := (.dual 10002 [(55,p 0xbae5a0e4d11ca40c51862883142),(164,p 0xbae5a0e4d11ca40c51852882942),(54,p 0xbae4a0e45118a40c51852882942),(765,p 0x2eb9283913c62902946),(55,p 0x2ea9083913c62902946),(492,p 0x1744841c79a2948),(328,p 0x1321081e294a),(218,p 0x21081a294a)] [])
theorem t48069_ok : checkTreeNode 12 85 10 [1,9,2,6,0,0,5,0,0,4,3] [] [] t48069 = true := by
  decide +kernel
def t48068 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t48068_ok : checkTreeNode 12 85 10 [1,0,2,6,0,0,5,0,0,4,3] [9] [] t48068 = true := by
  decide +kernel
def t24636 : CertTree := (.conflictDup 6 8 8 11)
theorem t24636_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,5,8,6,4,3] [] [] t24636 = true := by
  decide +kernel
def t24635 : CertTree := (.conflictDup 5 7 8 11)
theorem t24635_ok : checkTreeNode 12 85 9 [1,0,2,0,0,8,5,0,6,4,3] [] [] t24635 = true := by
  decide +kernel
def t24634 : CertTree := (.branch false t48125 [(1,t48126),(3,t48127),(5,t48128),(7,t48129)])
theorem t24634_ok : checkTreeNode 12 85 9 [1,0,2,0,8,0,5,0,6,4,3] [] [] t24634 = true := by
  dsimp only [t24634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48125_ok,t48126_ok,t48127_ok,t48128_ok,t48129_ok]
  decide +kernel
def t24633 : CertTree := (.conflictDup 2 4 8 10)
theorem t24633_ok : checkTreeNode 12 85 9 [1,0,2,8,0,0,5,0,6,4,3] [] [] t24633 = true := by
  decide +kernel
def t24632 : CertTree := (.conflictDup 1 3 8 10)
theorem t24632_ok : checkTreeNode 12 85 9 [1,8,2,0,0,0,5,0,6,4,3] [] [] t24632 = true := by
  decide +kernel
def t24631 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t24631_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,5,0,6,4,3] [8] [] t24631 = true := by
  decide +kernel
def t24630 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t24630_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,5,6,8,4,3] [] [] t24630 = true := by
  decide +kernel
def t24629 : CertTree := (.branch false t48120 [(1,t48121),(3,t48122),(4,t48123),(8,t48124)])
theorem t24629_ok : checkTreeNode 12 85 9 [1,0,2,0,0,8,5,6,0,4,3] [] [] t24629 = true := by
  dsimp only [t24629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48120_ok,t48121_ok,t48122_ok,t48123_ok,t48124_ok]
  decide +kernel
def t24628 : CertTree := (.branch false t48115 [(1,t48116),(3,t48117),(5,t48118),(8,t48119)])
theorem t24628_ok : checkTreeNode 12 85 9 [1,0,2,0,8,0,5,6,0,4,3] [] [] t24628 = true := by
  dsimp only [t24628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48115_ok,t48116_ok,t48117_ok,t48118_ok,t48119_ok]
  decide +kernel
def t24627 : CertTree := (.branch false t48110 [(1,t48111),(4,t48112),(5,t48113),(8,t48114)])
theorem t24627_ok : checkTreeNode 12 85 9 [1,0,2,8,0,0,5,6,0,4,3] [] [] t24627 = true := by
  dsimp only [t24627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48110_ok,t48111_ok,t48112_ok,t48113_ok,t48114_ok]
  decide +kernel
def t24626 : CertTree := (.conflictDup 0 3 6 8)
theorem t24626_ok : checkTreeNode 12 85 9 [1,8,2,0,0,0,5,6,0,4,3] [] [] t24626 = true := by
  decide +kernel
def t24625 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t24625_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,5,6,0,4,3] [8] [] t24625 = true := by
  decide +kernel
def t24624 : CertTree := (.branch false t48105 [(1,t48106),(3,t48107),(4,t48108),(7,t48109)])
theorem t24624_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,5,0,8,4,3] [] [] t24624 = true := by
  dsimp only [t24624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48105_ok,t48106_ok,t48107_ok,t48108_ok,t48109_ok]
  decide +kernel
def t24623 : CertTree := (.branch false t48100 [(1,t48101),(3,t48102),(4,t48103),(8,t48104)])
theorem t24623_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,5,8,0,4,3] [] [] t24623 = true := by
  dsimp only [t24623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48100_ok,t48101_ok,t48102_ok,t48103_ok,t48104_ok]
  decide +kernel
def t24622 : CertTree := (.branch false t48095 [(1,t48096),(3,t48097),(7,t48098),(8,t48099)])
theorem t24622_ok : checkTreeNode 12 85 9 [1,0,2,0,8,6,5,0,0,4,3] [] [] t24622 = true := by
  dsimp only [t24622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48095_ok,t48096_ok,t48097_ok,t48098_ok,t48099_ok]
  decide +kernel
def t24621 : CertTree := (.branch false t48090 [(1,t48091),(4,t48092),(7,t48093),(8,t48094)])
theorem t24621_ok : checkTreeNode 12 85 9 [1,0,2,8,0,6,5,0,0,4,3] [] [] t24621 = true := by
  dsimp only [t24621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48090_ok,t48091_ok,t48092_ok,t48093_ok,t48094_ok]
  decide +kernel
def t24620 : CertTree := (.conflictDup 0 3 5 7)
theorem t24620_ok : checkTreeNode 12 85 9 [1,8,2,0,0,6,5,0,0,4,3] [] [] t24620 = true := by
  decide +kernel
def t24619 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t24619_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,5,0,0,4,3] [8] [] t24619 = true := by
  decide +kernel
def t24618 : CertTree := (.branch false t48085 [(1,t48086),(3,t48087),(5,t48088),(7,t48089)])
theorem t24618_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,5,0,8,4,3] [] [] t24618 = true := by
  dsimp only [t24618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48085_ok,t48086_ok,t48087_ok,t48088_ok,t48089_ok]
  decide +kernel
def t24617 : CertTree := (.branch false t48080 [(1,t48081),(3,t48082),(5,t48083),(8,t48084)])
theorem t24617_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,5,8,0,4,3] [] [] t24617 = true := by
  dsimp only [t24617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48080_ok,t48081_ok,t48082_ok,t48083_ok,t48084_ok]
  decide +kernel
def t24616 : CertTree := (.branch false t48075 [(1,t48076),(3,t48077),(7,t48078),(8,t48079)])
theorem t24616_ok : checkTreeNode 12 85 9 [1,0,2,0,6,8,5,0,0,4,3] [] [] t24616 = true := by
  dsimp only [t24616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48075_ok,t48076_ok,t48077_ok,t48078_ok,t48079_ok]
  decide +kernel
def t24615 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t24615_ok : checkTreeNode 12 85 9 [1,0,2,8,6,0,5,0,0,4,3] [] [] t24615 = true := by
  decide +kernel
def t24614 : CertTree := (.advance 0 2 t48074)
theorem t24614_ok : checkTreeNode 12 85 9 [1,8,2,0,6,0,5,0,0,4,3] [] [] t24614 = true := by
  dsimp only [t24614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48074_ok]
  decide +kernel
def t24613 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t24613_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,5,0,0,4,3] [8] [] t24613 = true := by
  decide +kernel
def t24612 : CertTree := (.branch false t48068 [(1,t48069),(4,t48070),(5,t48071),(7,t48072),(8,t48073)])
theorem t24612_ok : checkTreeNode 12 85 9 [1,0,2,6,0,0,5,0,0,4,3] [] [] t24612 = true := by
  dsimp only [t24612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48068_ok,t48069_ok,t48070_ok,t48071_ok,t48072_ok,t48073_ok]
  decide +kernel
def t11973 : CertTree := (.branch false t24631 [(1,t24632),(3,t24633),(4,t24634),(5,t24635),(7,t24636)])
theorem t11973_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,5,0,6,4,3] [] [] t11973 = true := by
  dsimp only [t11973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24631_ok,t24632_ok,t24633_ok,t24634_ok,t24635_ok,t24636_ok]
  decide +kernel
def t11972 : CertTree := (.branch false t24625 [(1,t24626),(3,t24627),(4,t24628),(5,t24629),(8,t24630)])
theorem t11972_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,5,6,0,4,3] [] [] t11972 = true := by
  dsimp only [t11972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24625_ok,t24626_ok,t24627_ok,t24628_ok,t24629_ok,t24630_ok]
  decide +kernel
def t11971 : CertTree := (.branch false t24619 [(1,t24620),(3,t24621),(4,t24622),(7,t24623),(8,t24624)])
theorem t11971_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,5,0,0,4,3] [] [] t11971 = true := by
  dsimp only [t11971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24619_ok,t24620_ok,t24621_ok,t24622_ok,t24623_ok,t24624_ok]
  decide +kernel
def t11970 : CertTree := (.branch false t24613 [(1,t24614),(3,t24615),(5,t24616),(7,t24617),(8,t24618)])
theorem t11970_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,5,0,0,4,3] [] [] t11970 = true := by
  dsimp only [t11970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24613_ok,t24614_ok,t24615_ok,t24616_ok,t24617_ok,t24618_ok]
  decide +kernel
def t11969 : CertTree := (.advance 2 4 t24612)
theorem t11969_ok : checkTreeNode 12 85 8 [1,0,2,6,0,0,5,0,0,4,3] [] [] t11969 = true := by
  dsimp only [t11969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24612_ok]
  decide +kernel
def t4953 : CertTree := (.advance 9 11 t11973)
theorem t4953_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,0,6,4,3] [] [] t4953 = true := by
  dsimp only [t4953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11973_ok]
  decide +kernel
def t4952 : CertTree := (.advance 9 11 t11972)
theorem t4952_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,6,0,4,3] [] [] t4952 = true := by
  dsimp only [t4952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11972_ok]
  decide +kernel
def t4951 : CertTree := (.advance 9 11 t11971)
theorem t4951_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,5,0,0,4,3] [] [] t4951 = true := by
  dsimp only [t4951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11971_ok]
  decide +kernel
def t4950 : CertTree := (.advance 9 11 t11970)
theorem t4950_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,5,0,0,4,3] [] [] t4950 = true := by
  dsimp only [t4950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11970_ok]
  decide +kernel
def t4949 : CertTree := (.advance 9 11 t11969)
theorem t4949_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,5,0,0,4,3] [] [] t4949 = true := by
  dsimp only [t4949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11969_ok]
  decide +kernel
def t4948 : CertTree := (.conflictDup 0 2 9 11)
theorem t4948_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,5,0,0,4,3] [] [] t4948 = true := by
  decide +kernel
def t4947 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t4947_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,0,0,4,3] [6] [] t4947 = true := by
  decide +kernel
def t1731 : CertTree := (.branch false t4947 [(1,t4948),(3,t4949),(4,t4950),(5,t4951),(7,t4952),(8,t4953)])
theorem t1731_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,5,0,0,4,3] [] [] t1731 = true := by
  dsimp only [t1731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4947_ok,t4948_ok,t4949_ok,t4950_ok,t4951_ok,t4952_ok,t4953_ok]
  decide +kernel
end Pure12L85
