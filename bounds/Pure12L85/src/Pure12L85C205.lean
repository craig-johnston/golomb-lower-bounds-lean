import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208584 : CertTree := (.conflictDup 4 6 8 10)
theorem t208584_ok : checkTreeNode 12 85 16 [1,5,8,0,4,15,2,9,12,7,3] [] [] t208584 = true := by
  decide +kernel
def t208583 : CertTree := (.conflictDup 3 5 8 10)
theorem t208583_ok : checkTreeNode 12 85 16 [1,5,8,15,4,0,2,9,12,7,3] [] [] t208583 = true := by
  decide +kernel
def t208582 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208582_ok : checkTreeNode 12 85 16 [1,5,8,0,4,0,2,9,12,7,3] [15] [] t208582 = true := by
  decide +kernel
def t202733 : CertTree := (.conflictDup 6 8 8 10)
theorem t202733_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,2,14,9,7,3] [] [] t202733 = true := by
  decide +kernel
def t202732 : CertTree := (.conflictDup 1 3 8 11)
theorem t202732_ok : checkTreeNode 12 85 15 [1,5,14,8,4,11,2,0,9,7,3] [] [] t202732 = true := by
  decide +kernel
def t202731 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202731_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,2,0,9,7,3] [14] [] t202731 = true := by
  decide +kernel
def t202730 : CertTree := (.branch false t208582 [(3,t208583),(5,t208584)])
theorem t202730_ok : checkTreeNode 12 85 15 [1,5,8,0,4,0,2,9,12,7,3] [] [] t202730 = true := by
  dsimp only [t202730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208582_ok,t208583_ok,t208584_ok]
  decide +kernel
def t189354 : CertTree := (.conflictDup 0 3 7 9)
theorem t189354_ok : checkTreeNode 12 85 14 [1,7,10,12,4,0,2,13,5,6,3] [] [] t189354 = true := by
  decide +kernel
def t189353 : CertTree := (.conflictDup 1 3 4 6)
theorem t189353_ok : checkTreeNode 12 85 14 [1,7,10,12,4,13,2,0,5,6,3] [] [] t189353 = true := by
  decide +kernel
def t189352 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t189352_ok : checkTreeNode 12 85 14 [1,7,10,12,4,0,2,0,5,6,3] [13] [] t189352 = true := by
  decide +kernel
def t189351 : CertTree := (.branch false t202731 [(2,t202732),(7,t202733)])
theorem t189351_ok : checkTreeNode 12 85 14 [1,5,0,8,4,11,2,0,9,7,3] [] [] t189351 = true := by
  dsimp only [t189351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202731_ok,t202732_ok,t202733_ok]
  decide +kernel
def t189350 : CertTree := (.advance 0 3 t202730)
theorem t189350_ok : checkTreeNode 12 85 14 [1,5,8,0,4,0,2,9,12,7,3] [] [] t189350 = true := by
  dsimp only [t189350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202730_ok]
  decide +kernel
def t162884 : CertTree := (.conflictDup 6 8 8 11)
theorem t162884_ok : checkTreeNode 12 85 13 [1,7,10,0,4,0,2,12,5,6,3] [] [] t162884 = true := by
  decide +kernel
def t162883 : CertTree := (.conflictDup 5 7 8 11)
theorem t162883_ok : checkTreeNode 12 85 13 [1,7,10,0,4,12,2,0,5,6,3] [] [] t162883 = true := by
  decide +kernel
def t162882 : CertTree := (.branch false t189352 [(5,t189353),(7,t189354)])
theorem t162882_ok : checkTreeNode 12 85 13 [1,7,10,12,4,0,2,0,5,6,3] [] [] t162882 = true := by
  dsimp only [t162882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189352_ok,t189353_ok,t189354_ok]
  decide +kernel
def t162881 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t162881_ok : checkTreeNode 12 85 13 [1,7,10,0,4,0,2,0,5,6,3] [12] [] t162881 = true := by
  decide +kernel
def t162880 : CertTree := (.conflictDup 0 5 7 11)
theorem t162880_ok : checkTreeNode 12 85 13 [1,5,11,9,4,0,2,12,8,7,3] [] [] t162880 = true := by
  decide +kernel
def t162879 : CertTree := (.conflictDup 4 7 8 11)
theorem t162879_ok : checkTreeNode 12 85 13 [1,5,11,9,4,12,2,0,8,7,3] [] [] t162879 = true := by
  decide +kernel
def t162878 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t162878_ok : checkTreeNode 12 85 13 [1,5,11,9,4,0,2,0,8,7,3] [12] [] t162878 = true := by
  decide +kernel
def t162877 : CertTree := (.advance 5 7 t189351)
theorem t162877_ok : checkTreeNode 12 85 13 [1,5,0,8,4,11,2,0,9,7,3] [] [] t162877 = true := by
  dsimp only [t162877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189351_ok]
  decide +kernel
def t162876 : CertTree := (.advance 1 3 t189350)
theorem t162876_ok : checkTreeNode 12 85 13 [1,5,8,0,4,0,2,9,12,7,3] [] [] t162876 = true := by
  dsimp only [t162876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189350_ok]
  decide +kernel
def t162875 : CertTree := (.conflictDup 0 3 5 7)
theorem t162875_ok : checkTreeNode 12 85 13 [1,5,8,0,4,12,2,9,0,7,3] [] [] t162875 = true := by
  decide +kernel
def t162874 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t162874_ok : checkTreeNode 12 85 13 [1,5,8,12,4,0,2,9,0,7,3] [] [] t162874 = true := by
  decide +kernel
def t162873 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162873_ok : checkTreeNode 12 85 13 [1,5,8,0,4,0,2,9,0,7,3] [12] [] t162873 = true := by
  decide +kernel
def t162872 : CertTree := (.dual 10 [(1,p 0x4c931478a41852082902)] [])
theorem t162872_ok : checkTreeNode 12 85 13 [1,5,10,0,4,0,2,7,12,8,3] [] [] t162872 = true := by
  decide +kernel
def t162871 : CertTree := (.conflictDup 0 3 4 6)
theorem t162871_ok : checkTreeNode 12 85 13 [1,5,10,0,4,12,2,7,0,8,3] [] [] t162871 = true := by
  decide +kernel
def t162870 : CertTree := (.conflictDup 0 3 3 5)
theorem t162870_ok : checkTreeNode 12 85 13 [1,5,10,12,4,0,2,7,0,8,3] [] [] t162870 = true := by
  decide +kernel
def t162869 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162869_ok : checkTreeNode 12 85 13 [1,5,10,0,4,0,2,7,0,8,3] [12] [] t162869 = true := by
  decide +kernel
def t124954 : CertTree := (.branch false t162881 [(3,t162882),(5,t162883),(7,t162884)])
theorem t124954_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,2,0,5,6,3] [] [] t124954 = true := by
  dsimp only [t124954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162881_ok,t162882_ok,t162883_ok,t162884_ok]
  decide +kernel
def t124953 : CertTree := (.conflictDup 0 3 6 8)
theorem t124953_ok : checkTreeNode 12 85 12 [1,7,5,0,4,0,2,11,10,6,3] [] [] t124953 = true := by
  decide +kernel
def t124952 : CertTree := (.conflictDup 0 3 5 7)
theorem t124952_ok : checkTreeNode 12 85 12 [1,7,5,0,4,11,2,0,10,6,3] [] [] t124952 = true := by
  decide +kernel
def t124951 : CertTree := (.conflictDup 2 4 8 10)
theorem t124951_ok : checkTreeNode 12 85 12 [1,7,5,11,4,0,2,0,10,6,3] [] [] t124951 = true := by
  decide +kernel
def t124950 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124950_ok : checkTreeNode 12 85 12 [1,7,5,0,4,0,2,0,10,6,3] [11] [] t124950 = true := by
  decide +kernel
def t124949 : CertTree := (.conflictDup 3 5 6 8)
theorem t124949_ok : checkTreeNode 12 85 12 [1,5,0,9,4,0,2,11,8,7,3] [] [] t124949 = true := by
  decide +kernel
def t124948 : CertTree := (.conflictDup 4 6 8 10)
theorem t124948_ok : checkTreeNode 12 85 12 [1,5,0,9,4,11,2,0,8,7,3] [] [] t124948 = true := by
  decide +kernel
def t124947 : CertTree := (.branch false t162878 [(5,t162879),(7,t162880)])
theorem t124947_ok : checkTreeNode 12 85 12 [1,5,11,9,4,0,2,0,8,7,3] [] [] t124947 = true := by
  dsimp only [t124947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162878_ok,t162879_ok,t162880_ok]
  decide +kernel
def t124946 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124946_ok : checkTreeNode 12 85 12 [1,5,0,9,4,0,2,0,8,7,3] [11] [] t124946 = true := by
  decide +kernel
def t124945 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t124945_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,2,11,9,7,3] [] [] t124945 = true := by
  decide +kernel
def t124944 : CertTree := (.advance 3 5 t162877)
theorem t124944_ok : checkTreeNode 12 85 12 [1,5,0,8,4,11,2,0,9,7,3] [] [] t124944 = true := by
  dsimp only [t124944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162877_ok]
  decide +kernel
def t124943 : CertTree := (.conflictDup 2 4 8 11)
theorem t124943_ok : checkTreeNode 12 85 12 [1,5,11,8,4,0,2,0,9,7,3] [] [] t124943 = true := by
  decide +kernel
def t124942 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124942_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,2,0,9,7,3] [11] [] t124942 = true := by
  decide +kernel
def t124941 : CertTree := (.conflictDup 1 3 6 8)
theorem t124941_ok : checkTreeNode 12 85 12 [1,5,8,0,4,0,2,11,9,7,3] [] [] t124941 = true := by
  decide +kernel
def t124940 : CertTree := (.conflictDup 1 3 5 7)
theorem t124940_ok : checkTreeNode 12 85 12 [1,5,8,0,4,11,2,0,9,7,3] [] [] t124940 = true := by
  decide +kernel
def t124939 : CertTree := (.conflictDup 2 4 8 11)
theorem t124939_ok : checkTreeNode 12 85 12 [1,5,8,11,4,0,2,0,9,7,3] [] [] t124939 = true := by
  decide +kernel
def t124938 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124938_ok : checkTreeNode 12 85 12 [1,5,8,0,4,0,2,0,9,7,3] [11] [] t124938 = true := by
  decide +kernel
def t124937 : CertTree := (.branch false t162873 [(3,t162874),(5,t162875),(8,t162876)])
theorem t124937_ok : checkTreeNode 12 85 12 [1,5,8,0,4,0,2,9,0,7,3] [] [] t124937 = true := by
  dsimp only [t124937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162873_ok,t162874_ok,t162875_ok,t162876_ok]
  decide +kernel
def t124936 : CertTree := (.branch false t162869 [(3,t162870),(5,t162871),(8,t162872)])
theorem t124936_ok : checkTreeNode 12 85 12 [1,5,10,0,4,0,2,7,0,8,3] [] [] t124936 = true := by
  dsimp only [t124936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162869_ok,t162870_ok,t162871_ok,t162872_ok]
  decide +kernel
def t88038 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88038_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,2,10,5,6,3] [] [] t88038 = true := by
  decide +kernel
def t88037 : CertTree := (.conflictDup 4 6 8 11)
theorem t88037_ok : checkTreeNode 12 85 11 [1,7,0,0,4,10,2,0,5,6,3] [] [] t88037 = true := by
  decide +kernel
def t88036 : CertTree := (.conflictDup 3 5 8 11)
theorem t88036_ok : checkTreeNode 12 85 11 [1,7,0,10,4,0,2,0,5,6,3] [] [] t88036 = true := by
  decide +kernel
def t88035 : CertTree := (.advance 8 10 t124954)
theorem t88035_ok : checkTreeNode 12 85 11 [1,7,10,0,4,0,2,0,5,6,3] [] [] t88035 = true := by
  dsimp only [t88035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124954_ok]
  decide +kernel
def t88034 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t88034_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,2,0,5,6,3] [10] [] t88034 = true := by
  decide +kernel
def t88033 : CertTree := (.branch false t124950 [(3,t124951),(5,t124952),(7,t124953)])
theorem t88033_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,2,0,10,6,3] [] [] t88033 = true := by
  dsimp only [t88033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124950_ok,t124951_ok,t124952_ok,t124953_ok]
  decide +kernel
def t88032 : CertTree := (.conflictDup 1 3 6 8)
theorem t88032_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,2,10,0,6,3] [] [] t88032 = true := by
  decide +kernel
def t88031 : CertTree := (.conflictDup 1 3 5 7)
theorem t88031_ok : checkTreeNode 12 85 11 [1,7,5,0,4,10,2,0,0,6,3] [] [] t88031 = true := by
  decide +kernel
def t88030 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t88030_ok : checkTreeNode 12 85 11 [1,7,5,10,4,0,2,0,0,6,3] [] [] t88030 = true := by
  decide +kernel
def t88029 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88029_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,2,0,0,6,3] [10] [] t88029 = true := by
  decide +kernel
def t88028 : CertTree := (.branch false t124946 [(2,t124947),(5,t124948),(7,t124949)])
theorem t88028_ok : checkTreeNode 12 85 11 [1,5,0,9,4,0,2,0,8,7,3] [] [] t88028 = true := by
  dsimp only [t88028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124946_ok,t124947_ok,t124948_ok,t124949_ok]
  decide +kernel
def t88027 : CertTree := (.branch false t124942 [(2,t124943),(5,t124944),(7,t124945)])
theorem t88027_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,2,0,9,7,3] [] [] t88027 = true := by
  dsimp only [t88027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124942_ok,t124943_ok,t124944_ok,t124945_ok]
  decide +kernel
def t88026 : CertTree := (.branch false t124938 [(3,t124939),(5,t124940),(7,t124941)])
theorem t88026_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,2,0,9,7,3] [] [] t88026 = true := by
  dsimp only [t88026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124938_ok,t124939_ok,t124940_ok,t124941_ok]
  decide +kernel
def t88025 : CertTree := (.advance 6 8 t124937)
theorem t88025_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,2,9,0,7,3] [] [] t88025 = true := by
  dsimp only [t88025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124937_ok]
  decide +kernel
def t88024 : CertTree := (.dual 16 [(1,p 0x4c831439882c518828c2),(1,p 0x26418a2c418820c2)] [])
theorem t88024_ok : checkTreeNode 12 85 11 [1,5,0,9,4,0,2,10,7,8,3] [] [] t88024 = true := by
  decide +kernel
def t88023 : CertTree := (.dual 2 [(1,p 0x44841c18c6),(1,p 0x18c6)] [])
theorem t88023_ok : checkTreeNode 12 85 11 [1,5,0,9,4,10,2,0,7,8,3] [] [] t88023 = true := by
  decide +kernel
def t88022 : CertTree := (.conflictDup 1 3 8 10)
theorem t88022_ok : checkTreeNode 12 85 11 [1,5,10,9,4,0,2,0,7,8,3] [] [] t88022 = true := by
  decide +kernel
def t88021 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88021_ok : checkTreeNode 12 85 11 [1,5,0,9,4,0,2,0,7,8,3] [10] [] t88021 = true := by
  decide +kernel
def t88020 : CertTree := (.conflictDup 6 8 9 11)
theorem t88020_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,2,10,7,9,3] [] [] t88020 = true := by
  decide +kernel
def t88019 : CertTree := (.conflictDup 5 7 9 11)
theorem t88019_ok : checkTreeNode 12 85 11 [1,5,8,0,4,10,2,0,7,9,3] [] [] t88019 = true := by
  decide +kernel
def t88018 : CertTree := (.conflictDup 0 3 3 5)
theorem t88018_ok : checkTreeNode 12 85 11 [1,5,8,10,4,0,2,0,7,9,3] [] [] t88018 = true := by
  decide +kernel
def t88017 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88017_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,2,0,7,9,3] [10] [] t88017 = true := by
  decide +kernel
def t88016 : CertTree := (.dual 16 [(1,p 0x990628f2c518828c2),(1,p 0x990628b2c418820c2)] [])
theorem t88016_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,2,7,10,8,3] [] [] t88016 = true := by
  decide +kernel
def t88015 : CertTree := (.dual 10003 [(667,p 0x5cb4a05a4e25261292912c518828c2),(333,p 0x17252812938b1c318818c2),(1000,p 0x12948b1c318818c2)] [])
theorem t88015_ok : checkTreeNode 12 85 11 [1,5,0,0,4,10,2,7,0,8,3] [] [] t88015 = true := by
  decide +kernel
def t88014 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88014_ok : checkTreeNode 12 85 11 [1,5,0,10,4,0,2,7,0,8,3] [] [] t88014 = true := by
  decide +kernel
def t88013 : CertTree := (.advance 9 11 t124936)
theorem t88013_ok : checkTreeNode 12 85 11 [1,5,10,0,4,0,2,7,0,8,3] [] [] t88013 = true := by
  dsimp only [t88013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124936_ok]
  decide +kernel
def t88012 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88012_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,2,7,0,8,3] [10] [] t88012 = true := by
  decide +kernel
def t88011 : CertTree := (.conflictDup 6 8 9 11)
theorem t88011_ok : checkTreeNode 12 85 11 [1,5,0,7,4,0,2,10,8,9,3] [] [] t88011 = true := by
  decide +kernel
def t88010 : CertTree := (.conflictDup 5 7 9 11)
theorem t88010_ok : checkTreeNode 12 85 11 [1,5,0,7,4,10,2,0,8,9,3] [] [] t88010 = true := by
  decide +kernel
def t88009 : CertTree := (.conflictDup 2 4 8 10)
theorem t88009_ok : checkTreeNode 12 85 11 [1,5,10,7,4,0,2,0,8,9,3] [] [] t88009 = true := by
  decide +kernel
def t88008 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88008_ok : checkTreeNode 12 85 11 [1,5,0,7,4,0,2,0,8,9,3] [10] [] t88008 = true := by
  decide +kernel
def t88007 : CertTree := (.conflictDup 1 3 6 8)
theorem t88007_ok : checkTreeNode 12 85 11 [1,5,7,0,4,0,2,10,9,8,3] [] [] t88007 = true := by
  decide +kernel
def t88006 : CertTree := (.conflictDup 1 3 5 7)
theorem t88006_ok : checkTreeNode 12 85 11 [1,5,7,0,4,10,2,0,9,8,3] [] [] t88006 = true := by
  decide +kernel
def t88005 : CertTree := (.conflictDup 2 4 8 10)
theorem t88005_ok : checkTreeNode 12 85 11 [1,5,7,10,4,0,2,0,9,8,3] [] [] t88005 = true := by
  decide +kernel
def t88004 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88004_ok : checkTreeNode 12 85 11 [1,5,7,0,4,0,2,0,9,8,3] [10] [] t88004 = true := by
  decide +kernel
def t52124 : CertTree := (.branch false t88034 [(2,t88035),(3,t88036),(5,t88037),(7,t88038)])
theorem t52124_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,2,0,5,6,3] [] [] t52124 = true := by
  dsimp only [t52124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88034_ok,t88035_ok,t88036_ok,t88037_ok,t88038_ok]
  decide +kernel
def t52123 : CertTree := (.conflictDup 6 8 9 11)
theorem t52123_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,2,9,5,8,3] [] [] t52123 = true := by
  decide +kernel
def t52122 : CertTree := (.conflictDup 5 7 9 11)
theorem t52122_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,2,0,5,8,3] [] [] t52122 = true := by
  decide +kernel
def t52121 : CertTree := (.conflictDup 3 5 8 10)
theorem t52121_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,2,0,5,8,3] [] [] t52121 = true := by
  decide +kernel
def t52120 : CertTree := (.conflictDup 0 3 8 11)
theorem t52120_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,2,0,5,8,3] [] [] t52120 = true := by
  decide +kernel
def t52119 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t52119_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,2,0,5,8,3] [9] [] t52119 = true := by
  decide +kernel
def t52118 : CertTree := (.conflictDup 3 5 9 11)
theorem t52118_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,2,0,5,9,3] [] [] t52118 = true := by
  decide +kernel
def t52117 : CertTree := (.dual 10001 [(417,p 0xb96a48b5205a8e4c8314398834518828c2),(833,p 0x5cb5245a902d4726418a2c418820c2)] [])
theorem t52117_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,2,9,5,0,3] [] [] t52117 = true := by
  decide +kernel
def t52116 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t52116_ok : checkTreeNode 12 85 10 [1,6,0,8,4,9,2,0,5,0,3] [] [] t52116 = true := by
  decide +kernel
def t52115 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t52115_ok : checkTreeNode 12 85 10 [1,6,9,8,4,0,2,0,5,0,3] [] [] t52115 = true := by
  decide +kernel
def t52114 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52114_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,2,0,5,0,3] [9] [] t52114 = true := by
  decide +kernel
def t52113 : CertTree := (.conflictDup 1 3 8 10)
theorem t52113_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,2,0,5,9,3] [] [] t52113 = true := by
  decide +kernel
def t52112 : CertTree := (.conflictDup 1 3 7 9)
theorem t52112_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,2,9,5,0,3] [] [] t52112 = true := by
  decide +kernel
def t52111 : CertTree := (.conflictDup 0 3 4 7)
theorem t52111_ok : checkTreeNode 12 85 10 [1,6,8,0,4,9,2,0,5,0,3] [] [] t52111 = true := by
  decide +kernel
def t52110 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t52110_ok : checkTreeNode 12 85 10 [1,6,8,9,4,0,2,0,5,0,3] [] [] t52110 = true := by
  decide +kernel
def t52109 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t52109_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,2,0,5,0,3] [9] [] t52109 = true := by
  decide +kernel
def t52108 : CertTree := (.branch false t88029 [(3,t88030),(5,t88031),(7,t88032),(8,t88033)])
theorem t52108_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,2,0,0,6,3] [] [] t52108 = true := by
  dsimp only [t52108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88029_ok,t88030_ok,t88031_ok,t88032_ok,t88033_ok]
  decide +kernel
def t52107 : CertTree := (.conflictDup 0 3 9 11)
theorem t52107_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,2,0,8,9,3] [] [] t52107 = true := by
  decide +kernel
def t52106 : CertTree := (.conflictDup 1 3 6 8)
theorem t52106_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,2,9,8,0,3] [] [] t52106 = true := by
  decide +kernel
def t52105 : CertTree := (.conflictDup 1 3 5 7)
theorem t52105_ok : checkTreeNode 12 85 10 [1,6,5,0,4,9,2,0,8,0,3] [] [] t52105 = true := by
  decide +kernel
def t52104 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t52104_ok : checkTreeNode 12 85 10 [1,6,5,9,4,0,2,0,8,0,3] [] [] t52104 = true := by
  decide +kernel
def t52103 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t52103_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,2,0,8,0,3] [9] [] t52103 = true := by
  decide +kernel
def t52102 : CertTree := (.dual 10001 [(526,p 0x992628f2c518828c2),(527,p 0x88e628d2c418820c2),(526,p 0x78c628b1c318818c2)] [])
theorem t52102_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,2,9,8,7,3] [] [] t52102 = true := by
  decide +kernel
def t52101 : CertTree := (.conflictDup 4 7 8 10)
theorem t52101_ok : checkTreeNode 12 85 10 [1,5,0,0,4,9,2,0,8,7,3] [] [] t52101 = true := by
  decide +kernel
def t52100 : CertTree := (.advance 9 11 t88028)
theorem t52100_ok : checkTreeNode 12 85 10 [1,5,0,9,4,0,2,0,8,7,3] [] [] t52100 = true := by
  dsimp only [t52100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88028_ok]
  decide +kernel
def t52099 : CertTree := (.conflictDup 0 3 8 10)
theorem t52099_ok : checkTreeNode 12 85 10 [1,5,9,0,4,0,2,0,8,7,3] [] [] t52099 = true := by
  decide +kernel
def t52098 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t52098_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,2,0,8,7,3] [9] [] t52098 = true := by
  decide +kernel
def t52097 : CertTree := (.advance 9 11 t88027)
theorem t52097_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,2,0,9,7,3] [] [] t52097 = true := by
  dsimp only [t52097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88027_ok]
  decide +kernel
def t52096 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t52096_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,2,9,0,7,3] [] [] t52096 = true := by
  decide +kernel
def t52095 : CertTree := (.dual 9999 [(476,p 0x5d72d0716830a41442083c718838c2),(476,p 0x1744841c420c1c318818c2),(477,p 0xba2420e1c318818c2)] [])
theorem t52095_ok : checkTreeNode 12 85 10 [1,5,0,8,4,9,2,0,0,7,3] [] [] t52095 = true := by
  decide +kernel
def t52094 : CertTree := (.dual 10001 [(241,p 0x175c941c88e62873103986),(964,p 0xbae4a0e4473143188),(60,p 0xbaa4a0e4473143188),(181,p 0xba6420e4473143188),(120,p 0x5d121071e318a),(121,p 0x1344841c398c)] [])
theorem t52094_ok : checkTreeNode 12 85 10 [1,5,9,8,4,0,2,0,0,7,3] [] [] t52094 = true := by
  decide +kernel
def t52093 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t52093_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,2,0,0,7,3] [9] [] t52093 = true := by
  decide +kernel
def t52092 : CertTree := (.advance 9 11 t88026)
theorem t52092_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,2,0,9,7,3] [] [] t52092 = true := by
  dsimp only [t52092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88026_ok]
  decide +kernel
def t52091 : CertTree := (.advance 9 11 t88025)
theorem t52091_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,2,9,0,7,3] [] [] t52091 = true := by
  dsimp only [t52091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88025_ok]
  decide +kernel
def t52090 : CertTree := (.conflictDup 1 3 4 6)
theorem t52090_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,2,0,0,7,3] [] [] t52090 = true := by
  decide +kernel
def t52089 : CertTree := (.conflictDup 1 3 3 5)
theorem t52089_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,2,0,0,7,3] [] [] t52089 = true := by
  decide +kernel
def t52088 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t52088_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,2,0,0,7,3] [9] [] t52088 = true := by
  decide +kernel
def t52087 : CertTree := (.conflictDup 6 8 9 11)
theorem t52087_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,2,9,7,8,3] [] [] t52087 = true := by
  decide +kernel
def t52086 : CertTree := (.conflictDup 5 7 9 11)
theorem t52086_ok : checkTreeNode 12 85 10 [1,5,0,0,4,9,2,0,7,8,3] [] [] t52086 = true := by
  decide +kernel
def t52085 : CertTree := (.branch false t88021 [(2,t88022),(5,t88023),(7,t88024)])
theorem t52085_ok : checkTreeNode 12 85 10 [1,5,0,9,4,0,2,0,7,8,3] [] [] t52085 = true := by
  dsimp only [t52085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88021_ok,t88022_ok,t88023_ok,t88024_ok]
  decide +kernel
def t52084 : CertTree := (.conflictDup 0 3 8 10)
theorem t52084_ok : checkTreeNode 12 85 10 [1,5,9,0,4,0,2,0,7,8,3] [] [] t52084 = true := by
  decide +kernel
def t52083 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t52083_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,2,0,7,8,3] [9] [] t52083 = true := by
  decide +kernel
def t52082 : CertTree := (.conflictDup 3 5 9 11)
theorem t52082_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,2,0,7,9,3] [] [] t52082 = true := by
  decide +kernel
def t52081 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t52081_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,2,9,7,0,3] [] [] t52081 = true := by
  decide +kernel
def t52080 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t52080_ok : checkTreeNode 12 85 10 [1,5,0,8,4,9,2,0,7,0,3] [] [] t52080 = true := by
  decide +kernel
def t52079 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t52079_ok : checkTreeNode 12 85 10 [1,5,9,8,4,0,2,0,7,0,3] [] [] t52079 = true := by
  decide +kernel
def t52078 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52078_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,2,0,7,0,3] [9] [] t52078 = true := by
  decide +kernel
def t52077 : CertTree := (.branch false t88017 [(3,t88018),(5,t88019),(7,t88020)])
theorem t52077_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,2,0,7,9,3] [] [] t52077 = true := by
  dsimp only [t52077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88017_ok,t88018_ok,t88019_ok,t88020_ok]
  decide +kernel
def t52076 : CertTree := (.dual 41 [(4,p 0xb96a48b5205a8e4c831478a41852082902),(1,p 0x5a944473142108)] [])
theorem t52076_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,2,9,7,0,3] [] [] t52076 = true := by
  decide +kernel
def t52075 : CertTree := (.conflictDup 1 3 4 6)
theorem t52075_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,2,0,7,0,3] [] [] t52075 = true := by
  decide +kernel
def t52074 : CertTree := (.conflictDup 1 3 3 5)
theorem t52074_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,2,0,7,0,3] [] [] t52074 = true := by
  decide +kernel
def t52073 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t52073_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,2,0,7,0,3] [9] [] t52073 = true := by
  decide +kernel
def t52072 : CertTree := (.branch false t88012 [(2,t88013),(3,t88014),(5,t88015),(8,t88016)])
theorem t52072_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,2,7,0,8,3] [] [] t52072 = true := by
  dsimp only [t52072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88012_ok,t88013_ok,t88014_ok,t88015_ok,t88016_ok]
  decide +kernel
def t52071 : CertTree := (.branch false t88008 [(2,t88009),(5,t88010),(7,t88011)])
theorem t52071_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,2,0,8,9,3] [] [] t52071 = true := by
  dsimp only [t52071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88008_ok,t88009_ok,t88010_ok,t88011_ok]
  decide +kernel
def t52070 : CertTree := (.conflictDup 3 5 6 8)
theorem t52070_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,2,9,8,0,3] [] [] t52070 = true := by
  decide +kernel
def t52069 : CertTree := (.conflictDup 3 5 5 7)
theorem t52069_ok : checkTreeNode 12 85 10 [1,5,0,7,4,9,2,0,8,0,3] [] [] t52069 = true := by
  decide +kernel
def t52068 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t52068_ok : checkTreeNode 12 85 10 [1,5,9,7,4,0,2,0,8,0,3] [] [] t52068 = true := by
  decide +kernel
def t52067 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52067_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,2,0,8,0,3] [9] [] t52067 = true := by
  decide +kernel
def t52066 : CertTree := (.branch false t88004 [(3,t88005),(5,t88006),(7,t88007)])
theorem t52066_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,0,9,8,3] [] [] t52066 = true := by
  dsimp only [t52066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88004_ok,t88005_ok,t88006_ok,t88007_ok]
  decide +kernel
def t52065 : CertTree := (.conflictDup 6 8 9 11)
theorem t52065_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,9,0,8,3] [] [] t52065 = true := by
  decide +kernel
def t52064 : CertTree := (.conflictDup 5 7 9 11)
theorem t52064_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,2,0,0,8,3] [] [] t52064 = true := by
  decide +kernel
def t52063 : CertTree := (.conflictDup 0 3 3 5)
theorem t52063_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,2,0,0,8,3] [] [] t52063 = true := by
  decide +kernel
def t52062 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t52062_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,0,0,8,3] [9] [] t52062 = true := by
  decide +kernel
def t52061 : CertTree := (.conflictDup 1 3 9 11)
theorem t52061_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,0,8,9,3] [] [] t52061 = true := by
  decide +kernel
def t52060 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831468a41852082902),(834,p 0xb96a48f1cc5162106)] [])
theorem t52060_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,9,8,0,3] [] [] t52060 = true := by
  decide +kernel
def t52059 : CertTree := (.conflictDup 0 3 4 6)
theorem t52059_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,2,0,8,0,3] [] [] t52059 = true := by
  decide +kernel
def t52058 : CertTree := (.conflictDup 0 3 3 5)
theorem t52058_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,2,0,8,0,3] [] [] t52058 = true := by
  decide +kernel
def t52057 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t52057_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,0,8,0,3] [9] [] t52057 = true := by
  decide +kernel
def t52056 : CertTree := (.conflictDup 1 3 9 11)
theorem t52056_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,8,0,9,3] [] [] t52056 = true := by
  decide +kernel
def t52055 : CertTree := (.dual 41 [(4,p 0xb96a48b5205a8e4c831478a41852082902),(1,p 0x5a944473142108)] [])
theorem t52055_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,8,9,0,3] [] [] t52055 = true := by
  decide +kernel
def t52054 : CertTree := (.conflictDup 0 3 4 6)
theorem t52054_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,2,8,0,0,3] [] [] t52054 = true := by
  decide +kernel
def t52053 : CertTree := (.conflictDup 0 3 3 5)
theorem t52053_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,2,8,0,0,3] [] [] t52053 = true := by
  decide +kernel
def t52052 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t52052_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,2,8,0,0,3] [9] [] t52052 = true := by
  decide +kernel
def t27449 : CertTree := (.advance 9 11 t52124)
theorem t27449_ok : checkTreeNode 12 85 9 [1,7,0,0,4,0,2,0,5,6,3] [] [] t27449 = true := by
  dsimp only [t27449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52124_ok]
  decide +kernel
def t27448 : CertTree := (.branch false t52119 [(2,t52120),(3,t52121),(5,t52122),(7,t52123)])
theorem t27448_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,2,0,5,8,3] [] [] t27448 = true := by
  dsimp only [t27448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52119_ok,t52120_ok,t52121_ok,t52122_ok,t52123_ok]
  decide +kernel
def t27447 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t27447_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,2,8,5,0,3] [] [] t27447 = true := by
  decide +kernel
def t27446 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682933c718838c2),(1250,p 0x5cb524890838b1c318818c2)] [])
theorem t27446_ok : checkTreeNode 12 85 9 [1,6,0,0,4,8,2,0,5,0,3] [] [] t27446 = true := by
  decide +kernel
def t27445 : CertTree := (.branch false t52114 [(2,t52115),(5,t52116),(7,t52117),(9,t52118)])
theorem t27445_ok : checkTreeNode 12 85 9 [1,6,0,8,4,0,2,0,5,0,3] [] [] t27445 = true := by
  dsimp only [t27445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52114_ok,t52115_ok,t52116_ok,t52117_ok,t52118_ok]
  decide +kernel
def t27444 : CertTree := (.branch false t52109 [(3,t52110),(5,t52111),(7,t52112),(9,t52113)])
theorem t27444_ok : checkTreeNode 12 85 9 [1,6,8,0,4,0,2,0,5,0,3] [] [] t27444 = true := by
  dsimp only [t27444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52109_ok,t52110_ok,t52111_ok,t52112_ok,t52113_ok]
  decide +kernel
def t27443 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27443_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,2,0,5,0,3] [8] [] t27443 = true := by
  decide +kernel
def t27442 : CertTree := (.advance 9 11 t52108)
theorem t27442_ok : checkTreeNode 12 85 9 [1,7,5,0,4,0,2,0,0,6,3] [] [] t27442 = true := by
  dsimp only [t27442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52108_ok]
  decide +kernel
def t27441 : CertTree := (.conflictDup 1 3 9 11)
theorem t27441_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,2,0,0,8,3] [] [] t27441 = true := by
  decide +kernel
def t27440 : CertTree := (.branch false t52103 [(3,t52104),(5,t52105),(7,t52106),(9,t52107)])
theorem t27440_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,2,0,8,0,3] [] [] t27440 = true := by
  dsimp only [t27440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52103_ok,t52104_ok,t52105_ok,t52106_ok,t52107_ok]
  decide +kernel
def t27439 : CertTree := (.dual 10000 [(909,p 0x175cb4a05a4e4c831478a41852082902),(909,p 0xb9294873182108),(455,p 0x5a94)] [])
theorem t27439_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,2,8,0,0,3] [] [] t27439 = true := by
  decide +kernel
def t27438 : CertTree := (.conflictDup 0 3 4 6)
theorem t27438_ok : checkTreeNode 12 85 9 [1,6,5,0,4,8,2,0,0,0,3] [] [] t27438 = true := by
  decide +kernel
def t27437 : CertTree := (.conflictDup 0 3 3 5)
theorem t27437_ok : checkTreeNode 12 85 9 [1,6,5,8,4,0,2,0,0,0,3] [] [] t27437 = true := by
  decide +kernel
def t27436 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t27436_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,2,0,0,0,3] [8] [] t27436 = true := by
  decide +kernel
def t27435 : CertTree := (.branch false t52098 [(2,t52099),(3,t52100),(5,t52101),(7,t52102)])
theorem t27435_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,0,8,7,3] [] [] t27435 = true := by
  dsimp only [t27435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52098_ok,t52099_ok,t52100_ok,t52101_ok,t52102_ok]
  decide +kernel
def t27434 : CertTree := (.conflictDup 6 8 9 11)
theorem t27434_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,8,0,7,3] [] [] t27434 = true := by
  decide +kernel
def t27433 : CertTree := (.conflictDup 5 7 9 11)
theorem t27433_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,2,0,0,7,3] [] [] t27433 = true := by
  decide +kernel
def t27432 : CertTree := (.branch false t52093 [(2,t52094),(5,t52095),(7,t52096),(8,t52097)])
theorem t27432_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,2,0,0,7,3] [] [] t27432 = true := by
  dsimp only [t27432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52093_ok,t52094_ok,t52095_ok,t52096_ok,t52097_ok]
  decide +kernel
def t27431 : CertTree := (.branch false t52088 [(3,t52089),(5,t52090),(7,t52091),(8,t52092)])
theorem t27431_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,2,0,0,7,3] [] [] t27431 = true := by
  dsimp only [t27431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52088_ok,t52089_ok,t52090_ok,t52091_ok,t52092_ok]
  decide +kernel
def t27430 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t27430_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,0,0,7,3] [8] [] t27430 = true := by
  decide +kernel
def t27429 : CertTree := (.branch false t52083 [(2,t52084),(3,t52085),(5,t52086),(7,t52087)])
theorem t27429_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,0,7,8,3] [] [] t27429 = true := by
  dsimp only [t27429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52083_ok,t52084_ok,t52085_ok,t52086_ok,t52087_ok]
  decide +kernel
def t27428 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t27428_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,8,7,0,3] [] [] t27428 = true := by
  decide +kernel
def t27427 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682933c718838c2),(1250,p 0x5cb524890838b1c318818c2)] [])
theorem t27427_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,2,0,7,0,3] [] [] t27427 = true := by
  decide +kernel
def t27426 : CertTree := (.branch false t52078 [(2,t52079),(5,t52080),(7,t52081),(9,t52082)])
theorem t27426_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,2,0,7,0,3] [] [] t27426 = true := by
  dsimp only [t27426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52078_ok,t52079_ok,t52080_ok,t52081_ok,t52082_ok]
  decide +kernel
def t27425 : CertTree := (.branch false t52073 [(3,t52074),(5,t52075),(7,t52076),(9,t52077)])
theorem t27425_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,2,0,7,0,3] [] [] t27425 = true := by
  dsimp only [t27425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52073_ok,t52074_ok,t52075_ok,t52076_ok,t52077_ok]
  decide +kernel
def t27424 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27424_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,0,7,0,3] [8] [] t27424 = true := by
  decide +kernel
def t27423 : CertTree := (.advance 6 8 t52072)
theorem t27423_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,7,0,8,3] [] [] t27423 = true := by
  dsimp only [t27423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52072_ok]
  decide +kernel
def t27422 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t27422_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,7,8,0,3] [] [] t27422 = true := by
  decide +kernel
def t27421 : CertTree := (.dual 10006 [(364,p 0x175cb4a05a4e2d2616929344718838c2),(545,p 0x5d5252812938b1c318818c2),(2000,p 0x1725291218c6)] [])
theorem t27421_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,2,7,0,0,3] [] [] t27421 = true := by
  decide +kernel
def t27420 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27420_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,2,7,0,0,3] [] [] t27420 = true := by
  decide +kernel
def t27419 : CertTree := (.dual 10002 [(968,p 0x175cb4a05a4e4c831478a41852082902),(322,p 0x2e4a523c73142108),(1613,p 0x5294)] [])
theorem t27419_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,2,7,0,0,3] [] [] t27419 = true := by
  decide +kernel
def t27418 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t27418_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,2,7,0,0,3] [8] [] t27418 = true := by
  decide +kernel
def t27417 : CertTree := (.conflictDup 3 5 9 11)
theorem t27417_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,2,0,0,8,3] [] [] t27417 = true := by
  decide +kernel
def t27416 : CertTree := (.branch false t52067 [(2,t52068),(5,t52069),(7,t52070),(9,t52071)])
theorem t27416_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,2,0,8,0,3] [] [] t27416 = true := by
  dsimp only [t27416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52067_ok,t52068_ok,t52069_ok,t52070_ok,t52071_ok]
  decide +kernel
def t27415 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27415_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,2,8,0,0,3] [] [] t27415 = true := by
  decide +kernel
def t27414 : CertTree := (.dual 10006 [(541,p 0x175d72d071683094144a083c718838c2),(270,p 0x5d74c941c420c2c418820c2),(1081,p 0x2a4a52)] [])
theorem t27414_ok : checkTreeNode 12 85 9 [1,5,0,7,4,8,2,0,0,0,3] [] [] t27414 = true := by
  decide +kernel
def t27413 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t27413_ok : checkTreeNode 12 85 9 [1,5,8,7,4,0,2,0,0,0,3] [] [] t27413 = true := by
  decide +kernel
def t27412 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t27412_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,2,0,0,0,3] [8] [] t27412 = true := by
  decide +kernel
def t27411 : CertTree := (.branch false t52062 [(3,t52063),(5,t52064),(7,t52065),(8,t52066)])
theorem t27411_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,2,0,0,8,3] [] [] t27411 = true := by
  dsimp only [t27411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52062_ok,t52063_ok,t52064_ok,t52065_ok,t52066_ok]
  decide +kernel
def t27410 : CertTree := (.branch false t52057 [(3,t52058),(5,t52059),(7,t52060),(9,t52061)])
theorem t27410_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,2,0,8,0,3] [] [] t27410 = true := by
  dsimp only [t27410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52057_ok,t52058_ok,t52059_ok,t52060_ok,t52061_ok]
  decide +kernel
def t27409 : CertTree := (.branch false t52052 [(3,t52053),(5,t52054),(8,t52055),(9,t52056)])
theorem t27409_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,2,8,0,0,3] [] [] t27409 = true := by
  dsimp only [t27409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52052_ok,t52053_ok,t52054_ok,t52055_ok,t52056_ok]
  decide +kernel
def t27408 : CertTree := (.conflictDup 1 3 4 6)
theorem t27408_ok : checkTreeNode 12 85 9 [1,5,7,0,4,8,2,0,0,0,3] [] [] t27408 = true := by
  decide +kernel
def t27407 : CertTree := (.conflictDup 1 3 3 5)
theorem t27407_ok : checkTreeNode 12 85 9 [1,5,7,8,4,0,2,0,0,0,3] [] [] t27407 = true := by
  decide +kernel
def t27406 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t27406_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,2,0,0,0,3] [8] [] t27406 = true := by
  decide +kernel
def t13771 : CertTree := (.conflictDup 6 8 9 11)
theorem t13771_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,2,7,5,6,3] [] [] t13771 = true := by
  decide +kernel
def t13770 : CertTree := (.conflictDup 5 7 9 11)
theorem t13770_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,2,0,5,6,3] [] [] t13770 = true := by
  decide +kernel
def t13769 : CertTree := (.conflictDup 3 5 8 10)
theorem t13769_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,2,0,5,6,3] [] [] t13769 = true := by
  decide +kernel
def t13768 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13768_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,2,0,5,6,3] [] [] t13768 = true := by
  decide +kernel
def t13767 : CertTree := (.advance 0 2 t27449)
theorem t13767_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,2,0,5,6,3] [] [] t13767 = true := by
  dsimp only [t13767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27449_ok]
  decide +kernel
def t13766 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13766_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,2,0,5,6,3] [7] [] t13766 = true := by
  decide +kernel
def t13765 : CertTree := (.branch false t27443 [(2,t27444),(3,t27445),(5,t27446),(7,t27447),(9,t27448)])
theorem t13765_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,2,0,5,0,3] [] [] t13765 = true := by
  dsimp only [t13765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27443_ok,t27444_ok,t27445_ok,t27446_ok,t27447_ok,t27448_ok]
  decide +kernel
def t13764 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13764_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,2,0,7,6,3] [] [] t13764 = true := by
  decide +kernel
def t13763 : CertTree := (.conflictDup 6 8 9 11)
theorem t13763_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,2,7,0,6,3] [] [] t13763 = true := by
  decide +kernel
def t13762 : CertTree := (.conflictDup 5 7 9 11)
theorem t13762_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,2,0,0,6,3] [] [] t13762 = true := by
  decide +kernel
def t13761 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t13761_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,2,0,0,6,3] [] [] t13761 = true := by
  decide +kernel
def t13760 : CertTree := (.advance 0 2 t27442)
theorem t13760_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,2,0,0,6,3] [] [] t13760 = true := by
  dsimp only [t13760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27442_ok]
  decide +kernel
def t13759 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13759_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,2,0,0,6,3] [7] [] t13759 = true := by
  decide +kernel
def t13758 : CertTree := (.branch false t27436 [(3,t27437),(5,t27438),(7,t27439),(8,t27440),(9,t27441)])
theorem t13758_ok : checkTreeNode 12 85 8 [1,6,5,0,4,0,2,0,0,0,3] [] [] t13758 = true := by
  dsimp only [t13758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27436_ok,t27437_ok,t27438_ok,t27439_ok,t27440_ok,t27441_ok]
  decide +kernel
def t13757 : CertTree := (.branch false t27430 [(2,t27431),(3,t27432),(5,t27433),(7,t27434),(8,t27435)])
theorem t13757_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,2,0,0,7,3] [] [] t13757 = true := by
  dsimp only [t13757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27430_ok,t27431_ok,t27432_ok,t27433_ok,t27434_ok,t27435_ok]
  decide +kernel
def t13756 : CertTree := (.branch false t27424 [(2,t27425),(3,t27426),(5,t27427),(7,t27428),(9,t27429)])
theorem t13756_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,2,0,7,0,3] [] [] t13756 = true := by
  dsimp only [t13756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27424_ok,t27425_ok,t27426_ok,t27427_ok,t27428_ok,t27429_ok]
  decide +kernel
def t13755 : CertTree := (.branch false t27418 [(2,t27419),(3,t27420),(5,t27421),(8,t27422),(9,t27423)])
theorem t13755_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,2,7,0,0,3] [] [] t13755 = true := by
  dsimp only [t13755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27418_ok,t27419_ok,t27420_ok,t27421_ok,t27422_ok,t27423_ok]
  decide +kernel
def t13754 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t13754_ok : checkTreeNode 12 85 8 [1,5,0,0,4,7,2,0,0,0,3] [] [] t13754 = true := by
  decide +kernel
def t13753 : CertTree := (.branch false t27412 [(2,t27413),(5,t27414),(7,t27415),(8,t27416),(9,t27417)])
theorem t13753_ok : checkTreeNode 12 85 8 [1,5,0,7,4,0,2,0,0,0,3] [] [] t13753 = true := by
  dsimp only [t13753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27412_ok,t27413_ok,t27414_ok,t27415_ok,t27416_ok,t27417_ok]
  decide +kernel
def t13752 : CertTree := (.branch false t27406 [(3,t27407),(5,t27408),(7,t27409),(8,t27410),(9,t27411)])
theorem t13752_ok : checkTreeNode 12 85 8 [1,5,7,0,4,0,2,0,0,0,3] [] [] t13752 = true := by
  dsimp only [t13752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27406_ok,t27407_ok,t27408_ok,t27409_ok,t27410_ok,t27411_ok]
  decide +kernel
def t13751 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t13751_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,2,0,0,0,3] [7] [] t13751 = true := by
  decide +kernel
def t6224 : CertTree := (.branch false t13766 [(1,t13767),(2,t13768),(3,t13769),(5,t13770),(7,t13771)])
theorem t6224_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,0,5,6,3] [] [] t6224 = true := by
  dsimp only [t6224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13766_ok,t13767_ok,t13768_ok,t13769_ok,t13770_ok,t13771_ok]
  decide +kernel
def t6223 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6223_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,6,5,0,3] [] [] t6223 = true := by
  decide +kernel
def t6222 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6222_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,2,0,5,0,3] [] [] t6222 = true := by
  decide +kernel
def t6221 : CertTree := (.dual 10000 [(909,p 0x2e5a925cb41c99062873107962882),(1364,p 0x2d4a0a1082)] [])
theorem t6221_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,2,0,5,0,3] [] [] t6221 = true := by
  decide +kernel
def t6220 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6220_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,2,0,5,0,3] [] [] t6220 = true := by
  decide +kernel
def t6219 : CertTree := (.advance 0 2 t13765)
theorem t6219_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,2,0,5,0,3] [] [] t6219 = true := by
  dsimp only [t6219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13765_ok]
  decide +kernel
def t6218 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6218_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,0,5,0,3] [6] [] t6218 = true := by
  decide +kernel
def t6217 : CertTree := (.branch false t13759 [(1,t13760),(3,t13761),(5,t13762),(7,t13763),(8,t13764)])
theorem t6217_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,2,0,0,6,3] [] [] t6217 = true := by
  dsimp only [t6217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13759_ok,t13760_ok,t13761_ok,t13762_ok,t13763_ok,t13764_ok]
  decide +kernel
def t6216 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6216_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,2,0,6,0,3] [] [] t6216 = true := by
  decide +kernel
def t6215 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t6215_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,2,6,0,0,3] [] [] t6215 = true := by
  decide +kernel
def t6214 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0614829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t6214_ok : checkTreeNode 12 85 7 [1,0,5,0,4,6,2,0,0,0,3] [] [] t6214 = true := by
  decide +kernel
def t6213 : CertTree := (.dual 10000 [(106,p 0x2ebae5a0e5cb314418820c31e3882),(639,p 0x175d72d0722418a1cc4162882),(851,p 0xbae890838f18c50e1882),(106,p 0x1725290a1082)] [])
theorem t6213_ok : checkTreeNode 12 85 7 [1,0,5,6,4,0,2,0,0,0,3] [] [] t6213 = true := by
  decide +kernel
def t6212 : CertTree := (.advance 0 2 t13758)
theorem t6212_ok : checkTreeNode 12 85 7 [1,6,5,0,4,0,2,0,0,0,3] [] [] t6212 = true := by
  dsimp only [t6212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13758_ok]
  decide +kernel
def t6211 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6211_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,2,0,0,0,3] [6] [] t6211 = true := by
  decide +kernel
def t6210 : CertTree := (.branch false t13751 [(2,t13752),(3,t13753),(5,t13754),(7,t13755),(8,t13756),(9,t13757)])
theorem t6210_ok : checkTreeNode 12 85 7 [1,5,0,0,4,0,2,0,0,0,3] [] [] t6210 = true := by
  dsimp only [t6210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13751_ok,t13752_ok,t13753_ok,t13754_ok,t13755_ok,t13756_ok,t13757_ok]
  decide +kernel
def t2307 : CertTree := (.branch false t6218 [(1,t6219),(2,t6220),(3,t6221),(5,t6222),(7,t6223),(9,t6224)])
theorem t2307_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,2,0,5,0,3] [] [] t2307 = true := by
  dsimp only [t2307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6218_ok,t6219_ok,t6220_ok,t6221_ok,t6222_ok,t6223_ok,t6224_ok]
  decide +kernel
def t2306 : CertTree := (.dual 10000 [(310,p 0x5d72d2816939324c5226962882),(266,p 0x5d72d2816939324c5225962882),(311,p 0x5d72d2816939320c51e5962882),(55,p 0x5d72d2814939120c51658e1882),(11,p 0x2ea92941120c51638e1882),(78,p 0x2e4a5234631438e1882),(1164,p 0xb52838a1082)] [])
theorem t2306_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,2,5,0,0,3] [] [] t2306 = true := by
  decide +kernel
def t2305 : CertTree := (.dual 10003 [(365,p 0x5d75cb41c5a0c29052279a3082),(208,p 0x5d75c941c4a0c21051e69a3082),(104,p 0x2eba6420e21061a48e1882),(469,p 0x5d725081a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t2305_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,2,0,0,0,3] [] [] t2305 = true := by
  decide +kernel
def t2304 : CertTree := (.dual 10002 [(370,p 0x5d75cb41c99062883107962882),(124,p 0x5d75cb41c89062883107962882),(370,p 0x5d75cb41c89062873106962882),(124,p 0x5d74c941c78e62873105922082),(61,p 0x2e52521cc60a1082),(1111,p 0x1725290a1082)] [])
theorem t2304_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,2,0,0,0,3] [] [] t2304 = true := by
  decide +kernel
def t2303 : CertTree := (.branch false t6211 [(1,t6212),(3,t6213),(5,t6214),(7,t6215),(8,t6216),(9,t6217)])
theorem t2303_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,2,0,0,0,3] [] [] t2303 = true := by
  dsimp only [t2303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6211_ok,t6212_ok,t6213_ok,t6214_ok,t6215_ok,t6216_ok,t6217_ok]
  decide +kernel
def t2302 : CertTree := (.advance 0 2 t6210)
theorem t2302_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,2,0,0,0,3] [] [] t2302 = true := by
  dsimp only [t2302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6210_ok]
  decide +kernel
end Pure12L85
