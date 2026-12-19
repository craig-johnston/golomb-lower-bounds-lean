import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210433 : CertTree := (.conflictDup 5 8 8 11)
theorem t210433_ok : checkTreeNode 12 85 17 [1,8,6,13,12,10,7,4,16,2,3] [] [] t210433 = true := by
  decide +kernel
def t210432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210432_ok : checkTreeNode 12 85 17 [1,8,6,13,12,10,7,4,0,2,3] [16] [] t210432 = true := by
  decide +kernel
def t210431 : CertTree := (.conflictDup 5 8 8 11)
theorem t210431_ok : checkTreeNode 12 85 17 [1,8,6,12,13,10,7,4,16,2,3] [] [] t210431 = true := by
  decide +kernel
def t210430 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210430_ok : checkTreeNode 12 85 17 [1,8,6,12,13,10,7,4,0,2,3] [16] [] t210430 = true := by
  decide +kernel
def t210429 : CertTree := (.conflictDup 2 4 8 10)
theorem t210429_ok : checkTreeNode 12 85 17 [1,8,6,12,10,13,7,4,16,2,3] [] [] t210429 = true := by
  decide +kernel
def t210428 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210428_ok : checkTreeNode 12 85 17 [1,8,6,12,10,13,7,4,0,2,3] [16] [] t210428 = true := by
  decide +kernel
def t210427 : CertTree := (.conflictDup 2 4 8 10)
theorem t210427_ok : checkTreeNode 12 85 17 [1,7,6,12,10,9,11,4,16,2,3] [] [] t210427 = true := by
  decide +kernel
def t210426 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210426_ok : checkTreeNode 12 85 17 [1,7,6,12,10,9,11,4,0,2,3] [16] [] t210426 = true := by
  decide +kernel
def t208910 : CertTree := (.branch false t210432 [(8,t210433)])
theorem t208910_ok : checkTreeNode 12 85 16 [1,8,6,13,12,10,7,4,0,2,3] [] [] t208910 = true := by
  dsimp only [t208910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210432_ok,t210433_ok]
  decide +kernel
def t208909 : CertTree := (.branch false t210430 [(8,t210431)])
theorem t208909_ok : checkTreeNode 12 85 16 [1,8,6,12,13,10,7,4,0,2,3] [] [] t208909 = true := by
  dsimp only [t208909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210430_ok,t210431_ok]
  decide +kernel
def t208908 : CertTree := (.branch false t210428 [(8,t210429)])
theorem t208908_ok : checkTreeNode 12 85 16 [1,8,6,12,10,13,7,4,0,2,3] [] [] t208908 = true := by
  dsimp only [t208908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210428_ok,t210429_ok]
  decide +kernel
def t208907 : CertTree := (.branch false t210426 [(8,t210427)])
theorem t208907_ok : checkTreeNode 12 85 16 [1,7,6,12,10,9,11,4,0,2,3] [] [] t208907 = true := by
  dsimp only [t208907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210426_ok,t210427_ok]
  decide +kernel
def t203983 : CertTree := (.advance 0 3 t208910)
theorem t203983_ok : checkTreeNode 12 85 15 [1,8,6,13,12,10,7,4,0,2,3] [] [] t203983 = true := by
  dsimp only [t203983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208910_ok]
  decide +kernel
def t203982 : CertTree := (.advance 0 3 t208909)
theorem t203982_ok : checkTreeNode 12 85 15 [1,8,6,12,13,10,7,4,0,2,3] [] [] t203982 = true := by
  dsimp only [t203982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208909_ok]
  decide +kernel
def t203981 : CertTree := (.advance 0 3 t208908)
theorem t203981_ok : checkTreeNode 12 85 15 [1,8,6,12,10,13,7,4,0,2,3] [] [] t203981 = true := by
  dsimp only [t203981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208908_ok]
  decide +kernel
def t203980 : CertTree := (.conflictDup 0 3 8 10)
theorem t203980_ok : checkTreeNode 12 85 15 [1,9,6,11,7,13,8,4,14,2,3] [] [] t203980 = true := by
  decide +kernel
def t203979 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203979_ok : checkTreeNode 12 85 15 [1,9,6,11,7,13,8,4,0,2,3] [14] [] t203979 = true := by
  decide +kernel
def t203978 : CertTree := (.conflictDup 0 3 8 10)
theorem t203978_ok : checkTreeNode 12 85 15 [1,9,6,7,11,0,8,4,14,2,3] [] [] t203978 = true := by
  decide +kernel
def t203977 : CertTree := (.conflictDup 1 4 5 7)
theorem t203977_ok : checkTreeNode 12 85 15 [1,9,6,7,11,14,8,4,0,2,3] [] [] t203977 = true := by
  decide +kernel
def t203976 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203976_ok : checkTreeNode 12 85 15 [1,9,6,7,11,0,8,4,0,2,3] [14] [] t203976 = true := by
  decide +kernel
def t203975 : CertTree := (.advance 6 8 t208907)
theorem t203975_ok : checkTreeNode 12 85 15 [1,7,6,12,10,9,11,4,0,2,3] [] [] t203975 = true := by
  dsimp only [t203975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208907_ok]
  decide +kernel
def t192070 : CertTree := (.conflictDup 1 3 8 10)
theorem t192070_ok : checkTreeNode 12 85 14 [1,9,6,0,8,12,7,4,13,2,3] [] [] t192070 = true := by
  decide +kernel
def t192069 : CertTree := (.conflictDup 2 4 5 7)
theorem t192069_ok : checkTreeNode 12 85 14 [1,9,6,13,8,12,7,4,0,2,3] [] [] t192069 = true := by
  decide +kernel
def t192068 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192068_ok : checkTreeNode 12 85 14 [1,9,6,0,8,12,7,4,0,2,3] [13] [] t192068 = true := by
  decide +kernel
def t192067 : CertTree := (.conflictDup 2 4 8 11)
theorem t192067_ok : checkTreeNode 12 85 14 [1,9,6,12,8,0,7,4,13,2,3] [] [] t192067 = true := by
  decide +kernel
def t192066 : CertTree := (.conflictDup 3 5 5 7)
theorem t192066_ok : checkTreeNode 12 85 14 [1,9,6,12,8,13,7,4,0,2,3] [] [] t192066 = true := by
  decide +kernel
def t192065 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192065_ok : checkTreeNode 12 85 14 [1,9,6,12,8,0,7,4,0,2,3] [13] [] t192065 = true := by
  decide +kernel
def t192064 : CertTree := (.conflictDup 1 3 8 10)
theorem t192064_ok : checkTreeNode 12 85 14 [1,9,6,8,12,0,7,4,13,2,3] [] [] t192064 = true := by
  decide +kernel
def t192063 : CertTree := (.conflictDup 0 4 5 8)
theorem t192063_ok : checkTreeNode 12 85 14 [1,9,6,8,12,13,7,4,0,2,3] [] [] t192063 = true := by
  decide +kernel
def t192062 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192062_ok : checkTreeNode 12 85 14 [1,9,6,8,12,0,7,4,0,2,3] [13] [] t192062 = true := by
  decide +kernel
def t192061 : CertTree := (.conflictDup 0 3 8 10)
theorem t192061_ok : checkTreeNode 12 85 14 [1,8,6,0,12,10,7,4,13,2,3] [] [] t192061 = true := by
  decide +kernel
def t192060 : CertTree := (.advance 1 3 t203983)
theorem t192060_ok : checkTreeNode 12 85 14 [1,8,6,13,12,10,7,4,0,2,3] [] [] t192060 = true := by
  dsimp only [t192060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203983_ok]
  decide +kernel
def t192059 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192059_ok : checkTreeNode 12 85 14 [1,8,6,0,12,10,7,4,0,2,3] [13] [] t192059 = true := by
  decide +kernel
def t192058 : CertTree := (.conflictDup 2 4 8 11)
theorem t192058_ok : checkTreeNode 12 85 14 [1,8,6,12,0,10,7,4,13,2,3] [] [] t192058 = true := by
  decide +kernel
def t192057 : CertTree := (.advance 1 3 t203982)
theorem t192057_ok : checkTreeNode 12 85 14 [1,8,6,12,13,10,7,4,0,2,3] [] [] t192057 = true := by
  dsimp only [t192057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203982_ok]
  decide +kernel
def t192056 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192056_ok : checkTreeNode 12 85 14 [1,8,6,12,0,10,7,4,0,2,3] [13] [] t192056 = true := by
  decide +kernel
def t192055 : CertTree := (.conflictDup 0 3 8 10)
theorem t192055_ok : checkTreeNode 12 85 14 [1,8,6,0,10,12,7,4,13,2,3] [] [] t192055 = true := by
  decide +kernel
def t192054 : CertTree := (.conflictDup 3 5 5 8)
theorem t192054_ok : checkTreeNode 12 85 14 [1,8,6,13,10,12,7,4,0,2,3] [] [] t192054 = true := by
  decide +kernel
def t192053 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192053_ok : checkTreeNode 12 85 14 [1,8,6,0,10,12,7,4,0,2,3] [13] [] t192053 = true := by
  decide +kernel
def t192052 : CertTree := (.conflictDup 2 4 8 11)
theorem t192052_ok : checkTreeNode 12 85 14 [1,8,6,12,10,0,7,4,13,2,3] [] [] t192052 = true := by
  decide +kernel
def t192051 : CertTree := (.advance 1 3 t203981)
theorem t192051_ok : checkTreeNode 12 85 14 [1,8,6,12,10,13,7,4,0,2,3] [] [] t192051 = true := by
  dsimp only [t192051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203981_ok]
  decide +kernel
def t192050 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192050_ok : checkTreeNode 12 85 14 [1,8,6,12,10,0,7,4,0,2,3] [13] [] t192050 = true := by
  decide +kernel
def t192049 : CertTree := (.conflictDup 0 3 8 10)
theorem t192049_ok : checkTreeNode 12 85 14 [1,8,6,10,0,12,7,4,13,2,3] [] [] t192049 = true := by
  decide +kernel
def t192048 : CertTree := (.conflictDup 3 5 5 8)
theorem t192048_ok : checkTreeNode 12 85 14 [1,8,6,10,13,12,7,4,0,2,3] [] [] t192048 = true := by
  decide +kernel
def t192047 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192047_ok : checkTreeNode 12 85 14 [1,8,6,10,0,12,7,4,0,2,3] [13] [] t192047 = true := by
  decide +kernel
def t192046 : CertTree := (.conflictDup 0 3 8 10)
theorem t192046_ok : checkTreeNode 12 85 14 [1,8,6,10,12,0,7,4,13,2,3] [] [] t192046 = true := by
  decide +kernel
def t192045 : CertTree := (.conflictDup 1 4 5 8)
theorem t192045_ok : checkTreeNode 12 85 14 [1,8,6,10,12,13,7,4,0,2,3] [] [] t192045 = true := by
  decide +kernel
def t192044 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192044_ok : checkTreeNode 12 85 14 [1,8,6,10,12,0,7,4,0,2,3] [13] [] t192044 = true := by
  decide +kernel
def t192043 : CertTree := (.conflictDup 4 6 8 11)
theorem t192043_ok : checkTreeNode 12 85 14 [1,9,6,0,7,11,8,4,13,2,3] [] [] t192043 = true := by
  decide +kernel
def t192042 : CertTree := (.conflictDup 2 4 5 7)
theorem t192042_ok : checkTreeNode 12 85 14 [1,9,6,13,7,11,8,4,0,2,3] [] [] t192042 = true := by
  decide +kernel
def t192041 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192041_ok : checkTreeNode 12 85 14 [1,9,6,0,7,11,8,4,0,2,3] [13] [] t192041 = true := by
  decide +kernel
def t192040 : CertTree := (.conflictDup 3 5 8 11)
theorem t192040_ok : checkTreeNode 12 85 14 [1,9,6,11,7,0,8,4,13,2,3] [] [] t192040 = true := by
  decide +kernel
def t192039 : CertTree := (.branch false t203979 [(8,t203980)])
theorem t192039_ok : checkTreeNode 12 85 14 [1,9,6,11,7,13,8,4,0,2,3] [] [] t192039 = true := by
  dsimp only [t192039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203979_ok,t203980_ok]
  decide +kernel
def t192038 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192038_ok : checkTreeNode 12 85 14 [1,9,6,11,7,0,8,4,0,2,3] [13] [] t192038 = true := by
  decide +kernel
def t192037 : CertTree := (.branch false t203976 [(5,t203977),(8,t203978)])
theorem t192037_ok : checkTreeNode 12 85 14 [1,9,6,7,11,0,8,4,0,2,3] [] [] t192037 = true := by
  dsimp only [t192037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203976_ok,t203977_ok,t203978_ok]
  decide +kernel
def t192036 : CertTree := (.advance 0 3 t203975)
theorem t192036_ok : checkTreeNode 12 85 14 [1,7,6,12,10,9,11,4,0,2,3] [] [] t192036 = true := by
  dsimp only [t192036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203975_ok]
  decide +kernel
def t168048 : CertTree := (.conflictDup 0 3 7 9)
theorem t168048_ok : checkTreeNode 12 85 13 [1,9,6,0,8,0,7,4,12,2,3] [] [] t168048 = true := by
  decide +kernel
def t168047 : CertTree := (.branch false t192068 [(3,t192069),(8,t192070)])
theorem t168047_ok : checkTreeNode 12 85 13 [1,9,6,0,8,12,7,4,0,2,3] [] [] t168047 = true := by
  dsimp only [t168047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192068_ok,t192069_ok,t192070_ok]
  decide +kernel
def t168046 : CertTree := (.branch false t192065 [(5,t192066),(8,t192067)])
theorem t168046_ok : checkTreeNode 12 85 13 [1,9,6,12,8,0,7,4,0,2,3] [] [] t168046 = true := by
  dsimp only [t168046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192065_ok,t192066_ok,t192067_ok]
  decide +kernel
def t168045 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t168045_ok : checkTreeNode 12 85 13 [1,9,6,0,8,0,7,4,0,2,3] [12] [] t168045 = true := by
  decide +kernel
def t168044 : CertTree := (.conflictDup 2 4 8 10)
theorem t168044_ok : checkTreeNode 12 85 13 [1,9,6,8,0,0,7,4,12,2,3] [] [] t168044 = true := by
  decide +kernel
def t168043 : CertTree := (.conflictDup 1 4 5 8)
theorem t168043_ok : checkTreeNode 12 85 13 [1,9,6,8,0,12,7,4,0,2,3] [] [] t168043 = true := by
  decide +kernel
def t168042 : CertTree := (.branch false t192062 [(5,t192063),(8,t192064)])
theorem t168042_ok : checkTreeNode 12 85 13 [1,9,6,8,12,0,7,4,0,2,3] [] [] t168042 = true := by
  dsimp only [t168042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192062_ok,t192063_ok,t192064_ok]
  decide +kernel
def t168041 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t168041_ok : checkTreeNode 12 85 13 [1,9,6,8,0,0,7,4,0,2,3] [12] [] t168041 = true := by
  decide +kernel
def t168040 : CertTree := (.conflictDup 5 7 8 11)
theorem t168040_ok : checkTreeNode 12 85 13 [1,8,6,0,0,10,7,4,12,2,3] [] [] t168040 = true := by
  decide +kernel
def t168039 : CertTree := (.branch false t192059 [(3,t192060),(8,t192061)])
theorem t168039_ok : checkTreeNode 12 85 13 [1,8,6,0,12,10,7,4,0,2,3] [] [] t168039 = true := by
  dsimp only [t168039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192059_ok,t192060_ok,t192061_ok]
  decide +kernel
def t168038 : CertTree := (.branch false t192056 [(4,t192057),(8,t192058)])
theorem t168038_ok : checkTreeNode 12 85 13 [1,8,6,12,0,10,7,4,0,2,3] [] [] t168038 = true := by
  dsimp only [t168038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192056_ok,t192057_ok,t192058_ok]
  decide +kernel
def t168037 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t168037_ok : checkTreeNode 12 85 13 [1,8,6,0,0,10,7,4,0,2,3] [12] [] t168037 = true := by
  decide +kernel
def t168036 : CertTree := (.conflictDup 1 3 8 10)
theorem t168036_ok : checkTreeNode 12 85 13 [1,8,6,0,10,0,7,4,12,2,3] [] [] t168036 = true := by
  decide +kernel
def t168035 : CertTree := (.branch false t192053 [(3,t192054),(8,t192055)])
theorem t168035_ok : checkTreeNode 12 85 13 [1,8,6,0,10,12,7,4,0,2,3] [] [] t168035 = true := by
  dsimp only [t168035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192053_ok,t192054_ok,t192055_ok]
  decide +kernel
def t168034 : CertTree := (.branch false t192050 [(5,t192051),(8,t192052)])
theorem t168034_ok : checkTreeNode 12 85 13 [1,8,6,12,10,0,7,4,0,2,3] [] [] t168034 = true := by
  dsimp only [t168034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192050_ok,t192051_ok,t192052_ok]
  decide +kernel
def t168033 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t168033_ok : checkTreeNode 12 85 13 [1,8,6,0,10,0,7,4,0,2,3] [12] [] t168033 = true := by
  decide +kernel
def t168032 : CertTree := (.conflictDup 1 3 8 10)
theorem t168032_ok : checkTreeNode 12 85 13 [1,8,6,10,0,0,7,4,12,2,3] [] [] t168032 = true := by
  decide +kernel
def t168031 : CertTree := (.branch false t192047 [(4,t192048),(8,t192049)])
theorem t168031_ok : checkTreeNode 12 85 13 [1,8,6,10,0,12,7,4,0,2,3] [] [] t168031 = true := by
  dsimp only [t168031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192047_ok,t192048_ok,t192049_ok]
  decide +kernel
def t168030 : CertTree := (.branch false t192044 [(5,t192045),(8,t192046)])
theorem t168030_ok : checkTreeNode 12 85 13 [1,8,6,10,12,0,7,4,0,2,3] [] [] t168030 = true := by
  dsimp only [t168030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192044_ok,t192045_ok,t192046_ok]
  decide +kernel
def t168029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t168029_ok : checkTreeNode 12 85 13 [1,8,6,10,0,0,7,4,0,2,3] [12] [] t168029 = true := by
  decide +kernel
def t168028 : CertTree := (.conflictDup 2 4 8 10)
theorem t168028_ok : checkTreeNode 12 85 13 [1,9,6,8,11,7,0,4,12,2,3] [] [] t168028 = true := by
  decide +kernel
def t168027 : CertTree := (.conflictDup 0 3 6 8)
theorem t168027_ok : checkTreeNode 12 85 13 [1,9,6,8,11,7,12,4,0,2,3] [] [] t168027 = true := by
  decide +kernel
def t168026 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168026_ok : checkTreeNode 12 85 13 [1,9,6,8,11,7,0,4,0,2,3] [12] [] t168026 = true := by
  decide +kernel
def t168025 : CertTree := (.conflictDup 1 3 8 10)
theorem t168025_ok : checkTreeNode 12 85 13 [1,8,6,10,11,7,0,4,12,2,3] [] [] t168025 = true := by
  decide +kernel
def t168024 : CertTree := (.conflictDup 2 4 6 8)
theorem t168024_ok : checkTreeNode 12 85 13 [1,8,6,10,11,7,12,4,0,2,3] [] [] t168024 = true := by
  decide +kernel
def t168023 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168023_ok : checkTreeNode 12 85 13 [1,8,6,10,11,7,0,4,0,2,3] [12] [] t168023 = true := by
  decide +kernel
def t168022 : CertTree := (.branch false t192041 [(3,t192042),(8,t192043)])
theorem t168022_ok : checkTreeNode 12 85 13 [1,9,6,0,7,11,8,4,0,2,3] [] [] t168022 = true := by
  dsimp only [t168022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192041_ok,t192042_ok,t192043_ok]
  decide +kernel
def t168021 : CertTree := (.branch false t192038 [(5,t192039),(8,t192040)])
theorem t168021_ok : checkTreeNode 12 85 13 [1,9,6,11,7,0,8,4,0,2,3] [] [] t168021 = true := by
  dsimp only [t168021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192038_ok,t192039_ok,t192040_ok]
  decide +kernel
def t168020 : CertTree := (.conflictDup 3 5 8 11)
theorem t168020_ok : checkTreeNode 12 85 13 [1,8,6,10,7,11,0,4,12,2,3] [] [] t168020 = true := by
  decide +kernel
def t168019 : CertTree := (.conflictDup 2 4 6 8)
theorem t168019_ok : checkTreeNode 12 85 13 [1,8,6,10,7,11,12,4,0,2,3] [] [] t168019 = true := by
  decide +kernel
def t168018 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168018_ok : checkTreeNode 12 85 13 [1,8,6,10,7,11,0,4,0,2,3] [12] [] t168018 = true := by
  decide +kernel
def t168017 : CertTree := (.advance 2 4 t192037)
theorem t168017_ok : checkTreeNode 12 85 13 [1,9,6,7,11,0,8,4,0,2,3] [] [] t168017 = true := by
  dsimp only [t168017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192037_ok]
  decide +kernel
def t168016 : CertTree := (.conflictDup 3 5 7 10)
theorem t168016_ok : checkTreeNode 12 85 13 [1,9,6,7,11,8,0,4,12,2,3] [] [] t168016 = true := by
  decide +kernel
def t168015 : CertTree := (.conflictDup 0 3 6 8)
theorem t168015_ok : checkTreeNode 12 85 13 [1,9,6,7,11,8,12,4,0,2,3] [] [] t168015 = true := by
  decide +kernel
def t168014 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168014_ok : checkTreeNode 12 85 13 [1,9,6,7,11,8,0,4,0,2,3] [12] [] t168014 = true := by
  decide +kernel
def t168013 : CertTree := (.conflictDup 0 3 8 10)
theorem t168013_ok : checkTreeNode 12 85 13 [1,7,6,0,10,9,11,4,12,2,3] [] [] t168013 = true := by
  decide +kernel
def t168012 : CertTree := (.advance 1 3 t192036)
theorem t168012_ok : checkTreeNode 12 85 13 [1,7,6,12,10,9,11,4,0,2,3] [] [] t168012 = true := by
  dsimp only [t168012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192036_ok]
  decide +kernel
def t168011 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t168011_ok : checkTreeNode 12 85 13 [1,7,6,0,10,9,11,4,0,2,3] [12] [] t168011 = true := by
  decide +kernel
def t168010 : CertTree := (.conflictDup 2 4 8 11)
theorem t168010_ok : checkTreeNode 12 85 13 [1,7,6,11,10,9,0,4,12,2,3] [] [] t168010 = true := by
  decide +kernel
def t168009 : CertTree := (.conflictDup 0 4 5 8)
theorem t168009_ok : checkTreeNode 12 85 13 [1,7,6,11,10,9,12,4,0,2,3] [] [] t168009 = true := by
  decide +kernel
def t168008 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168008_ok : checkTreeNode 12 85 13 [1,7,6,11,10,9,0,4,0,2,3] [12] [] t168008 = true := by
  decide +kernel
def t168007 : CertTree := (.conflictDup 0 3 8 10)
theorem t168007_ok : checkTreeNode 12 85 13 [1,7,6,10,11,9,0,4,12,2,3] [] [] t168007 = true := by
  decide +kernel
def t168006 : CertTree := (.conflictDup 2 4 6 8)
theorem t168006_ok : checkTreeNode 12 85 13 [1,7,6,10,11,9,12,4,0,2,3] [] [] t168006 = true := by
  decide +kernel
def t168005 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168005_ok : checkTreeNode 12 85 13 [1,7,6,10,11,9,0,4,0,2,3] [12] [] t168005 = true := by
  decide +kernel
def t168004 : CertTree := (.conflictDup 0 3 8 10)
theorem t168004_ok : checkTreeNode 12 85 13 [1,7,6,0,9,10,11,4,12,2,3] [] [] t168004 = true := by
  decide +kernel
def t168003 : CertTree := (.conflictDup 1 4 5 8)
theorem t168003_ok : checkTreeNode 12 85 13 [1,7,6,12,9,10,11,4,0,2,3] [] [] t168003 = true := by
  decide +kernel
def t168002 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t168002_ok : checkTreeNode 12 85 13 [1,7,6,0,9,10,11,4,0,2,3] [12] [] t168002 = true := by
  decide +kernel
def t168001 : CertTree := (.conflictDup 2 4 8 11)
theorem t168001_ok : checkTreeNode 12 85 13 [1,7,6,11,9,10,0,4,12,2,3] [] [] t168001 = true := by
  decide +kernel
def t168000 : CertTree := (.conflictDup 2 5 5 8)
theorem t168000_ok : checkTreeNode 12 85 13 [1,7,6,11,9,10,12,4,0,2,3] [] [] t168000 = true := by
  decide +kernel
def t167999 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167999_ok : checkTreeNode 12 85 13 [1,7,6,11,9,10,0,4,0,2,3] [12] [] t167999 = true := by
  decide +kernel
def t167998 : CertTree := (.conflictDup 0 3 8 10)
theorem t167998_ok : checkTreeNode 12 85 13 [1,7,6,10,9,0,11,4,12,2,3] [] [] t167998 = true := by
  decide +kernel
def t167997 : CertTree := (.conflictDup 1 4 5 7)
theorem t167997_ok : checkTreeNode 12 85 13 [1,7,6,10,9,12,11,4,0,2,3] [] [] t167997 = true := by
  decide +kernel
def t167996 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167996_ok : checkTreeNode 12 85 13 [1,7,6,10,9,0,11,4,0,2,3] [12] [] t167996 = true := by
  decide +kernel
def t167995 : CertTree := (.conflictDup 0 3 8 10)
theorem t167995_ok : checkTreeNode 12 85 13 [1,7,6,10,9,11,0,4,12,2,3] [] [] t167995 = true := by
  decide +kernel
def t167994 : CertTree := (.conflictDup 2 4 6 8)
theorem t167994_ok : checkTreeNode 12 85 13 [1,7,6,10,9,11,12,4,0,2,3] [] [] t167994 = true := by
  decide +kernel
def t167993 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167993_ok : checkTreeNode 12 85 13 [1,7,6,10,9,11,0,4,0,2,3] [12] [] t167993 = true := by
  decide +kernel
def t167992 : CertTree := (.conflictDup 0 3 8 10)
theorem t167992_ok : checkTreeNode 12 85 13 [1,7,6,9,11,10,0,4,12,2,3] [] [] t167992 = true := by
  decide +kernel
def t167991 : CertTree := (.conflictDup 2 5 5 8)
theorem t167991_ok : checkTreeNode 12 85 13 [1,7,6,9,11,10,12,4,0,2,3] [] [] t167991 = true := by
  decide +kernel
def t167990 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167990_ok : checkTreeNode 12 85 13 [1,7,6,9,11,10,0,4,0,2,3] [12] [] t167990 = true := by
  decide +kernel
def t167989 : CertTree := (.conflictDup 0 3 8 10)
theorem t167989_ok : checkTreeNode 12 85 13 [1,7,6,9,10,11,0,4,12,2,3] [] [] t167989 = true := by
  decide +kernel
def t167988 : CertTree := (.conflictDup 0 4 5 7)
theorem t167988_ok : checkTreeNode 12 85 13 [1,7,6,9,10,11,12,4,0,2,3] [] [] t167988 = true := by
  decide +kernel
def t167987 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167987_ok : checkTreeNode 12 85 13 [1,7,6,9,10,11,0,4,0,2,3] [12] [] t167987 = true := by
  decide +kernel
def t132473 : CertTree := (.branch false t168045 [(3,t168046),(5,t168047),(8,t168048)])
theorem t132473_ok : checkTreeNode 12 85 12 [1,9,6,0,8,0,7,4,0,2,3] [] [] t132473 = true := by
  dsimp only [t132473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168045_ok,t168046_ok,t168047_ok,t168048_ok]
  decide +kernel
def t132472 : CertTree := (.branch false t168041 [(4,t168042),(5,t168043),(8,t168044)])
theorem t132472_ok : checkTreeNode 12 85 12 [1,9,6,8,0,0,7,4,0,2,3] [] [] t132472 = true := by
  dsimp only [t132472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168041_ok,t168042_ok,t168043_ok,t168044_ok]
  decide +kernel
def t132471 : CertTree := (.branch false t168037 [(3,t168038),(4,t168039),(8,t168040)])
theorem t132471_ok : checkTreeNode 12 85 12 [1,8,6,0,0,10,7,4,0,2,3] [] [] t132471 = true := by
  dsimp only [t132471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168037_ok,t168038_ok,t168039_ok,t168040_ok]
  decide +kernel
def t132470 : CertTree := (.branch false t168033 [(3,t168034),(5,t168035),(8,t168036)])
theorem t132470_ok : checkTreeNode 12 85 12 [1,8,6,0,10,0,7,4,0,2,3] [] [] t132470 = true := by
  dsimp only [t132470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168033_ok,t168034_ok,t168035_ok,t168036_ok]
  decide +kernel
def t132469 : CertTree := (.branch false t168029 [(4,t168030),(5,t168031),(8,t168032)])
theorem t132469_ok : checkTreeNode 12 85 12 [1,8,6,10,0,0,7,4,0,2,3] [] [] t132469 = true := by
  dsimp only [t132469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168029_ok,t168030_ok,t168031_ok,t168032_ok]
  decide +kernel
def t132468 : CertTree := (.conflictDup 0 3 8 11)
theorem t132468_ok : checkTreeNode 12 85 12 [1,9,6,8,0,7,0,4,11,2,3] [] [] t132468 = true := by
  decide +kernel
def t132467 : CertTree := (.conflictDup 1 3 6 8)
theorem t132467_ok : checkTreeNode 12 85 12 [1,9,6,8,0,7,11,4,0,2,3] [] [] t132467 = true := by
  decide +kernel
def t132466 : CertTree := (.branch false t168026 [(6,t168027),(8,t168028)])
theorem t132466_ok : checkTreeNode 12 85 12 [1,9,6,8,11,7,0,4,0,2,3] [] [] t132466 = true := by
  dsimp only [t132466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168026_ok,t168027_ok,t168028_ok]
  decide +kernel
def t132465 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132465_ok : checkTreeNode 12 85 12 [1,9,6,8,0,7,0,4,0,2,3] [11] [] t132465 = true := by
  decide +kernel
def t132464 : CertTree := (.conflictDup 4 6 7 10)
theorem t132464_ok : checkTreeNode 12 85 12 [1,8,6,0,10,7,0,4,11,2,3] [] [] t132464 = true := by
  decide +kernel
def t132463 : CertTree := (.conflictDup 0 3 6 8)
theorem t132463_ok : checkTreeNode 12 85 12 [1,8,6,0,10,7,11,4,0,2,3] [] [] t132463 = true := by
  decide +kernel
def t132462 : CertTree := (.conflictDup 2 4 4 6)
theorem t132462_ok : checkTreeNode 12 85 12 [1,8,6,11,10,7,0,4,0,2,3] [] [] t132462 = true := by
  decide +kernel
def t132461 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132461_ok : checkTreeNode 12 85 12 [1,8,6,0,10,7,0,4,0,2,3] [11] [] t132461 = true := by
  decide +kernel
def t132460 : CertTree := (.conflictDup 2 4 8 11)
theorem t132460_ok : checkTreeNode 12 85 12 [1,8,6,10,0,7,0,4,11,2,3] [] [] t132460 = true := by
  decide +kernel
def t132459 : CertTree := (.conflictDup 0 3 6 8)
theorem t132459_ok : checkTreeNode 12 85 12 [1,8,6,10,0,7,11,4,0,2,3] [] [] t132459 = true := by
  decide +kernel
def t132458 : CertTree := (.branch false t168023 [(6,t168024),(8,t168025)])
theorem t132458_ok : checkTreeNode 12 85 12 [1,8,6,10,11,7,0,4,0,2,3] [] [] t132458 = true := by
  dsimp only [t132458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168023_ok,t168024_ok,t168025_ok]
  decide +kernel
def t132457 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132457_ok : checkTreeNode 12 85 12 [1,8,6,10,0,7,0,4,0,2,3] [11] [] t132457 = true := by
  decide +kernel
def t132456 : CertTree := (.conflictDup 0 3 8 11)
theorem t132456_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,8,4,11,2,3] [] [] t132456 = true := by
  decide +kernel
def t132455 : CertTree := (.advance 6 8 t168022)
theorem t132455_ok : checkTreeNode 12 85 12 [1,9,6,0,7,11,8,4,0,2,3] [] [] t132455 = true := by
  dsimp only [t132455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168022_ok]
  decide +kernel
def t132454 : CertTree := (.advance 6 8 t168021)
theorem t132454_ok : checkTreeNode 12 85 12 [1,9,6,11,7,0,8,4,0,2,3] [] [] t132454 = true := by
  dsimp only [t132454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168021_ok]
  decide +kernel
def t132453 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132453_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,8,4,0,2,3] [11] [] t132453 = true := by
  decide +kernel
def t132452 : CertTree := (.conflictDup 4 6 7 10)
theorem t132452_ok : checkTreeNode 12 85 12 [1,8,6,0,7,10,0,4,11,2,3] [] [] t132452 = true := by
  decide +kernel
def t132451 : CertTree := (.conflictDup 0 3 6 8)
theorem t132451_ok : checkTreeNode 12 85 12 [1,8,6,0,7,10,11,4,0,2,3] [] [] t132451 = true := by
  decide +kernel
def t132450 : CertTree := (.conflictDup 2 4 4 6)
theorem t132450_ok : checkTreeNode 12 85 12 [1,8,6,11,7,10,0,4,0,2,3] [] [] t132450 = true := by
  decide +kernel
def t132449 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132449_ok : checkTreeNode 12 85 12 [1,8,6,0,7,10,0,4,0,2,3] [11] [] t132449 = true := by
  decide +kernel
def t132448 : CertTree := (.conflictDup 2 4 8 11)
theorem t132448_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,0,4,11,2,3] [] [] t132448 = true := by
  decide +kernel
def t132447 : CertTree := (.conflictDup 0 3 6 8)
theorem t132447_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,11,4,0,2,3] [] [] t132447 = true := by
  decide +kernel
def t132446 : CertTree := (.branch false t168018 [(6,t168019),(8,t168020)])
theorem t132446_ok : checkTreeNode 12 85 12 [1,8,6,10,7,11,0,4,0,2,3] [] [] t132446 = true := by
  dsimp only [t132446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168018_ok,t168019_ok,t168020_ok]
  decide +kernel
def t132445 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132445_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,0,4,0,2,3] [11] [] t132445 = true := by
  decide +kernel
def t132444 : CertTree := (.conflictDup 0 3 8 11)
theorem t132444_ok : checkTreeNode 12 85 12 [1,9,6,7,0,0,8,4,11,2,3] [] [] t132444 = true := by
  decide +kernel
def t132443 : CertTree := (.conflictDup 0 4 5 8)
theorem t132443_ok : checkTreeNode 12 85 12 [1,9,6,7,0,11,8,4,0,2,3] [] [] t132443 = true := by
  decide +kernel
def t132442 : CertTree := (.advance 6 8 t168017)
theorem t132442_ok : checkTreeNode 12 85 12 [1,9,6,7,11,0,8,4,0,2,3] [] [] t132442 = true := by
  dsimp only [t132442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168017_ok]
  decide +kernel
def t132441 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132441_ok : checkTreeNode 12 85 12 [1,9,6,7,0,0,8,4,0,2,3] [11] [] t132441 = true := by
  decide +kernel
def t132440 : CertTree := (.conflictDup 0 3 8 11)
theorem t132440_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,0,4,11,2,3] [] [] t132440 = true := by
  decide +kernel
def t132439 : CertTree := (.conflictDup 1 3 6 8)
theorem t132439_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,11,4,0,2,3] [] [] t132439 = true := by
  decide +kernel
def t132438 : CertTree := (.branch false t168014 [(6,t168015),(8,t168016)])
theorem t132438_ok : checkTreeNode 12 85 12 [1,9,6,7,11,8,0,4,0,2,3] [] [] t132438 = true := by
  dsimp only [t132438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168014_ok,t168015_ok,t168016_ok]
  decide +kernel
def t132437 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132437_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,0,4,0,2,3] [11] [] t132437 = true := by
  decide +kernel
def t132436 : CertTree := (.conflictDup 1 3 8 10)
theorem t132436_ok : checkTreeNode 12 85 12 [1,7,6,0,10,9,0,4,11,2,3] [] [] t132436 = true := by
  decide +kernel
def t132435 : CertTree := (.branch false t168011 [(3,t168012),(8,t168013)])
theorem t132435_ok : checkTreeNode 12 85 12 [1,7,6,0,10,9,11,4,0,2,3] [] [] t132435 = true := by
  dsimp only [t132435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168011_ok,t168012_ok,t168013_ok]
  decide +kernel
def t132434 : CertTree := (.branch false t168008 [(6,t168009),(8,t168010)])
theorem t132434_ok : checkTreeNode 12 85 12 [1,7,6,11,10,9,0,4,0,2,3] [] [] t132434 = true := by
  dsimp only [t132434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168008_ok,t168009_ok,t168010_ok]
  decide +kernel
def t132433 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132433_ok : checkTreeNode 12 85 12 [1,7,6,0,10,9,0,4,0,2,3] [11] [] t132433 = true := by
  decide +kernel
def t132432 : CertTree := (.conflictDup 2 4 8 11)
theorem t132432_ok : checkTreeNode 12 85 12 [1,7,6,10,0,9,0,4,11,2,3] [] [] t132432 = true := by
  decide +kernel
def t132431 : CertTree := (.conflictDup 0 4 5 8)
theorem t132431_ok : checkTreeNode 12 85 12 [1,7,6,10,0,9,11,4,0,2,3] [] [] t132431 = true := by
  decide +kernel
def t132430 : CertTree := (.branch false t168005 [(6,t168006),(8,t168007)])
theorem t132430_ok : checkTreeNode 12 85 12 [1,7,6,10,11,9,0,4,0,2,3] [] [] t132430 = true := by
  dsimp only [t132430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168005_ok,t168006_ok,t168007_ok]
  decide +kernel
def t132429 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132429_ok : checkTreeNode 12 85 12 [1,7,6,10,0,9,0,4,0,2,3] [11] [] t132429 = true := by
  decide +kernel
def t132428 : CertTree := (.conflictDup 1 3 8 10)
theorem t132428_ok : checkTreeNode 12 85 12 [1,7,6,0,9,10,0,4,11,2,3] [] [] t132428 = true := by
  decide +kernel
def t132427 : CertTree := (.branch false t168002 [(3,t168003),(8,t168004)])
theorem t132427_ok : checkTreeNode 12 85 12 [1,7,6,0,9,10,11,4,0,2,3] [] [] t132427 = true := by
  dsimp only [t132427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168002_ok,t168003_ok,t168004_ok]
  decide +kernel
def t132426 : CertTree := (.branch false t167999 [(6,t168000),(8,t168001)])
theorem t132426_ok : checkTreeNode 12 85 12 [1,7,6,11,9,10,0,4,0,2,3] [] [] t132426 = true := by
  dsimp only [t132426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167999_ok,t168000_ok,t168001_ok]
  decide +kernel
def t132425 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132425_ok : checkTreeNode 12 85 12 [1,7,6,0,9,10,0,4,0,2,3] [11] [] t132425 = true := by
  decide +kernel
def t132424 : CertTree := (.conflictDup 2 4 8 11)
theorem t132424_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,0,4,11,2,3] [] [] t132424 = true := by
  decide +kernel
def t132423 : CertTree := (.branch false t167996 [(5,t167997),(8,t167998)])
theorem t132423_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,11,4,0,2,3] [] [] t132423 = true := by
  dsimp only [t132423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167996_ok,t167997_ok,t167998_ok]
  decide +kernel
def t132422 : CertTree := (.branch false t167993 [(6,t167994),(8,t167995)])
theorem t132422_ok : checkTreeNode 12 85 12 [1,7,6,10,9,11,0,4,0,2,3] [] [] t132422 = true := by
  dsimp only [t132422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167993_ok,t167994_ok,t167995_ok]
  decide +kernel
def t132421 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132421_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,0,4,0,2,3] [11] [] t132421 = true := by
  decide +kernel
def t132420 : CertTree := (.conflictDup 1 3 8 10)
theorem t132420_ok : checkTreeNode 12 85 12 [1,7,6,9,0,10,0,4,11,2,3] [] [] t132420 = true := by
  decide +kernel
def t132419 : CertTree := (.conflictDup 2 4 6 8)
theorem t132419_ok : checkTreeNode 12 85 12 [1,7,6,9,0,10,11,4,0,2,3] [] [] t132419 = true := by
  decide +kernel
def t132418 : CertTree := (.branch false t167990 [(6,t167991),(8,t167992)])
theorem t132418_ok : checkTreeNode 12 85 12 [1,7,6,9,11,10,0,4,0,2,3] [] [] t132418 = true := by
  dsimp only [t132418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167990_ok,t167991_ok,t167992_ok]
  decide +kernel
def t132417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132417_ok : checkTreeNode 12 85 12 [1,7,6,9,0,10,0,4,0,2,3] [11] [] t132417 = true := by
  decide +kernel
def t132416 : CertTree := (.conflictDup 1 3 8 10)
theorem t132416_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,0,4,11,2,3] [] [] t132416 = true := by
  decide +kernel
def t132415 : CertTree := (.conflictDup 2 4 6 8)
theorem t132415_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,11,4,0,2,3] [] [] t132415 = true := by
  decide +kernel
def t132414 : CertTree := (.branch false t167987 [(6,t167988),(8,t167989)])
theorem t132414_ok : checkTreeNode 12 85 12 [1,7,6,9,10,11,0,4,0,2,3] [] [] t132414 = true := by
  dsimp only [t132414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167987_ok,t167988_ok,t167989_ok]
  decide +kernel
def t132413 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132413_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,0,4,0,2,3] [11] [] t132413 = true := by
  decide +kernel
def t94058 : CertTree := (.conflictDup 5 7 8 11)
theorem t94058_ok : checkTreeNode 12 85 11 [1,0,6,0,9,8,7,4,10,2,3] [] [] t94058 = true := by
  decide +kernel
def t94057 : CertTree := (.conflictDup 3 5 5 8)
theorem t94057_ok : checkTreeNode 12 85 11 [1,0,6,10,9,8,7,4,0,2,3] [] [] t94057 = true := by
  decide +kernel
def t94056 : CertTree := (.conflictDup 0 2 6 8)
theorem t94056_ok : checkTreeNode 12 85 11 [1,10,6,0,9,8,7,4,0,2,3] [] [] t94056 = true := by
  decide +kernel
def t94055 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94055_ok : checkTreeNode 12 85 11 [1,0,6,0,9,8,7,4,0,2,3] [10] [] t94055 = true := by
  decide +kernel
def t94054 : CertTree := (.conflictDup 5 7 7 10)
theorem t94054_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,7,4,10,2,3] [] [] t94054 = true := by
  decide +kernel
def t94053 : CertTree := (.conflictDup 2 4 5 7)
theorem t94053_ok : checkTreeNode 12 85 11 [1,0,6,10,8,9,7,4,0,2,3] [] [] t94053 = true := by
  decide +kernel
def t94052 : CertTree := (.conflictDup 0 2 6 8)
theorem t94052_ok : checkTreeNode 12 85 11 [1,10,6,0,8,9,7,4,0,2,3] [] [] t94052 = true := by
  decide +kernel
def t94051 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94051_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,7,4,0,2,3] [10] [] t94051 = true := by
  decide +kernel
def t94050 : CertTree := (.advance 6 8 t132473)
theorem t94050_ok : checkTreeNode 12 85 11 [1,9,6,0,8,0,7,4,0,2,3] [] [] t94050 = true := by
  dsimp only [t94050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132473_ok]
  decide +kernel
def t94049 : CertTree := (.conflictDup 5 7 7 10)
theorem t94049_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,7,4,10,2,3] [] [] t94049 = true := by
  decide +kernel
def t94048 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t94048_ok : checkTreeNode 12 85 11 [1,0,6,8,10,9,7,4,0,2,3] [] [] t94048 = true := by
  decide +kernel
def t94047 : CertTree := (.conflictDup 0 2 6 8)
theorem t94047_ok : checkTreeNode 12 85 11 [1,10,6,8,0,9,7,4,0,2,3] [] [] t94047 = true := by
  decide +kernel
def t94046 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t94046_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,7,4,0,2,3] [10] [] t94046 = true := by
  decide +kernel
def t94045 : CertTree := (.advance 6 8 t132472)
theorem t94045_ok : checkTreeNode 12 85 11 [1,9,6,8,0,0,7,4,0,2,3] [] [] t94045 = true := by
  dsimp only [t94045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132472_ok]
  decide +kernel
def t94044 : CertTree := (.conflictDup 0 3 8 11)
theorem t94044_ok : checkTreeNode 12 85 11 [1,8,6,0,0,0,7,4,10,2,3] [] [] t94044 = true := by
  decide +kernel
def t94043 : CertTree := (.advance 6 8 t132471)
theorem t94043_ok : checkTreeNode 12 85 11 [1,8,6,0,0,10,7,4,0,2,3] [] [] t94043 = true := by
  dsimp only [t94043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132471_ok]
  decide +kernel
def t94042 : CertTree := (.advance 6 8 t132470)
theorem t94042_ok : checkTreeNode 12 85 11 [1,8,6,0,10,0,7,4,0,2,3] [] [] t94042 = true := by
  dsimp only [t94042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132470_ok]
  decide +kernel
def t94041 : CertTree := (.advance 6 8 t132469)
theorem t94041_ok : checkTreeNode 12 85 11 [1,8,6,10,0,0,7,4,0,2,3] [] [] t94041 = true := by
  dsimp only [t94041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132469_ok]
  decide +kernel
def t94040 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t94040_ok : checkTreeNode 12 85 11 [1,8,6,0,0,0,7,4,0,2,3] [10] [] t94040 = true := by
  decide +kernel
def t94039 : CertTree := (.conflictDup 5 7 8 11)
theorem t94039_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,8,4,10,2,3] [] [] t94039 = true := by
  decide +kernel
def t94038 : CertTree := (.conflictDup 3 5 5 8)
theorem t94038_ok : checkTreeNode 12 85 11 [1,0,6,10,9,7,8,4,0,2,3] [] [] t94038 = true := by
  decide +kernel
def t94037 : CertTree := (.conflictDup 1 3 4 6)
theorem t94037_ok : checkTreeNode 12 85 11 [1,10,6,0,9,7,8,4,0,2,3] [] [] t94037 = true := by
  decide +kernel
def t94036 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94036_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,8,4,0,2,3] [10] [] t94036 = true := by
  decide +kernel
def t94035 : CertTree := (.conflictDup 4 6 8 11)
theorem t94035_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,9,4,10,2,3] [] [] t94035 = true := by
  decide +kernel
def t94034 : CertTree := (.conflictDup 2 4 5 7)
theorem t94034_ok : checkTreeNode 12 85 11 [1,0,6,10,8,7,9,4,0,2,3] [] [] t94034 = true := by
  decide +kernel
def t94033 : CertTree := (.conflictDup 1 3 5 7)
theorem t94033_ok : checkTreeNode 12 85 11 [1,10,6,0,8,7,9,4,0,2,3] [] [] t94033 = true := by
  decide +kernel
def t94032 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94032_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,9,4,0,2,3] [10] [] t94032 = true := by
  decide +kernel
def t94031 : CertTree := (.conflictDup 5 7 7 10)
theorem t94031_ok : checkTreeNode 12 85 11 [1,0,6,8,0,7,9,4,10,2,3] [] [] t94031 = true := by
  decide +kernel
def t94030 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t94030_ok : checkTreeNode 12 85 11 [1,0,6,8,10,7,9,4,0,2,3] [] [] t94030 = true := by
  decide +kernel
def t94029 : CertTree := (.conflictDup 1 3 5 7)
theorem t94029_ok : checkTreeNode 12 85 11 [1,10,6,8,0,7,9,4,0,2,3] [] [] t94029 = true := by
  decide +kernel
def t94028 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t94028_ok : checkTreeNode 12 85 11 [1,0,6,8,0,7,9,4,0,2,3] [10] [] t94028 = true := by
  decide +kernel
def t94027 : CertTree := (.branch false t132465 [(4,t132466),(6,t132467),(8,t132468)])
theorem t94027_ok : checkTreeNode 12 85 11 [1,9,6,8,0,7,0,4,0,2,3] [] [] t94027 = true := by
  dsimp only [t94027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132465_ok,t132466_ok,t132467_ok,t132468_ok]
  decide +kernel
def t94026 : CertTree := (.conflictDup 0 3 8 11)
theorem t94026_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,0,4,10,2,3] [] [] t94026 = true := by
  decide +kernel
def t94025 : CertTree := (.conflictDup 1 3 6 8)
theorem t94025_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,10,4,0,2,3] [] [] t94025 = true := by
  decide +kernel
def t94024 : CertTree := (.branch false t132461 [(3,t132462),(6,t132463),(8,t132464)])
theorem t94024_ok : checkTreeNode 12 85 11 [1,8,6,0,10,7,0,4,0,2,3] [] [] t94024 = true := by
  dsimp only [t94024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132461_ok,t132462_ok,t132463_ok,t132464_ok]
  decide +kernel
def t94023 : CertTree := (.branch false t132457 [(4,t132458),(6,t132459),(8,t132460)])
theorem t94023_ok : checkTreeNode 12 85 11 [1,8,6,10,0,7,0,4,0,2,3] [] [] t94023 = true := by
  dsimp only [t94023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132457_ok,t132458_ok,t132459_ok,t132460_ok]
  decide +kernel
def t94022 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t94022_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,0,4,0,2,3] [10] [] t94022 = true := by
  decide +kernel
def t94021 : CertTree := (.conflictDup 6 8 8 10)
theorem t94021_ok : checkTreeNode 12 85 11 [1,0,6,0,7,9,8,4,10,2,3] [] [] t94021 = true := by
  decide +kernel
def t94020 : CertTree := (.conflictDup 3 5 5 7)
theorem t94020_ok : checkTreeNode 12 85 11 [1,0,6,10,7,9,8,4,0,2,3] [] [] t94020 = true := by
  decide +kernel
def t94019 : CertTree := (.conflictDup 0 3 5 7)
theorem t94019_ok : checkTreeNode 12 85 11 [1,10,6,0,7,9,8,4,0,2,3] [] [] t94019 = true := by
  decide +kernel
def t94018 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94018_ok : checkTreeNode 12 85 11 [1,0,6,0,7,9,8,4,0,2,3] [10] [] t94018 = true := by
  decide +kernel
def t94017 : CertTree := (.branch false t132453 [(3,t132454),(5,t132455),(8,t132456)])
theorem t94017_ok : checkTreeNode 12 85 11 [1,9,6,0,7,0,8,4,0,2,3] [] [] t94017 = true := by
  dsimp only [t94017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132453_ok,t132454_ok,t132455_ok,t132456_ok]
  decide +kernel
def t94016 : CertTree := (.conflictDup 4 6 8 11)
theorem t94016_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,9,4,10,2,3] [] [] t94016 = true := by
  decide +kernel
def t94015 : CertTree := (.conflictDup 3 5 5 7)
theorem t94015_ok : checkTreeNode 12 85 11 [1,0,6,10,7,8,9,4,0,2,3] [] [] t94015 = true := by
  decide +kernel
def t94014 : CertTree := (.conflictDup 0 3 5 7)
theorem t94014_ok : checkTreeNode 12 85 11 [1,10,6,0,7,8,9,4,0,2,3] [] [] t94014 = true := by
  decide +kernel
def t94013 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94013_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,9,4,0,2,3] [10] [] t94013 = true := by
  decide +kernel
def t94012 : CertTree := (.conflictDup 0 3 8 11)
theorem t94012_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,0,4,10,2,3] [] [] t94012 = true := by
  decide +kernel
def t94011 : CertTree := (.conflictDup 1 3 6 8)
theorem t94011_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,10,4,0,2,3] [] [] t94011 = true := by
  decide +kernel
def t94010 : CertTree := (.branch false t132449 [(3,t132450),(6,t132451),(8,t132452)])
theorem t94010_ok : checkTreeNode 12 85 11 [1,8,6,0,7,10,0,4,0,2,3] [] [] t94010 = true := by
  dsimp only [t94010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132449_ok,t132450_ok,t132451_ok,t132452_ok]
  decide +kernel
def t94009 : CertTree := (.branch false t132445 [(5,t132446),(6,t132447),(8,t132448)])
theorem t94009_ok : checkTreeNode 12 85 11 [1,8,6,10,7,0,0,4,0,2,3] [] [] t94009 = true := by
  dsimp only [t94009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132445_ok,t132446_ok,t132447_ok,t132448_ok]
  decide +kernel
def t94008 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t94008_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,0,4,0,2,3] [10] [] t94008 = true := by
  decide +kernel
def t94007 : CertTree := (.conflictDup 6 8 8 10)
theorem t94007_ok : checkTreeNode 12 85 11 [1,0,6,7,0,9,8,4,10,2,3] [] [] t94007 = true := by
  decide +kernel
def t94006 : CertTree := (.conflictDup 3 5 5 7)
theorem t94006_ok : checkTreeNode 12 85 11 [1,0,6,7,10,9,8,4,0,2,3] [] [] t94006 = true := by
  decide +kernel
def t94005 : CertTree := (.conflictDup 0 3 5 7)
theorem t94005_ok : checkTreeNode 12 85 11 [1,10,6,7,0,9,8,4,0,2,3] [] [] t94005 = true := by
  decide +kernel
def t94004 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t94004_ok : checkTreeNode 12 85 11 [1,0,6,7,0,9,8,4,0,2,3] [10] [] t94004 = true := by
  decide +kernel
def t94003 : CertTree := (.branch false t132441 [(4,t132442),(5,t132443),(8,t132444)])
theorem t94003_ok : checkTreeNode 12 85 11 [1,9,6,7,0,0,8,4,0,2,3] [] [] t94003 = true := by
  dsimp only [t94003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132441_ok,t132442_ok,t132443_ok,t132444_ok]
  decide +kernel
def t94002 : CertTree := (.branch false t132437 [(4,t132438),(6,t132439),(8,t132440)])
theorem t94002_ok : checkTreeNode 12 85 11 [1,9,6,7,0,8,0,4,0,2,3] [] [] t94002 = true := by
  dsimp only [t94002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132437_ok,t132438_ok,t132439_ok,t132440_ok]
  decide +kernel
def t94001 : CertTree := (.conflictDup 0 3 7 9)
theorem t94001_ok : checkTreeNode 12 85 11 [1,7,6,0,0,9,0,4,10,2,3] [] [] t94001 = true := by
  decide +kernel
def t94000 : CertTree := (.conflictDup 0 3 6 8)
theorem t94000_ok : checkTreeNode 12 85 11 [1,7,6,0,0,9,10,4,0,2,3] [] [] t94000 = true := by
  decide +kernel
def t93999 : CertTree := (.branch false t132433 [(3,t132434),(6,t132435),(8,t132436)])
theorem t93999_ok : checkTreeNode 12 85 11 [1,7,6,0,10,9,0,4,0,2,3] [] [] t93999 = true := by
  dsimp only [t93999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132433_ok,t132434_ok,t132435_ok,t132436_ok]
  decide +kernel
def t93998 : CertTree := (.branch false t132429 [(4,t132430),(6,t132431),(8,t132432)])
theorem t93998_ok : checkTreeNode 12 85 11 [1,7,6,10,0,9,0,4,0,2,3] [] [] t93998 = true := by
  dsimp only [t93998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132429_ok,t132430_ok,t132431_ok,t132432_ok]
  decide +kernel
def t93997 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93997_ok : checkTreeNode 12 85 11 [1,7,6,0,0,9,0,4,0,2,3] [10] [] t93997 = true := by
  decide +kernel
def t93996 : CertTree := (.conflictDup 0 3 7 9)
theorem t93996_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,0,4,10,2,3] [] [] t93996 = true := by
  decide +kernel
def t93995 : CertTree := (.conflictDup 0 3 6 8)
theorem t93995_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,10,4,0,2,3] [] [] t93995 = true := by
  decide +kernel
def t93994 : CertTree := (.branch false t132425 [(3,t132426),(6,t132427),(8,t132428)])
theorem t93994_ok : checkTreeNode 12 85 11 [1,7,6,0,9,10,0,4,0,2,3] [] [] t93994 = true := by
  dsimp only [t93994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132425_ok,t132426_ok,t132427_ok,t132428_ok]
  decide +kernel
def t93993 : CertTree := (.branch false t132421 [(5,t132422),(6,t132423),(8,t132424)])
theorem t93993_ok : checkTreeNode 12 85 11 [1,7,6,10,9,0,0,4,0,2,3] [] [] t93993 = true := by
  dsimp only [t93993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132421_ok,t132422_ok,t132423_ok,t132424_ok]
  decide +kernel
def t93992 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t93992_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,0,4,0,2,3] [10] [] t93992 = true := by
  decide +kernel
def t93991 : CertTree := (.conflictDup 2 4 8 11)
theorem t93991_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,0,4,10,2,3] [] [] t93991 = true := by
  decide +kernel
def t93990 : CertTree := (.conflictDup 0 3 6 8)
theorem t93990_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,10,4,0,2,3] [] [] t93990 = true := by
  decide +kernel
def t93989 : CertTree := (.branch false t132417 [(4,t132418),(6,t132419),(8,t132420)])
theorem t93989_ok : checkTreeNode 12 85 11 [1,7,6,9,0,10,0,4,0,2,3] [] [] t93989 = true := by
  dsimp only [t93989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132417_ok,t132418_ok,t132419_ok,t132420_ok]
  decide +kernel
def t93988 : CertTree := (.branch false t132413 [(5,t132414),(6,t132415),(8,t132416)])
theorem t93988_ok : checkTreeNode 12 85 11 [1,7,6,9,10,0,0,4,0,2,3] [] [] t93988 = true := by
  dsimp only [t93988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132413_ok,t132414_ok,t132415_ok,t132416_ok]
  decide +kernel
def t93987 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t93987_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,0,4,0,2,3] [10] [] t93987 = true := by
  decide +kernel
def t57232 : CertTree := (.conflictDup 6 8 8 10)
theorem t57232_ok : checkTreeNode 12 85 10 [1,0,6,0,0,8,7,4,9,2,3] [] [] t57232 = true := by
  decide +kernel
def t57231 : CertTree := (.branch false t94055 [(1,t94056),(3,t94057),(8,t94058)])
theorem t57231_ok : checkTreeNode 12 85 10 [1,0,6,0,9,8,7,4,0,2,3] [] [] t57231 = true := by
  dsimp only [t57231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94055_ok,t94056_ok,t94057_ok,t94058_ok]
  decide +kernel
def t57230 : CertTree := (.conflictDup 2 4 5 7)
theorem t57230_ok : checkTreeNode 12 85 10 [1,0,6,9,0,8,7,4,0,2,3] [] [] t57230 = true := by
  decide +kernel
def t57229 : CertTree := (.conflictDup 1 3 5 7)
theorem t57229_ok : checkTreeNode 12 85 10 [1,9,6,0,0,8,7,4,0,2,3] [] [] t57229 = true := by
  decide +kernel
def t57228 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t57228_ok : checkTreeNode 12 85 10 [1,0,6,0,0,8,7,4,0,2,3] [9] [] t57228 = true := by
  decide +kernel
def t57227 : CertTree := (.conflictDup 6 8 8 10)
theorem t57227_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,7,4,9,2,3] [] [] t57227 = true := by
  decide +kernel
def t57226 : CertTree := (.branch false t94051 [(1,t94052),(3,t94053),(8,t94054)])
theorem t57226_ok : checkTreeNode 12 85 10 [1,0,6,0,8,9,7,4,0,2,3] [] [] t57226 = true := by
  dsimp only [t57226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94051_ok,t94052_ok,t94053_ok,t94054_ok]
  decide +kernel
def t57225 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57225_ok : checkTreeNode 12 85 10 [1,0,6,9,8,0,7,4,0,2,3] [] [] t57225 = true := by
  decide +kernel
def t57224 : CertTree := (.advance 0 2 t94050)
theorem t57224_ok : checkTreeNode 12 85 10 [1,9,6,0,8,0,7,4,0,2,3] [] [] t57224 = true := by
  dsimp only [t57224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94050_ok]
  decide +kernel
def t57223 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57223_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,7,4,0,2,3] [9] [] t57223 = true := by
  decide +kernel
def t57222 : CertTree := (.conflictDup 2 4 8 11)
theorem t57222_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,7,4,9,2,3] [] [] t57222 = true := by
  decide +kernel
def t57221 : CertTree := (.branch false t94046 [(1,t94047),(4,t94048),(8,t94049)])
theorem t57221_ok : checkTreeNode 12 85 10 [1,0,6,8,0,9,7,4,0,2,3] [] [] t57221 = true := by
  dsimp only [t57221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94046_ok,t94047_ok,t94048_ok,t94049_ok]
  decide +kernel
def t57220 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57220_ok : checkTreeNode 12 85 10 [1,0,6,8,9,0,7,4,0,2,3] [] [] t57220 = true := by
  decide +kernel
def t57219 : CertTree := (.advance 0 2 t94045)
theorem t57219_ok : checkTreeNode 12 85 10 [1,9,6,8,0,0,7,4,0,2,3] [] [] t57219 = true := by
  dsimp only [t57219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94045_ok]
  decide +kernel
def t57218 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t57218_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,7,4,0,2,3] [9] [] t57218 = true := by
  decide +kernel
def t57217 : CertTree := (.branch false t94040 [(3,t94041),(4,t94042),(5,t94043),(8,t94044)])
theorem t57217_ok : checkTreeNode 12 85 10 [1,8,6,0,0,0,7,4,0,2,3] [] [] t57217 = true := by
  dsimp only [t57217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94040_ok,t94041_ok,t94042_ok,t94043_ok,t94044_ok]
  decide +kernel
def t57216 : CertTree := (.conflictDup 5 7 7 10)
theorem t57216_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,8,4,9,2,3] [] [] t57216 = true := by
  decide +kernel
def t57215 : CertTree := (.branch false t94036 [(1,t94037),(3,t94038),(8,t94039)])
theorem t57215_ok : checkTreeNode 12 85 10 [1,0,6,0,9,7,8,4,0,2,3] [] [] t57215 = true := by
  dsimp only [t57215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94036_ok,t94037_ok,t94038_ok,t94039_ok]
  decide +kernel
def t57214 : CertTree := (.conflictDup 2 4 5 7)
theorem t57214_ok : checkTreeNode 12 85 10 [1,0,6,9,0,7,8,4,0,2,3] [] [] t57214 = true := by
  decide +kernel
def t57213 : CertTree := (.conflictDup 1 3 5 7)
theorem t57213_ok : checkTreeNode 12 85 10 [1,9,6,0,0,7,8,4,0,2,3] [] [] t57213 = true := by
  decide +kernel
def t57212 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t57212_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,8,4,0,2,3] [9] [] t57212 = true := by
  decide +kernel
def t57211 : CertTree := (.conflictDup 4 6 7 10)
theorem t57211_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,0,4,9,2,3] [] [] t57211 = true := by
  decide +kernel
def t57210 : CertTree := (.branch false t94032 [(1,t94033),(3,t94034),(8,t94035)])
theorem t57210_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,9,4,0,2,3] [] [] t57210 = true := by
  dsimp only [t57210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94032_ok,t94033_ok,t94034_ok,t94035_ok]
  decide +kernel
def t57209 : CertTree := (.conflictDup 2 4 4 6)
theorem t57209_ok : checkTreeNode 12 85 10 [1,0,6,9,8,7,0,4,0,2,3] [] [] t57209 = true := by
  decide +kernel
def t57208 : CertTree := (.conflictDup 1 3 4 6)
theorem t57208_ok : checkTreeNode 12 85 10 [1,9,6,0,8,7,0,4,0,2,3] [] [] t57208 = true := by
  decide +kernel
def t57207 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t57207_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,0,4,0,2,3] [9] [] t57207 = true := by
  decide +kernel
def t57206 : CertTree := (.conflictDup 2 4 8 11)
theorem t57206_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,0,4,9,2,3] [] [] t57206 = true := by
  decide +kernel
def t57205 : CertTree := (.branch false t94028 [(1,t94029),(4,t94030),(8,t94031)])
theorem t57205_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,9,4,0,2,3] [] [] t57205 = true := by
  dsimp only [t57205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94028_ok,t94029_ok,t94030_ok,t94031_ok]
  decide +kernel
def t57204 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57204_ok : checkTreeNode 12 85 10 [1,0,6,8,9,7,0,4,0,2,3] [] [] t57204 = true := by
  decide +kernel
def t57203 : CertTree := (.advance 0 2 t94027)
theorem t57203_ok : checkTreeNode 12 85 10 [1,9,6,8,0,7,0,4,0,2,3] [] [] t57203 = true := by
  dsimp only [t57203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94027_ok]
  decide +kernel
def t57202 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t57202_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,0,4,0,2,3] [9] [] t57202 = true := by
  decide +kernel
def t57201 : CertTree := (.branch false t94022 [(3,t94023),(4,t94024),(6,t94025),(8,t94026)])
theorem t57201_ok : checkTreeNode 12 85 10 [1,8,6,0,0,7,0,4,0,2,3] [] [] t57201 = true := by
  dsimp only [t57201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94022_ok,t94023_ok,t94024_ok,t94025_ok,t94026_ok]
  decide +kernel
def t57200 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57200_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,8,4,9,2,3] [] [] t57200 = true := by
  decide +kernel
def t57199 : CertTree := (.branch false t94018 [(1,t94019),(3,t94020),(8,t94021)])
theorem t57199_ok : checkTreeNode 12 85 10 [1,0,6,0,7,9,8,4,0,2,3] [] [] t57199 = true := by
  dsimp only [t57199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94018_ok,t94019_ok,t94020_ok,t94021_ok]
  decide +kernel
def t57198 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57198_ok : checkTreeNode 12 85 10 [1,0,6,9,7,0,8,4,0,2,3] [] [] t57198 = true := by
  decide +kernel
def t57197 : CertTree := (.advance 0 2 t94017)
theorem t57197_ok : checkTreeNode 12 85 10 [1,9,6,0,7,0,8,4,0,2,3] [] [] t57197 = true := by
  dsimp only [t57197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94017_ok]
  decide +kernel
def t57196 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57196_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,8,4,0,2,3] [9] [] t57196 = true := by
  decide +kernel
def t57195 : CertTree := (.conflictDup 4 6 7 10)
theorem t57195_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,0,4,9,2,3] [] [] t57195 = true := by
  decide +kernel
def t57194 : CertTree := (.branch false t94013 [(1,t94014),(3,t94015),(8,t94016)])
theorem t57194_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,9,4,0,2,3] [] [] t57194 = true := by
  dsimp only [t57194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94013_ok,t94014_ok,t94015_ok,t94016_ok]
  decide +kernel
def t57193 : CertTree := (.conflictDup 2 4 4 6)
theorem t57193_ok : checkTreeNode 12 85 10 [1,0,6,9,7,8,0,4,0,2,3] [] [] t57193 = true := by
  decide +kernel
def t57192 : CertTree := (.conflictDup 1 3 4 6)
theorem t57192_ok : checkTreeNode 12 85 10 [1,9,6,0,7,8,0,4,0,2,3] [] [] t57192 = true := by
  decide +kernel
def t57191 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t57191_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,0,4,0,2,3] [9] [] t57191 = true := by
  decide +kernel
def t57190 : CertTree := (.branch false t94008 [(3,t94009),(5,t94010),(6,t94011),(8,t94012)])
theorem t57190_ok : checkTreeNode 12 85 10 [1,8,6,0,7,0,0,4,0,2,3] [] [] t57190 = true := by
  dsimp only [t57190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94008_ok,t94009_ok,t94010_ok,t94011_ok,t94012_ok]
  decide +kernel
def t57189 : CertTree := (.conflictDup 2 4 7 9)
theorem t57189_ok : checkTreeNode 12 85 10 [1,0,6,7,0,0,8,4,9,2,3] [] [] t57189 = true := by
  decide +kernel
def t57188 : CertTree := (.branch false t94004 [(1,t94005),(4,t94006),(8,t94007)])
theorem t57188_ok : checkTreeNode 12 85 10 [1,0,6,7,0,9,8,4,0,2,3] [] [] t57188 = true := by
  dsimp only [t57188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94004_ok,t94005_ok,t94006_ok,t94007_ok]
  decide +kernel
def t57187 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57187_ok : checkTreeNode 12 85 10 [1,0,6,7,9,0,8,4,0,2,3] [] [] t57187 = true := by
  decide +kernel
def t57186 : CertTree := (.advance 0 2 t94003)
theorem t57186_ok : checkTreeNode 12 85 10 [1,9,6,7,0,0,8,4,0,2,3] [] [] t57186 = true := by
  dsimp only [t57186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94003_ok]
  decide +kernel
def t57185 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t57185_ok : checkTreeNode 12 85 10 [1,0,6,7,0,0,8,4,0,2,3] [9] [] t57185 = true := by
  decide +kernel
def t57184 : CertTree := (.conflictDup 2 4 7 9)
theorem t57184_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,0,4,9,2,3] [] [] t57184 = true := by
  decide +kernel
def t57183 : CertTree := (.conflictDup 2 4 6 8)
theorem t57183_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,9,4,0,2,3] [] [] t57183 = true := by
  decide +kernel
def t57182 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57182_ok : checkTreeNode 12 85 10 [1,0,6,7,9,8,0,4,0,2,3] [] [] t57182 = true := by
  decide +kernel
def t57181 : CertTree := (.advance 0 2 t94002)
theorem t57181_ok : checkTreeNode 12 85 10 [1,9,6,7,0,8,0,4,0,2,3] [] [] t57181 = true := by
  dsimp only [t57181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94002_ok]
  decide +kernel
def t57180 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t57180_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,0,4,0,2,3] [9] [] t57180 = true := by
  decide +kernel
def t57179 : CertTree := (.conflictDup 0 3 8 11)
theorem t57179_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,0,4,9,2,3] [] [] t57179 = true := by
  decide +kernel
def t57178 : CertTree := (.conflictDup 1 3 6 8)
theorem t57178_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,9,4,0,2,3] [] [] t57178 = true := by
  decide +kernel
def t57177 : CertTree := (.branch false t93997 [(3,t93998),(4,t93999),(6,t94000),(8,t94001)])
theorem t57177_ok : checkTreeNode 12 85 10 [1,7,6,0,0,9,0,4,0,2,3] [] [] t57177 = true := by
  dsimp only [t57177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93997_ok,t93998_ok,t93999_ok,t94000_ok,t94001_ok]
  decide +kernel
def t57176 : CertTree := (.branch false t93992 [(3,t93993),(5,t93994),(6,t93995),(8,t93996)])
theorem t57176_ok : checkTreeNode 12 85 10 [1,7,6,0,9,0,0,4,0,2,3] [] [] t57176 = true := by
  dsimp only [t57176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93992_ok,t93993_ok,t93994_ok,t93995_ok,t93996_ok]
  decide +kernel
def t57175 : CertTree := (.branch false t93987 [(4,t93988),(5,t93989),(6,t93990),(8,t93991)])
theorem t57175_ok : checkTreeNode 12 85 10 [1,7,6,9,0,0,0,4,0,2,3] [] [] t57175 = true := by
  dsimp only [t57175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93987_ok,t93988_ok,t93989_ok,t93990_ok,t93991_ok]
  decide +kernel
def t57174 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t57174_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,0,4,0,2,3] [9] [] t57174 = true := by
  decide +kernel
def t30543 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t30543_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,7,4,8,2,3] [] [] t30543 = true := by
  decide +kernel
def t30542 : CertTree := (.branch false t57228 [(1,t57229),(3,t57230),(4,t57231),(8,t57232)])
theorem t30542_ok : checkTreeNode 12 85 9 [1,0,6,0,0,8,7,4,0,2,3] [] [] t30542 = true := by
  dsimp only [t30542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57228_ok,t57229_ok,t57230_ok,t57231_ok,t57232_ok]
  decide +kernel
def t30541 : CertTree := (.branch false t57223 [(1,t57224),(3,t57225),(5,t57226),(8,t57227)])
theorem t30541_ok : checkTreeNode 12 85 9 [1,0,6,0,8,0,7,4,0,2,3] [] [] t30541 = true := by
  dsimp only [t30541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57223_ok,t57224_ok,t57225_ok,t57226_ok,t57227_ok]
  decide +kernel
def t30540 : CertTree := (.branch false t57218 [(1,t57219),(4,t57220),(5,t57221),(8,t57222)])
theorem t30540_ok : checkTreeNode 12 85 9 [1,0,6,8,0,0,7,4,0,2,3] [] [] t30540 = true := by
  dsimp only [t30540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57218_ok,t57219_ok,t57220_ok,t57221_ok,t57222_ok]
  decide +kernel
def t30539 : CertTree := (.advance 0 2 t57217)
theorem t30539_ok : checkTreeNode 12 85 9 [1,8,6,0,0,0,7,4,0,2,3] [] [] t30539 = true := by
  dsimp only [t30539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57217_ok]
  decide +kernel
def t30538 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t30538_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,7,4,0,2,3] [8] [] t30538 = true := by
  decide +kernel
def t30537 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t30537_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,0,4,8,2,3] [] [] t30537 = true := by
  decide +kernel
def t30536 : CertTree := (.branch false t57212 [(1,t57213),(3,t57214),(4,t57215),(8,t57216)])
theorem t30536_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,8,4,0,2,3] [] [] t30536 = true := by
  dsimp only [t30536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57212_ok,t57213_ok,t57214_ok,t57215_ok,t57216_ok]
  decide +kernel
def t30535 : CertTree := (.branch false t57207 [(1,t57208),(3,t57209),(6,t57210),(8,t57211)])
theorem t30535_ok : checkTreeNode 12 85 9 [1,0,6,0,8,7,0,4,0,2,3] [] [] t30535 = true := by
  dsimp only [t30535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57207_ok,t57208_ok,t57209_ok,t57210_ok,t57211_ok]
  decide +kernel
def t30534 : CertTree := (.branch false t57202 [(1,t57203),(4,t57204),(6,t57205),(8,t57206)])
theorem t30534_ok : checkTreeNode 12 85 9 [1,0,6,8,0,7,0,4,0,2,3] [] [] t30534 = true := by
  dsimp only [t30534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57202_ok,t57203_ok,t57204_ok,t57205_ok,t57206_ok]
  decide +kernel
def t30533 : CertTree := (.advance 0 2 t57201)
theorem t30533_ok : checkTreeNode 12 85 9 [1,8,6,0,0,7,0,4,0,2,3] [] [] t30533 = true := by
  dsimp only [t30533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57201_ok]
  decide +kernel
def t30532 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t30532_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,0,4,0,2,3] [8] [] t30532 = true := by
  decide +kernel
def t30531 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t30531_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,0,4,8,2,3] [] [] t30531 = true := by
  decide +kernel
def t30530 : CertTree := (.branch false t57196 [(1,t57197),(3,t57198),(5,t57199),(8,t57200)])
theorem t30530_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,8,4,0,2,3] [] [] t30530 = true := by
  dsimp only [t30530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57196_ok,t57197_ok,t57198_ok,t57199_ok,t57200_ok]
  decide +kernel
def t30529 : CertTree := (.branch false t57191 [(1,t57192),(3,t57193),(6,t57194),(8,t57195)])
theorem t30529_ok : checkTreeNode 12 85 9 [1,0,6,0,7,8,0,4,0,2,3] [] [] t30529 = true := by
  dsimp only [t30529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57191_ok,t57192_ok,t57193_ok,t57194_ok,t57195_ok]
  decide +kernel
def t30528 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t30528_ok : checkTreeNode 12 85 9 [1,0,6,8,7,0,0,4,0,2,3] [] [] t30528 = true := by
  decide +kernel
def t30527 : CertTree := (.advance 0 2 t57190)
theorem t30527_ok : checkTreeNode 12 85 9 [1,8,6,0,7,0,0,4,0,2,3] [] [] t30527 = true := by
  dsimp only [t30527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57190_ok]
  decide +kernel
def t30526 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t30526_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,0,4,0,2,3] [8] [] t30526 = true := by
  decide +kernel
def t30525 : CertTree := (.conflictDup 2 4 8 11)
theorem t30525_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,0,4,8,2,3] [] [] t30525 = true := by
  decide +kernel
def t30524 : CertTree := (.branch false t57185 [(1,t57186),(4,t57187),(5,t57188),(8,t57189)])
theorem t30524_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,8,4,0,2,3] [] [] t30524 = true := by
  dsimp only [t30524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57185_ok,t57186_ok,t57187_ok,t57188_ok,t57189_ok]
  decide +kernel
def t30523 : CertTree := (.branch false t57180 [(1,t57181),(4,t57182),(6,t57183),(8,t57184)])
theorem t30523_ok : checkTreeNode 12 85 9 [1,0,6,7,0,8,0,4,0,2,3] [] [] t30523 = true := by
  dsimp only [t30523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57180_ok,t57181_ok,t57182_ok,t57183_ok,t57184_ok]
  decide +kernel
def t30522 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t30522_ok : checkTreeNode 12 85 9 [1,0,6,7,8,0,0,4,0,2,3] [] [] t30522 = true := by
  decide +kernel
def t30521 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t30521_ok : checkTreeNode 12 85 9 [1,8,6,7,0,0,0,4,0,2,3] [] [] t30521 = true := by
  decide +kernel
def t30520 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t30520_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,0,4,0,2,3] [8] [] t30520 = true := by
  decide +kernel
def t30519 : CertTree := (.branch false t57174 [(3,t57175),(4,t57176),(5,t57177),(6,t57178),(8,t57179)])
theorem t30519_ok : checkTreeNode 12 85 9 [1,7,6,0,0,0,0,4,0,2,3] [] [] t30519 = true := by
  dsimp only [t30519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57174_ok,t57175_ok,t57176_ok,t57177_ok,t57178_ok,t57179_ok]
  decide +kernel
def t15385 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15385_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,0,4,7,2,3] [] [] t15385 = true := by
  decide +kernel
def t15384 : CertTree := (.branch false t30538 [(1,t30539),(3,t30540),(4,t30541),(5,t30542),(8,t30543)])
theorem t15384_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,7,4,0,2,3] [] [] t15384 = true := by
  dsimp only [t15384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30538_ok,t30539_ok,t30540_ok,t30541_ok,t30542_ok,t30543_ok]
  decide +kernel
def t15383 : CertTree := (.branch false t30532 [(1,t30533),(3,t30534),(4,t30535),(6,t30536),(8,t30537)])
theorem t15383_ok : checkTreeNode 12 85 8 [1,0,6,0,0,7,0,4,0,2,3] [] [] t15383 = true := by
  dsimp only [t15383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30532_ok,t30533_ok,t30534_ok,t30535_ok,t30536_ok,t30537_ok]
  decide +kernel
def t15382 : CertTree := (.branch false t30526 [(1,t30527),(3,t30528),(5,t30529),(6,t30530),(8,t30531)])
theorem t15382_ok : checkTreeNode 12 85 8 [1,0,6,0,7,0,0,4,0,2,3] [] [] t15382 = true := by
  dsimp only [t15382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30526_ok,t30527_ok,t30528_ok,t30529_ok,t30530_ok,t30531_ok]
  decide +kernel
def t15381 : CertTree := (.branch false t30520 [(1,t30521),(4,t30522),(5,t30523),(6,t30524),(8,t30525)])
theorem t15381_ok : checkTreeNode 12 85 8 [1,0,6,7,0,0,0,4,0,2,3] [] [] t15381 = true := by
  dsimp only [t15381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30520_ok,t30521_ok,t30522_ok,t30523_ok,t30524_ok,t30525_ok]
  decide +kernel
def t15380 : CertTree := (.advance 0 2 t30519)
theorem t15380_ok : checkTreeNode 12 85 8 [1,7,6,0,0,0,0,4,0,2,3] [] [] t15380 = true := by
  dsimp only [t15380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30519_ok]
  decide +kernel
def t15379 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15379_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,0,4,0,2,3] [7] [] t15379 = true := by
  decide +kernel
def t7187 : CertTree := (.branch false t15379 [(1,t15380),(3,t15381),(4,t15382),(5,t15383),(6,t15384),(8,t15385)])
theorem t7187_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,0,4,0,2,3] [] [] t7187 = true := by
  dsimp only [t7187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15379_ok,t15380_ok,t15381_ok,t15382_ok,t15383_ok,t15384_ok,t15385_ok]
  decide +kernel
end Pure12L85
