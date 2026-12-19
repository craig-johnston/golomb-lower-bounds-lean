import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227646 : CertTree := (.conflictDup 3 5 7 10)
theorem t227646_ok : checkTreeNode 11 72 16 [5,1,8,10,12,11,2,15,4,3] [] [] t227646 = true := by
  decide +kernel
def t227645 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227645_ok : checkTreeNode 11 72 16 [5,1,8,10,12,11,2,0,4,3] [15] [] t227645 = true := by
  decide +kernel
def t224245 : CertTree := (.conflictDup 0 3 7 9)
theorem t224245_ok : checkTreeNode 11 72 15 [5,1,12,11,9,8,2,14,4,3] [] [] t224245 = true := by
  decide +kernel
def t224244 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t224244_ok : checkTreeNode 11 72 15 [5,1,12,11,9,8,2,0,4,3] [14] [] t224244 = true := by
  decide +kernel
def t224243 : CertTree := (.branch false t227645 [(7,t227646)])
theorem t224243_ok : checkTreeNode 11 72 15 [5,1,8,10,12,11,2,0,4,3] [] [] t224243 = true := by
  dsimp only [t224243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227645_ok,t227646_ok]
  decide +kernel
def t216338 : CertTree := (.branch false t224244 [(7,t224245)])
theorem t216338_ok : checkTreeNode 11 72 14 [5,1,12,11,9,8,2,0,4,3] [] [] t216338 = true := by
  dsimp only [t216338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224244_ok,t224245_ok]
  decide +kernel
def t216337 : CertTree := (.conflictDup 2 4 7 10)
theorem t216337_ok : checkTreeNode 11 72 14 [5,1,11,9,0,8,2,13,4,3] [] [] t216337 = true := by
  decide +kernel
def t216336 : CertTree := (.conflictDup 1 4 4 6)
theorem t216336_ok : checkTreeNode 11 72 14 [5,1,11,9,13,8,2,0,4,3] [] [] t216336 = true := by
  decide +kernel
def t216335 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t216335_ok : checkTreeNode 11 72 14 [5,1,11,9,0,8,2,0,4,3] [13] [] t216335 = true := by
  decide +kernel
def t216334 : CertTree := (.conflictDup 3 5 7 9)
theorem t216334_ok : checkTreeNode 11 72 14 [5,1,10,8,9,12,2,13,4,3] [] [] t216334 = true := by
  decide +kernel
def t216333 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216333_ok : checkTreeNode 11 72 14 [5,1,10,8,9,12,2,0,4,3] [13] [] t216333 = true := by
  decide +kernel
def t216332 : CertTree := (.advance 0 3 t224243)
theorem t216332_ok : checkTreeNode 11 72 14 [5,1,8,10,12,11,2,0,4,3] [] [] t216332 = true := by
  dsimp only [t216332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224243_ok]
  decide +kernel
def t200104 : CertTree := (.conflictDup 4 7 7 10)
theorem t200104_ok : checkTreeNode 11 72 13 [5,1,0,11,9,8,2,12,4,3] [] [] t200104 = true := by
  decide +kernel
def t200103 : CertTree := (.advance 1 3 t216338)
theorem t200103_ok : checkTreeNode 11 72 13 [5,1,12,11,9,8,2,0,4,3] [] [] t200103 = true := by
  dsimp only [t200103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216338_ok]
  decide +kernel
def t200102 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t200102_ok : checkTreeNode 11 72 13 [5,1,0,11,9,8,2,0,4,3] [12] [] t200102 = true := by
  decide +kernel
def t200101 : CertTree := (.conflictDup 4 6 7 10)
theorem t200101_ok : checkTreeNode 11 72 13 [5,1,0,9,11,8,2,12,4,3] [] [] t200101 = true := by
  decide +kernel
def t200100 : CertTree := (.conflictDup 2 4 4 7)
theorem t200100_ok : checkTreeNode 11 72 13 [5,1,12,9,11,8,2,0,4,3] [] [] t200100 = true := by
  decide +kernel
def t200099 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t200099_ok : checkTreeNode 11 72 13 [5,1,0,9,11,8,2,0,4,3] [12] [] t200099 = true := by
  decide +kernel
def t200098 : CertTree := (.branch false t216335 [(4,t216336),(7,t216337)])
theorem t200098_ok : checkTreeNode 11 72 13 [5,1,11,9,0,8,2,0,4,3] [] [] t200098 = true := by
  dsimp only [t200098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216335_ok,t216336_ok,t216337_ok]
  decide +kernel
def t200097 : CertTree := (.conflictDup 4 7 7 10)
theorem t200097_ok : checkTreeNode 11 72 13 [5,1,0,10,8,9,2,12,4,3] [] [] t200097 = true := by
  decide +kernel
def t200096 : CertTree := (.conflictDup 0 3 3 5)
theorem t200096_ok : checkTreeNode 11 72 13 [5,1,12,10,8,9,2,0,4,3] [] [] t200096 = true := by
  decide +kernel
def t200095 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t200095_ok : checkTreeNode 11 72 13 [5,1,0,10,8,9,2,0,4,3] [12] [] t200095 = true := by
  decide +kernel
def t200094 : CertTree := (.conflictDup 2 4 7 10)
theorem t200094_ok : checkTreeNode 11 72 13 [5,1,10,9,8,0,2,12,4,3] [] [] t200094 = true := by
  decide +kernel
def t200093 : CertTree := (.conflictDup 1 4 4 6)
theorem t200093_ok : checkTreeNode 11 72 13 [5,1,10,9,8,12,2,0,4,3] [] [] t200093 = true := by
  decide +kernel
def t200092 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200092_ok : checkTreeNode 11 72 13 [5,1,10,9,8,0,2,0,4,3] [12] [] t200092 = true := by
  decide +kernel
def t200091 : CertTree := (.conflictDup 4 6 7 10)
theorem t200091_ok : checkTreeNode 11 72 13 [5,1,9,0,8,11,2,12,4,3] [] [] t200091 = true := by
  decide +kernel
def t200090 : CertTree := (.conflictDup 2 4 4 7)
theorem t200090_ok : checkTreeNode 11 72 13 [5,1,9,12,8,11,2,0,4,3] [] [] t200090 = true := by
  decide +kernel
def t200089 : CertTree := (.dual 6 [(1,p 0x152907162106)] [])
theorem t200089_ok : checkTreeNode 11 72 13 [5,1,9,0,8,11,2,0,4,3] [12] [] t200089 = true := by
  decide +kernel
def t200088 : CertTree := (.conflictDup 3 5 7 10)
theorem t200088_ok : checkTreeNode 11 72 13 [5,1,9,11,8,0,2,12,4,3] [] [] t200088 = true := by
  decide +kernel
def t200087 : CertTree := (.conflictDup 2 4 4 6)
theorem t200087_ok : checkTreeNode 11 72 13 [5,1,9,11,8,12,2,0,4,3] [] [] t200087 = true := by
  decide +kernel
def t200086 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200086_ok : checkTreeNode 11 72 13 [5,1,9,11,8,0,2,0,4,3] [12] [] t200086 = true := by
  decide +kernel
def t200085 : CertTree := (.conflictDup 4 6 7 10)
theorem t200085_ok : checkTreeNode 11 72 13 [5,1,0,8,10,9,2,12,4,3] [] [] t200085 = true := by
  decide +kernel
def t200084 : CertTree := (.conflictDup 1 4 4 7)
theorem t200084_ok : checkTreeNode 11 72 13 [5,1,12,8,10,9,2,0,4,3] [] [] t200084 = true := by
  decide +kernel
def t200083 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t200083_ok : checkTreeNode 11 72 13 [5,1,0,8,10,9,2,0,4,3] [12] [] t200083 = true := by
  decide +kernel
def t200082 : CertTree := (.conflictDup 1 4 7 10)
theorem t200082_ok : checkTreeNode 11 72 13 [5,1,10,8,9,0,2,12,4,3] [] [] t200082 = true := by
  decide +kernel
def t200081 : CertTree := (.branch false t216333 [(7,t216334)])
theorem t200081_ok : checkTreeNode 11 72 13 [5,1,10,8,9,12,2,0,4,3] [] [] t200081 = true := by
  dsimp only [t200081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216333_ok,t216334_ok]
  decide +kernel
def t200080 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200080_ok : checkTreeNode 11 72 13 [5,1,10,8,9,0,2,0,4,3] [12] [] t200080 = true := by
  decide +kernel
def t200079 : CertTree := (.conflictDup 1 4 6 9)
theorem t200079_ok : checkTreeNode 11 72 13 [5,1,9,8,0,11,2,12,4,3] [] [] t200079 = true := by
  decide +kernel
def t200078 : CertTree := (.conflictDup 0 4 4 6)
theorem t200078_ok : checkTreeNode 11 72 13 [5,1,9,8,12,11,2,0,4,3] [] [] t200078 = true := by
  decide +kernel
def t200077 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200077_ok : checkTreeNode 11 72 13 [5,1,9,8,0,11,2,0,4,3] [12] [] t200077 = true := by
  decide +kernel
def t200076 : CertTree := (.conflictDup 3 5 7 10)
theorem t200076_ok : checkTreeNode 11 72 13 [5,1,9,8,11,0,2,12,4,3] [] [] t200076 = true := by
  decide +kernel
def t200075 : CertTree := (.conflictDup 0 4 4 6)
theorem t200075_ok : checkTreeNode 11 72 13 [5,1,9,8,11,12,2,0,4,3] [] [] t200075 = true := by
  decide +kernel
def t200074 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200074_ok : checkTreeNode 11 72 13 [5,1,9,8,11,0,2,0,4,3] [12] [] t200074 = true := by
  decide +kernel
def t200073 : CertTree := (.conflictDup 4 6 6 10)
theorem t200073_ok : checkTreeNode 11 72 13 [5,1,8,0,10,11,2,12,4,3] [] [] t200073 = true := by
  decide +kernel
def t200072 : CertTree := (.conflictDup 1 4 4 6)
theorem t200072_ok : checkTreeNode 11 72 13 [5,1,8,12,10,11,2,0,4,3] [] [] t200072 = true := by
  decide +kernel
def t200071 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200071_ok : checkTreeNode 11 72 13 [5,1,8,0,10,11,2,0,4,3] [12] [] t200071 = true := by
  decide +kernel
def t200070 : CertTree := (.conflictDup 2 4 7 10)
theorem t200070_ok : checkTreeNode 11 72 13 [5,1,8,11,10,0,2,12,4,3] [] [] t200070 = true := by
  decide +kernel
def t200069 : CertTree := (.conflictDup 0 3 5 7)
theorem t200069_ok : checkTreeNode 11 72 13 [5,1,8,11,10,12,2,0,4,3] [] [] t200069 = true := by
  decide +kernel
def t200068 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200068_ok : checkTreeNode 11 72 13 [5,1,8,11,10,0,2,0,4,3] [12] [] t200068 = true := by
  decide +kernel
def t200067 : CertTree := (.conflictDup 1 4 7 10)
theorem t200067_ok : checkTreeNode 11 72 13 [5,1,8,10,0,11,2,12,4,3] [] [] t200067 = true := by
  decide +kernel
def t200066 : CertTree := (.advance 5 7 t216332)
theorem t200066_ok : checkTreeNode 11 72 13 [5,1,8,10,12,11,2,0,4,3] [] [] t200066 = true := by
  dsimp only [t200066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216332_ok]
  decide +kernel
def t200065 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200065_ok : checkTreeNode 11 72 13 [5,1,8,10,0,11,2,0,4,3] [12] [] t200065 = true := by
  decide +kernel
def t200064 : CertTree := (.conflictDup 1 4 7 10)
theorem t200064_ok : checkTreeNode 11 72 13 [5,1,8,10,11,0,2,12,4,3] [] [] t200064 = true := by
  decide +kernel
def t200063 : CertTree := (.conflictDup 0 3 5 7)
theorem t200063_ok : checkTreeNode 11 72 13 [5,1,8,10,11,12,2,0,4,3] [] [] t200063 = true := by
  decide +kernel
def t200062 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200062_ok : checkTreeNode 11 72 13 [5,1,8,10,11,0,2,0,4,3] [12] [] t200062 = true := by
  decide +kernel
def t172987 : CertTree := (.conflictDup 4 6 6 9)
theorem t172987_ok : checkTreeNode 11 72 12 [5,1,0,0,9,8,2,11,4,3] [] [] t172987 = true := by
  decide +kernel
def t172986 : CertTree := (.branch false t200102 [(2,t200103),(7,t200104)])
theorem t172986_ok : checkTreeNode 11 72 12 [5,1,0,11,9,8,2,0,4,3] [] [] t172986 = true := by
  dsimp only [t172986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200102_ok,t200103_ok,t200104_ok]
  decide +kernel
def t172985 : CertTree := (.conflictDup 0 3 4 6)
theorem t172985_ok : checkTreeNode 11 72 12 [5,1,11,0,9,8,2,0,4,3] [] [] t172985 = true := by
  decide +kernel
def t172984 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t172984_ok : checkTreeNode 11 72 12 [5,1,0,0,9,8,2,0,4,3] [11] [] t172984 = true := by
  decide +kernel
def t172983 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t172983_ok : checkTreeNode 11 72 12 [5,1,0,9,0,8,2,11,4,3] [] [] t172983 = true := by
  decide +kernel
def t172982 : CertTree := (.branch false t200099 [(2,t200100),(7,t200101)])
theorem t172982_ok : checkTreeNode 11 72 12 [5,1,0,9,11,8,2,0,4,3] [] [] t172982 = true := by
  dsimp only [t172982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200099_ok,t200100_ok,t200101_ok]
  decide +kernel
def t172981 : CertTree := (.advance 1 3 t200098)
theorem t172981_ok : checkTreeNode 11 72 12 [5,1,11,9,0,8,2,0,4,3] [] [] t172981 = true := by
  dsimp only [t172981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200098_ok]
  decide +kernel
def t172980 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t172980_ok : checkTreeNode 11 72 12 [5,1,0,9,0,8,2,0,4,3] [11] [] t172980 = true := by
  decide +kernel
def t172979 : CertTree := (.branch false t200095 [(2,t200096),(7,t200097)])
theorem t172979_ok : checkTreeNode 11 72 12 [5,1,0,10,8,9,2,0,4,3] [] [] t172979 = true := by
  dsimp only [t172979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200095_ok,t200096_ok,t200097_ok]
  decide +kernel
def t172978 : CertTree := (.conflictDup 4 6 7 10)
theorem t172978_ok : checkTreeNode 11 72 12 [5,1,0,9,8,10,2,11,4,3] [] [] t172978 = true := by
  decide +kernel
def t172977 : CertTree := (.conflictDup 1 3 5 7)
theorem t172977_ok : checkTreeNode 11 72 12 [5,1,11,9,8,10,2,0,4,3] [] [] t172977 = true := by
  decide +kernel
def t172976 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172976_ok : checkTreeNode 11 72 12 [5,1,0,9,8,10,2,0,4,3] [11] [] t172976 = true := by
  decide +kernel
def t172975 : CertTree := (.branch false t200092 [(5,t200093),(7,t200094)])
theorem t172975_ok : checkTreeNode 11 72 12 [5,1,10,9,8,0,2,0,4,3] [] [] t172975 = true := by
  dsimp only [t172975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200092_ok,t200093_ok,t200094_ok]
  decide +kernel
def t172974 : CertTree := (.conflictDup 0 3 7 9)
theorem t172974_ok : checkTreeNode 11 72 12 [5,1,9,0,8,0,2,11,4,3] [] [] t172974 = true := by
  decide +kernel
def t172973 : CertTree := (.branch false t200089 [(3,t200090),(7,t200091)])
theorem t172973_ok : checkTreeNode 11 72 12 [5,1,9,0,8,11,2,0,4,3] [] [] t172973 = true := by
  dsimp only [t172973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200089_ok,t200090_ok,t200091_ok]
  decide +kernel
def t172972 : CertTree := (.branch false t200086 [(5,t200087),(7,t200088)])
theorem t172972_ok : checkTreeNode 11 72 12 [5,1,9,11,8,0,2,0,4,3] [] [] t172972 = true := by
  dsimp only [t172972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200086_ok,t200087_ok,t200088_ok]
  decide +kernel
def t172971 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172971_ok : checkTreeNode 11 72 12 [5,1,9,0,8,0,2,0,4,3] [11] [] t172971 = true := by
  decide +kernel
def t172970 : CertTree := (.branch false t200083 [(2,t200084),(7,t200085)])
theorem t172970_ok : checkTreeNode 11 72 12 [5,1,0,8,10,9,2,0,4,3] [] [] t172970 = true := by
  dsimp only [t172970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200083_ok,t200084_ok,t200085_ok]
  decide +kernel
def t172969 : CertTree := (.conflictDup 3 5 6 9)
theorem t172969_ok : checkTreeNode 11 72 12 [5,1,0,8,9,10,2,11,4,3] [] [] t172969 = true := by
  decide +kernel
def t172968 : CertTree := (.conflictDup 1 3 5 7)
theorem t172968_ok : checkTreeNode 11 72 12 [5,1,11,8,9,10,2,0,4,3] [] [] t172968 = true := by
  decide +kernel
def t172967 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t172967_ok : checkTreeNode 11 72 12 [5,1,0,8,9,10,2,0,4,3] [11] [] t172967 = true := by
  decide +kernel
def t172966 : CertTree := (.branch false t200080 [(5,t200081),(7,t200082)])
theorem t172966_ok : checkTreeNode 11 72 12 [5,1,10,8,9,0,2,0,4,3] [] [] t172966 = true := by
  dsimp only [t172966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200080_ok,t200081_ok,t200082_ok]
  decide +kernel
def t172965 : CertTree := (.conflictDup 1 4 7 10)
theorem t172965_ok : checkTreeNode 11 72 12 [5,1,9,8,0,0,2,11,4,3] [] [] t172965 = true := by
  decide +kernel
def t172964 : CertTree := (.branch false t200077 [(4,t200078),(7,t200079)])
theorem t172964_ok : checkTreeNode 11 72 12 [5,1,9,8,0,11,2,0,4,3] [] [] t172964 = true := by
  dsimp only [t172964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200077_ok,t200078_ok,t200079_ok]
  decide +kernel
def t172963 : CertTree := (.branch false t200074 [(5,t200075),(7,t200076)])
theorem t172963_ok : checkTreeNode 11 72 12 [5,1,9,8,11,0,2,0,4,3] [] [] t172963 = true := by
  dsimp only [t172963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200074_ok,t200075_ok,t200076_ok]
  decide +kernel
def t172962 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t172962_ok : checkTreeNode 11 72 12 [5,1,9,8,0,0,2,0,4,3] [11] [] t172962 = true := by
  decide +kernel
def t172961 : CertTree := (.dual 10000 [(294,p 0x3c731458a41852082102),(1471,p 0x1e398a2c420c2104),(588,p 0x1e318a24420c2104),(294,p 0x63182108),(882,p 0x318c)] [])
theorem t172961_ok : checkTreeNode 11 72 12 [5,1,8,0,10,0,2,11,4,3] [] [] t172961 = true := by
  decide +kernel
def t172960 : CertTree := (.branch false t200071 [(3,t200072),(7,t200073)])
theorem t172960_ok : checkTreeNode 11 72 12 [5,1,8,0,10,11,2,0,4,3] [] [] t172960 = true := by
  dsimp only [t172960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200071_ok,t200072_ok,t200073_ok]
  decide +kernel
def t172959 : CertTree := (.branch false t200068 [(5,t200069),(7,t200070)])
theorem t172959_ok : checkTreeNode 11 72 12 [5,1,8,11,10,0,2,0,4,3] [] [] t172959 = true := by
  dsimp only [t172959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200068_ok,t200069_ok,t200070_ok]
  decide +kernel
def t172958 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172958_ok : checkTreeNode 11 72 12 [5,1,8,0,10,0,2,0,4,3] [11] [] t172958 = true := by
  decide +kernel
def t172957 : CertTree := (.conflictDup 2 4 7 10)
theorem t172957_ok : checkTreeNode 11 72 12 [5,1,8,10,0,0,2,11,4,3] [] [] t172957 = true := by
  decide +kernel
def t172956 : CertTree := (.branch false t200065 [(4,t200066),(7,t200067)])
theorem t172956_ok : checkTreeNode 11 72 12 [5,1,8,10,0,11,2,0,4,3] [] [] t172956 = true := by
  dsimp only [t172956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200065_ok,t200066_ok,t200067_ok]
  decide +kernel
def t172955 : CertTree := (.branch false t200062 [(5,t200063),(7,t200064)])
theorem t172955_ok : checkTreeNode 11 72 12 [5,1,8,10,11,0,2,0,4,3] [] [] t172955 = true := by
  dsimp only [t172955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200062_ok,t200063_ok,t200064_ok]
  decide +kernel
def t172954 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t172954_ok : checkTreeNode 11 72 12 [5,1,8,10,0,0,2,0,4,3] [11] [] t172954 = true := by
  decide +kernel
def t137972 : CertTree := (.branch false t172984 [(2,t172985),(3,t172986),(7,t172987)])
theorem t137972_ok : checkTreeNode 11 72 11 [5,1,0,0,9,8,2,0,4,3] [] [] t137972 = true := by
  dsimp only [t137972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172984_ok,t172985_ok,t172986_ok,t172987_ok]
  decide +kernel
def t137971 : CertTree := (.branch false t172980 [(2,t172981),(4,t172982),(7,t172983)])
theorem t137971_ok : checkTreeNode 11 72 11 [5,1,0,9,0,8,2,0,4,3] [] [] t137971 = true := by
  dsimp only [t137971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172980_ok,t172981_ok,t172982_ok,t172983_ok]
  decide +kernel
def t137970 : CertTree := (.conflictDup 4 6 7 10)
theorem t137970_ok : checkTreeNode 11 72 11 [5,1,0,0,8,9,2,10,4,3] [] [] t137970 = true := by
  decide +kernel
def t137969 : CertTree := (.advance 5 7 t172979)
theorem t137969_ok : checkTreeNode 11 72 11 [5,1,0,10,8,9,2,0,4,3] [] [] t137969 = true := by
  dsimp only [t137969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172979_ok]
  decide +kernel
def t137968 : CertTree := (.conflictDup 1 3 5 7)
theorem t137968_ok : checkTreeNode 11 72 11 [5,1,10,0,8,9,2,0,4,3] [] [] t137968 = true := by
  decide +kernel
def t137967 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137967_ok : checkTreeNode 11 72 11 [5,1,0,0,8,9,2,0,4,3] [10] [] t137967 = true := by
  decide +kernel
def t137966 : CertTree := (.conflictDup 3 5 7 10)
theorem t137966_ok : checkTreeNode 11 72 11 [5,1,0,9,8,0,2,10,4,3] [] [] t137966 = true := by
  decide +kernel
def t137965 : CertTree := (.branch false t172976 [(2,t172977),(7,t172978)])
theorem t137965_ok : checkTreeNode 11 72 11 [5,1,0,9,8,10,2,0,4,3] [] [] t137965 = true := by
  dsimp only [t137965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172976_ok,t172977_ok,t172978_ok]
  decide +kernel
def t137964 : CertTree := (.advance 1 3 t172975)
theorem t137964_ok : checkTreeNode 11 72 11 [5,1,10,9,8,0,2,0,4,3] [] [] t137964 = true := by
  dsimp only [t137964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172975_ok]
  decide +kernel
def t137963 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137963_ok : checkTreeNode 11 72 11 [5,1,0,9,8,0,2,0,4,3] [10] [] t137963 = true := by
  decide +kernel
def t137962 : CertTree := (.branch false t172971 [(3,t172972),(5,t172973),(7,t172974)])
theorem t137962_ok : checkTreeNode 11 72 11 [5,1,9,0,8,0,2,0,4,3] [] [] t137962 = true := by
  dsimp only [t137962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172971_ok,t172972_ok,t172973_ok,t172974_ok]
  decide +kernel
def t137961 : CertTree := (.dual 9 [(1,p 0x1e294824418820c2),(1,p 0x1a29481c318818c2),(2,p 0x294a)] [])
theorem t137961_ok : checkTreeNode 11 72 11 [5,1,0,8,0,9,2,10,4,3] [] [] t137961 = true := by
  decide +kernel
def t137960 : CertTree := (.advance 5 7 t172970)
theorem t137960_ok : checkTreeNode 11 72 11 [5,1,0,8,10,9,2,0,4,3] [] [] t137960 = true := by
  dsimp only [t137960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172970_ok]
  decide +kernel
def t137959 : CertTree := (.conflictDup 1 3 5 7)
theorem t137959_ok : checkTreeNode 11 72 11 [5,1,10,8,0,9,2,0,4,3] [] [] t137959 = true := by
  decide +kernel
def t137958 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137958_ok : checkTreeNode 11 72 11 [5,1,0,8,0,9,2,0,4,3] [10] [] t137958 = true := by
  decide +kernel
def t137957 : CertTree := (.conflictDup 3 5 7 10)
theorem t137957_ok : checkTreeNode 11 72 11 [5,1,0,8,9,0,2,10,4,3] [] [] t137957 = true := by
  decide +kernel
def t137956 : CertTree := (.branch false t172967 [(2,t172968),(7,t172969)])
theorem t137956_ok : checkTreeNode 11 72 11 [5,1,0,8,9,10,2,0,4,3] [] [] t137956 = true := by
  dsimp only [t137956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172967_ok,t172968_ok,t172969_ok]
  decide +kernel
def t137955 : CertTree := (.advance 1 3 t172966)
theorem t137955_ok : checkTreeNode 11 72 11 [5,1,10,8,9,0,2,0,4,3] [] [] t137955 = true := by
  dsimp only [t137955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172966_ok]
  decide +kernel
def t137954 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137954_ok : checkTreeNode 11 72 11 [5,1,0,8,9,0,2,0,4,3] [10] [] t137954 = true := by
  decide +kernel
def t137953 : CertTree := (.branch false t172962 [(4,t172963),(5,t172964),(7,t172965)])
theorem t137953_ok : checkTreeNode 11 72 11 [5,1,9,8,0,0,2,0,4,3] [] [] t137953 = true := by
  dsimp only [t137953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172962_ok,t172963_ok,t172964_ok,t172965_ok]
  decide +kernel
def t137952 : CertTree := (.conflictDup 0 3 7 9)
theorem t137952_ok : checkTreeNode 11 72 11 [5,1,8,0,0,0,2,10,4,3] [] [] t137952 = true := by
  decide +kernel
def t137951 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t137951_ok : checkTreeNode 11 72 11 [5,1,8,0,0,10,2,0,4,3] [] [] t137951 = true := by
  decide +kernel
def t137950 : CertTree := (.branch false t172958 [(3,t172959),(5,t172960),(7,t172961)])
theorem t137950_ok : checkTreeNode 11 72 11 [5,1,8,0,10,0,2,0,4,3] [] [] t137950 = true := by
  dsimp only [t137950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172958_ok,t172959_ok,t172960_ok,t172961_ok]
  decide +kernel
def t137949 : CertTree := (.branch false t172954 [(4,t172955),(5,t172956),(7,t172957)])
theorem t137949_ok : checkTreeNode 11 72 11 [5,1,8,10,0,0,2,0,4,3] [] [] t137949 = true := by
  dsimp only [t137949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172954_ok,t172955_ok,t172956_ok,t172957_ok]
  decide +kernel
def t137948 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t137948_ok : checkTreeNode 11 72 11 [5,1,8,0,0,0,2,0,4,3] [10] [] t137948 = true := by
  decide +kernel
def t99078 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t99078_ok : checkTreeNode 11 72 10 [5,1,0,0,0,8,2,9,4,3] [] [] t99078 = true := by
  decide +kernel
def t99077 : CertTree := (.advance 5 7 t137972)
theorem t99077_ok : checkTreeNode 11 72 10 [5,1,0,0,9,8,2,0,4,3] [] [] t99077 = true := by
  dsimp only [t99077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137972_ok]
  decide +kernel
def t99076 : CertTree := (.advance 5 7 t137971)
theorem t99076_ok : checkTreeNode 11 72 10 [5,1,0,9,0,8,2,0,4,3] [] [] t99076 = true := by
  dsimp only [t99076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137971_ok]
  decide +kernel
def t99075 : CertTree := (.conflictDup 1 3 5 7)
theorem t99075_ok : checkTreeNode 11 72 10 [5,1,9,0,0,8,2,0,4,3] [] [] t99075 = true := by
  decide +kernel
def t99074 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t99074_ok : checkTreeNode 11 72 10 [5,1,0,0,0,8,2,0,4,3] [9] [] t99074 = true := by
  decide +kernel
def t99073 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t99073_ok : checkTreeNode 11 72 10 [5,1,0,0,8,0,2,9,4,3] [] [] t99073 = true := by
  decide +kernel
def t99072 : CertTree := (.branch false t137967 [(2,t137968),(3,t137969),(7,t137970)])
theorem t99072_ok : checkTreeNode 11 72 10 [5,1,0,0,8,9,2,0,4,3] [] [] t99072 = true := by
  dsimp only [t99072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137967_ok,t137968_ok,t137969_ok,t137970_ok]
  decide +kernel
def t99071 : CertTree := (.branch false t137963 [(2,t137964),(5,t137965),(7,t137966)])
theorem t99071_ok : checkTreeNode 11 72 10 [5,1,0,9,8,0,2,0,4,3] [] [] t99071 = true := by
  dsimp only [t99071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137963_ok,t137964_ok,t137965_ok,t137966_ok]
  decide +kernel
def t99070 : CertTree := (.advance 1 3 t137962)
theorem t99070_ok : checkTreeNode 11 72 10 [5,1,9,0,8,0,2,0,4,3] [] [] t99070 = true := by
  dsimp only [t99070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137962_ok]
  decide +kernel
def t99069 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99069_ok : checkTreeNode 11 72 10 [5,1,0,0,8,0,2,0,4,3] [9] [] t99069 = true := by
  decide +kernel
def t99068 : CertTree := (.dual 3 [(1,p 0x79a29481c318818c2)] [])
theorem t99068_ok : checkTreeNode 11 72 10 [5,1,0,8,0,0,2,9,4,3] [] [] t99068 = true := by
  decide +kernel
def t99067 : CertTree := (.branch false t137958 [(2,t137959),(4,t137960),(7,t137961)])
theorem t99067_ok : checkTreeNode 11 72 10 [5,1,0,8,0,9,2,0,4,3] [] [] t99067 = true := by
  dsimp only [t99067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137958_ok,t137959_ok,t137960_ok,t137961_ok]
  decide +kernel
def t99066 : CertTree := (.branch false t137954 [(2,t137955),(5,t137956),(7,t137957)])
theorem t99066_ok : checkTreeNode 11 72 10 [5,1,0,8,9,0,2,0,4,3] [] [] t99066 = true := by
  dsimp only [t99066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137954_ok,t137955_ok,t137956_ok,t137957_ok]
  decide +kernel
def t99065 : CertTree := (.advance 1 3 t137953)
theorem t99065_ok : checkTreeNode 11 72 10 [5,1,9,8,0,0,2,0,4,3] [] [] t99065 = true := by
  dsimp only [t99065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137953_ok]
  decide +kernel
def t99064 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99064_ok : checkTreeNode 11 72 10 [5,1,0,8,0,0,2,0,4,3] [9] [] t99064 = true := by
  decide +kernel
def t99063 : CertTree := (.branch false t137948 [(3,t137949),(4,t137950),(5,t137951),(7,t137952)])
theorem t99063_ok : checkTreeNode 11 72 10 [5,1,8,0,0,0,2,0,4,3] [] [] t99063 = true := by
  dsimp only [t99063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137948_ok,t137949_ok,t137950_ok,t137951_ok,t137952_ok]
  decide +kernel
def t60979 : CertTree := (.dual 1 [(1,p 0x1a59218c6)] [])
theorem t60979_ok : checkTreeNode 11 72 9 [5,1,0,0,0,0,2,8,4,3] [] [] t60979 = true := by
  decide +kernel
def t60978 : CertTree := (.branch false t99074 [(2,t99075),(3,t99076),(4,t99077),(7,t99078)])
theorem t60978_ok : checkTreeNode 11 72 9 [5,1,0,0,0,8,2,0,4,3] [] [] t60978 = true := by
  dsimp only [t60978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99074_ok,t99075_ok,t99076_ok,t99077_ok,t99078_ok]
  decide +kernel
def t60977 : CertTree := (.branch false t99069 [(2,t99070),(3,t99071),(5,t99072),(7,t99073)])
theorem t60977_ok : checkTreeNode 11 72 9 [5,1,0,0,8,0,2,0,4,3] [] [] t60977 = true := by
  dsimp only [t60977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99069_ok,t99070_ok,t99071_ok,t99072_ok,t99073_ok]
  decide +kernel
def t60976 : CertTree := (.branch false t99064 [(2,t99065),(4,t99066),(5,t99067),(7,t99068)])
theorem t60976_ok : checkTreeNode 11 72 9 [5,1,0,8,0,0,2,0,4,3] [] [] t60976 = true := by
  dsimp only [t60976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99064_ok,t99065_ok,t99066_ok,t99067_ok,t99068_ok]
  decide +kernel
def t60975 : CertTree := (.advance 1 3 t99063)
theorem t60975_ok : checkTreeNode 11 72 9 [5,1,8,0,0,0,2,0,4,3] [] [] t60975 = true := by
  dsimp only [t60975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99063_ok]
  decide +kernel
def t60974 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t60974_ok : checkTreeNode 11 72 9 [5,1,0,0,0,0,2,0,4,3] [8] [] t60974 = true := by
  decide +kernel
def t31127 : CertTree := (.branch false t60974 [(2,t60975),(3,t60976),(4,t60977),(5,t60978),(7,t60979)])
theorem t31127_ok : checkTreeNode 11 72 8 [5,1,0,0,0,0,2,0,4,3] [] [] t31127 = true := by
  dsimp only [t31127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60974_ok,t60975_ok,t60976_ok,t60977_ok,t60978_ok,t60979_ok]
  decide +kernel
def t13037 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13037_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,2,6,4,3] [] [] t13037 = true := by
  decide +kernel
def t13036 : CertTree := (.dual 100 [(6,p 0x54a41c520c29051e78e310b),(4,p 0x2a520e2106164883107),(1,p 0x3863105),(56,p 0x3)] [])
theorem t13036_ok : checkTreeNode 11 72 7 [0,1,0,0,5,6,2,0,4,3] [] [] t13036 = true := by
  decide +kernel
def t13035 : CertTree := (.dual 16 [(1,p 0x54a41c990628731058a3109),(1,p 0x54a41c88e628731058a3109),(4,p 0x5)] [])
theorem t13035_ok : checkTreeNode 11 72 7 [0,1,0,6,5,0,2,0,4,3] [] [] t13035 = true := by
  decide +kernel
def t13034 : CertTree := (.conflictDup 1 3 8 10)
theorem t13034_ok : checkTreeNode 11 72 7 [0,1,6,0,5,0,2,0,4,3] [] [] t13034 = true := by
  decide +kernel
def t13033 : CertTree := (.conflictDup 0 2 8 10)
theorem t13033_ok : checkTreeNode 11 72 7 [6,1,0,0,5,0,2,0,4,3] [] [] t13033 = true := by
  decide +kernel
def t13032 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13032_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,2,0,4,3] [6] [] t13032 = true := by
  decide +kernel
def t13031 : CertTree := (.dual 30 [(1,p 0x1544729068a310b),(2,p 0x113c62905883109),(2,p 0xf3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t13031_ok : checkTreeNode 11 72 7 [0,1,0,5,0,0,2,6,4,3] [] [] t13031 = true := by
  decide +kernel
def t13030 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t13030_ok : checkTreeNode 11 72 7 [0,1,0,5,0,6,2,0,4,3] [] [] t13030 = true := by
  decide +kernel
def t13029 : CertTree := (.dual 16 [(1,p 0x54a41c990628731058a3109),(1,p 0x54a41c88e628731058a3109),(4,p 0x5)] [])
theorem t13029_ok : checkTreeNode 11 72 7 [0,1,0,5,6,0,2,0,4,3] [] [] t13029 = true := by
  decide +kernel
def t13028 : CertTree := (.conflictDup 1 3 8 10)
theorem t13028_ok : checkTreeNode 11 72 7 [0,1,6,5,0,0,2,0,4,3] [] [] t13028 = true := by
  decide +kernel
def t13027 : CertTree := (.conflictDup 0 2 8 10)
theorem t13027_ok : checkTreeNode 11 72 7 [6,1,0,5,0,0,2,0,4,3] [] [] t13027 = true := by
  decide +kernel
def t13026 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t13026_ok : checkTreeNode 11 72 7 [0,1,0,5,0,0,2,0,4,3] [6] [] t13026 = true := by
  decide +kernel
def t13025 : CertTree := (.advance 8 10 t31127)
theorem t13025_ok : checkTreeNode 11 72 7 [5,1,0,0,0,0,2,0,4,3] [] [] t13025 = true := by
  dsimp only [t13025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31127_ok]
  decide +kernel
def t4189 : CertTree := (.conflictDup 6 8 8 10)
theorem t4189_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,2,5,4,3] [] [] t4189 = true := by
  decide +kernel
def t4188 : CertTree := (.conflictDup 5 7 8 10)
theorem t4188_ok : checkTreeNode 11 72 6 [0,1,0,0,0,5,2,0,4,3] [] [] t4188 = true := by
  decide +kernel
def t4187 : CertTree := (.branch false t13032 [(0,t13033),(2,t13034),(3,t13035),(5,t13036),(7,t13037)])
theorem t4187_ok : checkTreeNode 11 72 6 [0,1,0,0,5,0,2,0,4,3] [] [] t4187 = true := by
  dsimp only [t4187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13032_ok,t13033_ok,t13034_ok,t13035_ok,t13036_ok,t13037_ok]
  decide +kernel
def t4186 : CertTree := (.branch false t13026 [(0,t13027),(2,t13028),(4,t13029),(5,t13030),(7,t13031)])
theorem t4186_ok : checkTreeNode 11 72 6 [0,1,0,5,0,0,2,0,4,3] [] [] t4186 = true := by
  dsimp only [t4186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13026_ok,t13027_ok,t13028_ok,t13029_ok,t13030_ok,t13031_ok]
  decide +kernel
def t4185 : CertTree := (.dual 9999 [(769,p 0xa9483913cb14830a4109),(769,p 0xa94838f3cb1083084107),(770,p 0x1e5884205),(769,p 0x1a5884205),(769,p 0x68a5285)] [])
theorem t4185_ok : checkTreeNode 11 72 6 [0,1,5,0,0,0,2,0,4,3] [] [] t4185 = true := by
  decide +kernel
def t4184 : CertTree := (.advance 0 2 t13025)
theorem t4184_ok : checkTreeNode 11 72 6 [5,1,0,0,0,0,2,0,4,3] [] [] t4184 = true := by
  dsimp only [t4184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13025_ok]
  decide +kernel
def t4183 : CertTree := (.dual 30 [(1,p 0x1529072a89e68a310b),(2,p 0x1529072279a5883109),(2,p 0x29081e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t4183_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,2,0,4,3] [5] [] t4183 = true := by
  decide +kernel
def t1039 : CertTree := (.dual 50 [(3,p 0x2a525055144b14830a4109),(5,p 0x2a525045134b1083084107),(2,p 0x2a525044d34b1083084107),(1,p 0x54a4a089a6884207),(6,p 0x68a5285),(2,p 0x3)] [])
theorem t1039_ok : checkTreeNode 11 72 5 [0,1,4,0,0,0,0,2,0,3] [] [] t1039 = true := by
  decide +kernel
def t1037 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa89e68a310b),(2,p 0x54a4a0aa279a5883109),(2,p 0x54a4a079e6963863107),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t1037_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,0,2,0,3] [4] [] t1037 = true := by
  decide +kernel
def t1011 : CertTree := (.branch false t4183 [(0,t4184),(2,t4185),(3,t4186),(4,t4187),(5,t4188),(7,t4189)])
theorem t1011_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,2,0,4,3] [] [] t1011 = true := by
  dsimp only [t1011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4183_ok,t4184_ok,t4185_ok,t4186_ok,t4187_ok,t4188_ok,t4189_ok]
  decide +kernel
end Pure11L72
