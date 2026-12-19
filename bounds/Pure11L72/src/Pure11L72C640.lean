import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220462 : CertTree := (.conflictDup 4 6 7 10)
theorem t220462_ok : checkTreeNode 11 72 15 [1,2,8,0,6,14,5,7,9,4] [] [] t220462 = true := by
  decide +kernel
def t220461 : CertTree := (.conflictDup 3 5 7 10)
theorem t220461_ok : checkTreeNode 11 72 15 [1,2,8,14,6,0,5,7,9,4] [] [] t220461 = true := by
  decide +kernel
def t220460 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t220460_ok : checkTreeNode 11 72 15 [1,2,8,0,6,0,5,7,9,4] [14] [] t220460 = true := by
  decide +kernel
def t220459 : CertTree := (.conflictDup 2 4 7 9)
theorem t220459_ok : checkTreeNode 11 72 15 [1,2,7,14,6,11,5,13,8,4] [] [] t220459 = true := by
  decide +kernel
def t220458 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t220458_ok : checkTreeNode 11 72 15 [1,2,7,0,6,11,5,13,8,4] [14] [] t220458 = true := by
  decide +kernel
def t207980 : CertTree := (.conflictDup 2 5 5 9)
theorem t207980_ok : checkTreeNode 11 72 14 [1,2,13,9,7,10,5,6,8,4] [] [] t207980 = true := by
  decide +kernel
def t207979 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207979_ok : checkTreeNode 11 72 14 [1,2,0,9,7,10,5,6,8,4] [13] [] t207979 = true := by
  decide +kernel
def t207978 : CertTree := (.branch false t220460 [(3,t220461),(5,t220462)])
theorem t207978_ok : checkTreeNode 11 72 14 [1,2,8,0,6,0,5,7,9,4] [] [] t207978 = true := by
  dsimp only [t207978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220460_ok,t220461_ok,t220462_ok]
  decide +kernel
def t207977 : CertTree := (.conflictDup 4 7 7 9)
theorem t207977_ok : checkTreeNode 11 72 14 [1,2,8,0,6,9,5,7,13,4] [] [] t207977 = true := by
  decide +kernel
def t207976 : CertTree := (.conflictDup 2 4 5 8)
theorem t207976_ok : checkTreeNode 11 72 14 [1,2,8,13,6,9,5,7,0,4] [] [] t207976 = true := by
  decide +kernel
def t207975 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207975_ok : checkTreeNode 11 72 14 [1,2,8,0,6,9,5,7,0,4] [13] [] t207975 = true := by
  decide +kernel
def t207974 : CertTree := (.conflictDup 2 4 8 10)
theorem t207974_ok : checkTreeNode 11 72 14 [1,2,8,9,6,0,5,7,13,4] [] [] t207974 = true := by
  decide +kernel
def t207973 : CertTree := (.conflictDup 1 5 5 8)
theorem t207973_ok : checkTreeNode 11 72 14 [1,2,8,9,6,13,5,7,0,4] [] [] t207973 = true := by
  decide +kernel
def t207972 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t207972_ok : checkTreeNode 11 72 14 [1,2,8,9,6,0,5,7,0,4] [13] [] t207972 = true := by
  decide +kernel
def t207971 : CertTree := (.conflictDup 4 6 7 9)
theorem t207971_ok : checkTreeNode 11 72 14 [1,2,7,0,6,13,5,11,8,4] [] [] t207971 = true := by
  decide +kernel
def t207970 : CertTree := (.conflictDup 0 4 7 10)
theorem t207970_ok : checkTreeNode 11 72 14 [1,2,7,13,6,0,5,11,8,4] [] [] t207970 = true := by
  decide +kernel
def t207969 : CertTree := (.dual 1 [] [])
theorem t207969_ok : checkTreeNode 11 72 14 [1,2,7,0,6,0,5,11,8,4] [13] [] t207969 = true := by
  decide +kernel
def t207968 : CertTree := (.branch false t220458 [(3,t220459)])
theorem t207968_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,5,13,8,4] [] [] t207968 = true := by
  dsimp only [t207968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220458_ok,t220459_ok]
  decide +kernel
def t207967 : CertTree := (.conflictDup 1 4 4 7)
theorem t207967_ok : checkTreeNode 11 72 14 [1,2,7,13,6,11,5,0,8,4] [] [] t207967 = true := by
  decide +kernel
def t207966 : CertTree := (.dual 1 [] [])
theorem t207966_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,5,0,8,4] [13] [] t207966 = true := by
  decide +kernel
def t207965 : CertTree := (.conflictDup 0 4 7 9)
theorem t207965_ok : checkTreeNode 11 72 14 [1,2,7,11,6,0,5,13,8,4] [] [] t207965 = true := by
  decide +kernel
def t207964 : CertTree := (.conflictDup 2 4 5 7)
theorem t207964_ok : checkTreeNode 11 72 14 [1,2,7,11,6,13,5,0,8,4] [] [] t207964 = true := by
  decide +kernel
def t207963 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207963_ok : checkTreeNode 11 72 14 [1,2,7,11,6,0,5,0,8,4] [13] [] t207963 = true := by
  decide +kernel
def t184230 : CertTree := (.branch false t207979 [(2,t207980)])
theorem t184230_ok : checkTreeNode 11 72 13 [1,2,0,9,7,10,5,6,8,4] [] [] t184230 = true := by
  dsimp only [t184230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207979_ok,t207980_ok]
  decide +kernel
def t184229 : CertTree := (.advance 8 10 t207978)
theorem t184229_ok : checkTreeNode 11 72 13 [1,2,8,0,6,0,5,7,9,4] [] [] t184229 = true := by
  dsimp only [t184229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207978_ok]
  decide +kernel
def t184228 : CertTree := (.branch false t207975 [(3,t207976),(8,t207977)])
theorem t184228_ok : checkTreeNode 11 72 13 [1,2,8,0,6,9,5,7,0,4] [] [] t184228 = true := by
  dsimp only [t184228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207975_ok,t207976_ok,t207977_ok]
  decide +kernel
def t184227 : CertTree := (.branch false t207972 [(5,t207973),(8,t207974)])
theorem t184227_ok : checkTreeNode 11 72 13 [1,2,8,9,6,0,5,7,0,4] [] [] t184227 = true := by
  dsimp only [t184227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207972_ok,t207973_ok,t207974_ok]
  decide +kernel
def t184226 : CertTree := (.branch false t207969 [(3,t207970),(5,t207971)])
theorem t184226_ok : checkTreeNode 11 72 13 [1,2,7,0,6,0,5,11,8,4] [] [] t184226 = true := by
  dsimp only [t184226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207969_ok,t207970_ok,t207971_ok]
  decide +kernel
def t184225 : CertTree := (.branch false t207966 [(3,t207967),(7,t207968)])
theorem t184225_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,5,0,8,4] [] [] t184225 = true := by
  dsimp only [t184225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207966_ok,t207967_ok,t207968_ok]
  decide +kernel
def t184224 : CertTree := (.branch false t207963 [(5,t207964),(7,t207965)])
theorem t184224_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,5,0,8,4] [] [] t184224 = true := by
  dsimp only [t184224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207963_ok,t207964_ok,t207965_ok]
  decide +kernel
def t184223 : CertTree := (.conflictDup 4 7 7 10)
theorem t184223_ok : checkTreeNode 11 72 13 [1,2,7,0,6,12,5,8,11,4] [] [] t184223 = true := by
  decide +kernel
def t184222 : CertTree := (.conflictDup 2 4 7 9)
theorem t184222_ok : checkTreeNode 11 72 13 [1,2,7,12,6,0,5,8,11,4] [] [] t184222 = true := by
  decide +kernel
def t184221 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184221_ok : checkTreeNode 11 72 13 [1,2,7,0,6,0,5,8,11,4] [12] [] t184221 = true := by
  decide +kernel
def t184220 : CertTree := (.conflictDup 5 7 8 10)
theorem t184220_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,5,8,12,4] [] [] t184220 = true := by
  decide +kernel
def t184219 : CertTree := (.conflictDup 0 4 4 7)
theorem t184219_ok : checkTreeNode 11 72 13 [1,2,7,12,6,11,5,8,0,4] [] [] t184219 = true := by
  decide +kernel
def t184218 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184218_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,5,8,0,4] [12] [] t184218 = true := by
  decide +kernel
def t184217 : CertTree := (.conflictDup 2 5 7 10)
theorem t184217_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,5,8,12,4] [] [] t184217 = true := by
  decide +kernel
def t184216 : CertTree := (.conflictDup 3 5 5 7)
theorem t184216_ok : checkTreeNode 11 72 13 [1,2,7,11,6,12,5,8,0,4] [] [] t184216 = true := by
  decide +kernel
def t184215 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t184215_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,5,8,0,4] [12] [] t184215 = true := by
  decide +kernel
def t184214 : CertTree := (.conflictDup 6 8 8 10)
theorem t184214_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,5,11,12,4] [] [] t184214 = true := by
  decide +kernel
def t184213 : CertTree := (.conflictDup 2 4 4 7)
theorem t184213_ok : checkTreeNode 11 72 13 [1,2,7,12,6,8,5,11,0,4] [] [] t184213 = true := by
  decide +kernel
def t184212 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184212_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,5,11,0,4] [12] [] t184212 = true := by
  decide +kernel
def t152159 : CertTree := (.advance 8 10 t184230)
theorem t152159_ok : checkTreeNode 11 72 12 [1,2,0,9,7,10,5,6,8,4] [] [] t152159 = true := by
  dsimp only [t152159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184230_ok]
  decide +kernel
def t152158 : CertTree := (.advance 6 8 t184229)
theorem t152158_ok : checkTreeNode 11 72 12 [1,2,8,0,6,0,5,7,9,4] [] [] t152158 = true := by
  dsimp only [t152158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184229_ok]
  decide +kernel
def t152157 : CertTree := (.advance 6 8 t184228)
theorem t152157_ok : checkTreeNode 11 72 12 [1,2,8,0,6,9,5,7,0,4] [] [] t152157 = true := by
  dsimp only [t152157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184228_ok]
  decide +kernel
def t152156 : CertTree := (.advance 6 8 t184227)
theorem t152156_ok : checkTreeNode 11 72 12 [1,2,8,9,6,0,5,7,0,4] [] [] t152156 = true := by
  dsimp only [t152156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184227_ok]
  decide +kernel
def t152155 : CertTree := (.advance 8 10 t184226)
theorem t152155_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,5,11,8,4] [] [] t152155 = true := by
  dsimp only [t152155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184226_ok]
  decide +kernel
def t152154 : CertTree := (.advance 8 10 t184225)
theorem t152154_ok : checkTreeNode 11 72 12 [1,2,7,0,6,11,5,0,8,4] [] [] t152154 = true := by
  dsimp only [t152154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184225_ok]
  decide +kernel
def t152153 : CertTree := (.advance 8 10 t184224)
theorem t152153_ok : checkTreeNode 11 72 12 [1,2,7,11,6,0,5,0,8,4] [] [] t152153 = true := by
  dsimp only [t152153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184224_ok]
  decide +kernel
def t152152 : CertTree := (.dual 2 [(1,p 0x421018c6122106),(1,p 0x8420318c)] [])
theorem t152152_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,5,0,8,4] [11] [] t152152 = true := by
  decide +kernel
def t152151 : CertTree := (.branch false t184221 [(3,t184222),(5,t184223)])
theorem t152151_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,5,8,11,4] [] [] t152151 = true := by
  dsimp only [t152151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184221_ok,t184222_ok,t184223_ok]
  decide +kernel
def t152150 : CertTree := (.branch false t184218 [(3,t184219),(8,t184220)])
theorem t152150_ok : checkTreeNode 11 72 12 [1,2,7,0,6,11,5,8,0,4] [] [] t152150 = true := by
  dsimp only [t152150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184218_ok,t184219_ok,t184220_ok]
  decide +kernel
def t152149 : CertTree := (.branch false t184215 [(5,t184216),(8,t184217)])
theorem t152149_ok : checkTreeNode 11 72 12 [1,2,7,11,6,0,5,8,0,4] [] [] t152149 = true := by
  dsimp only [t152149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184215_ok,t184216_ok,t184217_ok]
  decide +kernel
def t152148 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152148_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,5,8,0,4] [11] [] t152148 = true := by
  decide +kernel
def t152147 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t152147_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,5,0,11,4] [] [] t152147 = true := by
  decide +kernel
def t152146 : CertTree := (.branch false t184212 [(3,t184213),(8,t184214)])
theorem t152146_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,5,11,0,4] [] [] t152146 = true := by
  dsimp only [t152146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184212_ok,t184213_ok,t184214_ok]
  decide +kernel
def t152145 : CertTree := (.dual 10000 [(3333,p 0xaa2420e),(3334,p 0x264210)] [])
theorem t152145_ok : checkTreeNode 11 72 12 [1,2,7,11,6,8,5,0,0,4] [] [] t152145 = true := by
  decide +kernel
def t152144 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t152144_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,5,0,0,4] [11] [] t152144 = true := by
  decide +kernel
def t114100 : CertTree := (.conflictDup 4 7 7 10)
theorem t114100_ok : checkTreeNode 11 72 11 [1,2,0,9,8,7,5,6,10,4] [] [] t114100 = true := by
  decide +kernel
def t114099 : CertTree := (.conflictDup 1 3 5 7)
theorem t114099_ok : checkTreeNode 11 72 11 [1,2,10,9,8,7,5,6,0,4] [] [] t114099 = true := by
  decide +kernel
def t114098 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114098_ok : checkTreeNode 11 72 11 [1,2,0,9,8,7,5,6,0,4] [10] [] t114098 = true := by
  decide +kernel
def t114097 : CertTree := (.conflictDup 3 5 5 8)
theorem t114097_ok : checkTreeNode 11 72 11 [1,2,0,8,10,7,5,6,9,4] [] [] t114097 = true := by
  decide +kernel
def t114096 : CertTree := (.conflictDup 0 3 8 10)
theorem t114096_ok : checkTreeNode 11 72 11 [1,2,10,8,0,7,5,6,9,4] [] [] t114096 = true := by
  decide +kernel
def t114095 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114095_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,5,6,9,4] [10] [] t114095 = true := by
  decide +kernel
def t114094 : CertTree := (.conflictDup 4 6 7 9)
theorem t114094_ok : checkTreeNode 11 72 11 [1,2,0,8,9,7,5,6,10,4] [] [] t114094 = true := by
  decide +kernel
def t114093 : CertTree := (.conflictDup 2 4 5 8)
theorem t114093_ok : checkTreeNode 11 72 11 [1,2,10,8,9,7,5,6,0,4] [] [] t114093 = true := by
  decide +kernel
def t114092 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114092_ok : checkTreeNode 11 72 11 [1,2,0,8,9,7,5,6,0,4] [10] [] t114092 = true := by
  decide +kernel
def t114091 : CertTree := (.advance 6 8 t152159)
theorem t114091_ok : checkTreeNode 11 72 11 [1,2,0,9,7,10,5,6,8,4] [] [] t114091 = true := by
  dsimp only [t114091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152159_ok]
  decide +kernel
def t114090 : CertTree := (.conflictDup 1 3 8 10)
theorem t114090_ok : checkTreeNode 11 72 11 [1,2,10,9,7,0,5,6,8,4] [] [] t114090 = true := by
  decide +kernel
def t114089 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t114089_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,5,6,8,4] [10] [] t114089 = true := by
  decide +kernel
def t114088 : CertTree := (.conflictDup 4 7 7 10)
theorem t114088_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,5,6,10,4] [] [] t114088 = true := by
  decide +kernel
def t114087 : CertTree := (.conflictDup 2 4 5 8)
theorem t114087_ok : checkTreeNode 11 72 11 [1,2,10,9,7,8,5,6,0,4] [] [] t114087 = true := by
  decide +kernel
def t114086 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114086_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,5,6,0,4] [10] [] t114086 = true := by
  decide +kernel
def t114085 : CertTree := (.conflictDup 5 7 8 10)
theorem t114085_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,5,6,10,4] [] [] t114085 = true := by
  decide +kernel
def t114084 : CertTree := (.conflictDup 1 4 5 8)
theorem t114084_ok : checkTreeNode 11 72 11 [1,2,10,8,7,9,5,6,0,4] [] [] t114084 = true := by
  decide +kernel
def t114083 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114083_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,5,6,0,4] [10] [] t114083 = true := by
  decide +kernel
def t114082 : CertTree := (.conflictDup 4 6 6 9)
theorem t114082_ok : checkTreeNode 11 72 11 [1,2,0,7,9,10,5,6,8,4] [] [] t114082 = true := by
  decide +kernel
def t114081 : CertTree := (.conflictDup 1 3 8 10)
theorem t114081_ok : checkTreeNode 11 72 11 [1,2,10,7,9,0,5,6,8,4] [] [] t114081 = true := by
  decide +kernel
def t114080 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t114080_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,5,6,8,4] [10] [] t114080 = true := by
  decide +kernel
def t114079 : CertTree := (.conflictDup 3 5 7 9)
theorem t114079_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,5,6,10,4] [] [] t114079 = true := by
  decide +kernel
def t114078 : CertTree := (.conflictDup 1 4 5 8)
theorem t114078_ok : checkTreeNode 11 72 11 [1,2,10,7,9,8,5,6,0,4] [] [] t114078 = true := by
  decide +kernel
def t114077 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114077_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,5,6,0,4] [10] [] t114077 = true := by
  decide +kernel
def t114076 : CertTree := (.conflictDup 5 7 8 10)
theorem t114076_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,5,6,10,4] [] [] t114076 = true := by
  decide +kernel
def t114075 : CertTree := (.conflictDup 0 4 5 8)
theorem t114075_ok : checkTreeNode 11 72 11 [1,2,10,7,8,9,5,6,0,4] [] [] t114075 = true := by
  decide +kernel
def t114074 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114074_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,5,6,0,4] [10] [] t114074 = true := by
  decide +kernel
def t114073 : CertTree := (.conflictDup 3 5 5 8)
theorem t114073_ok : checkTreeNode 11 72 11 [1,2,0,10,8,6,5,7,9,4] [] [] t114073 = true := by
  decide +kernel
def t114072 : CertTree := (.conflictDup 0 3 8 10)
theorem t114072_ok : checkTreeNode 11 72 11 [1,2,10,0,8,6,5,7,9,4] [] [] t114072 = true := by
  decide +kernel
def t114071 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t114071_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,5,7,9,4] [10] [] t114071 = true := by
  decide +kernel
def t114070 : CertTree := (.conflictDup 4 6 8 10)
theorem t114070_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,5,7,10,4] [] [] t114070 = true := by
  decide +kernel
def t114069 : CertTree := (.conflictDup 1 3 6 8)
theorem t114069_ok : checkTreeNode 11 72 11 [1,2,10,9,8,6,5,7,0,4] [] [] t114069 = true := by
  decide +kernel
def t114068 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114068_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,5,7,0,4] [10] [] t114068 = true := by
  decide +kernel
def t114067 : CertTree := (.conflictDup 4 6 7 9)
theorem t114067_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,5,7,9,4] [] [] t114067 = true := by
  decide +kernel
def t114066 : CertTree := (.conflictDup 0 3 8 10)
theorem t114066_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,5,7,9,4] [] [] t114066 = true := by
  decide +kernel
def t114065 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114065_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,5,7,9,4] [10] [] t114065 = true := by
  decide +kernel
def t114064 : CertTree := (.conflictDup 3 5 7 9)
theorem t114064_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,5,7,10,4] [] [] t114064 = true := by
  decide +kernel
def t114063 : CertTree := (.conflictDup 1 3 6 8)
theorem t114063_ok : checkTreeNode 11 72 11 [1,2,10,8,9,6,5,7,0,4] [] [] t114063 = true := by
  decide +kernel
def t114062 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114062_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,5,7,0,4] [10] [] t114062 = true := by
  decide +kernel
def t114061 : CertTree := (.conflictDup 3 5 7 9)
theorem t114061_ok : checkTreeNode 11 72 11 [1,2,0,10,7,6,5,9,8,4] [] [] t114061 = true := by
  decide +kernel
def t114060 : CertTree := (.conflictDup 1 3 8 10)
theorem t114060_ok : checkTreeNode 11 72 11 [1,2,10,0,7,6,5,9,8,4] [] [] t114060 = true := by
  decide +kernel
def t114059 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t114059_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,5,9,8,4] [10] [] t114059 = true := by
  decide +kernel
def t114058 : CertTree := (.conflictDup 3 6 7 10)
theorem t114058_ok : checkTreeNode 11 72 11 [1,2,0,9,7,6,5,10,8,4] [] [] t114058 = true := by
  decide +kernel
def t114057 : CertTree := (.conflictDup 1 3 8 10)
theorem t114057_ok : checkTreeNode 11 72 11 [1,2,10,9,7,6,5,0,8,4] [] [] t114057 = true := by
  decide +kernel
def t114056 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t114056_ok : checkTreeNode 11 72 11 [1,2,0,9,7,6,5,0,8,4] [10] [] t114056 = true := by
  decide +kernel
def t114055 : CertTree := (.conflictDup 6 8 8 10)
theorem t114055_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,5,9,10,4] [] [] t114055 = true := by
  decide +kernel
def t114054 : CertTree := (.conflictDup 1 4 5 8)
theorem t114054_ok : checkTreeNode 11 72 11 [1,2,10,8,7,6,5,9,0,4] [] [] t114054 = true := by
  decide +kernel
def t114053 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114053_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,5,9,0,4] [10] [] t114053 = true := by
  decide +kernel
def t114052 : CertTree := (.conflictDup 4 7 7 10)
theorem t114052_ok : checkTreeNode 11 72 11 [1,2,0,7,10,6,5,9,8,4] [] [] t114052 = true := by
  decide +kernel
def t114051 : CertTree := (.conflictDup 1 3 8 10)
theorem t114051_ok : checkTreeNode 11 72 11 [1,2,10,7,0,6,5,9,8,4] [] [] t114051 = true := by
  decide +kernel
def t114050 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114050_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,5,9,8,4] [10] [] t114050 = true := by
  decide +kernel
def t114049 : CertTree := (.conflictDup 3 6 7 10)
theorem t114049_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,5,10,8,4] [] [] t114049 = true := by
  decide +kernel
def t114048 : CertTree := (.conflictDup 1 3 8 10)
theorem t114048_ok : checkTreeNode 11 72 11 [1,2,10,7,9,6,5,0,8,4] [] [] t114048 = true := by
  decide +kernel
def t114047 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t114047_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,5,0,8,4] [10] [] t114047 = true := by
  decide +kernel
def t114046 : CertTree := (.conflictDup 3 6 7 10)
theorem t114046_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,5,8,10,4] [] [] t114046 = true := by
  decide +kernel
def t114045 : CertTree := (.conflictDup 0 3 6 8)
theorem t114045_ok : checkTreeNode 11 72 11 [1,2,10,7,9,6,5,8,0,4] [] [] t114045 = true := by
  decide +kernel
def t114044 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114044_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,5,8,0,4] [10] [] t114044 = true := by
  decide +kernel
def t114043 : CertTree := (.conflictDup 4 7 7 9)
theorem t114043_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,5,10,9,4] [] [] t114043 = true := by
  decide +kernel
def t114042 : CertTree := (.conflictDup 0 3 8 10)
theorem t114042_ok : checkTreeNode 11 72 11 [1,2,10,7,8,6,5,0,9,4] [] [] t114042 = true := by
  decide +kernel
def t114041 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t114041_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,5,0,9,4] [10] [] t114041 = true := by
  decide +kernel
def t114040 : CertTree := (.conflictDup 3 5 6 8)
theorem t114040_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,5,10,7,4] [] [] t114040 = true := by
  decide +kernel
def t114039 : CertTree := (.conflictDup 0 3 5 7)
theorem t114039_ok : checkTreeNode 11 72 11 [1,2,10,9,6,8,5,0,7,4] [] [] t114039 = true := by
  decide +kernel
def t114038 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t114038_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,5,0,7,4] [10] [] t114038 = true := by
  decide +kernel
def t114037 : CertTree := (.conflictDup 4 6 8 10)
theorem t114037_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,5,7,10,4] [] [] t114037 = true := by
  decide +kernel
def t114036 : CertTree := (.conflictDup 1 3 6 8)
theorem t114036_ok : checkTreeNode 11 72 11 [1,2,10,9,6,8,5,7,0,4] [] [] t114036 = true := by
  decide +kernel
def t114035 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114035_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,5,7,0,4] [10] [] t114035 = true := by
  decide +kernel
def t114034 : CertTree := (.conflictDup 4 6 7 9)
theorem t114034_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,5,7,9,4] [] [] t114034 = true := by
  decide +kernel
def t114033 : CertTree := (.conflictDup 0 3 8 10)
theorem t114033_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,5,7,9,4] [] [] t114033 = true := by
  decide +kernel
def t114032 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t114032_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,5,7,9,4] [10] [] t114032 = true := by
  decide +kernel
def t114031 : CertTree := (.advance 0 3 t152158)
theorem t114031_ok : checkTreeNode 11 72 11 [1,2,8,0,6,0,5,7,9,4] [] [] t114031 = true := by
  dsimp only [t114031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152158_ok]
  decide +kernel
def t114030 : CertTree := (.advance 0 3 t152157)
theorem t114030_ok : checkTreeNode 11 72 11 [1,2,8,0,6,9,5,7,0,4] [] [] t114030 = true := by
  dsimp only [t114030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152157_ok]
  decide +kernel
def t114029 : CertTree := (.advance 0 3 t152156)
theorem t114029_ok : checkTreeNode 11 72 11 [1,2,8,9,6,0,5,7,0,4] [] [] t114029 = true := by
  dsimp only [t114029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152156_ok]
  decide +kernel
def t114028 : CertTree := (.conflictDup 4 7 7 10)
theorem t114028_ok : checkTreeNode 11 72 11 [1,2,0,7,6,10,5,9,8,4] [] [] t114028 = true := by
  decide +kernel
def t114027 : CertTree := (.conflictDup 1 3 8 10)
theorem t114027_ok : checkTreeNode 11 72 11 [1,2,10,7,6,0,5,9,8,4] [] [] t114027 = true := by
  decide +kernel
def t114026 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t114026_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,5,9,8,4] [10] [] t114026 = true := by
  decide +kernel
def t114025 : CertTree := (.conflictDup 3 6 7 10)
theorem t114025_ok : checkTreeNode 11 72 11 [1,2,0,7,6,9,5,10,8,4] [] [] t114025 = true := by
  decide +kernel
def t114024 : CertTree := (.conflictDup 1 3 8 10)
theorem t114024_ok : checkTreeNode 11 72 11 [1,2,10,7,6,9,5,0,8,4] [] [] t114024 = true := by
  decide +kernel
def t114023 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t114023_ok : checkTreeNode 11 72 11 [1,2,0,7,6,9,5,0,8,4] [10] [] t114023 = true := by
  decide +kernel
def t114022 : CertTree := (.branch false t152152 [(3,t152153),(5,t152154),(7,t152155)])
theorem t114022_ok : checkTreeNode 11 72 11 [1,2,7,0,6,0,5,0,8,4] [] [] t114022 = true := by
  dsimp only [t114022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152152_ok,t152153_ok,t152154_ok,t152155_ok]
  decide +kernel
def t114021 : CertTree := (.branch false t152148 [(3,t152149),(5,t152150),(8,t152151)])
theorem t114021_ok : checkTreeNode 11 72 11 [1,2,7,0,6,0,5,8,0,4] [] [] t114021 = true := by
  dsimp only [t114021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152148_ok,t152149_ok,t152150_ok,t152151_ok]
  decide +kernel
def t114020 : CertTree := (.branch false t152144 [(3,t152145),(7,t152146),(8,t152147)])
theorem t114020_ok : checkTreeNode 11 72 11 [1,2,7,0,6,8,5,0,0,4] [] [] t114020 = true := by
  dsimp only [t114020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152144_ok,t152145_ok,t152146_ok,t152147_ok]
  decide +kernel
def t75278 : CertTree := (.conflictDup 4 6 7 9)
theorem t75278_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,5,6,9,4] [] [] t75278 = true := by
  decide +kernel
def t75277 : CertTree := (.branch false t114098 [(2,t114099),(8,t114100)])
theorem t75277_ok : checkTreeNode 11 72 10 [1,2,0,9,8,7,5,6,0,4] [] [] t75277 = true := by
  dsimp only [t75277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114098_ok,t114099_ok,t114100_ok]
  decide +kernel
def t75276 : CertTree := (.conflictDup 1 3 6 8)
theorem t75276_ok : checkTreeNode 11 72 10 [1,2,9,0,8,7,5,6,0,4] [] [] t75276 = true := by
  decide +kernel
def t75275 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75275_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,5,6,0,4] [9] [] t75275 = true := by
  decide +kernel
def t75274 : CertTree := (.branch false t114095 [(2,t114096),(4,t114097)])
theorem t75274_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,5,6,9,4] [] [] t75274 = true := by
  dsimp only [t75274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114095_ok,t114096_ok,t114097_ok]
  decide +kernel
def t75273 : CertTree := (.branch false t114092 [(2,t114093),(8,t114094)])
theorem t75273_ok : checkTreeNode 11 72 10 [1,2,0,8,9,7,5,6,0,4] [] [] t75273 = true := by
  dsimp only [t75273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114092_ok,t114093_ok,t114094_ok]
  decide +kernel
def t75272 : CertTree := (.conflictDup 1 3 6 8)
theorem t75272_ok : checkTreeNode 11 72 10 [1,2,9,8,0,7,5,6,0,4] [] [] t75272 = true := by
  decide +kernel
def t75271 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75271_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,5,6,0,4] [9] [] t75271 = true := by
  decide +kernel
def t75270 : CertTree := (.conflictDup 5 7 7 9)
theorem t75270_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,5,6,8,4] [] [] t75270 = true := by
  decide +kernel
def t75269 : CertTree := (.branch false t114089 [(2,t114090),(5,t114091)])
theorem t75269_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,5,6,8,4] [] [] t75269 = true := by
  dsimp only [t75269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114089_ok,t114090_ok,t114091_ok]
  decide +kernel
def t75268 : CertTree := (.conflictDup 0 3 8 10)
theorem t75268_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,5,6,8,4] [] [] t75268 = true := by
  decide +kernel
def t75267 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75267_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,5,6,8,4] [9] [] t75267 = true := by
  decide +kernel
def t75266 : CertTree := (.conflictDup 5 7 8 10)
theorem t75266_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,5,6,9,4] [] [] t75266 = true := by
  decide +kernel
def t75265 : CertTree := (.branch false t114086 [(2,t114087),(8,t114088)])
theorem t75265_ok : checkTreeNode 11 72 10 [1,2,0,9,7,8,5,6,0,4] [] [] t75265 = true := by
  dsimp only [t75265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114086_ok,t114087_ok,t114088_ok]
  decide +kernel
def t75264 : CertTree := (.conflictDup 1 3 6 8)
theorem t75264_ok : checkTreeNode 11 72 10 [1,2,9,0,7,8,5,6,0,4] [] [] t75264 = true := by
  decide +kernel
def t75263 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75263_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,5,6,0,4] [9] [] t75263 = true := by
  decide +kernel
def t75262 : CertTree := (.conflictDup 3 5 7 9)
theorem t75262_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,5,6,9,4] [] [] t75262 = true := by
  decide +kernel
def t75261 : CertTree := (.branch false t114083 [(2,t114084),(8,t114085)])
theorem t75261_ok : checkTreeNode 11 72 10 [1,2,0,8,7,9,5,6,0,4] [] [] t75261 = true := by
  dsimp only [t75261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114083_ok,t114084_ok,t114085_ok]
  decide +kernel
def t75260 : CertTree := (.conflictDup 1 3 6 8)
theorem t75260_ok : checkTreeNode 11 72 10 [1,2,9,8,7,0,5,6,0,4] [] [] t75260 = true := by
  decide +kernel
def t75259 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t75259_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,5,6,0,4] [9] [] t75259 = true := by
  decide +kernel
def t75258 : CertTree := (.conflictDup 5 7 7 9)
theorem t75258_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,5,6,8,4] [] [] t75258 = true := by
  decide +kernel
def t75257 : CertTree := (.branch false t114080 [(2,t114081),(5,t114082)])
theorem t75257_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,5,6,8,4] [] [] t75257 = true := by
  dsimp only [t75257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114080_ok,t114081_ok,t114082_ok]
  decide +kernel
def t75256 : CertTree := (.conflictDup 0 3 8 10)
theorem t75256_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,5,6,8,4] [] [] t75256 = true := by
  decide +kernel
def t75255 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75255_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,5,6,8,4] [9] [] t75255 = true := by
  decide +kernel
def t75254 : CertTree := (.conflictDup 5 7 8 10)
theorem t75254_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,5,6,9,4] [] [] t75254 = true := by
  decide +kernel
def t75253 : CertTree := (.branch false t114077 [(2,t114078),(8,t114079)])
theorem t75253_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,5,6,0,4] [] [] t75253 = true := by
  dsimp only [t75253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114077_ok,t114078_ok,t114079_ok]
  decide +kernel
def t75252 : CertTree := (.conflictDup 1 3 6 8)
theorem t75252_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,5,6,0,4] [] [] t75252 = true := by
  decide +kernel
def t75251 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75251_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,5,6,0,4] [9] [] t75251 = true := by
  decide +kernel
def t75250 : CertTree := (.conflictDup 3 5 7 9)
theorem t75250_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,5,6,9,4] [] [] t75250 = true := by
  decide +kernel
def t75249 : CertTree := (.branch false t114074 [(2,t114075),(8,t114076)])
theorem t75249_ok : checkTreeNode 11 72 10 [1,2,0,7,8,9,5,6,0,4] [] [] t75249 = true := by
  dsimp only [t75249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114074_ok,t114075_ok,t114076_ok]
  decide +kernel
def t75248 : CertTree := (.conflictDup 1 3 6 8)
theorem t75248_ok : checkTreeNode 11 72 10 [1,2,9,7,8,0,5,6,0,4] [] [] t75248 = true := by
  decide +kernel
def t75247 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t75247_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,5,6,0,4] [9] [] t75247 = true := by
  decide +kernel
def t75246 : CertTree := (.branch false t114071 [(2,t114072),(3,t114073)])
theorem t75246_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,5,7,9,4] [] [] t75246 = true := by
  dsimp only [t75246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114071_ok,t114072_ok,t114073_ok]
  decide +kernel
def t75245 : CertTree := (.branch false t114068 [(2,t114069),(8,t114070)])
theorem t75245_ok : checkTreeNode 11 72 10 [1,2,0,9,8,6,5,7,0,4] [] [] t75245 = true := by
  dsimp only [t75245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114068_ok,t114069_ok,t114070_ok]
  decide +kernel
def t75244 : CertTree := (.conflictDup 0 3 6 8)
theorem t75244_ok : checkTreeNode 11 72 10 [1,2,9,0,8,6,5,7,0,4] [] [] t75244 = true := by
  decide +kernel
def t75243 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75243_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,5,7,0,4] [9] [] t75243 = true := by
  decide +kernel
def t75242 : CertTree := (.branch false t114065 [(2,t114066),(4,t114067)])
theorem t75242_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,5,7,9,4] [] [] t75242 = true := by
  dsimp only [t75242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114065_ok,t114066_ok,t114067_ok]
  decide +kernel
def t75241 : CertTree := (.branch false t114062 [(2,t114063),(8,t114064)])
theorem t75241_ok : checkTreeNode 11 72 10 [1,2,0,8,9,6,5,7,0,4] [] [] t75241 = true := by
  dsimp only [t75241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114062_ok,t114063_ok,t114064_ok]
  decide +kernel
def t75240 : CertTree := (.conflictDup 0 3 6 8)
theorem t75240_ok : checkTreeNode 11 72 10 [1,2,9,8,0,6,5,7,0,4] [] [] t75240 = true := by
  decide +kernel
def t75239 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75239_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,5,7,0,4] [9] [] t75239 = true := by
  decide +kernel
def t75238 : CertTree := (.branch false t114059 [(2,t114060),(3,t114061)])
theorem t75238_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,5,9,8,4] [] [] t75238 = true := by
  dsimp only [t75238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114059_ok,t114060_ok,t114061_ok]
  decide +kernel
def t75237 : CertTree := (.branch false t114056 [(2,t114057),(7,t114058)])
theorem t75237_ok : checkTreeNode 11 72 10 [1,2,0,9,7,6,5,0,8,4] [] [] t75237 = true := by
  dsimp only [t75237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114056_ok,t114057_ok,t114058_ok]
  decide +kernel
def t75236 : CertTree := (.conflictDup 0 3 8 10)
theorem t75236_ok : checkTreeNode 11 72 10 [1,2,9,0,7,6,5,0,8,4] [] [] t75236 = true := by
  decide +kernel
def t75235 : CertTree := (.dual 9999 [(294,p 0x2a520e29061482913c718830c2),(294,p 0x2a520e290614828f34618828c2),(883,p 0x990838b1c318818c2)] [])
theorem t75235_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,5,0,8,4] [9] [] t75235 = true := by
  decide +kernel
def t75234 : CertTree := (.conflictDup 4 6 8 10)
theorem t75234_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,5,0,9,4] [] [] t75234 = true := by
  decide +kernel
def t75233 : CertTree := (.branch false t114053 [(2,t114054),(8,t114055)])
theorem t75233_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,5,9,0,4] [] [] t75233 = true := by
  dsimp only [t75233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114053_ok,t114054_ok,t114055_ok]
  decide +kernel
def t75232 : CertTree := (.conflictDup 1 3 5 7)
theorem t75232_ok : checkTreeNode 11 72 10 [1,2,9,8,7,6,5,0,0,4] [] [] t75232 = true := by
  decide +kernel
def t75231 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t75231_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,5,0,0,4] [9] [] t75231 = true := by
  decide +kernel
def t75230 : CertTree := (.branch false t114050 [(2,t114051),(4,t114052)])
theorem t75230_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,5,9,8,4] [] [] t75230 = true := by
  dsimp only [t75230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114050_ok,t114051_ok,t114052_ok]
  decide +kernel
def t75229 : CertTree := (.branch false t114047 [(2,t114048),(7,t114049)])
theorem t75229_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,5,0,8,4] [] [] t75229 = true := by
  dsimp only [t75229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114047_ok,t114048_ok,t114049_ok]
  decide +kernel
def t75228 : CertTree := (.conflictDup 0 3 8 10)
theorem t75228_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,5,0,8,4] [] [] t75228 = true := by
  decide +kernel
def t75227 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t75227_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,5,0,8,4] [9] [] t75227 = true := by
  decide +kernel
def t75226 : CertTree := (.conflictDup 6 8 8 10)
theorem t75226_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,5,8,9,4] [] [] t75226 = true := by
  decide +kernel
def t75225 : CertTree := (.branch false t114044 [(2,t114045),(8,t114046)])
theorem t75225_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,5,8,0,4] [] [] t75225 = true := by
  dsimp only [t75225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114044_ok,t114045_ok,t114046_ok]
  decide +kernel
def t75224 : CertTree := (.conflictDup 0 4 5 8)
theorem t75224_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,5,8,0,4] [] [] t75224 = true := by
  decide +kernel
def t75223 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75223_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,5,8,0,4] [9] [] t75223 = true := by
  decide +kernel
def t75222 : CertTree := (.branch false t114041 [(2,t114042),(7,t114043)])
theorem t75222_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,5,0,9,4] [] [] t75222 = true := by
  dsimp only [t75222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114041_ok,t114042_ok,t114043_ok]
  decide +kernel
def t75221 : CertTree := (.conflictDup 4 6 6 8)
theorem t75221_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,5,9,0,4] [] [] t75221 = true := by
  decide +kernel
def t75220 : CertTree := (.conflictDup 1 3 5 7)
theorem t75220_ok : checkTreeNode 11 72 10 [1,2,9,7,8,6,5,0,0,4] [] [] t75220 = true := by
  decide +kernel
def t75219 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t75219_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,5,0,0,4] [9] [] t75219 = true := by
  decide +kernel
def t75218 : CertTree := (.conflictDup 4 6 7 9)
theorem t75218_ok : checkTreeNode 11 72 10 [1,2,0,0,6,9,5,8,7,4] [] [] t75218 = true := by
  decide +kernel
def t75217 : CertTree := (.conflictDup 3 5 7 9)
theorem t75217_ok : checkTreeNode 11 72 10 [1,2,0,9,6,0,5,8,7,4] [] [] t75217 = true := by
  decide +kernel
def t75216 : CertTree := (.conflictDup 1 3 8 10)
theorem t75216_ok : checkTreeNode 11 72 10 [1,2,9,0,6,0,5,8,7,4] [] [] t75216 = true := by
  decide +kernel
def t75215 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75215_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,5,8,7,4] [9] [] t75215 = true := by
  decide +kernel
def t75214 : CertTree := (.conflictDup 4 6 6 8)
theorem t75214_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,5,9,7,4] [] [] t75214 = true := by
  decide +kernel
def t75213 : CertTree := (.branch false t114038 [(2,t114039),(7,t114040)])
theorem t75213_ok : checkTreeNode 11 72 10 [1,2,0,9,6,8,5,0,7,4] [] [] t75213 = true := by
  dsimp only [t75213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114038_ok,t114039_ok,t114040_ok]
  decide +kernel
def t75212 : CertTree := (.conflictDup 1 3 8 10)
theorem t75212_ok : checkTreeNode 11 72 10 [1,2,9,0,6,8,5,0,7,4] [] [] t75212 = true := by
  decide +kernel
def t75211 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t75211_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,5,0,7,4] [9] [] t75211 = true := by
  decide +kernel
def t75210 : CertTree := (.conflictDup 3 5 6 8)
theorem t75210_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,9,7,4] [] [] t75210 = true := by
  decide +kernel
def t75209 : CertTree := (.conflictDup 3 5 5 7)
theorem t75209_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,5,0,7,4] [] [] t75209 = true := by
  decide +kernel
def t75208 : CertTree := (.conflictDup 1 3 8 10)
theorem t75208_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,5,0,7,4] [] [] t75208 = true := by
  decide +kernel
def t75207 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t75207_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,0,7,4] [9] [] t75207 = true := by
  decide +kernel
def t75206 : CertTree := (.conflictDup 5 7 8 10)
theorem t75206_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,5,7,9,4] [] [] t75206 = true := by
  decide +kernel
def t75205 : CertTree := (.branch false t114035 [(2,t114036),(8,t114037)])
theorem t75205_ok : checkTreeNode 11 72 10 [1,2,0,9,6,8,5,7,0,4] [] [] t75205 = true := by
  dsimp only [t75205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114035_ok,t114036_ok,t114037_ok]
  decide +kernel
def t75204 : CertTree := (.conflictDup 0 3 6 8)
theorem t75204_ok : checkTreeNode 11 72 10 [1,2,9,0,6,8,5,7,0,4] [] [] t75204 = true := by
  decide +kernel
def t75203 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75203_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,5,7,0,4] [9] [] t75203 = true := by
  decide +kernel
def t75202 : CertTree := (.branch false t114032 [(2,t114033),(5,t114034)])
theorem t75202_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,7,9,4] [] [] t75202 = true := by
  dsimp only [t75202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114032_ok,t114033_ok,t114034_ok]
  decide +kernel
def t75201 : CertTree := (.conflictDup 3 5 5 7)
theorem t75201_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,5,7,0,4] [] [] t75201 = true := by
  decide +kernel
def t75200 : CertTree := (.conflictDup 0 3 6 8)
theorem t75200_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,5,7,0,4] [] [] t75200 = true := by
  decide +kernel
def t75199 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t75199_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,7,0,4] [9] [] t75199 = true := by
  decide +kernel
def t75198 : CertTree := (.advance 1 3 t114031)
theorem t75198_ok : checkTreeNode 11 72 10 [1,2,8,0,6,0,5,7,9,4] [] [] t75198 = true := by
  dsimp only [t75198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114031_ok]
  decide +kernel
def t75197 : CertTree := (.advance 1 3 t114030)
theorem t75197_ok : checkTreeNode 11 72 10 [1,2,8,0,6,9,5,7,0,4] [] [] t75197 = true := by
  dsimp only [t75197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114030_ok]
  decide +kernel
def t75196 : CertTree := (.advance 1 3 t114029)
theorem t75196_ok : checkTreeNode 11 72 10 [1,2,8,9,6,0,5,7,0,4] [] [] t75196 = true := by
  dsimp only [t75196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114029_ok]
  decide +kernel
def t75195 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t75195_ok : checkTreeNode 11 72 10 [1,2,8,0,6,0,5,7,0,4] [9] [] t75195 = true := by
  decide +kernel
def t75194 : CertTree := (.conflictDup 4 6 8 10)
theorem t75194_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,5,0,9,4] [] [] t75194 = true := by
  decide +kernel
def t75193 : CertTree := (.conflictDup 3 5 6 8)
theorem t75193_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,5,9,0,4] [] [] t75193 = true := by
  decide +kernel
def t75192 : CertTree := (.conflictDup 0 3 5 7)
theorem t75192_ok : checkTreeNode 11 72 10 [1,2,9,8,6,7,5,0,0,4] [] [] t75192 = true := by
  decide +kernel
def t75191 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t75191_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,5,0,0,4] [9] [] t75191 = true := by
  decide +kernel
def t75190 : CertTree := (.conflictDup 4 6 8 10)
theorem t75190_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,5,0,9,4] [] [] t75190 = true := by
  decide +kernel
def t75189 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t75189_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,5,9,0,4] [] [] t75189 = true := by
  decide +kernel
def t75188 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t75188_ok : checkTreeNode 11 72 10 [1,2,8,9,6,7,5,0,0,4] [] [] t75188 = true := by
  decide +kernel
def t75187 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t75187_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,5,0,0,4] [9] [] t75187 = true := by
  decide +kernel
def t75186 : CertTree := (.branch false t114026 [(2,t114027),(5,t114028)])
theorem t75186_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,5,9,8,4] [] [] t75186 = true := by
  dsimp only [t75186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114026_ok,t114027_ok,t114028_ok]
  decide +kernel
def t75185 : CertTree := (.branch false t114023 [(2,t114024),(7,t114025)])
theorem t75185_ok : checkTreeNode 11 72 10 [1,2,0,7,6,9,5,0,8,4] [] [] t75185 = true := by
  dsimp only [t75185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114023_ok,t114024_ok,t114025_ok]
  decide +kernel
def t75184 : CertTree := (.conflictDup 0 3 8 10)
theorem t75184_ok : checkTreeNode 11 72 10 [1,2,9,7,6,0,5,0,8,4] [] [] t75184 = true := by
  decide +kernel
def t75183 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t75183_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,5,0,8,4] [9] [] t75183 = true := by
  decide +kernel
def t75182 : CertTree := (.advance 0 3 t114022)
theorem t75182_ok : checkTreeNode 11 72 10 [1,2,7,0,6,0,5,0,8,4] [] [] t75182 = true := by
  dsimp only [t75182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114022_ok]
  decide +kernel
def t75181 : CertTree := (.advance 0 3 t114021)
theorem t75181_ok : checkTreeNode 11 72 10 [1,2,7,0,6,0,5,8,0,4] [] [] t75181 = true := by
  dsimp only [t75181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114021_ok]
  decide +kernel
def t75180 : CertTree := (.advance 0 3 t114020)
theorem t75180_ok : checkTreeNode 11 72 10 [1,2,7,0,6,8,5,0,0,4] [] [] t75180 = true := by
  dsimp only [t75180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114020_ok]
  decide +kernel
def t42372 : CertTree := (.conflictDup 5 7 8 10)
theorem t42372_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,5,6,8,4] [] [] t42372 = true := by
  decide +kernel
def t42371 : CertTree := (.branch false t75275 [(2,t75276),(3,t75277),(8,t75278)])
theorem t42371_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,5,6,0,4] [] [] t42371 = true := by
  dsimp only [t42371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75275_ok,t75276_ok,t75277_ok,t75278_ok]
  decide +kernel
def t42370 : CertTree := (.branch false t75271 [(2,t75272),(4,t75273),(8,t75274)])
theorem t42370_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,5,6,0,4] [] [] t42370 = true := by
  dsimp only [t42370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75271_ok,t75272_ok,t75273_ok,t75274_ok]
  decide +kernel
def t42369 : CertTree := (.conflictDup 0 3 6 8)
theorem t42369_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,5,6,0,4] [] [] t42369 = true := by
  decide +kernel
def t42368 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t42368_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,5,6,0,4] [8] [] t42368 = true := by
  decide +kernel
def t42367 : CertTree := (.branch false t75267 [(2,t75268),(3,t75269),(5,t75270)])
theorem t42367_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,6,8,4] [] [] t42367 = true := by
  dsimp only [t42367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75267_ok,t75268_ok,t75269_ok,t75270_ok]
  decide +kernel
def t42366 : CertTree := (.branch false t75263 [(2,t75264),(3,t75265),(8,t75266)])
theorem t42366_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,5,6,0,4] [] [] t42366 = true := by
  dsimp only [t42366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75263_ok,t75264_ok,t75265_ok,t75266_ok]
  decide +kernel
def t42365 : CertTree := (.branch false t75259 [(2,t75260),(5,t75261),(8,t75262)])
theorem t42365_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,5,6,0,4] [] [] t42365 = true := by
  dsimp only [t42365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75259_ok,t75260_ok,t75261_ok,t75262_ok]
  decide +kernel
def t42364 : CertTree := (.conflictDup 0 3 6 8)
theorem t42364_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,5,6,0,4] [] [] t42364 = true := by
  decide +kernel
def t42363 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t42363_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,6,0,4] [8] [] t42363 = true := by
  decide +kernel
def t42362 : CertTree := (.branch false t75255 [(2,t75256),(4,t75257),(5,t75258)])
theorem t42362_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,6,8,4] [] [] t42362 = true := by
  dsimp only [t42362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75255_ok,t75256_ok,t75257_ok,t75258_ok]
  decide +kernel
def t42361 : CertTree := (.branch false t75251 [(2,t75252),(4,t75253),(8,t75254)])
theorem t42361_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,5,6,0,4] [] [] t42361 = true := by
  dsimp only [t42361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75251_ok,t75252_ok,t75253_ok,t75254_ok]
  decide +kernel
def t42360 : CertTree := (.branch false t75247 [(2,t75248),(5,t75249),(8,t75250)])
theorem t42360_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,5,6,0,4] [] [] t42360 = true := by
  dsimp only [t42360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75247_ok,t75248_ok,t75249_ok,t75250_ok]
  decide +kernel
def t42359 : CertTree := (.conflictDup 0 3 6 8)
theorem t42359_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,5,6,0,4] [] [] t42359 = true := by
  decide +kernel
def t42358 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t42358_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,6,0,4] [8] [] t42358 = true := by
  decide +kernel
def t42357 : CertTree := (.conflictDup 6 8 8 10)
theorem t42357_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,5,7,8,4] [] [] t42357 = true := by
  decide +kernel
def t42356 : CertTree := (.branch false t75243 [(2,t75244),(3,t75245),(8,t75246)])
theorem t42356_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,5,7,0,4] [] [] t42356 = true := by
  dsimp only [t42356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75243_ok,t75244_ok,t75245_ok,t75246_ok]
  decide +kernel
def t42355 : CertTree := (.branch false t75239 [(2,t75240),(4,t75241),(8,t75242)])
theorem t42355_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,5,7,0,4] [] [] t42355 = true := by
  dsimp only [t42355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75239_ok,t75240_ok,t75241_ok,t75242_ok]
  decide +kernel
def t42354 : CertTree := (.conflictDup 0 3 5 7)
theorem t42354_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,5,7,0,4] [] [] t42354 = true := by
  decide +kernel
def t42353 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t42353_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,5,7,0,4] [8] [] t42353 = true := by
  decide +kernel
def t42352 : CertTree := (.branch false t75235 [(2,t75236),(3,t75237),(7,t75238)])
theorem t42352_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,5,0,8,4] [] [] t42352 = true := by
  dsimp only [t42352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75235_ok,t75236_ok,t75237_ok,t75238_ok]
  decide +kernel
def t42351 : CertTree := (.conflictDup 4 6 6 8)
theorem t42351_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,5,8,0,4] [] [] t42351 = true := by
  decide +kernel
def t42350 : CertTree := (.branch false t75231 [(2,t75232),(7,t75233),(8,t75234)])
theorem t42350_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,5,0,0,4] [] [] t42350 = true := by
  dsimp only [t42350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75231_ok,t75232_ok,t75233_ok,t75234_ok]
  decide +kernel
def t42349 : CertTree := (.conflictDup 0 3 5 7)
theorem t42349_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,5,0,0,4] [] [] t42349 = true := by
  decide +kernel
def t42348 : CertTree := (.dual 9999 [(833,p 0xaaa520e250610828f2c518828c2),(834,p 0x2a890838b1c318818c2)] [])
theorem t42348_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,5,0,0,4] [8] [] t42348 = true := by
  decide +kernel
def t42347 : CertTree := (.branch false t75227 [(2,t75228),(4,t75229),(7,t75230)])
theorem t42347_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,5,0,8,4] [] [] t42347 = true := by
  dsimp only [t42347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75227_ok,t75228_ok,t75229_ok,t75230_ok]
  decide +kernel
def t42346 : CertTree := (.branch false t75223 [(2,t75224),(4,t75225),(8,t75226)])
theorem t42346_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,5,8,0,4] [] [] t42346 = true := by
  dsimp only [t42346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75223_ok,t75224_ok,t75225_ok,t75226_ok]
  decide +kernel
def t42345 : CertTree := (.branch false t75219 [(2,t75220),(7,t75221),(8,t75222)])
theorem t42345_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,5,0,0,4] [] [] t42345 = true := by
  dsimp only [t42345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75219_ok,t75220_ok,t75221_ok,t75222_ok]
  decide +kernel
def t42344 : CertTree := (.conflictDup 0 3 5 7)
theorem t42344_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,5,0,0,4] [] [] t42344 = true := by
  decide +kernel
def t42343 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t42343_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,5,0,0,4] [8] [] t42343 = true := by
  decide +kernel
def t42342 : CertTree := (.branch false t75215 [(2,t75216),(3,t75217),(5,t75218)])
theorem t42342_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,8,7,4] [] [] t42342 = true := by
  dsimp only [t42342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75215_ok,t75216_ok,t75217_ok,t75218_ok]
  decide +kernel
def t42341 : CertTree := (.branch false t75211 [(2,t75212),(3,t75213),(7,t75214)])
theorem t42341_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,5,0,7,4] [] [] t42341 = true := by
  dsimp only [t42341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75211_ok,t75212_ok,t75213_ok,t75214_ok]
  decide +kernel
def t42340 : CertTree := (.branch false t75207 [(2,t75208),(5,t75209),(7,t75210)])
theorem t42340_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,5,0,7,4] [] [] t42340 = true := by
  dsimp only [t42340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75207_ok,t75208_ok,t75209_ok,t75210_ok]
  decide +kernel
def t42339 : CertTree := (.conflictDup 0 3 8 10)
theorem t42339_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,5,0,7,4] [] [] t42339 = true := by
  decide +kernel
def t42338 : CertTree := (.dual 10003 [(556,p 0x54a41c88e628f2c518828c2),(1666,p 0x4c841c78c628b1c318818c2),(1111,p 0x1084063182108)] [])
theorem t42338_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,0,7,4] [8] [] t42338 = true := by
  decide +kernel
def t42337 : CertTree := (.conflictDup 6 8 8 10)
theorem t42337_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,7,8,4] [] [] t42337 = true := by
  decide +kernel
def t42336 : CertTree := (.branch false t75203 [(2,t75204),(3,t75205),(8,t75206)])
theorem t42336_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,5,7,0,4] [] [] t42336 = true := by
  dsimp only [t42336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75203_ok,t75204_ok,t75205_ok,t75206_ok]
  decide +kernel
def t42335 : CertTree := (.branch false t75199 [(2,t75200),(5,t75201),(8,t75202)])
theorem t42335_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,5,7,0,4] [] [] t42335 = true := by
  dsimp only [t42335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75199_ok,t75200_ok,t75201_ok,t75202_ok]
  decide +kernel
def t42334 : CertTree := (.branch false t75195 [(3,t75196),(5,t75197),(8,t75198)])
theorem t42334_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,5,7,0,4] [] [] t42334 = true := by
  dsimp only [t42334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75195_ok,t75196_ok,t75197_ok,t75198_ok]
  decide +kernel
def t42333 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t42333_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,7,0,4] [8] [] t42333 = true := by
  decide +kernel
def t42332 : CertTree := (.conflictDup 5 7 8 10)
theorem t42332_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,5,0,8,4] [] [] t42332 = true := by
  decide +kernel
def t42331 : CertTree := (.conflictDup 4 6 6 8)
theorem t42331_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,5,8,0,4] [] [] t42331 = true := by
  decide +kernel
def t42330 : CertTree := (.branch false t75191 [(2,t75192),(7,t75193),(8,t75194)])
theorem t42330_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,5,0,0,4] [] [] t42330 = true := by
  dsimp only [t42330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75191_ok,t75192_ok,t75193_ok,t75194_ok]
  decide +kernel
def t42329 : CertTree := (.branch false t75187 [(3,t75188),(7,t75189),(8,t75190)])
theorem t42329_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,5,0,0,4] [] [] t42329 = true := by
  dsimp only [t42329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75187_ok,t75188_ok,t75189_ok,t75190_ok]
  decide +kernel
def t42328 : CertTree := (.dual 9999 [(833,p 0xaaa520e250610828f2c518828c2),(834,p 0x2a890838b1c318818c2)] [])
theorem t42328_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,5,0,0,4] [8] [] t42328 = true := by
  decide +kernel
def t42327 : CertTree := (.branch false t75183 [(2,t75184),(5,t75185),(7,t75186)])
theorem t42327_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,5,0,8,4] [] [] t42327 = true := by
  dsimp only [t42327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75183_ok,t75184_ok,t75185_ok,t75186_ok]
  decide +kernel
def t42326 : CertTree := (.conflictDup 3 5 6 8)
theorem t42326_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,5,8,0,4] [] [] t42326 = true := by
  decide +kernel
def t42325 : CertTree := (.conflictDup 3 5 5 7)
theorem t42325_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,5,0,0,4] [] [] t42325 = true := by
  decide +kernel
def t42324 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t42324_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,5,0,0,4] [] [] t42324 = true := by
  decide +kernel
def t42323 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t42323_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,5,0,0,4] [8] [] t42323 = true := by
  decide +kernel
def t42322 : CertTree := (.advance 1 3 t75182)
theorem t42322_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,5,0,8,4] [] [] t42322 = true := by
  dsimp only [t42322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75182_ok]
  decide +kernel
def t42321 : CertTree := (.advance 1 3 t75181)
theorem t42321_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,5,8,0,4] [] [] t42321 = true := by
  dsimp only [t42321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75181_ok]
  decide +kernel
def t42320 : CertTree := (.advance 1 3 t75180)
theorem t42320_ok : checkTreeNode 11 72 9 [1,2,7,0,6,8,5,0,0,4] [] [] t42320 = true := by
  dsimp only [t42320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75180_ok]
  decide +kernel
def t42319 : CertTree := (.dual 8 [(1,p 0x55521071e318a),(1,p 0x55121071e318a),(2,p 0x4c8420318c)] [])
theorem t42319_ok : checkTreeNode 11 72 9 [1,2,7,8,6,0,5,0,0,4] [] [] t42319 = true := by
  decide +kernel
def t42318 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t42318_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,5,0,0,4] [8] [] t42318 = true := by
  decide +kernel
def t20177 : CertTree := (.conflictDup 6 8 8 10)
theorem t20177_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,6,7,4] [] [] t20177 = true := by
  decide +kernel
def t20176 : CertTree := (.branch false t42368 [(2,t42369),(3,t42370),(4,t42371),(8,t42372)])
theorem t20176_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,5,6,0,4] [] [] t20176 = true := by
  dsimp only [t20176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42368_ok,t42369_ok,t42370_ok,t42371_ok,t42372_ok]
  decide +kernel
def t20175 : CertTree := (.branch false t42363 [(2,t42364),(3,t42365),(5,t42366),(8,t42367)])
theorem t20175_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,5,6,0,4] [] [] t20175 = true := by
  dsimp only [t20175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42363_ok,t42364_ok,t42365_ok,t42366_ok,t42367_ok]
  decide +kernel
def t20174 : CertTree := (.branch false t42358 [(2,t42359),(4,t42360),(5,t42361),(8,t42362)])
theorem t20174_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,5,6,0,4] [] [] t20174 = true := by
  dsimp only [t20174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42358_ok,t42359_ok,t42360_ok,t42361_ok,t42362_ok]
  decide +kernel
def t20173 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t20173_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,5,6,0,4] [] [] t20173 = true := by
  decide +kernel
def t20172 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t20172_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,6,0,4] [7] [] t20172 = true := by
  decide +kernel
def t20171 : CertTree := (.conflictDup 5 7 8 10)
theorem t20171_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,5,0,7,4] [] [] t20171 = true := by
  decide +kernel
def t20170 : CertTree := (.branch false t42353 [(2,t42354),(3,t42355),(4,t42356),(8,t42357)])
theorem t20170_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,5,7,0,4] [] [] t20170 = true := by
  dsimp only [t20170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42353_ok,t42354_ok,t42355_ok,t42356_ok,t42357_ok]
  decide +kernel
def t20169 : CertTree := (.branch false t42348 [(2,t42349),(3,t42350),(7,t42351),(8,t42352)])
theorem t20169_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,5,0,0,4] [] [] t20169 = true := by
  dsimp only [t20169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42348_ok,t42349_ok,t42350_ok,t42351_ok,t42352_ok]
  decide +kernel
def t20168 : CertTree := (.branch false t42343 [(2,t42344),(4,t42345),(7,t42346),(8,t42347)])
theorem t20168_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,5,0,0,4] [] [] t20168 = true := by
  dsimp only [t20168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42343_ok,t42344_ok,t42345_ok,t42346_ok,t42347_ok]
  decide +kernel
def t20167 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t20167_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,5,0,0,4] [] [] t20167 = true := by
  decide +kernel
def t20166 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3cd2c418820c2),(1,p 0x54842069218c6)] [])
theorem t20166_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,5,0,0,4] [7] [] t20166 = true := by
  decide +kernel
def t20165 : CertTree := (.branch false t42338 [(2,t42339),(3,t42340),(5,t42341),(7,t42342)])
theorem t20165_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,0,7,4] [] [] t20165 = true := by
  dsimp only [t20165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42338_ok,t42339_ok,t42340_ok,t42341_ok,t42342_ok]
  decide +kernel
def t20164 : CertTree := (.branch false t42333 [(2,t42334),(3,t42335),(5,t42336),(8,t42337)])
theorem t20164_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,7,0,4] [] [] t20164 = true := by
  dsimp only [t20164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42333_ok,t42334_ok,t42335_ok,t42336_ok,t42337_ok]
  decide +kernel
def t20163 : CertTree := (.branch false t42328 [(2,t42329),(3,t42330),(7,t42331),(8,t42332)])
theorem t20163_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,5,0,0,4] [] [] t20163 = true := by
  dsimp only [t20163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42328_ok,t42329_ok,t42330_ok,t42331_ok,t42332_ok]
  decide +kernel
def t20162 : CertTree := (.branch false t42323 [(2,t42324),(5,t42325),(7,t42326),(8,t42327)])
theorem t20162_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,5,0,0,4] [] [] t20162 = true := by
  dsimp only [t20162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42323_ok,t42324_ok,t42325_ok,t42326_ok,t42327_ok]
  decide +kernel
def t20161 : CertTree := (.branch false t42318 [(3,t42319),(5,t42320),(7,t42321),(8,t42322)])
theorem t20161_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,5,0,0,4] [] [] t20161 = true := by
  dsimp only [t20161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42318_ok,t42319_ok,t42320_ok,t42321_ok,t42322_ok]
  decide +kernel
def t20160 : CertTree := (.dual 10000 [(143,p 0x1554a41c990628f34518828c2),(286,p 0x1554a41c890628f34518828c2),(142,p 0x1554a41c890628f2c418820c2),(429,p 0x1554a41c88e628d2c418820c2),(571,p 0x1554841c78e628b1c318818c2)] [])
theorem t20160_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,0,0,4] [7] [] t20160 = true := by
  decide +kernel
def t7197 : CertTree := (.branch false t20172 [(2,t20173),(3,t20174),(4,t20175),(5,t20176),(8,t20177)])
theorem t7197_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,6,0,4] [] [] t7197 = true := by
  dsimp only [t7197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20172_ok,t20173_ok,t20174_ok,t20175_ok,t20176_ok,t20177_ok]
  decide +kernel
def t7196 : CertTree := (.branch false t20166 [(2,t20167),(3,t20168),(4,t20169),(7,t20170),(8,t20171)])
theorem t7196_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,5,0,0,4] [] [] t7196 = true := by
  dsimp only [t7196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20166_ok,t20167_ok,t20168_ok,t20169_ok,t20170_ok,t20171_ok]
  decide +kernel
def t7195 : CertTree := (.branch false t20160 [(2,t20161),(3,t20162),(5,t20163),(7,t20164),(8,t20165)])
theorem t7195_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,5,0,0,4] [] [] t7195 = true := by
  dsimp only [t7195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20160_ok,t20161_ok,t20162_ok,t20163_ok,t20164_ok,t20165_ok]
  decide +kernel
end Pure11L72
