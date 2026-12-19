import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230449 : CertTree := (.conflictDup 1 3 6 10)
theorem t230449_ok : checkTreeNode 11 72 19 [1,5,18,7,3,14,8,4,9,2] [16] [] t230449 = true := by
  decide +kernel
def t230448 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230448_ok : checkTreeNode 11 72 19 [1,5,0,7,3,14,8,4,9,2] [18,16] [] t230448 = true := by
  decide +kernel
def t230447 : CertTree := (.conflictDup 1 3 7 9)
theorem t230447_ok : checkTreeNode 11 72 19 [1,13,10,6,3,8,4,18,5,2] [] [] t230447 = true := by
  decide +kernel
def t230446 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230446_ok : checkTreeNode 11 72 19 [1,13,10,6,3,8,4,0,5,2] [18] [] t230446 = true := by
  decide +kernel
def t230083 : CertTree := (.branch false t230448 [(2,t230449)])
theorem t230083_ok : checkTreeNode 11 72 18 [1,5,0,7,3,14,8,4,9,2] [16] [] t230083 = true := by
  dsimp only [t230083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230448_ok,t230449_ok]
  decide +kernel
def t230082 : CertTree := (.branch false t230446 [(7,t230447)])
theorem t230082_ok : checkTreeNode 11 72 18 [1,13,10,6,3,8,4,0,5,2] [] [] t230082 = true := by
  dsimp only [t230082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230446_ok,t230447_ok]
  decide +kernel
def t229182 : CertTree := (.conflictDup 2 4 6 10)
theorem t229182_ok : checkTreeNode 11 72 17 [1,5,16,7,3,14,8,4,9,2] [] [] t229182 = true := by
  decide +kernel
def t229181 : CertTree := (.advance 4 6 t230083)
theorem t229181_ok : checkTreeNode 11 72 17 [1,5,0,7,3,14,8,4,9,2] [16] [] t229181 = true := by
  dsimp only [t229181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230083_ok]
  decide +kernel
def t229180 : CertTree := (.conflictDup 4 6 6 10)
theorem t229180_ok : checkTreeNode 11 72 17 [1,10,14,6,3,16,4,8,5,2] [] [] t229180 = true := by
  decide +kernel
def t229179 : CertTree := (.dual 4 [(1,p 0x1e398a)] [])
theorem t229179_ok : checkTreeNode 11 72 17 [1,10,14,6,3,0,4,8,5,2] [16] [] t229179 = true := by
  decide +kernel
def t229178 : CertTree := (.advance 3 6 t230082)
theorem t229178_ok : checkTreeNode 11 72 17 [1,13,10,6,3,8,4,0,5,2] [] [] t229178 = true := by
  dsimp only [t229178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230082_ok]
  decide +kernel
def t227075 : CertTree := (.branch false t229181 [(2,t229182)])
theorem t227075_ok : checkTreeNode 11 72 16 [1,5,0,7,3,14,8,4,9,2] [] [] t227075 = true := by
  dsimp only [t227075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229181_ok,t229182_ok]
  decide +kernel
def t227074 : CertTree := (.conflictDup 2 4 7 10)
theorem t227074_ok : checkTreeNode 11 72 16 [1,11,8,14,3,6,4,15,5,2] [] [] t227074 = true := by
  decide +kernel
def t227073 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t227073_ok : checkTreeNode 11 72 16 [1,11,8,14,3,6,4,0,5,2] [15] [] t227073 = true := by
  decide +kernel
def t227072 : CertTree := (.branch false t229179 [(5,t229180)])
theorem t227072_ok : checkTreeNode 11 72 16 [1,10,14,6,3,0,4,8,5,2] [] [] t227072 = true := by
  dsimp only [t227072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229179_ok,t229180_ok]
  decide +kernel
def t227071 : CertTree := (.advance 2 4 t229178)
theorem t227071_ok : checkTreeNode 11 72 16 [1,13,10,6,3,8,4,0,5,2] [] [] t227071 = true := by
  dsimp only [t227071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229178_ok]
  decide +kernel
def t223099 : CertTree := (.advance 7 10 t227075)
theorem t223099_ok : checkTreeNode 11 72 15 [1,5,0,7,3,14,8,4,9,2] [] [] t223099 = true := by
  dsimp only [t223099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227075_ok]
  decide +kernel
def t223098 : CertTree := (.conflictDup 2 4 6 9)
theorem t223098_ok : checkTreeNode 11 72 15 [1,5,14,7,3,0,8,4,9,2] [] [] t223098 = true := by
  decide +kernel
def t223097 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t223097_ok : checkTreeNode 11 72 15 [1,5,0,7,3,0,8,4,9,2] [14] [] t223097 = true := by
  decide +kernel
def t223096 : CertTree := (.conflictDup 1 3 7 9)
theorem t223096_ok : checkTreeNode 11 72 15 [1,11,8,0,3,6,4,14,5,2] [] [] t223096 = true := by
  decide +kernel
def t223095 : CertTree := (.branch false t227073 [(7,t227074)])
theorem t223095_ok : checkTreeNode 11 72 15 [1,11,8,14,3,6,4,0,5,2] [] [] t223095 = true := by
  dsimp only [t223095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227073_ok,t227074_ok]
  decide +kernel
def t223094 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t223094_ok : checkTreeNode 11 72 15 [1,11,8,0,3,6,4,0,5,2] [14] [] t223094 = true := by
  decide +kernel
def t223093 : CertTree := (.conflictDup 4 6 6 9)
theorem t223093_ok : checkTreeNode 11 72 15 [1,10,0,6,3,14,4,8,5,2] [] [] t223093 = true := by
  decide +kernel
def t223092 : CertTree := (.advance 7 10 t227072)
theorem t223092_ok : checkTreeNode 11 72 15 [1,10,14,6,3,0,4,8,5,2] [] [] t223092 = true := by
  dsimp only [t223092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227072_ok]
  decide +kernel
def t223091 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t223091_ok : checkTreeNode 11 72 15 [1,10,0,6,3,0,4,8,5,2] [14] [] t223091 = true := by
  decide +kernel
def t223090 : CertTree := (.advance 4 7 t227071)
theorem t223090_ok : checkTreeNode 11 72 15 [1,13,10,6,3,8,4,0,5,2] [] [] t223090 = true := by
  dsimp only [t223090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227071_ok]
  decide +kernel
def t223089 : CertTree := (.conflictDup 3 6 7 10)
theorem t223089_ok : checkTreeNode 11 72 15 [1,6,0,10,3,8,4,5,14,2] [] [] t223089 = true := by
  decide +kernel
def t223088 : CertTree := (.conflictDup 1 3 4 8)
theorem t223088_ok : checkTreeNode 11 72 15 [1,6,14,10,3,8,4,5,0,2] [] [] t223088 = true := by
  decide +kernel
def t223087 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t223087_ok : checkTreeNode 11 72 15 [1,6,0,10,3,8,4,5,0,2] [14] [] t223087 = true := by
  decide +kernel
def t213684 : CertTree := (.branch false t223097 [(2,t223098),(5,t223099)])
theorem t213684_ok : checkTreeNode 11 72 14 [1,5,0,7,3,0,8,4,9,2] [] [] t213684 = true := by
  dsimp only [t213684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223097_ok,t223098_ok,t223099_ok]
  decide +kernel
def t213683 : CertTree := (.branch false t223094 [(3,t223095),(7,t223096)])
theorem t213683_ok : checkTreeNode 11 72 14 [1,11,8,0,3,6,4,0,5,2] [] [] t213683 = true := by
  dsimp only [t213683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223094_ok,t223095_ok,t223096_ok]
  decide +kernel
def t213682 : CertTree := (.branch false t223091 [(2,t223092),(5,t223093)])
theorem t213682_ok : checkTreeNode 11 72 14 [1,10,0,6,3,0,4,8,5,2] [] [] t213682 = true := by
  dsimp only [t213682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223091_ok,t223092_ok,t223093_ok]
  decide +kernel
def t213681 : CertTree := (.conflictDup 3 6 6 8)
theorem t213681_ok : checkTreeNode 11 72 14 [1,0,10,6,3,8,4,13,5,2] [] [] t213681 = true := by
  decide +kernel
def t213680 : CertTree := (.advance 0 2 t223090)
theorem t213680_ok : checkTreeNode 11 72 14 [1,13,10,6,3,8,4,0,5,2] [] [] t213680 = true := by
  dsimp only [t213680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223090_ok]
  decide +kernel
def t213679 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213679_ok : checkTreeNode 11 72 14 [1,0,10,6,3,8,4,0,5,2] [13] [] t213679 = true := by
  decide +kernel
def t213678 : CertTree := (.branch false t223087 [(2,t223088),(8,t223089)])
theorem t213678_ok : checkTreeNode 11 72 14 [1,6,0,10,3,8,4,5,0,2] [] [] t213678 = true := by
  dsimp only [t213678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223087_ok,t223088_ok,t223089_ok]
  decide +kernel
def t213677 : CertTree := (.conflictDup 5 7 7 10)
theorem t213677_ok : checkTreeNode 11 72 14 [1,6,0,8,3,13,4,5,10,2] [] [] t213677 = true := by
  decide +kernel
def t213676 : CertTree := (.conflictDup 2 4 6 10)
theorem t213676_ok : checkTreeNode 11 72 14 [1,6,13,8,3,0,4,5,10,2] [] [] t213676 = true := by
  decide +kernel
def t213675 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t213675_ok : checkTreeNode 11 72 14 [1,6,0,8,3,0,4,5,10,2] [13] [] t213675 = true := by
  decide +kernel
def t194944 : CertTree := (.conflictDup 3 6 7 10)
theorem t194944_ok : checkTreeNode 11 72 13 [1,5,0,8,3,7,9,4,12,2] [] [] t194944 = true := by
  decide +kernel
def t194943 : CertTree := (.conflictDup 2 4 5 8)
theorem t194943_ok : checkTreeNode 11 72 13 [1,5,12,8,3,7,9,4,0,2] [] [] t194943 = true := by
  decide +kernel
def t194942 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194942_ok : checkTreeNode 11 72 13 [1,5,0,8,3,7,9,4,0,2] [12] [] t194942 = true := by
  decide +kernel
def t194941 : CertTree := (.advance 7 9 t213684)
theorem t194941_ok : checkTreeNode 11 72 13 [1,5,0,7,3,0,8,4,9,2] [] [] t194941 = true := by
  dsimp only [t194941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213684_ok]
  decide +kernel
def t194940 : CertTree := (.conflictDup 3 6 7 10)
theorem t194940_ok : checkTreeNode 11 72 13 [1,5,0,7,3,8,9,4,12,2] [] [] t194940 = true := by
  decide +kernel
def t194939 : CertTree := (.conflictDup 1 3 5 7)
theorem t194939_ok : checkTreeNode 11 72 13 [1,5,12,7,3,8,9,4,0,2] [] [] t194939 = true := by
  decide +kernel
def t194938 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194938_ok : checkTreeNode 11 72 13 [1,5,0,7,3,8,9,4,0,2] [12] [] t194938 = true := by
  decide +kernel
def t194937 : CertTree := (.conflictDup 2 4 7 10)
theorem t194937_ok : checkTreeNode 11 72 13 [1,0,8,11,3,6,4,12,5,2] [] [] t194937 = true := by
  decide +kernel
def t194936 : CertTree := (.conflictDup 0 2 4 7)
theorem t194936_ok : checkTreeNode 11 72 13 [1,12,8,11,3,6,4,0,5,2] [] [] t194936 = true := by
  decide +kernel
def t194935 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194935_ok : checkTreeNode 11 72 13 [1,0,8,11,3,6,4,0,5,2] [12] [] t194935 = true := by
  decide +kernel
def t194934 : CertTree := (.advance 4 7 t213683)
theorem t194934_ok : checkTreeNode 11 72 13 [1,11,8,0,3,6,4,0,5,2] [] [] t194934 = true := by
  dsimp only [t194934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213683_ok]
  decide +kernel
def t194933 : CertTree := (.advance 7 9 t213682)
theorem t194933_ok : checkTreeNode 11 72 13 [1,10,0,6,3,0,4,8,5,2] [] [] t194933 = true := by
  dsimp only [t194933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213682_ok]
  decide +kernel
def t194932 : CertTree := (.branch false t213679 [(1,t213680),(7,t213681)])
theorem t194932_ok : checkTreeNode 11 72 13 [1,0,10,6,3,8,4,0,5,2] [] [] t194932 = true := by
  dsimp only [t194932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213679_ok,t213680_ok,t213681_ok]
  decide +kernel
def t194931 : CertTree := (.conflictDup 0 3 7 10)
theorem t194931_ok : checkTreeNode 11 72 13 [1,10,8,6,3,0,4,12,5,2] [] [] t194931 = true := by
  decide +kernel
def t194930 : CertTree := (.conflictDup 0 3 4 7)
theorem t194930_ok : checkTreeNode 11 72 13 [1,10,8,6,3,12,4,0,5,2] [] [] t194930 = true := by
  decide +kernel
def t194929 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t194929_ok : checkTreeNode 11 72 13 [1,10,8,6,3,0,4,0,5,2] [12] [] t194929 = true := by
  decide +kernel
def t194928 : CertTree := (.conflictDup 2 5 7 9)
theorem t194928_ok : checkTreeNode 11 72 13 [1,9,6,8,3,0,4,12,5,2] [] [] t194928 = true := by
  decide +kernel
def t194927 : CertTree := (.conflictDup 0 3 5 7)
theorem t194927_ok : checkTreeNode 11 72 13 [1,9,6,8,3,12,4,0,5,2] [] [] t194927 = true := by
  decide +kernel
def t194926 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t194926_ok : checkTreeNode 11 72 13 [1,9,6,8,3,0,4,0,5,2] [12] [] t194926 = true := by
  decide +kernel
def t194925 : CertTree := (.conflictDup 4 6 7 10)
theorem t194925_ok : checkTreeNode 11 72 13 [1,6,0,11,3,12,4,5,8,2] [] [] t194925 = true := by
  decide +kernel
def t194924 : CertTree := (.conflictDup 0 3 6 10)
theorem t194924_ok : checkTreeNode 11 72 13 [1,6,12,11,3,0,4,5,8,2] [] [] t194924 = true := by
  decide +kernel
def t194923 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t194923_ok : checkTreeNode 11 72 13 [1,6,0,11,3,0,4,5,8,2] [12] [] t194923 = true := by
  decide +kernel
def t194922 : CertTree := (.advance 3 5 t213678)
theorem t194922_ok : checkTreeNode 11 72 13 [1,6,0,10,3,8,4,5,0,2] [] [] t194922 = true := by
  dsimp only [t194922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213678_ok]
  decide +kernel
def t194921 : CertTree := (.branch false t213675 [(2,t213676),(5,t213677)])
theorem t194921_ok : checkTreeNode 11 72 13 [1,6,0,8,3,0,4,5,10,2] [] [] t194921 = true := by
  dsimp only [t194921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213675_ok,t213676_ok,t213677_ok]
  decide +kernel
def t194920 : CertTree := (.conflictDup 5 7 8 10)
theorem t194920_ok : checkTreeNode 11 72 13 [1,6,0,8,3,10,4,5,12,2] [] [] t194920 = true := by
  decide +kernel
def t194919 : CertTree := (.conflictDup 0 3 5 8)
theorem t194919_ok : checkTreeNode 11 72 13 [1,6,12,8,3,10,4,5,0,2] [] [] t194919 = true := by
  decide +kernel
def t194918 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194918_ok : checkTreeNode 11 72 13 [1,6,0,8,3,10,4,5,0,2] [12] [] t194918 = true := by
  decide +kernel
def t194917 : CertTree := (.conflictDup 0 3 7 9)
theorem t194917_ok : checkTreeNode 11 72 13 [1,6,10,8,3,0,4,5,12,2] [] [] t194917 = true := by
  decide +kernel
def t194916 : CertTree := (.conflictDup 2 5 5 8)
theorem t194916_ok : checkTreeNode 11 72 13 [1,6,10,8,3,12,4,5,0,2] [] [] t194916 = true := by
  decide +kernel
def t194915 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t194915_ok : checkTreeNode 11 72 13 [1,6,10,8,3,0,4,5,0,2] [12] [] t194915 = true := by
  decide +kernel
def t166156 : CertTree := (.conflictDup 0 3 8 10)
theorem t166156_ok : checkTreeNode 11 72 12 [1,7,5,0,3,6,10,4,11,2] [] [] t166156 = true := by
  decide +kernel
def t166155 : CertTree := (.conflictDup 3 5 6 8)
theorem t166155_ok : checkTreeNode 11 72 12 [1,7,5,11,3,6,10,4,0,2] [] [] t166155 = true := by
  decide +kernel
def t166154 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t166154_ok : checkTreeNode 11 72 12 [1,7,5,0,3,6,10,4,0,2] [11] [] t166154 = true := by
  decide +kernel
def t166153 : CertTree := (.branch false t194942 [(2,t194943),(8,t194944)])
theorem t166153_ok : checkTreeNode 11 72 12 [1,5,0,8,3,7,9,4,0,2] [] [] t166153 = true := by
  dsimp only [t166153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194942_ok,t194943_ok,t194944_ok]
  decide +kernel
def t166152 : CertTree := (.advance 6 8 t194941)
theorem t166152_ok : checkTreeNode 11 72 12 [1,5,0,7,3,0,8,4,9,2] [] [] t166152 = true := by
  dsimp only [t166152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194941_ok]
  decide +kernel
def t166151 : CertTree := (.conflictDup 0 3 7 9)
theorem t166151_ok : checkTreeNode 11 72 12 [1,5,9,7,3,0,8,4,11,2] [] [] t166151 = true := by
  decide +kernel
def t166150 : CertTree := (.conflictDup 2 5 5 7)
theorem t166150_ok : checkTreeNode 11 72 12 [1,5,9,7,3,11,8,4,0,2] [] [] t166150 = true := by
  decide +kernel
def t166149 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t166149_ok : checkTreeNode 11 72 12 [1,5,9,7,3,0,8,4,0,2] [11] [] t166149 = true := by
  decide +kernel
def t166148 : CertTree := (.branch false t194938 [(2,t194939),(8,t194940)])
theorem t166148_ok : checkTreeNode 11 72 12 [1,5,0,7,3,8,9,4,0,2] [] [] t166148 = true := by
  dsimp only [t166148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194938_ok,t194939_ok,t194940_ok]
  decide +kernel
def t166147 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(1666,p 0x10840a1082)] [])
theorem t166147_ok : checkTreeNode 11 72 12 [1,0,8,0,3,6,4,11,5,2] [] [] t166147 = true := by
  decide +kernel
def t166146 : CertTree := (.branch false t194935 [(1,t194936),(7,t194937)])
theorem t166146_ok : checkTreeNode 11 72 12 [1,0,8,11,3,6,4,0,5,2] [] [] t166146 = true := by
  dsimp only [t166146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194935_ok,t194936_ok,t194937_ok]
  decide +kernel
def t166145 : CertTree := (.advance 0 2 t194934)
theorem t166145_ok : checkTreeNode 11 72 12 [1,11,8,0,3,6,4,0,5,2] [] [] t166145 = true := by
  dsimp only [t166145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194934_ok]
  decide +kernel
def t166144 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t166144_ok : checkTreeNode 11 72 12 [1,0,8,0,3,6,4,0,5,2] [11] [] t166144 = true := by
  decide +kernel
def t166143 : CertTree := (.advance 6 8 t194933)
theorem t166143_ok : checkTreeNode 11 72 12 [1,10,0,6,3,0,4,8,5,2] [] [] t166143 = true := by
  dsimp only [t166143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194933_ok]
  decide +kernel
def t166142 : CertTree := (.advance 5 7 t194932)
theorem t166142_ok : checkTreeNode 11 72 12 [1,0,10,6,3,8,4,0,5,2] [] [] t166142 = true := by
  dsimp only [t166142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194932_ok]
  decide +kernel
def t166141 : CertTree := (.branch false t194929 [(5,t194930),(7,t194931)])
theorem t166141_ok : checkTreeNode 11 72 12 [1,10,8,6,3,0,4,0,5,2] [] [] t166141 = true := by
  dsimp only [t166141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194929_ok,t194930_ok,t194931_ok]
  decide +kernel
def t166140 : CertTree := (.branch false t194926 [(5,t194927),(7,t194928)])
theorem t166140_ok : checkTreeNode 11 72 12 [1,9,6,8,3,0,4,0,5,2] [] [] t166140 = true := by
  dsimp only [t166140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194926_ok,t194927_ok,t194928_ok]
  decide +kernel
def t166139 : CertTree := (.conflictDup 2 4 7 9)
theorem t166139_ok : checkTreeNode 11 72 12 [1,8,6,10,3,0,4,11,5,2] [] [] t166139 = true := by
  decide +kernel
def t166138 : CertTree := (.conflictDup 0 3 5 7)
theorem t166138_ok : checkTreeNode 11 72 12 [1,8,6,10,3,11,4,0,5,2] [] [] t166138 = true := by
  decide +kernel
def t166137 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t166137_ok : checkTreeNode 11 72 12 [1,8,6,10,3,0,4,0,5,2] [11] [] t166137 = true := by
  decide +kernel
def t166136 : CertTree := (.conflictDup 0 3 6 8)
theorem t166136_ok : checkTreeNode 11 72 12 [1,8,6,0,3,0,4,11,5,2] [10] [] t166136 = true := by
  decide +kernel
def t166135 : CertTree := (.conflictDup 0 3 5 7)
theorem t166135_ok : checkTreeNode 11 72 12 [1,8,6,0,3,11,4,0,5,2] [10] [] t166135 = true := by
  decide +kernel
def t166134 : CertTree := (.conflictDup 1 3 3 5)
theorem t166134_ok : checkTreeNode 11 72 12 [1,8,6,11,3,0,4,0,5,2] [10] [] t166134 = true := by
  decide +kernel
def t166133 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t166133_ok : checkTreeNode 11 72 12 [1,8,6,0,3,0,4,0,5,2] [11,10] [] t166133 = true := by
  decide +kernel
def t166132 : CertTree := (.conflictDup 5 7 7 9)
theorem t166132_ok : checkTreeNode 11 72 12 [1,7,6,0,3,11,4,5,10,2] [] [] t166132 = true := by
  decide +kernel
def t166131 : CertTree := (.conflictDup 2 4 7 10)
theorem t166131_ok : checkTreeNode 11 72 12 [1,7,6,11,3,0,4,5,10,2] [] [] t166131 = true := by
  decide +kernel
def t166130 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t166130_ok : checkTreeNode 11 72 12 [1,7,6,0,3,0,4,5,10,2] [11] [] t166130 = true := by
  decide +kernel
def t166129 : CertTree := (.conflictDup 5 7 7 10)
theorem t166129_ok : checkTreeNode 11 72 12 [1,6,0,0,3,11,4,5,8,2] [] [] t166129 = true := by
  decide +kernel
def t166128 : CertTree := (.branch false t194923 [(2,t194924),(5,t194925)])
theorem t166128_ok : checkTreeNode 11 72 12 [1,6,0,11,3,0,4,5,8,2] [] [] t166128 = true := by
  dsimp only [t166128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194923_ok,t194924_ok,t194925_ok]
  decide +kernel
def t166127 : CertTree := (.conflictDup 1 3 6 9)
theorem t166127_ok : checkTreeNode 11 72 12 [1,6,11,0,3,0,4,5,8,2] [] [] t166127 = true := by
  decide +kernel
def t166126 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t166126_ok : checkTreeNode 11 72 12 [1,6,0,0,3,0,4,5,8,2] [11] [] t166126 = true := by
  decide +kernel
def t166125 : CertTree := (.advance 5 7 t194922)
theorem t166125_ok : checkTreeNode 11 72 12 [1,6,0,10,3,8,4,5,0,2] [] [] t166125 = true := by
  dsimp only [t166125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194922_ok]
  decide +kernel
def t166124 : CertTree := (.advance 8 10 t194921)
theorem t166124_ok : checkTreeNode 11 72 12 [1,6,0,8,3,0,4,5,10,2] [] [] t166124 = true := by
  dsimp only [t166124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194921_ok]
  decide +kernel
def t166123 : CertTree := (.branch false t194918 [(2,t194919),(8,t194920)])
theorem t166123_ok : checkTreeNode 11 72 12 [1,6,0,8,3,10,4,5,0,2] [] [] t166123 = true := by
  dsimp only [t166123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194918_ok,t194919_ok,t194920_ok]
  decide +kernel
def t166122 : CertTree := (.branch false t194915 [(5,t194916),(8,t194917)])
theorem t166122_ok : checkTreeNode 11 72 12 [1,6,10,8,3,0,4,5,0,2] [] [] t166122 = true := by
  dsimp only [t166122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194915_ok,t194916_ok,t194917_ok]
  decide +kernel
def t166121 : CertTree := (.conflictDup 3 5 8 10)
theorem t166121_ok : checkTreeNode 11 72 12 [1,6,8,10,3,0,4,5,11,2] [] [] t166121 = true := by
  decide +kernel
def t166120 : CertTree := (.conflictDup 0 3 5 7)
theorem t166120_ok : checkTreeNode 11 72 12 [1,6,8,10,3,11,4,5,0,2] [] [] t166120 = true := by
  decide +kernel
def t166119 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t166119_ok : checkTreeNode 11 72 12 [1,6,8,10,3,0,4,5,0,2] [11] [] t166119 = true := by
  decide +kernel
def t129599 : CertTree := (.conflictDup 1 3 8 10)
theorem t129599_ok : checkTreeNode 11 72 11 [1,7,5,0,3,6,0,4,10,2] [] [] t129599 = true := by
  decide +kernel
def t129598 : CertTree := (.branch false t166154 [(3,t166155),(8,t166156)])
theorem t129598_ok : checkTreeNode 11 72 11 [1,7,5,0,3,6,10,4,0,2] [] [] t129598 = true := by
  dsimp only [t129598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166154_ok,t166155_ok,t166156_ok]
  decide +kernel
def t129597 : CertTree := (.conflictDup 0 3 3 5)
theorem t129597_ok : checkTreeNode 11 72 11 [1,7,5,10,3,6,0,4,0,2] [] [] t129597 = true := by
  decide +kernel
def t129596 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t129596_ok : checkTreeNode 11 72 11 [1,7,5,0,3,6,0,4,0,2] [10] [] t129596 = true := by
  decide +kernel
def t129595 : CertTree := (.conflictDup 4 6 7 10)
theorem t129595_ok : checkTreeNode 11 72 11 [1,5,0,0,3,10,8,4,7,2] [] [] t129595 = true := by
  decide +kernel
def t129594 : CertTree := (.conflictDup 3 5 7 10)
theorem t129594_ok : checkTreeNode 11 72 11 [1,5,0,10,3,0,8,4,7,2] [] [] t129594 = true := by
  decide +kernel
def t129593 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t129593_ok : checkTreeNode 11 72 11 [1,5,10,0,3,0,8,4,7,2] [] [] t129593 = true := by
  decide +kernel
def t129592 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t129592_ok : checkTreeNode 11 72 11 [1,5,0,0,3,0,8,4,7,2] [10] [] t129592 = true := by
  decide +kernel
def t129591 : CertTree := (.conflictDup 4 6 8 10)
theorem t129591_ok : checkTreeNode 11 72 11 [1,5,8,0,3,9,7,4,10,2] [] [] t129591 = true := by
  decide +kernel
def t129590 : CertTree := (.conflictDup 1 4 4 8)
theorem t129590_ok : checkTreeNode 11 72 11 [1,5,8,10,3,9,7,4,0,2] [] [] t129590 = true := by
  decide +kernel
def t129589 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t129589_ok : checkTreeNode 11 72 11 [1,5,8,0,3,9,7,4,0,2] [10] [] t129589 = true := by
  decide +kernel
def t129588 : CertTree := (.conflictDup 3 5 8 10)
theorem t129588_ok : checkTreeNode 11 72 11 [1,5,8,9,3,0,7,4,10,2] [] [] t129588 = true := by
  decide +kernel
def t129587 : CertTree := (.conflictDup 2 4 5 7)
theorem t129587_ok : checkTreeNode 11 72 11 [1,5,8,9,3,10,7,4,0,2] [] [] t129587 = true := by
  decide +kernel
def t129586 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t129586_ok : checkTreeNode 11 72 11 [1,5,8,9,3,0,7,4,0,2] [10] [] t129586 = true := by
  decide +kernel
def t129585 : CertTree := (.advance 3 5 t166153)
theorem t129585_ok : checkTreeNode 11 72 11 [1,5,0,8,3,7,9,4,0,2] [] [] t129585 = true := by
  dsimp only [t129585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166153_ok]
  decide +kernel
def t129584 : CertTree := (.advance 8 10 t166152)
theorem t129584_ok : checkTreeNode 11 72 11 [1,5,0,7,3,0,8,4,9,2] [] [] t129584 = true := by
  dsimp only [t129584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166152_ok]
  decide +kernel
def t129583 : CertTree := (.branch false t166149 [(5,t166150),(8,t166151)])
theorem t129583_ok : checkTreeNode 11 72 11 [1,5,9,7,3,0,8,4,0,2] [] [] t129583 = true := by
  dsimp only [t129583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166149_ok,t166150_ok,t166151_ok]
  decide +kernel
def t129582 : CertTree := (.advance 4 6 t166148)
theorem t129582_ok : checkTreeNode 11 72 11 [1,5,0,7,3,8,9,4,0,2] [] [] t129582 = true := by
  dsimp only [t129582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166148_ok]
  decide +kernel
def t129581 : CertTree := (.branch false t166144 [(1,t166145),(3,t166146),(7,t166147)])
theorem t129581_ok : checkTreeNode 11 72 11 [1,0,8,0,3,6,4,0,5,2] [] [] t129581 = true := by
  dsimp only [t129581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166144_ok,t166145_ok,t166146_ok,t166147_ok]
  decide +kernel
def t129580 : CertTree := (.conflictDup 4 6 7 9)
theorem t129580_ok : checkTreeNode 11 72 11 [1,0,0,6,3,10,4,8,5,2] [] [] t129580 = true := by
  decide +kernel
def t129579 : CertTree := (.conflictDup 2 5 6 10)
theorem t129579_ok : checkTreeNode 11 72 11 [1,0,10,6,3,0,4,8,5,2] [] [] t129579 = true := by
  decide +kernel
def t129578 : CertTree := (.advance 0 2 t166143)
theorem t129578_ok : checkTreeNode 11 72 11 [1,10,0,6,3,0,4,8,5,2] [] [] t129578 = true := by
  dsimp only [t129578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166143_ok]
  decide +kernel
def t129577 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t129577_ok : checkTreeNode 11 72 11 [1,0,0,6,3,0,4,8,5,2] [10] [] t129577 = true := by
  decide +kernel
def t129576 : CertTree := (.conflictDup 3 6 7 10)
theorem t129576_ok : checkTreeNode 11 72 11 [1,0,0,6,3,8,4,10,5,2] [] [] t129576 = true := by
  decide +kernel
def t129575 : CertTree := (.advance 4 6 t166142)
theorem t129575_ok : checkTreeNode 11 72 11 [1,0,10,6,3,8,4,0,5,2] [] [] t129575 = true := by
  dsimp only [t129575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166142_ok]
  decide +kernel
def t129574 : CertTree := (.conflictDup 0 2 4 6)
theorem t129574_ok : checkTreeNode 11 72 11 [1,10,0,6,3,8,4,0,5,2] [] [] t129574 = true := by
  decide +kernel
def t129573 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t129573_ok : checkTreeNode 11 72 11 [1,0,0,6,3,8,4,0,5,2] [10] [] t129573 = true := by
  decide +kernel
def t129572 : CertTree := (.conflictDup 2 5 7 10)
theorem t129572_ok : checkTreeNode 11 72 11 [1,0,8,6,3,0,4,10,5,2] [] [] t129572 = true := by
  decide +kernel
def t129571 : CertTree := (.conflictDup 2 4 5 7)
theorem t129571_ok : checkTreeNode 11 72 11 [1,0,8,6,3,10,4,0,5,2] [] [] t129571 = true := by
  decide +kernel
def t129570 : CertTree := (.advance 0 2 t166141)
theorem t129570_ok : checkTreeNode 11 72 11 [1,10,8,6,3,0,4,0,5,2] [] [] t129570 = true := by
  dsimp only [t129570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166141_ok]
  decide +kernel
def t129569 : CertTree := (.dual 9999 [(667,p 0x15290726398a1cc4162082),(666,p 0x15290722398a1cc4122082),(1334,p 0x1084)] [])
theorem t129569_ok : checkTreeNode 11 72 11 [1,0,8,6,3,0,4,0,5,2] [10] [] t129569 = true := by
  decide +kernel
def t129568 : CertTree := (.conflictDup 2 5 7 10)
theorem t129568_ok : checkTreeNode 11 72 11 [1,0,6,8,3,9,4,10,5,2] [] [] t129568 = true := by
  decide +kernel
def t129567 : CertTree := (.conflictDup 1 3 4 7)
theorem t129567_ok : checkTreeNode 11 72 11 [1,10,6,8,3,9,4,0,5,2] [] [] t129567 = true := by
  decide +kernel
def t129566 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t129566_ok : checkTreeNode 11 72 11 [1,0,6,8,3,9,4,0,5,2] [10] [] t129566 = true := by
  decide +kernel
def t129565 : CertTree := (.advance 3 5 t166140)
theorem t129565_ok : checkTreeNode 11 72 11 [1,9,6,8,3,0,4,0,5,2] [] [] t129565 = true := by
  dsimp only [t129565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166140_ok]
  decide +kernel
def t129564 : CertTree := (.conflictDup 0 3 7 9)
theorem t129564_ok : checkTreeNode 11 72 11 [1,8,6,0,3,0,4,10,5,2] [] [] t129564 = true := by
  decide +kernel
def t129563 : CertTree := (.conflictDup 1 3 5 7)
theorem t129563_ok : checkTreeNode 11 72 11 [1,8,6,0,3,10,4,0,5,2] [] [] t129563 = true := by
  decide +kernel
def t129562 : CertTree := (.branch false t166137 [(5,t166138),(7,t166139)])
theorem t129562_ok : checkTreeNode 11 72 11 [1,8,6,10,3,0,4,0,5,2] [] [] t129562 = true := by
  dsimp only [t129562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166137_ok,t166138_ok,t166139_ok]
  decide +kernel
def t129561 : CertTree := (.branch false t166133 [(3,t166134),(5,t166135),(7,t166136)])
theorem t129561_ok : checkTreeNode 11 72 11 [1,8,6,0,3,0,4,0,5,2] [10] [] t129561 = true := by
  dsimp only [t129561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166133_ok,t166134_ok,t166135_ok,t166136_ok]
  decide +kernel
def t129560 : CertTree := (.branch false t166130 [(3,t166131),(5,t166132)])
theorem t129560_ok : checkTreeNode 11 72 11 [1,7,6,0,3,0,4,5,10,2] [] [] t129560 = true := by
  dsimp only [t129560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166130_ok,t166131_ok,t166132_ok]
  decide +kernel
def t129559 : CertTree := (.conflictDup 0 3 5 7)
theorem t129559_ok : checkTreeNode 11 72 11 [1,7,6,0,3,10,4,5,0,2] [] [] t129559 = true := by
  decide +kernel
def t129558 : CertTree := (.conflictDup 1 3 3 5)
theorem t129558_ok : checkTreeNode 11 72 11 [1,7,6,10,3,0,4,5,0,2] [] [] t129558 = true := by
  decide +kernel
def t129557 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t129557_ok : checkTreeNode 11 72 11 [1,7,6,0,3,0,4,5,0,2] [10] [] t129557 = true := by
  decide +kernel
def t129556 : CertTree := (.branch false t166126 [(2,t166127),(3,t166128),(5,t166129)])
theorem t129556_ok : checkTreeNode 11 72 11 [1,6,0,0,3,0,4,5,8,2] [] [] t129556 = true := by
  dsimp only [t129556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166126_ok,t166127_ok,t166128_ok,t166129_ok]
  decide +kernel
def t129555 : CertTree := (.conflictDup 5 7 8 10)
theorem t129555_ok : checkTreeNode 11 72 11 [1,6,0,0,3,8,4,5,10,2] [] [] t129555 = true := by
  decide +kernel
def t129554 : CertTree := (.advance 4 6 t166125)
theorem t129554_ok : checkTreeNode 11 72 11 [1,6,0,10,3,8,4,5,0,2] [] [] t129554 = true := by
  dsimp only [t129554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166125_ok]
  decide +kernel
def t129553 : CertTree := (.conflictDup 0 3 5 8)
theorem t129553_ok : checkTreeNode 11 72 11 [1,6,10,0,3,8,4,5,0,2] [] [] t129553 = true := by
  decide +kernel
def t129552 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129552_ok : checkTreeNode 11 72 11 [1,6,0,0,3,8,4,5,0,2] [10] [] t129552 = true := by
  decide +kernel
def t129551 : CertTree := (.advance 3 5 t166124)
theorem t129551_ok : checkTreeNode 11 72 11 [1,6,0,8,3,0,4,5,10,2] [] [] t129551 = true := by
  dsimp only [t129551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166124_ok]
  decide +kernel
def t129550 : CertTree := (.advance 3 5 t166123)
theorem t129550_ok : checkTreeNode 11 72 11 [1,6,0,8,3,10,4,5,0,2] [] [] t129550 = true := by
  dsimp only [t129550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166123_ok]
  decide +kernel
def t129549 : CertTree := (.advance 3 5 t166122)
theorem t129549_ok : checkTreeNode 11 72 11 [1,6,10,8,3,0,4,5,0,2] [] [] t129549 = true := by
  dsimp only [t129549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166122_ok]
  decide +kernel
def t129548 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t129548_ok : checkTreeNode 11 72 11 [1,6,0,8,3,0,4,5,0,2] [10] [] t129548 = true := by
  decide +kernel
def t129547 : CertTree := (.conflictDup 0 3 7 9)
theorem t129547_ok : checkTreeNode 11 72 11 [1,6,8,0,3,0,4,5,10,2] [] [] t129547 = true := by
  decide +kernel
def t129546 : CertTree := (.conflictDup 1 3 5 7)
theorem t129546_ok : checkTreeNode 11 72 11 [1,6,8,0,3,10,4,5,0,2] [] [] t129546 = true := by
  decide +kernel
def t129545 : CertTree := (.branch false t166119 [(5,t166120),(8,t166121)])
theorem t129545_ok : checkTreeNode 11 72 11 [1,6,8,10,3,0,4,5,0,2] [] [] t129545 = true := by
  dsimp only [t129545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166119_ok,t166120_ok,t166121_ok]
  decide +kernel
def t129544 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t129544_ok : checkTreeNode 11 72 11 [1,6,8,0,3,0,4,5,0,2] [10] [] t129544 = true := by
  decide +kernel
def t90041 : CertTree := (.conflictDup 4 6 7 10)
theorem t90041_ok : checkTreeNode 11 72 10 [1,0,5,0,3,9,7,4,6,2] [] [] t90041 = true := by
  decide +kernel
def t90040 : CertTree := (.conflictDup 3 5 7 10)
theorem t90040_ok : checkTreeNode 11 72 10 [1,0,5,9,3,0,7,4,6,2] [] [] t90040 = true := by
  decide +kernel
def t90039 : CertTree := (.conflictDup 0 2 7 9)
theorem t90039_ok : checkTreeNode 11 72 10 [1,9,5,0,3,0,7,4,6,2] [] [] t90039 = true := by
  decide +kernel
def t90038 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t90038_ok : checkTreeNode 11 72 10 [1,0,5,0,3,0,7,4,6,2] [9] [] t90038 = true := by
  decide +kernel
def t90037 : CertTree := (.conflictDup 0 3 7 9)
theorem t90037_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,6,4,9,2] [] [] t90037 = true := by
  decide +kernel
def t90036 : CertTree := (.conflictDup 1 3 4 6)
theorem t90036_ok : checkTreeNode 11 72 10 [1,7,5,0,3,9,6,4,0,2] [] [] t90036 = true := by
  decide +kernel
def t90035 : CertTree := (.conflictDup 1 3 3 5)
theorem t90035_ok : checkTreeNode 11 72 10 [1,7,5,9,3,0,6,4,0,2] [] [] t90035 = true := by
  decide +kernel
def t90034 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t90034_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,6,4,0,2] [9] [] t90034 = true := by
  decide +kernel
def t90033 : CertTree := (.branch false t129596 [(3,t129597),(6,t129598),(8,t129599)])
theorem t90033_ok : checkTreeNode 11 72 10 [1,7,5,0,3,6,0,4,0,2] [] [] t90033 = true := by
  dsimp only [t90033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129596_ok,t129597_ok,t129598_ok,t129599_ok]
  decide +kernel
def t90032 : CertTree := (.branch false t129592 [(2,t129593),(3,t129594),(5,t129595)])
theorem t90032_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,8,4,7,2] [] [] t90032 = true := by
  dsimp only [t90032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129592_ok,t129593_ok,t129594_ok,t129595_ok]
  decide +kernel
def t90031 : CertTree := (.conflictDup 4 6 7 9)
theorem t90031_ok : checkTreeNode 11 72 10 [1,5,0,0,3,9,7,4,8,2] [] [] t90031 = true := by
  decide +kernel
def t90030 : CertTree := (.conflictDup 3 5 7 9)
theorem t90030_ok : checkTreeNode 11 72 10 [1,5,0,9,3,0,7,4,8,2] [] [] t90030 = true := by
  decide +kernel
def t90029 : CertTree := (.conflictDup 1 3 7 10)
theorem t90029_ok : checkTreeNode 11 72 10 [1,5,9,0,3,0,7,4,8,2] [] [] t90029 = true := by
  decide +kernel
def t90028 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90028_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,7,4,8,2] [9] [] t90028 = true := by
  decide +kernel
def t90027 : CertTree := (.conflictDup 6 8 8 10)
theorem t90027_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,7,4,9,2] [] [] t90027 = true := by
  decide +kernel
def t90026 : CertTree := (.branch false t129589 [(3,t129590),(8,t129591)])
theorem t90026_ok : checkTreeNode 11 72 10 [1,5,8,0,3,9,7,4,0,2] [] [] t90026 = true := by
  dsimp only [t90026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129589_ok,t129590_ok,t129591_ok]
  decide +kernel
def t90025 : CertTree := (.branch false t129586 [(5,t129587),(8,t129588)])
theorem t90025_ok : checkTreeNode 11 72 10 [1,5,8,9,3,0,7,4,0,2] [] [] t90025 = true := by
  dsimp only [t90025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129586_ok,t129587_ok,t129588_ok]
  decide +kernel
def t90024 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t90024_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,7,4,0,2] [9] [] t90024 = true := by
  decide +kernel
def t90023 : CertTree := (.conflictDup 5 7 7 10)
theorem t90023_ok : checkTreeNode 11 72 10 [1,5,0,0,3,7,8,4,9,2] [] [] t90023 = true := by
  decide +kernel
def t90022 : CertTree := (.conflictDup 3 5 6 8)
theorem t90022_ok : checkTreeNode 11 72 10 [1,5,0,9,3,7,8,4,0,2] [] [] t90022 = true := by
  decide +kernel
def t90021 : CertTree := (.conflictDup 0 3 5 7)
theorem t90021_ok : checkTreeNode 11 72 10 [1,5,9,0,3,7,8,4,0,2] [] [] t90021 = true := by
  decide +kernel
def t90020 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t90020_ok : checkTreeNode 11 72 10 [1,5,0,0,3,7,8,4,0,2] [9] [] t90020 = true := by
  decide +kernel
def t90019 : CertTree := (.conflictDup 3 5 8 10)
theorem t90019_ok : checkTreeNode 11 72 10 [1,5,0,8,3,7,0,4,9,2] [] [] t90019 = true := by
  decide +kernel
def t90018 : CertTree := (.advance 4 6 t129585)
theorem t90018_ok : checkTreeNode 11 72 10 [1,5,0,8,3,7,9,4,0,2] [] [] t90018 = true := by
  dsimp only [t90018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129585_ok]
  decide +kernel
def t90017 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t90017_ok : checkTreeNode 11 72 10 [1,5,9,8,3,7,0,4,0,2] [] [] t90017 = true := by
  decide +kernel
def t90016 : CertTree := (.dual 20 [(1,p 0x54a4a0a92730839441c834518828c2),(1,p 0x54a4a0a90730839439c834518828c2),(7,p 0x4a52)] [])
theorem t90016_ok : checkTreeNode 11 72 10 [1,5,0,8,3,7,0,4,0,2] [9] [] t90016 = true := by
  decide +kernel
def t90015 : CertTree := (.conflictDup 1 3 7 9)
theorem t90015_ok : checkTreeNode 11 72 10 [1,5,8,0,3,7,0,4,9,2] [] [] t90015 = true := by
  decide +kernel
def t90014 : CertTree := (.conflictDup 1 3 6 8)
theorem t90014_ok : checkTreeNode 11 72 10 [1,5,8,0,3,7,9,4,0,2] [] [] t90014 = true := by
  decide +kernel
def t90013 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t90013_ok : checkTreeNode 11 72 10 [1,5,8,9,3,7,0,4,0,2] [] [] t90013 = true := by
  decide +kernel
def t90012 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t90012_ok : checkTreeNode 11 72 10 [1,5,8,0,3,7,0,4,0,2] [9] [] t90012 = true := by
  decide +kernel
def t90011 : CertTree := (.advance 3 5 t129584)
theorem t90011_ok : checkTreeNode 11 72 10 [1,5,0,7,3,0,8,4,9,2] [] [] t90011 = true := by
  dsimp only [t90011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129584_ok]
  decide +kernel
def t90010 : CertTree := (.conflictDup 4 6 6 8)
theorem t90010_ok : checkTreeNode 11 72 10 [1,5,0,7,3,9,8,4,0,2] [] [] t90010 = true := by
  decide +kernel
def t90009 : CertTree := (.advance 3 5 t129583)
theorem t90009_ok : checkTreeNode 11 72 10 [1,5,9,7,3,0,8,4,0,2] [] [] t90009 = true := by
  dsimp only [t90009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129583_ok]
  decide +kernel
def t90008 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t90008_ok : checkTreeNode 11 72 10 [1,5,0,7,3,0,8,4,0,2] [9] [] t90008 = true := by
  decide +kernel
def t90007 : CertTree := (.conflictDup 4 6 8 10)
theorem t90007_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,0,4,9,2] [] [] t90007 = true := by
  decide +kernel
def t90006 : CertTree := (.advance 3 5 t129582)
theorem t90006_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,9,4,0,2] [] [] t90006 = true := by
  dsimp only [t90006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129582_ok]
  decide +kernel
def t90005 : CertTree := (.dual 9998 [(789,p 0x2a525054839841ca),(1053,p 0x1529282239cc),(263,p 0x54a4a041ce)] [])
theorem t90005_ok : checkTreeNode 11 72 10 [1,5,9,7,3,8,0,4,0,2] [] [] t90005 = true := by
  decide +kernel
def t90004 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t90004_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,0,4,0,2] [9] [] t90004 = true := by
  decide +kernel
def t90003 : CertTree := (.conflictDup 4 6 8 10)
theorem t90003_ok : checkTreeNode 11 72 10 [1,5,7,0,3,8,0,4,9,2] [] [] t90003 = true := by
  decide +kernel
def t90002 : CertTree := (.conflictDup 0 3 6 8)
theorem t90002_ok : checkTreeNode 11 72 10 [1,5,7,0,3,8,9,4,0,2] [] [] t90002 = true := by
  decide +kernel
def t90001 : CertTree := (.conflictDup 1 3 3 5)
theorem t90001_ok : checkTreeNode 11 72 10 [1,5,7,9,3,8,0,4,0,2] [] [] t90001 = true := by
  decide +kernel
def t90000 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t90000_ok : checkTreeNode 11 72 10 [1,5,7,0,3,8,0,4,0,2] [9] [] t90000 = true := by
  decide +kernel
def t89999 : CertTree := (.advance 5 7 t129581)
theorem t89999_ok : checkTreeNode 11 72 10 [1,0,8,0,3,6,4,0,5,2] [] [] t89999 = true := by
  dsimp only [t89999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129581_ok]
  decide +kernel
def t89998 : CertTree := (.branch false t129577 [(1,t129578),(2,t129579),(5,t129580)])
theorem t89998_ok : checkTreeNode 11 72 10 [1,0,0,6,3,0,4,8,5,2] [] [] t89998 = true := by
  dsimp only [t89998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129577_ok,t129578_ok,t129579_ok,t129580_ok]
  decide +kernel
def t89997 : CertTree := (.branch false t129573 [(1,t129574),(2,t129575),(7,t129576)])
theorem t89997_ok : checkTreeNode 11 72 10 [1,0,0,6,3,8,4,0,5,2] [] [] t89997 = true := by
  dsimp only [t89997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129573_ok,t129574_ok,t129575_ok,t129576_ok]
  decide +kernel
def t89996 : CertTree := (.branch false t129569 [(1,t129570),(5,t129571),(7,t129572)])
theorem t89996_ok : checkTreeNode 11 72 10 [1,0,8,6,3,0,4,0,5,2] [] [] t89996 = true := by
  dsimp only [t89996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129569_ok,t129570_ok,t129571_ok,t129572_ok]
  decide +kernel
def t89995 : CertTree := (.conflictDup 5 7 7 9)
theorem t89995_ok : checkTreeNode 11 72 10 [1,0,6,0,3,9,4,8,5,2] [] [] t89995 = true := by
  decide +kernel
def t89994 : CertTree := (.conflictDup 2 4 7 10)
theorem t89994_ok : checkTreeNode 11 72 10 [1,0,6,9,3,0,4,8,5,2] [] [] t89994 = true := by
  decide +kernel
def t89993 : CertTree := (.conflictDup 1 3 7 10)
theorem t89993_ok : checkTreeNode 11 72 10 [1,9,6,0,3,0,4,8,5,2] [] [] t89993 = true := by
  decide +kernel
def t89992 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t89992_ok : checkTreeNode 11 72 10 [1,0,6,0,3,0,4,8,5,2] [9] [] t89992 = true := by
  decide +kernel
def t89991 : CertTree := (.dual 80 [(3,p 0xf1c83162882),(2,p 0xb14830e1882),(12,p 0xb10830e1882)] [])
theorem t89991_ok : checkTreeNode 11 72 10 [1,0,6,0,3,8,4,9,5,2] [] [] t89991 = true := by
  decide +kernel
def t89990 : CertTree := (.conflictDup 3 5 5 7)
theorem t89990_ok : checkTreeNode 11 72 10 [1,0,6,9,3,8,4,0,5,2] [] [] t89990 = true := by
  decide +kernel
def t89989 : CertTree := (.conflictDup 1 3 4 7)
theorem t89989_ok : checkTreeNode 11 72 10 [1,9,6,0,3,8,4,0,5,2] [] [] t89989 = true := by
  decide +kernel
def t89988 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t89988_ok : checkTreeNode 11 72 10 [1,0,6,0,3,8,4,0,5,2] [9] [] t89988 = true := by
  decide +kernel
def t89987 : CertTree := (.conflictDup 2 4 7 9)
theorem t89987_ok : checkTreeNode 11 72 10 [1,0,6,8,3,0,4,9,5,2] [] [] t89987 = true := by
  decide +kernel
def t89986 : CertTree := (.branch false t129566 [(1,t129567),(7,t129568)])
theorem t89986_ok : checkTreeNode 11 72 10 [1,0,6,8,3,9,4,0,5,2] [] [] t89986 = true := by
  dsimp only [t89986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129566_ok,t129567_ok,t129568_ok]
  decide +kernel
def t89985 : CertTree := (.advance 0 2 t129565)
theorem t89985_ok : checkTreeNode 11 72 10 [1,9,6,8,3,0,4,0,5,2] [] [] t89985 = true := by
  dsimp only [t89985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129565_ok]
  decide +kernel
def t89984 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t89984_ok : checkTreeNode 11 72 10 [1,0,6,8,3,0,4,0,5,2] [9] [] t89984 = true := by
  decide +kernel
def t89983 : CertTree := (.branch false t129561 [(3,t129562),(5,t129563),(7,t129564)])
theorem t89983_ok : checkTreeNode 11 72 10 [1,8,6,0,3,0,4,0,5,2] [] [] t89983 = true := by
  dsimp only [t89983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129561_ok,t129562_ok,t129563_ok,t129564_ok]
  decide +kernel
def t89982 : CertTree := (.branch false t129557 [(3,t129558),(5,t129559),(8,t129560)])
theorem t89982_ok : checkTreeNode 11 72 10 [1,7,6,0,3,0,4,5,0,2] [] [] t89982 = true := by
  dsimp only [t89982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129557_ok,t129558_ok,t129559_ok,t129560_ok]
  decide +kernel
def t89981 : CertTree := (.advance 8 10 t129556)
theorem t89981_ok : checkTreeNode 11 72 10 [1,6,0,0,3,0,4,5,8,2] [] [] t89981 = true := by
  dsimp only [t89981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129556_ok]
  decide +kernel
def t89980 : CertTree := (.branch false t129552 [(2,t129553),(3,t129554),(8,t129555)])
theorem t89980_ok : checkTreeNode 11 72 10 [1,6,0,0,3,8,4,5,0,2] [] [] t89980 = true := by
  dsimp only [t89980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129552_ok,t129553_ok,t129554_ok,t129555_ok]
  decide +kernel
def t89979 : CertTree := (.branch false t129548 [(2,t129549),(5,t129550),(8,t129551)])
theorem t89979_ok : checkTreeNode 11 72 10 [1,6,0,8,3,0,4,5,0,2] [] [] t89979 = true := by
  dsimp only [t89979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129548_ok,t129549_ok,t129550_ok,t129551_ok]
  decide +kernel
def t89978 : CertTree := (.branch false t129544 [(3,t129545),(5,t129546),(8,t129547)])
theorem t89978_ok : checkTreeNode 11 72 10 [1,6,8,0,3,0,4,5,0,2] [] [] t89978 = true := by
  dsimp only [t89978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129544_ok,t129545_ok,t129546_ok,t129547_ok]
  decide +kernel
def t54246 : CertTree := (.branch false t90038 [(1,t90039),(3,t90040),(5,t90041)])
theorem t54246_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,7,4,6,2] [] [] t54246 = true := by
  dsimp only [t54246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90038_ok,t90039_ok,t90040_ok,t90041_ok]
  decide +kernel
def t54245 : CertTree := (.conflictDup 4 6 7 9)
theorem t54245_ok : checkTreeNode 11 72 9 [1,0,5,0,3,8,6,4,7,2] [] [] t54245 = true := by
  decide +kernel
def t54244 : CertTree := (.conflictDup 2 4 7 10)
theorem t54244_ok : checkTreeNode 11 72 9 [1,0,5,8,3,0,6,4,7,2] [] [] t54244 = true := by
  decide +kernel
def t54243 : CertTree := (.conflictDup 0 2 8 10)
theorem t54243_ok : checkTreeNode 11 72 9 [1,8,5,0,3,0,6,4,7,2] [] [] t54243 = true := by
  decide +kernel
def t54242 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54242_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,6,4,7,2] [8] [] t54242 = true := by
  decide +kernel
def t54241 : CertTree := (.branch false t90034 [(3,t90035),(5,t90036),(8,t90037)])
theorem t54241_ok : checkTreeNode 11 72 9 [1,7,5,0,3,0,6,4,0,2] [] [] t54241 = true := by
  dsimp only [t54241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90034_ok,t90035_ok,t90036_ok,t90037_ok]
  decide +kernel
def t54240 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t54240_ok : checkTreeNode 11 72 9 [1,0,5,0,3,6,7,4,8,2] [] [] t54240 = true := by
  decide +kernel
def t54239 : CertTree := (.conflictDup 3 5 6 8)
theorem t54239_ok : checkTreeNode 11 72 9 [1,0,5,8,3,6,7,4,0,2] [] [] t54239 = true := by
  decide +kernel
def t54238 : CertTree := (.conflictDup 1 3 5 7)
theorem t54238_ok : checkTreeNode 11 72 9 [1,8,5,0,3,6,7,4,0,2] [] [] t54238 = true := by
  decide +kernel
def t54237 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t54237_ok : checkTreeNode 11 72 9 [1,0,5,0,3,6,7,4,0,2] [8] [] t54237 = true := by
  decide +kernel
def t54236 : CertTree := (.conflictDup 3 5 8 10)
theorem t54236_ok : checkTreeNode 11 72 9 [1,0,5,7,3,6,0,4,8,2] [] [] t54236 = true := by
  decide +kernel
def t54235 : CertTree := (.conflictDup 2 4 6 8)
theorem t54235_ok : checkTreeNode 11 72 9 [1,0,5,7,3,6,8,4,0,2] [] [] t54235 = true := by
  decide +kernel
def t54234 : CertTree := (.conflictDup 0 2 4 6)
theorem t54234_ok : checkTreeNode 11 72 9 [1,8,5,7,3,6,0,4,0,2] [] [] t54234 = true := by
  decide +kernel
def t54233 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t54233_ok : checkTreeNode 11 72 9 [1,0,5,7,3,6,0,4,0,2] [8] [] t54233 = true := by
  decide +kernel
def t54232 : CertTree := (.advance 4 6 t90033)
theorem t54232_ok : checkTreeNode 11 72 9 [1,7,5,0,3,6,0,4,0,2] [] [] t54232 = true := by
  dsimp only [t54232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90033_ok]
  decide +kernel
def t54231 : CertTree := (.conflictDup 4 6 8 10)
theorem t54231_ok : checkTreeNode 11 72 9 [1,0,5,6,3,7,0,4,8,2] [] [] t54231 = true := by
  decide +kernel
def t54230 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t54230_ok : checkTreeNode 11 72 9 [1,0,5,6,3,7,8,4,0,2] [] [] t54230 = true := by
  decide +kernel
def t54229 : CertTree := (.conflictDup 0 2 3 5)
theorem t54229_ok : checkTreeNode 11 72 9 [1,8,5,6,3,7,0,4,0,2] [] [] t54229 = true := by
  decide +kernel
def t54228 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t54228_ok : checkTreeNode 11 72 9 [1,0,5,6,3,7,0,4,0,2] [8] [] t54228 = true := by
  decide +kernel
def t54227 : CertTree := (.conflictDup 0 3 7 9)
theorem t54227_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,0,4,8,2] [] [] t54227 = true := by
  decide +kernel
def t54226 : CertTree := (.conflictDup 0 3 6 8)
theorem t54226_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,8,4,0,2] [] [] t54226 = true := by
  decide +kernel
def t54225 : CertTree := (.conflictDup 1 3 4 6)
theorem t54225_ok : checkTreeNode 11 72 9 [1,6,5,0,3,8,0,4,0,2] [] [] t54225 = true := by
  decide +kernel
def t54224 : CertTree := (.conflictDup 1 3 3 5)
theorem t54224_ok : checkTreeNode 11 72 9 [1,6,5,8,3,0,0,4,0,2] [] [] t54224 = true := by
  decide +kernel
def t54223 : CertTree := (.dual 10000 [(806,p 0xa94941544831468c41852082902),(323,p 0x2a525044f18c5162106),(645,p 0xa9494113c63142108),(323,p 0xa9494113463142108)] [])
theorem t54223_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,0,4,0,2] [8] [] t54223 = true := by
  decide +kernel
def t54222 : CertTree := (.advance 8 10 t90032)
theorem t54222_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,8,4,7,2] [] [] t54222 = true := by
  dsimp only [t54222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90032_ok]
  decide +kernel
def t54221 : CertTree := (.conflictDup 4 6 7 9)
theorem t54221_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,0,4,7,2] [] [] t54221 = true := by
  decide +kernel
def t54220 : CertTree := (.conflictDup 3 5 7 9)
theorem t54220_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,0,4,7,2] [] [] t54220 = true := by
  decide +kernel
def t54219 : CertTree := (.conflictDup 1 3 7 10)
theorem t54219_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,0,4,7,2] [] [] t54219 = true := by
  decide +kernel
def t54218 : CertTree := (.dual 5 [(1,p 0x1e68c628b1c318818c2),(1,p 0x3cd18c51618c6),(1,p 0xf18c61218c6)] [])
theorem t54218_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,0,4,7,2] [8] [] t54218 = true := by
  decide +kernel
def t54217 : CertTree := (.branch false t90028 [(2,t90029),(3,t90030),(5,t90031)])
theorem t54217_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,7,4,8,2] [] [] t54217 = true := by
  dsimp only [t54217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90028_ok,t90029_ok,t90030_ok,t90031_ok]
  decide +kernel
def t54216 : CertTree := (.conflictDup 4 6 6 8)
theorem t54216_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,7,4,0,2] [] [] t54216 = true := by
  decide +kernel
def t54215 : CertTree := (.conflictDup 3 5 6 8)
theorem t54215_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,7,4,0,2] [] [] t54215 = true := by
  decide +kernel
def t54214 : CertTree := (.branch false t90024 [(3,t90025),(5,t90026),(8,t90027)])
theorem t54214_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,7,4,0,2] [] [] t54214 = true := by
  dsimp only [t54214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90024_ok,t90025_ok,t90026_ok,t90027_ok]
  decide +kernel
def t54213 : CertTree := (.dual 10002 [(741,p 0xa94940a49c990628f2c518828c2),(1111,p 0x54a4a078c628b1c318818c2),(370,p 0x94a42108)] [])
theorem t54213_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,7,4,0,2] [8] [] t54213 = true := by
  decide +kernel
def t54212 : CertTree := (.conflictDup 4 6 8 10)
theorem t54212_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,0,4,8,2] [] [] t54212 = true := by
  decide +kernel
def t54211 : CertTree := (.branch false t90020 [(2,t90021),(3,t90022),(8,t90023)])
theorem t54211_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,8,4,0,2] [] [] t54211 = true := by
  dsimp only [t54211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90020_ok,t90021_ok,t90022_ok,t90023_ok]
  decide +kernel
def t54210 : CertTree := (.branch false t90016 [(2,t90017),(6,t90018),(8,t90019)])
theorem t54210_ok : checkTreeNode 11 72 9 [1,5,0,8,3,7,0,4,0,2] [] [] t54210 = true := by
  dsimp only [t54210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90016_ok,t90017_ok,t90018_ok,t90019_ok]
  decide +kernel
def t54209 : CertTree := (.branch false t90012 [(3,t90013),(6,t90014),(8,t90015)])
theorem t54209_ok : checkTreeNode 11 72 9 [1,5,8,0,3,7,0,4,0,2] [] [] t54209 = true := by
  dsimp only [t54209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90012_ok,t90013_ok,t90014_ok,t90015_ok]
  decide +kernel
def t54208 : CertTree := (.dual 4 [(1,p 0xa9494111ce60e728d24318818c2)] [])
theorem t54208_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,0,4,0,2] [8] [] t54208 = true := by
  decide +kernel
def t54207 : CertTree := (.conflictDup 3 5 8 10)
theorem t54207_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,0,4,8,2] [] [] t54207 = true := by
  decide +kernel
def t54206 : CertTree := (.branch false t90008 [(2,t90009),(5,t90010),(8,t90011)])
theorem t54206_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,8,4,0,2] [] [] t54206 = true := by
  dsimp only [t54206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90008_ok,t90009_ok,t90010_ok,t90011_ok]
  decide +kernel
def t54205 : CertTree := (.branch false t90004 [(2,t90005),(6,t90006),(8,t90007)])
theorem t54205_ok : checkTreeNode 11 72 9 [1,5,0,7,3,8,0,4,0,2] [] [] t54205 = true := by
  dsimp only [t54205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90004_ok,t90005_ok,t90006_ok,t90007_ok]
  decide +kernel
def t54204 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t54204_ok : checkTreeNode 11 72 9 [1,5,8,7,3,0,0,4,0,2] [] [] t54204 = true := by
  decide +kernel
def t54203 : CertTree := (.dual 9999 [(625,p 0xa949415448314398834518828c2),(208,p 0xa94941544831439882c518828c2),(209,p 0xa949411346314318824318818c2),(1041,p 0xa94941134631418c6)] [])
theorem t54203_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,0,4,0,2] [8] [] t54203 = true := by
  decide +kernel
def t54202 : CertTree := (.conflictDup 1 3 7 9)
theorem t54202_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,0,4,8,2] [] [] t54202 = true := by
  decide +kernel
def t54201 : CertTree := (.conflictDup 1 3 6 8)
theorem t54201_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,8,4,0,2] [] [] t54201 = true := by
  decide +kernel
def t54200 : CertTree := (.branch false t90000 [(3,t90001),(6,t90002),(8,t90003)])
theorem t54200_ok : checkTreeNode 11 72 9 [1,5,7,0,3,8,0,4,0,2] [] [] t54200 = true := by
  dsimp only [t54200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90000_ok,t90001_ok,t90002_ok,t90003_ok]
  decide +kernel
def t54199 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t54199_ok : checkTreeNode 11 72 9 [1,5,7,8,3,0,0,4,0,2] [] [] t54199 = true := by
  decide +kernel
def t54198 : CertTree := (.dual 10000 [(806,p 0xa94941544831468c41852082902),(323,p 0x2a525044f18c5162106),(645,p 0xa9494113c63142108),(323,p 0xa9494113463142108)] [])
theorem t54198_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,0,4,0,2] [8] [] t54198 = true := by
  decide +kernel
def t54197 : CertTree := (.conflictDup 4 6 7 9)
theorem t54197_ok : checkTreeNode 11 72 9 [1,0,0,0,3,8,4,6,5,2] [] [] t54197 = true := by
  decide +kernel
def t54196 : CertTree := (.conflictDup 3 5 7 9)
theorem t54196_ok : checkTreeNode 11 72 9 [1,0,0,8,3,0,4,6,5,2] [] [] t54196 = true := by
  decide +kernel
def t54195 : CertTree := (.dual 10000 [(2500,p 0x78e628b14830e1882)] [])
theorem t54195_ok : checkTreeNode 11 72 9 [1,0,8,0,3,0,4,6,5,2] [] [] t54195 = true := by
  decide +kernel
def t54194 : CertTree := (.dual 5 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6),(1,p 0x18c61218c6)] [])
theorem t54194_ok : checkTreeNode 11 72 9 [1,8,0,0,3,0,4,6,5,2] [] [] t54194 = true := by
  decide +kernel
def t54193 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t54193_ok : checkTreeNode 11 72 9 [1,0,0,0,3,0,4,6,5,2] [8] [] t54193 = true := by
  decide +kernel
def t54192 : CertTree := (.conflictDup 4 7 7 9)
theorem t54192_ok : checkTreeNode 11 72 9 [1,0,0,0,3,6,4,8,5,2] [] [] t54192 = true := by
  decide +kernel
def t54191 : CertTree := (.dual 9998 [(714,p 0x2a520e29061482894107962882),(2143,p 0x38a1082)] [])
theorem t54191_ok : checkTreeNode 11 72 9 [1,0,0,8,3,6,4,0,5,2] [] [] t54191 = true := by
  decide +kernel
def t54190 : CertTree := (.advance 4 6 t89999)
theorem t54190_ok : checkTreeNode 11 72 9 [1,0,8,0,3,6,4,0,5,2] [] [] t54190 = true := by
  dsimp only [t54190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89999_ok]
  decide +kernel
def t54189 : CertTree := (.conflictDup 0 2 4 6)
theorem t54189_ok : checkTreeNode 11 72 9 [1,8,0,0,3,6,4,0,5,2] [] [] t54189 = true := by
  decide +kernel
def t54188 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t54188_ok : checkTreeNode 11 72 9 [1,0,0,0,3,6,4,0,5,2] [8] [] t54188 = true := by
  decide +kernel
def t54187 : CertTree := (.advance 3 5 t89998)
theorem t54187_ok : checkTreeNode 11 72 9 [1,0,0,6,3,0,4,8,5,2] [] [] t54187 = true := by
  dsimp only [t54187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89998_ok]
  decide +kernel
def t54186 : CertTree := (.advance 3 5 t89997)
theorem t54186_ok : checkTreeNode 11 72 9 [1,0,0,6,3,8,4,0,5,2] [] [] t54186 = true := by
  dsimp only [t54186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89997_ok]
  decide +kernel
def t54185 : CertTree := (.advance 3 5 t89996)
theorem t54185_ok : checkTreeNode 11 72 9 [1,0,8,6,3,0,4,0,5,2] [] [] t54185 = true := by
  dsimp only [t54185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89996_ok]
  decide +kernel
def t54184 : CertTree := (.conflictDup 0 2 3 5)
theorem t54184_ok : checkTreeNode 11 72 9 [1,8,0,6,3,0,4,0,5,2] [] [] t54184 = true := by
  decide +kernel
def t54183 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t54183_ok : checkTreeNode 11 72 9 [1,0,0,6,3,0,4,0,5,2] [8] [] t54183 = true := by
  decide +kernel
def t54182 : CertTree := (.branch false t89992 [(1,t89993),(3,t89994),(5,t89995)])
theorem t54182_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,4,8,5,2] [] [] t54182 = true := by
  dsimp only [t54182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89992_ok,t89993_ok,t89994_ok,t89995_ok]
  decide +kernel
def t54181 : CertTree := (.branch false t89988 [(1,t89989),(3,t89990),(7,t89991)])
theorem t54181_ok : checkTreeNode 11 72 9 [1,0,6,0,3,8,4,0,5,2] [] [] t54181 = true := by
  dsimp only [t54181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89988_ok,t89989_ok,t89990_ok,t89991_ok]
  decide +kernel
def t54180 : CertTree := (.branch false t89984 [(1,t89985),(5,t89986),(7,t89987)])
theorem t54180_ok : checkTreeNode 11 72 9 [1,0,6,8,3,0,4,0,5,2] [] [] t54180 = true := by
  dsimp only [t54180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89984_ok,t89985_ok,t89986_ok,t89987_ok]
  decide +kernel
def t54179 : CertTree := (.advance 0 2 t89983)
theorem t54179_ok : checkTreeNode 11 72 9 [1,8,6,0,3,0,4,0,5,2] [] [] t54179 = true := by
  dsimp only [t54179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89983_ok]
  decide +kernel
def t54178 : CertTree := (.dual 10000 [(833,p 0x54a41c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t54178_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,4,0,5,2] [8] [] t54178 = true := by
  decide +kernel
def t54177 : CertTree := (.conflictDup 3 5 8 10)
theorem t54177_ok : checkTreeNode 11 72 9 [1,0,6,7,3,0,4,5,8,2] [] [] t54177 = true := by
  decide +kernel
def t54176 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t54176_ok : checkTreeNode 11 72 9 [1,0,6,7,3,8,4,5,0,2] [] [] t54176 = true := by
  decide +kernel
def t54175 : CertTree := (.conflictDup 0 2 6 8)
theorem t54175_ok : checkTreeNode 11 72 9 [1,8,6,7,3,0,4,5,0,2] [] [] t54175 = true := by
  decide +kernel
def t54174 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t54174_ok : checkTreeNode 11 72 9 [1,0,6,7,3,0,4,5,0,2] [8] [] t54174 = true := by
  decide +kernel
def t54173 : CertTree := (.advance 6 8 t89982)
theorem t54173_ok : checkTreeNode 11 72 9 [1,7,6,0,3,0,4,5,0,2] [] [] t54173 = true := by
  dsimp only [t54173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89982_ok]
  decide +kernel
def t54172 : CertTree := (.advance 6 8 t89981)
theorem t54172_ok : checkTreeNode 11 72 9 [1,6,0,0,3,0,4,5,8,2] [] [] t54172 = true := by
  dsimp only [t54172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89981_ok]
  decide +kernel
def t54171 : CertTree := (.advance 6 8 t89980)
theorem t54171_ok : checkTreeNode 11 72 9 [1,6,0,0,3,8,4,5,0,2] [] [] t54171 = true := by
  dsimp only [t54171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89980_ok]
  decide +kernel
def t54170 : CertTree := (.advance 6 8 t89979)
theorem t54170_ok : checkTreeNode 11 72 9 [1,6,0,8,3,0,4,5,0,2] [] [] t54170 = true := by
  dsimp only [t54170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89979_ok]
  decide +kernel
def t54169 : CertTree := (.advance 6 8 t89978)
theorem t54169_ok : checkTreeNode 11 72 9 [1,6,8,0,3,0,4,5,0,2] [] [] t54169 = true := by
  dsimp only [t54169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89978_ok]
  decide +kernel
def t54168 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t54168_ok : checkTreeNode 11 72 9 [1,6,0,0,3,0,4,5,0,2] [8] [] t54168 = true := by
  decide +kernel
def t27872 : CertTree := (.advance 8 10 t54246)
theorem t27872_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,7,4,6,2] [] [] t27872 = true := by
  dsimp only [t27872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54246_ok]
  decide +kernel
def t27871 : CertTree := (.conflictDup 4 6 7 9)
theorem t27871_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,0,4,6,2] [] [] t27871 = true := by
  decide +kernel
def t27870 : CertTree := (.conflictDup 2 4 7 10)
theorem t27870_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,0,4,6,2] [] [] t27870 = true := by
  decide +kernel
def t27869 : CertTree := (.conflictDup 0 2 8 10)
theorem t27869_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,0,4,6,2] [] [] t27869 = true := by
  decide +kernel
def t27868 : CertTree := (.dual 8 [(1,p 0x2678e628b14830e1882),(1,p 0x1e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t27868_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,4,6,2] [7] [] t27868 = true := by
  decide +kernel
def t27867 : CertTree := (.branch false t54242 [(1,t54243),(3,t54244),(5,t54245)])
theorem t27867_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,6,4,7,2] [] [] t27867 = true := by
  dsimp only [t27867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54242_ok,t54243_ok,t54244_ok,t54245_ok]
  decide +kernel
def t27866 : CertTree := (.conflictDup 4 6 6 8)
theorem t27866_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,6,4,0,2] [] [] t27866 = true := by
  decide +kernel
def t27865 : CertTree := (.conflictDup 3 5 6 8)
theorem t27865_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,6,4,0,2] [] [] t27865 = true := by
  decide +kernel
def t27864 : CertTree := (.advance 0 2 t54241)
theorem t27864_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,6,4,0,2] [] [] t27864 = true := by
  dsimp only [t27864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54241_ok]
  decide +kernel
def t27863 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27863_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,6,4,0,2] [7] [] t27863 = true := by
  decide +kernel
def t27862 : CertTree := (.conflictDup 4 6 8 10)
theorem t27862_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,0,4,7,2] [] [] t27862 = true := by
  decide +kernel
def t27861 : CertTree := (.branch false t54237 [(1,t54238),(3,t54239),(8,t54240)])
theorem t27861_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,7,4,0,2] [] [] t27861 = true := by
  dsimp only [t27861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54237_ok,t54238_ok,t54239_ok,t54240_ok]
  decide +kernel
def t27860 : CertTree := (.branch false t54233 [(1,t54234),(6,t54235),(8,t54236)])
theorem t27860_ok : checkTreeNode 11 72 8 [1,0,5,7,3,6,0,4,0,2] [] [] t27860 = true := by
  dsimp only [t27860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54233_ok,t54234_ok,t54235_ok,t54236_ok]
  decide +kernel
def t27859 : CertTree := (.advance 0 2 t54232)
theorem t27859_ok : checkTreeNode 11 72 8 [1,7,5,0,3,6,0,4,0,2] [] [] t27859 = true := by
  dsimp only [t27859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54232_ok]
  decide +kernel
def t27858 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27858_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,0,4,0,2] [7] [] t27858 = true := by
  decide +kernel
def t27857 : CertTree := (.conflictDup 3 5 8 10)
theorem t27857_ok : checkTreeNode 11 72 8 [1,0,5,6,3,0,0,4,7,2] [] [] t27857 = true := by
  decide +kernel
def t27856 : CertTree := (.conflictDup 2 4 6 8)
theorem t27856_ok : checkTreeNode 11 72 8 [1,0,5,6,3,0,7,4,0,2] [] [] t27856 = true := by
  decide +kernel
def t27855 : CertTree := (.branch false t54228 [(1,t54229),(6,t54230),(8,t54231)])
theorem t27855_ok : checkTreeNode 11 72 8 [1,0,5,6,3,7,0,4,0,2] [] [] t27855 = true := by
  dsimp only [t27855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54228_ok,t54229_ok,t54230_ok,t54231_ok]
  decide +kernel
def t27854 : CertTree := (.dual 10001 [(625,p 0xa9494154483143988),(417,p 0xa9494113c63143188),(833,p 0x54a4a089e318a),(208,p 0x54a4a089a318a),(209,p 0xa4a479a318a)] [])
theorem t27854_ok : checkTreeNode 11 72 8 [1,7,5,6,3,0,0,4,0,2] [] [] t27854 = true := by
  decide +kernel
def t27853 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27853_ok : checkTreeNode 11 72 8 [1,0,5,6,3,0,0,4,0,2] [7] [] t27853 = true := by
  decide +kernel
def t27852 : CertTree := (.branch false t54223 [(3,t54224),(5,t54225),(6,t54226),(8,t54227)])
theorem t27852_ok : checkTreeNode 11 72 8 [1,6,5,0,3,0,0,4,0,2] [] [] t27852 = true := by
  dsimp only [t27852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54223_ok,t54224_ok,t54225_ok,t54226_ok,t54227_ok]
  decide +kernel
def t27851 : CertTree := (.branch false t54218 [(2,t54219),(3,t54220),(5,t54221),(6,t54222)])
theorem t27851_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,0,4,7,2] [] [] t27851 = true := by
  dsimp only [t27851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54218_ok,t54219_ok,t54220_ok,t54221_ok,t54222_ok]
  decide +kernel
def t27850 : CertTree := (.branch false t54213 [(2,t54214),(3,t54215),(5,t54216),(8,t54217)])
theorem t27850_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,7,4,0,2] [] [] t27850 = true := by
  dsimp only [t27850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54213_ok,t54214_ok,t54215_ok,t54216_ok,t54217_ok]
  decide +kernel
def t27849 : CertTree := (.branch false t54208 [(2,t54209),(3,t54210),(6,t54211),(8,t54212)])
theorem t27849_ok : checkTreeNode 11 72 8 [1,5,0,0,3,7,0,4,0,2] [] [] t27849 = true := by
  dsimp only [t27849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54208_ok,t54209_ok,t54210_ok,t54211_ok,t54212_ok]
  decide +kernel
def t27848 : CertTree := (.branch false t54203 [(2,t54204),(5,t54205),(6,t54206),(8,t54207)])
theorem t27848_ok : checkTreeNode 11 72 8 [1,5,0,7,3,0,0,4,0,2] [] [] t27848 = true := by
  dsimp only [t27848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54203_ok,t54204_ok,t54205_ok,t54206_ok,t54207_ok]
  decide +kernel
def t27847 : CertTree := (.branch false t54198 [(3,t54199),(5,t54200),(6,t54201),(8,t54202)])
theorem t27847_ok : checkTreeNode 11 72 8 [1,5,7,0,3,0,0,4,0,2] [] [] t27847 = true := by
  dsimp only [t27847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54198_ok,t54199_ok,t54200_ok,t54201_ok,t54202_ok]
  decide +kernel
def t27846 : CertTree := (.dual 10001 [(625,p 0x1529282a890628f2c518828c2),(417,p 0x1529282278c628d1c318818c2),(833,p 0x1529282278c628b1c318818c2),(208,p 0x1529282268c628b1c318818c2),(209,p 0x14948f3463142908)] [])
theorem t27846_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,0,4,0,2] [7] [] t27846 = true := by
  decide +kernel
def t27845 : CertTree := (.branch false t54193 [(1,t54194),(2,t54195),(3,t54196),(5,t54197)])
theorem t27845_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,4,6,5,2] [] [] t27845 = true := by
  dsimp only [t27845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54193_ok,t54194_ok,t54195_ok,t54196_ok,t54197_ok]
  decide +kernel
def t27844 : CertTree := (.branch false t54188 [(1,t54189),(2,t54190),(3,t54191),(7,t54192)])
theorem t27844_ok : checkTreeNode 11 72 8 [1,0,0,0,3,6,4,0,5,2] [] [] t27844 = true := by
  dsimp only [t27844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54188_ok,t54189_ok,t54190_ok,t54191_ok,t54192_ok]
  decide +kernel
def t27843 : CertTree := (.branch false t54183 [(1,t54184),(2,t54185),(5,t54186),(7,t54187)])
theorem t27843_ok : checkTreeNode 11 72 8 [1,0,0,6,3,0,4,0,5,2] [] [] t27843 = true := by
  dsimp only [t27843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54183_ok,t54184_ok,t54185_ok,t54186_ok,t54187_ok]
  decide +kernel
def t27842 : CertTree := (.branch false t54178 [(1,t54179),(3,t54180),(5,t54181),(7,t54182)])
theorem t27842_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,4,0,5,2] [] [] t27842 = true := by
  dsimp only [t27842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54178_ok,t54179_ok,t54180_ok,t54181_ok,t54182_ok]
  decide +kernel
def t27841 : CertTree := (.conflictDup 5 7 7 9)
theorem t27841_ok : checkTreeNode 11 72 8 [1,0,0,0,3,7,4,5,6,2] [] [] t27841 = true := by
  decide +kernel
def t27840 : CertTree := (.dual 10000 [(833,p 0x88c628631048a1082),(1667,p 0x731848a1082),(2500,p 0x631848a1082)] [])
theorem t27840_ok : checkTreeNode 11 72 8 [1,0,0,7,3,0,4,5,6,2] [] [] t27840 = true := by
  decide +kernel
def t27839 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t27839_ok : checkTreeNode 11 72 8 [1,0,7,0,3,0,4,5,6,2] [] [] t27839 = true := by
  decide +kernel
def t27838 : CertTree := (.conflictDup 0 2 8 10)
theorem t27838_ok : checkTreeNode 11 72 8 [1,7,0,0,3,0,4,5,6,2] [] [] t27838 = true := by
  decide +kernel
def t27837 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t27837_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,4,5,6,2] [7] [] t27837 = true := by
  decide +kernel
def t27836 : CertTree := (.conflictDup 6 8 8 10)
theorem t27836_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,4,5,7,2] [] [] t27836 = true := by
  decide +kernel
def t27835 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e29261492912083162882),(1177,p 0x15292814938d14830e1882),(1470,p 0xa1082)] [])
theorem t27835_ok : checkTreeNode 11 72 8 [1,0,6,0,3,7,4,5,0,2] [] [] t27835 = true := by
  decide +kernel
def t27834 : CertTree := (.branch false t54174 [(1,t54175),(5,t54176),(8,t54177)])
theorem t27834_ok : checkTreeNode 11 72 8 [1,0,6,7,3,0,4,5,0,2] [] [] t27834 = true := by
  dsimp only [t27834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54174_ok,t54175_ok,t54176_ok,t54177_ok]
  decide +kernel
def t27833 : CertTree := (.advance 0 2 t54173)
theorem t27833_ok : checkTreeNode 11 72 8 [1,7,6,0,3,0,4,5,0,2] [] [] t27833 = true := by
  dsimp only [t27833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54173_ok]
  decide +kernel
def t27832 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27832_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,4,5,0,2] [7] [] t27832 = true := by
  decide +kernel
def t27831 : CertTree := (.branch false t54168 [(2,t54169),(3,t54170),(5,t54171),(8,t54172)])
theorem t27831_ok : checkTreeNode 11 72 8 [1,6,0,0,3,0,4,5,0,2] [] [] t27831 = true := by
  dsimp only [t27831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54168_ok,t54169_ok,t54170_ok,t54171_ok,t54172_ok]
  decide +kernel
def t11547 : CertTree := (.branch false t27868 [(1,t27869),(3,t27870),(5,t27871),(6,t27872)])
theorem t11547_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,0,4,6,2] [] [] t11547 = true := by
  dsimp only [t11547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27868_ok,t27869_ok,t27870_ok,t27871_ok,t27872_ok]
  decide +kernel
def t11546 : CertTree := (.branch false t27863 [(1,t27864),(3,t27865),(5,t27866),(8,t27867)])
theorem t11546_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,6,4,0,2] [] [] t11546 = true := by
  dsimp only [t11546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27863_ok,t27864_ok,t27865_ok,t27866_ok,t27867_ok]
  decide +kernel
def t11545 : CertTree := (.branch false t27858 [(1,t27859),(3,t27860),(6,t27861),(8,t27862)])
theorem t11545_ok : checkTreeNode 11 72 7 [1,0,5,0,3,6,0,4,0,2] [] [] t11545 = true := by
  dsimp only [t11545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27858_ok,t27859_ok,t27860_ok,t27861_ok,t27862_ok]
  decide +kernel
def t11544 : CertTree := (.branch false t27853 [(1,t27854),(5,t27855),(6,t27856),(8,t27857)])
theorem t11544_ok : checkTreeNode 11 72 7 [1,0,5,6,3,0,0,4,0,2] [] [] t11544 = true := by
  dsimp only [t11544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27853_ok,t27854_ok,t27855_ok,t27856_ok,t27857_ok]
  decide +kernel
def t11543 : CertTree := (.advance 0 2 t27852)
theorem t11543_ok : checkTreeNode 11 72 7 [1,6,5,0,3,0,0,4,0,2] [] [] t11543 = true := by
  dsimp only [t11543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27852_ok]
  decide +kernel
def t11542 : CertTree := (.dual 16 [(2,p 0x1529282a88e628d1483122082),(1,p 0x54a4a079e318a14840e1882)] [])
theorem t11542_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,0,4,0,2] [6] [] t11542 = true := by
  decide +kernel
def t11541 : CertTree := (.branch false t27846 [(2,t27847),(3,t27848),(5,t27849),(6,t27850),(8,t27851)])
theorem t11541_ok : checkTreeNode 11 72 7 [1,5,0,0,3,0,0,4,0,2] [] [] t11541 = true := by
  dsimp only [t11541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27846_ok,t27847_ok,t27848_ok,t27849_ok,t27850_ok,t27851_ok]
  decide +kernel
def t11540 : CertTree := (.advance 8 10 t27845)
theorem t11540_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,4,6,5,2] [] [] t11540 = true := by
  dsimp only [t11540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27845_ok]
  decide +kernel
def t11539 : CertTree := (.advance 8 10 t27844)
theorem t11539_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,4,0,5,2] [] [] t11539 = true := by
  dsimp only [t11539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27844_ok]
  decide +kernel
def t11538 : CertTree := (.advance 8 10 t27843)
theorem t11538_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,4,0,5,2] [] [] t11538 = true := by
  dsimp only [t11538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27843_ok]
  decide +kernel
def t11537 : CertTree := (.advance 8 10 t27842)
theorem t11537_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,4,0,5,2] [] [] t11537 = true := by
  dsimp only [t11537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27842_ok]
  decide +kernel
def t11536 : CertTree := (.conflictDup 0 2 8 10)
theorem t11536_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,4,0,5,2] [] [] t11536 = true := by
  decide +kernel
def t11535 : CertTree := (.dual 10002 [(476,p 0xa94839320c51e6962882),(953,p 0xa94838f1cc51a58e1882),(476,p 0x631838a1082),(714,p 0xa1082)] [])
theorem t11535_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,4,0,5,2] [6] [] t11535 = true := by
  decide +kernel
def t11534 : CertTree := (.branch false t27837 [(1,t27838),(2,t27839),(3,t27840),(5,t27841)])
theorem t11534_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,4,5,6,2] [] [] t11534 = true := by
  dsimp only [t11534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27837_ok,t27838_ok,t27839_ok,t27840_ok,t27841_ok]
  decide +kernel
def t11533 : CertTree := (.conflictDup 4 6 6 8)
theorem t11533_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,4,5,0,2] [] [] t11533 = true := by
  decide +kernel
def t11532 : CertTree := (.conflictDup 3 5 6 8)
theorem t11532_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,4,5,0,2] [] [] t11532 = true := by
  decide +kernel
def t11531 : CertTree := (.branch false t27832 [(1,t27833),(3,t27834),(5,t27835),(8,t27836)])
theorem t11531_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,4,5,0,2] [] [] t11531 = true := by
  dsimp only [t11531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27832_ok,t27833_ok,t27834_ok,t27835_ok,t27836_ok]
  decide +kernel
def t11530 : CertTree := (.advance 0 2 t27831)
theorem t11530_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,4,5,0,2] [] [] t11530 = true := by
  dsimp only [t11530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27831_ok]
  decide +kernel
def t11529 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t11529_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,4,5,0,2] [6] [] t11529 = true := by
  decide +kernel
def t3655 : CertTree := (.branch false t11542 [(1,t11543),(3,t11544),(5,t11545),(6,t11546),(8,t11547)])
theorem t3655_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,0,4,0,2] [] [] t3655 = true := by
  dsimp only [t3655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11542_ok,t11543_ok,t11544_ok,t11545_ok,t11546_ok,t11547_ok]
  decide +kernel
def t3654 : CertTree := (.advance 0 2 t11541)
theorem t3654_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,0,4,0,2] [] [] t3654 = true := by
  dsimp only [t3654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11541_ok]
  decide +kernel
def t3653 : CertTree := (.dual 10002 [(366,p 0x2a525055520c51e6962882),(610,p 0x2a52505511cc51a5922082),(244,p 0x2a525044f18c51638e1882),(365,p 0x2a52503cf18c51638e1882),(244,p 0x2a52503cd18c51638a1082)] [])
theorem t3653_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,4,0,2] [5] [] t3653 = true := by
  decide +kernel
def t3652 : CertTree := (.branch false t11535 [(1,t11536),(2,t11537),(3,t11538),(5,t11539),(7,t11540)])
theorem t3652_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,0,5,2] [] [] t3652 = true := by
  dsimp only [t3652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11535_ok,t11536_ok,t11537_ok,t11538_ok,t11539_ok,t11540_ok]
  decide +kernel
def t3651 : CertTree := (.branch false t11529 [(1,t11530),(2,t11531),(3,t11532),(5,t11533),(8,t11534)])
theorem t3651_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,5,0,2] [] [] t3651 = true := by
  dsimp only [t3651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11529_ok,t11530_ok,t11531_ok,t11532_ok,t11533_ok,t11534_ok]
  decide +kernel
end Pure11L72
