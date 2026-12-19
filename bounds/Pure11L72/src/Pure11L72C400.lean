import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208207 : CertTree := (.dual 8 [(1,p 0x162882)] [])
theorem t208207_ok : checkTreeNode 11 72 14 [1,0,2,5,9,13,6,4,8,3] [] [] t208207 = true := by
  decide +kernel
def t208206 : CertTree := (.conflictDup 1 3 7 10)
theorem t208206_ok : checkTreeNode 11 72 14 [1,13,2,5,9,0,6,4,8,3] [] [] t208206 = true := by
  decide +kernel
def t208205 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t208205_ok : checkTreeNode 11 72 14 [1,0,2,5,9,0,6,4,8,3] [13] [] t208205 = true := by
  decide +kernel
def t208204 : CertTree := (.conflictDup 2 4 7 9)
theorem t208204_ok : checkTreeNode 11 72 14 [1,5,2,13,10,9,12,4,11,3] [] [] t208204 = true := by
  decide +kernel
def t208203 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t208203_ok : checkTreeNode 11 72 14 [1,5,2,0,10,9,12,4,11,3] [13] [] t208203 = true := by
  decide +kernel
def t208202 : CertTree := (.conflictDup 2 4 8 10)
theorem t208202_ok : checkTreeNode 11 72 14 [1,5,2,13,9,11,10,4,12,3] [] [] t208202 = true := by
  decide +kernel
def t208201 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t208201_ok : checkTreeNode 11 72 14 [1,5,2,0,9,11,10,4,12,3] [13] [] t208201 = true := by
  decide +kernel
def t208200 : CertTree := (.conflictDup 2 4 7 9)
theorem t208200_ok : checkTreeNode 11 72 14 [1,5,2,13,9,10,12,4,11,3] [] [] t208200 = true := by
  decide +kernel
def t208199 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t208199_ok : checkTreeNode 11 72 14 [1,5,2,0,9,10,12,4,11,3] [13] [] t208199 = true := by
  decide +kernel
def t208194 : CertTree := (.conflictDup 4 6 7 9)
theorem t208194_ok : checkTreeNode 11 72 14 [1,7,2,0,4,13,6,5,12,3] [] [] t208194 = true := by
  decide +kernel
def t208193 : CertTree := (.conflictDup 2 4 8 10)
theorem t208193_ok : checkTreeNode 11 72 14 [1,7,2,13,4,0,6,5,12,3] [] [] t208193 = true := by
  decide +kernel
def t208192 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208192_ok : checkTreeNode 11 72 14 [1,7,2,0,4,0,6,5,12,3] [13] [] t208192 = true := by
  decide +kernel
def t208191 : CertTree := (.conflictDup 4 6 8 10)
theorem t208191_ok : checkTreeNode 11 72 14 [1,7,2,0,4,12,6,5,13,3] [] [] t208191 = true := by
  decide +kernel
def t208190 : CertTree := (.conflictDup 0 4 5 8)
theorem t208190_ok : checkTreeNode 11 72 14 [1,7,2,13,4,12,6,5,0,3] [] [] t208190 = true := by
  decide +kernel
def t208189 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208189_ok : checkTreeNode 11 72 14 [1,7,2,0,4,12,6,5,0,3] [13] [] t208189 = true := by
  decide +kernel
def t208188 : CertTree := (.conflictDup 2 4 8 10)
theorem t208188_ok : checkTreeNode 11 72 14 [1,6,2,13,4,10,11,5,12,3] [] [] t208188 = true := by
  decide +kernel
def t208187 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t208187_ok : checkTreeNode 11 72 14 [1,6,2,0,4,10,11,5,12,3] [13] [] t208187 = true := by
  decide +kernel
def t184936 : CertTree := (.conflictDup 2 5 5 7)
theorem t184936_ok : checkTreeNode 11 72 13 [1,0,2,5,12,8,11,4,6,3] [] [] t184936 = true := by
  decide +kernel
def t184935 : CertTree := (.conflictDup 0 2 7 10)
theorem t184935_ok : checkTreeNode 11 72 13 [1,12,2,5,0,8,11,4,6,3] [] [] t184935 = true := by
  decide +kernel
def t184934 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t184934_ok : checkTreeNode 11 72 13 [1,0,2,5,0,8,11,4,6,3] [12] [] t184934 = true := by
  decide +kernel
def t184933 : CertTree := (.conflictDup 3 5 6 8)
theorem t184933_ok : checkTreeNode 11 72 13 [1,0,2,5,11,8,12,4,6,3] [] [] t184933 = true := by
  decide +kernel
def t184932 : CertTree := (.conflictDup 0 2 7 10)
theorem t184932_ok : checkTreeNode 11 72 13 [1,12,2,5,11,8,0,4,6,3] [] [] t184932 = true := by
  decide +kernel
def t184931 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t184931_ok : checkTreeNode 11 72 13 [1,0,2,5,11,8,0,4,6,3] [12] [] t184931 = true := by
  decide +kernel
def t184930 : CertTree := (.branch false t208205 [(1,t208206),(5,t208207)])
theorem t184930_ok : checkTreeNode 11 72 13 [1,0,2,5,9,0,6,4,8,3] [] [] t184930 = true := by
  dsimp only [t184930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208205_ok,t208206_ok,t208207_ok]
  decide +kernel
def t184929 : CertTree := (.conflictDup 5 7 7 10)
theorem t184929_ok : checkTreeNode 11 72 13 [1,5,2,0,11,10,9,4,12,3] [] [] t184929 = true := by
  decide +kernel
def t184928 : CertTree := (.conflictDup 3 5 5 8)
theorem t184928_ok : checkTreeNode 11 72 13 [1,5,2,12,11,10,9,4,0,3] [] [] t184928 = true := by
  decide +kernel
def t184927 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184927_ok : checkTreeNode 11 72 13 [1,5,2,0,11,10,9,4,0,3] [12] [] t184927 = true := by
  decide +kernel
def t184926 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t184926_ok : checkTreeNode 11 72 13 [1,5,2,0,10,11,9,4,12,3] [] [] t184926 = true := by
  decide +kernel
def t184925 : CertTree := (.conflictDup 2 5 5 8)
theorem t184925_ok : checkTreeNode 11 72 13 [1,5,2,12,10,11,9,4,0,3] [] [] t184925 = true := by
  decide +kernel
def t184924 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184924_ok : checkTreeNode 11 72 13 [1,5,2,0,10,11,9,4,0,3] [12] [] t184924 = true := by
  decide +kernel
def t184923 : CertTree := (.conflictDup 5 7 7 10)
theorem t184923_ok : checkTreeNode 11 72 13 [1,5,2,0,11,9,10,4,12,3] [] [] t184923 = true := by
  decide +kernel
def t184922 : CertTree := (.conflictDup 2 4 6 8)
theorem t184922_ok : checkTreeNode 11 72 13 [1,5,2,12,11,9,10,4,0,3] [] [] t184922 = true := by
  decide +kernel
def t184921 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184921_ok : checkTreeNode 11 72 13 [1,5,2,0,11,9,10,4,0,3] [12] [] t184921 = true := by
  decide +kernel
def t184920 : CertTree := (.branch false t208203 [(3,t208204)])
theorem t184920_ok : checkTreeNode 11 72 13 [1,5,2,0,10,9,12,4,11,3] [] [] t184920 = true := by
  dsimp only [t184920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208203_ok,t208204_ok]
  decide +kernel
def t184919 : CertTree := (.conflictDup 2 4 8 10)
theorem t184919_ok : checkTreeNode 11 72 13 [1,5,2,12,10,9,0,4,11,3] [] [] t184919 = true := by
  decide +kernel
def t184918 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t184918_ok : checkTreeNode 11 72 13 [1,5,2,0,10,9,0,4,11,3] [12] [] t184918 = true := by
  decide +kernel
def t184917 : CertTree := (.conflictDup 6 8 8 10)
theorem t184917_ok : checkTreeNode 11 72 13 [1,5,2,0,10,9,11,4,12,3] [] [] t184917 = true := by
  decide +kernel
def t184916 : CertTree := (.conflictDup 2 5 5 8)
theorem t184916_ok : checkTreeNode 11 72 13 [1,5,2,12,10,9,11,4,0,3] [] [] t184916 = true := by
  decide +kernel
def t184915 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t184915_ok : checkTreeNode 11 72 13 [1,5,2,0,10,9,11,4,0,3] [12] [] t184915 = true := by
  decide +kernel
def t184914 : CertTree := (.branch false t208201 [(3,t208202)])
theorem t184914_ok : checkTreeNode 11 72 13 [1,5,2,0,9,11,10,4,12,3] [] [] t184914 = true := by
  dsimp only [t184914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208201_ok,t208202_ok]
  decide +kernel
def t184913 : CertTree := (.conflictDup 2 4 6 8)
theorem t184913_ok : checkTreeNode 11 72 13 [1,5,2,12,9,11,10,4,0,3] [] [] t184913 = true := by
  decide +kernel
def t184912 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184912_ok : checkTreeNode 11 72 13 [1,5,2,0,9,11,10,4,0,3] [12] [] t184912 = true := by
  decide +kernel
def t184911 : CertTree := (.branch false t208199 [(3,t208200)])
theorem t184911_ok : checkTreeNode 11 72 13 [1,5,2,0,9,10,12,4,11,3] [] [] t184911 = true := by
  dsimp only [t184911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208199_ok,t208200_ok]
  decide +kernel
def t184910 : CertTree := (.conflictDup 2 4 8 10)
theorem t184910_ok : checkTreeNode 11 72 13 [1,5,2,12,9,10,0,4,11,3] [] [] t184910 = true := by
  decide +kernel
def t184909 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t184909_ok : checkTreeNode 11 72 13 [1,5,2,0,9,10,0,4,11,3] [12] [] t184909 = true := by
  decide +kernel
def t184908 : CertTree := (.conflictDup 6 8 8 10)
theorem t184908_ok : checkTreeNode 11 72 13 [1,5,2,0,9,10,11,4,12,3] [] [] t184908 = true := by
  decide +kernel
def t184907 : CertTree := (.conflictDup 3 5 5 7)
theorem t184907_ok : checkTreeNode 11 72 13 [1,5,2,12,9,10,11,4,0,3] [] [] t184907 = true := by
  decide +kernel
def t184906 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t184906_ok : checkTreeNode 11 72 13 [1,5,2,0,9,10,11,4,0,3] [12] [] t184906 = true := by
  decide +kernel
def t184862 : CertTree := (.conflictDup 5 7 7 10)
theorem t184862_ok : checkTreeNode 11 72 13 [1,0,2,7,4,12,6,10,5,3] [] [] t184862 = true := by
  decide +kernel
def t184861 : CertTree := (.conflictDup 0 3 7 9)
theorem t184861_ok : checkTreeNode 11 72 13 [1,12,2,7,4,0,6,10,5,3] [] [] t184861 = true := by
  decide +kernel
def t184860 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t184860_ok : checkTreeNode 11 72 13 [1,0,2,7,4,0,6,10,5,3] [12] [] t184860 = true := by
  decide +kernel
def t184859 : CertTree := (.branch false t208192 [(3,t208193),(5,t208194)])
theorem t184859_ok : checkTreeNode 11 72 13 [1,7,2,0,4,0,6,5,12,3] [] [] t184859 = true := by
  dsimp only [t184859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208192_ok,t208193_ok,t208194_ok]
  decide +kernel
def t184858 : CertTree := (.branch false t208189 [(3,t208190),(8,t208191)])
theorem t184858_ok : checkTreeNode 11 72 13 [1,7,2,0,4,12,6,5,0,3] [] [] t184858 = true := by
  dsimp only [t184858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208189_ok,t208190_ok,t208191_ok]
  decide +kernel
def t184857 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t184857_ok : checkTreeNode 11 72 13 [1,7,2,12,4,0,6,5,0,3] [] [] t184857 = true := by
  decide +kernel
def t184856 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t184856_ok : checkTreeNode 11 72 13 [1,7,2,0,4,0,6,5,0,3] [12] [] t184856 = true := by
  decide +kernel
def t184855 : CertTree := (.conflictDup 4 6 6 8)
theorem t184855_ok : checkTreeNode 11 72 13 [1,6,2,0,4,12,11,5,10,3] [] [] t184855 = true := by
  decide +kernel
def t184854 : CertTree := (.conflictDup 2 5 7 10)
theorem t184854_ok : checkTreeNode 11 72 13 [1,6,2,12,4,0,11,5,10,3] [] [] t184854 = true := by
  decide +kernel
def t184853 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184853_ok : checkTreeNode 11 72 13 [1,6,2,0,4,0,11,5,10,3] [12] [] t184853 = true := by
  decide +kernel
def t184852 : CertTree := (.conflictDup 4 6 7 9)
theorem t184852_ok : checkTreeNode 11 72 13 [1,6,2,0,4,12,10,5,11,3] [] [] t184852 = true := by
  decide +kernel
def t184851 : CertTree := (.conflictDup 2 4 8 10)
theorem t184851_ok : checkTreeNode 11 72 13 [1,6,2,12,4,0,10,5,11,3] [] [] t184851 = true := by
  decide +kernel
def t184850 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184850_ok : checkTreeNode 11 72 13 [1,6,2,0,4,0,10,5,11,3] [12] [] t184850 = true := by
  decide +kernel
def t184849 : CertTree := (.branch false t208187 [(3,t208188)])
theorem t184849_ok : checkTreeNode 11 72 13 [1,6,2,0,4,10,11,5,12,3] [] [] t184849 = true := by
  dsimp only [t184849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208187_ok,t208188_ok]
  decide +kernel
def t184848 : CertTree := (.conflictDup 3 5 6 8)
theorem t184848_ok : checkTreeNode 11 72 13 [1,6,2,12,4,10,11,5,0,3] [] [] t184848 = true := by
  decide +kernel
def t184847 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t184847_ok : checkTreeNode 11 72 13 [1,6,2,0,4,10,11,5,0,3] [12] [] t184847 = true := by
  decide +kernel
def t152965 : CertTree := (.branch false t184934 [(1,t184935),(4,t184936)])
theorem t152965_ok : checkTreeNode 11 72 12 [1,0,2,5,0,8,11,4,6,3] [] [] t152965 = true := by
  dsimp only [t152965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184934_ok,t184935_ok,t184936_ok]
  decide +kernel
def t152964 : CertTree := (.branch false t184931 [(1,t184932),(6,t184933)])
theorem t152964_ok : checkTreeNode 11 72 12 [1,0,2,5,11,8,0,4,6,3] [] [] t152964 = true := by
  dsimp only [t152964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184931_ok,t184932_ok,t184933_ok]
  decide +kernel
def t152963 : CertTree := (.conflictDup 1 3 7 10)
theorem t152963_ok : checkTreeNode 11 72 12 [1,11,2,5,0,8,0,4,6,3] [] [] t152963 = true := by
  decide +kernel
def t152962 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t152962_ok : checkTreeNode 11 72 12 [1,0,2,5,0,8,0,4,6,3] [11] [] t152962 = true := by
  decide +kernel
def t152961 : CertTree := (.advance 7 9 t184930)
theorem t152961_ok : checkTreeNode 11 72 12 [1,0,2,5,9,0,6,4,8,3] [] [] t152961 = true := by
  dsimp only [t152961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184930_ok]
  decide +kernel
def t152960 : CertTree := (.dual 10 [(1,p 0x1a58a41842082102),(2,p 0x5922106)] [])
theorem t152960_ok : checkTreeNode 11 72 12 [1,5,2,0,0,10,9,4,11,3] [] [] t152960 = true := by
  decide +kernel
def t152959 : CertTree := (.branch false t184927 [(3,t184928),(8,t184929)])
theorem t152959_ok : checkTreeNode 11 72 12 [1,5,2,0,11,10,9,4,0,3] [] [] t152959 = true := by
  dsimp only [t152959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184927_ok,t184928_ok,t184929_ok]
  decide +kernel
def t152958 : CertTree := (.conflictDup 2 4 6 8)
theorem t152958_ok : checkTreeNode 11 72 12 [1,5,2,11,0,10,9,4,0,3] [] [] t152958 = true := by
  decide +kernel
def t152957 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152957_ok : checkTreeNode 11 72 12 [1,5,2,0,0,10,9,4,0,3] [11] [] t152957 = true := by
  decide +kernel
def t152956 : CertTree := (.dual 2 [(1,p 0x18c6122106),(1,p 0x318c)] [])
theorem t152956_ok : checkTreeNode 11 72 12 [1,5,2,0,10,0,9,4,11,3] [] [] t152956 = true := by
  decide +kernel
def t152955 : CertTree := (.branch false t184924 [(3,t184925),(8,t184926)])
theorem t152955_ok : checkTreeNode 11 72 12 [1,5,2,0,10,11,9,4,0,3] [] [] t152955 = true := by
  dsimp only [t152955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184924_ok,t184925_ok,t184926_ok]
  decide +kernel
def t152954 : CertTree := (.conflictDup 2 4 6 8)
theorem t152954_ok : checkTreeNode 11 72 12 [1,5,2,11,10,0,9,4,0,3] [] [] t152954 = true := by
  decide +kernel
def t152953 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152953_ok : checkTreeNode 11 72 12 [1,5,2,0,10,0,9,4,0,3] [11] [] t152953 = true := by
  decide +kernel
def t152952 : CertTree := (.conflictDup 6 8 8 10)
theorem t152952_ok : checkTreeNode 11 72 12 [1,5,2,0,0,9,10,4,11,3] [] [] t152952 = true := by
  decide +kernel
def t152951 : CertTree := (.branch false t184921 [(3,t184922),(8,t184923)])
theorem t152951_ok : checkTreeNode 11 72 12 [1,5,2,0,11,9,10,4,0,3] [] [] t152951 = true := by
  dsimp only [t152951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184921_ok,t184922_ok,t184923_ok]
  decide +kernel
def t152950 : CertTree := (.conflictDup 0 4 5 7)
theorem t152950_ok : checkTreeNode 11 72 12 [1,5,2,11,0,9,10,4,0,3] [] [] t152950 = true := by
  decide +kernel
def t152949 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152949_ok : checkTreeNode 11 72 12 [1,5,2,0,0,9,10,4,0,3] [11] [] t152949 = true := by
  decide +kernel
def t152948 : CertTree := (.branch false t184918 [(3,t184919),(6,t184920)])
theorem t152948_ok : checkTreeNode 11 72 12 [1,5,2,0,10,9,0,4,11,3] [] [] t152948 = true := by
  dsimp only [t152948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184918_ok,t184919_ok,t184920_ok]
  decide +kernel
def t152947 : CertTree := (.branch false t184915 [(3,t184916),(8,t184917)])
theorem t152947_ok : checkTreeNode 11 72 12 [1,5,2,0,10,9,11,4,0,3] [] [] t152947 = true := by
  dsimp only [t152947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184915_ok,t184916_ok,t184917_ok]
  decide +kernel
def t152946 : CertTree := (.conflictDup 0 4 4 6)
theorem t152946_ok : checkTreeNode 11 72 12 [1,5,2,11,10,9,0,4,0,3] [] [] t152946 = true := by
  decide +kernel
def t152945 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152945_ok : checkTreeNode 11 72 12 [1,5,2,0,10,9,0,4,0,3] [11] [] t152945 = true := by
  decide +kernel
def t152944 : CertTree := (.conflictDup 6 8 8 10)
theorem t152944_ok : checkTreeNode 11 72 12 [1,5,2,0,9,0,10,4,11,3] [] [] t152944 = true := by
  decide +kernel
def t152943 : CertTree := (.branch false t184912 [(3,t184913),(8,t184914)])
theorem t152943_ok : checkTreeNode 11 72 12 [1,5,2,0,9,11,10,4,0,3] [] [] t152943 = true := by
  dsimp only [t152943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184912_ok,t184913_ok,t184914_ok]
  decide +kernel
def t152942 : CertTree := (.dual 4 [(1,p 0x15292822318a)] [])
theorem t152942_ok : checkTreeNode 11 72 12 [1,5,2,11,9,0,10,4,0,3] [] [] t152942 = true := by
  decide +kernel
def t152941 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152941_ok : checkTreeNode 11 72 12 [1,5,2,0,9,0,10,4,0,3] [11] [] t152941 = true := by
  decide +kernel
def t152940 : CertTree := (.branch false t184909 [(3,t184910),(6,t184911)])
theorem t152940_ok : checkTreeNode 11 72 12 [1,5,2,0,9,10,0,4,11,3] [] [] t152940 = true := by
  dsimp only [t152940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184909_ok,t184910_ok,t184911_ok]
  decide +kernel
def t152939 : CertTree := (.branch false t184906 [(3,t184907),(8,t184908)])
theorem t152939_ok : checkTreeNode 11 72 12 [1,5,2,0,9,10,11,4,0,3] [] [] t152939 = true := by
  dsimp only [t152939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184906_ok,t184907_ok,t184908_ok]
  decide +kernel
def t152938 : CertTree := (.conflictDup 0 4 4 6)
theorem t152938_ok : checkTreeNode 11 72 12 [1,5,2,11,9,10,0,4,0,3] [] [] t152938 = true := by
  decide +kernel
def t152937 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152937_ok : checkTreeNode 11 72 12 [1,5,2,0,9,10,0,4,0,3] [11] [] t152937 = true := by
  decide +kernel
def t152885 : CertTree := (.branch false t184860 [(1,t184861),(5,t184862)])
theorem t152885_ok : checkTreeNode 11 72 12 [1,0,2,7,4,0,6,10,5,3] [] [] t152885 = true := by
  dsimp only [t152885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184860_ok,t184861_ok,t184862_ok]
  decide +kernel
def t152884 : CertTree := (.branch false t184856 [(3,t184857),(5,t184858),(8,t184859)])
theorem t152884_ok : checkTreeNode 11 72 12 [1,7,2,0,4,0,6,5,0,3] [] [] t152884 = true := by
  dsimp only [t152884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184856_ok,t184857_ok,t184858_ok,t184859_ok]
  decide +kernel
def t152883 : CertTree := (.branch false t184853 [(3,t184854),(5,t184855)])
theorem t152883_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,11,5,10,3] [] [] t152883 = true := by
  dsimp only [t152883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184853_ok,t184854_ok,t184855_ok]
  decide +kernel
def t152882 : CertTree := (.conflictDup 4 6 7 9)
theorem t152882_ok : checkTreeNode 11 72 12 [1,6,2,0,4,11,0,5,10,3] [] [] t152882 = true := by
  decide +kernel
def t152881 : CertTree := (.conflictDup 2 4 8 10)
theorem t152881_ok : checkTreeNode 11 72 12 [1,6,2,11,4,0,0,5,10,3] [] [] t152881 = true := by
  decide +kernel
def t152880 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t152880_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,0,5,10,3] [11] [] t152880 = true := by
  decide +kernel
def t152879 : CertTree := (.branch false t184850 [(3,t184851),(5,t184852)])
theorem t152879_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,10,5,11,3] [] [] t152879 = true := by
  dsimp only [t152879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184850_ok,t184851_ok,t184852_ok]
  decide +kernel
def t152878 : CertTree := (.conflictDup 4 6 6 8)
theorem t152878_ok : checkTreeNode 11 72 12 [1,6,2,0,4,11,10,5,0,3] [] [] t152878 = true := by
  decide +kernel
def t152877 : CertTree := (.conflictDup 3 5 6 8)
theorem t152877_ok : checkTreeNode 11 72 12 [1,6,2,11,4,0,10,5,0,3] [] [] t152877 = true := by
  decide +kernel
def t152876 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152876_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,10,5,0,3] [11] [] t152876 = true := by
  decide +kernel
def t152875 : CertTree := (.conflictDup 4 6 8 10)
theorem t152875_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,0,5,11,3] [] [] t152875 = true := by
  decide +kernel
def t152874 : CertTree := (.branch false t184847 [(3,t184848),(8,t184849)])
theorem t152874_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,11,5,0,3] [] [] t152874 = true := by
  dsimp only [t152874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184847_ok,t184848_ok,t184849_ok]
  decide +kernel
def t152873 : CertTree := (.dual 10003 [(1429,p 0x2a52504c839841ca),(2857,p 0x4a52)] [])
theorem t152873_ok : checkTreeNode 11 72 12 [1,6,2,11,4,10,0,5,0,3] [] [] t152873 = true := by
  decide +kernel
def t152872 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152872_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,0,5,0,3] [11] [] t152872 = true := by
  decide +kernel
def t114900 : CertTree := (.branch false t152962 [(1,t152963),(4,t152964),(6,t152965)])
theorem t114900_ok : checkTreeNode 11 72 11 [1,0,2,5,0,8,0,4,6,3] [] [] t114900 = true := by
  dsimp only [t114900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152962_ok,t152963_ok,t152964_ok,t152965_ok]
  decide +kernel
def t114899 : CertTree := (.advance 8 10 t152961)
theorem t114899_ok : checkTreeNode 11 72 11 [1,0,2,5,9,0,6,4,8,3] [] [] t114899 = true := by
  dsimp only [t114899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152961_ok]
  decide +kernel
def t114898 : CertTree := (.conflictDup 6 8 8 10)
theorem t114898_ok : checkTreeNode 11 72 11 [1,5,2,0,0,0,9,4,10,3] [] [] t114898 = true := by
  decide +kernel
def t114897 : CertTree := (.branch false t152957 [(3,t152958),(4,t152959),(8,t152960)])
theorem t114897_ok : checkTreeNode 11 72 11 [1,5,2,0,0,10,9,4,0,3] [] [] t114897 = true := by
  dsimp only [t114897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152957_ok,t152958_ok,t152959_ok,t152960_ok]
  decide +kernel
def t114896 : CertTree := (.branch false t152953 [(3,t152954),(5,t152955),(8,t152956)])
theorem t114896_ok : checkTreeNode 11 72 11 [1,5,2,0,10,0,9,4,0,3] [] [] t114896 = true := by
  dsimp only [t114896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152953_ok,t152954_ok,t152955_ok,t152956_ok]
  decide +kernel
def t114895 : CertTree := (.dual 8 [(1,p 0xa94940f3452902946),(1,p 0x29291e314a),(2,p 0x25291a294a)] [])
theorem t114895_ok : checkTreeNode 11 72 11 [1,5,2,10,0,0,9,4,0,3] [] [] t114895 = true := by
  decide +kernel
def t114894 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t114894_ok : checkTreeNode 11 72 11 [1,5,2,0,0,0,9,4,0,3] [10] [] t114894 = true := by
  decide +kernel
def t114893 : CertTree := (.dual 2 [(1,p 0x839c6922106)] [])
theorem t114893_ok : checkTreeNode 11 72 11 [1,5,2,0,0,9,0,4,10,3] [] [] t114893 = true := by
  decide +kernel
def t114892 : CertTree := (.branch false t152949 [(3,t152950),(4,t152951),(8,t152952)])
theorem t114892_ok : checkTreeNode 11 72 11 [1,5,2,0,0,9,10,4,0,3] [] [] t114892 = true := by
  dsimp only [t114892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152949_ok,t152950_ok,t152951_ok,t152952_ok]
  decide +kernel
def t114891 : CertTree := (.branch false t152945 [(3,t152946),(6,t152947),(8,t152948)])
theorem t114891_ok : checkTreeNode 11 72 11 [1,5,2,0,10,9,0,4,0,3] [] [] t114891 = true := by
  dsimp only [t114891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152945_ok,t152946_ok,t152947_ok,t152948_ok]
  decide +kernel
def t114890 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t114890_ok : checkTreeNode 11 72 11 [1,5,2,10,0,9,0,4,0,3] [] [] t114890 = true := by
  decide +kernel
def t114889 : CertTree := (.dual 10002 [(395,p 0xa94941528e62268a41852082102),(789,p 0xa94941520e61a58a41852082102),(132,p 0x54a4a0890730d24420c2104),(263,p 0x15292810738d24420c2104),(132,p 0x2a525020e71a2108),(1842,p 0x294a)] [])
theorem t114889_ok : checkTreeNode 11 72 11 [1,5,2,0,0,9,0,4,0,3] [10] [] t114889 = true := by
  decide +kernel
def t114888 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t114888_ok : checkTreeNode 11 72 11 [1,5,2,0,9,0,0,4,10,3] [] [] t114888 = true := by
  decide +kernel
def t114887 : CertTree := (.branch false t152941 [(3,t152942),(5,t152943),(8,t152944)])
theorem t114887_ok : checkTreeNode 11 72 11 [1,5,2,0,9,0,10,4,0,3] [] [] t114887 = true := by
  dsimp only [t114887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152941_ok,t152942_ok,t152943_ok,t152944_ok]
  decide +kernel
def t114886 : CertTree := (.branch false t152937 [(3,t152938),(6,t152939),(8,t152940)])
theorem t114886_ok : checkTreeNode 11 72 11 [1,5,2,0,9,10,0,4,0,3] [] [] t114886 = true := by
  dsimp only [t114886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152937_ok,t152938_ok,t152939_ok,t152940_ok]
  decide +kernel
def t114885 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t114885_ok : checkTreeNode 11 72 11 [1,5,2,10,9,0,0,4,0,3] [] [] t114885 = true := by
  decide +kernel
def t114884 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t114884_ok : checkTreeNode 11 72 11 [1,5,2,0,9,0,0,4,0,3] [10] [] t114884 = true := by
  decide +kernel
def t114823 : CertTree := (.advance 3 5 t152885)
theorem t114823_ok : checkTreeNode 11 72 11 [1,0,2,7,4,0,6,10,5,3] [] [] t114823 = true := by
  dsimp only [t114823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152885_ok]
  decide +kernel
def t114822 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882)] [])
theorem t114822_ok : checkTreeNode 11 72 11 [1,0,2,7,4,10,6,0,5,3] [] [] t114822 = true := by
  decide +kernel
def t114821 : CertTree := (.conflictDup 0 2 3 5)
theorem t114821_ok : checkTreeNode 11 72 11 [1,10,2,7,4,0,6,0,5,3] [] [] t114821 = true := by
  decide +kernel
def t114820 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114820_ok : checkTreeNode 11 72 11 [1,0,2,7,4,0,6,0,5,3] [10] [] t114820 = true := by
  decide +kernel
def t114819 : CertTree := (.advance 6 8 t152884)
theorem t114819_ok : checkTreeNode 11 72 11 [1,7,2,0,4,0,6,5,0,3] [] [] t114819 = true := by
  dsimp only [t114819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152884_ok]
  decide +kernel
def t114818 : CertTree := (.branch false t152880 [(3,t152881),(5,t152882),(6,t152883)])
theorem t114818_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,0,5,10,3] [] [] t114818 = true := by
  dsimp only [t114818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152880_ok,t152881_ok,t152882_ok,t152883_ok]
  decide +kernel
def t114817 : CertTree := (.branch false t152876 [(3,t152877),(5,t152878),(8,t152879)])
theorem t114817_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,10,5,0,3] [] [] t114817 = true := by
  dsimp only [t114817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152876_ok,t152877_ok,t152878_ok,t152879_ok]
  decide +kernel
def t114816 : CertTree := (.branch false t152872 [(3,t152873),(6,t152874),(8,t152875)])
theorem t114816_ok : checkTreeNode 11 72 11 [1,6,2,0,4,10,0,5,0,3] [] [] t114816 = true := by
  dsimp only [t114816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152872_ok,t152873_ok,t152874_ok,t152875_ok]
  decide +kernel
def t114815 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t114815_ok : checkTreeNode 11 72 11 [1,6,2,10,4,0,0,5,0,3] [] [] t114815 = true := by
  decide +kernel
def t114814 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t114814_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,0,5,0,3] [10] [] t114814 = true := by
  decide +kernel
def t76199 : CertTree := (.advance 7 9 t114900)
theorem t76199_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,0,4,6,3] [] [] t76199 = true := by
  dsimp only [t76199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114900_ok]
  decide +kernel
def t76198 : CertTree := (.conflictDup 5 7 7 10)
theorem t76198_ok : checkTreeNode 11 72 10 [1,0,2,5,0,9,6,4,8,3] [] [] t76198 = true := by
  decide +kernel
def t76197 : CertTree := (.advance 6 8 t114899)
theorem t76197_ok : checkTreeNode 11 72 10 [1,0,2,5,9,0,6,4,8,3] [] [] t76197 = true := by
  dsimp only [t76197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114899_ok]
  decide +kernel
def t76196 : CertTree := (.conflictDup 1 3 8 10)
theorem t76196_ok : checkTreeNode 11 72 10 [1,9,2,5,0,0,6,4,8,3] [] [] t76196 = true := by
  decide +kernel
def t76195 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t76195_ok : checkTreeNode 11 72 10 [1,0,2,5,0,0,6,4,8,3] [9] [] t76195 = true := by
  decide +kernel
def t76194 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76194_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,6,4,9,3] [] [] t76194 = true := by
  decide +kernel
def t76193 : CertTree := (.conflictDup 3 5 5 7)
theorem t76193_ok : checkTreeNode 11 72 10 [1,0,2,5,9,8,6,4,0,3] [] [] t76193 = true := by
  decide +kernel
def t76192 : CertTree := (.conflictDup 0 2 6 8)
theorem t76192_ok : checkTreeNode 11 72 10 [1,9,2,5,0,8,6,4,0,3] [] [] t76192 = true := by
  decide +kernel
def t76191 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76191_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,6,4,0,3] [9] [] t76191 = true := by
  decide +kernel
def t76190 : CertTree := (.conflictDup 3 5 7 9)
theorem t76190_ok : checkTreeNode 11 72 10 [1,0,2,5,8,0,6,4,9,3] [] [] t76190 = true := by
  decide +kernel
def t76189 : CertTree := (.conflictDup 2 5 5 7)
theorem t76189_ok : checkTreeNode 11 72 10 [1,0,2,5,8,9,6,4,0,3] [] [] t76189 = true := by
  decide +kernel
def t76188 : CertTree := (.conflictDup 0 2 6 8)
theorem t76188_ok : checkTreeNode 11 72 10 [1,9,2,5,8,0,6,4,0,3] [] [] t76188 = true := by
  decide +kernel
def t76187 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t76187_ok : checkTreeNode 11 72 10 [1,0,2,5,8,0,6,4,0,3] [9] [] t76187 = true := by
  decide +kernel
def t76186 : CertTree := (.conflictDup 5 7 7 10)
theorem t76186_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,9,4,8,3] [] [] t76186 = true := by
  decide +kernel
def t76185 : CertTree := (.conflictDup 4 6 7 10)
theorem t76185_ok : checkTreeNode 11 72 10 [1,0,2,5,9,6,0,4,8,3] [] [] t76185 = true := by
  decide +kernel
def t76184 : CertTree := (.conflictDup 1 3 8 10)
theorem t76184_ok : checkTreeNode 11 72 10 [1,9,2,5,0,6,0,4,8,3] [] [] t76184 = true := by
  decide +kernel
def t76183 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t76183_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,0,4,8,3] [9] [] t76183 = true := by
  decide +kernel
def t76182 : CertTree := (.conflictDup 6 8 8 10)
theorem t76182_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,8,4,9,3] [] [] t76182 = true := by
  decide +kernel
def t76181 : CertTree := (.conflictDup 3 5 5 7)
theorem t76181_ok : checkTreeNode 11 72 10 [1,0,2,5,9,6,8,4,0,3] [] [] t76181 = true := by
  decide +kernel
def t76180 : CertTree := (.conflictDup 0 3 6 8)
theorem t76180_ok : checkTreeNode 11 72 10 [1,9,2,5,0,6,8,4,0,3] [] [] t76180 = true := by
  decide +kernel
def t76179 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76179_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,8,4,0,3] [9] [] t76179 = true := by
  decide +kernel
def t76178 : CertTree := (.conflictDup 6 8 8 10)
theorem t76178_ok : checkTreeNode 11 72 10 [1,0,2,5,6,0,8,4,9,3] [] [] t76178 = true := by
  decide +kernel
def t76177 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t76177_ok : checkTreeNode 11 72 10 [1,0,2,5,6,9,8,4,0,3] [] [] t76177 = true := by
  decide +kernel
def t76176 : CertTree := (.conflictDup 0 3 6 8)
theorem t76176_ok : checkTreeNode 11 72 10 [1,9,2,5,6,0,8,4,0,3] [] [] t76176 = true := by
  decide +kernel
def t76175 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t76175_ok : checkTreeNode 11 72 10 [1,0,2,5,6,0,8,4,0,3] [9] [] t76175 = true := by
  decide +kernel
def t76174 : CertTree := (.dual 8 [(1,p 0x2279a58a41842082102),(1,p 0x89e6922106),(2,p 0x79a294a)] [])
theorem t76174_ok : checkTreeNode 11 72 10 [1,5,2,0,0,0,0,4,9,3] [] [] t76174 = true := by
  decide +kernel
def t76173 : CertTree := (.branch false t114894 [(3,t114895),(4,t114896),(5,t114897),(8,t114898)])
theorem t76173_ok : checkTreeNode 11 72 10 [1,5,2,0,0,0,9,4,0,3] [] [] t76173 = true := by
  dsimp only [t76173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114894_ok,t114895_ok,t114896_ok,t114897_ok,t114898_ok]
  decide +kernel
def t76172 : CertTree := (.branch false t114889 [(3,t114890),(4,t114891),(6,t114892),(8,t114893)])
theorem t76172_ok : checkTreeNode 11 72 10 [1,5,2,0,0,9,0,4,0,3] [] [] t76172 = true := by
  dsimp only [t76172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114889_ok,t114890_ok,t114891_ok,t114892_ok,t114893_ok]
  decide +kernel
def t76171 : CertTree := (.branch false t114884 [(3,t114885),(5,t114886),(6,t114887),(8,t114888)])
theorem t76171_ok : checkTreeNode 11 72 10 [1,5,2,0,9,0,0,4,0,3] [] [] t76171 = true := by
  dsimp only [t76171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114884_ok,t114885_ok,t114886_ok,t114887_ok,t114888_ok]
  decide +kernel
def t76170 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t76170_ok : checkTreeNode 11 72 10 [1,5,2,9,0,0,0,4,0,3] [] [] t76170 = true := by
  decide +kernel
def t76169 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t76169_ok : checkTreeNode 11 72 10 [1,5,2,0,0,0,0,4,0,3] [9] [] t76169 = true := by
  decide +kernel
def t76083 : CertTree := (.conflictDup 4 6 6 8)
theorem t76083_ok : checkTreeNode 11 72 10 [1,0,2,0,4,9,7,6,5,3] [] [] t76083 = true := by
  decide +kernel
def t76082 : CertTree := (.conflictDup 2 4 7 9)
theorem t76082_ok : checkTreeNode 11 72 10 [1,0,2,9,4,0,7,6,5,3] [] [] t76082 = true := by
  decide +kernel
def t76081 : CertTree := (.conflictDup 1 3 7 9)
theorem t76081_ok : checkTreeNode 11 72 10 [1,9,2,0,4,0,7,6,5,3] [] [] t76081 = true := by
  decide +kernel
def t76080 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76080_ok : checkTreeNode 11 72 10 [1,0,2,0,4,0,7,6,5,3] [9] [] t76080 = true := by
  decide +kernel
def t76079 : CertTree := (.conflictDup 5 7 7 10)
theorem t76079_ok : checkTreeNode 11 72 10 [1,0,2,0,4,9,6,7,5,3] [] [] t76079 = true := by
  decide +kernel
def t76078 : CertTree := (.conflictDup 2 5 7 10)
theorem t76078_ok : checkTreeNode 11 72 10 [1,0,2,9,4,0,6,7,5,3] [] [] t76078 = true := by
  decide +kernel
def t76077 : CertTree := (.conflictDup 0 3 7 9)
theorem t76077_ok : checkTreeNode 11 72 10 [1,9,2,0,4,0,6,7,5,3] [] [] t76077 = true := by
  decide +kernel
def t76076 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76076_ok : checkTreeNode 11 72 10 [1,0,2,0,4,0,6,7,5,3] [9] [] t76076 = true := by
  decide +kernel
def t76075 : CertTree := (.conflictDup 4 7 7 10)
theorem t76075_ok : checkTreeNode 11 72 10 [1,0,2,0,4,7,6,9,5,3] [] [] t76075 = true := by
  decide +kernel
def t76074 : CertTree := (.conflictDup 3 5 5 7)
theorem t76074_ok : checkTreeNode 11 72 10 [1,0,2,9,4,7,6,0,5,3] [] [] t76074 = true := by
  decide +kernel
def t76073 : CertTree := (.conflictDup 1 3 4 6)
theorem t76073_ok : checkTreeNode 11 72 10 [1,9,2,0,4,7,6,0,5,3] [] [] t76073 = true := by
  decide +kernel
def t76072 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t76072_ok : checkTreeNode 11 72 10 [1,0,2,0,4,7,6,0,5,3] [9] [] t76072 = true := by
  decide +kernel
def t76071 : CertTree := (.branch false t114820 [(1,t114821),(5,t114822),(7,t114823)])
theorem t76071_ok : checkTreeNode 11 72 10 [1,0,2,7,4,0,6,0,5,3] [] [] t76071 = true := by
  dsimp only [t76071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114820_ok,t114821_ok,t114822_ok,t114823_ok]
  decide +kernel
def t76070 : CertTree := (.conflictDup 5 7 7 10)
theorem t76070_ok : checkTreeNode 11 72 10 [1,0,2,0,4,6,9,7,5,3] [] [] t76070 = true := by
  decide +kernel
def t76069 : CertTree := (.conflictDup 2 5 7 10)
theorem t76069_ok : checkTreeNode 11 72 10 [1,0,2,9,4,6,0,7,5,3] [] [] t76069 = true := by
  decide +kernel
def t76068 : CertTree := (.conflictDup 0 3 7 9)
theorem t76068_ok : checkTreeNode 11 72 10 [1,9,2,0,4,6,0,7,5,3] [] [] t76068 = true := by
  decide +kernel
def t76067 : CertTree := (.dual 4 [(1,p 0x88e730b14830e1882)] [])
theorem t76067_ok : checkTreeNode 11 72 10 [1,0,2,0,4,6,0,7,5,3] [9] [] t76067 = true := by
  decide +kernel
def t76066 : CertTree := (.conflictDup 4 7 7 10)
theorem t76066_ok : checkTreeNode 11 72 10 [1,0,2,0,4,6,7,9,5,3] [] [] t76066 = true := by
  decide +kernel
def t76065 : CertTree := (.conflictDup 3 5 5 7)
theorem t76065_ok : checkTreeNode 11 72 10 [1,0,2,9,4,6,7,0,5,3] [] [] t76065 = true := by
  decide +kernel
def t76064 : CertTree := (.conflictDup 0 2 4 6)
theorem t76064_ok : checkTreeNode 11 72 10 [1,9,2,0,4,6,7,0,5,3] [] [] t76064 = true := by
  decide +kernel
def t76063 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t76063_ok : checkTreeNode 11 72 10 [1,0,2,0,4,6,7,0,5,3] [9] [] t76063 = true := by
  decide +kernel
def t76062 : CertTree := (.advance 0 3 t114819)
theorem t76062_ok : checkTreeNode 11 72 10 [1,7,2,0,4,0,6,5,0,3] [] [] t76062 = true := by
  dsimp only [t76062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114819_ok]
  decide +kernel
def t76061 : CertTree := (.branch false t114814 [(3,t114815),(5,t114816),(6,t114817),(8,t114818)])
theorem t76061_ok : checkTreeNode 11 72 10 [1,6,2,0,4,0,0,5,0,3] [] [] t76061 = true := by
  dsimp only [t76061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114814_ok,t114815_ok,t114816_ok,t114817_ok,t114818_ok]
  decide +kernel
def t43252 : CertTree := (.dual 10002 [(1667,p 0x89a294814a3122082),(3333,p 0x1a294a)] [])
theorem t43252_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,8,4,6,3] [] [] t43252 = true := by
  decide +kernel
def t43251 : CertTree := (.advance 8 10 t76199)
theorem t43251_ok : checkTreeNode 11 72 9 [1,0,2,5,0,8,0,4,6,3] [] [] t43251 = true := by
  dsimp only [t43251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76199_ok]
  decide +kernel
def t43250 : CertTree := (.conflictDup 3 5 7 10)
theorem t43250_ok : checkTreeNode 11 72 9 [1,0,2,5,8,0,0,4,6,3] [] [] t43250 = true := by
  decide +kernel
def t43249 : CertTree := (.conflictDup 0 2 8 10)
theorem t43249_ok : checkTreeNode 11 72 9 [1,8,2,5,0,0,0,4,6,3] [] [] t43249 = true := by
  decide +kernel
def t43248 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t43248_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,0,4,6,3] [8] [] t43248 = true := by
  decide +kernel
def t43247 : CertTree := (.branch false t76195 [(1,t76196),(4,t76197),(5,t76198)])
theorem t43247_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,6,4,8,3] [] [] t43247 = true := by
  dsimp only [t43247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76195_ok,t76196_ok,t76197_ok,t76198_ok]
  decide +kernel
def t43246 : CertTree := (.branch false t76191 [(1,t76192),(4,t76193),(8,t76194)])
theorem t43246_ok : checkTreeNode 11 72 9 [1,0,2,5,0,8,6,4,0,3] [] [] t43246 = true := by
  dsimp only [t43246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76191_ok,t76192_ok,t76193_ok,t76194_ok]
  decide +kernel
def t43245 : CertTree := (.branch false t76187 [(1,t76188),(5,t76189),(8,t76190)])
theorem t43245_ok : checkTreeNode 11 72 9 [1,0,2,5,8,0,6,4,0,3] [] [] t43245 = true := by
  dsimp only [t43245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76187_ok,t76188_ok,t76189_ok,t76190_ok]
  decide +kernel
def t43244 : CertTree := (.conflictDup 1 3 6 8)
theorem t43244_ok : checkTreeNode 11 72 9 [1,8,2,5,0,0,6,4,0,3] [] [] t43244 = true := by
  decide +kernel
def t43243 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t43243_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,6,4,0,3] [8] [] t43243 = true := by
  decide +kernel
def t43242 : CertTree := (.branch false t76183 [(1,t76184),(4,t76185),(6,t76186)])
theorem t43242_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,0,4,8,3] [] [] t43242 = true := by
  dsimp only [t43242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76183_ok,t76184_ok,t76185_ok,t76186_ok]
  decide +kernel
def t43241 : CertTree := (.branch false t76179 [(1,t76180),(4,t76181),(8,t76182)])
theorem t43241_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,8,4,0,3] [] [] t43241 = true := by
  dsimp only [t43241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76179_ok,t76180_ok,t76181_ok,t76182_ok]
  decide +kernel
def t43240 : CertTree := (.dual 10002 [(1111,p 0x1529282a41cc1ce5122082),(556,p 0xa94941120e6122082)] [])
theorem t43240_ok : checkTreeNode 11 72 9 [1,0,2,5,8,6,0,4,0,3] [] [] t43240 = true := by
  decide +kernel
def t43239 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43239_ok : checkTreeNode 11 72 9 [1,8,2,5,0,6,0,4,0,3] [] [] t43239 = true := by
  decide +kernel
def t43238 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t43238_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,0,4,0,3] [8] [] t43238 = true := by
  decide +kernel
def t43237 : CertTree := (.conflictDup 3 5 8 10)
theorem t43237_ok : checkTreeNode 11 72 9 [1,0,2,5,6,0,0,4,8,3] [] [] t43237 = true := by
  decide +kernel
def t43236 : CertTree := (.branch false t76175 [(1,t76176),(5,t76177),(8,t76178)])
theorem t43236_ok : checkTreeNode 11 72 9 [1,0,2,5,6,0,8,4,0,3] [] [] t43236 = true := by
  dsimp only [t43236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76175_ok,t76176_ok,t76177_ok,t76178_ok]
  decide +kernel
def t43235 : CertTree := (.dual 10002 [(1250,p 0x1529282a41cc1ce5122082),(417,p 0xa9494111ce6122082)] [])
theorem t43235_ok : checkTreeNode 11 72 9 [1,0,2,5,6,8,0,4,0,3] [] [] t43235 = true := by
  decide +kernel
def t43234 : CertTree := (.conflictDup 0 3 3 5)
theorem t43234_ok : checkTreeNode 11 72 9 [1,8,2,5,6,0,0,4,0,3] [] [] t43234 = true := by
  decide +kernel
def t43233 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t43233_ok : checkTreeNode 11 72 9 [1,0,2,5,6,0,0,4,0,3] [8] [] t43233 = true := by
  decide +kernel
def t43232 : CertTree := (.branch false t76169 [(3,t76170),(4,t76171),(5,t76172),(6,t76173),(8,t76174)])
theorem t43232_ok : checkTreeNode 11 72 9 [1,5,2,0,0,0,0,4,0,3] [] [] t43232 = true := by
  dsimp only [t43232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76169_ok,t76170_ok,t76171_ok,t76172_ok,t76173_ok,t76174_ok]
  decide +kernel
def t43133 : CertTree := (.branch false t76080 [(1,t76081),(3,t76082),(5,t76083)])
theorem t43133_ok : checkTreeNode 11 72 9 [1,0,2,0,4,0,7,6,5,3] [] [] t43133 = true := by
  dsimp only [t43133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76080_ok,t76081_ok,t76082_ok,t76083_ok]
  decide +kernel
def t43132 : CertTree := (.branch false t76076 [(1,t76077),(3,t76078),(5,t76079)])
theorem t43132_ok : checkTreeNode 11 72 9 [1,0,2,0,4,0,6,7,5,3] [] [] t43132 = true := by
  dsimp only [t43132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76076_ok,t76077_ok,t76078_ok,t76079_ok]
  decide +kernel
def t43131 : CertTree := (.branch false t76072 [(1,t76073),(3,t76074),(7,t76075)])
theorem t43131_ok : checkTreeNode 11 72 9 [1,0,2,0,4,7,6,0,5,3] [] [] t43131 = true := by
  dsimp only [t43131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76072_ok,t76073_ok,t76074_ok,t76075_ok]
  decide +kernel
def t43130 : CertTree := (.advance 2 4 t76071)
theorem t43130_ok : checkTreeNode 11 72 9 [1,0,2,7,4,0,6,0,5,3] [] [] t43130 = true := by
  dsimp only [t43130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76071_ok]
  decide +kernel
def t43129 : CertTree := (.branch false t76067 [(1,t76068),(3,t76069),(6,t76070)])
theorem t43129_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,0,7,5,3] [] [] t43129 = true := by
  dsimp only [t43129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76067_ok,t76068_ok,t76069_ok,t76070_ok]
  decide +kernel
def t43128 : CertTree := (.branch false t76063 [(1,t76064),(3,t76065),(7,t76066)])
theorem t43128_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,7,0,5,3] [] [] t43128 = true := by
  dsimp only [t43128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76063_ok,t76064_ok,t76065_ok,t76066_ok]
  decide +kernel
def t43127 : CertTree := (.conflictDup 4 6 6 8)
theorem t43127_ok : checkTreeNode 11 72 9 [1,0,2,0,4,8,7,5,6,3] [] [] t43127 = true := by
  decide +kernel
def t43126 : CertTree := (.conflictDup 2 5 7 10)
theorem t43126_ok : checkTreeNode 11 72 9 [1,0,2,8,4,0,7,5,6,3] [] [] t43126 = true := by
  decide +kernel
def t43125 : CertTree := (.conflictDup 0 2 8 10)
theorem t43125_ok : checkTreeNode 11 72 9 [1,8,2,0,4,0,7,5,6,3] [] [] t43125 = true := by
  decide +kernel
def t43124 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t43124_ok : checkTreeNode 11 72 9 [1,0,2,0,4,0,7,5,6,3] [8] [] t43124 = true := by
  decide +kernel
def t43123 : CertTree := (.conflictDup 4 6 7 9)
theorem t43123_ok : checkTreeNode 11 72 9 [1,0,2,0,4,8,6,5,7,3] [] [] t43123 = true := by
  decide +kernel
def t43122 : CertTree := (.conflictDup 2 4 8 10)
theorem t43122_ok : checkTreeNode 11 72 9 [1,0,2,8,4,0,6,5,7,3] [] [] t43122 = true := by
  decide +kernel
def t43121 : CertTree := (.conflictDup 1 3 8 10)
theorem t43121_ok : checkTreeNode 11 72 9 [1,8,2,0,4,0,6,5,7,3] [] [] t43121 = true := by
  decide +kernel
def t43120 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t43120_ok : checkTreeNode 11 72 9 [1,0,2,0,4,0,6,5,7,3] [8] [] t43120 = true := by
  decide +kernel
def t43119 : CertTree := (.advance 1 3 t76062)
theorem t43119_ok : checkTreeNode 11 72 9 [1,7,2,0,4,0,6,5,0,3] [] [] t43119 = true := by
  dsimp only [t43119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76062_ok]
  decide +kernel
def t43118 : CertTree := (.conflictDup 5 7 7 9)
theorem t43118_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,7,5,8,3] [] [] t43118 = true := by
  decide +kernel
def t43117 : CertTree := (.conflictDup 3 5 6 8)
theorem t43117_ok : checkTreeNode 11 72 9 [1,0,2,8,4,6,7,5,0,3] [] [] t43117 = true := by
  decide +kernel
def t43116 : CertTree := (.conflictDup 1 3 4 6)
theorem t43116_ok : checkTreeNode 11 72 9 [1,8,2,0,4,6,7,5,0,3] [] [] t43116 = true := by
  decide +kernel
def t43115 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43115_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,7,5,0,3] [8] [] t43115 = true := by
  decide +kernel
def t43114 : CertTree := (.advance 0 3 t76061)
theorem t43114_ok : checkTreeNode 11 72 9 [1,6,2,0,4,0,0,5,0,3] [] [] t43114 = true := by
  dsimp only [t43114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76061_ok]
  decide +kernel
def t21071 : CertTree := (.branch false t43248 [(1,t43249),(4,t43250),(5,t43251),(6,t43252)])
theorem t21071_ok : checkTreeNode 11 72 8 [1,0,2,5,0,0,0,4,6,3] [] [] t21071 = true := by
  dsimp only [t21071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43248_ok,t43249_ok,t43250_ok,t43251_ok,t43252_ok]
  decide +kernel
def t21070 : CertTree := (.branch false t43243 [(1,t43244),(4,t43245),(5,t43246),(8,t43247)])
theorem t21070_ok : checkTreeNode 11 72 8 [1,0,2,5,0,0,6,4,0,3] [] [] t21070 = true := by
  dsimp only [t21070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43243_ok,t43244_ok,t43245_ok,t43246_ok,t43247_ok]
  decide +kernel
def t21069 : CertTree := (.branch false t43238 [(1,t43239),(4,t43240),(6,t43241),(8,t43242)])
theorem t21069_ok : checkTreeNode 11 72 8 [1,0,2,5,0,6,0,4,0,3] [] [] t21069 = true := by
  dsimp only [t21069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43238_ok,t43239_ok,t43240_ok,t43241_ok,t43242_ok]
  decide +kernel
def t21068 : CertTree := (.branch false t43233 [(1,t43234),(5,t43235),(6,t43236),(8,t43237)])
theorem t21068_ok : checkTreeNode 11 72 8 [1,0,2,5,6,0,0,4,0,3] [] [] t21068 = true := by
  dsimp only [t21068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43233_ok,t43234_ok,t43235_ok,t43236_ok,t43237_ok]
  decide +kernel
def t21067 : CertTree := (.advance 0 3 t43232)
theorem t21067_ok : checkTreeNode 11 72 8 [1,5,2,0,0,0,0,4,0,3] [] [] t21067 = true := by
  dsimp only [t21067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43232_ok]
  decide +kernel
def t20938 : CertTree := (.advance 8 10 t43133)
theorem t20938_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,7,6,5,3] [] [] t20938 = true := by
  dsimp only [t20938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43133_ok]
  decide +kernel
def t20937 : CertTree := (.conflictDup 4 6 7 9)
theorem t20937_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,0,6,5,3] [] [] t20937 = true := by
  decide +kernel
def t20936 : CertTree := (.conflictDup 3 5 7 9)
theorem t20936_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,0,6,5,3] [] [] t20936 = true := by
  decide +kernel
def t20935 : CertTree := (.conflictDup 0 2 8 10)
theorem t20935_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,0,6,5,3] [] [] t20935 = true := by
  decide +kernel
def t20934 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20934_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,0,6,5,3] [7] [] t20934 = true := by
  decide +kernel
def t20933 : CertTree := (.advance 8 10 t43132)
theorem t20933_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,6,7,5,3] [] [] t20933 = true := by
  dsimp only [t20933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43132_ok]
  decide +kernel
def t20932 : CertTree := (.advance 8 10 t43131)
theorem t20932_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,6,0,5,3] [] [] t20932 = true := by
  dsimp only [t20932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43131_ok]
  decide +kernel
def t20931 : CertTree := (.advance 8 10 t43130)
theorem t20931_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,6,0,5,3] [] [] t20931 = true := by
  dsimp only [t20931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43130_ok]
  decide +kernel
def t20930 : CertTree := (.conflictDup 0 2 8 10)
theorem t20930_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,6,0,5,3] [] [] t20930 = true := by
  decide +kernel
def t20929 : CertTree := (.dual 9998 [(217,p 0x54a41c990628f1883162882),(1087,p 0x54a41c88e628d1483122082),(435,p 0x10840f18c50e1882)] [])
theorem t20929_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,6,0,5,3] [7] [] t20929 = true := by
  decide +kernel
def t20928 : CertTree := (.advance 8 10 t43129)
theorem t20928_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,7,5,3] [] [] t20928 = true := by
  dsimp only [t20928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43129_ok]
  decide +kernel
def t20927 : CertTree := (.advance 8 10 t43128)
theorem t20927_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,7,0,5,3] [] [] t20927 = true := by
  dsimp only [t20927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43128_ok]
  decide +kernel
def t20926 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t20926_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,0,0,5,3] [] [] t20926 = true := by
  decide +kernel
def t20925 : CertTree := (.conflictDup 0 2 8 10)
theorem t20925_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,0,0,5,3] [] [] t20925 = true := by
  decide +kernel
def t20924 : CertTree := (.dual 10000 [(714,p 0x55528e610728f1883162882),(953,p 0xa9e39cc14840e1882),(238,p 0x39ce10840a1082)] [])
theorem t20924_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,0,5,3] [7] [] t20924 = true := by
  decide +kernel
def t20923 : CertTree := (.branch false t43124 [(1,t43125),(3,t43126),(5,t43127)])
theorem t20923_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,7,5,6,3] [] [] t20923 = true := by
  dsimp only [t20923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43124_ok,t43125_ok,t43126_ok,t43127_ok]
  decide +kernel
def t20922 : CertTree := (.conflictDup 4 6 7 9)
theorem t20922_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,0,5,6,3] [] [] t20922 = true := by
  decide +kernel
def t20921 : CertTree := (.conflictDup 2 4 8 10)
theorem t20921_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,0,5,6,3] [] [] t20921 = true := by
  decide +kernel
def t20920 : CertTree := (.conflictDup 1 3 8 10)
theorem t20920_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,0,5,6,3] [] [] t20920 = true := by
  decide +kernel
def t20919 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20919_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,0,5,6,3] [7] [] t20919 = true := by
  decide +kernel
def t20918 : CertTree := (.branch false t43120 [(1,t43121),(3,t43122),(5,t43123)])
theorem t20918_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,6,5,7,3] [] [] t20918 = true := by
  dsimp only [t20918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43120_ok,t43121_ok,t43122_ok,t43123_ok]
  decide +kernel
def t20917 : CertTree := (.conflictDup 4 6 6 8)
theorem t20917_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,6,5,0,3] [] [] t20917 = true := by
  decide +kernel
def t20916 : CertTree := (.conflictDup 3 5 6 8)
theorem t20916_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,6,5,0,3] [] [] t20916 = true := by
  decide +kernel
def t20915 : CertTree := (.advance 0 2 t43119)
theorem t20915_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,6,5,0,3] [] [] t20915 = true := by
  dsimp only [t20915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43119_ok]
  decide +kernel
def t20914 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t20914_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,6,5,0,3] [7] [] t20914 = true := by
  decide +kernel
def t20913 : CertTree := (.conflictDup 4 6 8 10)
theorem t20913_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,5,7,3] [] [] t20913 = true := by
  decide +kernel
def t20912 : CertTree := (.branch false t43115 [(1,t43116),(3,t43117),(8,t43118)])
theorem t20912_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,7,5,0,3] [] [] t20912 = true := by
  dsimp only [t20912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43115_ok,t43116_ok,t43117_ok,t43118_ok]
  decide +kernel
def t20911 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t20911_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,0,5,0,3] [] [] t20911 = true := by
  decide +kernel
def t20910 : CertTree := (.conflictDup 0 3 4 6)
theorem t20910_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,0,5,0,3] [] [] t20910 = true := by
  decide +kernel
def t20909 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20909_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,5,0,3] [7] [] t20909 = true := by
  decide +kernel
def t20908 : CertTree := (.conflictDup 3 5 8 10)
theorem t20908_ok : checkTreeNode 11 72 8 [1,0,2,6,4,0,0,5,7,3] [] [] t20908 = true := by
  decide +kernel
def t20907 : CertTree := (.conflictDup 2 5 6 8)
theorem t20907_ok : checkTreeNode 11 72 8 [1,0,2,6,4,0,7,5,0,3] [] [] t20907 = true := by
  decide +kernel
def t20906 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t20906_ok : checkTreeNode 11 72 8 [1,0,2,6,4,7,0,5,0,3] [] [] t20906 = true := by
  decide +kernel
def t20905 : CertTree := (.conflictDup 0 3 3 5)
theorem t20905_ok : checkTreeNode 11 72 8 [1,7,2,6,4,0,0,5,0,3] [] [] t20905 = true := by
  decide +kernel
def t20904 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t20904_ok : checkTreeNode 11 72 8 [1,0,2,6,4,0,0,5,0,3] [7] [] t20904 = true := by
  decide +kernel
def t20903 : CertTree := (.advance 1 3 t43114)
theorem t20903_ok : checkTreeNode 11 72 8 [1,6,2,0,4,0,0,5,0,3] [] [] t20903 = true := by
  dsimp only [t20903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43114_ok]
  decide +kernel
def t7787 : CertTree := (.advance 2 4 t21071)
theorem t7787_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,0,4,6,3] [] [] t7787 = true := by
  dsimp only [t7787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21071_ok]
  decide +kernel
def t7786 : CertTree := (.advance 2 4 t21070)
theorem t7786_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,6,4,0,3] [] [] t7786 = true := by
  dsimp only [t7786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21070_ok]
  decide +kernel
def t7785 : CertTree := (.advance 2 4 t21069)
theorem t7785_ok : checkTreeNode 11 72 7 [1,0,2,5,0,6,0,4,0,3] [] [] t7785 = true := by
  dsimp only [t7785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21069_ok]
  decide +kernel
def t7784 : CertTree := (.advance 2 4 t21068)
theorem t7784_ok : checkTreeNode 11 72 7 [1,0,2,5,6,0,0,4,0,3] [] [] t7784 = true := by
  dsimp only [t7784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21068_ok]
  decide +kernel
def t7783 : CertTree := (.conflictDup 0 2 2 4)
theorem t7783_ok : checkTreeNode 11 72 7 [1,6,2,5,0,0,0,4,0,3] [] [] t7783 = true := by
  decide +kernel
def t7782 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t7782_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,0,4,0,3] [6] [] t7782 = true := by
  decide +kernel
def t7781 : CertTree := (.advance 1 3 t21067)
theorem t7781_ok : checkTreeNode 11 72 7 [1,5,2,0,0,0,0,4,0,3] [] [] t7781 = true := by
  dsimp only [t7781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21067_ok]
  decide +kernel
def t7720 : CertTree := (.branch false t20934 [(1,t20935),(3,t20936),(5,t20937),(6,t20938)])
theorem t7720_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,6,5,3] [] [] t7720 = true := by
  dsimp only [t7720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20934_ok,t20935_ok,t20936_ok,t20937_ok,t20938_ok]
  decide +kernel
def t7719 : CertTree := (.branch false t20929 [(1,t20930),(3,t20931),(5,t20932),(7,t20933)])
theorem t7719_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,6,0,5,3] [] [] t7719 = true := by
  dsimp only [t7719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20929_ok,t20930_ok,t20931_ok,t20932_ok,t20933_ok]
  decide +kernel
def t7718 : CertTree := (.branch false t20924 [(1,t20925),(3,t20926),(6,t20927),(7,t20928)])
theorem t7718_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,0,0,5,3] [] [] t7718 = true := by
  dsimp only [t7718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20924_ok,t20925_ok,t20926_ok,t20927_ok,t20928_ok]
  decide +kernel
def t7717 : CertTree := (.conflictDup 2 4 8 10)
theorem t7717_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,0,0,5,3] [] [] t7717 = true := by
  decide +kernel
def t7716 : CertTree := (.conflictDup 1 3 8 10)
theorem t7716_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,0,0,5,3] [] [] t7716 = true := by
  decide +kernel
def t7715 : CertTree := (.dual 10000 [(238,p 0xaaaa90628f1883162882),(714,p 0xaaa88e628d1483122082),(238,p 0xa9e78e628b14830e1882),(477,p 0x2a79e318a14840e1882),(238,p 0x2679e318a14840e1882)] [])
theorem t7715_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,0,5,3] [6] [] t7715 = true := by
  decide +kernel
def t7714 : CertTree := (.branch false t20919 [(1,t20920),(3,t20921),(5,t20922),(6,t20923)])
theorem t7714_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,5,6,3] [] [] t7714 = true := by
  dsimp only [t7714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20919_ok,t20920_ok,t20921_ok,t20922_ok,t20923_ok]
  decide +kernel
def t7713 : CertTree := (.branch false t20914 [(1,t20915),(3,t20916),(5,t20917),(8,t20918)])
theorem t7713_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,6,5,0,3] [] [] t7713 = true := by
  dsimp only [t7713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20914_ok,t20915_ok,t20916_ok,t20917_ok,t20918_ok]
  decide +kernel
def t7712 : CertTree := (.branch false t20909 [(1,t20910),(3,t20911),(6,t20912),(8,t20913)])
theorem t7712_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,0,5,0,3] [] [] t7712 = true := by
  dsimp only [t7712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20909_ok,t20910_ok,t20911_ok,t20912_ok,t20913_ok]
  decide +kernel
def t7711 : CertTree := (.branch false t20904 [(1,t20905),(5,t20906),(6,t20907),(8,t20908)])
theorem t7711_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,0,5,0,3] [] [] t7711 = true := by
  dsimp only [t7711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20904_ok,t20905_ok,t20906_ok,t20907_ok,t20908_ok]
  decide +kernel
def t7710 : CertTree := (.advance 0 2 t20903)
theorem t7710_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,0,5,0,3] [] [] t7710 = true := by
  dsimp only [t7710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20903_ok]
  decide +kernel
def t7709 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t7709_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,5,0,3] [6] [] t7709 = true := by
  decide +kernel
def t2244 : CertTree := (.branch false t7782 [(1,t7783),(4,t7784),(5,t7785),(6,t7786),(8,t7787)])
theorem t2244_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,0,4,0,3] [] [] t2244 = true := by
  dsimp only [t2244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7782_ok,t7783_ok,t7784_ok,t7785_ok,t7786_ok,t7787_ok]
  decide +kernel
def t2243 : CertTree := (.advance 0 2 t7781)
theorem t2243_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,0,4,0,3] [] [] t2243 = true := by
  dsimp only [t2243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7781_ok]
  decide +kernel
def t2242 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t2242_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,4,0,3] [5] [] t2242 = true := by
  decide +kernel
def t2227 : CertTree := (.branch false t7715 [(1,t7716),(3,t7717),(5,t7718),(6,t7719),(7,t7720)])
theorem t2227_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,0,5,3] [] [] t2227 = true := by
  dsimp only [t2227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7715_ok,t7716_ok,t7717_ok,t7718_ok,t7719_ok,t7720_ok]
  decide +kernel
def t2226 : CertTree := (.branch false t7709 [(1,t7710),(3,t7711),(5,t7712),(6,t7713),(8,t7714)])
theorem t2226_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,5,0,3] [] [] t2226 = true := by
  dsimp only [t2226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7709_ok,t7710_ok,t7711_ok,t7712_ok,t7713_ok,t7714_ok]
  decide +kernel
end Pure11L72
