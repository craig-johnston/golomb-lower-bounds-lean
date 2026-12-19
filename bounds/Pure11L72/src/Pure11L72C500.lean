import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230451 : CertTree := (.conflictDup 2 4 6 8)
theorem t230451_ok : checkTreeNode 11 72 19 [1,8,5,18,3,7,12,11,4,2] [16] [] t230451 = true := by
  decide +kernel
def t230450 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t230450_ok : checkTreeNode 11 72 19 [1,8,5,0,3,7,12,11,4,2] [18,16] [] t230450 = true := by
  decide +kernel
def t230084 : CertTree := (.branch false t230450 [(3,t230451)])
theorem t230084_ok : checkTreeNode 11 72 18 [1,8,5,0,3,7,12,11,4,2] [16] [] t230084 = true := by
  dsimp only [t230084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230450_ok,t230451_ok]
  decide +kernel
def t229186 : CertTree := (.conflictDup 1 4 6 10)
theorem t229186_ok : checkTreeNode 11 72 17 [1,8,5,16,3,7,12,11,4,2] [] [] t229186 = true := by
  decide +kernel
def t229185 : CertTree := (.advance 7 10 t230084)
theorem t229185_ok : checkTreeNode 11 72 17 [1,8,5,0,3,7,12,11,4,2] [16] [] t229185 = true := by
  dsimp only [t229185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230084_ok]
  decide +kernel
def t229184 : CertTree := (.conflictDup 3 6 7 10)
theorem t229184_ok : checkTreeNode 11 72 17 [1,8,5,12,3,7,11,16,4,2] [] [] t229184 = true := by
  decide +kernel
def t229183 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t229183_ok : checkTreeNode 11 72 17 [1,8,5,12,3,7,11,0,4,2] [16] [] t229183 = true := by
  decide +kernel
def t227077 : CertTree := (.branch false t229185 [(3,t229186)])
theorem t227077_ok : checkTreeNode 11 72 16 [1,8,5,0,3,7,12,11,4,2] [] [] t227077 = true := by
  dsimp only [t227077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229185_ok,t229186_ok]
  decide +kernel
def t227076 : CertTree := (.branch false t229183 [(7,t229184)])
theorem t227076_ok : checkTreeNode 11 72 16 [1,8,5,12,3,7,11,0,4,2] [] [] t227076 = true := by
  dsimp only [t227076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229183_ok,t229184_ok]
  decide +kernel
def t223101 : CertTree := (.advance 7 9 t227077)
theorem t223101_ok : checkTreeNode 11 72 15 [1,8,5,0,3,7,12,11,4,2] [] [] t223101 = true := by
  dsimp only [t223101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227077_ok]
  decide +kernel
def t223100 : CertTree := (.advance 3 5 t227076)
theorem t223100_ok : checkTreeNode 11 72 15 [1,8,5,12,3,7,11,0,4,2] [] [] t223100 = true := by
  dsimp only [t223100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227076_ok]
  decide +kernel
def t213692 : CertTree := (.advance 0 3 t223101)
theorem t213692_ok : checkTreeNode 11 72 14 [1,8,5,0,3,7,12,11,4,2] [] [] t213692 = true := by
  dsimp only [t213692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223101_ok]
  decide +kernel
def t213691 : CertTree := (.advance 0 3 t223100)
theorem t213691_ok : checkTreeNode 11 72 14 [1,8,5,12,3,7,11,0,4,2] [] [] t213691 = true := by
  dsimp only [t213691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223100_ok]
  decide +kernel
def t213690 : CertTree := (.conflictDup 5 7 7 9)
theorem t213690_ok : checkTreeNode 11 72 14 [1,0,5,7,3,8,9,13,4,2] [] [] t213690 = true := by
  decide +kernel
def t213689 : CertTree := (.conflictDup 1 3 3 6)
theorem t213689_ok : checkTreeNode 11 72 14 [1,13,5,7,3,8,9,0,4,2] [] [] t213689 = true := by
  decide +kernel
def t213688 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213688_ok : checkTreeNode 11 72 14 [1,0,5,7,3,8,9,0,4,2] [13] [] t213688 = true := by
  decide +kernel
def t213687 : CertTree := (.conflictDup 4 6 7 10)
theorem t213687_ok : checkTreeNode 11 72 14 [1,6,0,8,3,13,5,4,10,2] [] [] t213687 = true := by
  decide +kernel
def t213686 : CertTree := (.conflictDup 2 4 6 10)
theorem t213686_ok : checkTreeNode 11 72 14 [1,6,13,8,3,0,5,4,10,2] [] [] t213686 = true := by
  decide +kernel
def t213685 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t213685_ok : checkTreeNode 11 72 14 [1,6,0,8,3,0,5,4,10,2] [13] [] t213685 = true := by
  decide +kernel
def t194971 : CertTree := (.conflictDup 2 5 7 9)
theorem t194971_ok : checkTreeNode 11 72 13 [1,9,5,8,3,0,7,12,4,2] [] [] t194971 = true := by
  decide +kernel
def t194970 : CertTree := (.conflictDup 1 4 4 7)
theorem t194970_ok : checkTreeNode 11 72 13 [1,9,5,8,3,12,7,0,4,2] [] [] t194970 = true := by
  decide +kernel
def t194969 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194969_ok : checkTreeNode 11 72 13 [1,9,5,8,3,0,7,0,4,2] [12] [] t194969 = true := by
  decide +kernel
def t194968 : CertTree := (.advance 1 3 t213692)
theorem t194968_ok : checkTreeNode 11 72 13 [1,8,5,0,3,7,12,11,4,2] [] [] t194968 = true := by
  dsimp only [t194968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213692_ok]
  decide +kernel
def t194967 : CertTree := (.conflictDup 2 4 7 10)
theorem t194967_ok : checkTreeNode 11 72 13 [1,8,5,12,3,7,0,11,4,2] [] [] t194967 = true := by
  decide +kernel
def t194966 : CertTree := (.dual 3 [(1,p 0x1e39cc1ce5162106)] [])
theorem t194966_ok : checkTreeNode 11 72 13 [1,8,5,0,3,7,0,11,4,2] [12] [] t194966 = true := by
  decide +kernel
def t194965 : CertTree := (.conflictDup 5 7 7 10)
theorem t194965_ok : checkTreeNode 11 72 13 [1,8,5,0,3,7,11,12,4,2] [] [] t194965 = true := by
  decide +kernel
def t194964 : CertTree := (.advance 1 3 t213691)
theorem t194964_ok : checkTreeNode 11 72 13 [1,8,5,12,3,7,11,0,4,2] [] [] t194964 = true := by
  dsimp only [t194964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213691_ok]
  decide +kernel
def t194963 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t194963_ok : checkTreeNode 11 72 13 [1,8,5,0,3,7,11,0,4,2] [12] [] t194963 = true := by
  decide +kernel
def t194962 : CertTree := (.branch false t213688 [(1,t213689),(7,t213690)])
theorem t194962_ok : checkTreeNode 11 72 13 [1,0,5,7,3,8,9,0,4,2] [] [] t194962 = true := by
  dsimp only [t194962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213688_ok,t213689_ok,t213690_ok]
  decide +kernel
def t194961 : CertTree := (.branch false t213685 [(2,t213686),(5,t213687)])
theorem t194961_ok : checkTreeNode 11 72 13 [1,6,0,8,3,0,5,4,10,2] [] [] t194961 = true := by
  dsimp only [t194961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213685_ok,t213686_ok,t213687_ok]
  decide +kernel
def t194960 : CertTree := (.conflictDup 4 7 7 10)
theorem t194960_ok : checkTreeNode 11 72 13 [1,6,0,8,3,10,5,4,12,2] [] [] t194960 = true := by
  decide +kernel
def t194959 : CertTree := (.conflictDup 0 3 5 8)
theorem t194959_ok : checkTreeNode 11 72 13 [1,6,12,8,3,10,5,4,0,2] [] [] t194959 = true := by
  decide +kernel
def t194958 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194958_ok : checkTreeNode 11 72 13 [1,6,0,8,3,10,5,4,0,2] [12] [] t194958 = true := by
  decide +kernel
def t194957 : CertTree := (.conflictDup 2 4 7 10)
theorem t194957_ok : checkTreeNode 11 72 13 [1,6,10,8,3,0,5,4,12,2] [] [] t194957 = true := by
  decide +kernel
def t194956 : CertTree := (.conflictDup 2 5 5 8)
theorem t194956_ok : checkTreeNode 11 72 13 [1,6,10,8,3,12,5,4,0,2] [] [] t194956 = true := by
  decide +kernel
def t194955 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t194955_ok : checkTreeNode 11 72 13 [1,6,10,8,3,0,5,4,0,2] [12] [] t194955 = true := by
  decide +kernel
def t194954 : CertTree := (.conflictDup 1 3 6 8)
theorem t194954_ok : checkTreeNode 11 72 13 [1,6,10,0,3,5,12,4,9,2] [] [] t194954 = true := by
  decide +kernel
def t194953 : CertTree := (.conflictDup 3 5 7 10)
theorem t194953_ok : checkTreeNode 11 72 13 [1,6,10,12,3,5,0,4,9,2] [] [] t194953 = true := by
  decide +kernel
def t194952 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t194952_ok : checkTreeNode 11 72 13 [1,6,10,0,3,5,0,4,9,2] [12] [] t194952 = true := by
  decide +kernel
def t194951 : CertTree := (.dual 30 [(1,p 0x6962882),(2,p 0x5922082),(2,p 0x38e1882),(1,p 0xa1082)] [])
theorem t194951_ok : checkTreeNode 11 72 13 [1,0,0,5,3,12,6,4,7,2] [] [] t194951 = true := by
  decide +kernel
def t194950 : CertTree := (.conflictDup 2 4 6 9)
theorem t194950_ok : checkTreeNode 11 72 13 [1,0,12,5,3,0,6,4,7,2] [] [] t194950 = true := by
  decide +kernel
def t194949 : CertTree := (.conflictDup 0 2 7 10)
theorem t194949_ok : checkTreeNode 11 72 13 [1,12,0,5,3,0,6,4,7,2] [] [] t194949 = true := by
  decide +kernel
def t194948 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t194948_ok : checkTreeNode 11 72 13 [1,0,0,5,3,0,6,4,7,2] [12] [] t194948 = true := by
  decide +kernel
def t194947 : CertTree := (.conflictDup 4 6 7 10)
theorem t194947_ok : checkTreeNode 11 72 13 [1,6,0,5,3,12,10,4,9,2] [] [] t194947 = true := by
  decide +kernel
def t194946 : CertTree := (.conflictDup 1 4 6 9)
theorem t194946_ok : checkTreeNode 11 72 13 [1,6,12,5,3,0,10,4,9,2] [] [] t194946 = true := by
  decide +kernel
def t194945 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t194945_ok : checkTreeNode 11 72 13 [1,6,0,5,3,0,10,4,9,2] [12] [] t194945 = true := by
  decide +kernel
def t166199 : CertTree := (.branch false t194969 [(5,t194970),(7,t194971)])
theorem t166199_ok : checkTreeNode 11 72 12 [1,9,5,8,3,0,7,0,4,2] [] [] t166199 = true := by
  dsimp only [t166199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194969_ok,t194970_ok,t194971_ok]
  decide +kernel
def t166198 : CertTree := (.conflictDup 3 5 7 10)
theorem t166198_ok : checkTreeNode 11 72 12 [1,0,5,11,3,7,9,8,4,2] [] [] t166198 = true := by
  decide +kernel
def t166197 : CertTree := (.conflictDup 0 2 7 9)
theorem t166197_ok : checkTreeNode 11 72 12 [1,11,5,0,3,7,9,8,4,2] [] [] t166197 = true := by
  decide +kernel
def t166196 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t166196_ok : checkTreeNode 11 72 12 [1,0,5,0,3,7,9,8,4,2] [11] [] t166196 = true := by
  decide +kernel
def t166195 : CertTree := (.conflictDup 2 5 7 10)
theorem t166195_ok : checkTreeNode 11 72 12 [1,0,5,9,3,7,8,11,4,2] [] [] t166195 = true := by
  decide +kernel
def t166194 : CertTree := (.conflictDup 0 2 3 5)
theorem t166194_ok : checkTreeNode 11 72 12 [1,11,5,9,3,7,8,0,4,2] [] [] t166194 = true := by
  decide +kernel
def t166193 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166193_ok : checkTreeNode 11 72 12 [1,0,5,9,3,7,8,0,4,2] [11] [] t166193 = true := by
  decide +kernel
def t166192 : CertTree := (.branch false t194966 [(3,t194967),(6,t194968)])
theorem t166192_ok : checkTreeNode 11 72 12 [1,8,5,0,3,7,0,11,4,2] [] [] t166192 = true := by
  dsimp only [t166192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194966_ok,t194967_ok,t194968_ok]
  decide +kernel
def t166191 : CertTree := (.branch false t194963 [(3,t194964),(7,t194965)])
theorem t166191_ok : checkTreeNode 11 72 12 [1,8,5,0,3,7,11,0,4,2] [] [] t166191 = true := by
  dsimp only [t166191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194963_ok,t194964_ok,t194965_ok]
  decide +kernel
def t166190 : CertTree := (.conflictDup 0 3 3 5)
theorem t166190_ok : checkTreeNode 11 72 12 [1,8,5,11,3,7,0,0,4,2] [] [] t166190 = true := by
  decide +kernel
def t166189 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce5162106)] [])
theorem t166189_ok : checkTreeNode 11 72 12 [1,8,5,0,3,7,0,0,4,2] [11] [] t166189 = true := by
  decide +kernel
def t166188 : CertTree := (.advance 2 4 t194962)
theorem t166188_ok : checkTreeNode 11 72 12 [1,0,5,7,3,8,9,0,4,2] [] [] t166188 = true := by
  dsimp only [t166188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194962_ok]
  decide +kernel
def t166187 : CertTree := (.conflictDup 4 6 7 9)
theorem t166187_ok : checkTreeNode 11 72 12 [1,7,5,0,3,11,9,10,4,2] [] [] t166187 = true := by
  decide +kernel
def t166186 : CertTree := (.conflictDup 2 4 7 10)
theorem t166186_ok : checkTreeNode 11 72 12 [1,7,5,11,3,0,9,10,4,2] [] [] t166186 = true := by
  decide +kernel
def t166185 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t166185_ok : checkTreeNode 11 72 12 [1,7,5,0,3,0,9,10,4,2] [11] [] t166185 = true := by
  decide +kernel
def t166184 : CertTree := (.conflictDup 4 6 7 10)
theorem t166184_ok : checkTreeNode 11 72 12 [1,6,0,0,3,11,5,4,8,2] [] [] t166184 = true := by
  decide +kernel
def t166183 : CertTree := (.conflictDup 3 5 7 10)
theorem t166183_ok : checkTreeNode 11 72 12 [1,6,0,11,3,0,5,4,8,2] [] [] t166183 = true := by
  decide +kernel
def t166182 : CertTree := (.conflictDup 1 3 6 9)
theorem t166182_ok : checkTreeNode 11 72 12 [1,6,11,0,3,0,5,4,8,2] [] [] t166182 = true := by
  decide +kernel
def t166181 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t166181_ok : checkTreeNode 11 72 12 [1,6,0,0,3,0,5,4,8,2] [11] [] t166181 = true := by
  decide +kernel
def t166180 : CertTree := (.advance 8 10 t194961)
theorem t166180_ok : checkTreeNode 11 72 12 [1,6,0,8,3,0,5,4,10,2] [] [] t166180 = true := by
  dsimp only [t166180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194961_ok]
  decide +kernel
def t166179 : CertTree := (.branch false t194958 [(2,t194959),(8,t194960)])
theorem t166179_ok : checkTreeNode 11 72 12 [1,6,0,8,3,10,5,4,0,2] [] [] t166179 = true := by
  dsimp only [t166179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194958_ok,t194959_ok,t194960_ok]
  decide +kernel
def t166178 : CertTree := (.branch false t194955 [(5,t194956),(8,t194957)])
theorem t166178_ok : checkTreeNode 11 72 12 [1,6,10,8,3,0,5,4,0,2] [] [] t166178 = true := by
  dsimp only [t166178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194955_ok,t194956_ok,t194957_ok]
  decide +kernel
def t166177 : CertTree := (.conflictDup 3 5 8 10)
theorem t166177_ok : checkTreeNode 11 72 12 [1,6,8,10,3,0,5,4,11,2] [] [] t166177 = true := by
  decide +kernel
def t166176 : CertTree := (.conflictDup 1 3 4 6)
theorem t166176_ok : checkTreeNode 11 72 12 [1,6,8,10,3,11,5,4,0,2] [] [] t166176 = true := by
  decide +kernel
def t166175 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t166175_ok : checkTreeNode 11 72 12 [1,6,8,10,3,0,5,4,0,2] [11] [] t166175 = true := by
  decide +kernel
def t166174 : CertTree := (.branch false t194952 [(3,t194953),(6,t194954)])
theorem t166174_ok : checkTreeNode 11 72 12 [1,6,10,0,3,5,0,4,9,2] [] [] t166174 = true := by
  dsimp only [t166174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194952_ok,t194953_ok,t194954_ok]
  decide +kernel
def t166173 : CertTree := (.conflictDup 3 6 7 10)
theorem t166173_ok : checkTreeNode 11 72 12 [1,6,0,9,3,5,10,4,11,2] [] [] t166173 = true := by
  decide +kernel
def t166172 : CertTree := (.conflictDup 0 3 4 7)
theorem t166172_ok : checkTreeNode 11 72 12 [1,6,11,9,3,5,10,4,0,2] [] [] t166172 = true := by
  decide +kernel
def t166171 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166171_ok : checkTreeNode 11 72 12 [1,6,0,9,3,5,10,4,0,2] [11] [] t166171 = true := by
  decide +kernel
def t166170 : CertTree := (.conflictDup 3 5 8 10)
theorem t166170_ok : checkTreeNode 11 72 12 [1,6,9,10,3,5,0,4,11,2] [] [] t166170 = true := by
  decide +kernel
def t166169 : CertTree := (.conflictDup 1 3 6 8)
theorem t166169_ok : checkTreeNode 11 72 12 [1,6,9,10,3,5,11,4,0,2] [] [] t166169 = true := by
  decide +kernel
def t166168 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t166168_ok : checkTreeNode 11 72 12 [1,6,9,10,3,5,0,4,0,2] [11] [] t166168 = true := by
  decide +kernel
def t166167 : CertTree := (.branch false t194948 [(1,t194949),(2,t194950),(5,t194951)])
theorem t166167_ok : checkTreeNode 11 72 12 [1,0,0,5,3,0,6,4,7,2] [] [] t166167 = true := by
  dsimp only [t166167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194948_ok,t194949_ok,t194950_ok,t194951_ok]
  decide +kernel
def t166166 : CertTree := (.branch false t194945 [(2,t194946),(5,t194947)])
theorem t166166_ok : checkTreeNode 11 72 12 [1,6,0,5,3,0,10,4,9,2] [] [] t166166 = true := by
  dsimp only [t166166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194945_ok,t194946_ok,t194947_ok]
  decide +kernel
def t166165 : CertTree := (.conflictDup 4 6 7 9)
theorem t166165_ok : checkTreeNode 11 72 12 [1,6,0,5,3,11,9,4,10,2] [] [] t166165 = true := by
  decide +kernel
def t166164 : CertTree := (.conflictDup 2 4 7 10)
theorem t166164_ok : checkTreeNode 11 72 12 [1,6,11,5,3,0,9,4,10,2] [] [] t166164 = true := by
  decide +kernel
def t166163 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t166163_ok : checkTreeNode 11 72 12 [1,6,0,5,3,0,9,4,10,2] [11] [] t166163 = true := by
  decide +kernel
def t166162 : CertTree := (.conflictDup 6 8 8 10)
theorem t166162_ok : checkTreeNode 11 72 12 [1,6,10,5,3,0,9,4,11,2] [] [] t166162 = true := by
  decide +kernel
def t166161 : CertTree := (.conflictDup 1 5 5 8)
theorem t166161_ok : checkTreeNode 11 72 12 [1,6,10,5,3,11,9,4,0,2] [] [] t166161 = true := by
  decide +kernel
def t166160 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t166160_ok : checkTreeNode 11 72 12 [1,6,10,5,3,0,9,4,0,2] [11] [] t166160 = true := by
  decide +kernel
def t166159 : CertTree := (.conflictDup 3 6 7 10)
theorem t166159_ok : checkTreeNode 11 72 12 [1,6,0,5,3,9,10,4,11,2] [] [] t166159 = true := by
  decide +kernel
def t166158 : CertTree := (.conflictDup 0 4 5 8)
theorem t166158_ok : checkTreeNode 11 72 12 [1,6,11,5,3,9,10,4,0,2] [] [] t166158 = true := by
  decide +kernel
def t166157 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166157_ok : checkTreeNode 11 72 12 [1,6,0,5,3,9,10,4,0,2] [11] [] t166157 = true := by
  decide +kernel
def t129683 : CertTree := (.conflictDup 3 5 7 10)
theorem t129683_ok : checkTreeNode 11 72 11 [1,0,5,10,3,9,8,7,4,2] [] [] t129683 = true := by
  decide +kernel
def t129682 : CertTree := (.conflictDup 0 2 7 9)
theorem t129682_ok : checkTreeNode 11 72 11 [1,10,5,0,3,9,8,7,4,2] [] [] t129682 = true := by
  decide +kernel
def t129681 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t129681_ok : checkTreeNode 11 72 11 [1,0,5,0,3,9,8,7,4,2] [10] [] t129681 = true := by
  decide +kernel
def t129680 : CertTree := (.conflictDup 4 6 7 10)
theorem t129680_ok : checkTreeNode 11 72 11 [1,0,5,9,3,10,8,7,4,2] [] [] t129680 = true := by
  decide +kernel
def t129679 : CertTree := (.conflictDup 0 2 7 9)
theorem t129679_ok : checkTreeNode 11 72 11 [1,10,5,9,3,0,8,7,4,2] [] [] t129679 = true := by
  decide +kernel
def t129678 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t129678_ok : checkTreeNode 11 72 11 [1,0,5,9,3,0,8,7,4,2] [10] [] t129678 = true := by
  decide +kernel
def t129677 : CertTree := (.conflictDup 2 4 7 9)
theorem t129677_ok : checkTreeNode 11 72 11 [1,0,5,9,3,8,7,10,4,2] [] [] t129677 = true := by
  decide +kernel
def t129676 : CertTree := (.conflictDup 1 3 5 7)
theorem t129676_ok : checkTreeNode 11 72 11 [1,10,5,9,3,8,7,0,4,2] [] [] t129676 = true := by
  decide +kernel
def t129675 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t129675_ok : checkTreeNode 11 72 11 [1,0,5,9,3,8,7,0,4,2] [10] [] t129675 = true := by
  decide +kernel
def t129674 : CertTree := (.advance 3 5 t166199)
theorem t129674_ok : checkTreeNode 11 72 11 [1,9,5,8,3,0,7,0,4,2] [] [] t129674 = true := by
  dsimp only [t129674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166199_ok]
  decide +kernel
def t129673 : CertTree := (.conflictDup 0 3 7 9)
theorem t129673_ok : checkTreeNode 11 72 11 [1,8,5,0,3,0,7,10,4,2] [] [] t129673 = true := by
  decide +kernel
def t129672 : CertTree := (.conflictDup 1 3 4 6)
theorem t129672_ok : checkTreeNode 11 72 11 [1,8,5,0,3,10,7,0,4,2] [] [] t129672 = true := by
  decide +kernel
def t129671 : CertTree := (.conflictDup 1 3 3 5)
theorem t129671_ok : checkTreeNode 11 72 11 [1,8,5,10,3,0,7,0,4,2] [] [] t129671 = true := by
  decide +kernel
def t129670 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t129670_ok : checkTreeNode 11 72 11 [1,8,5,0,3,0,7,0,4,2] [10] [] t129670 = true := by
  decide +kernel
def t129669 : CertTree := (.branch false t166196 [(1,t166197),(3,t166198)])
theorem t129669_ok : checkTreeNode 11 72 11 [1,0,5,0,3,7,9,8,4,2] [] [] t129669 = true := by
  dsimp only [t129669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166196_ok,t166197_ok,t166198_ok]
  decide +kernel
def t129668 : CertTree := (.branch false t166193 [(1,t166194),(7,t166195)])
theorem t129668_ok : checkTreeNode 11 72 11 [1,0,5,9,3,7,8,0,4,2] [] [] t129668 = true := by
  dsimp only [t129668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166193_ok,t166194_ok,t166195_ok]
  decide +kernel
def t129667 : CertTree := (.branch false t166189 [(3,t166190),(6,t166191),(7,t166192)])
theorem t129667_ok : checkTreeNode 11 72 11 [1,8,5,0,3,7,0,0,4,2] [] [] t129667 = true := by
  dsimp only [t129667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166189_ok,t166190_ok,t166191_ok,t166192_ok]
  decide +kernel
def t129666 : CertTree := (.advance 4 6 t166188)
theorem t129666_ok : checkTreeNode 11 72 11 [1,0,5,7,3,8,9,0,4,2] [] [] t129666 = true := by
  dsimp only [t129666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166188_ok]
  decide +kernel
def t129665 : CertTree := (.branch false t166185 [(3,t166186),(5,t166187)])
theorem t129665_ok : checkTreeNode 11 72 11 [1,7,5,0,3,0,9,10,4,2] [] [] t129665 = true := by
  dsimp only [t129665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166185_ok,t166186_ok,t166187_ok]
  decide +kernel
def t129664 : CertTree := (.conflictDup 0 3 4 6)
theorem t129664_ok : checkTreeNode 11 72 11 [1,7,5,0,3,10,9,0,4,2] [] [] t129664 = true := by
  decide +kernel
def t129663 : CertTree := (.conflictDup 0 3 3 5)
theorem t129663_ok : checkTreeNode 11 72 11 [1,7,5,10,3,0,9,0,4,2] [] [] t129663 = true := by
  decide +kernel
def t129662 : CertTree := (.dual 2 [(1,p 0x4a103463142908)] [])
theorem t129662_ok : checkTreeNode 11 72 11 [1,7,5,0,3,0,9,0,4,2] [10] [] t129662 = true := by
  decide +kernel
def t129661 : CertTree := (.dual 5000 [(156,p 0xd18830e1882),(625,p 0xd14830e1882),(469,p 0x14840e1882)] [])
theorem t129661_ok : checkTreeNode 11 72 11 [1,0,6,0,3,10,8,4,5,2] [] [] t129661 = true := by
  decide +kernel
def t129660 : CertTree := (.conflictDup 2 5 6 10)
theorem t129660_ok : checkTreeNode 11 72 11 [1,0,6,10,3,0,8,4,5,2] [] [] t129660 = true := by
  decide +kernel
def t129659 : CertTree := (.conflictDup 0 2 7 10)
theorem t129659_ok : checkTreeNode 11 72 11 [1,10,6,0,3,0,8,4,5,2] [] [] t129659 = true := by
  decide +kernel
def t129658 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t129658_ok : checkTreeNode 11 72 11 [1,0,6,0,3,0,8,4,5,2] [10] [] t129658 = true := by
  decide +kernel
def t129657 : CertTree := (.conflictDup 0 3 7 9)
theorem t129657_ok : checkTreeNode 11 72 11 [1,7,6,0,3,0,5,4,10,2] [] [] t129657 = true := by
  decide +kernel
def t129656 : CertTree := (.conflictDup 1 3 4 6)
theorem t129656_ok : checkTreeNode 11 72 11 [1,7,6,0,3,10,5,4,0,2] [] [] t129656 = true := by
  decide +kernel
def t129655 : CertTree := (.conflictDup 1 3 3 5)
theorem t129655_ok : checkTreeNode 11 72 11 [1,7,6,10,3,0,5,4,0,2] [] [] t129655 = true := by
  decide +kernel
def t129654 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t129654_ok : checkTreeNode 11 72 11 [1,7,6,0,3,0,5,4,0,2] [10] [] t129654 = true := by
  decide +kernel
def t129653 : CertTree := (.branch false t166181 [(2,t166182),(3,t166183),(5,t166184)])
theorem t129653_ok : checkTreeNode 11 72 11 [1,6,0,0,3,0,5,4,8,2] [] [] t129653 = true := by
  dsimp only [t129653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166181_ok,t166182_ok,t166183_ok,t166184_ok]
  decide +kernel
def t129652 : CertTree := (.conflictDup 4 7 7 10)
theorem t129652_ok : checkTreeNode 11 72 11 [1,6,0,0,3,8,5,4,10,2] [] [] t129652 = true := by
  decide +kernel
def t129651 : CertTree := (.conflictDup 3 5 5 7)
theorem t129651_ok : checkTreeNode 11 72 11 [1,6,0,10,3,8,5,4,0,2] [] [] t129651 = true := by
  decide +kernel
def t129650 : CertTree := (.conflictDup 0 3 5 8)
theorem t129650_ok : checkTreeNode 11 72 11 [1,6,10,0,3,8,5,4,0,2] [] [] t129650 = true := by
  decide +kernel
def t129649 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129649_ok : checkTreeNode 11 72 11 [1,6,0,0,3,8,5,4,0,2] [10] [] t129649 = true := by
  decide +kernel
def t129648 : CertTree := (.advance 3 5 t166180)
theorem t129648_ok : checkTreeNode 11 72 11 [1,6,0,8,3,0,5,4,10,2] [] [] t129648 = true := by
  dsimp only [t129648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166180_ok]
  decide +kernel
def t129647 : CertTree := (.advance 3 5 t166179)
theorem t129647_ok : checkTreeNode 11 72 11 [1,6,0,8,3,10,5,4,0,2] [] [] t129647 = true := by
  dsimp only [t129647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166179_ok]
  decide +kernel
def t129646 : CertTree := (.advance 3 5 t166178)
theorem t129646_ok : checkTreeNode 11 72 11 [1,6,10,8,3,0,5,4,0,2] [] [] t129646 = true := by
  dsimp only [t129646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166178_ok]
  decide +kernel
def t129645 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t129645_ok : checkTreeNode 11 72 11 [1,6,0,8,3,0,5,4,0,2] [10] [] t129645 = true := by
  decide +kernel
def t129644 : CertTree := (.conflictDup 1 3 7 9)
theorem t129644_ok : checkTreeNode 11 72 11 [1,6,8,0,3,0,5,4,10,2] [] [] t129644 = true := by
  decide +kernel
def t129643 : CertTree := (.conflictDup 0 3 5 7)
theorem t129643_ok : checkTreeNode 11 72 11 [1,6,8,0,3,10,5,4,0,2] [] [] t129643 = true := by
  decide +kernel
def t129642 : CertTree := (.branch false t166175 [(5,t166176),(8,t166177)])
theorem t129642_ok : checkTreeNode 11 72 11 [1,6,8,10,3,0,5,4,0,2] [] [] t129642 = true := by
  dsimp only [t129642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166175_ok,t166176_ok,t166177_ok]
  decide +kernel
def t129641 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t129641_ok : checkTreeNode 11 72 11 [1,6,8,0,3,0,5,4,0,2] [10] [] t129641 = true := by
  decide +kernel
def t129640 : CertTree := (.conflictDup 2 5 7 10)
theorem t129640_ok : checkTreeNode 11 72 11 [1,0,7,6,3,5,0,4,10,2] [] [] t129640 = true := by
  decide +kernel
def t129639 : CertTree := (.conflictDup 3 6 6 8)
theorem t129639_ok : checkTreeNode 11 72 11 [1,0,7,6,3,5,10,4,0,2] [] [] t129639 = true := by
  decide +kernel
def t129638 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t129638_ok : checkTreeNode 11 72 11 [1,10,7,6,3,5,0,4,0,2] [] [] t129638 = true := by
  decide +kernel
def t129637 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t129637_ok : checkTreeNode 11 72 11 [1,0,7,6,3,5,0,4,0,2] [10] [] t129637 = true := by
  decide +kernel
def t129636 : CertTree := (.dual 5000 [(156,p 0xd18830e1882),(625,p 0xd14830e1882),(469,p 0x14840e1882)] [])
theorem t129636_ok : checkTreeNode 11 72 11 [1,0,6,0,3,5,10,4,7,2] [] [] t129636 = true := by
  decide +kernel
def t129635 : CertTree := (.conflictDup 3 5 7 10)
theorem t129635_ok : checkTreeNode 11 72 11 [1,0,6,10,3,5,0,4,7,2] [] [] t129635 = true := by
  decide +kernel
def t129634 : CertTree := (.conflictDup 0 2 7 9)
theorem t129634_ok : checkTreeNode 11 72 11 [1,10,6,0,3,5,0,4,7,2] [] [] t129634 = true := by
  decide +kernel
def t129633 : CertTree := (.dual 5000 [(156,p 0x1528e610728d18830e1882),(625,p 0x111ce60e728d14830e1882),(469,p 0x1e39cc14840e1882)] [])
theorem t129633_ok : checkTreeNode 11 72 11 [1,0,6,0,3,5,0,4,7,2] [10] [] t129633 = true := by
  decide +kernel
def t129632 : CertTree := (.conflictDup 5 7 7 10)
theorem t129632_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,10,4,9,2] [] [] t129632 = true := by
  decide +kernel
def t129631 : CertTree := (.conflictDup 3 5 7 9)
theorem t129631_ok : checkTreeNode 11 72 11 [1,6,0,10,3,5,0,4,9,2] [] [] t129631 = true := by
  decide +kernel
def t129630 : CertTree := (.advance 8 10 t166174)
theorem t129630_ok : checkTreeNode 11 72 11 [1,6,10,0,3,5,0,4,9,2] [] [] t129630 = true := by
  dsimp only [t129630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166174_ok]
  decide +kernel
def t129629 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t129629_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,0,4,9,2] [10] [] t129629 = true := by
  decide +kernel
def t129628 : CertTree := (.conflictDup 5 7 7 9)
theorem t129628_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,9,4,10,2] [] [] t129628 = true := by
  decide +kernel
def t129627 : CertTree := (.conflictDup 3 5 6 8)
theorem t129627_ok : checkTreeNode 11 72 11 [1,6,0,10,3,5,9,4,0,2] [] [] t129627 = true := by
  decide +kernel
def t129626 : CertTree := (.conflictDup 0 3 4 7)
theorem t129626_ok : checkTreeNode 11 72 11 [1,6,10,0,3,5,9,4,0,2] [] [] t129626 = true := by
  decide +kernel
def t129625 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129625_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,9,4,0,2] [10] [] t129625 = true := by
  decide +kernel
def t129624 : CertTree := (.conflictDup 3 5 8 10)
theorem t129624_ok : checkTreeNode 11 72 11 [1,6,0,9,3,5,0,4,10,2] [] [] t129624 = true := by
  decide +kernel
def t129623 : CertTree := (.branch false t166171 [(2,t166172),(8,t166173)])
theorem t129623_ok : checkTreeNode 11 72 11 [1,6,0,9,3,5,10,4,0,2] [] [] t129623 = true := by
  dsimp only [t129623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166171_ok,t166172_ok,t166173_ok]
  decide +kernel
def t129622 : CertTree := (.conflictDup 0 3 3 6)
theorem t129622_ok : checkTreeNode 11 72 11 [1,6,10,9,3,5,0,4,0,2] [] [] t129622 = true := by
  decide +kernel
def t129621 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t129621_ok : checkTreeNode 11 72 11 [1,6,0,9,3,5,0,4,0,2] [10] [] t129621 = true := by
  decide +kernel
def t129620 : CertTree := (.conflictDup 0 3 7 10)
theorem t129620_ok : checkTreeNode 11 72 11 [1,6,9,0,3,5,0,4,10,2] [] [] t129620 = true := by
  decide +kernel
def t129619 : CertTree := (.conflictDup 1 3 5 7)
theorem t129619_ok : checkTreeNode 11 72 11 [1,6,9,0,3,5,10,4,0,2] [] [] t129619 = true := by
  decide +kernel
def t129618 : CertTree := (.branch false t166168 [(6,t166169),(8,t166170)])
theorem t129618_ok : checkTreeNode 11 72 11 [1,6,9,10,3,5,0,4,0,2] [] [] t129618 = true := by
  dsimp only [t129618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166168_ok,t166169_ok,t166170_ok]
  decide +kernel
def t129617 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t129617_ok : checkTreeNode 11 72 11 [1,6,9,0,3,5,0,4,0,2] [10] [] t129617 = true := by
  decide +kernel
def t129616 : CertTree := (.advance 7 9 t166167)
theorem t129616_ok : checkTreeNode 11 72 11 [1,0,0,5,3,0,6,4,7,2] [] [] t129616 = true := by
  dsimp only [t129616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166167_ok]
  decide +kernel
def t129615 : CertTree := (.conflictDup 2 4 8 10)
theorem t129615_ok : checkTreeNode 11 72 11 [1,0,7,5,3,6,0,4,10,2] [] [] t129615 = true := by
  decide +kernel
def t129614 : CertTree := (.conflictDup 3 6 6 8)
theorem t129614_ok : checkTreeNode 11 72 11 [1,0,7,5,3,6,10,4,0,2] [] [] t129614 = true := by
  decide +kernel
def t129613 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t129613_ok : checkTreeNode 11 72 11 [1,10,7,5,3,6,0,4,0,2] [] [] t129613 = true := by
  decide +kernel
def t129612 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t129612_ok : checkTreeNode 11 72 11 [1,0,7,5,3,6,0,4,0,2] [10] [] t129612 = true := by
  decide +kernel
def t129611 : CertTree := (.advance 8 10 t166166)
theorem t129611_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,10,4,9,2] [] [] t129611 = true := by
  dsimp only [t129611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166166_ok]
  decide +kernel
def t129610 : CertTree := (.conflictDup 4 6 7 9)
theorem t129610_ok : checkTreeNode 11 72 11 [1,6,0,5,3,10,0,4,9,2] [] [] t129610 = true := by
  decide +kernel
def t129609 : CertTree := (.conflictDup 2 4 7 10)
theorem t129609_ok : checkTreeNode 11 72 11 [1,6,10,5,3,0,0,4,9,2] [] [] t129609 = true := by
  decide +kernel
def t129608 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t129608_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,0,4,9,2] [10] [] t129608 = true := by
  decide +kernel
def t129607 : CertTree := (.branch false t166163 [(2,t166164),(5,t166165)])
theorem t129607_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,9,4,10,2] [] [] t129607 = true := by
  dsimp only [t129607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166163_ok,t166164_ok,t166165_ok]
  decide +kernel
def t129606 : CertTree := (.conflictDup 4 6 6 8)
theorem t129606_ok : checkTreeNode 11 72 11 [1,6,0,5,3,10,9,4,0,2] [] [] t129606 = true := by
  decide +kernel
def t129605 : CertTree := (.branch false t166160 [(5,t166161),(8,t166162)])
theorem t129605_ok : checkTreeNode 11 72 11 [1,6,10,5,3,0,9,4,0,2] [] [] t129605 = true := by
  dsimp only [t129605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166160_ok,t166161_ok,t166162_ok]
  decide +kernel
def t129604 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t129604_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,9,4,0,2] [10] [] t129604 = true := by
  decide +kernel
def t129603 : CertTree := (.conflictDup 4 6 8 10)
theorem t129603_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,0,4,10,2] [] [] t129603 = true := by
  decide +kernel
def t129602 : CertTree := (.branch false t166157 [(2,t166158),(8,t166159)])
theorem t129602_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,10,4,0,2] [] [] t129602 = true := by
  dsimp only [t129602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166157_ok,t166158_ok,t166159_ok]
  decide +kernel
def t129601 : CertTree := (.conflictDup 0 3 3 6)
theorem t129601_ok : checkTreeNode 11 72 11 [1,6,10,5,3,9,0,4,0,2] [] [] t129601 = true := by
  decide +kernel
def t129600 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t129600_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,0,4,0,2] [10] [] t129600 = true := by
  decide +kernel
def t90112 : CertTree := (.branch false t129681 [(1,t129682),(3,t129683)])
theorem t90112_ok : checkTreeNode 11 72 10 [1,0,5,0,3,9,8,7,4,2] [] [] t90112 = true := by
  dsimp only [t90112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129681_ok,t129682_ok,t129683_ok]
  decide +kernel
def t90111 : CertTree := (.branch false t129678 [(1,t129679),(5,t129680)])
theorem t90111_ok : checkTreeNode 11 72 10 [1,0,5,9,3,0,8,7,4,2] [] [] t90111 = true := by
  dsimp only [t90111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129678_ok,t129679_ok,t129680_ok]
  decide +kernel
def t90110 : CertTree := (.conflictDup 0 3 6 8)
theorem t90110_ok : checkTreeNode 11 72 10 [1,9,5,0,3,0,8,7,4,2] [] [] t90110 = true := by
  decide +kernel
def t90109 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t90109_ok : checkTreeNode 11 72 10 [1,0,5,0,3,0,8,7,4,2] [9] [] t90109 = true := by
  decide +kernel
def t90108 : CertTree := (.conflictDup 4 6 7 9)
theorem t90108_ok : checkTreeNode 11 72 10 [1,0,5,0,3,9,7,8,4,2] [] [] t90108 = true := by
  decide +kernel
def t90107 : CertTree := (.conflictDup 2 4 7 10)
theorem t90107_ok : checkTreeNode 11 72 10 [1,0,5,9,3,0,7,8,4,2] [] [] t90107 = true := by
  decide +kernel
def t90106 : CertTree := (.conflictDup 1 3 7 10)
theorem t90106_ok : checkTreeNode 11 72 10 [1,9,5,0,3,0,7,8,4,2] [] [] t90106 = true := by
  decide +kernel
def t90105 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0x68c628b14830e1882)] [])
theorem t90105_ok : checkTreeNode 11 72 10 [1,0,5,0,3,0,7,8,4,2] [9] [] t90105 = true := by
  decide +kernel
def t90104 : CertTree := (.conflictDup 5 7 7 10)
theorem t90104_ok : checkTreeNode 11 72 10 [1,0,5,0,3,8,7,9,4,2] [] [] t90104 = true := by
  decide +kernel
def t90103 : CertTree := (.branch false t129675 [(1,t129676),(7,t129677)])
theorem t90103_ok : checkTreeNode 11 72 10 [1,0,5,9,3,8,7,0,4,2] [] [] t90103 = true := by
  dsimp only [t90103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129675_ok,t129676_ok,t129677_ok]
  decide +kernel
def t90102 : CertTree := (.conflictDup 0 3 5 7)
theorem t90102_ok : checkTreeNode 11 72 10 [1,9,5,0,3,8,7,0,4,2] [] [] t90102 = true := by
  decide +kernel
def t90101 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t90101_ok : checkTreeNode 11 72 10 [1,0,5,0,3,8,7,0,4,2] [9] [] t90101 = true := by
  decide +kernel
def t90100 : CertTree := (.conflictDup 2 4 7 9)
theorem t90100_ok : checkTreeNode 11 72 10 [1,0,5,8,3,0,7,9,4,2] [] [] t90100 = true := by
  decide +kernel
def t90099 : CertTree := (.conflictDup 2 5 5 7)
theorem t90099_ok : checkTreeNode 11 72 10 [1,0,5,8,3,9,7,0,4,2] [] [] t90099 = true := by
  decide +kernel
def t90098 : CertTree := (.advance 0 2 t129674)
theorem t90098_ok : checkTreeNode 11 72 10 [1,9,5,8,3,0,7,0,4,2] [] [] t90098 = true := by
  dsimp only [t90098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129674_ok]
  decide +kernel
def t90097 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t90097_ok : checkTreeNode 11 72 10 [1,0,5,8,3,0,7,0,4,2] [9] [] t90097 = true := by
  decide +kernel
def t90096 : CertTree := (.branch false t129670 [(3,t129671),(5,t129672),(7,t129673)])
theorem t90096_ok : checkTreeNode 11 72 10 [1,8,5,0,3,0,7,0,4,2] [] [] t90096 = true := by
  dsimp only [t90096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129670_ok,t129671_ok,t129672_ok,t129673_ok]
  decide +kernel
def t90095 : CertTree := (.advance 4 6 t129669)
theorem t90095_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,9,8,4,2] [] [] t90095 = true := by
  dsimp only [t90095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129669_ok]
  decide +kernel
def t90094 : CertTree := (.conflictDup 2 4 7 10)
theorem t90094_ok : checkTreeNode 11 72 10 [1,0,5,9,3,7,0,8,4,2] [] [] t90094 = true := by
  decide +kernel
def t90093 : CertTree := (.conflictDup 1 3 7 10)
theorem t90093_ok : checkTreeNode 11 72 10 [1,9,5,0,3,7,0,8,4,2] [] [] t90093 = true := by
  decide +kernel
def t90092 : CertTree := (.dual 16 [(1,p 0x1520e60e728b14830e1882),(3,p 0x88e730b14830e1882)] [])
theorem t90092_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,0,8,4,2] [9] [] t90092 = true := by
  decide +kernel
def t90091 : CertTree := (.conflictDup 5 7 7 10)
theorem t90091_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,8,9,4,2] [] [] t90091 = true := by
  decide +kernel
def t90090 : CertTree := (.advance 4 6 t129668)
theorem t90090_ok : checkTreeNode 11 72 10 [1,0,5,9,3,7,8,0,4,2] [] [] t90090 = true := by
  dsimp only [t90090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129668_ok]
  decide +kernel
def t90089 : CertTree := (.conflictDup 0 3 5 7)
theorem t90089_ok : checkTreeNode 11 72 10 [1,9,5,0,3,7,8,0,4,2] [] [] t90089 = true := by
  decide +kernel
def t90088 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t90088_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,8,0,4,2] [9] [] t90088 = true := by
  decide +kernel
def t90087 : CertTree := (.conflictDup 2 4 7 9)
theorem t90087_ok : checkTreeNode 11 72 10 [1,0,5,8,3,7,0,9,4,2] [] [] t90087 = true := by
  decide +kernel
def t90086 : CertTree := (.conflictDup 2 5 5 7)
theorem t90086_ok : checkTreeNode 11 72 10 [1,0,5,8,3,7,9,0,4,2] [] [] t90086 = true := by
  decide +kernel
def t90085 : CertTree := (.conflictDup 0 2 4 6)
theorem t90085_ok : checkTreeNode 11 72 10 [1,9,5,8,3,7,0,0,4,2] [] [] t90085 = true := by
  decide +kernel
def t90084 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t90084_ok : checkTreeNode 11 72 10 [1,0,5,8,3,7,0,0,4,2] [9] [] t90084 = true := by
  decide +kernel
def t90083 : CertTree := (.advance 4 6 t129667)
theorem t90083_ok : checkTreeNode 11 72 10 [1,8,5,0,3,7,0,0,4,2] [] [] t90083 = true := by
  dsimp only [t90083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129667_ok]
  decide +kernel
def t90082 : CertTree := (.conflictDup 2 5 7 10)
theorem t90082_ok : checkTreeNode 11 72 10 [1,0,5,7,3,0,8,9,4,2] [] [] t90082 = true := by
  decide +kernel
def t90081 : CertTree := (.conflictDup 2 4 4 6)
theorem t90081_ok : checkTreeNode 11 72 10 [1,0,5,7,3,9,8,0,4,2] [] [] t90081 = true := by
  decide +kernel
def t90080 : CertTree := (.conflictDup 0 2 3 5)
theorem t90080_ok : checkTreeNode 11 72 10 [1,9,5,7,3,0,8,0,4,2] [] [] t90080 = true := by
  decide +kernel
def t90079 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t90079_ok : checkTreeNode 11 72 10 [1,0,5,7,3,0,8,0,4,2] [9] [] t90079 = true := by
  decide +kernel
def t90078 : CertTree := (.conflictDup 2 5 7 10)
theorem t90078_ok : checkTreeNode 11 72 10 [1,0,5,7,3,8,0,9,4,2] [] [] t90078 = true := by
  decide +kernel
def t90077 : CertTree := (.advance 3 5 t129666)
theorem t90077_ok : checkTreeNode 11 72 10 [1,0,5,7,3,8,9,0,4,2] [] [] t90077 = true := by
  dsimp only [t90077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129666_ok]
  decide +kernel
def t90076 : CertTree := (.conflictDup 0 2 3 5)
theorem t90076_ok : checkTreeNode 11 72 10 [1,9,5,7,3,8,0,0,4,2] [] [] t90076 = true := by
  decide +kernel
def t90075 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t90075_ok : checkTreeNode 11 72 10 [1,0,5,7,3,8,0,0,4,2] [9] [] t90075 = true := by
  decide +kernel
def t90074 : CertTree := (.conflictDup 0 3 7 9)
theorem t90074_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,0,9,4,2] [] [] t90074 = true := by
  decide +kernel
def t90073 : CertTree := (.branch false t129662 [(3,t129663),(5,t129664),(7,t129665)])
theorem t90073_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,9,0,4,2] [] [] t90073 = true := by
  dsimp only [t90073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129662_ok,t129663_ok,t129664_ok,t129665_ok]
  decide +kernel
def t90072 : CertTree := (.conflictDup 1 3 4 6)
theorem t90072_ok : checkTreeNode 11 72 10 [1,7,5,0,3,9,0,0,4,2] [] [] t90072 = true := by
  decide +kernel
def t90071 : CertTree := (.conflictDup 1 3 3 5)
theorem t90071_ok : checkTreeNode 11 72 10 [1,7,5,9,3,0,0,0,4,2] [] [] t90071 = true := by
  decide +kernel
def t90070 : CertTree := (.dual 10000 [(1667,p 0x153cf18c5162106),(1666,p 0x54f3463142908),(1667,p 0x3c63182108)] [])
theorem t90070_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,0,0,4,2] [9] [] t90070 = true := by
  decide +kernel
def t90069 : CertTree := (.branch false t129658 [(1,t129659),(3,t129660),(5,t129661)])
theorem t90069_ok : checkTreeNode 11 72 10 [1,0,6,0,3,0,8,4,5,2] [] [] t90069 = true := by
  dsimp only [t90069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129658_ok,t129659_ok,t129660_ok,t129661_ok]
  decide +kernel
def t90068 : CertTree := (.branch false t129654 [(3,t129655),(5,t129656),(8,t129657)])
theorem t90068_ok : checkTreeNode 11 72 10 [1,7,6,0,3,0,5,4,0,2] [] [] t90068 = true := by
  dsimp only [t90068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129654_ok,t129655_ok,t129656_ok,t129657_ok]
  decide +kernel
def t90067 : CertTree := (.advance 8 10 t129653)
theorem t90067_ok : checkTreeNode 11 72 10 [1,6,0,0,3,0,5,4,8,2] [] [] t90067 = true := by
  dsimp only [t90067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129653_ok]
  decide +kernel
def t90066 : CertTree := (.branch false t129649 [(2,t129650),(3,t129651),(8,t129652)])
theorem t90066_ok : checkTreeNode 11 72 10 [1,6,0,0,3,8,5,4,0,2] [] [] t90066 = true := by
  dsimp only [t90066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129649_ok,t129650_ok,t129651_ok,t129652_ok]
  decide +kernel
def t90065 : CertTree := (.branch false t129645 [(2,t129646),(5,t129647),(8,t129648)])
theorem t90065_ok : checkTreeNode 11 72 10 [1,6,0,8,3,0,5,4,0,2] [] [] t90065 = true := by
  dsimp only [t90065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129645_ok,t129646_ok,t129647_ok,t129648_ok]
  decide +kernel
def t90064 : CertTree := (.branch false t129641 [(3,t129642),(5,t129643),(8,t129644)])
theorem t90064_ok : checkTreeNode 11 72 10 [1,6,8,0,3,0,5,4,0,2] [] [] t90064 = true := by
  dsimp only [t90064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129641_ok,t129642_ok,t129643_ok,t129644_ok]
  decide +kernel
def t90063 : CertTree := (.branch false t129637 [(1,t129638),(6,t129639),(8,t129640)])
theorem t90063_ok : checkTreeNode 11 72 10 [1,0,7,6,3,5,0,4,0,2] [] [] t90063 = true := by
  dsimp only [t90063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129637_ok,t129638_ok,t129639_ok,t129640_ok]
  decide +kernel
def t90062 : CertTree := (.branch false t129633 [(1,t129634),(3,t129635),(6,t129636)])
theorem t90062_ok : checkTreeNode 11 72 10 [1,0,6,0,3,5,0,4,7,2] [] [] t90062 = true := by
  dsimp only [t90062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129633_ok,t129634_ok,t129635_ok,t129636_ok]
  decide +kernel
def t90061 : CertTree := (.conflictDup 3 6 7 10)
theorem t90061_ok : checkTreeNode 11 72 10 [1,0,6,7,3,5,0,4,9,2] [] [] t90061 = true := by
  decide +kernel
def t90060 : CertTree := (.conflictDup 2 4 6 8)
theorem t90060_ok : checkTreeNode 11 72 10 [1,0,6,7,3,5,9,4,0,2] [] [] t90060 = true := by
  decide +kernel
def t90059 : CertTree := (.conflictDup 1 3 3 6)
theorem t90059_ok : checkTreeNode 11 72 10 [1,9,6,7,3,5,0,4,0,2] [] [] t90059 = true := by
  decide +kernel
def t90058 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t90058_ok : checkTreeNode 11 72 10 [1,0,6,7,3,5,0,4,0,2] [9] [] t90058 = true := by
  decide +kernel
def t90057 : CertTree := (.branch false t129629 [(2,t129630),(3,t129631),(6,t129632)])
theorem t90057_ok : checkTreeNode 11 72 10 [1,6,0,0,3,5,0,4,9,2] [] [] t90057 = true := by
  dsimp only [t90057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129629_ok,t129630_ok,t129631_ok,t129632_ok]
  decide +kernel
def t90056 : CertTree := (.branch false t129625 [(2,t129626),(3,t129627),(8,t129628)])
theorem t90056_ok : checkTreeNode 11 72 10 [1,6,0,0,3,5,9,4,0,2] [] [] t90056 = true := by
  dsimp only [t90056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129625_ok,t129626_ok,t129627_ok,t129628_ok]
  decide +kernel
def t90055 : CertTree := (.branch false t129621 [(2,t129622),(6,t129623),(8,t129624)])
theorem t90055_ok : checkTreeNode 11 72 10 [1,6,0,9,3,5,0,4,0,2] [] [] t90055 = true := by
  dsimp only [t90055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129621_ok,t129622_ok,t129623_ok,t129624_ok]
  decide +kernel
def t90054 : CertTree := (.branch false t129617 [(3,t129618),(6,t129619),(8,t129620)])
theorem t90054_ok : checkTreeNode 11 72 10 [1,6,9,0,3,5,0,4,0,2] [] [] t90054 = true := by
  dsimp only [t90054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129617_ok,t129618_ok,t129619_ok,t129620_ok]
  decide +kernel
def t90053 : CertTree := (.dual 5 [(1,p 0xa94941120e60e728d2c318818c2)] [])
theorem t90053_ok : checkTreeNode 11 72 10 [1,6,0,0,3,5,0,4,0,2] [9] [] t90053 = true := by
  decide +kernel
def t90052 : CertTree := (.advance 6 8 t129616)
theorem t90052_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,6,4,7,2] [] [] t90052 = true := by
  dsimp only [t90052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129616_ok]
  decide +kernel
def t90051 : CertTree := (.conflictDup 2 5 7 10)
theorem t90051_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,6,4,9,2] [] [] t90051 = true := by
  decide +kernel
def t90050 : CertTree := (.conflictDup 2 5 5 7)
theorem t90050_ok : checkTreeNode 11 72 10 [1,0,7,5,3,9,6,4,0,2] [] [] t90050 = true := by
  decide +kernel
def t90049 : CertTree := (.conflictDup 0 2 6 8)
theorem t90049_ok : checkTreeNode 11 72 10 [1,9,7,5,3,0,6,4,0,2] [] [] t90049 = true := by
  decide +kernel
def t90048 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t90048_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,6,4,0,2] [9] [] t90048 = true := by
  decide +kernel
def t90047 : CertTree := (.branch false t129612 [(1,t129613),(6,t129614),(8,t129615)])
theorem t90047_ok : checkTreeNode 11 72 10 [1,0,7,5,3,6,0,4,0,2] [] [] t90047 = true := by
  dsimp only [t90047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129612_ok,t129613_ok,t129614_ok,t129615_ok]
  decide +kernel
def t90046 : CertTree := (.branch false t129608 [(2,t129609),(5,t129610),(6,t129611)])
theorem t90046_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,0,4,9,2] [] [] t90046 = true := by
  dsimp only [t90046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129608_ok,t129609_ok,t129610_ok,t129611_ok]
  decide +kernel
def t90045 : CertTree := (.branch false t129604 [(2,t129605),(5,t129606),(8,t129607)])
theorem t90045_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,9,4,0,2] [] [] t90045 = true := by
  dsimp only [t90045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129604_ok,t129605_ok,t129606_ok,t129607_ok]
  decide +kernel
def t90044 : CertTree := (.branch false t129600 [(2,t129601),(6,t129602),(8,t129603)])
theorem t90044_ok : checkTreeNode 11 72 10 [1,6,0,5,3,9,0,4,0,2] [] [] t90044 = true := by
  dsimp only [t90044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129600_ok,t129601_ok,t129602_ok,t129603_ok]
  decide +kernel
def t90043 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t90043_ok : checkTreeNode 11 72 10 [1,6,9,5,3,0,0,4,0,2] [] [] t90043 = true := by
  decide +kernel
def t90042 : CertTree := (.dual 10 [(1,p 0xa949415448314398834518828c2),(1,p 0x29291e318c)] [])
theorem t90042_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,0,4,0,2] [9] [] t90042 = true := by
  decide +kernel
def t54290 : CertTree := (.branch false t90109 [(1,t90110),(3,t90111),(5,t90112)])
theorem t54290_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,8,7,4,2] [] [] t54290 = true := by
  dsimp only [t54290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90109_ok,t90110_ok,t90111_ok,t90112_ok]
  decide +kernel
def t54289 : CertTree := (.conflictDup 4 6 7 9)
theorem t54289_ok : checkTreeNode 11 72 9 [1,0,5,0,3,8,0,7,4,2] [] [] t54289 = true := by
  decide +kernel
def t54288 : CertTree := (.conflictDup 2 4 7 10)
theorem t54288_ok : checkTreeNode 11 72 9 [1,0,5,8,3,0,0,7,4,2] [] [] t54288 = true := by
  decide +kernel
def t54287 : CertTree := (.conflictDup 1 3 7 10)
theorem t54287_ok : checkTreeNode 11 72 9 [1,8,5,0,3,0,0,7,4,2] [] [] t54287 = true := by
  decide +kernel
def t54286 : CertTree := (.dual 20 [(2,p 0x2a78e628d14830e1882),(2,p 0x2278c628b14830e1882),(1,p 0x79e318a14840e1882)] [])
theorem t54286_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,0,7,4,2] [8] [] t54286 = true := by
  decide +kernel
def t54285 : CertTree := (.branch false t90105 [(1,t90106),(3,t90107),(5,t90108)])
theorem t54285_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,7,8,4,2] [] [] t54285 = true := by
  dsimp only [t54285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90105_ok,t90106_ok,t90107_ok,t90108_ok]
  decide +kernel
def t54284 : CertTree := (.branch false t90101 [(1,t90102),(3,t90103),(7,t90104)])
theorem t54284_ok : checkTreeNode 11 72 9 [1,0,5,0,3,8,7,0,4,2] [] [] t54284 = true := by
  dsimp only [t54284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90101_ok,t90102_ok,t90103_ok,t90104_ok]
  decide +kernel
def t54283 : CertTree := (.branch false t90097 [(1,t90098),(5,t90099),(7,t90100)])
theorem t54283_ok : checkTreeNode 11 72 9 [1,0,5,8,3,0,7,0,4,2] [] [] t54283 = true := by
  dsimp only [t54283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90097_ok,t90098_ok,t90099_ok,t90100_ok]
  decide +kernel
def t54282 : CertTree := (.advance 0 2 t90096)
theorem t54282_ok : checkTreeNode 11 72 9 [1,8,5,0,3,0,7,0,4,2] [] [] t54282 = true := by
  dsimp only [t54282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90096_ok]
  decide +kernel
def t54281 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t54281_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,7,0,4,2] [8] [] t54281 = true := by
  decide +kernel
def t54280 : CertTree := (.branch false t90092 [(1,t90093),(3,t90094),(6,t90095)])
theorem t54280_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,0,8,4,2] [] [] t54280 = true := by
  dsimp only [t54280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90092_ok,t90093_ok,t90094_ok,t90095_ok]
  decide +kernel
def t54279 : CertTree := (.branch false t90088 [(1,t90089),(3,t90090),(7,t90091)])
theorem t54279_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,8,0,4,2] [] [] t54279 = true := by
  dsimp only [t54279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90088_ok,t90089_ok,t90090_ok,t90091_ok]
  decide +kernel
def t54278 : CertTree := (.branch false t90084 [(1,t90085),(6,t90086),(7,t90087)])
theorem t54278_ok : checkTreeNode 11 72 9 [1,0,5,8,3,7,0,0,4,2] [] [] t54278 = true := by
  dsimp only [t54278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90084_ok,t90085_ok,t90086_ok,t90087_ok]
  decide +kernel
def t54277 : CertTree := (.advance 0 2 t90083)
theorem t54277_ok : checkTreeNode 11 72 9 [1,8,5,0,3,7,0,0,4,2] [] [] t54277 = true := by
  dsimp only [t54277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90083_ok]
  decide +kernel
def t54276 : CertTree := (.dual 8 [(1,p 0x5531ce60e728b14830e1882),(1,p 0x54f1ce60e728b14830e1882)] [])
theorem t54276_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,0,0,4,2] [8] [] t54276 = true := by
  decide +kernel
def t54275 : CertTree := (.conflictDup 2 4 7 9)
theorem t54275_ok : checkTreeNode 11 72 9 [1,0,5,7,3,0,0,8,4,2] [] [] t54275 = true := by
  decide +kernel
def t54274 : CertTree := (.branch false t90079 [(1,t90080),(5,t90081),(7,t90082)])
theorem t54274_ok : checkTreeNode 11 72 9 [1,0,5,7,3,0,8,0,4,2] [] [] t54274 = true := by
  dsimp only [t54274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90079_ok,t90080_ok,t90081_ok,t90082_ok]
  decide +kernel
def t54273 : CertTree := (.branch false t90075 [(1,t90076),(6,t90077),(7,t90078)])
theorem t54273_ok : checkTreeNode 11 72 9 [1,0,5,7,3,8,0,0,4,2] [] [] t54273 = true := by
  dsimp only [t54273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90075_ok,t90076_ok,t90077_ok,t90078_ok]
  decide +kernel
def t54272 : CertTree := (.dual 1 [(1,p 0x89e318c)] [])
theorem t54272_ok : checkTreeNode 11 72 9 [1,8,5,7,3,0,0,0,4,2] [] [] t54272 = true := by
  decide +kernel
def t54271 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t54271_ok : checkTreeNode 11 72 9 [1,0,5,7,3,0,0,0,4,2] [8] [] t54271 = true := by
  decide +kernel
def t54270 : CertTree := (.branch false t90070 [(3,t90071),(5,t90072),(6,t90073),(7,t90074)])
theorem t54270_ok : checkTreeNode 11 72 9 [1,7,5,0,3,0,0,0,4,2] [] [] t54270 = true := by
  dsimp only [t54270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90070_ok,t90071_ok,t90072_ok,t90073_ok,t90074_ok]
  decide +kernel
def t54269 : CertTree := (.advance 7 9 t90069)
theorem t54269_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,8,4,5,2] [] [] t54269 = true := by
  dsimp only [t54269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90069_ok]
  decide +kernel
def t54268 : CertTree := (.conflictDup 4 6 7 10)
theorem t54268_ok : checkTreeNode 11 72 9 [1,0,6,0,3,8,0,4,5,2] [] [] t54268 = true := by
  decide +kernel
def t54267 : CertTree := (.conflictDup 3 5 7 10)
theorem t54267_ok : checkTreeNode 11 72 9 [1,0,6,8,3,0,0,4,5,2] [] [] t54267 = true := by
  decide +kernel
def t54266 : CertTree := (.conflictDup 0 2 7 9)
theorem t54266_ok : checkTreeNode 11 72 9 [1,8,6,0,3,0,0,4,5,2] [] [] t54266 = true := by
  decide +kernel
def t54265 : CertTree := (.dual 16 [(1,p 0x2a992628d1883162882),(2,p 0x99a318a14840e1082),(1,p 0x1a318a14840a1082)] [])
theorem t54265_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,0,4,5,2] [8] [] t54265 = true := by
  decide +kernel
def t54264 : CertTree := (.conflictDup 3 5 8 10)
theorem t54264_ok : checkTreeNode 11 72 9 [1,0,6,7,3,0,5,4,8,2] [] [] t54264 = true := by
  decide +kernel
def t54263 : CertTree := (.conflictDup 2 4 5 7)
theorem t54263_ok : checkTreeNode 11 72 9 [1,0,6,7,3,8,5,4,0,2] [] [] t54263 = true := by
  decide +kernel
def t54262 : CertTree := (.conflictDup 0 2 6 8)
theorem t54262_ok : checkTreeNode 11 72 9 [1,8,6,7,3,0,5,4,0,2] [] [] t54262 = true := by
  decide +kernel
def t54261 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t54261_ok : checkTreeNode 11 72 9 [1,0,6,7,3,0,5,4,0,2] [8] [] t54261 = true := by
  decide +kernel
def t54260 : CertTree := (.advance 6 8 t90068)
theorem t54260_ok : checkTreeNode 11 72 9 [1,7,6,0,3,0,5,4,0,2] [] [] t54260 = true := by
  dsimp only [t54260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90068_ok]
  decide +kernel
def t54259 : CertTree := (.advance 6 8 t90067)
theorem t54259_ok : checkTreeNode 11 72 9 [1,6,0,0,3,0,5,4,8,2] [] [] t54259 = true := by
  dsimp only [t54259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90067_ok]
  decide +kernel
def t54258 : CertTree := (.advance 6 8 t90066)
theorem t54258_ok : checkTreeNode 11 72 9 [1,6,0,0,3,8,5,4,0,2] [] [] t54258 = true := by
  dsimp only [t54258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90066_ok]
  decide +kernel
def t54257 : CertTree := (.advance 6 8 t90065)
theorem t54257_ok : checkTreeNode 11 72 9 [1,6,0,8,3,0,5,4,0,2] [] [] t54257 = true := by
  dsimp only [t54257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90065_ok]
  decide +kernel
def t54256 : CertTree := (.advance 6 8 t90064)
theorem t54256_ok : checkTreeNode 11 72 9 [1,6,8,0,3,0,5,4,0,2] [] [] t54256 = true := by
  dsimp only [t54256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90064_ok]
  decide +kernel
def t54255 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t54255_ok : checkTreeNode 11 72 9 [1,6,0,0,3,0,5,4,0,2] [8] [] t54255 = true := by
  decide +kernel
def t54254 : CertTree := (.advance 3 5 t90063)
theorem t54254_ok : checkTreeNode 11 72 9 [1,0,7,6,3,5,0,4,0,2] [] [] t54254 = true := by
  dsimp only [t54254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90063_ok]
  decide +kernel
def t54253 : CertTree := (.advance 8 10 t90062)
theorem t54253_ok : checkTreeNode 11 72 9 [1,0,6,0,3,5,0,4,7,2] [] [] t54253 = true := by
  dsimp only [t54253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90062_ok]
  decide +kernel
def t54252 : CertTree := (.branch false t90058 [(1,t90059),(6,t90060),(8,t90061)])
theorem t54252_ok : checkTreeNode 11 72 9 [1,0,6,7,3,5,0,4,0,2] [] [] t54252 = true := by
  dsimp only [t54252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90058_ok,t90059_ok,t90060_ok,t90061_ok]
  decide +kernel
def t54251 : CertTree := (.branch false t90053 [(2,t90054),(3,t90055),(6,t90056),(8,t90057)])
theorem t54251_ok : checkTreeNode 11 72 9 [1,6,0,0,3,5,0,4,0,2] [] [] t54251 = true := by
  dsimp only [t54251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90053_ok,t90054_ok,t90055_ok,t90056_ok,t90057_ok]
  decide +kernel
def t54250 : CertTree := (.advance 8 10 t90052)
theorem t54250_ok : checkTreeNode 11 72 9 [1,0,0,5,3,0,6,4,7,2] [] [] t54250 = true := by
  dsimp only [t54250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90052_ok]
  decide +kernel
def t54249 : CertTree := (.branch false t90048 [(1,t90049),(5,t90050),(8,t90051)])
theorem t54249_ok : checkTreeNode 11 72 9 [1,0,7,5,3,0,6,4,0,2] [] [] t54249 = true := by
  dsimp only [t54249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90048_ok,t90049_ok,t90050_ok,t90051_ok]
  decide +kernel
def t54248 : CertTree := (.advance 4 6 t90047)
theorem t54248_ok : checkTreeNode 11 72 9 [1,0,7,5,3,6,0,4,0,2] [] [] t54248 = true := by
  dsimp only [t54248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90047_ok]
  decide +kernel
def t54247 : CertTree := (.branch false t90042 [(2,t90043),(5,t90044),(6,t90045),(8,t90046)])
theorem t54247_ok : checkTreeNode 11 72 9 [1,6,0,5,3,0,0,4,0,2] [] [] t54247 = true := by
  dsimp only [t54247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90042_ok,t90043_ok,t90044_ok,t90045_ok,t90046_ok]
  decide +kernel
def t27912 : CertTree := (.branch false t54286 [(1,t54287),(3,t54288),(5,t54289),(6,t54290)])
theorem t27912_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,7,4,2] [] [] t27912 = true := by
  dsimp only [t27912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54286_ok,t54287_ok,t54288_ok,t54289_ok,t54290_ok]
  decide +kernel
def t27911 : CertTree := (.branch false t54281 [(1,t54282),(3,t54283),(5,t54284),(7,t54285)])
theorem t27911_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,7,0,4,2] [] [] t27911 = true := by
  dsimp only [t27911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54281_ok,t54282_ok,t54283_ok,t54284_ok,t54285_ok]
  decide +kernel
def t27910 : CertTree := (.branch false t54276 [(1,t54277),(3,t54278),(6,t54279),(7,t54280)])
theorem t27910_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,0,0,4,2] [] [] t27910 = true := by
  dsimp only [t27910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54276_ok,t54277_ok,t54278_ok,t54279_ok,t54280_ok]
  decide +kernel
def t27909 : CertTree := (.branch false t54271 [(1,t54272),(5,t54273),(6,t54274),(7,t54275)])
theorem t27909_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,0,0,4,2] [] [] t27909 = true := by
  dsimp only [t27909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54271_ok,t54272_ok,t54273_ok,t54274_ok,t54275_ok]
  decide +kernel
def t27908 : CertTree := (.advance 0 2 t54270)
theorem t27908_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,0,0,4,2] [] [] t27908 = true := by
  dsimp only [t27908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54270_ok]
  decide +kernel
def t27907 : CertTree := (.dual 8 [(1,p 0xaa678e628b14830e1882),(1,p 0xa9e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t27907_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,0,4,2] [7] [] t27907 = true := by
  decide +kernel
def t27906 : CertTree := (.branch false t54265 [(1,t54266),(3,t54267),(5,t54268),(6,t54269)])
theorem t27906_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,0,4,5,2] [] [] t27906 = true := by
  dsimp only [t27906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54265_ok,t54266_ok,t54267_ok,t54268_ok,t54269_ok]
  decide +kernel
def t27905 : CertTree := (.conflictDup 6 8 8 10)
theorem t27905_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,5,4,7,2] [] [] t27905 = true := by
  decide +kernel
def t27904 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t27904_ok : checkTreeNode 11 72 8 [1,0,6,0,3,7,5,4,0,2] [] [] t27904 = true := by
  decide +kernel
def t27903 : CertTree := (.branch false t54261 [(1,t54262),(5,t54263),(8,t54264)])
theorem t27903_ok : checkTreeNode 11 72 8 [1,0,6,7,3,0,5,4,0,2] [] [] t27903 = true := by
  dsimp only [t27903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54261_ok,t54262_ok,t54263_ok,t54264_ok]
  decide +kernel
def t27902 : CertTree := (.advance 0 2 t54260)
theorem t27902_ok : checkTreeNode 11 72 8 [1,7,6,0,3,0,5,4,0,2] [] [] t27902 = true := by
  dsimp only [t27902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54260_ok]
  decide +kernel
def t27901 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27901_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,5,4,0,2] [7] [] t27901 = true := by
  decide +kernel
def t27900 : CertTree := (.branch false t54255 [(2,t54256),(3,t54257),(5,t54258),(8,t54259)])
theorem t27900_ok : checkTreeNode 11 72 8 [1,6,0,0,3,0,5,4,0,2] [] [] t27900 = true := by
  dsimp only [t27900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54255_ok,t54256_ok,t54257_ok,t54258_ok,t54259_ok]
  decide +kernel
def t27899 : CertTree := (.conflictDup 3 5 8 10)
theorem t27899_ok : checkTreeNode 11 72 8 [1,0,0,6,3,5,0,4,7,2] [] [] t27899 = true := by
  decide +kernel
def t27898 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t27898_ok : checkTreeNode 11 72 8 [1,0,0,6,3,5,7,4,0,2] [] [] t27898 = true := by
  decide +kernel
def t27897 : CertTree := (.advance 4 6 t54254)
theorem t27897_ok : checkTreeNode 11 72 8 [1,0,7,6,3,5,0,4,0,2] [] [] t27897 = true := by
  dsimp only [t27897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54254_ok]
  decide +kernel
def t27896 : CertTree := (.conflictDup 0 2 4 6)
theorem t27896_ok : checkTreeNode 11 72 8 [1,7,0,6,3,5,0,4,0,2] [] [] t27896 = true := by
  decide +kernel
def t27895 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t27895_ok : checkTreeNode 11 72 8 [1,0,0,6,3,5,0,4,0,2] [7] [] t27895 = true := by
  decide +kernel
def t27894 : CertTree := (.advance 4 6 t54253)
theorem t27894_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,0,4,7,2] [] [] t27894 = true := by
  dsimp only [t27894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54253_ok]
  decide +kernel
def t27893 : CertTree := (.dual 8 [(1,p 0xa94940d14830e1882),(1,p 0xa94940b10830e1882)] [])
theorem t27893_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,7,4,0,2] [] [] t27893 = true := by
  decide +kernel
def t27892 : CertTree := (.advance 4 6 t54252)
theorem t27892_ok : checkTreeNode 11 72 8 [1,0,6,7,3,5,0,4,0,2] [] [] t27892 = true := by
  dsimp only [t27892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54252_ok]
  decide +kernel
def t27891 : CertTree := (.conflictDup 0 2 4 6)
theorem t27891_ok : checkTreeNode 11 72 8 [1,7,6,0,3,5,0,4,0,2] [] [] t27891 = true := by
  decide +kernel
def t27890 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27890_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,0,4,0,2] [7] [] t27890 = true := by
  decide +kernel
def t27889 : CertTree := (.advance 4 6 t54251)
theorem t27889_ok : checkTreeNode 11 72 8 [1,6,0,0,3,5,0,4,0,2] [] [] t27889 = true := by
  dsimp only [t27889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54251_ok]
  decide +kernel
def t27888 : CertTree := (.advance 3 5 t54250)
theorem t27888_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,6,4,7,2] [] [] t27888 = true := by
  dsimp only [t27888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54250_ok]
  decide +kernel
def t27887 : CertTree := (.conflictDup 4 6 6 8)
theorem t27887_ok : checkTreeNode 11 72 8 [1,0,0,5,3,7,6,4,0,2] [] [] t27887 = true := by
  decide +kernel
def t27886 : CertTree := (.advance 3 5 t54249)
theorem t27886_ok : checkTreeNode 11 72 8 [1,0,7,5,3,0,6,4,0,2] [] [] t27886 = true := by
  dsimp only [t27886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54249_ok]
  decide +kernel
def t27885 : CertTree := (.conflictDup 0 2 3 5)
theorem t27885_ok : checkTreeNode 11 72 8 [1,7,0,5,3,0,6,4,0,2] [] [] t27885 = true := by
  decide +kernel
def t27884 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t27884_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,6,4,0,2] [7] [] t27884 = true := by
  decide +kernel
def t27883 : CertTree := (.conflictDup 4 6 8 10)
theorem t27883_ok : checkTreeNode 11 72 8 [1,0,0,5,3,6,0,4,7,2] [] [] t27883 = true := by
  decide +kernel
def t27882 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t27882_ok : checkTreeNode 11 72 8 [1,0,0,5,3,6,7,4,0,2] [] [] t27882 = true := by
  decide +kernel
def t27881 : CertTree := (.advance 3 5 t54248)
theorem t27881_ok : checkTreeNode 11 72 8 [1,0,7,5,3,6,0,4,0,2] [] [] t27881 = true := by
  dsimp only [t27881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54248_ok]
  decide +kernel
def t27880 : CertTree := (.conflictDup 0 2 3 5)
theorem t27880_ok : checkTreeNode 11 72 8 [1,7,0,5,3,6,0,4,0,2] [] [] t27880 = true := by
  decide +kernel
def t27879 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t27879_ok : checkTreeNode 11 72 8 [1,0,0,5,3,6,0,4,0,2] [7] [] t27879 = true := by
  decide +kernel
def t27878 : CertTree := (.conflictDup 2 4 7 9)
theorem t27878_ok : checkTreeNode 11 72 8 [1,0,6,5,3,0,0,4,7,2] [] [] t27878 = true := by
  decide +kernel
def t27877 : CertTree := (.conflictDup 2 4 6 8)
theorem t27877_ok : checkTreeNode 11 72 8 [1,0,6,5,3,0,7,4,0,2] [] [] t27877 = true := by
  decide +kernel
def t27876 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27876_ok : checkTreeNode 11 72 8 [1,0,6,5,3,7,0,4,0,2] [] [] t27876 = true := by
  decide +kernel
def t27875 : CertTree := (.conflictDup 0 2 3 5)
theorem t27875_ok : checkTreeNode 11 72 8 [1,7,6,5,3,0,0,4,0,2] [] [] t27875 = true := by
  decide +kernel
def t27874 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27874_ok : checkTreeNode 11 72 8 [1,0,6,5,3,0,0,4,0,2] [7] [] t27874 = true := by
  decide +kernel
def t27873 : CertTree := (.advance 3 5 t54247)
theorem t27873_ok : checkTreeNode 11 72 8 [1,6,0,5,3,0,0,4,0,2] [] [] t27873 = true := by
  dsimp only [t27873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54247_ok]
  decide +kernel
def t11572 : CertTree := (.branch false t27907 [(1,t27908),(3,t27909),(5,t27910),(6,t27911),(7,t27912)])
theorem t11572_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,0,0,4,2] [] [] t11572 = true := by
  dsimp only [t11572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27907_ok,t27908_ok,t27909_ok,t27910_ok,t27911_ok,t27912_ok]
  decide +kernel
def t11571 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(1666,p 0x18c61638a1082)] [])
theorem t11571_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,6,4,5,2] [] [] t11571 = true := by
  decide +kernel
def t11570 : CertTree := (.conflictDup 4 6 7 9)
theorem t11570_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,0,4,5,2] [] [] t11570 = true := by
  decide +kernel
def t11569 : CertTree := (.conflictDup 3 5 7 9)
theorem t11569_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,0,4,5,2] [] [] t11569 = true := by
  decide +kernel
def t11568 : CertTree := (.advance 8 10 t27906)
theorem t11568_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,0,4,5,2] [] [] t11568 = true := by
  dsimp only [t11568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27906_ok]
  decide +kernel
def t11567 : CertTree := (.conflictDup 0 2 8 10)
theorem t11567_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,0,4,5,2] [] [] t11567 = true := by
  decide +kernel
def t11566 : CertTree := (.dual 10002 [(313,p 0x54f1cc51a5922082),(625,p 0x54f1cc51a58e1882),(625,p 0x44f1cc51a48e1882),(312,p 0x44f18c51648e1882),(312,p 0x3cd18c51638a1082),(626,p 0xf18c61238a1082)] [])
theorem t11566_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,0,4,5,2] [6] [] t11566 = true := by
  decide +kernel
def t11565 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(1666,p 0x18c61638a1082)] [])
theorem t11565_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,5,4,6,2] [] [] t11565 = true := by
  decide +kernel
def t11564 : CertTree := (.conflictDup 4 6 6 8)
theorem t11564_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,5,4,0,2] [] [] t11564 = true := by
  decide +kernel
def t11563 : CertTree := (.conflictDup 3 5 6 8)
theorem t11563_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,5,4,0,2] [] [] t11563 = true := by
  decide +kernel
def t11562 : CertTree := (.branch false t27901 [(1,t27902),(3,t27903),(5,t27904),(8,t27905)])
theorem t11562_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,5,4,0,2] [] [] t11562 = true := by
  dsimp only [t11562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27901_ok,t27902_ok,t27903_ok,t27904_ok,t27905_ok]
  decide +kernel
def t11561 : CertTree := (.advance 0 2 t27900)
theorem t11561_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,5,4,0,2] [] [] t11561 = true := by
  dsimp only [t11561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27900_ok]
  decide +kernel
def t11560 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t11560_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,5,4,0,2] [6] [] t11560 = true := by
  decide +kernel
def t11559 : CertTree := (.conflictDup 4 6 8 10)
theorem t11559_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,0,4,6,2] [] [] t11559 = true := by
  decide +kernel
def t11558 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11558_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,6,4,0,2] [] [] t11558 = true := by
  decide +kernel
def t11557 : CertTree := (.branch false t27895 [(1,t27896),(2,t27897),(6,t27898),(8,t27899)])
theorem t11557_ok : checkTreeNode 11 72 7 [1,0,0,6,3,5,0,4,0,2] [] [] t11557 = true := by
  dsimp only [t11557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27895_ok,t27896_ok,t27897_ok,t27898_ok,t27899_ok]
  decide +kernel
def t11556 : CertTree := (.branch false t27890 [(1,t27891),(3,t27892),(6,t27893),(8,t27894)])
theorem t11556_ok : checkTreeNode 11 72 7 [1,0,6,0,3,5,0,4,0,2] [] [] t11556 = true := by
  dsimp only [t11556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27890_ok,t27891_ok,t27892_ok,t27893_ok,t27894_ok]
  decide +kernel
def t11555 : CertTree := (.advance 0 2 t27889)
theorem t11555_ok : checkTreeNode 11 72 7 [1,6,0,0,3,5,0,4,0,2] [] [] t11555 = true := by
  dsimp only [t11555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27889_ok]
  decide +kernel
def t11554 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e51e69a3082),(555,p 0x1529281e39cc1ce51a38e1882),(556,p 0xa94940f1ce61638e1882)] [])
theorem t11554_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,0,4,0,2] [6] [] t11554 = true := by
  decide +kernel
def t11553 : CertTree := (.conflictDup 3 5 8 10)
theorem t11553_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,0,4,6,2] [] [] t11553 = true := by
  decide +kernel
def t11552 : CertTree := (.branch false t27884 [(1,t27885),(2,t27886),(5,t27887),(8,t27888)])
theorem t11552_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,6,4,0,2] [] [] t11552 = true := by
  dsimp only [t11552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27884_ok,t27885_ok,t27886_ok,t27887_ok,t27888_ok]
  decide +kernel
def t11551 : CertTree := (.branch false t27879 [(1,t27880),(2,t27881),(6,t27882),(8,t27883)])
theorem t11551_ok : checkTreeNode 11 72 7 [1,0,0,5,3,6,0,4,0,2] [] [] t11551 = true := by
  dsimp only [t11551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27879_ok,t27880_ok,t27881_ok,t27882_ok,t27883_ok]
  decide +kernel
def t11550 : CertTree := (.branch false t27874 [(1,t27875),(5,t27876),(6,t27877),(8,t27878)])
theorem t11550_ok : checkTreeNode 11 72 7 [1,0,6,5,3,0,0,4,0,2] [] [] t11550 = true := by
  dsimp only [t11550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27874_ok,t27875_ok,t27876_ok,t27877_ok,t27878_ok]
  decide +kernel
def t11549 : CertTree := (.advance 0 2 t27873)
theorem t11549_ok : checkTreeNode 11 72 7 [1,6,0,5,3,0,0,4,0,2] [] [] t11549 = true := by
  dsimp only [t11549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27873_ok]
  decide +kernel
def t11548 : CertTree := (.dual 8 [(1,p 0x1529282a88e62863105922082),(1,p 0x14948f34631438a1082)] [])
theorem t11548_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,0,4,0,2] [6] [] t11548 = true := by
  decide +kernel
def t3662 : CertTree := (.advance 8 10 t11572)
theorem t3662_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,0,0,4,2] [] [] t3662 = true := by
  dsimp only [t3662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11572_ok]
  decide +kernel
def t3661 : CertTree := (.conflictDup 0 2 8 10)
theorem t3661_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,0,0,4,2] [] [] t3661 = true := by
  decide +kernel
def t3660 : CertTree := (.dual 10001 [(625,p 0x1554f1cc51a58e1882),(313,p 0x154cf1cc51658e1882),(625,p 0x1544f1cc51658e1882),(312,p 0x1544f18c51648e1882),(938,p 0x113cd18c51638a1082),(312,p 0x1e318c10840a1082)] [])
theorem t3660_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,0,4,2] [5] [] t3660 = true := by
  decide +kernel
def t3659 : CertTree := (.branch false t11566 [(1,t11567),(2,t11568),(3,t11569),(5,t11570),(6,t11571)])
theorem t3659_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,4,5,2] [] [] t3659 = true := by
  dsimp only [t3659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11566_ok,t11567_ok,t11568_ok,t11569_ok,t11570_ok,t11571_ok]
  decide +kernel
def t3658 : CertTree := (.branch false t11560 [(1,t11561),(2,t11562),(3,t11563),(5,t11564),(8,t11565)])
theorem t3658_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,5,4,0,2] [] [] t3658 = true := by
  dsimp only [t3658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11560_ok,t11561_ok,t11562_ok,t11563_ok,t11564_ok,t11565_ok]
  decide +kernel
def t3657 : CertTree := (.branch false t11554 [(1,t11555),(2,t11556),(3,t11557),(6,t11558),(8,t11559)])
theorem t3657_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,0,4,0,2] [] [] t3657 = true := by
  dsimp only [t3657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11554_ok,t11555_ok,t11556_ok,t11557_ok,t11558_ok,t11559_ok]
  decide +kernel
def t3656 : CertTree := (.branch false t11548 [(1,t11549),(2,t11550),(5,t11551),(6,t11552),(8,t11553)])
theorem t3656_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,0,4,0,2] [] [] t3656 = true := by
  dsimp only [t3656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11548_ok,t11549_ok,t11550_ok,t11551_ok,t11552_ok,t11553_ok]
  decide +kernel
end Pure11L72
