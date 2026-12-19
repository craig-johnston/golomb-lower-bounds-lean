import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204423 : CertTree := (.conflictDup 4 6 6 9)
theorem t204423_ok : checkTreeNode 12 85 15 [1,3,0,10,6,14,7,5,8,9,2] [] [] t204423 = true := by
  decide +kernel
def t204422 : CertTree := (.conflictDup 1 3 8 10)
theorem t204422_ok : checkTreeNode 12 85 15 [1,3,14,10,6,0,7,5,8,9,2] [] [] t204422 = true := by
  decide +kernel
def t204421 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204421_ok : checkTreeNode 12 85 15 [1,3,0,10,6,0,7,5,8,9,2] [14] [] t204421 = true := by
  decide +kernel
def t193260 : CertTree := (.conflictDup 5 7 7 11)
theorem t193260_ok : checkTreeNode 12 85 14 [1,3,0,8,6,13,10,5,7,9,2] [] [] t193260 = true := by
  decide +kernel
def t193259 : CertTree := (.conflictDup 1 3 8 10)
theorem t193259_ok : checkTreeNode 12 85 14 [1,3,13,8,6,0,10,5,7,9,2] [] [] t193259 = true := by
  decide +kernel
def t193258 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193258_ok : checkTreeNode 12 85 14 [1,3,0,8,6,0,10,5,7,9,2] [13] [] t193258 = true := by
  decide +kernel
def t193257 : CertTree := (.conflictDup 5 8 8 10)
theorem t193257_ok : checkTreeNode 12 85 14 [1,3,0,11,6,9,7,5,13,8,2] [] [] t193257 = true := by
  decide +kernel
def t193256 : CertTree := (.conflictDup 1 3 5 7)
theorem t193256_ok : checkTreeNode 12 85 14 [1,3,13,11,6,9,7,5,0,8,2] [] [] t193256 = true := by
  decide +kernel
def t193255 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193255_ok : checkTreeNode 12 85 14 [1,3,0,11,6,9,7,5,0,8,2] [13] [] t193255 = true := by
  decide +kernel
def t193254 : CertTree := (.conflictDup 4 6 8 10)
theorem t193254_ok : checkTreeNode 12 85 14 [1,3,0,9,6,13,7,5,11,8,2] [] [] t193254 = true := by
  decide +kernel
def t193253 : CertTree := (.conflictDup 0 4 7 11)
theorem t193253_ok : checkTreeNode 12 85 14 [1,3,13,9,6,0,7,5,11,8,2] [] [] t193253 = true := by
  decide +kernel
def t193252 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193252_ok : checkTreeNode 12 85 14 [1,3,0,9,6,0,7,5,11,8,2] [13] [] t193252 = true := by
  decide +kernel
def t193251 : CertTree := (.conflictDup 5 8 8 11)
theorem t193251_ok : checkTreeNode 12 85 14 [1,3,0,9,6,11,7,5,13,8,2] [] [] t193251 = true := by
  decide +kernel
def t193250 : CertTree := (.conflictDup 0 3 4 6)
theorem t193250_ok : checkTreeNode 12 85 14 [1,3,13,9,6,11,7,5,0,8,2] [] [] t193250 = true := by
  decide +kernel
def t193249 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193249_ok : checkTreeNode 12 85 14 [1,3,0,9,6,11,7,5,0,8,2] [13] [] t193249 = true := by
  decide +kernel
def t193248 : CertTree := (.branch false t204421 [(2,t204422),(5,t204423)])
theorem t193248_ok : checkTreeNode 12 85 14 [1,3,0,10,6,0,7,5,8,9,2] [] [] t193248 = true := by
  dsimp only [t193248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204421_ok,t204422_ok,t204423_ok]
  decide +kernel
def t193247 : CertTree := (.conflictDup 3 6 8 11)
theorem t193247_ok : checkTreeNode 12 85 14 [1,3,0,10,6,8,7,5,13,9,2] [] [] t193247 = true := by
  decide +kernel
def t193246 : CertTree := (.conflictDup 1 4 4 8)
theorem t193246_ok : checkTreeNode 12 85 14 [1,3,13,10,6,8,7,5,0,9,2] [] [] t193246 = true := by
  decide +kernel
def t193245 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193245_ok : checkTreeNode 12 85 14 [1,3,0,10,6,8,7,5,0,9,2] [13] [] t193245 = true := by
  decide +kernel
def t193244 : CertTree := (.conflictDup 4 6 8 10)
theorem t193244_ok : checkTreeNode 12 85 14 [1,3,0,8,6,13,7,5,10,9,2] [] [] t193244 = true := by
  decide +kernel
def t193243 : CertTree := (.conflictDup 2 4 8 11)
theorem t193243_ok : checkTreeNode 12 85 14 [1,3,13,8,6,0,7,5,10,9,2] [] [] t193243 = true := by
  decide +kernel
def t193242 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193242_ok : checkTreeNode 12 85 14 [1,3,0,8,6,0,7,5,10,9,2] [13] [] t193242 = true := by
  decide +kernel
def t193241 : CertTree := (.conflictDup 3 6 8 11)
theorem t193241_ok : checkTreeNode 12 85 14 [1,3,0,8,6,10,7,5,13,9,2] [] [] t193241 = true := by
  decide +kernel
def t193240 : CertTree := (.conflictDup 0 3 5 7)
theorem t193240_ok : checkTreeNode 12 85 14 [1,3,13,8,6,10,7,5,0,9,2] [] [] t193240 = true := by
  decide +kernel
def t193239 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193239_ok : checkTreeNode 12 85 14 [1,3,0,8,6,10,7,5,0,9,2] [13] [] t193239 = true := by
  decide +kernel
def t170197 : CertTree := (.branch false t193258 [(2,t193259),(5,t193260)])
theorem t170197_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,10,5,7,9,2] [] [] t170197 = true := by
  dsimp only [t170197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193258_ok,t193259_ok,t193260_ok]
  decide +kernel
def t170196 : CertTree := (.branch false t193255 [(2,t193256),(8,t193257)])
theorem t170196_ok : checkTreeNode 12 85 13 [1,3,0,11,6,9,7,5,0,8,2] [] [] t170196 = true := by
  dsimp only [t170196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193255_ok,t193256_ok,t193257_ok]
  decide +kernel
def t170195 : CertTree := (.branch false t193252 [(2,t193253),(5,t193254)])
theorem t170195_ok : checkTreeNode 12 85 13 [1,3,0,9,6,0,7,5,11,8,2] [] [] t170195 = true := by
  dsimp only [t170195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193252_ok,t193253_ok,t193254_ok]
  decide +kernel
def t170194 : CertTree := (.branch false t193249 [(2,t193250),(8,t193251)])
theorem t170194_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,7,5,0,8,2] [] [] t170194 = true := by
  dsimp only [t170194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193249_ok,t193250_ok,t193251_ok]
  decide +kernel
def t170193 : CertTree := (.advance 7 9 t193248)
theorem t170193_ok : checkTreeNode 12 85 13 [1,3,0,10,6,0,7,5,8,9,2] [] [] t170193 = true := by
  dsimp only [t170193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193248_ok]
  decide +kernel
def t170192 : CertTree := (.branch false t193245 [(2,t193246),(8,t193247)])
theorem t170192_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,7,5,0,9,2] [] [] t170192 = true := by
  dsimp only [t170192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193245_ok,t193246_ok,t193247_ok]
  decide +kernel
def t170191 : CertTree := (.branch false t193242 [(2,t193243),(5,t193244)])
theorem t170191_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,7,5,10,9,2] [] [] t170191 = true := by
  dsimp only [t170191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193242_ok,t193243_ok,t193244_ok]
  decide +kernel
def t170190 : CertTree := (.branch false t193239 [(2,t193240),(8,t193241)])
theorem t170190_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,7,5,0,9,2] [] [] t170190 = true := by
  dsimp only [t170190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193239_ok,t193240_ok,t193241_ok]
  decide +kernel
def t170189 : CertTree := (.conflictDup 4 7 8 11)
theorem t170189_ok : checkTreeNode 12 85 13 [1,3,0,11,6,7,9,5,12,8,2] [] [] t170189 = true := by
  decide +kernel
def t170188 : CertTree := (.conflictDup 0 3 5 7)
theorem t170188_ok : checkTreeNode 12 85 13 [1,3,12,11,6,7,9,5,0,8,2] [] [] t170188 = true := by
  decide +kernel
def t170187 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170187_ok : checkTreeNode 12 85 13 [1,3,0,11,6,7,9,5,0,8,2] [12] [] t170187 = true := by
  decide +kernel
def t170186 : CertTree := (.conflictDup 5 7 8 10)
theorem t170186_ok : checkTreeNode 12 85 13 [1,3,0,9,6,7,12,5,11,8,2] [] [] t170186 = true := by
  decide +kernel
def t170185 : CertTree := (.conflictDup 2 4 8 11)
theorem t170185_ok : checkTreeNode 12 85 13 [1,3,12,9,6,7,0,5,11,8,2] [] [] t170185 = true := by
  decide +kernel
def t170184 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170184_ok : checkTreeNode 12 85 13 [1,3,0,9,6,7,0,5,11,8,2] [12] [] t170184 = true := by
  decide +kernel
def t170183 : CertTree := (.conflictDup 3 6 8 11)
theorem t170183_ok : checkTreeNode 12 85 13 [1,3,0,9,6,7,11,5,12,8,2] [] [] t170183 = true := by
  decide +kernel
def t170182 : CertTree := (.conflictDup 0 3 6 8)
theorem t170182_ok : checkTreeNode 12 85 13 [1,3,12,9,6,7,11,5,0,8,2] [] [] t170182 = true := by
  decide +kernel
def t170181 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170181_ok : checkTreeNode 12 85 13 [1,3,0,9,6,7,11,5,0,8,2] [12] [] t170181 = true := by
  decide +kernel
def t170180 : CertTree := (.conflictDup 4 7 8 11)
theorem t170180_ok : checkTreeNode 12 85 13 [1,3,0,8,6,7,10,5,12,9,2] [] [] t170180 = true := by
  decide +kernel
def t170179 : CertTree := (.conflictDup 1 3 6 8)
theorem t170179_ok : checkTreeNode 12 85 13 [1,3,12,8,6,7,10,5,0,9,2] [] [] t170179 = true := by
  decide +kernel
def t170178 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170178_ok : checkTreeNode 12 85 13 [1,3,0,8,6,7,10,5,0,9,2] [12] [] t170178 = true := by
  decide +kernel
def t170177 : CertTree := (.conflictDup 3 6 6 9)
theorem t170177_ok : checkTreeNode 12 85 13 [1,3,0,7,6,12,11,5,9,8,2] [] [] t170177 = true := by
  decide +kernel
def t170176 : CertTree := (.conflictDup 2 4 8 11)
theorem t170176_ok : checkTreeNode 12 85 13 [1,3,12,7,6,0,11,5,9,8,2] [] [] t170176 = true := by
  decide +kernel
def t170175 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170175_ok : checkTreeNode 12 85 13 [1,3,0,7,6,0,11,5,9,8,2] [12] [] t170175 = true := by
  decide +kernel
def t170174 : CertTree := (.conflictDup 5 7 8 11)
theorem t170174_ok : checkTreeNode 12 85 13 [1,3,0,7,6,12,9,5,11,8,2] [] [] t170174 = true := by
  decide +kernel
def t170173 : CertTree := (.conflictDup 2 4 8 10)
theorem t170173_ok : checkTreeNode 12 85 13 [1,3,12,7,6,0,9,5,11,8,2] [] [] t170173 = true := by
  decide +kernel
def t170172 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170172_ok : checkTreeNode 12 85 13 [1,3,0,7,6,0,9,5,11,8,2] [12] [] t170172 = true := by
  decide +kernel
def t170171 : CertTree := (.conflictDup 5 7 8 10)
theorem t170171_ok : checkTreeNode 12 85 13 [1,3,0,7,6,11,9,5,12,8,2] [] [] t170171 = true := by
  decide +kernel
def t170170 : CertTree := (.conflictDup 2 5 5 8)
theorem t170170_ok : checkTreeNode 12 85 13 [1,3,12,7,6,11,9,5,0,8,2] [] [] t170170 = true := by
  decide +kernel
def t170169 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170169_ok : checkTreeNode 12 85 13 [1,3,0,7,6,11,9,5,0,8,2] [12] [] t170169 = true := by
  decide +kernel
def t170168 : CertTree := (.conflictDup 5 7 8 11)
theorem t170168_ok : checkTreeNode 12 85 13 [1,3,0,7,6,9,12,5,11,8,2] [] [] t170168 = true := by
  decide +kernel
def t170167 : CertTree := (.conflictDup 2 4 8 10)
theorem t170167_ok : checkTreeNode 12 85 13 [1,3,12,7,6,9,0,5,11,8,2] [] [] t170167 = true := by
  decide +kernel
def t170166 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170166_ok : checkTreeNode 12 85 13 [1,3,0,7,6,9,0,5,11,8,2] [12] [] t170166 = true := by
  decide +kernel
def t170165 : CertTree := (.conflictDup 3 6 8 11)
theorem t170165_ok : checkTreeNode 12 85 13 [1,3,0,7,6,9,11,5,12,8,2] [] [] t170165 = true := by
  decide +kernel
def t170164 : CertTree := (.conflictDup 0 3 6 8)
theorem t170164_ok : checkTreeNode 12 85 13 [1,3,12,7,6,9,11,5,0,8,2] [] [] t170164 = true := by
  decide +kernel
def t170163 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170163_ok : checkTreeNode 12 85 13 [1,3,0,7,6,9,11,5,0,8,2] [12] [] t170163 = true := by
  decide +kernel
def t170162 : CertTree := (.conflictDup 5 8 8 11)
theorem t170162_ok : checkTreeNode 12 85 13 [1,3,0,7,6,8,10,5,12,9,2] [] [] t170162 = true := by
  decide +kernel
def t170161 : CertTree := (.conflictDup 1 3 6 8)
theorem t170161_ok : checkTreeNode 12 85 13 [1,3,12,7,6,8,10,5,0,9,2] [] [] t170161 = true := by
  decide +kernel
def t170160 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170160_ok : checkTreeNode 12 85 13 [1,3,0,7,6,8,10,5,0,9,2] [12] [] t170160 = true := by
  decide +kernel
def t170159 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170159_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,0,5,8,12,2] [] [] t170159 = true := by
  decide +kernel
def t170158 : CertTree := (.dual 9998 [(833,p 0xb96a48b52068a41852082902),(2500,p 0xb5282108)] [])
theorem t170158_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,12,5,8,0,2] [] [] t170158 = true := by
  decide +kernel
def t170157 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t170157_ok : checkTreeNode 12 85 13 [1,3,7,12,6,9,0,5,8,0,2] [] [] t170157 = true := by
  decide +kernel
def t170156 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170156_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,0,5,8,0,2] [12] [] t170156 = true := by
  decide +kernel
def t135051 : CertTree := (.advance 7 9 t170197)
theorem t135051_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,10,5,7,9,2] [] [] t135051 = true := by
  dsimp only [t135051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170197_ok]
  decide +kernel
def t135050 : CertTree := (.conflictDup 4 6 8 10)
theorem t135050_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,7,5,9,8,2] [] [] t135050 = true := by
  decide +kernel
def t135049 : CertTree := (.conflictDup 3 5 8 10)
theorem t135049_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,7,5,9,8,2] [] [] t135049 = true := by
  decide +kernel
def t135048 : CertTree := (.conflictDup 1 3 7 9)
theorem t135048_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,7,5,9,8,2] [] [] t135048 = true := by
  decide +kernel
def t135047 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135047_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,7,5,9,8,2] [11] [] t135047 = true := by
  decide +kernel
def t135046 : CertTree := (.conflictDup 5 8 8 11)
theorem t135046_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,7,5,11,8,2] [] [] t135046 = true := by
  decide +kernel
def t135045 : CertTree := (.advance 6 8 t170196)
theorem t135045_ok : checkTreeNode 12 85 12 [1,3,0,11,6,9,7,5,0,8,2] [] [] t135045 = true := by
  dsimp only [t135045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170196_ok]
  decide +kernel
def t135044 : CertTree := (.conflictDup 0 3 4 6)
theorem t135044_ok : checkTreeNode 12 85 12 [1,3,11,0,6,9,7,5,0,8,2] [] [] t135044 = true := by
  decide +kernel
def t135043 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135043_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,7,5,0,8,2] [11] [] t135043 = true := by
  decide +kernel
def t135042 : CertTree := (.advance 6 8 t170195)
theorem t135042_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,7,5,11,8,2] [] [] t135042 = true := by
  dsimp only [t135042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170195_ok]
  decide +kernel
def t135041 : CertTree := (.advance 6 8 t170194)
theorem t135041_ok : checkTreeNode 12 85 12 [1,3,0,9,6,11,7,5,0,8,2] [] [] t135041 = true := by
  dsimp only [t135041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170194_ok]
  decide +kernel
def t135040 : CertTree := (.conflictDup 0 3 3 5)
theorem t135040_ok : checkTreeNode 12 85 12 [1,3,11,9,6,0,7,5,0,8,2] [] [] t135040 = true := by
  decide +kernel
def t135039 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135039_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,7,5,0,8,2] [11] [] t135039 = true := by
  decide +kernel
def t135038 : CertTree := (.advance 6 8 t170193)
theorem t135038_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,7,5,8,9,2] [] [] t135038 = true := by
  dsimp only [t135038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170193_ok]
  decide +kernel
def t135037 : CertTree := (.advance 6 8 t170192)
theorem t135037_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,7,5,0,9,2] [] [] t135037 = true := by
  dsimp only [t135037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170192_ok]
  decide +kernel
def t135036 : CertTree := (.advance 6 8 t170191)
theorem t135036_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,7,5,10,9,2] [] [] t135036 = true := by
  dsimp only [t135036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170191_ok]
  decide +kernel
def t135035 : CertTree := (.advance 6 8 t170190)
theorem t135035_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,7,5,0,9,2] [] [] t135035 = true := by
  dsimp only [t135035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170190_ok]
  decide +kernel
def t135034 : CertTree := (.conflictDup 4 7 7 11)
theorem t135034_ok : checkTreeNode 12 85 12 [1,3,0,0,6,7,11,5,9,8,2] [] [] t135034 = true := by
  decide +kernel
def t135033 : CertTree := (.conflictDup 3 5 8 10)
theorem t135033_ok : checkTreeNode 12 85 12 [1,3,0,11,6,7,0,5,9,8,2] [] [] t135033 = true := by
  decide +kernel
def t135032 : CertTree := (.conflictDup 1 3 7 9)
theorem t135032_ok : checkTreeNode 12 85 12 [1,3,11,0,6,7,0,5,9,8,2] [] [] t135032 = true := by
  decide +kernel
def t135031 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t135031_ok : checkTreeNode 12 85 12 [1,3,0,0,6,7,0,5,9,8,2] [11] [] t135031 = true := by
  decide +kernel
def t135030 : CertTree := (.conflictDup 5 8 8 11)
theorem t135030_ok : checkTreeNode 12 85 12 [1,3,0,0,6,7,9,5,11,8,2] [] [] t135030 = true := by
  decide +kernel
def t135029 : CertTree := (.branch false t170187 [(2,t170188),(8,t170189)])
theorem t135029_ok : checkTreeNode 12 85 12 [1,3,0,11,6,7,9,5,0,8,2] [] [] t135029 = true := by
  dsimp only [t135029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170187_ok,t170188_ok,t170189_ok]
  decide +kernel
def t135028 : CertTree := (.conflictDup 1 3 6 8)
theorem t135028_ok : checkTreeNode 12 85 12 [1,3,11,0,6,7,9,5,0,8,2] [] [] t135028 = true := by
  decide +kernel
def t135027 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135027_ok : checkTreeNode 12 85 12 [1,3,0,0,6,7,9,5,0,8,2] [11] [] t135027 = true := by
  decide +kernel
def t135026 : CertTree := (.branch false t170184 [(2,t170185),(6,t170186)])
theorem t135026_ok : checkTreeNode 12 85 12 [1,3,0,9,6,7,0,5,11,8,2] [] [] t135026 = true := by
  dsimp only [t135026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170184_ok,t170185_ok,t170186_ok]
  decide +kernel
def t135025 : CertTree := (.branch false t170181 [(2,t170182),(8,t170183)])
theorem t135025_ok : checkTreeNode 12 85 12 [1,3,0,9,6,7,11,5,0,8,2] [] [] t135025 = true := by
  dsimp only [t135025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170181_ok,t170182_ok,t170183_ok]
  decide +kernel
def t135024 : CertTree := (.conflictDup 0 3 3 5)
theorem t135024_ok : checkTreeNode 12 85 12 [1,3,11,9,6,7,0,5,0,8,2] [] [] t135024 = true := by
  decide +kernel
def t135023 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135023_ok : checkTreeNode 12 85 12 [1,3,0,9,6,7,0,5,0,8,2] [11] [] t135023 = true := by
  decide +kernel
def t135022 : CertTree := (.branch false t170178 [(2,t170179),(8,t170180)])
theorem t135022_ok : checkTreeNode 12 85 12 [1,3,0,8,6,7,10,5,0,9,2] [] [] t135022 = true := by
  dsimp only [t135022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170178_ok,t170179_ok,t170180_ok]
  decide +kernel
def t135021 : CertTree := (.branch false t170175 [(2,t170176),(5,t170177)])
theorem t135021_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,11,5,9,8,2] [] [] t135021 = true := by
  dsimp only [t135021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170175_ok,t170176_ok,t170177_ok]
  decide +kernel
def t135020 : CertTree := (.conflictDup 4 6 8 10)
theorem t135020_ok : checkTreeNode 12 85 12 [1,3,0,7,6,11,0,5,9,8,2] [] [] t135020 = true := by
  decide +kernel
def t135019 : CertTree := (.conflictDup 2 5 7 11)
theorem t135019_ok : checkTreeNode 12 85 12 [1,3,11,7,6,0,0,5,9,8,2] [] [] t135019 = true := by
  decide +kernel
def t135018 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135018_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,0,5,9,8,2] [11] [] t135018 = true := by
  decide +kernel
def t135017 : CertTree := (.branch false t170172 [(2,t170173),(5,t170174)])
theorem t135017_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,9,5,11,8,2] [] [] t135017 = true := by
  dsimp only [t135017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170172_ok,t170173_ok,t170174_ok]
  decide +kernel
def t135016 : CertTree := (.branch false t170169 [(2,t170170),(8,t170171)])
theorem t135016_ok : checkTreeNode 12 85 12 [1,3,0,7,6,11,9,5,0,8,2] [] [] t135016 = true := by
  dsimp only [t135016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170169_ok,t170170_ok,t170171_ok]
  decide +kernel
def t135015 : CertTree := (.conflictDup 1 3 6 8)
theorem t135015_ok : checkTreeNode 12 85 12 [1,3,11,7,6,0,9,5,0,8,2] [] [] t135015 = true := by
  decide +kernel
def t135014 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135014_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,9,5,0,8,2] [11] [] t135014 = true := by
  decide +kernel
def t135013 : CertTree := (.branch false t170166 [(2,t170167),(6,t170168)])
theorem t135013_ok : checkTreeNode 12 85 12 [1,3,0,7,6,9,0,5,11,8,2] [] [] t135013 = true := by
  dsimp only [t135013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170166_ok,t170167_ok,t170168_ok]
  decide +kernel
def t135012 : CertTree := (.branch false t170163 [(2,t170164),(8,t170165)])
theorem t135012_ok : checkTreeNode 12 85 12 [1,3,0,7,6,9,11,5,0,8,2] [] [] t135012 = true := by
  dsimp only [t135012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170163_ok,t170164_ok,t170165_ok]
  decide +kernel
def t135011 : CertTree := (.conflictDup 0 3 4 6)
theorem t135011_ok : checkTreeNode 12 85 12 [1,3,11,7,6,9,0,5,0,8,2] [] [] t135011 = true := by
  decide +kernel
def t135010 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135010_ok : checkTreeNode 12 85 12 [1,3,0,7,6,9,0,5,0,8,2] [11] [] t135010 = true := by
  decide +kernel
def t135009 : CertTree := (.branch false t170160 [(2,t170161),(8,t170162)])
theorem t135009_ok : checkTreeNode 12 85 12 [1,3,0,7,6,8,10,5,0,9,2] [] [] t135009 = true := by
  dsimp only [t135009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170160_ok,t170161_ok,t170162_ok]
  decide +kernel
def t135008 : CertTree := (.branch false t170156 [(3,t170157),(6,t170158),(9,t170159)])
theorem t135008_ok : checkTreeNode 12 85 12 [1,3,7,0,6,9,0,5,8,0,2] [] [] t135008 = true := by
  dsimp only [t135008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170156_ok,t170157_ok,t170158_ok,t170159_ok]
  decide +kernel
def t96799 : CertTree := (.conflictDup 5 7 8 11)
theorem t96799_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,5,7,9,2] [] [] t96799 = true := by
  decide +kernel
def t96798 : CertTree := (.conflictDup 3 5 8 10)
theorem t96798_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,5,7,9,2] [] [] t96798 = true := by
  decide +kernel
def t96797 : CertTree := (.conflictDup 1 3 6 8)
theorem t96797_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,5,7,9,2] [] [] t96797 = true := by
  decide +kernel
def t96796 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96796_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,5,7,9,2] [10] [] t96796 = true := by
  decide +kernel
def t96795 : CertTree := (.conflictDup 5 7 8 11)
theorem t96795_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,10,5,7,9,2] [] [] t96795 = true := by
  decide +kernel
def t96794 : CertTree := (.conflictDup 3 5 8 10)
theorem t96794_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,0,5,7,9,2] [] [] t96794 = true := by
  decide +kernel
def t96793 : CertTree := (.conflictDup 0 3 4 6)
theorem t96793_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,0,5,7,9,2] [] [] t96793 = true := by
  decide +kernel
def t96792 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t96792_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,5,7,9,2] [10] [] t96792 = true := by
  decide +kernel
def t96791 : CertTree := (.conflictDup 7 9 9 11)
theorem t96791_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,5,7,10,2] [] [] t96791 = true := by
  decide +kernel
def t96790 : CertTree := (.conflictDup 3 5 6 8)
theorem t96790_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,10,5,7,0,2] [] [] t96790 = true := by
  decide +kernel
def t96789 : CertTree := (.conflictDup 0 3 4 6)
theorem t96789_ok : checkTreeNode 12 85 11 [1,3,10,9,6,8,0,5,7,0,2] [] [] t96789 = true := by
  decide +kernel
def t96788 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96788_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,5,7,0,2] [10] [] t96788 = true := by
  decide +kernel
def t96787 : CertTree := (.advance 9 11 t135051)
theorem t96787_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,10,5,7,9,2] [] [] t96787 = true := by
  dsimp only [t96787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135051_ok]
  decide +kernel
def t96786 : CertTree := (.conflictDup 4 6 8 10)
theorem t96786_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,0,5,7,9,2] [] [] t96786 = true := by
  decide +kernel
def t96785 : CertTree := (.conflictDup 2 4 8 11)
theorem t96785_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,0,5,7,9,2] [] [] t96785 = true := by
  decide +kernel
def t96784 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96784_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,5,7,9,2] [10] [] t96784 = true := by
  decide +kernel
def t96783 : CertTree := (.conflictDup 7 9 9 11)
theorem t96783_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,5,7,10,2] [] [] t96783 = true := by
  decide +kernel
def t96782 : CertTree := (.conflictDup 4 6 6 8)
theorem t96782_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,10,5,7,0,2] [] [] t96782 = true := by
  decide +kernel
def t96781 : CertTree := (.conflictDup 0 3 3 5)
theorem t96781_ok : checkTreeNode 12 85 11 [1,3,10,8,6,9,0,5,7,0,2] [] [] t96781 = true := by
  decide +kernel
def t96780 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96780_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,5,7,0,2] [10] [] t96780 = true := by
  decide +kernel
def t96779 : CertTree := (.branch false t135047 [(2,t135048),(3,t135049),(5,t135050)])
theorem t96779_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,7,5,9,8,2] [] [] t96779 = true := by
  dsimp only [t96779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135047_ok,t135048_ok,t135049_ok,t135050_ok]
  decide +kernel
def t96778 : CertTree := (.branch false t135043 [(2,t135044),(3,t135045),(8,t135046)])
theorem t96778_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,7,5,0,8,2] [] [] t96778 = true := by
  dsimp only [t96778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135043_ok,t135044_ok,t135045_ok,t135046_ok]
  decide +kernel
def t96777 : CertTree := (.branch false t135039 [(2,t135040),(5,t135041),(8,t135042)])
theorem t96777_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,7,5,0,8,2] [] [] t96777 = true := by
  dsimp only [t96777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135039_ok,t135040_ok,t135041_ok,t135042_ok]
  decide +kernel
def t96776 : CertTree := (.conflictDup 5 7 8 10)
theorem t96776_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,7,5,8,9,2] [] [] t96776 = true := by
  decide +kernel
def t96775 : CertTree := (.advance 9 11 t135038)
theorem t96775_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,7,5,8,9,2] [] [] t96775 = true := by
  dsimp only [t96775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135038_ok]
  decide +kernel
def t96774 : CertTree := (.conflictDup 1 3 7 9)
theorem t96774_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,7,5,8,9,2] [] [] t96774 = true := by
  decide +kernel
def t96773 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96773_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,7,5,8,9,2] [10] [] t96773 = true := by
  decide +kernel
def t96772 : CertTree := (.conflictDup 4 7 8 11)
theorem t96772_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,7,5,10,9,2] [] [] t96772 = true := by
  decide +kernel
def t96771 : CertTree := (.advance 9 11 t135037)
theorem t96771_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,7,5,0,9,2] [] [] t96771 = true := by
  dsimp only [t96771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135037_ok]
  decide +kernel
def t96770 : CertTree := (.conflictDup 0 3 4 6)
theorem t96770_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,7,5,0,9,2] [] [] t96770 = true := by
  decide +kernel
def t96769 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t96769_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,7,5,0,9,2] [10] [] t96769 = true := by
  decide +kernel
def t96768 : CertTree := (.advance 9 11 t135036)
theorem t96768_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,7,5,10,9,2] [] [] t96768 = true := by
  dsimp only [t96768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135036_ok]
  decide +kernel
def t96767 : CertTree := (.advance 9 11 t135035)
theorem t96767_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,7,5,0,9,2] [] [] t96767 = true := by
  dsimp only [t96767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135035_ok]
  decide +kernel
def t96766 : CertTree := (.conflictDup 0 3 3 5)
theorem t96766_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,7,5,0,9,2] [] [] t96766 = true := by
  decide +kernel
def t96765 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t96765_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,7,5,0,9,2] [10] [] t96765 = true := by
  decide +kernel
def t96764 : CertTree := (.branch false t135031 [(2,t135032),(3,t135033),(6,t135034)])
theorem t96764_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,0,5,9,8,2] [] [] t96764 = true := by
  dsimp only [t96764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135031_ok,t135032_ok,t135033_ok,t135034_ok]
  decide +kernel
def t96763 : CertTree := (.branch false t135027 [(2,t135028),(3,t135029),(8,t135030)])
theorem t96763_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,9,5,0,8,2] [] [] t96763 = true := by
  dsimp only [t96763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135027_ok,t135028_ok,t135029_ok,t135030_ok]
  decide +kernel
def t96762 : CertTree := (.branch false t135023 [(2,t135024),(6,t135025),(8,t135026)])
theorem t96762_ok : checkTreeNode 12 85 11 [1,3,0,9,6,7,0,5,0,8,2] [] [] t96762 = true := by
  dsimp only [t96762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135023_ok,t135024_ok,t135025_ok,t135026_ok]
  decide +kernel
def t96761 : CertTree := (.conflictDup 3 6 8 11)
theorem t96761_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,0,5,10,9,2] [] [] t96761 = true := by
  decide +kernel
def t96760 : CertTree := (.advance 9 11 t135022)
theorem t96760_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,10,5,0,9,2] [] [] t96760 = true := by
  dsimp only [t96760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135022_ok]
  decide +kernel
def t96759 : CertTree := (.conflictDup 1 3 4 6)
theorem t96759_ok : checkTreeNode 12 85 11 [1,3,10,8,6,7,0,5,0,9,2] [] [] t96759 = true := by
  decide +kernel
def t96758 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t96758_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,0,5,0,9,2] [10] [] t96758 = true := by
  decide +kernel
def t96757 : CertTree := (.conflictDup 0 3 9 11)
theorem t96757_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,0,5,9,10,2] [] [] t96757 = true := by
  decide +kernel
def t96756 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t96756_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,10,5,9,0,2] [] [] t96756 = true := by
  decide +kernel
def t96755 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t96755_ok : checkTreeNode 12 85 11 [1,3,8,10,6,7,0,5,9,0,2] [] [] t96755 = true := by
  decide +kernel
def t96754 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t96754_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,0,5,9,0,2] [10] [] t96754 = true := by
  decide +kernel
def t96753 : CertTree := (.branch false t135018 [(2,t135019),(5,t135020),(6,t135021)])
theorem t96753_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,0,5,9,8,2] [] [] t96753 = true := by
  dsimp only [t96753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135018_ok,t135019_ok,t135020_ok,t135021_ok]
  decide +kernel
def t96752 : CertTree := (.branch false t135014 [(2,t135015),(5,t135016),(8,t135017)])
theorem t96752_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,9,5,0,8,2] [] [] t96752 = true := by
  dsimp only [t96752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135014_ok,t135015_ok,t135016_ok,t135017_ok]
  decide +kernel
def t96751 : CertTree := (.branch false t135010 [(2,t135011),(6,t135012),(8,t135013)])
theorem t96751_ok : checkTreeNode 12 85 11 [1,3,0,7,6,9,0,5,0,8,2] [] [] t96751 = true := by
  dsimp only [t96751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135010_ok,t135011_ok,t135012_ok,t135013_ok]
  decide +kernel
def t96750 : CertTree := (.conflictDup 3 6 8 11)
theorem t96750_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,0,5,10,9,2] [] [] t96750 = true := by
  decide +kernel
def t96749 : CertTree := (.advance 9 11 t135009)
theorem t96749_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,10,5,0,9,2] [] [] t96749 = true := by
  dsimp only [t96749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135009_ok]
  decide +kernel
def t96748 : CertTree := (.conflictDup 0 3 4 6)
theorem t96748_ok : checkTreeNode 12 85 11 [1,3,10,7,6,8,0,5,0,9,2] [] [] t96748 = true := by
  decide +kernel
def t96747 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t96747_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,0,5,0,9,2] [10] [] t96747 = true := by
  decide +kernel
def t96746 : CertTree := (.advance 0 3 t135008)
theorem t96746_ok : checkTreeNode 12 85 11 [1,3,7,0,6,9,0,5,8,0,2] [] [] t96746 = true := by
  dsimp only [t96746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135008_ok]
  decide +kernel
def t59312 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t59312_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,9,5,7,8,2] [] [] t59312 = true := by
  decide +kernel
def t59311 : CertTree := (.conflictDup 4 6 8 10)
theorem t59311_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,0,5,7,8,2] [] [] t59311 = true := by
  decide +kernel
def t59310 : CertTree := (.conflictDup 3 5 8 10)
theorem t59310_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,0,5,7,8,2] [] [] t59310 = true := by
  decide +kernel
def t59309 : CertTree := (.conflictDup 1 3 7 9)
theorem t59309_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,0,5,7,8,2] [] [] t59309 = true := by
  decide +kernel
def t59308 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59308_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,5,7,8,2] [9] [] t59308 = true := by
  decide +kernel
def t59307 : CertTree := (.branch false t96796 [(2,t96797),(3,t96798),(5,t96799)])
theorem t59307_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,5,7,9,2] [] [] t59307 = true := by
  dsimp only [t59307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96796_ok,t96797_ok,t96798_ok,t96799_ok]
  decide +kernel
def t59306 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t59306_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,8,5,7,0,2] [] [] t59306 = true := by
  decide +kernel
def t59305 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t59305_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,8,5,7,0,2] [] [] t59305 = true := by
  decide +kernel
def t59304 : CertTree := (.conflictDup 1 3 7 9)
theorem t59304_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,8,5,7,0,2] [] [] t59304 = true := by
  decide +kernel
def t59303 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t59303_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,5,7,0,2] [9] [] t59303 = true := by
  decide +kernel
def t59302 : CertTree := (.branch false t96792 [(2,t96793),(3,t96794),(6,t96795)])
theorem t59302_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,5,7,9,2] [] [] t59302 = true := by
  dsimp only [t59302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96792_ok,t96793_ok,t96794_ok,t96795_ok]
  decide +kernel
def t59301 : CertTree := (.conflictDup 4 6 6 8)
theorem t59301_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,9,5,7,0,2] [] [] t59301 = true := by
  decide +kernel
def t59300 : CertTree := (.branch false t96788 [(2,t96789),(6,t96790),(9,t96791)])
theorem t59300_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,0,5,7,0,2] [] [] t59300 = true := by
  dsimp only [t59300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96788_ok,t96789_ok,t96790_ok,t96791_ok]
  decide +kernel
def t59299 : CertTree := (.conflictDup 1 3 7 9)
theorem t59299_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,0,5,7,0,2] [] [] t59299 = true := by
  decide +kernel
def t59298 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t59298_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,5,7,0,2] [9] [] t59298 = true := by
  decide +kernel
def t59297 : CertTree := (.branch false t96784 [(2,t96785),(5,t96786),(6,t96787)])
theorem t59297_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,5,7,9,2] [] [] t59297 = true := by
  dsimp only [t59297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96784_ok,t96785_ok,t96786_ok,t96787_ok]
  decide +kernel
def t59296 : CertTree := (.conflictDup 3 5 6 8)
theorem t59296_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,9,5,7,0,2] [] [] t59296 = true := by
  decide +kernel
def t59295 : CertTree := (.branch false t96780 [(2,t96781),(6,t96782),(9,t96783)])
theorem t59295_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,0,5,7,0,2] [] [] t59295 = true := by
  dsimp only [t59295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96780_ok,t96781_ok,t96782_ok,t96783_ok]
  decide +kernel
def t59294 : CertTree := (.conflictDup 1 3 7 9)
theorem t59294_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,0,5,7,0,2] [] [] t59294 = true := by
  decide +kernel
def t59293 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t59293_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,5,7,0,2] [9] [] t59293 = true := by
  decide +kernel
def t59292 : CertTree := (.advance 9 11 t96779)
theorem t59292_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,5,9,8,2] [] [] t59292 = true := by
  dsimp only [t59292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96779_ok]
  decide +kernel
def t59291 : CertTree := (.advance 9 11 t96778)
theorem t59291_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,7,5,0,8,2] [] [] t59291 = true := by
  dsimp only [t59291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96778_ok]
  decide +kernel
def t59290 : CertTree := (.advance 9 11 t96777)
theorem t59290_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,7,5,0,8,2] [] [] t59290 = true := by
  dsimp only [t59290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96777_ok]
  decide +kernel
def t59289 : CertTree := (.conflictDup 1 3 6 8)
theorem t59289_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,7,5,0,8,2] [] [] t59289 = true := by
  decide +kernel
def t59288 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59288_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,5,0,8,2] [9] [] t59288 = true := by
  decide +kernel
def t59287 : CertTree := (.branch false t96773 [(2,t96774),(3,t96775),(5,t96776)])
theorem t59287_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,5,8,9,2] [] [] t59287 = true := by
  dsimp only [t59287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96773_ok,t96774_ok,t96775_ok,t96776_ok]
  decide +kernel
def t59286 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t59286_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,7,5,8,0,2] [] [] t59286 = true := by
  decide +kernel
def t59285 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t59285_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,7,5,8,0,2] [] [] t59285 = true := by
  decide +kernel
def t59284 : CertTree := (.conflictDup 0 3 7 9)
theorem t59284_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,7,5,8,0,2] [] [] t59284 = true := by
  decide +kernel
def t59283 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t59283_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,5,8,0,2] [9] [] t59283 = true := by
  decide +kernel
def t59282 : CertTree := (.branch false t96769 [(2,t96770),(3,t96771),(8,t96772)])
theorem t59282_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,5,0,9,2] [] [] t59282 = true := by
  dsimp only [t59282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96769_ok,t96770_ok,t96771_ok,t96772_ok]
  decide +kernel
def t59281 : CertTree := (.conflictDup 4 6 7 9)
theorem t59281_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,5,9,0,2] [] [] t59281 = true := by
  decide +kernel
def t59280 : CertTree := (.conflictDup 3 5 5 7)
theorem t59280_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,7,5,0,0,2] [] [] t59280 = true := by
  decide +kernel
def t59279 : CertTree := (.conflictDup 1 3 6 8)
theorem t59279_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,7,5,0,0,2] [] [] t59279 = true := by
  decide +kernel
def t59278 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t59278_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,5,0,0,2] [9] [] t59278 = true := by
  decide +kernel
def t59277 : CertTree := (.branch false t96765 [(2,t96766),(5,t96767),(8,t96768)])
theorem t59277_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,5,0,9,2] [] [] t59277 = true := by
  dsimp only [t59277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96765_ok,t96766_ok,t96767_ok,t96768_ok]
  decide +kernel
def t59276 : CertTree := (.conflictDup 3 5 7 9)
theorem t59276_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,5,9,0,2] [] [] t59276 = true := by
  decide +kernel
def t59275 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t59275_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,7,5,0,0,2] [] [] t59275 = true := by
  decide +kernel
def t59274 : CertTree := (.conflictDup 1 3 6 8)
theorem t59274_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,7,5,0,0,2] [] [] t59274 = true := by
  decide +kernel
def t59273 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t59273_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,5,0,0,2] [9] [] t59273 = true := by
  decide +kernel
def t59272 : CertTree := (.advance 9 11 t96764)
theorem t59272_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,0,5,9,8,2] [] [] t59272 = true := by
  dsimp only [t59272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96764_ok]
  decide +kernel
def t59271 : CertTree := (.advance 9 11 t96763)
theorem t59271_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,9,5,0,8,2] [] [] t59271 = true := by
  dsimp only [t59271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96763_ok]
  decide +kernel
def t59270 : CertTree := (.advance 9 11 t96762)
theorem t59270_ok : checkTreeNode 12 85 10 [1,3,0,9,6,7,0,5,0,8,2] [] [] t59270 = true := by
  dsimp only [t59270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96762_ok]
  decide +kernel
def t59269 : CertTree := (.conflictDup 0 3 4 6)
theorem t59269_ok : checkTreeNode 12 85 10 [1,3,9,0,6,7,0,5,0,8,2] [] [] t59269 = true := by
  decide +kernel
def t59268 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t59268_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,0,5,0,8,2] [9] [] t59268 = true := by
  decide +kernel
def t59267 : CertTree := (.branch false t96758 [(2,t96759),(6,t96760),(8,t96761)])
theorem t59267_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,5,0,9,2] [] [] t59267 = true := by
  dsimp only [t59267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96758_ok,t96759_ok,t96760_ok,t96761_ok]
  decide +kernel
def t59266 : CertTree := (.conflictDup 3 5 7 9)
theorem t59266_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,5,9,0,2] [] [] t59266 = true := by
  decide +kernel
def t59265 : CertTree := (.conflictDup 3 5 6 8)
theorem t59265_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,9,5,0,0,2] [] [] t59265 = true := by
  decide +kernel
def t59264 : CertTree := (.conflictDup 0 3 4 6)
theorem t59264_ok : checkTreeNode 12 85 10 [1,3,9,8,6,7,0,5,0,0,2] [] [] t59264 = true := by
  decide +kernel
def t59263 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t59263_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,5,0,0,2] [9] [] t59263 = true := by
  decide +kernel
def t59262 : CertTree := (.conflictDup 1 3 9 11)
theorem t59262_ok : checkTreeNode 12 85 10 [1,3,8,0,6,7,0,5,0,9,2] [] [] t59262 = true := by
  decide +kernel
def t59261 : CertTree := (.branch false t96754 [(3,t96755),(6,t96756),(9,t96757)])
theorem t59261_ok : checkTreeNode 12 85 10 [1,3,8,0,6,7,0,5,9,0,2] [] [] t59261 = true := by
  dsimp only [t59261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96754_ok,t96755_ok,t96756_ok,t96757_ok]
  decide +kernel
def t59260 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t59260_ok : checkTreeNode 12 85 10 [1,3,8,0,6,7,9,5,0,0,2] [] [] t59260 = true := by
  decide +kernel
def t59259 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t59259_ok : checkTreeNode 12 85 10 [1,3,8,9,6,7,0,5,0,0,2] [] [] t59259 = true := by
  decide +kernel
def t59258 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t59258_ok : checkTreeNode 12 85 10 [1,3,8,0,6,7,0,5,0,0,2] [9] [] t59258 = true := by
  decide +kernel
def t59257 : CertTree := (.advance 9 11 t96753)
theorem t59257_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,0,5,9,8,2] [] [] t59257 = true := by
  dsimp only [t59257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96753_ok]
  decide +kernel
def t59256 : CertTree := (.advance 9 11 t96752)
theorem t59256_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,9,5,0,8,2] [] [] t59256 = true := by
  dsimp only [t59256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96752_ok]
  decide +kernel
def t59255 : CertTree := (.advance 9 11 t96751)
theorem t59255_ok : checkTreeNode 12 85 10 [1,3,0,7,6,9,0,5,0,8,2] [] [] t59255 = true := by
  dsimp only [t59255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96751_ok]
  decide +kernel
def t59254 : CertTree := (.conflictDup 0 3 3 5)
theorem t59254_ok : checkTreeNode 12 85 10 [1,3,9,7,6,0,0,5,0,8,2] [] [] t59254 = true := by
  decide +kernel
def t59253 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t59253_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,0,5,0,8,2] [9] [] t59253 = true := by
  decide +kernel
def t59252 : CertTree := (.branch false t96747 [(2,t96748),(6,t96749),(8,t96750)])
theorem t59252_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,5,0,9,2] [] [] t59252 = true := by
  dsimp only [t59252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96747_ok,t96748_ok,t96749_ok,t96750_ok]
  decide +kernel
def t59251 : CertTree := (.conflictDup 4 6 7 9)
theorem t59251_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,5,9,0,2] [] [] t59251 = true := by
  decide +kernel
def t59250 : CertTree := (.conflictDup 4 6 6 8)
theorem t59250_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,9,5,0,0,2] [] [] t59250 = true := by
  decide +kernel
def t59249 : CertTree := (.conflictDup 0 3 3 5)
theorem t59249_ok : checkTreeNode 12 85 10 [1,3,9,7,6,8,0,5,0,0,2] [] [] t59249 = true := by
  decide +kernel
def t59248 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t59248_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,5,0,0,2] [9] [] t59248 = true := by
  decide +kernel
def t59247 : CertTree := (.conflictDup 0 3 9 11)
theorem t59247_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,0,5,8,9,2] [] [] t59247 = true := by
  decide +kernel
def t59246 : CertTree := (.dual 9998 [(833,p 0x5cb5245a904c831468a41852082902),(2500,p 0x16a5063182108),(834,p 0x318c)] [])
theorem t59246_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,9,5,8,0,2] [] [] t59246 = true := by
  decide +kernel
def t59245 : CertTree := (.advance 1 3 t96746)
theorem t59245_ok : checkTreeNode 12 85 10 [1,3,7,0,6,9,0,5,8,0,2] [] [] t59245 = true := by
  dsimp only [t59245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96746_ok]
  decide +kernel
def t59244 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t59244_ok : checkTreeNode 12 85 10 [1,3,7,9,6,0,0,5,8,0,2] [] [] t59244 = true := by
  decide +kernel
def t59243 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t59243_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,0,5,8,0,2] [9] [] t59243 = true := by
  decide +kernel
def t59242 : CertTree := (.conflictDup 0 3 9 11)
theorem t59242_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,8,5,0,9,2] [] [] t59242 = true := by
  decide +kernel
def t59241 : CertTree := (.dual 9998 [(833,p 0x5cb5245a904c831468a41852082902),(2500,p 0x16a5063182108),(834,p 0x318c)] [])
theorem t59241_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,8,5,9,0,2] [] [] t59241 = true := by
  decide +kernel
def t59240 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t59240_ok : checkTreeNode 12 85 10 [1,3,7,0,6,9,8,5,0,0,2] [] [] t59240 = true := by
  decide +kernel
def t59239 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t59239_ok : checkTreeNode 12 85 10 [1,3,7,9,6,0,8,5,0,0,2] [] [] t59239 = true := by
  decide +kernel
def t59238 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t59238_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,8,5,0,0,2] [9] [] t59238 = true := by
  decide +kernel
def t59237 : CertTree := (.conflictDup 0 3 9 11)
theorem t59237_ok : checkTreeNode 12 85 10 [1,3,7,0,6,8,0,5,0,9,2] [] [] t59237 = true := by
  decide +kernel
def t59236 : CertTree := (.conflictDup 4 6 7 9)
theorem t59236_ok : checkTreeNode 12 85 10 [1,3,7,0,6,8,0,5,9,0,2] [] [] t59236 = true := by
  decide +kernel
def t59235 : CertTree := (.conflictDup 4 6 6 8)
theorem t59235_ok : checkTreeNode 12 85 10 [1,3,7,0,6,8,9,5,0,0,2] [] [] t59235 = true := by
  decide +kernel
def t59234 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t59234_ok : checkTreeNode 12 85 10 [1,3,7,9,6,8,0,5,0,0,2] [] [] t59234 = true := by
  decide +kernel
def t59233 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t59233_ok : checkTreeNode 12 85 10 [1,3,7,0,6,8,0,5,0,0,2] [9] [] t59233 = true := by
  decide +kernel
def t31410 : CertTree := (.branch false t59308 [(2,t59309),(3,t59310),(5,t59311),(6,t59312)])
theorem t31410_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,5,7,8,2] [] [] t31410 = true := by
  dsimp only [t31410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59308_ok,t59309_ok,t59310_ok,t59311_ok,t59312_ok]
  decide +kernel
def t31409 : CertTree := (.branch false t59303 [(2,t59304),(3,t59305),(5,t59306),(9,t59307)])
theorem t31409_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,5,7,0,2] [] [] t31409 = true := by
  dsimp only [t31409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59303_ok,t59304_ok,t59305_ok,t59306_ok,t59307_ok]
  decide +kernel
def t31408 : CertTree := (.branch false t59298 [(2,t59299),(3,t59300),(6,t59301),(9,t59302)])
theorem t31408_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,5,7,0,2] [] [] t31408 = true := by
  dsimp only [t31408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59298_ok,t59299_ok,t59300_ok,t59301_ok,t59302_ok]
  decide +kernel
def t31407 : CertTree := (.branch false t59293 [(2,t59294),(5,t59295),(6,t59296),(9,t59297)])
theorem t31407_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,5,7,0,2] [] [] t31407 = true := by
  dsimp only [t31407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59293_ok,t59294_ok,t59295_ok,t59296_ok,t59297_ok]
  decide +kernel
def t31406 : CertTree := (.conflictDup 0 3 7 9)
theorem t31406_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,5,7,0,2] [] [] t31406 = true := by
  decide +kernel
def t31405 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t31405_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,5,7,0,2] [8] [] t31405 = true := by
  decide +kernel
def t31404 : CertTree := (.branch false t59288 [(2,t59289),(3,t59290),(5,t59291),(8,t59292)])
theorem t31404_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,5,0,8,2] [] [] t31404 = true := by
  dsimp only [t31404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59288_ok,t59289_ok,t59290_ok,t59291_ok,t59292_ok]
  decide +kernel
def t31403 : CertTree := (.branch false t59283 [(2,t59284),(3,t59285),(5,t59286),(9,t59287)])
theorem t31403_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,5,8,0,2] [] [] t31403 = true := by
  dsimp only [t31403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59283_ok,t59284_ok,t59285_ok,t59286_ok,t59287_ok]
  decide +kernel
def t31402 : CertTree := (.branch false t59278 [(2,t59279),(3,t59280),(8,t59281),(9,t59282)])
theorem t31402_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,7,5,0,0,2] [] [] t31402 = true := by
  dsimp only [t31402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59278_ok,t59279_ok,t59280_ok,t59281_ok,t59282_ok]
  decide +kernel
def t31401 : CertTree := (.branch false t59273 [(2,t59274),(5,t59275),(8,t59276),(9,t59277)])
theorem t31401_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,7,5,0,0,2] [] [] t31401 = true := by
  dsimp only [t31401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59273_ok,t59274_ok,t59275_ok,t59276_ok,t59277_ok]
  decide +kernel
def t31400 : CertTree := (.conflictDup 0 3 6 8)
theorem t31400_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,7,5,0,0,2] [] [] t31400 = true := by
  decide +kernel
def t31399 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t31399_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,5,0,0,2] [8] [] t31399 = true := by
  decide +kernel
def t31398 : CertTree := (.branch false t59268 [(2,t59269),(3,t59270),(6,t59271),(8,t59272)])
theorem t31398_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,5,0,8,2] [] [] t31398 = true := by
  dsimp only [t31398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59268_ok,t59269_ok,t59270_ok,t59271_ok,t59272_ok]
  decide +kernel
def t31397 : CertTree := (.conflictDup 4 6 7 9)
theorem t31397_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,5,8,0,2] [] [] t31397 = true := by
  decide +kernel
def t31396 : CertTree := (.conflictDup 4 6 6 8)
theorem t31396_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,8,5,0,0,2] [] [] t31396 = true := by
  decide +kernel
def t31395 : CertTree := (.branch false t59263 [(2,t59264),(6,t59265),(8,t59266),(9,t59267)])
theorem t31395_ok : checkTreeNode 12 85 9 [1,3,0,8,6,7,0,5,0,0,2] [] [] t31395 = true := by
  dsimp only [t31395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59263_ok,t59264_ok,t59265_ok,t59266_ok,t59267_ok]
  decide +kernel
def t31394 : CertTree := (.branch false t59258 [(3,t59259),(6,t59260),(8,t59261),(9,t59262)])
theorem t31394_ok : checkTreeNode 12 85 9 [1,3,8,0,6,7,0,5,0,0,2] [] [] t31394 = true := by
  dsimp only [t31394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59258_ok,t59259_ok,t59260_ok,t59261_ok,t59262_ok]
  decide +kernel
def t31393 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t31393_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,5,0,0,2] [8] [] t31393 = true := by
  decide +kernel
def t31392 : CertTree := (.branch false t59253 [(2,t59254),(5,t59255),(6,t59256),(8,t59257)])
theorem t31392_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,5,0,8,2] [] [] t31392 = true := by
  dsimp only [t31392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59253_ok,t59254_ok,t59255_ok,t59256_ok,t59257_ok]
  decide +kernel
def t31391 : CertTree := (.conflictDup 3 5 7 9)
theorem t31391_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,5,8,0,2] [] [] t31391 = true := by
  decide +kernel
def t31390 : CertTree := (.conflictDup 3 5 6 8)
theorem t31390_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,8,5,0,0,2] [] [] t31390 = true := by
  decide +kernel
def t31389 : CertTree := (.branch false t59248 [(2,t59249),(6,t59250),(8,t59251),(9,t59252)])
theorem t31389_ok : checkTreeNode 12 85 9 [1,3,0,7,6,8,0,5,0,0,2] [] [] t31389 = true := by
  dsimp only [t31389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59248_ok,t59249_ok,t59250_ok,t59251_ok,t59252_ok]
  decide +kernel
def t31388 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t31388_ok : checkTreeNode 12 85 9 [1,3,8,7,6,0,0,5,0,0,2] [] [] t31388 = true := by
  decide +kernel
def t31387 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t31387_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,5,0,0,2] [8] [] t31387 = true := by
  decide +kernel
def t31386 : CertTree := (.conflictDup 1 3 9 11)
theorem t31386_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,0,5,0,8,2] [] [] t31386 = true := by
  decide +kernel
def t31385 : CertTree := (.branch false t59243 [(3,t59244),(5,t59245),(6,t59246),(9,t59247)])
theorem t31385_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,0,5,8,0,2] [] [] t31385 = true := by
  dsimp only [t31385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59243_ok,t59244_ok,t59245_ok,t59246_ok,t59247_ok]
  decide +kernel
def t31384 : CertTree := (.branch false t59238 [(3,t59239),(5,t59240),(8,t59241),(9,t59242)])
theorem t31384_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,8,5,0,0,2] [] [] t31384 = true := by
  dsimp only [t31384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59238_ok,t59239_ok,t59240_ok,t59241_ok,t59242_ok]
  decide +kernel
def t31383 : CertTree := (.branch false t59233 [(3,t59234),(6,t59235),(8,t59236),(9,t59237)])
theorem t31383_ok : checkTreeNode 12 85 9 [1,3,7,0,6,8,0,5,0,0,2] [] [] t31383 = true := by
  dsimp only [t31383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59233_ok,t59234_ok,t59235_ok,t59236_ok,t59237_ok]
  decide +kernel
def t31382 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t31382_ok : checkTreeNode 12 85 9 [1,3,7,8,6,0,0,5,0,0,2] [] [] t31382 = true := by
  decide +kernel
def t31381 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t31381_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,0,5,0,0,2] [8] [] t31381 = true := by
  decide +kernel
def t15643 : CertTree := (.branch false t31405 [(2,t31406),(3,t31407),(5,t31408),(6,t31409),(9,t31410)])
theorem t15643_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,5,7,0,2] [] [] t15643 = true := by
  dsimp only [t15643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31405_ok,t31406_ok,t31407_ok,t31408_ok,t31409_ok,t31410_ok]
  decide +kernel
def t15642 : CertTree := (.branch false t31399 [(2,t31400),(3,t31401),(5,t31402),(8,t31403),(9,t31404)])
theorem t15642_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,7,5,0,0,2] [] [] t15642 = true := by
  dsimp only [t15642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31399_ok,t31400_ok,t31401_ok,t31402_ok,t31403_ok,t31404_ok]
  decide +kernel
def t15641 : CertTree := (.branch false t31393 [(2,t31394),(3,t31395),(6,t31396),(8,t31397),(9,t31398)])
theorem t15641_ok : checkTreeNode 12 85 8 [1,3,0,0,6,7,0,5,0,0,2] [] [] t15641 = true := by
  dsimp only [t15641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31393_ok,t31394_ok,t31395_ok,t31396_ok,t31397_ok,t31398_ok]
  decide +kernel
def t15640 : CertTree := (.branch false t31387 [(2,t31388),(5,t31389),(6,t31390),(8,t31391),(9,t31392)])
theorem t15640_ok : checkTreeNode 12 85 8 [1,3,0,7,6,0,0,5,0,0,2] [] [] t15640 = true := by
  dsimp only [t15640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31387_ok,t31388_ok,t31389_ok,t31390_ok,t31391_ok,t31392_ok]
  decide +kernel
def t15639 : CertTree := (.branch false t31381 [(3,t31382),(5,t31383),(6,t31384),(8,t31385),(9,t31386)])
theorem t15639_ok : checkTreeNode 12 85 8 [1,3,7,0,6,0,0,5,0,0,2] [] [] t15639 = true := by
  dsimp only [t15639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31381_ok,t31382_ok,t31383_ok,t31384_ok,t31385_ok,t31386_ok]
  decide +kernel
end Pure12L85
