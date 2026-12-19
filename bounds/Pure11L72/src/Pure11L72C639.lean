import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228487 : CertTree := (.conflictDup 0 3 7 9)
theorem t228487_ok : checkTreeNode 11 72 17 [1,2,16,8,7,5,9,13,6,4] [11] [] t228487 = true := by
  decide +kernel
def t228486 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228486_ok : checkTreeNode 11 72 17 [1,2,0,8,7,5,9,13,6,4] [16,11] [] t228486 = true := by
  decide +kernel
def t225874 : CertTree := (.conflictDup 2 4 7 10)
theorem t225874_ok : checkTreeNode 11 72 16 [1,2,15,8,9,5,7,13,6,4] [11] [] t225874 = true := by
  decide +kernel
def t225873 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225873_ok : checkTreeNode 11 72 16 [1,2,0,8,9,5,7,13,6,4] [15,11] [] t225873 = true := by
  decide +kernel
def t225872 : CertTree := (.branch false t228486 [(2,t228487)])
theorem t225872_ok : checkTreeNode 11 72 16 [1,2,0,8,7,5,9,13,6,4] [11] [] t225872 = true := by
  dsimp only [t225872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228486_ok,t228487_ok]
  decide +kernel
def t225871 : CertTree := (.conflictDup 4 6 7 9)
theorem t225871_ok : checkTreeNode 11 72 16 [1,2,9,7,15,5,8,14,6,4] [] [] t225871 = true := by
  decide +kernel
def t225870 : CertTree := (.dual 1 [] [])
theorem t225870_ok : checkTreeNode 11 72 16 [1,2,9,7,0,5,8,14,6,4] [15] [] t225870 = true := by
  decide +kernel
def t220457 : CertTree := (.conflictDup 4 7 7 9)
theorem t220457_ok : checkTreeNode 11 72 15 [1,2,0,9,8,5,7,14,6,4] [11] [] t220457 = true := by
  decide +kernel
def t220456 : CertTree := (.conflictDup 0 3 3 5)
theorem t220456_ok : checkTreeNode 11 72 15 [1,2,14,9,8,5,7,0,6,4] [11] [] t220456 = true := by
  decide +kernel
def t220455 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220455_ok : checkTreeNode 11 72 15 [1,2,0,9,8,5,7,0,6,4] [14,11] [] t220455 = true := by
  decide +kernel
def t220454 : CertTree := (.branch false t225873 [(2,t225874)])
theorem t220454_ok : checkTreeNode 11 72 15 [1,2,0,8,9,5,7,13,6,4] [11] [] t220454 = true := by
  dsimp only [t220454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225873_ok,t225874_ok]
  decide +kernel
def t220453 : CertTree := (.conflictDup 4 7 7 9)
theorem t220453_ok : checkTreeNode 11 72 15 [1,2,0,9,7,5,8,14,6,4] [11] [] t220453 = true := by
  decide +kernel
def t220452 : CertTree := (.conflictDup 1 3 3 5)
theorem t220452_ok : checkTreeNode 11 72 15 [1,2,14,9,7,5,8,0,6,4] [11] [] t220452 = true := by
  decide +kernel
def t220451 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220451_ok : checkTreeNode 11 72 15 [1,2,0,9,7,5,8,0,6,4] [14,11] [] t220451 = true := by
  decide +kernel
def t220450 : CertTree := (.advance 3 5 t225872)
theorem t220450_ok : checkTreeNode 11 72 15 [1,2,0,8,7,5,9,13,6,4] [11] [] t220450 = true := by
  dsimp only [t220450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225872_ok]
  decide +kernel
def t220449 : CertTree := (.branch false t225870 [(4,t225871)])
theorem t220449_ok : checkTreeNode 11 72 15 [1,2,9,7,0,5,8,14,6,4] [] [] t220449 = true := by
  dsimp only [t220449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225870_ok,t225871_ok]
  decide +kernel
def t220448 : CertTree := (.conflictDup 0 4 4 6)
theorem t220448_ok : checkTreeNode 11 72 15 [1,2,9,7,14,5,8,0,6,4] [] [] t220448 = true := by
  decide +kernel
def t220447 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t220447_ok : checkTreeNode 11 72 15 [1,2,9,7,0,5,8,0,6,4] [14] [] t220447 = true := by
  decide +kernel
def t207962 : CertTree := (.conflictDup 1 4 7 9)
theorem t207962_ok : checkTreeNode 11 72 14 [1,2,6,13,7,12,5,11,10,4] [] [] t207962 = true := by
  decide +kernel
def t207961 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207961_ok : checkTreeNode 11 72 14 [1,2,6,0,7,12,5,11,10,4] [13] [] t207961 = true := by
  decide +kernel
def t207960 : CertTree := (.conflictDup 2 5 7 10)
theorem t207960_ok : checkTreeNode 11 72 14 [1,2,6,13,7,11,5,12,10,4] [] [] t207960 = true := by
  decide +kernel
def t207959 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207959_ok : checkTreeNode 11 72 14 [1,2,6,0,7,11,5,12,10,4] [13] [] t207959 = true := by
  decide +kernel
def t207958 : CertTree := (.conflictDup 4 6 8 10)
theorem t207958_ok : checkTreeNode 11 72 14 [1,2,6,12,7,10,5,11,13,4] [] [] t207958 = true := by
  decide +kernel
def t207957 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t207957_ok : checkTreeNode 11 72 14 [1,2,6,12,7,10,5,11,0,4] [13] [] t207957 = true := by
  decide +kernel
def t207956 : CertTree := (.branch false t220455 [(2,t220456),(7,t220457)])
theorem t207956_ok : checkTreeNode 11 72 14 [1,2,0,9,8,5,7,0,6,4] [11] [] t207956 = true := by
  dsimp only [t207956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220455_ok,t220456_ok,t220457_ok]
  decide +kernel
def t207955 : CertTree := (.advance 4 6 t220454)
theorem t207955_ok : checkTreeNode 11 72 14 [1,2,0,8,9,5,7,13,6,4] [11] [] t207955 = true := by
  dsimp only [t207955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220454_ok]
  decide +kernel
def t207954 : CertTree := (.conflictDup 2 4 4 7)
theorem t207954_ok : checkTreeNode 11 72 14 [1,2,13,8,9,5,7,0,6,4] [11] [] t207954 = true := by
  decide +kernel
def t207953 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207953_ok : checkTreeNode 11 72 14 [1,2,0,8,9,5,7,0,6,4] [13,11] [] t207953 = true := by
  decide +kernel
def t207952 : CertTree := (.branch false t220451 [(2,t220452),(7,t220453)])
theorem t207952_ok : checkTreeNode 11 72 14 [1,2,0,9,7,5,8,0,6,4] [11] [] t207952 = true := by
  dsimp only [t207952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220451_ok,t220452_ok,t220453_ok]
  decide +kernel
def t207951 : CertTree := (.advance 5 7 t220450)
theorem t207951_ok : checkTreeNode 11 72 14 [1,2,0,8,7,5,9,13,6,4] [11] [] t207951 = true := by
  dsimp only [t207951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220450_ok]
  decide +kernel
def t207950 : CertTree := (.conflictDup 2 4 4 7)
theorem t207950_ok : checkTreeNode 11 72 14 [1,2,13,8,7,5,9,0,6,4] [11] [] t207950 = true := by
  decide +kernel
def t207949 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207949_ok : checkTreeNode 11 72 14 [1,2,0,8,7,5,9,0,6,4] [13,11] [] t207949 = true := by
  decide +kernel
def t207948 : CertTree := (.branch false t220447 [(4,t220448),(7,t220449)])
theorem t207948_ok : checkTreeNode 11 72 14 [1,2,9,7,0,5,8,0,6,4] [] [] t207948 = true := by
  dsimp only [t207948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220447_ok,t220448_ok,t220449_ok]
  decide +kernel
def t184211 : CertTree := (.branch false t207961 [(3,t207962)])
theorem t184211_ok : checkTreeNode 11 72 13 [1,2,6,0,7,12,5,11,10,4] [] [] t184211 = true := by
  dsimp only [t184211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207961_ok,t207962_ok]
  decide +kernel
def t184210 : CertTree := (.conflictDup 2 5 7 10)
theorem t184210_ok : checkTreeNode 11 72 13 [1,2,6,12,7,0,5,11,10,4] [] [] t184210 = true := by
  decide +kernel
def t184209 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184209_ok : checkTreeNode 11 72 13 [1,2,6,0,7,0,5,11,10,4] [12] [] t184209 = true := by
  decide +kernel
def t184208 : CertTree := (.branch false t207959 [(3,t207960)])
theorem t184208_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,5,12,10,4] [] [] t184208 = true := by
  dsimp only [t184208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207959_ok,t207960_ok]
  decide +kernel
def t184207 : CertTree := (.conflictDup 2 4 4 6)
theorem t184207_ok : checkTreeNode 11 72 13 [1,2,6,12,7,11,5,0,10,4] [] [] t184207 = true := by
  decide +kernel
def t184206 : CertTree := (.dual 1 [] [])
theorem t184206_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,5,0,10,4] [12] [] t184206 = true := by
  decide +kernel
def t184205 : CertTree := (.conflictDup 1 5 7 10)
theorem t184205_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,5,12,10,4] [] [] t184205 = true := by
  decide +kernel
def t184204 : CertTree := (.conflictDup 2 4 5 7)
theorem t184204_ok : checkTreeNode 11 72 13 [1,2,6,11,7,12,5,0,10,4] [] [] t184204 = true := by
  decide +kernel
def t184203 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t184203_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,5,0,10,4] [12] [] t184203 = true := by
  decide +kernel
def t184202 : CertTree := (.conflictDup 5 7 8 10)
theorem t184202_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,5,10,12,4] [] [] t184202 = true := by
  decide +kernel
def t184201 : CertTree := (.conflictDup 2 4 4 6)
theorem t184201_ok : checkTreeNode 11 72 13 [1,2,6,12,7,11,5,10,0,4] [] [] t184201 = true := by
  decide +kernel
def t184200 : CertTree := (.dual 1 [] [])
theorem t184200_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,5,10,0,4] [12] [] t184200 = true := by
  decide +kernel
def t184199 : CertTree := (.conflictDup 1 5 7 10)
theorem t184199_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,5,10,12,4] [] [] t184199 = true := by
  decide +kernel
def t184198 : CertTree := (.conflictDup 0 5 5 8)
theorem t184198_ok : checkTreeNode 11 72 13 [1,2,6,11,7,12,5,10,0,4] [] [] t184198 = true := by
  decide +kernel
def t184197 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t184197_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,5,10,0,4] [12] [] t184197 = true := by
  decide +kernel
def t184196 : CertTree := (.conflictDup 6 8 8 10)
theorem t184196_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,5,11,12,4] [] [] t184196 = true := by
  decide +kernel
def t184195 : CertTree := (.branch false t207957 [(8,t207958)])
theorem t184195_ok : checkTreeNode 11 72 13 [1,2,6,12,7,10,5,11,0,4] [] [] t184195 = true := by
  dsimp only [t184195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207957_ok,t207958_ok]
  decide +kernel
def t184194 : CertTree := (.dual 1 [] [])
theorem t184194_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,5,11,0,4] [12] [] t184194 = true := by
  decide +kernel
def t184193 : CertTree := (.conflictDup 2 5 7 9)
theorem t184193_ok : checkTreeNode 11 72 13 [1,2,6,10,7,0,5,12,11,4] [] [] t184193 = true := by
  decide +kernel
def t184192 : CertTree := (.conflictDup 3 5 5 7)
theorem t184192_ok : checkTreeNode 11 72 13 [1,2,6,10,7,12,5,0,11,4] [] [] t184192 = true := by
  decide +kernel
def t184191 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t184191_ok : checkTreeNode 11 72 13 [1,2,6,10,7,0,5,0,11,4] [12] [] t184191 = true := by
  decide +kernel
def t184190 : CertTree := (.advance 4 6 t207956)
theorem t184190_ok : checkTreeNode 11 72 13 [1,2,0,9,8,5,7,0,6,4] [11] [] t184190 = true := by
  dsimp only [t184190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207956_ok]
  decide +kernel
def t184189 : CertTree := (.branch false t207953 [(2,t207954),(7,t207955)])
theorem t184189_ok : checkTreeNode 11 72 13 [1,2,0,8,9,5,7,0,6,4] [11] [] t184189 = true := by
  dsimp only [t184189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207953_ok,t207954_ok,t207955_ok]
  decide +kernel
def t184188 : CertTree := (.advance 5 7 t207952)
theorem t184188_ok : checkTreeNode 11 72 13 [1,2,0,9,7,5,8,0,6,4] [11] [] t184188 = true := by
  dsimp only [t184188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207952_ok]
  decide +kernel
def t184187 : CertTree := (.branch false t207949 [(2,t207950),(7,t207951)])
theorem t184187_ok : checkTreeNode 11 72 13 [1,2,0,8,7,5,9,0,6,4] [11] [] t184187 = true := by
  dsimp only [t184187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207949_ok,t207950_ok,t207951_ok]
  decide +kernel
def t184186 : CertTree := (.conflictDup 4 7 7 10)
theorem t184186_ok : checkTreeNode 11 72 13 [1,2,0,7,9,5,8,12,6,4] [11] [] t184186 = true := by
  decide +kernel
def t184185 : CertTree := (.conflictDup 0 4 4 7)
theorem t184185_ok : checkTreeNode 11 72 13 [1,2,12,7,9,5,8,0,6,4] [11] [] t184185 = true := by
  decide +kernel
def t184184 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184184_ok : checkTreeNode 11 72 13 [1,2,0,7,9,5,8,0,6,4] [12,11] [] t184184 = true := by
  decide +kernel
def t184183 : CertTree := (.advance 5 7 t207948)
theorem t184183_ok : checkTreeNode 11 72 13 [1,2,9,7,0,5,8,0,6,4] [] [] t184183 = true := by
  dsimp only [t184183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207948_ok]
  decide +kernel
def t184182 : CertTree := (.conflictDup 4 7 7 10)
theorem t184182_ok : checkTreeNode 11 72 13 [1,2,0,7,8,5,9,12,6,4] [11] [] t184182 = true := by
  decide +kernel
def t184181 : CertTree := (.conflictDup 1 3 5 7)
theorem t184181_ok : checkTreeNode 11 72 13 [1,2,12,7,8,5,9,0,6,4] [11] [] t184181 = true := by
  decide +kernel
def t184180 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184180_ok : checkTreeNode 11 72 13 [1,2,0,7,8,5,9,0,6,4] [12,11] [] t184180 = true := by
  decide +kernel
def t152143 : CertTree := (.conflictDup 1 3 8 10)
theorem t152143_ok : checkTreeNode 11 72 12 [1,2,11,6,8,10,5,7,9,4] [] [] t152143 = true := by
  decide +kernel
def t152142 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t152142_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,5,7,9,4] [11] [] t152142 = true := by
  decide +kernel
def t152141 : CertTree := (.branch false t184209 [(3,t184210),(5,t184211)])
theorem t152141_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,5,11,10,4] [] [] t152141 = true := by
  dsimp only [t152141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184209_ok,t184210_ok,t184211_ok]
  decide +kernel
def t152140 : CertTree := (.branch false t184206 [(3,t184207),(7,t184208)])
theorem t152140_ok : checkTreeNode 11 72 12 [1,2,6,0,7,11,5,0,10,4] [] [] t152140 = true := by
  dsimp only [t152140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184206_ok,t184207_ok,t184208_ok]
  decide +kernel
def t152139 : CertTree := (.branch false t184203 [(5,t184204),(7,t184205)])
theorem t152139_ok : checkTreeNode 11 72 12 [1,2,6,11,7,0,5,0,10,4] [] [] t152139 = true := by
  dsimp only [t152139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184203_ok,t184204_ok,t184205_ok]
  decide +kernel
def t152138 : CertTree := (.dual 2 [(1,p 0x421018c6122106),(1,p 0x8420318c)] [])
theorem t152138_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,5,0,10,4] [11] [] t152138 = true := by
  decide +kernel
def t152137 : CertTree := (.conflictDup 6 8 8 10)
theorem t152137_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,5,10,11,4] [] [] t152137 = true := by
  decide +kernel
def t152136 : CertTree := (.branch false t184200 [(3,t184201),(8,t184202)])
theorem t152136_ok : checkTreeNode 11 72 12 [1,2,6,0,7,11,5,10,0,4] [] [] t152136 = true := by
  dsimp only [t152136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184200_ok,t184201_ok,t184202_ok]
  decide +kernel
def t152135 : CertTree := (.branch false t184197 [(5,t184198),(8,t184199)])
theorem t152135_ok : checkTreeNode 11 72 12 [1,2,6,11,7,0,5,10,0,4] [] [] t152135 = true := by
  dsimp only [t152135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184197_ok,t184198_ok,t184199_ok]
  decide +kernel
def t152134 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152134_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,5,10,0,4] [11] [] t152134 = true := by
  decide +kernel
def t152133 : CertTree := (.conflictDup 5 7 8 10)
theorem t152133_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,5,0,11,4] [] [] t152133 = true := by
  decide +kernel
def t152132 : CertTree := (.branch false t184194 [(3,t184195),(8,t184196)])
theorem t152132_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,5,11,0,4] [] [] t152132 = true := by
  dsimp only [t152132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184194_ok,t184195_ok,t184196_ok]
  decide +kernel
def t152131 : CertTree := (.conflictDup 2 4 4 6)
theorem t152131_ok : checkTreeNode 11 72 12 [1,2,6,11,7,10,5,0,0,4] [] [] t152131 = true := by
  decide +kernel
def t152130 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t152130_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,5,0,0,4] [11] [] t152130 = true := by
  decide +kernel
def t152129 : CertTree := (.branch false t184191 [(5,t184192),(7,t184193)])
theorem t152129_ok : checkTreeNode 11 72 12 [1,2,6,10,7,0,5,0,11,4] [] [] t152129 = true := by
  dsimp only [t152129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184191_ok,t184192_ok,t184193_ok]
  decide +kernel
def t152128 : CertTree := (.conflictDup 2 4 6 8)
theorem t152128_ok : checkTreeNode 11 72 12 [1,2,6,10,7,0,5,11,0,4] [] [] t152128 = true := by
  decide +kernel
def t152127 : CertTree := (.conflictDup 2 4 5 7)
theorem t152127_ok : checkTreeNode 11 72 12 [1,2,6,10,7,11,5,0,0,4] [] [] t152127 = true := by
  decide +kernel
def t152126 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t152126_ok : checkTreeNode 11 72 12 [1,2,6,10,7,0,5,0,0,4] [11] [] t152126 = true := by
  decide +kernel
def t152125 : CertTree := (.conflictDup 4 6 6 8)
theorem t152125_ok : checkTreeNode 11 72 12 [1,2,0,8,11,5,9,7,6,4] [] [] t152125 = true := by
  decide +kernel
def t152124 : CertTree := (.conflictDup 1 3 7 9)
theorem t152124_ok : checkTreeNode 11 72 12 [1,2,11,8,0,5,9,7,6,4] [] [] t152124 = true := by
  decide +kernel
def t152123 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t152123_ok : checkTreeNode 11 72 12 [1,2,0,8,0,5,9,7,6,4] [11] [] t152123 = true := by
  decide +kernel
def t152122 : CertTree := (.conflictDup 3 6 6 10)
theorem t152122_ok : checkTreeNode 11 72 12 [1,2,0,9,11,5,7,8,6,4] [] [] t152122 = true := by
  decide +kernel
def t152121 : CertTree := (.conflictDup 0 3 7 9)
theorem t152121_ok : checkTreeNode 11 72 12 [1,2,11,9,0,5,7,8,6,4] [] [] t152121 = true := by
  decide +kernel
def t152120 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t152120_ok : checkTreeNode 11 72 12 [1,2,0,9,0,5,7,8,6,4] [11] [] t152120 = true := by
  decide +kernel
def t152119 : CertTree := (.conflictDup 3 5 7 10)
theorem t152119_ok : checkTreeNode 11 72 12 [1,2,0,11,8,5,7,9,6,4] [] [] t152119 = true := by
  decide +kernel
def t152118 : CertTree := (.conflictDup 1 3 4 6)
theorem t152118_ok : checkTreeNode 11 72 12 [1,2,11,0,8,5,7,9,6,4] [] [] t152118 = true := by
  decide +kernel
def t152117 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t152117_ok : checkTreeNode 11 72 12 [1,2,0,0,8,5,7,9,6,4] [11] [] t152117 = true := by
  decide +kernel
def t152116 : CertTree := (.conflictDup 3 5 7 9)
theorem t152116_ok : checkTreeNode 11 72 12 [1,2,0,9,8,5,7,11,6,4] [] [] t152116 = true := by
  decide +kernel
def t152115 : CertTree := (.conflictDup 2 4 4 7)
theorem t152115_ok : checkTreeNode 11 72 12 [1,2,11,9,8,5,7,0,6,4] [] [] t152115 = true := by
  decide +kernel
def t152114 : CertTree := (.advance 5 7 t184190)
theorem t152114_ok : checkTreeNode 11 72 12 [1,2,0,9,8,5,7,0,6,4] [11] [] t152114 = true := by
  dsimp only [t152114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184190_ok]
  decide +kernel
def t152113 : CertTree := (.conflictDup 3 5 7 10)
theorem t152113_ok : checkTreeNode 11 72 12 [1,2,0,8,11,5,7,9,6,4] [] [] t152113 = true := by
  decide +kernel
def t152112 : CertTree := (.conflictDup 2 4 7 10)
theorem t152112_ok : checkTreeNode 11 72 12 [1,2,11,8,0,5,7,9,6,4] [] [] t152112 = true := by
  decide +kernel
def t152111 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t152111_ok : checkTreeNode 11 72 12 [1,2,0,8,0,5,7,9,6,4] [11] [] t152111 = true := by
  decide +kernel
def t152110 : CertTree := (.conflictDup 4 7 7 10)
theorem t152110_ok : checkTreeNode 11 72 12 [1,2,0,8,9,5,7,11,6,4] [] [] t152110 = true := by
  decide +kernel
def t152109 : CertTree := (.conflictDup 1 4 4 7)
theorem t152109_ok : checkTreeNode 11 72 12 [1,2,11,8,9,5,7,0,6,4] [] [] t152109 = true := by
  decide +kernel
def t152108 : CertTree := (.advance 5 7 t184189)
theorem t152108_ok : checkTreeNode 11 72 12 [1,2,0,8,9,5,7,0,6,4] [11] [] t152108 = true := by
  dsimp only [t152108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184189_ok]
  decide +kernel
def t152107 : CertTree := (.conflictDup 3 5 5 7)
theorem t152107_ok : checkTreeNode 11 72 12 [1,2,0,9,7,5,11,8,6,4] [] [] t152107 = true := by
  decide +kernel
def t152106 : CertTree := (.conflictDup 0 3 7 9)
theorem t152106_ok : checkTreeNode 11 72 12 [1,2,11,9,7,5,0,8,6,4] [] [] t152106 = true := by
  decide +kernel
def t152105 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t152105_ok : checkTreeNode 11 72 12 [1,2,0,9,7,5,0,8,6,4] [11] [] t152105 = true := by
  decide +kernel
def t152104 : CertTree := (.conflictDup 3 6 6 9)
theorem t152104_ok : checkTreeNode 11 72 12 [1,2,0,11,7,5,8,9,6,4] [] [] t152104 = true := by
  decide +kernel
def t152103 : CertTree := (.conflictDup 1 3 5 7)
theorem t152103_ok : checkTreeNode 11 72 12 [1,2,11,0,7,5,8,9,6,4] [] [] t152103 = true := by
  decide +kernel
def t152102 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t152102_ok : checkTreeNode 11 72 12 [1,2,0,0,7,5,8,9,6,4] [11] [] t152102 = true := by
  decide +kernel
def t152101 : CertTree := (.conflictDup 3 6 7 10)
theorem t152101_ok : checkTreeNode 11 72 12 [1,2,0,9,7,5,8,11,6,4] [] [] t152101 = true := by
  decide +kernel
def t152100 : CertTree := (.conflictDup 1 3 5 7)
theorem t152100_ok : checkTreeNode 11 72 12 [1,2,11,9,7,5,8,0,6,4] [] [] t152100 = true := by
  decide +kernel
def t152099 : CertTree := (.advance 4 6 t184188)
theorem t152099_ok : checkTreeNode 11 72 12 [1,2,0,9,7,5,8,0,6,4] [11] [] t152099 = true := by
  dsimp only [t152099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184188_ok]
  decide +kernel
def t152098 : CertTree := (.conflictDup 4 7 7 10)
theorem t152098_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,9,11,6,4] [] [] t152098 = true := by
  decide +kernel
def t152097 : CertTree := (.conflictDup 0 3 5 7)
theorem t152097_ok : checkTreeNode 11 72 12 [1,2,11,8,7,5,9,0,6,4] [] [] t152097 = true := by
  decide +kernel
def t152096 : CertTree := (.advance 4 6 t184187)
theorem t152096_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,9,0,6,4] [11] [] t152096 = true := by
  dsimp only [t152096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184187_ok]
  decide +kernel
def t152095 : CertTree := (.conflictDup 3 6 6 9)
theorem t152095_ok : checkTreeNode 11 72 12 [1,2,0,7,11,5,8,9,6,4] [] [] t152095 = true := by
  decide +kernel
def t152094 : CertTree := (.conflictDup 1 3 5 7)
theorem t152094_ok : checkTreeNode 11 72 12 [1,2,11,7,0,5,8,9,6,4] [] [] t152094 = true := by
  decide +kernel
def t152093 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t152093_ok : checkTreeNode 11 72 12 [1,2,0,7,0,5,8,9,6,4] [11] [] t152093 = true := by
  decide +kernel
def t152092 : CertTree := (.conflictDup 3 6 7 10)
theorem t152092_ok : checkTreeNode 11 72 12 [1,2,0,7,9,5,8,11,6,4] [] [] t152092 = true := by
  decide +kernel
def t152091 : CertTree := (.conflictDup 1 3 5 7)
theorem t152091_ok : checkTreeNode 11 72 12 [1,2,11,7,9,5,8,0,6,4] [] [] t152091 = true := by
  decide +kernel
def t152090 : CertTree := (.branch false t184184 [(2,t184185),(7,t184186)])
theorem t152090_ok : checkTreeNode 11 72 12 [1,2,0,7,9,5,8,0,6,4] [11] [] t152090 = true := by
  dsimp only [t152090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184184_ok,t184185_ok,t184186_ok]
  decide +kernel
def t152089 : CertTree := (.advance 0 3 t184183)
theorem t152089_ok : checkTreeNode 11 72 12 [1,2,9,7,0,5,8,0,6,4] [] [] t152089 = true := by
  dsimp only [t152089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184183_ok]
  decide +kernel
def t152088 : CertTree := (.conflictDup 3 6 6 8)
theorem t152088_ok : checkTreeNode 11 72 12 [1,2,0,7,8,5,9,11,6,4] [] [] t152088 = true := by
  decide +kernel
def t152087 : CertTree := (.conflictDup 0 3 5 7)
theorem t152087_ok : checkTreeNode 11 72 12 [1,2,11,7,8,5,9,0,6,4] [] [] t152087 = true := by
  decide +kernel
def t152086 : CertTree := (.branch false t184180 [(2,t184181),(7,t184182)])
theorem t152086_ok : checkTreeNode 11 72 12 [1,2,0,7,8,5,9,0,6,4] [11] [] t152086 = true := by
  dsimp only [t152086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184180_ok,t184181_ok,t184182_ok]
  decide +kernel
def t114019 : CertTree := (.conflictDup 4 6 7 10)
theorem t114019_ok : checkTreeNode 11 72 11 [1,2,0,6,10,9,5,8,7,4] [] [] t114019 = true := by
  decide +kernel
def t114018 : CertTree := (.conflictDup 0 4 7 10)
theorem t114018_ok : checkTreeNode 11 72 11 [1,2,10,6,0,9,5,8,7,4] [] [] t114018 = true := by
  decide +kernel
def t114017 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114017_ok : checkTreeNode 11 72 11 [1,2,0,6,0,9,5,8,7,4] [10] [] t114017 = true := by
  decide +kernel
def t114016 : CertTree := (.conflictDup 3 5 7 9)
theorem t114016_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,5,9,7,4] [] [] t114016 = true := by
  decide +kernel
def t114015 : CertTree := (.conflictDup 2 4 7 9)
theorem t114015_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,5,9,7,4] [] [] t114015 = true := by
  decide +kernel
def t114014 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t114014_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,5,9,7,4] [10] [] t114014 = true := by
  decide +kernel
def t114013 : CertTree := (.conflictDup 4 6 7 9)
theorem t114013_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,5,10,7,4] [] [] t114013 = true := by
  decide +kernel
def t114012 : CertTree := (.conflictDup 0 3 5 7)
theorem t114012_ok : checkTreeNode 11 72 11 [1,2,10,6,9,8,5,0,7,4] [] [] t114012 = true := by
  decide +kernel
def t114011 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t114011_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,5,0,7,4] [10] [] t114011 = true := by
  decide +kernel
def t114010 : CertTree := (.conflictDup 4 6 7 9)
theorem t114010_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,5,7,10,4] [] [] t114010 = true := by
  decide +kernel
def t114009 : CertTree := (.conflictDup 1 3 6 8)
theorem t114009_ok : checkTreeNode 11 72 11 [1,2,10,6,9,8,5,7,0,4] [] [] t114009 = true := by
  decide +kernel
def t114008 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114008_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,5,7,0,4] [10] [] t114008 = true := by
  decide +kernel
def t114007 : CertTree := (.branch false t152142 [(2,t152143)])
theorem t114007_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,5,7,9,4] [] [] t114007 = true := by
  dsimp only [t114007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152142_ok,t152143_ok]
  decide +kernel
def t114006 : CertTree := (.conflictDup 0 3 8 10)
theorem t114006_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,5,7,9,4] [] [] t114006 = true := by
  decide +kernel
def t114005 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t114005_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,5,7,9,4] [10] [] t114005 = true := by
  decide +kernel
def t114004 : CertTree := (.conflictDup 3 6 7 10)
theorem t114004_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,5,8,10,4] [] [] t114004 = true := by
  decide +kernel
def t114003 : CertTree := (.conflictDup 0 3 6 8)
theorem t114003_ok : checkTreeNode 11 72 11 [1,2,10,6,9,7,5,8,0,4] [] [] t114003 = true := by
  decide +kernel
def t114002 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114002_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,5,8,0,4] [10] [] t114002 = true := by
  decide +kernel
def t114001 : CertTree := (.conflictDup 4 6 6 8)
theorem t114001_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,5,10,9,4] [] [] t114001 = true := by
  decide +kernel
def t114000 : CertTree := (.conflictDup 0 3 8 10)
theorem t114000_ok : checkTreeNode 11 72 11 [1,2,10,6,8,7,5,0,9,4] [] [] t114000 = true := by
  decide +kernel
def t113999 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t113999_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,5,0,9,4] [10] [] t113999 = true := by
  decide +kernel
def t113998 : CertTree := (.conflictDup 4 6 7 9)
theorem t113998_ok : checkTreeNode 11 72 11 [1,2,0,6,7,10,5,9,8,4] [] [] t113998 = true := by
  decide +kernel
def t113997 : CertTree := (.conflictDup 1 3 8 10)
theorem t113997_ok : checkTreeNode 11 72 11 [1,2,10,6,7,0,5,9,8,4] [] [] t113997 = true := by
  decide +kernel
def t113996 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t113996_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,5,9,8,4] [10] [] t113996 = true := by
  decide +kernel
def t113995 : CertTree := (.conflictDup 3 6 7 10)
theorem t113995_ok : checkTreeNode 11 72 11 [1,2,0,6,7,9,5,10,8,4] [] [] t113995 = true := by
  decide +kernel
def t113994 : CertTree := (.conflictDup 1 3 8 10)
theorem t113994_ok : checkTreeNode 11 72 11 [1,2,10,6,7,9,5,0,8,4] [] [] t113994 = true := by
  decide +kernel
def t113993 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t113993_ok : checkTreeNode 11 72 11 [1,2,0,6,7,9,5,0,8,4] [10] [] t113993 = true := by
  decide +kernel
def t113992 : CertTree := (.branch false t152138 [(3,t152139),(5,t152140),(7,t152141)])
theorem t113992_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,5,0,10,4] [] [] t113992 = true := by
  dsimp only [t113992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152138_ok,t152139_ok,t152140_ok,t152141_ok]
  decide +kernel
def t113991 : CertTree := (.branch false t152134 [(3,t152135),(5,t152136),(8,t152137)])
theorem t113991_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,5,10,0,4] [] [] t113991 = true := by
  dsimp only [t113991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152134_ok,t152135_ok,t152136_ok,t152137_ok]
  decide +kernel
def t113990 : CertTree := (.branch false t152130 [(3,t152131),(7,t152132),(8,t152133)])
theorem t113990_ok : checkTreeNode 11 72 11 [1,2,6,0,7,10,5,0,0,4] [] [] t113990 = true := by
  dsimp only [t113990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152130_ok,t152131_ok,t152132_ok,t152133_ok]
  decide +kernel
def t113989 : CertTree := (.branch false t152126 [(5,t152127),(7,t152128),(8,t152129)])
theorem t113989_ok : checkTreeNode 11 72 11 [1,2,6,10,7,0,5,0,0,4] [] [] t113989 = true := by
  dsimp only [t113989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152126_ok,t152127_ok,t152128_ok,t152129_ok]
  decide +kernel
def t113988 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t113988_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,5,0,0,4] [10] [] t113988 = true := by
  decide +kernel
def t113987 : CertTree := (.branch false t152123 [(2,t152124),(4,t152125)])
theorem t113987_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,9,7,6,4] [] [] t113987 = true := by
  dsimp only [t113987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152123_ok,t152124_ok,t152125_ok]
  decide +kernel
def t113986 : CertTree := (.branch false t152120 [(2,t152121),(4,t152122)])
theorem t113986_ok : checkTreeNode 11 72 11 [1,2,0,9,0,5,7,8,6,4] [] [] t113986 = true := by
  dsimp only [t113986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152120_ok,t152121_ok,t152122_ok]
  decide +kernel
def t113985 : CertTree := (.branch false t152117 [(2,t152118),(3,t152119)])
theorem t113985_ok : checkTreeNode 11 72 11 [1,2,0,0,8,5,7,9,6,4] [] [] t113985 = true := by
  dsimp only [t113985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152117_ok,t152118_ok,t152119_ok]
  decide +kernel
def t113984 : CertTree := (.branch false t152114 [(2,t152115),(7,t152116)])
theorem t113984_ok : checkTreeNode 11 72 11 [1,2,0,9,8,5,7,0,6,4] [] [] t113984 = true := by
  dsimp only [t113984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152114_ok,t152115_ok,t152116_ok]
  decide +kernel
def t113983 : CertTree := (.branch false t152111 [(2,t152112),(4,t152113)])
theorem t113983_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,7,9,6,4] [] [] t113983 = true := by
  dsimp only [t113983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152111_ok,t152112_ok,t152113_ok]
  decide +kernel
def t113982 : CertTree := (.branch false t152108 [(2,t152109),(7,t152110)])
theorem t113982_ok : checkTreeNode 11 72 11 [1,2,0,8,9,5,7,0,6,4] [] [] t113982 = true := by
  dsimp only [t113982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152108_ok,t152109_ok,t152110_ok]
  decide +kernel
def t113981 : CertTree := (.branch false t152105 [(2,t152106),(6,t152107)])
theorem t113981_ok : checkTreeNode 11 72 11 [1,2,0,9,7,5,0,8,6,4] [] [] t113981 = true := by
  dsimp only [t113981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152105_ok,t152106_ok,t152107_ok]
  decide +kernel
def t113980 : CertTree := (.branch false t152102 [(2,t152103),(3,t152104)])
theorem t113980_ok : checkTreeNode 11 72 11 [1,2,0,0,7,5,8,9,6,4] [] [] t113980 = true := by
  dsimp only [t113980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152102_ok,t152103_ok,t152104_ok]
  decide +kernel
def t113979 : CertTree := (.branch false t152099 [(2,t152100),(7,t152101)])
theorem t113979_ok : checkTreeNode 11 72 11 [1,2,0,9,7,5,8,0,6,4] [] [] t113979 = true := by
  dsimp only [t113979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152099_ok,t152100_ok,t152101_ok]
  decide +kernel
def t113978 : CertTree := (.branch false t152096 [(2,t152097),(7,t152098)])
theorem t113978_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,9,0,6,4] [] [] t113978 = true := by
  dsimp only [t113978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152096_ok,t152097_ok,t152098_ok]
  decide +kernel
def t113977 : CertTree := (.branch false t152093 [(2,t152094),(4,t152095)])
theorem t113977_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,8,9,6,4] [] [] t113977 = true := by
  dsimp only [t113977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152093_ok,t152094_ok,t152095_ok]
  decide +kernel
def t113976 : CertTree := (.branch false t152090 [(2,t152091),(7,t152092)])
theorem t113976_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,8,0,6,4] [] [] t113976 = true := by
  dsimp only [t113976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152090_ok,t152091_ok,t152092_ok]
  decide +kernel
def t113975 : CertTree := (.advance 1 3 t152089)
theorem t113975_ok : checkTreeNode 11 72 11 [1,2,9,7,0,5,8,0,6,4] [] [] t113975 = true := by
  dsimp only [t113975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152089_ok]
  decide +kernel
def t113974 : CertTree := (.branch false t152086 [(2,t152087),(7,t152088)])
theorem t113974_ok : checkTreeNode 11 72 11 [1,2,0,7,8,5,9,0,6,4] [] [] t113974 = true := by
  dsimp only [t113974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152086_ok,t152087_ok,t152088_ok]
  decide +kernel
def t75179 : CertTree := (.branch false t114017 [(2,t114018),(4,t114019)])
theorem t75179_ok : checkTreeNode 11 72 10 [1,2,0,6,0,9,5,8,7,4] [] [] t75179 = true := by
  dsimp only [t75179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114017_ok,t114018_ok,t114019_ok]
  decide +kernel
def t75178 : CertTree := (.conflictDup 3 5 7 9)
theorem t75178_ok : checkTreeNode 11 72 10 [1,2,0,6,9,0,5,8,7,4] [] [] t75178 = true := by
  decide +kernel
def t75177 : CertTree := (.conflictDup 1 3 8 10)
theorem t75177_ok : checkTreeNode 11 72 10 [1,2,9,6,0,0,5,8,7,4] [] [] t75177 = true := by
  decide +kernel
def t75176 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75176_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,5,8,7,4] [9] [] t75176 = true := by
  decide +kernel
def t75175 : CertTree := (.branch false t114014 [(2,t114015),(4,t114016)])
theorem t75175_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,5,9,7,4] [] [] t75175 = true := by
  dsimp only [t75175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114014_ok,t114015_ok,t114016_ok]
  decide +kernel
def t75174 : CertTree := (.branch false t114011 [(2,t114012),(7,t114013)])
theorem t75174_ok : checkTreeNode 11 72 10 [1,2,0,6,9,8,5,0,7,4] [] [] t75174 = true := by
  dsimp only [t75174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114011_ok,t114012_ok,t114013_ok]
  decide +kernel
def t75173 : CertTree := (.conflictDup 1 3 8 10)
theorem t75173_ok : checkTreeNode 11 72 10 [1,2,9,6,0,8,5,0,7,4] [] [] t75173 = true := by
  decide +kernel
def t75172 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t75172_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,5,0,7,4] [9] [] t75172 = true := by
  decide +kernel
def t75171 : CertTree := (.conflictDup 3 5 6 8)
theorem t75171_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,9,7,4] [] [] t75171 = true := by
  decide +kernel
def t75170 : CertTree := (.conflictDup 3 5 5 7)
theorem t75170_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,5,0,7,4] [] [] t75170 = true := by
  decide +kernel
def t75169 : CertTree := (.conflictDup 1 3 8 10)
theorem t75169_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,5,0,7,4] [] [] t75169 = true := by
  decide +kernel
def t75168 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t75168_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,0,7,4] [9] [] t75168 = true := by
  decide +kernel
def t75167 : CertTree := (.conflictDup 5 7 8 10)
theorem t75167_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,5,7,9,4] [] [] t75167 = true := by
  decide +kernel
def t75166 : CertTree := (.branch false t114008 [(2,t114009),(8,t114010)])
theorem t75166_ok : checkTreeNode 11 72 10 [1,2,0,6,9,8,5,7,0,4] [] [] t75166 = true := by
  dsimp only [t75166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114008_ok,t114009_ok,t114010_ok]
  decide +kernel
def t75165 : CertTree := (.conflictDup 0 3 6 8)
theorem t75165_ok : checkTreeNode 11 72 10 [1,2,9,6,0,8,5,7,0,4] [] [] t75165 = true := by
  decide +kernel
def t75164 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75164_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,5,7,0,4] [9] [] t75164 = true := by
  decide +kernel
def t75163 : CertTree := (.branch false t114005 [(2,t114006),(5,t114007)])
theorem t75163_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,7,9,4] [] [] t75163 = true := by
  dsimp only [t75163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114005_ok,t114006_ok,t114007_ok]
  decide +kernel
def t75162 : CertTree := (.conflictDup 3 5 5 7)
theorem t75162_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,5,7,0,4] [] [] t75162 = true := by
  decide +kernel
def t75161 : CertTree := (.conflictDup 0 3 6 8)
theorem t75161_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,5,7,0,4] [] [] t75161 = true := by
  decide +kernel
def t75160 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t75160_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,7,0,4] [9] [] t75160 = true := by
  decide +kernel
def t75159 : CertTree := (.conflictDup 6 8 8 10)
theorem t75159_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,5,8,9,4] [] [] t75159 = true := by
  decide +kernel
def t75158 : CertTree := (.branch false t114002 [(2,t114003),(8,t114004)])
theorem t75158_ok : checkTreeNode 11 72 10 [1,2,0,6,9,7,5,8,0,4] [] [] t75158 = true := by
  dsimp only [t75158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114002_ok,t114003_ok,t114004_ok]
  decide +kernel
def t75157 : CertTree := (.conflictDup 0 3 5 7)
theorem t75157_ok : checkTreeNode 11 72 10 [1,2,9,6,0,7,5,8,0,4] [] [] t75157 = true := by
  decide +kernel
def t75156 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75156_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,5,8,0,4] [9] [] t75156 = true := by
  decide +kernel
def t75155 : CertTree := (.branch false t113999 [(2,t114000),(7,t114001)])
theorem t75155_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,5,0,9,4] [] [] t75155 = true := by
  dsimp only [t75155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113999_ok,t114000_ok,t114001_ok]
  decide +kernel
def t75154 : CertTree := (.conflictDup 3 5 6 8)
theorem t75154_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,5,9,0,4] [] [] t75154 = true := by
  decide +kernel
def t75153 : CertTree := (.conflictDup 0 3 5 7)
theorem t75153_ok : checkTreeNode 11 72 10 [1,2,9,6,8,7,5,0,0,4] [] [] t75153 = true := by
  decide +kernel
def t75152 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t75152_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,5,0,0,4] [9] [] t75152 = true := by
  decide +kernel
def t75151 : CertTree := (.branch false t113996 [(2,t113997),(5,t113998)])
theorem t75151_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,5,9,8,4] [] [] t75151 = true := by
  dsimp only [t75151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113996_ok,t113997_ok,t113998_ok]
  decide +kernel
def t75150 : CertTree := (.branch false t113993 [(2,t113994),(7,t113995)])
theorem t75150_ok : checkTreeNode 11 72 10 [1,2,0,6,7,9,5,0,8,4] [] [] t75150 = true := by
  dsimp only [t75150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113993_ok,t113994_ok,t113995_ok]
  decide +kernel
def t75149 : CertTree := (.conflictDup 0 3 8 10)
theorem t75149_ok : checkTreeNode 11 72 10 [1,2,9,6,7,0,5,0,8,4] [] [] t75149 = true := by
  decide +kernel
def t75148 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t75148_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,5,0,8,4] [9] [] t75148 = true := by
  decide +kernel
def t75147 : CertTree := (.branch false t113988 [(3,t113989),(5,t113990),(7,t113991),(8,t113992)])
theorem t75147_ok : checkTreeNode 11 72 10 [1,2,6,0,7,0,5,0,0,4] [] [] t75147 = true := by
  dsimp only [t75147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113988_ok,t113989_ok,t113990_ok,t113991_ok,t113992_ok]
  decide +kernel
def t75146 : CertTree := (.advance 8 10 t113987)
theorem t75146_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,9,7,6,4] [] [] t75146 = true := by
  dsimp only [t75146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113987_ok]
  decide +kernel
def t75145 : CertTree := (.conflictDup 3 5 7 10)
theorem t75145_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,0,7,6,4] [] [] t75145 = true := by
  decide +kernel
def t75144 : CertTree := (.conflictDup 2 4 7 10)
theorem t75144_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,0,7,6,4] [] [] t75144 = true := by
  decide +kernel
def t75143 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75143_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,0,7,6,4] [9] [] t75143 = true := by
  decide +kernel
def t75142 : CertTree := (.conflictDup 4 6 7 9)
theorem t75142_ok : checkTreeNode 11 72 10 [1,2,0,0,9,5,7,8,6,4] [] [] t75142 = true := by
  decide +kernel
def t75141 : CertTree := (.advance 8 10 t113986)
theorem t75141_ok : checkTreeNode 11 72 10 [1,2,0,9,0,5,7,8,6,4] [] [] t75141 = true := by
  dsimp only [t75141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113986_ok]
  decide +kernel
def t75140 : CertTree := (.conflictDup 0 3 5 7)
theorem t75140_ok : checkTreeNode 11 72 10 [1,2,9,0,0,5,7,8,6,4] [] [] t75140 = true := by
  decide +kernel
def t75139 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t75139_ok : checkTreeNode 11 72 10 [1,2,0,0,0,5,7,8,6,4] [9] [] t75139 = true := by
  decide +kernel
def t75138 : CertTree := (.advance 8 10 t113985)
theorem t75138_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,7,9,6,4] [] [] t75138 = true := by
  dsimp only [t75138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113985_ok]
  decide +kernel
def t75137 : CertTree := (.advance 8 10 t113984)
theorem t75137_ok : checkTreeNode 11 72 10 [1,2,0,9,8,5,7,0,6,4] [] [] t75137 = true := by
  dsimp only [t75137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113984_ok]
  decide +kernel
def t75136 : CertTree := (.conflictDup 0 3 5 7)
theorem t75136_ok : checkTreeNode 11 72 10 [1,2,9,0,8,5,7,0,6,4] [] [] t75136 = true := by
  decide +kernel
def t75135 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t75135_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,7,0,6,4] [9] [] t75135 = true := by
  decide +kernel
def t75134 : CertTree := (.advance 8 10 t113983)
theorem t75134_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,7,9,6,4] [] [] t75134 = true := by
  dsimp only [t75134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113983_ok]
  decide +kernel
def t75133 : CertTree := (.advance 8 10 t113982)
theorem t75133_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,7,0,6,4] [] [] t75133 = true := by
  dsimp only [t75133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113982_ok]
  decide +kernel
def t75132 : CertTree := (.conflictDup 0 3 5 7)
theorem t75132_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,7,0,6,4] [] [] t75132 = true := by
  decide +kernel
def t75131 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t75131_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,7,0,6,4] [9] [] t75131 = true := by
  decide +kernel
def t75130 : CertTree := (.conflictDup 5 7 7 9)
theorem t75130_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,9,8,6,4] [] [] t75130 = true := by
  decide +kernel
def t75129 : CertTree := (.advance 8 10 t113981)
theorem t75129_ok : checkTreeNode 11 72 10 [1,2,0,9,7,5,0,8,6,4] [] [] t75129 = true := by
  dsimp only [t75129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113981_ok]
  decide +kernel
def t75128 : CertTree := (.conflictDup 0 3 4 6)
theorem t75128_ok : checkTreeNode 11 72 10 [1,2,9,0,7,5,0,8,6,4] [] [] t75128 = true := by
  decide +kernel
def t75127 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t75127_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,0,8,6,4] [9] [] t75127 = true := by
  decide +kernel
def t75126 : CertTree := (.advance 8 10 t113980)
theorem t75126_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,8,9,6,4] [] [] t75126 = true := by
  dsimp only [t75126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113980_ok]
  decide +kernel
def t75125 : CertTree := (.advance 8 10 t113979)
theorem t75125_ok : checkTreeNode 11 72 10 [1,2,0,9,7,5,8,0,6,4] [] [] t75125 = true := by
  dsimp only [t75125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113979_ok]
  decide +kernel
def t75124 : CertTree := (.conflictDup 0 3 4 6)
theorem t75124_ok : checkTreeNode 11 72 10 [1,2,9,0,7,5,8,0,6,4] [] [] t75124 = true := by
  decide +kernel
def t75123 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t75123_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,8,0,6,4] [9] [] t75123 = true := by
  decide +kernel
def t75122 : CertTree := (.conflictDup 3 5 7 9)
theorem t75122_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,9,6,4] [] [] t75122 = true := by
  decide +kernel
def t75121 : CertTree := (.advance 8 10 t113978)
theorem t75121_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,9,0,6,4] [] [] t75121 = true := by
  dsimp only [t75121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113978_ok]
  decide +kernel
def t75120 : CertTree := (.conflictDup 0 3 4 6)
theorem t75120_ok : checkTreeNode 11 72 10 [1,2,9,8,7,5,0,0,6,4] [] [] t75120 = true := by
  decide +kernel
def t75119 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t75119_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,0,6,4] [9] [] t75119 = true := by
  decide +kernel
def t75118 : CertTree := (.conflictDup 5 7 7 9)
theorem t75118_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,9,8,6,4] [] [] t75118 = true := by
  decide +kernel
def t75117 : CertTree := (.conflictDup 4 6 7 9)
theorem t75117_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,0,8,6,4] [] [] t75117 = true := by
  decide +kernel
def t75116 : CertTree := (.conflictDup 1 4 7 10)
theorem t75116_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,0,8,6,4] [] [] t75116 = true := by
  decide +kernel
def t75115 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75115_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,0,8,6,4] [9] [] t75115 = true := by
  decide +kernel
def t75114 : CertTree := (.advance 8 10 t113977)
theorem t75114_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,8,9,6,4] [] [] t75114 = true := by
  dsimp only [t75114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113977_ok]
  decide +kernel
def t75113 : CertTree := (.advance 8 10 t113976)
theorem t75113_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,8,0,6,4] [] [] t75113 = true := by
  dsimp only [t75113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113976_ok]
  decide +kernel
def t75112 : CertTree := (.advance 8 10 t113975)
theorem t75112_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,8,0,6,4] [] [] t75112 = true := by
  dsimp only [t75112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113975_ok]
  decide +kernel
def t75111 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t75111_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,8,0,6,4] [9] [] t75111 = true := by
  decide +kernel
def t75110 : CertTree := (.conflictDup 3 5 7 9)
theorem t75110_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,9,6,4] [] [] t75110 = true := by
  decide +kernel
def t75109 : CertTree := (.advance 8 10 t113974)
theorem t75109_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,9,0,6,4] [] [] t75109 = true := by
  dsimp only [t75109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113974_ok]
  decide +kernel
def t75108 : CertTree := (.dual 10001 [(1667,p 0x1544739839ca),(3333,p 0x2239ce)] [])
theorem t75108_ok : checkTreeNode 11 72 10 [1,2,9,7,8,5,0,0,6,4] [] [] t75108 = true := by
  decide +kernel
def t75107 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t75107_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,0,6,4] [9] [] t75107 = true := by
  decide +kernel
def t42317 : CertTree := (.branch false t75176 [(2,t75177),(4,t75178),(5,t75179)])
theorem t42317_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,8,7,4] [] [] t42317 = true := by
  dsimp only [t42317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75176_ok,t75177_ok,t75178_ok,t75179_ok]
  decide +kernel
def t42316 : CertTree := (.branch false t75172 [(2,t75173),(4,t75174),(7,t75175)])
theorem t42316_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,5,0,7,4] [] [] t42316 = true := by
  dsimp only [t42316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75172_ok,t75173_ok,t75174_ok,t75175_ok]
  decide +kernel
def t42315 : CertTree := (.branch false t75168 [(2,t75169),(5,t75170),(7,t75171)])
theorem t42315_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,5,0,7,4] [] [] t42315 = true := by
  dsimp only [t42315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75168_ok,t75169_ok,t75170_ok,t75171_ok]
  decide +kernel
def t42314 : CertTree := (.conflictDup 0 3 8 10)
theorem t42314_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,5,0,7,4] [] [] t42314 = true := by
  decide +kernel
def t42313 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t42313_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,0,7,4] [8] [] t42313 = true := by
  decide +kernel
def t42312 : CertTree := (.conflictDup 6 8 8 10)
theorem t42312_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,7,8,4] [] [] t42312 = true := by
  decide +kernel
def t42311 : CertTree := (.branch false t75164 [(2,t75165),(4,t75166),(8,t75167)])
theorem t42311_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,5,7,0,4] [] [] t42311 = true := by
  dsimp only [t42311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75164_ok,t75165_ok,t75166_ok,t75167_ok]
  decide +kernel
def t42310 : CertTree := (.branch false t75160 [(2,t75161),(5,t75162),(8,t75163)])
theorem t42310_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,5,7,0,4] [] [] t42310 = true := by
  dsimp only [t42310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75160_ok,t75161_ok,t75162_ok,t75163_ok]
  decide +kernel
def t42309 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t42309_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,5,7,0,4] [] [] t42309 = true := by
  decide +kernel
def t42308 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t42308_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,7,0,4] [8] [] t42308 = true := by
  decide +kernel
def t42307 : CertTree := (.conflictDup 5 7 8 10)
theorem t42307_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,5,0,8,4] [] [] t42307 = true := by
  decide +kernel
def t42306 : CertTree := (.branch false t75156 [(2,t75157),(4,t75158),(8,t75159)])
theorem t42306_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,5,8,0,4] [] [] t42306 = true := by
  dsimp only [t42306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75156_ok,t75157_ok,t75158_ok,t75159_ok]
  decide +kernel
def t42305 : CertTree := (.branch false t75152 [(2,t75153),(7,t75154),(8,t75155)])
theorem t42305_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,5,0,0,4] [] [] t42305 = true := by
  dsimp only [t42305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75152_ok,t75153_ok,t75154_ok,t75155_ok]
  decide +kernel
def t42304 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t42304_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,5,0,0,4] [] [] t42304 = true := by
  decide +kernel
def t42303 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t42303_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,5,0,0,4] [8] [] t42303 = true := by
  decide +kernel
def t42302 : CertTree := (.branch false t75148 [(2,t75149),(5,t75150),(7,t75151)])
theorem t42302_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,5,0,8,4] [] [] t42302 = true := by
  dsimp only [t42302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75148_ok,t75149_ok,t75150_ok,t75151_ok]
  decide +kernel
def t42301 : CertTree := (.conflictDup 3 5 6 8)
theorem t42301_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,5,8,0,4] [] [] t42301 = true := by
  decide +kernel
def t42300 : CertTree := (.conflictDup 3 5 5 7)
theorem t42300_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,5,0,0,4] [] [] t42300 = true := by
  decide +kernel
def t42299 : CertTree := (.dual 8 [(1,p 0x55521071e318a),(1,p 0x55121071e318a),(2,p 0x4c8420318c)] [])
theorem t42299_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,5,0,0,4] [] [] t42299 = true := by
  decide +kernel
def t42298 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t42298_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,5,0,0,4] [8] [] t42298 = true := by
  decide +kernel
def t42297 : CertTree := (.advance 0 3 t75147)
theorem t42297_ok : checkTreeNode 11 72 9 [1,2,6,0,7,0,5,0,0,4] [] [] t42297 = true := by
  dsimp only [t42297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75147_ok]
  decide +kernel
def t42296 : CertTree := (.conflictDup 5 7 7 9)
theorem t42296_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,8,7,6,4] [] [] t42296 = true := by
  decide +kernel
def t42295 : CertTree := (.conflictDup 4 6 7 9)
theorem t42295_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,0,7,6,4] [] [] t42295 = true := by
  decide +kernel
def t42294 : CertTree := (.branch false t75143 [(2,t75144),(4,t75145),(6,t75146)])
theorem t42294_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,0,7,6,4] [] [] t42294 = true := by
  dsimp only [t42294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75143_ok,t75144_ok,t75145_ok,t75146_ok]
  decide +kernel
def t42293 : CertTree := (.conflictDup 1 3 8 10)
theorem t42293_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,0,7,6,4] [] [] t42293 = true := by
  decide +kernel
def t42292 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t42292_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,0,7,6,4] [8] [] t42292 = true := by
  decide +kernel
def t42291 : CertTree := (.branch false t75139 [(2,t75140),(3,t75141),(4,t75142)])
theorem t42291_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,7,8,6,4] [] [] t42291 = true := by
  dsimp only [t42291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75139_ok,t75140_ok,t75141_ok,t75142_ok]
  decide +kernel
def t42290 : CertTree := (.branch false t75135 [(2,t75136),(3,t75137),(7,t75138)])
theorem t42290_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,7,0,6,4] [] [] t42290 = true := by
  dsimp only [t42290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75135_ok,t75136_ok,t75137_ok,t75138_ok]
  decide +kernel
def t42289 : CertTree := (.branch false t75131 [(2,t75132),(4,t75133),(7,t75134)])
theorem t42289_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,7,0,6,4] [] [] t42289 = true := by
  dsimp only [t42289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75131_ok,t75132_ok,t75133_ok,t75134_ok]
  decide +kernel
def t42288 : CertTree := (.conflictDup 1 3 8 10)
theorem t42288_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,7,0,6,4] [] [] t42288 = true := by
  decide +kernel
def t42287 : CertTree := (.dual 10002 [(667,p 0x54a41c4a0c3cd24418820c2),(2000,p 0x42103491c318818c2),(2666,p 0x2108162108)] [])
theorem t42287_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,7,0,6,4] [8] [] t42287 = true := by
  decide +kernel
def t42286 : CertTree := (.branch false t75127 [(2,t75128),(3,t75129),(6,t75130)])
theorem t42286_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,8,6,4] [] [] t42286 = true := by
  dsimp only [t42286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75127_ok,t75128_ok,t75129_ok,t75130_ok]
  decide +kernel
def t42285 : CertTree := (.branch false t75123 [(2,t75124),(3,t75125),(7,t75126)])
theorem t42285_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,8,0,6,4] [] [] t42285 = true := by
  dsimp only [t42285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75123_ok,t75124_ok,t75125_ok,t75126_ok]
  decide +kernel
def t42284 : CertTree := (.branch false t75119 [(2,t75120),(6,t75121),(7,t75122)])
theorem t42284_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,0,0,6,4] [] [] t42284 = true := by
  dsimp only [t42284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75119_ok,t75120_ok,t75121_ok,t75122_ok]
  decide +kernel
def t42283 : CertTree := (.conflictDup 1 3 8 10)
theorem t42283_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,0,0,6,4] [] [] t42283 = true := by
  decide +kernel
def t42282 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t42282_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,0,6,4] [8] [] t42282 = true := by
  decide +kernel
def t42281 : CertTree := (.branch false t75115 [(2,t75116),(4,t75117),(6,t75118)])
theorem t42281_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,8,6,4] [] [] t42281 = true := by
  dsimp only [t42281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75115_ok,t75116_ok,t75117_ok,t75118_ok]
  decide +kernel
def t42280 : CertTree := (.branch false t75111 [(2,t75112),(4,t75113),(7,t75114)])
theorem t42280_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,8,0,6,4] [] [] t42280 = true := by
  dsimp only [t42280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75111_ok,t75112_ok,t75113_ok,t75114_ok]
  decide +kernel
def t42279 : CertTree := (.branch false t75107 [(2,t75108),(6,t75109),(7,t75110)])
theorem t42279_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,0,0,6,4] [] [] t42279 = true := by
  dsimp only [t42279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75107_ok,t75108_ok,t75109_ok,t75110_ok]
  decide +kernel
def t42278 : CertTree := (.conflictDup 1 3 8 10)
theorem t42278_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,0,0,6,4] [] [] t42278 = true := by
  decide +kernel
def t42277 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t42277_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,0,6,4] [8] [] t42277 = true := by
  decide +kernel
def t20159 : CertTree := (.branch false t42313 [(2,t42314),(4,t42315),(5,t42316),(7,t42317)])
theorem t20159_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,0,7,4] [] [] t20159 = true := by
  dsimp only [t20159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42313_ok,t42314_ok,t42315_ok,t42316_ok,t42317_ok]
  decide +kernel
def t20158 : CertTree := (.branch false t42308 [(2,t42309),(4,t42310),(5,t42311),(8,t42312)])
theorem t20158_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,7,0,4] [] [] t20158 = true := by
  dsimp only [t20158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42308_ok,t42309_ok,t42310_ok,t42311_ok,t42312_ok]
  decide +kernel
def t20157 : CertTree := (.branch false t42303 [(2,t42304),(4,t42305),(7,t42306),(8,t42307)])
theorem t20157_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,5,0,0,4] [] [] t20157 = true := by
  dsimp only [t20157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42303_ok,t42304_ok,t42305_ok,t42306_ok,t42307_ok]
  decide +kernel
def t20156 : CertTree := (.branch false t42298 [(2,t42299),(5,t42300),(7,t42301),(8,t42302)])
theorem t20156_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,5,0,0,4] [] [] t20156 = true := by
  dsimp only [t20156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42298_ok,t42299_ok,t42300_ok,t42301_ok,t42302_ok]
  decide +kernel
def t20155 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t20155_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,5,0,0,4] [] [] t20155 = true := by
  decide +kernel
def t20154 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t20154_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,0,0,4] [7] [] t20154 = true := by
  decide +kernel
def t20153 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t20153_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,5,0,7,4] [] [] t20153 = true := by
  decide +kernel
def t20152 : CertTree := (.dual 10000 [(3333,p 0xa4a47962108),(3334,p 0x94a46962108),(3333,p 0x162108)] [])
theorem t20152_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,5,7,0,4] [] [] t20152 = true := by
  decide +kernel
def t20151 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t20151_ok : checkTreeNode 11 72 8 [1,2,6,0,0,7,5,0,0,4] [] [] t20151 = true := by
  decide +kernel
def t20150 : CertTree := (.advance 1 3 t42297)
theorem t20150_ok : checkTreeNode 11 72 8 [1,2,6,0,7,0,5,0,0,4] [] [] t20150 = true := by
  dsimp only [t20150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42297_ok]
  decide +kernel
def t20149 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t20149_ok : checkTreeNode 11 72 8 [1,2,6,7,0,0,5,0,0,4] [] [] t20149 = true := by
  decide +kernel
def t20148 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t20148_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,5,0,0,4] [7] [] t20148 = true := by
  decide +kernel
def t20147 : CertTree := (.branch false t42292 [(2,t42293),(3,t42294),(4,t42295),(6,t42296)])
theorem t20147_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,7,6,4] [] [] t20147 = true := by
  dsimp only [t20147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42292_ok,t42293_ok,t42294_ok,t42295_ok,t42296_ok]
  decide +kernel
def t20146 : CertTree := (.branch false t42287 [(2,t42288),(3,t42289),(4,t42290),(7,t42291)])
theorem t20146_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,7,0,6,4] [] [] t20146 = true := by
  dsimp only [t20146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42287_ok,t42288_ok,t42289_ok,t42290_ok,t42291_ok]
  decide +kernel
def t20145 : CertTree := (.branch false t42282 [(2,t42283),(3,t42284),(6,t42285),(7,t42286)])
theorem t20145_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,0,0,6,4] [] [] t20145 = true := by
  dsimp only [t20145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42282_ok,t42283_ok,t42284_ok,t42285_ok,t42286_ok]
  decide +kernel
def t20144 : CertTree := (.branch false t42277 [(2,t42278),(4,t42279),(6,t42280),(7,t42281)])
theorem t20144_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,0,0,6,4] [] [] t20144 = true := by
  dsimp only [t20144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42277_ok,t42278_ok,t42279_ok,t42280_ok,t42281_ok]
  decide +kernel
def t20143 : CertTree := (.conflictDup 0 3 8 10)
theorem t20143_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,0,0,6,4] [] [] t20143 = true := by
  decide +kernel
def t20142 : CertTree := (.dual 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t20142_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,0,6,4] [7] [] t20142 = true := by
  decide +kernel
def t7194 : CertTree := (.branch false t20154 [(2,t20155),(4,t20156),(5,t20157),(7,t20158),(8,t20159)])
theorem t7194_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,5,0,0,4] [] [] t7194 = true := by
  dsimp only [t7194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20154_ok,t20155_ok,t20156_ok,t20157_ok,t20158_ok,t20159_ok]
  decide +kernel
def t7193 : CertTree := (.branch false t20148 [(3,t20149),(4,t20150),(5,t20151),(7,t20152),(8,t20153)])
theorem t7193_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,5,0,0,4] [] [] t7193 = true := by
  dsimp only [t7193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20148_ok,t20149_ok,t20150_ok,t20151_ok,t20152_ok,t20153_ok]
  decide +kernel
def t7192 : CertTree := (.dual 10000 [(1176,p 0x2aa9483913cd2c418820c2),(589,p 0x2a990838f3cb1c318818c2),(588,p 0xa4a46962108)] [])
theorem t7192_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,0,0,4] [6] [] t7192 = true := by
  decide +kernel
def t7191 : CertTree := (.branch false t20142 [(2,t20143),(3,t20144),(4,t20145),(6,t20146),(7,t20147)])
theorem t7191_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,0,6,4] [] [] t7191 = true := by
  dsimp only [t7191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20142_ok,t20143_ok,t20144_ok,t20145_ok,t20146_ok,t20147_ok]
  decide +kernel
end Pure11L72
