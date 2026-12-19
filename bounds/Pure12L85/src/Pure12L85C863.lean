import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211091 : CertTree := (.conflictDup 1 4 7 11)
theorem t211091_ok : checkTreeNode 12 85 18 [1,14,9,7,12,6,4,17,8,3,2] [] [] t211091 = true := by
  decide +kernel
def t211090 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211090_ok : checkTreeNode 12 85 18 [1,14,9,7,12,6,4,0,8,3,2] [17] [] t211090 = true := by
  decide +kernel
def t210793 : CertTree := (.branch false t211090 [(7,t211091)])
theorem t210793_ok : checkTreeNode 12 85 17 [1,14,9,7,12,6,4,0,8,3,2] [] [] t210793 = true := by
  dsimp only [t210793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211090_ok,t211091_ok]
  decide +kernel
def t209906 : CertTree := (.advance 2 4 t210793)
theorem t209906_ok : checkTreeNode 12 85 16 [1,14,9,7,12,6,4,0,8,3,2] [] [] t209906 = true := by
  dsimp only [t209906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210793_ok]
  decide +kernel
def t206937 : CertTree := (.conflictDup 3 6 7 10)
theorem t206937_ok : checkTreeNode 12 85 15 [1,0,9,7,12,6,4,14,8,3,2] [] [] t206937 = true := by
  decide +kernel
def t206936 : CertTree := (.advance 0 2 t209906)
theorem t206936_ok : checkTreeNode 12 85 15 [1,14,9,7,12,6,4,0,8,3,2] [] [] t206936 = true := by
  dsimp only [t206936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209906_ok]
  decide +kernel
def t206935 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206935_ok : checkTreeNode 12 85 15 [1,0,9,7,12,6,4,0,8,3,2] [14] [] t206935 = true := by
  decide +kernel
def t206934 : CertTree := (.conflictDup 3 6 7 11)
theorem t206934_ok : checkTreeNode 12 85 15 [1,0,7,9,12,6,4,14,8,3,2] [] [] t206934 = true := by
  decide +kernel
def t206933 : CertTree := (.conflictDup 0 3 4 7)
theorem t206933_ok : checkTreeNode 12 85 15 [1,14,7,9,12,6,4,0,8,3,2] [] [] t206933 = true := by
  decide +kernel
def t206932 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206932_ok : checkTreeNode 12 85 15 [1,0,7,9,12,6,4,0,8,3,2] [14] [] t206932 = true := by
  decide +kernel
def t206931 : CertTree := (.conflictDup 5 8 8 11)
theorem t206931_ok : checkTreeNode 12 85 15 [1,7,0,12,11,6,4,9,14,3,2] [] [] t206931 = true := by
  decide +kernel
def t206930 : CertTree := (.conflictDup 1 3 4 7)
theorem t206930_ok : checkTreeNode 12 85 15 [1,7,14,12,11,6,4,9,0,3,2] [] [] t206930 = true := by
  decide +kernel
def t206929 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206929_ok : checkTreeNode 12 85 15 [1,7,0,12,11,6,4,9,0,3,2] [14] [] t206929 = true := by
  decide +kernel
def t206928 : CertTree := (.conflictDup 5 8 8 11)
theorem t206928_ok : checkTreeNode 12 85 15 [1,7,0,11,12,6,4,9,14,3,2] [] [] t206928 = true := by
  decide +kernel
def t206927 : CertTree := (.conflictDup 0 3 4 7)
theorem t206927_ok : checkTreeNode 12 85 15 [1,7,14,11,12,6,4,9,0,3,2] [] [] t206927 = true := by
  decide +kernel
def t206926 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206926_ok : checkTreeNode 12 85 15 [1,7,0,11,12,6,4,9,0,3,2] [14] [] t206926 = true := by
  decide +kernel
def t206925 : CertTree := (.conflictDup 2 4 7 10)
theorem t206925_ok : checkTreeNode 12 85 15 [1,8,13,11,6,0,4,14,7,3,2] [] [] t206925 = true := by
  decide +kernel
def t206924 : CertTree := (.conflictDup 2 4 4 7)
theorem t206924_ok : checkTreeNode 12 85 15 [1,8,13,11,6,14,4,0,7,3,2] [] [] t206924 = true := by
  decide +kernel
def t206923 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206923_ok : checkTreeNode 12 85 15 [1,8,13,11,6,0,4,0,7,3,2] [14] [] t206923 = true := by
  decide +kernel
def t198222 : CertTree := (.branch false t206935 [(1,t206936),(7,t206937)])
theorem t198222_ok : checkTreeNode 12 85 14 [1,0,9,7,12,6,4,0,8,3,2] [] [] t198222 = true := by
  dsimp only [t198222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206935_ok,t206936_ok,t206937_ok]
  decide +kernel
def t198221 : CertTree := (.conflictDup 2 5 6 9)
theorem t198221_ok : checkTreeNode 12 85 14 [1,0,8,7,11,6,4,13,9,3,2] [] [] t198221 = true := by
  decide +kernel
def t198220 : CertTree := (.conflictDup 0 2 8 11)
theorem t198220_ok : checkTreeNode 12 85 14 [1,13,8,7,11,6,4,0,9,3,2] [] [] t198220 = true := by
  decide +kernel
def t198219 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198219_ok : checkTreeNode 12 85 14 [1,0,8,7,11,6,4,0,9,3,2] [13] [] t198219 = true := by
  decide +kernel
def t198218 : CertTree := (.conflictDup 3 7 7 11)
theorem t198218_ok : checkTreeNode 12 85 14 [1,8,0,7,12,6,4,13,11,3,2] [] [] t198218 = true := by
  decide +kernel
def t198217 : CertTree := (.conflictDup 0 3 4 7)
theorem t198217_ok : checkTreeNode 12 85 14 [1,8,13,7,12,6,4,0,11,3,2] [] [] t198217 = true := by
  decide +kernel
def t198216 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198216_ok : checkTreeNode 12 85 14 [1,8,0,7,12,6,4,0,11,3,2] [13] [] t198216 = true := by
  decide +kernel
def t198215 : CertTree := (.conflictDup 1 4 7 10)
theorem t198215_ok : checkTreeNode 12 85 14 [1,8,12,7,0,6,4,13,11,3,2] [] [] t198215 = true := by
  decide +kernel
def t198214 : CertTree := (.conflictDup 2 4 4 6)
theorem t198214_ok : checkTreeNode 12 85 14 [1,8,12,7,13,6,4,0,11,3,2] [] [] t198214 = true := by
  decide +kernel
def t198213 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t198213_ok : checkTreeNode 12 85 14 [1,8,12,7,0,6,4,0,11,3,2] [13] [] t198213 = true := by
  decide +kernel
def t198212 : CertTree := (.conflictDup 4 6 8 11)
theorem t198212_ok : checkTreeNode 12 85 14 [1,8,0,7,12,6,4,11,13,3,2] [] [] t198212 = true := by
  decide +kernel
def t198211 : CertTree := (.conflictDup 1 3 5 8)
theorem t198211_ok : checkTreeNode 12 85 14 [1,8,13,7,12,6,4,11,0,3,2] [] [] t198211 = true := by
  decide +kernel
def t198210 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198210_ok : checkTreeNode 12 85 14 [1,8,0,7,12,6,4,11,0,3,2] [13] [] t198210 = true := by
  decide +kernel
def t198209 : CertTree := (.conflictDup 3 5 8 11)
theorem t198209_ok : checkTreeNode 12 85 14 [1,8,0,7,11,6,4,12,13,3,2] [] [] t198209 = true := by
  decide +kernel
def t198208 : CertTree := (.conflictDup 0 3 5 8)
theorem t198208_ok : checkTreeNode 12 85 14 [1,8,13,7,11,6,4,12,0,3,2] [] [] t198208 = true := by
  decide +kernel
def t198207 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198207_ok : checkTreeNode 12 85 14 [1,8,0,7,11,6,4,12,0,3,2] [13] [] t198207 = true := by
  decide +kernel
def t198206 : CertTree := (.conflictDup 6 8 8 11)
theorem t198206_ok : checkTreeNode 12 85 14 [1,8,11,7,0,6,4,13,12,3,2] [] [] t198206 = true := by
  decide +kernel
def t198205 : CertTree := (.conflictDup 1 3 4 6)
theorem t198205_ok : checkTreeNode 12 85 14 [1,8,11,7,13,6,4,0,12,3,2] [] [] t198205 = true := by
  decide +kernel
def t198204 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t198204_ok : checkTreeNode 12 85 14 [1,8,11,7,0,6,4,0,12,3,2] [13] [] t198204 = true := by
  decide +kernel
def t198203 : CertTree := (.conflictDup 2 4 8 11)
theorem t198203_ok : checkTreeNode 12 85 14 [1,8,11,7,0,6,4,12,13,3,2] [] [] t198203 = true := by
  decide +kernel
def t198202 : CertTree := (.conflictDup 1 3 4 6)
theorem t198202_ok : checkTreeNode 12 85 14 [1,8,11,7,13,6,4,12,0,3,2] [] [] t198202 = true := by
  decide +kernel
def t198201 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198201_ok : checkTreeNode 12 85 14 [1,8,11,7,0,6,4,12,0,3,2] [13] [] t198201 = true := by
  decide +kernel
def t198200 : CertTree := (.branch false t206932 [(1,t206933),(7,t206934)])
theorem t198200_ok : checkTreeNode 12 85 14 [1,0,7,9,12,6,4,0,8,3,2] [] [] t198200 = true := by
  dsimp only [t198200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206932_ok,t206933_ok,t206934_ok]
  decide +kernel
def t198199 : CertTree := (.conflictDup 3 6 7 10)
theorem t198199_ok : checkTreeNode 12 85 14 [1,0,7,8,11,6,4,13,9,3,2] [] [] t198199 = true := by
  decide +kernel
def t198198 : CertTree := (.conflictDup 0 2 8 11)
theorem t198198_ok : checkTreeNode 12 85 14 [1,13,7,8,11,6,4,0,9,3,2] [] [] t198198 = true := by
  decide +kernel
def t198197 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198197_ok : checkTreeNode 12 85 14 [1,0,7,8,11,6,4,0,9,3,2] [13] [] t198197 = true := by
  decide +kernel
def t198196 : CertTree := (.conflictDup 0 3 8 10)
theorem t198196_ok : checkTreeNode 12 85 14 [1,8,7,12,11,6,4,0,13,3,2] [] [] t198196 = true := by
  decide +kernel
def t198195 : CertTree := (.conflictDup 4 6 6 8)
theorem t198195_ok : checkTreeNode 12 85 14 [1,8,7,12,11,6,4,13,0,3,2] [] [] t198195 = true := by
  decide +kernel
def t198194 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t198194_ok : checkTreeNode 12 85 14 [1,8,7,12,11,6,4,0,0,3,2] [13] [] t198194 = true := by
  decide +kernel
def t198193 : CertTree := (.branch false t206929 [(2,t206930),(8,t206931)])
theorem t198193_ok : checkTreeNode 12 85 14 [1,7,0,12,11,6,4,9,0,3,2] [] [] t198193 = true := by
  dsimp only [t198193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206929_ok,t206930_ok,t206931_ok]
  decide +kernel
def t198192 : CertTree := (.branch false t206926 [(2,t206927),(8,t206928)])
theorem t198192_ok : checkTreeNode 12 85 14 [1,7,0,11,12,6,4,9,0,3,2] [] [] t198192 = true := by
  dsimp only [t198192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206926_ok,t206927_ok,t206928_ok]
  decide +kernel
def t198191 : CertTree := (.conflictDup 6 8 8 10)
theorem t198191_ok : checkTreeNode 12 85 14 [1,7,0,11,9,6,4,12,13,3,2] [] [] t198191 = true := by
  decide +kernel
def t198190 : CertTree := (.conflictDup 1 4 4 8)
theorem t198190_ok : checkTreeNode 12 85 14 [1,7,13,11,9,6,4,12,0,3,2] [] [] t198190 = true := by
  decide +kernel
def t198189 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198189_ok : checkTreeNode 12 85 14 [1,7,0,11,9,6,4,12,0,3,2] [13] [] t198189 = true := by
  decide +kernel
def t198188 : CertTree := (.conflictDup 3 6 7 10)
theorem t198188_ok : checkTreeNode 12 85 14 [1,7,0,9,12,6,4,13,11,3,2] [] [] t198188 = true := by
  decide +kernel
def t198187 : CertTree := (.conflictDup 2 4 4 7)
theorem t198187_ok : checkTreeNode 12 85 14 [1,7,13,9,12,6,4,0,11,3,2] [] [] t198187 = true := by
  decide +kernel
def t198186 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198186_ok : checkTreeNode 12 85 14 [1,7,0,9,12,6,4,0,11,3,2] [13] [] t198186 = true := by
  decide +kernel
def t198185 : CertTree := (.conflictDup 0 4 7 11)
theorem t198185_ok : checkTreeNode 12 85 14 [1,7,12,9,0,6,4,13,11,3,2] [] [] t198185 = true := by
  decide +kernel
def t198184 : CertTree := (.conflictDup 1 3 4 6)
theorem t198184_ok : checkTreeNode 12 85 14 [1,7,12,9,13,6,4,0,11,3,2] [] [] t198184 = true := by
  decide +kernel
def t198183 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t198183_ok : checkTreeNode 12 85 14 [1,7,12,9,0,6,4,0,11,3,2] [13] [] t198183 = true := by
  decide +kernel
def t198182 : CertTree := (.conflictDup 6 8 8 10)
theorem t198182_ok : checkTreeNode 12 85 14 [1,7,0,9,11,6,4,12,13,3,2] [] [] t198182 = true := by
  decide +kernel
def t198181 : CertTree := (.conflictDup 2 4 5 8)
theorem t198181_ok : checkTreeNode 12 85 14 [1,7,13,9,11,6,4,12,0,3,2] [] [] t198181 = true := by
  decide +kernel
def t198180 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198180_ok : checkTreeNode 12 85 14 [1,7,0,9,11,6,4,12,0,3,2] [13] [] t198180 = true := by
  decide +kernel
def t198179 : CertTree := (.conflictDup 6 8 8 11)
theorem t198179_ok : checkTreeNode 12 85 14 [1,7,11,9,0,6,4,13,12,3,2] [] [] t198179 = true := by
  decide +kernel
def t198178 : CertTree := (.conflictDup 0 3 4 6)
theorem t198178_ok : checkTreeNode 12 85 14 [1,7,11,9,13,6,4,0,12,3,2] [] [] t198178 = true := by
  decide +kernel
def t198177 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t198177_ok : checkTreeNode 12 85 14 [1,7,11,9,0,6,4,0,12,3,2] [13] [] t198177 = true := by
  decide +kernel
def t198176 : CertTree := (.conflictDup 1 3 8 11)
theorem t198176_ok : checkTreeNode 12 85 14 [1,7,11,9,0,6,4,12,13,3,2] [] [] t198176 = true := by
  decide +kernel
def t198175 : CertTree := (.conflictDup 3 5 5 8)
theorem t198175_ok : checkTreeNode 12 85 14 [1,7,11,9,13,6,4,12,0,3,2] [] [] t198175 = true := by
  decide +kernel
def t198174 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198174_ok : checkTreeNode 12 85 14 [1,7,11,9,0,6,4,12,0,3,2] [13] [] t198174 = true := by
  decide +kernel
def t198173 : CertTree := (.conflictDup 4 6 8 11)
theorem t198173_ok : checkTreeNode 12 85 14 [1,7,9,0,12,6,4,11,13,3,2] [] [] t198173 = true := by
  decide +kernel
def t198172 : CertTree := (.conflictDup 2 4 4 7)
theorem t198172_ok : checkTreeNode 12 85 14 [1,7,9,13,12,6,4,11,0,3,2] [] [] t198172 = true := by
  decide +kernel
def t198171 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198171_ok : checkTreeNode 12 85 14 [1,7,9,0,12,6,4,11,0,3,2] [13] [] t198171 = true := by
  decide +kernel
def t198170 : CertTree := (.conflictDup 4 6 8 11)
theorem t198170_ok : checkTreeNode 12 85 14 [1,7,9,11,12,6,4,0,13,3,2] [] [] t198170 = true := by
  decide +kernel
def t198169 : CertTree := (.conflictDup 0 3 6 8)
theorem t198169_ok : checkTreeNode 12 85 14 [1,7,9,11,12,6,4,13,0,3,2] [] [] t198169 = true := by
  decide +kernel
def t198168 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t198168_ok : checkTreeNode 12 85 14 [1,7,9,11,12,6,4,0,0,3,2] [13] [] t198168 = true := by
  decide +kernel
def t198167 : CertTree := (.conflictDup 3 5 6 8)
theorem t198167_ok : checkTreeNode 12 85 14 [1,8,0,11,6,0,4,13,7,3,2] [] [] t198167 = true := by
  decide +kernel
def t198166 : CertTree := (.conflictDup 3 5 5 7)
theorem t198166_ok : checkTreeNode 12 85 14 [1,8,0,11,6,13,4,0,7,3,2] [] [] t198166 = true := by
  decide +kernel
def t198165 : CertTree := (.branch false t206923 [(5,t206924),(7,t206925)])
theorem t198165_ok : checkTreeNode 12 85 14 [1,8,13,11,6,0,4,0,7,3,2] [] [] t198165 = true := by
  dsimp only [t198165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206923_ok,t206924_ok,t206925_ok]
  decide +kernel
def t198164 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t198164_ok : checkTreeNode 12 85 14 [1,8,0,11,6,0,4,0,7,3,2] [13] [] t198164 = true := by
  decide +kernel
def t198163 : CertTree := (.conflictDup 0 3 7 9)
theorem t198163_ok : checkTreeNode 12 85 14 [1,8,11,0,6,0,4,13,7,3,2] [] [] t198163 = true := by
  decide +kernel
def t198162 : CertTree := (.conflictDup 1 3 4 6)
theorem t198162_ok : checkTreeNode 12 85 14 [1,8,11,0,6,13,4,0,7,3,2] [] [] t198162 = true := by
  decide +kernel
def t198161 : CertTree := (.conflictDup 1 3 3 5)
theorem t198161_ok : checkTreeNode 12 85 14 [1,8,11,13,6,0,4,0,7,3,2] [] [] t198161 = true := by
  decide +kernel
def t198160 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t198160_ok : checkTreeNode 12 85 14 [1,8,11,0,6,0,4,0,7,3,2] [13] [] t198160 = true := by
  decide +kernel
def t178934 : CertTree := (.conflictDup 2 4 6 8)
theorem t178934_ok : checkTreeNode 12 85 13 [1,0,9,7,0,6,4,12,8,3,2] [] [] t178934 = true := by
  decide +kernel
def t178933 : CertTree := (.advance 8 11 t198222)
theorem t178933_ok : checkTreeNode 12 85 13 [1,0,9,7,12,6,4,0,8,3,2] [] [] t178933 = true := by
  dsimp only [t178933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198222_ok]
  decide +kernel
def t178932 : CertTree := (.conflictDup 0 2 8 11)
theorem t178932_ok : checkTreeNode 12 85 13 [1,12,9,7,0,6,4,0,8,3,2] [] [] t178932 = true := by
  decide +kernel
def t178931 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t178931_ok : checkTreeNode 12 85 13 [1,0,9,7,0,6,4,0,8,3,2] [12] [] t178931 = true := by
  decide +kernel
def t178930 : CertTree := (.branch false t198219 [(1,t198220),(7,t198221)])
theorem t178930_ok : checkTreeNode 12 85 13 [1,0,8,7,11,6,4,0,9,3,2] [] [] t178930 = true := by
  dsimp only [t178930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198219_ok,t198220_ok,t198221_ok]
  decide +kernel
def t178929 : CertTree := (.conflictDup 6 8 8 11)
theorem t178929_ok : checkTreeNode 12 85 13 [1,8,0,7,0,6,4,12,11,3,2] [] [] t178929 = true := by
  decide +kernel
def t178928 : CertTree := (.branch false t198216 [(2,t198217),(7,t198218)])
theorem t178928_ok : checkTreeNode 12 85 13 [1,8,0,7,12,6,4,0,11,3,2] [] [] t178928 = true := by
  dsimp only [t178928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198216_ok,t198217_ok,t198218_ok]
  decide +kernel
def t178927 : CertTree := (.branch false t198213 [(4,t198214),(7,t198215)])
theorem t178927_ok : checkTreeNode 12 85 13 [1,8,12,7,0,6,4,0,11,3,2] [] [] t178927 = true := by
  dsimp only [t178927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198213_ok,t198214_ok,t198215_ok]
  decide +kernel
def t178926 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t178926_ok : checkTreeNode 12 85 13 [1,8,0,7,0,6,4,0,11,3,2] [12] [] t178926 = true := by
  decide +kernel
def t178925 : CertTree := (.conflictDup 6 8 8 10)
theorem t178925_ok : checkTreeNode 12 85 13 [1,8,0,7,0,6,4,11,12,3,2] [] [] t178925 = true := by
  decide +kernel
def t178924 : CertTree := (.branch false t198210 [(2,t198211),(8,t198212)])
theorem t178924_ok : checkTreeNode 12 85 13 [1,8,0,7,12,6,4,11,0,3,2] [] [] t178924 = true := by
  dsimp only [t178924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198210_ok,t198211_ok,t198212_ok]
  decide +kernel
def t178923 : CertTree := (.conflictDup 0 3 5 8)
theorem t178923_ok : checkTreeNode 12 85 13 [1,8,12,7,0,6,4,11,0,3,2] [] [] t178923 = true := by
  decide +kernel
def t178922 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178922_ok : checkTreeNode 12 85 13 [1,8,0,7,0,6,4,11,0,3,2] [12] [] t178922 = true := by
  decide +kernel
def t178921 : CertTree := (.conflictDup 4 6 8 11)
theorem t178921_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,4,0,12,3,2] [] [] t178921 = true := by
  decide +kernel
def t178920 : CertTree := (.branch false t198207 [(2,t198208),(8,t198209)])
theorem t178920_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,4,12,0,3,2] [] [] t178920 = true := by
  dsimp only [t178920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198207_ok,t198208_ok,t198209_ok]
  decide +kernel
def t178919 : CertTree := (.conflictDup 0 3 4 7)
theorem t178919_ok : checkTreeNode 12 85 13 [1,8,12,7,11,6,4,0,0,3,2] [] [] t178919 = true := by
  decide +kernel
def t178918 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178918_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,4,0,0,3,2] [12] [] t178918 = true := by
  decide +kernel
def t178917 : CertTree := (.branch false t198204 [(4,t198205),(7,t198206)])
theorem t178917_ok : checkTreeNode 12 85 13 [1,8,11,7,0,6,4,0,12,3,2] [] [] t178917 = true := by
  dsimp only [t178917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198204_ok,t198205_ok,t198206_ok]
  decide +kernel
def t178916 : CertTree := (.branch false t198201 [(4,t198202),(8,t198203)])
theorem t178916_ok : checkTreeNode 12 85 13 [1,8,11,7,0,6,4,12,0,3,2] [] [] t178916 = true := by
  dsimp only [t178916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198201_ok,t198202_ok,t198203_ok]
  decide +kernel
def t178915 : CertTree := (.conflictDup 2 4 4 6)
theorem t178915_ok : checkTreeNode 12 85 13 [1,8,11,7,12,6,4,0,0,3,2] [] [] t178915 = true := by
  decide +kernel
def t178914 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178914_ok : checkTreeNode 12 85 13 [1,8,11,7,0,6,4,0,0,3,2] [12] [] t178914 = true := by
  decide +kernel
def t178913 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t178913_ok : checkTreeNode 12 85 13 [1,0,7,0,9,6,4,12,8,3,2] [] [] t178913 = true := by
  decide +kernel
def t178912 : CertTree := (.conflictDup 2 4 4 7)
theorem t178912_ok : checkTreeNode 12 85 13 [1,0,7,12,9,6,4,0,8,3,2] [] [] t178912 = true := by
  decide +kernel
def t178911 : CertTree := (.conflictDup 0 2 8 11)
theorem t178911_ok : checkTreeNode 12 85 13 [1,12,7,0,9,6,4,0,8,3,2] [] [] t178911 = true := by
  decide +kernel
def t178910 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t178910_ok : checkTreeNode 12 85 13 [1,0,7,0,9,6,4,0,8,3,2] [12] [] t178910 = true := by
  decide +kernel
def t178909 : CertTree := (.conflictDup 2 4 6 8)
theorem t178909_ok : checkTreeNode 12 85 13 [1,0,7,9,0,6,4,12,8,3,2] [] [] t178909 = true := by
  decide +kernel
def t178908 : CertTree := (.advance 8 11 t198200)
theorem t178908_ok : checkTreeNode 12 85 13 [1,0,7,9,12,6,4,0,8,3,2] [] [] t178908 = true := by
  dsimp only [t178908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198200_ok]
  decide +kernel
def t178907 : CertTree := (.conflictDup 0 2 8 11)
theorem t178907_ok : checkTreeNode 12 85 13 [1,12,7,9,0,6,4,0,8,3,2] [] [] t178907 = true := by
  decide +kernel
def t178906 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t178906_ok : checkTreeNode 12 85 13 [1,0,7,9,0,6,4,0,8,3,2] [12] [] t178906 = true := by
  decide +kernel
def t178905 : CertTree := (.branch false t198197 [(1,t198198),(7,t198199)])
theorem t178905_ok : checkTreeNode 12 85 13 [1,0,7,8,11,6,4,0,9,3,2] [] [] t178905 = true := by
  dsimp only [t178905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198197_ok,t198198_ok,t198199_ok]
  decide +kernel
def t178904 : CertTree := (.conflictDup 4 6 8 11)
theorem t178904_ok : checkTreeNode 12 85 13 [1,8,7,0,11,6,4,0,12,3,2] [] [] t178904 = true := by
  decide +kernel
def t178903 : CertTree := (.conflictDup 0 3 6 8)
theorem t178903_ok : checkTreeNode 12 85 13 [1,8,7,0,11,6,4,12,0,3,2] [] [] t178903 = true := by
  decide +kernel
def t178902 : CertTree := (.branch false t198194 [(7,t198195),(8,t198196)])
theorem t178902_ok : checkTreeNode 12 85 13 [1,8,7,12,11,6,4,0,0,3,2] [] [] t178902 = true := by
  dsimp only [t178902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198194_ok,t198195_ok,t198196_ok]
  decide +kernel
def t178901 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t178901_ok : checkTreeNode 12 85 13 [1,8,7,0,11,6,4,0,0,3,2] [12] [] t178901 = true := by
  decide +kernel
def t178900 : CertTree := (.conflictDup 1 3 8 10)
theorem t178900_ok : checkTreeNode 12 85 13 [1,8,7,11,0,6,4,0,12,3,2] [] [] t178900 = true := by
  decide +kernel
def t178899 : CertTree := (.conflictDup 0 3 6 8)
theorem t178899_ok : checkTreeNode 12 85 13 [1,8,7,11,0,6,4,12,0,3,2] [] [] t178899 = true := by
  decide +kernel
def t178898 : CertTree := (.conflictDup 2 4 4 6)
theorem t178898_ok : checkTreeNode 12 85 13 [1,8,7,11,12,6,4,0,0,3,2] [] [] t178898 = true := by
  decide +kernel
def t178897 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178897_ok : checkTreeNode 12 85 13 [1,8,7,11,0,6,4,0,0,3,2] [12] [] t178897 = true := by
  decide +kernel
def t178896 : CertTree := (.conflictDup 4 6 8 11)
theorem t178896_ok : checkTreeNode 12 85 13 [1,7,0,0,11,6,4,9,12,3,2] [] [] t178896 = true := by
  decide +kernel
def t178895 : CertTree := (.advance 6 8 t198193)
theorem t178895_ok : checkTreeNode 12 85 13 [1,7,0,12,11,6,4,9,0,3,2] [] [] t178895 = true := by
  dsimp only [t178895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198193_ok]
  decide +kernel
def t178894 : CertTree := (.conflictDup 1 3 5 8)
theorem t178894_ok : checkTreeNode 12 85 13 [1,7,12,0,11,6,4,9,0,3,2] [] [] t178894 = true := by
  decide +kernel
def t178893 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178893_ok : checkTreeNode 12 85 13 [1,7,0,0,11,6,4,9,0,3,2] [12] [] t178893 = true := by
  decide +kernel
def t178892 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t178892_ok : checkTreeNode 12 85 13 [1,7,0,11,0,6,4,9,12,3,2] [] [] t178892 = true := by
  decide +kernel
def t178891 : CertTree := (.advance 6 8 t198192)
theorem t178891_ok : checkTreeNode 12 85 13 [1,7,0,11,12,6,4,9,0,3,2] [] [] t178891 = true := by
  dsimp only [t178891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198192_ok]
  decide +kernel
def t178890 : CertTree := (.conflictDup 1 3 5 8)
theorem t178890_ok : checkTreeNode 12 85 13 [1,7,12,11,0,6,4,9,0,3,2] [] [] t178890 = true := by
  decide +kernel
def t178889 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178889_ok : checkTreeNode 12 85 13 [1,7,0,11,0,6,4,9,0,3,2] [12] [] t178889 = true := by
  decide +kernel
def t178888 : CertTree := (.conflictDup 4 6 8 10)
theorem t178888_ok : checkTreeNode 12 85 13 [1,7,0,11,9,6,4,0,12,3,2] [] [] t178888 = true := by
  decide +kernel
def t178887 : CertTree := (.branch false t198189 [(2,t198190),(8,t198191)])
theorem t178887_ok : checkTreeNode 12 85 13 [1,7,0,11,9,6,4,12,0,3,2] [] [] t178887 = true := by
  dsimp only [t178887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198189_ok,t198190_ok,t198191_ok]
  decide +kernel
def t178886 : CertTree := (.conflictDup 1 3 4 7)
theorem t178886_ok : checkTreeNode 12 85 13 [1,7,12,11,9,6,4,0,0,3,2] [] [] t178886 = true := by
  decide +kernel
def t178885 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178885_ok : checkTreeNode 12 85 13 [1,7,0,11,9,6,4,0,0,3,2] [12] [] t178885 = true := by
  decide +kernel
def t178884 : CertTree := (.conflictDup 6 8 8 11)
theorem t178884_ok : checkTreeNode 12 85 13 [1,7,0,9,0,6,4,12,11,3,2] [] [] t178884 = true := by
  decide +kernel
def t178883 : CertTree := (.branch false t198186 [(2,t198187),(7,t198188)])
theorem t178883_ok : checkTreeNode 12 85 13 [1,7,0,9,12,6,4,0,11,3,2] [] [] t178883 = true := by
  dsimp only [t178883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198186_ok,t198187_ok,t198188_ok]
  decide +kernel
def t178882 : CertTree := (.branch false t198183 [(4,t198184),(7,t198185)])
theorem t178882_ok : checkTreeNode 12 85 13 [1,7,12,9,0,6,4,0,11,3,2] [] [] t178882 = true := by
  dsimp only [t178882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198183_ok,t198184_ok,t198185_ok]
  decide +kernel
def t178881 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t178881_ok : checkTreeNode 12 85 13 [1,7,0,9,0,6,4,0,11,3,2] [12] [] t178881 = true := by
  decide +kernel
def t178880 : CertTree := (.conflictDup 6 8 8 10)
theorem t178880_ok : checkTreeNode 12 85 13 [1,7,0,9,0,6,4,11,12,3,2] [] [] t178880 = true := by
  decide +kernel
def t178879 : CertTree := (.conflictDup 3 5 5 8)
theorem t178879_ok : checkTreeNode 12 85 13 [1,7,0,9,12,6,4,11,0,3,2] [] [] t178879 = true := by
  decide +kernel
def t178878 : CertTree := (.conflictDup 2 4 5 8)
theorem t178878_ok : checkTreeNode 12 85 13 [1,7,12,9,0,6,4,11,0,3,2] [] [] t178878 = true := by
  decide +kernel
def t178877 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178877_ok : checkTreeNode 12 85 13 [1,7,0,9,0,6,4,11,0,3,2] [12] [] t178877 = true := by
  decide +kernel
def t178876 : CertTree := (.conflictDup 4 6 8 11)
theorem t178876_ok : checkTreeNode 12 85 13 [1,7,0,9,11,6,4,0,12,3,2] [] [] t178876 = true := by
  decide +kernel
def t178875 : CertTree := (.branch false t198180 [(2,t198181),(8,t198182)])
theorem t178875_ok : checkTreeNode 12 85 13 [1,7,0,9,11,6,4,12,0,3,2] [] [] t178875 = true := by
  dsimp only [t178875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198180_ok,t198181_ok,t198182_ok]
  decide +kernel
def t178874 : CertTree := (.conflictDup 2 4 4 7)
theorem t178874_ok : checkTreeNode 12 85 13 [1,7,12,9,11,6,4,0,0,3,2] [] [] t178874 = true := by
  decide +kernel
def t178873 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178873_ok : checkTreeNode 12 85 13 [1,7,0,9,11,6,4,0,0,3,2] [12] [] t178873 = true := by
  decide +kernel
def t178872 : CertTree := (.branch false t198177 [(4,t198178),(7,t198179)])
theorem t178872_ok : checkTreeNode 12 85 13 [1,7,11,9,0,6,4,0,12,3,2] [] [] t178872 = true := by
  dsimp only [t178872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198177_ok,t198178_ok,t198179_ok]
  decide +kernel
def t178871 : CertTree := (.branch false t198174 [(4,t198175),(8,t198176)])
theorem t178871_ok : checkTreeNode 12 85 13 [1,7,11,9,0,6,4,12,0,3,2] [] [] t178871 = true := by
  dsimp only [t178871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198174_ok,t198175_ok,t198176_ok]
  decide +kernel
def t178870 : CertTree := (.conflictDup 1 3 4 6)
theorem t178870_ok : checkTreeNode 12 85 13 [1,7,11,9,12,6,4,0,0,3,2] [] [] t178870 = true := by
  decide +kernel
def t178869 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178869_ok : checkTreeNode 12 85 13 [1,7,11,9,0,6,4,0,0,3,2] [12] [] t178869 = true := by
  decide +kernel
def t178868 : CertTree := (.conflictDup 0 3 8 11)
theorem t178868_ok : checkTreeNode 12 85 13 [1,7,9,0,0,6,4,11,12,3,2] [] [] t178868 = true := by
  decide +kernel
def t178867 : CertTree := (.branch false t198171 [(3,t198172),(8,t198173)])
theorem t178867_ok : checkTreeNode 12 85 13 [1,7,9,0,12,6,4,11,0,3,2] [] [] t178867 = true := by
  dsimp only [t178867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198171_ok,t198172_ok,t198173_ok]
  decide +kernel
def t178866 : CertTree := (.conflictDup 2 4 5 8)
theorem t178866_ok : checkTreeNode 12 85 13 [1,7,9,12,0,6,4,11,0,3,2] [] [] t178866 = true := by
  decide +kernel
def t178865 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t178865_ok : checkTreeNode 12 85 13 [1,7,9,0,0,6,4,11,0,3,2] [12] [] t178865 = true := by
  decide +kernel
def t178864 : CertTree := (.conflictDup 0 3 8 11)
theorem t178864_ok : checkTreeNode 12 85 13 [1,7,9,11,0,6,4,0,12,3,2] [] [] t178864 = true := by
  decide +kernel
def t178863 : CertTree := (.conflictDup 1 3 6 8)
theorem t178863_ok : checkTreeNode 12 85 13 [1,7,9,11,0,6,4,12,0,3,2] [] [] t178863 = true := by
  decide +kernel
def t178862 : CertTree := (.branch false t198168 [(7,t198169),(8,t198170)])
theorem t178862_ok : checkTreeNode 12 85 13 [1,7,9,11,12,6,4,0,0,3,2] [] [] t178862 = true := by
  dsimp only [t178862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198168_ok,t198169_ok,t198170_ok]
  decide +kernel
def t178861 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178861_ok : checkTreeNode 12 85 13 [1,7,9,11,0,6,4,0,0,3,2] [12] [] t178861 = true := by
  decide +kernel
def t178860 : CertTree := (.branch false t198164 [(2,t198165),(5,t198166),(7,t198167)])
theorem t178860_ok : checkTreeNode 12 85 13 [1,8,0,11,6,0,4,0,7,3,2] [] [] t178860 = true := by
  dsimp only [t178860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198164_ok,t198165_ok,t198166_ok,t198167_ok]
  decide +kernel
def t178859 : CertTree := (.branch false t198160 [(3,t198161),(5,t198162),(7,t198163)])
theorem t178859_ok : checkTreeNode 12 85 13 [1,8,11,0,6,0,4,0,7,3,2] [] [] t178859 = true := by
  dsimp only [t178859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198160_ok,t198161_ok,t198162_ok,t198163_ok]
  decide +kernel
def t146368 : CertTree := (.branch false t178931 [(1,t178932),(4,t178933),(7,t178934)])
theorem t146368_ok : checkTreeNode 12 85 12 [1,0,9,7,0,6,4,0,8,3,2] [] [] t146368 = true := by
  dsimp only [t146368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178931_ok,t178932_ok,t178933_ok,t178934_ok]
  decide +kernel
def t146367 : CertTree := (.conflictDup 2 4 8 11)
theorem t146367_ok : checkTreeNode 12 85 12 [1,0,9,7,0,6,4,8,11,3,2] [] [] t146367 = true := by
  decide +kernel
def t146366 : CertTree := (.conflictDup 3 5 5 8)
theorem t146366_ok : checkTreeNode 12 85 12 [1,0,9,7,11,6,4,8,0,3,2] [] [] t146366 = true := by
  decide +kernel
def t146365 : CertTree := (.conflictDup 0 2 6 8)
theorem t146365_ok : checkTreeNode 12 85 12 [1,11,9,7,0,6,4,8,0,3,2] [] [] t146365 = true := by
  decide +kernel
def t146364 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146364_ok : checkTreeNode 12 85 12 [1,0,9,7,0,6,4,8,0,3,2] [11] [] t146364 = true := by
  decide +kernel
def t146363 : CertTree := (.conflictDup 2 4 6 8)
theorem t146363_ok : checkTreeNode 12 85 12 [1,0,8,7,0,6,4,11,9,3,2] [] [] t146363 = true := by
  decide +kernel
def t146362 : CertTree := (.advance 8 10 t178930)
theorem t146362_ok : checkTreeNode 12 85 12 [1,0,8,7,11,6,4,0,9,3,2] [] [] t146362 = true := by
  dsimp only [t146362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178930_ok]
  decide +kernel
def t146361 : CertTree := (.conflictDup 0 2 8 10)
theorem t146361_ok : checkTreeNode 12 85 12 [1,11,8,7,0,6,4,0,9,3,2] [] [] t146361 = true := by
  decide +kernel
def t146360 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t146360_ok : checkTreeNode 12 85 12 [1,0,8,7,0,6,4,0,9,3,2] [11] [] t146360 = true := by
  decide +kernel
def t146359 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146359_ok : checkTreeNode 12 85 12 [1,0,8,7,0,6,4,9,11,3,2] [] [] t146359 = true := by
  decide +kernel
def t146358 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d261a3082)] [])
theorem t146358_ok : checkTreeNode 12 85 12 [1,0,8,7,11,6,4,9,0,3,2] [] [] t146358 = true := by
  decide +kernel
def t146357 : CertTree := (.conflictDup 1 3 5 8)
theorem t146357_ok : checkTreeNode 12 85 12 [1,11,8,7,0,6,4,9,0,3,2] [] [] t146357 = true := by
  decide +kernel
def t146356 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146356_ok : checkTreeNode 12 85 12 [1,0,8,7,0,6,4,9,0,3,2] [11] [] t146356 = true := by
  decide +kernel
def t146355 : CertTree := (.branch false t178926 [(2,t178927),(4,t178928),(7,t178929)])
theorem t146355_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,4,0,11,3,2] [] [] t146355 = true := by
  dsimp only [t146355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178926_ok,t178927_ok,t178928_ok,t178929_ok]
  decide +kernel
def t146354 : CertTree := (.branch false t178922 [(2,t178923),(4,t178924),(8,t178925)])
theorem t146354_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,4,11,0,3,2] [] [] t146354 = true := by
  dsimp only [t146354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178922_ok,t178923_ok,t178924_ok,t178925_ok]
  decide +kernel
def t146353 : CertTree := (.branch false t178918 [(2,t178919),(7,t178920),(8,t178921)])
theorem t146353_ok : checkTreeNode 12 85 12 [1,8,0,7,11,6,4,0,0,3,2] [] [] t146353 = true := by
  dsimp only [t146353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178918_ok,t178919_ok,t178920_ok,t178921_ok]
  decide +kernel
def t146352 : CertTree := (.branch false t178914 [(4,t178915),(7,t178916),(8,t178917)])
theorem t146352_ok : checkTreeNode 12 85 12 [1,8,11,7,0,6,4,0,0,3,2] [] [] t146352 = true := by
  dsimp only [t146352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178914_ok,t178915_ok,t178916_ok,t178917_ok]
  decide +kernel
def t146351 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t146351_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,4,0,0,3,2] [11] [] t146351 = true := by
  decide +kernel
def t146350 : CertTree := (.branch false t178910 [(1,t178911),(3,t178912),(7,t178913)])
theorem t146350_ok : checkTreeNode 12 85 12 [1,0,7,0,9,6,4,0,8,3,2] [] [] t146350 = true := by
  dsimp only [t146350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178910_ok,t178911_ok,t178912_ok,t178913_ok]
  decide +kernel
def t146349 : CertTree := (.branch false t178906 [(1,t178907),(4,t178908),(7,t178909)])
theorem t146349_ok : checkTreeNode 12 85 12 [1,0,7,9,0,6,4,0,8,3,2] [] [] t146349 = true := by
  dsimp only [t146349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178906_ok,t178907_ok,t178908_ok,t178909_ok]
  decide +kernel
def t146348 : CertTree := (.conflictDup 4 7 7 9)
theorem t146348_ok : checkTreeNode 12 85 12 [1,0,7,0,9,6,4,8,11,3,2] [] [] t146348 = true := by
  decide +kernel
def t146347 : CertTree := (.conflictDup 2 4 5 8)
theorem t146347_ok : checkTreeNode 12 85 12 [1,0,7,11,9,6,4,8,0,3,2] [] [] t146347 = true := by
  decide +kernel
def t146346 : CertTree := (.conflictDup 0 2 6 8)
theorem t146346_ok : checkTreeNode 12 85 12 [1,11,7,0,9,6,4,8,0,3,2] [] [] t146346 = true := by
  decide +kernel
def t146345 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t146345_ok : checkTreeNode 12 85 12 [1,0,7,0,9,6,4,8,0,3,2] [11] [] t146345 = true := by
  decide +kernel
def t146344 : CertTree := (.conflictDup 2 4 8 11)
theorem t146344_ok : checkTreeNode 12 85 12 [1,0,7,9,0,6,4,8,11,3,2] [] [] t146344 = true := by
  decide +kernel
def t146343 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d261a3082)] [])
theorem t146343_ok : checkTreeNode 12 85 12 [1,0,7,9,11,6,4,8,0,3,2] [] [] t146343 = true := by
  decide +kernel
def t146342 : CertTree := (.conflictDup 0 2 6 8)
theorem t146342_ok : checkTreeNode 12 85 12 [1,11,7,9,0,6,4,8,0,3,2] [] [] t146342 = true := by
  decide +kernel
def t146341 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146341_ok : checkTreeNode 12 85 12 [1,0,7,9,0,6,4,8,0,3,2] [11] [] t146341 = true := by
  decide +kernel
def t146340 : CertTree := (.conflictDup 4 6 8 10)
theorem t146340_ok : checkTreeNode 12 85 12 [1,0,7,0,8,6,4,9,11,3,2] [] [] t146340 = true := by
  decide +kernel
def t146339 : CertTree := (.conflictDup 3 5 5 8)
theorem t146339_ok : checkTreeNode 12 85 12 [1,0,7,11,8,6,4,9,0,3,2] [] [] t146339 = true := by
  decide +kernel
def t146338 : CertTree := (.conflictDup 0 3 5 8)
theorem t146338_ok : checkTreeNode 12 85 12 [1,11,7,0,8,6,4,9,0,3,2] [] [] t146338 = true := by
  decide +kernel
def t146337 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t146337_ok : checkTreeNode 12 85 12 [1,0,7,0,8,6,4,9,0,3,2] [11] [] t146337 = true := by
  decide +kernel
def t146336 : CertTree := (.conflictDup 2 4 8 11)
theorem t146336_ok : checkTreeNode 12 85 12 [1,0,7,9,8,6,4,0,11,3,2] [] [] t146336 = true := by
  decide +kernel
def t146335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t146335_ok : checkTreeNode 12 85 12 [1,0,7,9,8,6,4,11,0,3,2] [] [] t146335 = true := by
  decide +kernel
def t146334 : CertTree := (.conflictDup 1 3 4 7)
theorem t146334_ok : checkTreeNode 12 85 12 [1,11,7,9,8,6,4,0,0,3,2] [] [] t146334 = true := by
  decide +kernel
def t146333 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t146333_ok : checkTreeNode 12 85 12 [1,0,7,9,8,6,4,0,0,3,2] [11] [] t146333 = true := by
  decide +kernel
def t146332 : CertTree := (.conflictDup 2 4 6 8)
theorem t146332_ok : checkTreeNode 12 85 12 [1,0,7,8,0,6,4,11,9,3,2] [] [] t146332 = true := by
  decide +kernel
def t146331 : CertTree := (.advance 8 10 t178905)
theorem t146331_ok : checkTreeNode 12 85 12 [1,0,7,8,11,6,4,0,9,3,2] [] [] t146331 = true := by
  dsimp only [t146331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178905_ok]
  decide +kernel
def t146330 : CertTree := (.conflictDup 0 2 8 10)
theorem t146330_ok : checkTreeNode 12 85 12 [1,11,7,8,0,6,4,0,9,3,2] [] [] t146330 = true := by
  decide +kernel
def t146329 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t146329_ok : checkTreeNode 12 85 12 [1,0,7,8,0,6,4,0,9,3,2] [11] [] t146329 = true := by
  decide +kernel
def t146328 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146328_ok : checkTreeNode 12 85 12 [1,0,7,8,0,6,4,9,11,3,2] [] [] t146328 = true := by
  decide +kernel
def t146327 : CertTree := (.conflictDup 3 5 5 8)
theorem t146327_ok : checkTreeNode 12 85 12 [1,0,7,8,11,6,4,9,0,3,2] [] [] t146327 = true := by
  decide +kernel
def t146326 : CertTree := (.conflictDup 0 3 5 8)
theorem t146326_ok : checkTreeNode 12 85 12 [1,11,7,8,0,6,4,9,0,3,2] [] [] t146326 = true := by
  decide +kernel
def t146325 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146325_ok : checkTreeNode 12 85 12 [1,0,7,8,0,6,4,9,0,3,2] [11] [] t146325 = true := by
  decide +kernel
def t146324 : CertTree := (.conflictDup 0 3 8 11)
theorem t146324_ok : checkTreeNode 12 85 12 [1,8,7,0,0,6,4,0,11,3,2] [] [] t146324 = true := by
  decide +kernel
def t146323 : CertTree := (.conflictDup 1 3 6 8)
theorem t146323_ok : checkTreeNode 12 85 12 [1,8,7,0,0,6,4,11,0,3,2] [] [] t146323 = true := by
  decide +kernel
def t146322 : CertTree := (.branch false t178901 [(3,t178902),(7,t178903),(8,t178904)])
theorem t146322_ok : checkTreeNode 12 85 12 [1,8,7,0,11,6,4,0,0,3,2] [] [] t146322 = true := by
  dsimp only [t146322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178901_ok,t178902_ok,t178903_ok,t178904_ok]
  decide +kernel
def t146321 : CertTree := (.branch false t178897 [(4,t178898),(7,t178899),(8,t178900)])
theorem t146321_ok : checkTreeNode 12 85 12 [1,8,7,11,0,6,4,0,0,3,2] [] [] t146321 = true := by
  dsimp only [t146321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178897_ok,t178898_ok,t178899_ok,t178900_ok]
  decide +kernel
def t146320 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t146320_ok : checkTreeNode 12 85 12 [1,8,7,0,0,6,4,0,0,3,2] [11] [] t146320 = true := by
  decide +kernel
def t146319 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t146319_ok : checkTreeNode 12 85 12 [1,7,0,0,0,6,4,9,11,3,2] [] [] t146319 = true := by
  decide +kernel
def t146318 : CertTree := (.branch false t178893 [(2,t178894),(3,t178895),(8,t178896)])
theorem t146318_ok : checkTreeNode 12 85 12 [1,7,0,0,11,6,4,9,0,3,2] [] [] t146318 = true := by
  dsimp only [t146318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178893_ok,t178894_ok,t178895_ok,t178896_ok]
  decide +kernel
def t146317 : CertTree := (.branch false t178889 [(2,t178890),(4,t178891),(8,t178892)])
theorem t146317_ok : checkTreeNode 12 85 12 [1,7,0,11,0,6,4,9,0,3,2] [] [] t146317 = true := by
  dsimp only [t146317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178889_ok,t178890_ok,t178891_ok,t178892_ok]
  decide +kernel
def t146316 : CertTree := (.conflictDup 0 3 5 8)
theorem t146316_ok : checkTreeNode 12 85 12 [1,7,11,0,0,6,4,9,0,3,2] [] [] t146316 = true := by
  decide +kernel
def t146315 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t146315_ok : checkTreeNode 12 85 12 [1,7,0,0,0,6,4,9,0,3,2] [11] [] t146315 = true := by
  decide +kernel
def t146314 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t146314_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,4,0,11,3,2] [] [] t146314 = true := by
  decide +kernel
def t146313 : CertTree := (.conflictDup 4 6 6 8)
theorem t146313_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,4,11,0,3,2] [] [] t146313 = true := by
  decide +kernel
def t146312 : CertTree := (.branch false t178885 [(2,t178886),(7,t178887),(8,t178888)])
theorem t146312_ok : checkTreeNode 12 85 12 [1,7,0,11,9,6,4,0,0,3,2] [] [] t146312 = true := by
  dsimp only [t146312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178885_ok,t178886_ok,t178887_ok,t178888_ok]
  decide +kernel
def t146311 : CertTree := (.conflictDup 0 3 4 7)
theorem t146311_ok : checkTreeNode 12 85 12 [1,7,11,0,9,6,4,0,0,3,2] [] [] t146311 = true := by
  decide +kernel
def t146310 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t146310_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,4,0,0,3,2] [11] [] t146310 = true := by
  decide +kernel
def t146309 : CertTree := (.branch false t178881 [(2,t178882),(4,t178883),(7,t178884)])
theorem t146309_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,4,0,11,3,2] [] [] t146309 = true := by
  dsimp only [t146309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178881_ok,t178882_ok,t178883_ok,t178884_ok]
  decide +kernel
def t146308 : CertTree := (.branch false t178877 [(2,t178878),(4,t178879),(8,t178880)])
theorem t146308_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,4,11,0,3,2] [] [] t146308 = true := by
  dsimp only [t146308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178877_ok,t178878_ok,t178879_ok,t178880_ok]
  decide +kernel
def t146307 : CertTree := (.branch false t178873 [(2,t178874),(7,t178875),(8,t178876)])
theorem t146307_ok : checkTreeNode 12 85 12 [1,7,0,9,11,6,4,0,0,3,2] [] [] t146307 = true := by
  dsimp only [t146307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178873_ok,t178874_ok,t178875_ok,t178876_ok]
  decide +kernel
def t146306 : CertTree := (.branch false t178869 [(4,t178870),(7,t178871),(8,t178872)])
theorem t146306_ok : checkTreeNode 12 85 12 [1,7,11,9,0,6,4,0,0,3,2] [] [] t146306 = true := by
  dsimp only [t146306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178869_ok,t178870_ok,t178871_ok,t178872_ok]
  decide +kernel
def t146305 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t146305_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,4,0,0,3,2] [11] [] t146305 = true := by
  decide +kernel
def t146304 : CertTree := (.conflictDup 1 3 8 11)
theorem t146304_ok : checkTreeNode 12 85 12 [1,7,9,0,0,6,4,0,11,3,2] [] [] t146304 = true := by
  decide +kernel
def t146303 : CertTree := (.branch false t178865 [(3,t178866),(4,t178867),(8,t178868)])
theorem t146303_ok : checkTreeNode 12 85 12 [1,7,9,0,0,6,4,11,0,3,2] [] [] t146303 = true := by
  dsimp only [t146303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178865_ok,t178866_ok,t178867_ok,t178868_ok]
  decide +kernel
def t146302 : CertTree := (.conflictDup 0 3 4 6)
theorem t146302_ok : checkTreeNode 12 85 12 [1,7,9,0,11,6,4,0,0,3,2] [] [] t146302 = true := by
  decide +kernel
def t146301 : CertTree := (.branch false t178861 [(4,t178862),(7,t178863),(8,t178864)])
theorem t146301_ok : checkTreeNode 12 85 12 [1,7,9,11,0,6,4,0,0,3,2] [] [] t146301 = true := by
  dsimp only [t146301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178861_ok,t178862_ok,t178863_ok,t178864_ok]
  decide +kernel
def t146300 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t146300_ok : checkTreeNode 12 85 12 [1,7,9,0,0,6,4,0,0,3,2] [11] [] t146300 = true := by
  decide +kernel
def t146299 : CertTree := (.conflictDup 2 5 7 11)
theorem t146299_ok : checkTreeNode 12 85 12 [1,0,9,8,6,0,4,11,7,3,2] [] [] t146299 = true := by
  decide +kernel
def t146298 : CertTree := (.conflictDup 2 4 4 6)
theorem t146298_ok : checkTreeNode 12 85 12 [1,0,9,8,6,11,4,0,7,3,2] [] [] t146298 = true := by
  decide +kernel
def t146297 : CertTree := (.conflictDup 0 2 8 11)
theorem t146297_ok : checkTreeNode 12 85 12 [1,11,9,8,6,0,4,0,7,3,2] [] [] t146297 = true := by
  decide +kernel
def t146296 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t146296_ok : checkTreeNode 12 85 12 [1,0,9,8,6,0,4,0,7,3,2] [11] [] t146296 = true := by
  decide +kernel
def t146295 : CertTree := (.conflictDup 4 6 6 8)
theorem t146295_ok : checkTreeNode 12 85 12 [1,0,8,0,6,9,4,11,7,3,2] [] [] t146295 = true := by
  decide +kernel
def t146294 : CertTree := (.conflictDup 2 4 4 7)
theorem t146294_ok : checkTreeNode 12 85 12 [1,0,8,11,6,9,4,0,7,3,2] [] [] t146294 = true := by
  decide +kernel
def t146293 : CertTree := (.conflictDup 0 2 8 11)
theorem t146293_ok : checkTreeNode 12 85 12 [1,11,8,0,6,9,4,0,7,3,2] [] [] t146293 = true := by
  decide +kernel
def t146292 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t146292_ok : checkTreeNode 12 85 12 [1,0,8,0,6,9,4,0,7,3,2] [11] [] t146292 = true := by
  decide +kernel
def t146291 : CertTree := (.conflictDup 2 5 7 11)
theorem t146291_ok : checkTreeNode 12 85 12 [1,0,8,9,6,0,4,11,7,3,2] [] [] t146291 = true := by
  decide +kernel
def t146290 : CertTree := (.conflictDup 3 5 5 7)
theorem t146290_ok : checkTreeNode 12 85 12 [1,0,8,9,6,11,4,0,7,3,2] [] [] t146290 = true := by
  decide +kernel
def t146289 : CertTree := (.conflictDup 0 2 8 11)
theorem t146289_ok : checkTreeNode 12 85 12 [1,11,8,9,6,0,4,0,7,3,2] [] [] t146289 = true := by
  decide +kernel
def t146288 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t146288_ok : checkTreeNode 12 85 12 [1,0,8,9,6,0,4,0,7,3,2] [11] [] t146288 = true := by
  decide +kernel
def t146287 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2),(1,p 0x2108)] [])
theorem t146287_ok : checkTreeNode 12 85 12 [1,8,0,0,6,0,4,11,7,3,2] [] [] t146287 = true := by
  decide +kernel
def t146286 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t146286_ok : checkTreeNode 12 85 12 [1,8,0,0,6,11,4,0,7,3,2] [] [] t146286 = true := by
  decide +kernel
def t146285 : CertTree := (.advance 8 11 t178860)
theorem t146285_ok : checkTreeNode 12 85 12 [1,8,0,11,6,0,4,0,7,3,2] [] [] t146285 = true := by
  dsimp only [t146285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178860_ok]
  decide +kernel
def t146284 : CertTree := (.advance 8 11 t178859)
theorem t146284_ok : checkTreeNode 12 85 12 [1,8,11,0,6,0,4,0,7,3,2] [] [] t146284 = true := by
  dsimp only [t146284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178859_ok]
  decide +kernel
def t146283 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t146283_ok : checkTreeNode 12 85 12 [1,8,0,0,6,0,4,0,7,3,2] [11] [] t146283 = true := by
  decide +kernel
def t106654 : CertTree := (.advance 8 10 t146368)
theorem t106654_ok : checkTreeNode 12 85 11 [1,0,9,7,0,6,4,0,8,3,2] [] [] t106654 = true := by
  dsimp only [t106654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146368_ok]
  decide +kernel
def t106653 : CertTree := (.branch false t146364 [(1,t146365),(4,t146366),(8,t146367)])
theorem t106653_ok : checkTreeNode 12 85 11 [1,0,9,7,0,6,4,8,0,3,2] [] [] t106653 = true := by
  dsimp only [t106653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146364_ok,t146365_ok,t146366_ok,t146367_ok]
  decide +kernel
def t106652 : CertTree := (.branch false t146360 [(1,t146361),(4,t146362),(7,t146363)])
theorem t106652_ok : checkTreeNode 12 85 11 [1,0,8,7,0,6,4,0,9,3,2] [] [] t106652 = true := by
  dsimp only [t106652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146360_ok,t146361_ok,t146362_ok,t146363_ok]
  decide +kernel
def t106651 : CertTree := (.branch false t146356 [(1,t146357),(4,t146358),(8,t146359)])
theorem t106651_ok : checkTreeNode 12 85 11 [1,0,8,7,0,6,4,9,0,3,2] [] [] t106651 = true := by
  dsimp only [t106651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146356_ok,t146357_ok,t146358_ok,t146359_ok]
  decide +kernel
def t106650 : CertTree := (.branch false t146351 [(2,t146352),(4,t146353),(7,t146354),(8,t146355)])
theorem t106650_ok : checkTreeNode 12 85 11 [1,8,0,7,0,6,4,0,0,3,2] [] [] t106650 = true := by
  dsimp only [t106650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146351_ok,t146352_ok,t146353_ok,t146354_ok,t146355_ok]
  decide +kernel
def t106649 : CertTree := (.advance 8 10 t146350)
theorem t106649_ok : checkTreeNode 12 85 11 [1,0,7,0,9,6,4,0,8,3,2] [] [] t106649 = true := by
  dsimp only [t106649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146350_ok]
  decide +kernel
def t106648 : CertTree := (.advance 8 10 t146349)
theorem t106648_ok : checkTreeNode 12 85 11 [1,0,7,9,0,6,4,0,8,3,2] [] [] t106648 = true := by
  dsimp only [t106648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146349_ok]
  decide +kernel
def t106647 : CertTree := (.branch false t146345 [(1,t146346),(3,t146347),(8,t146348)])
theorem t106647_ok : checkTreeNode 12 85 11 [1,0,7,0,9,6,4,8,0,3,2] [] [] t106647 = true := by
  dsimp only [t106647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146345_ok,t146346_ok,t146347_ok,t146348_ok]
  decide +kernel
def t106646 : CertTree := (.branch false t146341 [(1,t146342),(4,t146343),(8,t146344)])
theorem t106646_ok : checkTreeNode 12 85 11 [1,0,7,9,0,6,4,8,0,3,2] [] [] t106646 = true := by
  dsimp only [t106646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146341_ok,t146342_ok,t146343_ok,t146344_ok]
  decide +kernel
def t106645 : CertTree := (.branch false t146337 [(1,t146338),(3,t146339),(8,t146340)])
theorem t106645_ok : checkTreeNode 12 85 11 [1,0,7,0,8,6,4,9,0,3,2] [] [] t106645 = true := by
  dsimp only [t106645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146337_ok,t146338_ok,t146339_ok,t146340_ok]
  decide +kernel
def t106644 : CertTree := (.branch false t146333 [(1,t146334),(7,t146335),(8,t146336)])
theorem t106644_ok : checkTreeNode 12 85 11 [1,0,7,9,8,6,4,0,0,3,2] [] [] t106644 = true := by
  dsimp only [t106644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146333_ok,t146334_ok,t146335_ok,t146336_ok]
  decide +kernel
def t106643 : CertTree := (.branch false t146329 [(1,t146330),(4,t146331),(7,t146332)])
theorem t106643_ok : checkTreeNode 12 85 11 [1,0,7,8,0,6,4,0,9,3,2] [] [] t106643 = true := by
  dsimp only [t106643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146329_ok,t146330_ok,t146331_ok,t146332_ok]
  decide +kernel
def t106642 : CertTree := (.branch false t146325 [(1,t146326),(4,t146327),(8,t146328)])
theorem t106642_ok : checkTreeNode 12 85 11 [1,0,7,8,0,6,4,9,0,3,2] [] [] t106642 = true := by
  dsimp only [t106642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146325_ok,t146326_ok,t146327_ok,t146328_ok]
  decide +kernel
def t106641 : CertTree := (.branch false t146320 [(3,t146321),(4,t146322),(7,t146323),(8,t146324)])
theorem t106641_ok : checkTreeNode 12 85 11 [1,8,7,0,0,6,4,0,0,3,2] [] [] t106641 = true := by
  dsimp only [t106641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146320_ok,t146321_ok,t146322_ok,t146323_ok,t146324_ok]
  decide +kernel
def t106640 : CertTree := (.branch false t146315 [(2,t146316),(3,t146317),(4,t146318),(8,t146319)])
theorem t106640_ok : checkTreeNode 12 85 11 [1,7,0,0,0,6,4,9,0,3,2] [] [] t106640 = true := by
  dsimp only [t106640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146315_ok,t146316_ok,t146317_ok,t146318_ok,t146319_ok]
  decide +kernel
def t106639 : CertTree := (.branch false t146310 [(2,t146311),(3,t146312),(7,t146313),(8,t146314)])
theorem t106639_ok : checkTreeNode 12 85 11 [1,7,0,0,9,6,4,0,0,3,2] [] [] t106639 = true := by
  dsimp only [t106639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146310_ok,t146311_ok,t146312_ok,t146313_ok,t146314_ok]
  decide +kernel
def t106638 : CertTree := (.branch false t146305 [(2,t146306),(4,t146307),(7,t146308),(8,t146309)])
theorem t106638_ok : checkTreeNode 12 85 11 [1,7,0,9,0,6,4,0,0,3,2] [] [] t106638 = true := by
  dsimp only [t106638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146305_ok,t146306_ok,t146307_ok,t146308_ok,t146309_ok]
  decide +kernel
def t106637 : CertTree := (.branch false t146300 [(3,t146301),(4,t146302),(7,t146303),(8,t146304)])
theorem t106637_ok : checkTreeNode 12 85 11 [1,7,9,0,0,6,4,0,0,3,2] [] [] t106637 = true := by
  dsimp only [t106637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146300_ok,t146301_ok,t146302_ok,t146303_ok,t146304_ok]
  decide +kernel
def t106636 : CertTree := (.branch false t146296 [(1,t146297),(5,t146298),(7,t146299)])
theorem t106636_ok : checkTreeNode 12 85 11 [1,0,9,8,6,0,4,0,7,3,2] [] [] t106636 = true := by
  dsimp only [t106636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146296_ok,t146297_ok,t146298_ok,t146299_ok]
  decide +kernel
def t106635 : CertTree := (.branch false t146292 [(1,t146293),(3,t146294),(7,t146295)])
theorem t106635_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,4,0,7,3,2] [] [] t106635 = true := by
  dsimp only [t106635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146292_ok,t146293_ok,t146294_ok,t146295_ok]
  decide +kernel
def t106634 : CertTree := (.branch false t146288 [(1,t146289),(5,t146290),(7,t146291)])
theorem t106634_ok : checkTreeNode 12 85 11 [1,0,8,9,6,0,4,0,7,3,2] [] [] t106634 = true := by
  dsimp only [t106634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146288_ok,t146289_ok,t146290_ok,t146291_ok]
  decide +kernel
def t106633 : CertTree := (.branch false t146283 [(2,t146284),(3,t146285),(5,t146286),(7,t146287)])
theorem t106633_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,4,0,7,3,2] [] [] t106633 = true := by
  dsimp only [t106633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146283_ok,t146284_ok,t146285_ok,t146286_ok,t146287_ok]
  decide +kernel
def t68654 : CertTree := (.conflictDup 6 8 8 11)
theorem t68654_ok : checkTreeNode 12 85 10 [1,0,0,7,0,6,4,9,8,3,2] [] [] t68654 = true := by
  decide +kernel
def t68653 : CertTree := (.dual 10006 [(455,p 0x2e5a0e2d061282884107962882),(1818,p 0x842048a1082),(1363,p 0x842038a1082)] [])
theorem t68653_ok : checkTreeNode 12 85 10 [1,0,0,7,9,6,4,0,8,3,2] [] [] t68653 = true := by
  decide +kernel
def t68652 : CertTree := (.advance 5 7 t106654)
theorem t68652_ok : checkTreeNode 12 85 10 [1,0,9,7,0,6,4,0,8,3,2] [] [] t68652 = true := by
  dsimp only [t68652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106654_ok]
  decide +kernel
def t68651 : CertTree := (.conflictDup 0 2 5 7)
theorem t68651_ok : checkTreeNode 12 85 10 [1,9,0,7,0,6,4,0,8,3,2] [] [] t68651 = true := by
  decide +kernel
def t68650 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t68650_ok : checkTreeNode 12 85 10 [1,0,0,7,0,6,4,0,8,3,2] [9] [] t68650 = true := by
  decide +kernel
def t68649 : CertTree := (.conflictDup 6 8 8 10)
theorem t68649_ok : checkTreeNode 12 85 10 [1,0,0,7,0,6,4,8,9,3,2] [] [] t68649 = true := by
  decide +kernel
def t68648 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68648_ok : checkTreeNode 12 85 10 [1,0,0,7,9,6,4,8,0,3,2] [] [] t68648 = true := by
  decide +kernel
def t68647 : CertTree := (.advance 5 7 t106653)
theorem t68647_ok : checkTreeNode 12 85 10 [1,0,9,7,0,6,4,8,0,3,2] [] [] t68647 = true := by
  dsimp only [t68647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106653_ok]
  decide +kernel
def t68646 : CertTree := (.conflictDup 0 2 5 7)
theorem t68646_ok : checkTreeNode 12 85 10 [1,9,0,7,0,6,4,8,0,3,2] [] [] t68646 = true := by
  decide +kernel
def t68645 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68645_ok : checkTreeNode 12 85 10 [1,0,0,7,0,6,4,8,0,3,2] [9] [] t68645 = true := by
  decide +kernel
def t68644 : CertTree := (.conflictDup 4 6 8 11)
theorem t68644_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,4,0,9,3,2] [] [] t68644 = true := by
  decide +kernel
def t68643 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68643_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,4,9,0,3,2] [] [] t68643 = true := by
  decide +kernel
def t68642 : CertTree := (.dual 10000 [(833,p 0x175cb41c420c2105162882),(834,p 0x5d121070e1882)] [])
theorem t68642_ok : checkTreeNode 12 85 10 [1,0,9,7,8,6,4,0,0,3,2] [] [] t68642 = true := by
  decide +kernel
def t68641 : CertTree := (.conflictDup 0 2 5 7)
theorem t68641_ok : checkTreeNode 12 85 10 [1,9,0,7,8,6,4,0,0,3,2] [] [] t68641 = true := by
  decide +kernel
def t68640 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68640_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,4,0,0,3,2] [9] [] t68640 = true := by
  decide +kernel
def t68639 : CertTree := (.advance 5 7 t106652)
theorem t68639_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,4,0,9,3,2] [] [] t68639 = true := by
  dsimp only [t68639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106652_ok]
  decide +kernel
def t68638 : CertTree := (.advance 5 7 t106651)
theorem t68638_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,4,9,0,3,2] [] [] t68638 = true := by
  dsimp only [t68638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106651_ok]
  decide +kernel
def t68637 : CertTree := (.conflictDup 2 4 4 6)
theorem t68637_ok : checkTreeNode 12 85 10 [1,0,8,7,9,6,4,0,0,3,2] [] [] t68637 = true := by
  decide +kernel
def t68636 : CertTree := (.conflictDup 0 2 5 7)
theorem t68636_ok : checkTreeNode 12 85 10 [1,9,8,7,0,6,4,0,0,3,2] [] [] t68636 = true := by
  decide +kernel
def t68635 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68635_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,4,0,0,3,2] [9] [] t68635 = true := by
  decide +kernel
def t68634 : CertTree := (.advance 5 7 t106650)
theorem t68634_ok : checkTreeNode 12 85 10 [1,8,0,7,0,6,4,0,0,3,2] [] [] t68634 = true := by
  dsimp only [t68634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106650_ok]
  decide +kernel
def t68633 : CertTree := (.conflictDup 6 8 8 11)
theorem t68633_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,4,9,8,3,2] [] [] t68633 = true := by
  decide +kernel
def t68632 : CertTree := (.advance 5 7 t106649)
theorem t68632_ok : checkTreeNode 12 85 10 [1,0,7,0,9,6,4,0,8,3,2] [] [] t68632 = true := by
  dsimp only [t68632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106649_ok]
  decide +kernel
def t68631 : CertTree := (.advance 5 7 t106648)
theorem t68631_ok : checkTreeNode 12 85 10 [1,0,7,9,0,6,4,0,8,3,2] [] [] t68631 = true := by
  dsimp only [t68631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106648_ok]
  decide +kernel
def t68630 : CertTree := (.conflictDup 0 2 5 7)
theorem t68630_ok : checkTreeNode 12 85 10 [1,9,7,0,0,6,4,0,8,3,2] [] [] t68630 = true := by
  decide +kernel
def t68629 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t68629_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,4,0,8,3,2] [9] [] t68629 = true := by
  decide +kernel
def t68628 : CertTree := (.conflictDup 6 8 8 10)
theorem t68628_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,4,8,9,3,2] [] [] t68628 = true := by
  decide +kernel
def t68627 : CertTree := (.advance 5 7 t106647)
theorem t68627_ok : checkTreeNode 12 85 10 [1,0,7,0,9,6,4,8,0,3,2] [] [] t68627 = true := by
  dsimp only [t68627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106647_ok]
  decide +kernel
def t68626 : CertTree := (.advance 5 7 t106646)
theorem t68626_ok : checkTreeNode 12 85 10 [1,0,7,9,0,6,4,8,0,3,2] [] [] t68626 = true := by
  dsimp only [t68626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106646_ok]
  decide +kernel
def t68625 : CertTree := (.conflictDup 0 2 5 7)
theorem t68625_ok : checkTreeNode 12 85 10 [1,9,7,0,0,6,4,8,0,3,2] [] [] t68625 = true := by
  decide +kernel
def t68624 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68624_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,4,8,0,3,2] [9] [] t68624 = true := by
  decide +kernel
def t68623 : CertTree := (.conflictDup 4 6 8 11)
theorem t68623_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,4,0,9,3,2] [] [] t68623 = true := by
  decide +kernel
def t68622 : CertTree := (.advance 5 7 t106645)
theorem t68622_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,4,9,0,3,2] [] [] t68622 = true := by
  dsimp only [t68622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106645_ok]
  decide +kernel
def t68621 : CertTree := (.advance 5 7 t106644)
theorem t68621_ok : checkTreeNode 12 85 10 [1,0,7,9,8,6,4,0,0,3,2] [] [] t68621 = true := by
  dsimp only [t68621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106644_ok]
  decide +kernel
def t68620 : CertTree := (.conflictDup 0 2 5 7)
theorem t68620_ok : checkTreeNode 12 85 10 [1,9,7,0,8,6,4,0,0,3,2] [] [] t68620 = true := by
  decide +kernel
def t68619 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68619_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,4,0,0,3,2] [9] [] t68619 = true := by
  decide +kernel
def t68618 : CertTree := (.advance 5 7 t106643)
theorem t68618_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,4,0,9,3,2] [] [] t68618 = true := by
  dsimp only [t68618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106643_ok]
  decide +kernel
def t68617 : CertTree := (.advance 5 7 t106642)
theorem t68617_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,4,9,0,3,2] [] [] t68617 = true := by
  dsimp only [t68617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106642_ok]
  decide +kernel
def t68616 : CertTree := (.conflictDup 2 4 4 6)
theorem t68616_ok : checkTreeNode 12 85 10 [1,0,7,8,9,6,4,0,0,3,2] [] [] t68616 = true := by
  decide +kernel
def t68615 : CertTree := (.conflictDup 0 2 5 7)
theorem t68615_ok : checkTreeNode 12 85 10 [1,9,7,8,0,6,4,0,0,3,2] [] [] t68615 = true := by
  decide +kernel
def t68614 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68614_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,4,0,0,3,2] [9] [] t68614 = true := by
  decide +kernel
def t68613 : CertTree := (.advance 5 7 t106641)
theorem t68613_ok : checkTreeNode 12 85 10 [1,8,7,0,0,6,4,0,0,3,2] [] [] t68613 = true := by
  dsimp only [t68613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106641_ok]
  decide +kernel
def t68612 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t68612_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,4,0,9,3,2] [] [] t68612 = true := by
  decide +kernel
def t68611 : CertTree := (.advance 5 7 t106640)
theorem t68611_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,4,9,0,3,2] [] [] t68611 = true := by
  dsimp only [t68611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106640_ok]
  decide +kernel
def t68610 : CertTree := (.advance 5 7 t106639)
theorem t68610_ok : checkTreeNode 12 85 10 [1,7,0,0,9,6,4,0,0,3,2] [] [] t68610 = true := by
  dsimp only [t68610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106639_ok]
  decide +kernel
def t68609 : CertTree := (.advance 5 7 t106638)
theorem t68609_ok : checkTreeNode 12 85 10 [1,7,0,9,0,6,4,0,0,3,2] [] [] t68609 = true := by
  dsimp only [t68609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106638_ok]
  decide +kernel
def t68608 : CertTree := (.advance 5 7 t106637)
theorem t68608_ok : checkTreeNode 12 85 10 [1,7,9,0,0,6,4,0,0,3,2] [] [] t68608 = true := by
  dsimp only [t68608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106637_ok]
  decide +kernel
def t68607 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t68607_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,4,0,0,3,2] [9] [] t68607 = true := by
  decide +kernel
def t68606 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68606_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,4,9,7,3,2] [] [] t68606 = true := by
  decide +kernel
def t68605 : CertTree := (.dual 10006 [(455,p 0x2e5a0e2d061282884107962882),(1818,p 0x842048a1082),(1363,p 0x842038a1082)] [])
theorem t68605_ok : checkTreeNode 12 85 10 [1,0,0,8,6,9,4,0,7,3,2] [] [] t68605 = true := by
  decide +kernel
def t68604 : CertTree := (.advance 8 10 t106636)
theorem t68604_ok : checkTreeNode 12 85 10 [1,0,9,8,6,0,4,0,7,3,2] [] [] t68604 = true := by
  dsimp only [t68604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106636_ok]
  decide +kernel
def t68603 : CertTree := (.conflictDup 0 2 8 10)
theorem t68603_ok : checkTreeNode 12 85 10 [1,9,0,8,6,0,4,0,7,3,2] [] [] t68603 = true := by
  decide +kernel
def t68602 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t68602_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,4,0,7,3,2] [9] [] t68602 = true := by
  decide +kernel
def t68601 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68601_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,4,9,7,3,2] [] [] t68601 = true := by
  decide +kernel
def t68600 : CertTree := (.advance 8 10 t106635)
theorem t68600_ok : checkTreeNode 12 85 10 [1,0,8,0,6,9,4,0,7,3,2] [] [] t68600 = true := by
  dsimp only [t68600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106635_ok]
  decide +kernel
def t68599 : CertTree := (.advance 8 10 t106634)
theorem t68599_ok : checkTreeNode 12 85 10 [1,0,8,9,6,0,4,0,7,3,2] [] [] t68599 = true := by
  dsimp only [t68599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106634_ok]
  decide +kernel
def t68598 : CertTree := (.conflictDup 0 2 8 10)
theorem t68598_ok : checkTreeNode 12 85 10 [1,9,8,0,6,0,4,0,7,3,2] [] [] t68598 = true := by
  decide +kernel
def t68597 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t68597_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,4,0,7,3,2] [9] [] t68597 = true := by
  decide +kernel
def t68596 : CertTree := (.advance 8 10 t106633)
theorem t68596_ok : checkTreeNode 12 85 10 [1,8,0,0,6,0,4,0,7,3,2] [] [] t68596 = true := by
  dsimp only [t68596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106633_ok]
  decide +kernel
def t36800 : CertTree := (.branch false t68650 [(1,t68651),(2,t68652),(4,t68653),(7,t68654)])
theorem t36800_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,4,0,8,3,2] [] [] t36800 = true := by
  dsimp only [t36800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68650_ok,t68651_ok,t68652_ok,t68653_ok,t68654_ok]
  decide +kernel
def t36799 : CertTree := (.branch false t68645 [(1,t68646),(2,t68647),(4,t68648),(8,t68649)])
theorem t36799_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,4,8,0,3,2] [] [] t36799 = true := by
  dsimp only [t36799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68645_ok,t68646_ok,t68647_ok,t68648_ok,t68649_ok]
  decide +kernel
def t36798 : CertTree := (.branch false t68640 [(1,t68641),(2,t68642),(7,t68643),(8,t68644)])
theorem t36798_ok : checkTreeNode 12 85 9 [1,0,0,7,8,6,4,0,0,3,2] [] [] t36798 = true := by
  dsimp only [t36798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68640_ok,t68641_ok,t68642_ok,t68643_ok,t68644_ok]
  decide +kernel
def t36797 : CertTree := (.branch false t68635 [(1,t68636),(4,t68637),(7,t68638),(8,t68639)])
theorem t36797_ok : checkTreeNode 12 85 9 [1,0,8,7,0,6,4,0,0,3,2] [] [] t36797 = true := by
  dsimp only [t36797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68635_ok,t68636_ok,t68637_ok,t68638_ok,t68639_ok]
  decide +kernel
def t36796 : CertTree := (.advance 0 2 t68634)
theorem t36796_ok : checkTreeNode 12 85 9 [1,8,0,7,0,6,4,0,0,3,2] [] [] t36796 = true := by
  dsimp only [t36796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68634_ok]
  decide +kernel
def t36795 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t36795_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,4,0,0,3,2] [8] [] t36795 = true := by
  decide +kernel
def t36794 : CertTree := (.branch false t68629 [(1,t68630),(3,t68631),(4,t68632),(7,t68633)])
theorem t36794_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,4,0,8,3,2] [] [] t36794 = true := by
  dsimp only [t36794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68629_ok,t68630_ok,t68631_ok,t68632_ok,t68633_ok]
  decide +kernel
def t36793 : CertTree := (.branch false t68624 [(1,t68625),(3,t68626),(4,t68627),(8,t68628)])
theorem t36793_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,4,8,0,3,2] [] [] t36793 = true := by
  dsimp only [t36793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68624_ok,t68625_ok,t68626_ok,t68627_ok,t68628_ok]
  decide +kernel
def t36792 : CertTree := (.branch false t68619 [(1,t68620),(3,t68621),(7,t68622),(8,t68623)])
theorem t36792_ok : checkTreeNode 12 85 9 [1,0,7,0,8,6,4,0,0,3,2] [] [] t36792 = true := by
  dsimp only [t36792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68619_ok,t68620_ok,t68621_ok,t68622_ok,t68623_ok]
  decide +kernel
def t36791 : CertTree := (.branch false t68614 [(1,t68615),(4,t68616),(7,t68617),(8,t68618)])
theorem t36791_ok : checkTreeNode 12 85 9 [1,0,7,8,0,6,4,0,0,3,2] [] [] t36791 = true := by
  dsimp only [t36791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68614_ok,t68615_ok,t68616_ok,t68617_ok,t68618_ok]
  decide +kernel
def t36790 : CertTree := (.advance 0 2 t68613)
theorem t36790_ok : checkTreeNode 12 85 9 [1,8,7,0,0,6,4,0,0,3,2] [] [] t36790 = true := by
  dsimp only [t36790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68613_ok]
  decide +kernel
def t36789 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t36789_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,4,0,0,3,2] [8] [] t36789 = true := by
  decide +kernel
def t36788 : CertTree := (.branch false t68607 [(2,t68608),(3,t68609),(4,t68610),(7,t68611),(8,t68612)])
theorem t36788_ok : checkTreeNode 12 85 9 [1,7,0,0,0,6,4,0,0,3,2] [] [] t36788 = true := by
  dsimp only [t36788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68607_ok,t68608_ok,t68609_ok,t68610_ok,t68611_ok,t68612_ok]
  decide +kernel
def t36787 : CertTree := (.conflictDup 6 8 8 11)
theorem t36787_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,8,7,3,2] [] [] t36787 = true := by
  decide +kernel
def t36786 : CertTree := (.conflictDup 5 7 8 11)
theorem t36786_ok : checkTreeNode 12 85 9 [1,0,0,0,6,8,4,0,7,3,2] [] [] t36786 = true := by
  decide +kernel
def t36785 : CertTree := (.branch false t68602 [(1,t68603),(2,t68604),(5,t68605),(7,t68606)])
theorem t36785_ok : checkTreeNode 12 85 9 [1,0,0,8,6,0,4,0,7,3,2] [] [] t36785 = true := by
  dsimp only [t36785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68602_ok,t68603_ok,t68604_ok,t68605_ok,t68606_ok]
  decide +kernel
def t36784 : CertTree := (.branch false t68597 [(1,t68598),(3,t68599),(5,t68600),(7,t68601)])
theorem t36784_ok : checkTreeNode 12 85 9 [1,0,8,0,6,0,4,0,7,3,2] [] [] t36784 = true := by
  dsimp only [t36784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68597_ok,t68598_ok,t68599_ok,t68600_ok,t68601_ok]
  decide +kernel
def t36783 : CertTree := (.advance 0 2 t68596)
theorem t36783_ok : checkTreeNode 12 85 9 [1,8,0,0,6,0,4,0,7,3,2] [] [] t36783 = true := by
  dsimp only [t36783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68596_ok]
  decide +kernel
def t36782 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36782_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,0,7,3,2] [8] [] t36782 = true := by
  decide +kernel
def t18562 : CertTree := (.branch false t36795 [(1,t36796),(2,t36797),(4,t36798),(7,t36799),(8,t36800)])
theorem t18562_ok : checkTreeNode 12 85 8 [1,0,0,7,0,6,4,0,0,3,2] [] [] t18562 = true := by
  dsimp only [t18562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36795_ok,t36796_ok,t36797_ok,t36798_ok,t36799_ok,t36800_ok]
  decide +kernel
def t18561 : CertTree := (.branch false t36789 [(1,t36790),(3,t36791),(4,t36792),(7,t36793),(8,t36794)])
theorem t18561_ok : checkTreeNode 12 85 8 [1,0,7,0,0,6,4,0,0,3,2] [] [] t18561 = true := by
  dsimp only [t18561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36789_ok,t36790_ok,t36791_ok,t36792_ok,t36793_ok,t36794_ok]
  decide +kernel
def t18560 : CertTree := (.advance 0 2 t36788)
theorem t18560_ok : checkTreeNode 12 85 8 [1,7,0,0,0,6,4,0,0,3,2] [] [] t18560 = true := by
  dsimp only [t18560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36788_ok]
  decide +kernel
def t18559 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t18559_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,4,0,0,3,2] [7] [] t18559 = true := by
  decide +kernel
def t18558 : CertTree := (.branch false t36782 [(1,t36783),(2,t36784),(3,t36785),(5,t36786),(7,t36787)])
theorem t18558_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,4,0,7,3,2] [] [] t18558 = true := by
  dsimp only [t18558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36782_ok,t36783_ok,t36784_ok,t36785_ok,t36786_ok,t36787_ok]
  decide +kernel
end Pure12L85
