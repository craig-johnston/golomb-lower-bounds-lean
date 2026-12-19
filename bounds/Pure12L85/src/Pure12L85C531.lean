import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190133 : CertTree := (.conflictDup 4 6 7 9)
theorem t190133_ok : checkTreeNode 12 85 14 [1,3,0,5,10,12,7,13,9,2,6] [] [] t190133 = true := by
  decide +kernel
def t190132 : CertTree := (.conflictDup 0 3 8 11)
theorem t190132_ok : checkTreeNode 12 85 14 [1,3,13,5,10,12,7,0,9,2,6] [] [] t190132 = true := by
  decide +kernel
def t190131 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190131_ok : checkTreeNode 12 85 14 [1,3,0,5,10,12,7,0,9,2,6] [13] [] t190131 = true := by
  decide +kernel
def t190130 : CertTree := (.conflictDup 3 5 8 11)
theorem t190130_ok : checkTreeNode 12 85 14 [1,3,0,5,13,7,9,11,10,2,6] [] [] t190130 = true := by
  decide +kernel
def t190129 : CertTree := (.conflictDup 2 4 8 11)
theorem t190129_ok : checkTreeNode 12 85 14 [1,3,13,5,0,7,9,11,10,2,6] [] [] t190129 = true := by
  decide +kernel
def t190128 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190128_ok : checkTreeNode 12 85 14 [1,3,0,5,0,7,9,11,10,2,6] [13] [] t190128 = true := by
  decide +kernel
def t190127 : CertTree := (.conflictDup 5 7 8 11)
theorem t190127_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,10,9,13,2,6] [] [] t190127 = true := by
  decide +kernel
def t190126 : CertTree := (.conflictDup 1 4 5 7)
theorem t190126_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,10,9,0,2,6] [] [] t190126 = true := by
  decide +kernel
def t190125 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190125_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,10,9,0,2,6] [13] [] t190125 = true := by
  decide +kernel
def t190124 : CertTree := (.conflictDup 5 7 8 11)
theorem t190124_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,11,9,13,2,6] [] [] t190124 = true := by
  decide +kernel
def t190123 : CertTree := (.conflictDup 1 4 5 7)
theorem t190123_ok : checkTreeNode 12 85 14 [1,3,13,5,7,10,11,9,0,2,6] [] [] t190123 = true := by
  decide +kernel
def t190122 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190122_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,11,9,0,2,6] [13] [] t190122 = true := by
  decide +kernel
def t190121 : CertTree := (.conflictDup 3 6 7 9)
theorem t190121_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,9,10,13,2,6] [] [] t190121 = true := by
  decide +kernel
def t190120 : CertTree := (.conflictDup 2 4 4 6)
theorem t190120_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,9,10,0,2,6] [] [] t190120 = true := by
  decide +kernel
def t190119 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190119_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,9,10,0,2,6] [13] [] t190119 = true := by
  decide +kernel
def t190118 : CertTree := (.conflictDup 4 7 7 10)
theorem t190118_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,9,11,13,2,6] [] [] t190118 = true := by
  decide +kernel
def t190117 : CertTree := (.conflictDup 0 3 4 6)
theorem t190117_ok : checkTreeNode 12 85 14 [1,3,13,5,7,10,9,11,0,2,6] [] [] t190117 = true := by
  decide +kernel
def t190116 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190116_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,9,11,0,2,6] [13] [] t190116 = true := by
  decide +kernel
def t164234 : CertTree := (.conflictDup 5 7 8 11)
theorem t164234_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,9,7,12,2,6] [] [] t164234 = true := by
  decide +kernel
def t164233 : CertTree := (.conflictDup 0 3 6 8)
theorem t164233_ok : checkTreeNode 12 85 13 [1,3,12,5,10,11,9,7,0,2,6] [] [] t164233 = true := by
  decide +kernel
def t164232 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164232_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,9,7,0,2,6] [12] [] t164232 = true := by
  decide +kernel
def t164231 : CertTree := (.conflictDup 4 6 8 11)
theorem t164231_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,10,7,12,2,6] [] [] t164231 = true := by
  decide +kernel
def t164230 : CertTree := (.conflictDup 2 4 6 8)
theorem t164230_ok : checkTreeNode 12 85 13 [1,3,12,5,11,9,10,7,0,2,6] [] [] t164230 = true := by
  decide +kernel
def t164229 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164229_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,10,7,0,2,6] [12] [] t164229 = true := by
  decide +kernel
def t164228 : CertTree := (.conflictDup 5 7 8 11)
theorem t164228_ok : checkTreeNode 12 85 13 [1,3,0,5,10,9,11,7,12,2,6] [] [] t164228 = true := by
  decide +kernel
def t164227 : CertTree := (.conflictDup 2 5 5 8)
theorem t164227_ok : checkTreeNode 12 85 13 [1,3,12,5,10,9,11,7,0,2,6] [] [] t164227 = true := by
  decide +kernel
def t164226 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164226_ok : checkTreeNode 12 85 13 [1,3,0,5,10,9,11,7,0,2,6] [12] [] t164226 = true := by
  decide +kernel
def t164225 : CertTree := (.conflictDup 3 6 7 11)
theorem t164225_ok : checkTreeNode 12 85 13 [1,3,0,5,9,12,10,7,11,2,6] [] [] t164225 = true := by
  decide +kernel
def t164224 : CertTree := (.conflictDup 2 5 7 11)
theorem t164224_ok : checkTreeNode 12 85 13 [1,3,12,5,9,0,10,7,11,2,6] [] [] t164224 = true := by
  decide +kernel
def t164223 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164223_ok : checkTreeNode 12 85 13 [1,3,0,5,9,0,10,7,11,2,6] [12] [] t164223 = true := by
  decide +kernel
def t164222 : CertTree := (.conflictDup 4 6 8 11)
theorem t164222_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,10,7,12,2,6] [] [] t164222 = true := by
  decide +kernel
def t164221 : CertTree := (.conflictDup 2 4 6 8)
theorem t164221_ok : checkTreeNode 12 85 13 [1,3,12,5,9,11,10,7,0,2,6] [] [] t164221 = true := by
  decide +kernel
def t164220 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164220_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,10,7,0,2,6] [12] [] t164220 = true := by
  decide +kernel
def t164219 : CertTree := (.conflictDup 3 5 8 10)
theorem t164219_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,11,7,12,2,6] [] [] t164219 = true := by
  decide +kernel
def t164218 : CertTree := (.conflictDup 0 4 5 7)
theorem t164218_ok : checkTreeNode 12 85 13 [1,3,12,5,9,10,11,7,0,2,6] [] [] t164218 = true := by
  decide +kernel
def t164217 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164217_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,11,7,0,2,6] [12] [] t164217 = true := by
  decide +kernel
def t164216 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t164216_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,7,12,9,2,6] [] [] t164216 = true := by
  decide +kernel
def t164215 : CertTree := (.branch false t190131 [(2,t190132),(7,t190133)])
theorem t164215_ok : checkTreeNode 12 85 13 [1,3,0,5,10,12,7,0,9,2,6] [] [] t164215 = true := by
  dsimp only [t164215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190131_ok,t190132_ok,t190133_ok]
  decide +kernel
def t164214 : CertTree := (.conflictDup 2 4 8 11)
theorem t164214_ok : checkTreeNode 12 85 13 [1,3,12,5,10,0,7,0,9,2,6] [] [] t164214 = true := by
  decide +kernel
def t164213 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164213_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,7,0,9,2,6] [12] [] t164213 = true := by
  decide +kernel
def t164212 : CertTree := (.conflictDup 5 7 8 11)
theorem t164212_ok : checkTreeNode 12 85 13 [1,3,0,5,10,12,7,9,11,2,6] [] [] t164212 = true := by
  decide +kernel
def t164211 : CertTree := (.conflictDup 1 4 7 9)
theorem t164211_ok : checkTreeNode 12 85 13 [1,3,12,5,10,0,7,9,11,2,6] [] [] t164211 = true := by
  decide +kernel
def t164210 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164210_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,7,9,11,2,6] [12] [] t164210 = true := by
  decide +kernel
def t164209 : CertTree := (.conflictDup 4 6 7 9)
theorem t164209_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,7,9,12,2,6] [] [] t164209 = true := by
  decide +kernel
def t164208 : CertTree := (.conflictDup 0 3 6 8)
theorem t164208_ok : checkTreeNode 12 85 13 [1,3,12,5,10,11,7,9,0,2,6] [] [] t164208 = true := by
  decide +kernel
def t164207 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164207_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,7,9,0,2,6] [12] [] t164207 = true := by
  decide +kernel
def t164206 : CertTree := (.conflictDup 4 6 7 9)
theorem t164206_ok : checkTreeNode 12 85 13 [1,3,0,5,12,9,7,10,11,2,6] [] [] t164206 = true := by
  decide +kernel
def t164205 : CertTree := (.conflictDup 0 4 7 9)
theorem t164205_ok : checkTreeNode 12 85 13 [1,3,12,5,0,9,7,10,11,2,6] [] [] t164205 = true := by
  decide +kernel
def t164204 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164204_ok : checkTreeNode 12 85 13 [1,3,0,5,0,9,7,10,11,2,6] [12] [] t164204 = true := by
  decide +kernel
def t164203 : CertTree := (.conflictDup 3 7 7 11)
theorem t164203_ok : checkTreeNode 12 85 13 [1,3,0,5,10,9,7,11,12,2,6] [] [] t164203 = true := by
  decide +kernel
def t164202 : CertTree := (.conflictDup 2 5 5 8)
theorem t164202_ok : checkTreeNode 12 85 13 [1,3,12,5,10,9,7,11,0,2,6] [] [] t164202 = true := by
  decide +kernel
def t164201 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164201_ok : checkTreeNode 12 85 13 [1,3,0,5,10,9,7,11,0,2,6] [12] [] t164201 = true := by
  decide +kernel
def t164200 : CertTree := (.conflictDup 5 7 8 11)
theorem t164200_ok : checkTreeNode 12 85 13 [1,3,0,5,9,12,7,10,11,2,6] [] [] t164200 = true := by
  decide +kernel
def t164199 : CertTree := (.conflictDup 1 5 7 11)
theorem t164199_ok : checkTreeNode 12 85 13 [1,3,12,5,9,0,7,10,11,2,6] [] [] t164199 = true := by
  decide +kernel
def t164198 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164198_ok : checkTreeNode 12 85 13 [1,3,0,5,9,0,7,10,11,2,6] [12] [] t164198 = true := by
  decide +kernel
def t164197 : CertTree := (.conflictDup 4 6 8 11)
theorem t164197_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,7,10,12,2,6] [] [] t164197 = true := by
  decide +kernel
def t164196 : CertTree := (.conflictDup 2 4 6 8)
theorem t164196_ok : checkTreeNode 12 85 13 [1,3,12,5,9,11,7,10,0,2,6] [] [] t164196 = true := by
  decide +kernel
def t164195 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164195_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,7,10,0,2,6] [12] [] t164195 = true := by
  decide +kernel
def t164194 : CertTree := (.conflictDup 3 5 8 10)
theorem t164194_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,7,11,12,2,6] [] [] t164194 = true := by
  decide +kernel
def t164193 : CertTree := (.conflictDup 2 4 5 7)
theorem t164193_ok : checkTreeNode 12 85 13 [1,3,12,5,9,10,7,11,0,2,6] [] [] t164193 = true := by
  decide +kernel
def t164192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164192_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,7,11,0,2,6] [12] [] t164192 = true := by
  decide +kernel
def t164191 : CertTree := (.conflictDup 3 6 7 10)
theorem t164191_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,10,9,12,2,6] [] [] t164191 = true := by
  decide +kernel
def t164190 : CertTree := (.conflictDup 2 4 5 7)
theorem t164190_ok : checkTreeNode 12 85 13 [1,3,12,5,11,7,10,9,0,2,6] [] [] t164190 = true := by
  decide +kernel
def t164189 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164189_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,10,9,0,2,6] [12] [] t164189 = true := by
  decide +kernel
def t164188 : CertTree := (.conflictDup 6 8 8 11)
theorem t164188_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,11,9,12,2,6] [] [] t164188 = true := by
  decide +kernel
def t164187 : CertTree := (.conflictDup 1 4 6 8)
theorem t164187_ok : checkTreeNode 12 85 13 [1,3,12,5,10,7,11,9,0,2,6] [] [] t164187 = true := by
  decide +kernel
def t164186 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164186_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,11,9,0,2,6] [12] [] t164186 = true := by
  decide +kernel
def t164185 : CertTree := (.branch false t190128 [(2,t190129),(4,t190130)])
theorem t164185_ok : checkTreeNode 12 85 13 [1,3,0,5,0,7,9,11,10,2,6] [] [] t164185 = true := by
  dsimp only [t164185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190128_ok,t190129_ok,t190130_ok]
  decide +kernel
def t164184 : CertTree := (.conflictDup 3 7 7 11)
theorem t164184_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,9,12,11,2,6] [] [] t164184 = true := by
  decide +kernel
def t164183 : CertTree := (.conflictDup 0 3 5 7)
theorem t164183_ok : checkTreeNode 12 85 13 [1,3,12,5,10,7,9,0,11,2,6] [] [] t164183 = true := by
  decide +kernel
def t164182 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164182_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,9,0,11,2,6] [12] [] t164182 = true := by
  decide +kernel
def t164181 : CertTree := (.conflictDup 6 8 8 11)
theorem t164181_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,9,11,12,2,6] [] [] t164181 = true := by
  decide +kernel
def t164180 : CertTree := (.conflictDup 1 4 6 8)
theorem t164180_ok : checkTreeNode 12 85 13 [1,3,12,5,10,7,9,11,0,2,6] [] [] t164180 = true := by
  decide +kernel
def t164179 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164179_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,9,11,0,2,6] [12] [] t164179 = true := by
  decide +kernel
def t164178 : CertTree := (.conflictDup 3 7 7 11)
theorem t164178_ok : checkTreeNode 12 85 13 [1,3,0,5,9,7,10,12,11,2,6] [] [] t164178 = true := by
  decide +kernel
def t164177 : CertTree := (.conflictDup 2 4 5 7)
theorem t164177_ok : checkTreeNode 12 85 13 [1,3,12,5,9,7,10,0,11,2,6] [] [] t164177 = true := by
  decide +kernel
def t164176 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164176_ok : checkTreeNode 12 85 13 [1,3,0,5,9,7,10,0,11,2,6] [12] [] t164176 = true := by
  decide +kernel
def t164175 : CertTree := (.branch false t190125 [(2,t190126),(8,t190127)])
theorem t164175_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,10,9,0,2,6] [] [] t164175 = true := by
  dsimp only [t164175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190125_ok,t190126_ok,t190127_ok]
  decide +kernel
def t164174 : CertTree := (.branch false t190122 [(2,t190123),(8,t190124)])
theorem t164174_ok : checkTreeNode 12 85 13 [1,3,0,5,7,10,11,9,0,2,6] [] [] t164174 = true := by
  dsimp only [t164174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190122_ok,t190123_ok,t190124_ok]
  decide +kernel
def t164173 : CertTree := (.branch false t190119 [(2,t190120),(8,t190121)])
theorem t164173_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,9,10,0,2,6] [] [] t164173 = true := by
  dsimp only [t164173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190119_ok,t190120_ok,t190121_ok]
  decide +kernel
def t164172 : CertTree := (.branch false t190116 [(2,t190117),(8,t190118)])
theorem t164172_ok : checkTreeNode 12 85 13 [1,3,0,5,7,10,9,11,0,2,6] [] [] t164172 = true := by
  dsimp only [t164172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190116_ok,t190117_ok,t190118_ok]
  decide +kernel
def t126894 : CertTree := (.conflictDup 5 7 8 11)
theorem t126894_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,9,7,11,2,6] [] [] t126894 = true := by
  decide +kernel
def t126893 : CertTree := (.conflictDup 3 5 6 8)
theorem t126893_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,9,7,0,2,6] [] [] t126893 = true := by
  decide +kernel
def t126892 : CertTree := (.conflictDup 2 4 6 8)
theorem t126892_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,9,7,0,2,6] [] [] t126892 = true := by
  decide +kernel
def t126891 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126891_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,9,7,0,2,6] [11] [] t126891 = true := by
  decide +kernel
def t126890 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t126890_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,9,7,11,2,6] [] [] t126890 = true := by
  decide +kernel
def t126889 : CertTree := (.branch false t164232 [(2,t164233),(8,t164234)])
theorem t126889_ok : checkTreeNode 12 85 12 [1,3,0,5,10,11,9,7,0,2,6] [] [] t126889 = true := by
  dsimp only [t126889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164232_ok,t164233_ok,t164234_ok]
  decide +kernel
def t126888 : CertTree := (.conflictDup 2 4 6 8)
theorem t126888_ok : checkTreeNode 12 85 12 [1,3,11,5,10,0,9,7,0,2,6] [] [] t126888 = true := by
  decide +kernel
def t126887 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126887_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,9,7,0,2,6] [11] [] t126887 = true := by
  decide +kernel
def t126886 : CertTree := (.conflictDup 5 7 8 11)
theorem t126886_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,10,7,11,2,6] [] [] t126886 = true := by
  decide +kernel
def t126885 : CertTree := (.branch false t164229 [(2,t164230),(8,t164231)])
theorem t126885_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,10,7,0,2,6] [] [] t126885 = true := by
  dsimp only [t126885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164229_ok,t164230_ok,t164231_ok]
  decide +kernel
def t126884 : CertTree := (.conflictDup 1 4 5 7)
theorem t126884_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,10,7,0,2,6] [] [] t126884 = true := by
  decide +kernel
def t126883 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126883_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,10,7,0,2,6] [11] [] t126883 = true := by
  decide +kernel
def t126882 : CertTree := (.conflictDup 4 6 8 11)
theorem t126882_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,0,7,11,2,6] [] [] t126882 = true := by
  decide +kernel
def t126881 : CertTree := (.branch false t164226 [(2,t164227),(8,t164228)])
theorem t126881_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,11,7,0,2,6] [] [] t126881 = true := by
  dsimp only [t126881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164226_ok,t164227_ok,t164228_ok]
  decide +kernel
def t126880 : CertTree := (.conflictDup 1 4 4 6)
theorem t126880_ok : checkTreeNode 12 85 12 [1,3,11,5,10,9,0,7,0,2,6] [] [] t126880 = true := by
  decide +kernel
def t126879 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126879_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,0,7,0,2,6] [11] [] t126879 = true := by
  decide +kernel
def t126878 : CertTree := (.branch false t164223 [(2,t164224),(5,t164225)])
theorem t126878_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,10,7,11,2,6] [] [] t126878 = true := by
  dsimp only [t126878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164223_ok,t164224_ok,t164225_ok]
  decide +kernel
def t126877 : CertTree := (.branch false t164220 [(2,t164221),(8,t164222)])
theorem t126877_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,10,7,0,2,6] [] [] t126877 = true := by
  dsimp only [t126877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164220_ok,t164221_ok,t164222_ok]
  decide +kernel
def t126876 : CertTree := (.conflictDup 1 3 3 5)
theorem t126876_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,10,7,0,2,6] [] [] t126876 = true := by
  decide +kernel
def t126875 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126875_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,10,7,0,2,6] [11] [] t126875 = true := by
  decide +kernel
def t126874 : CertTree := (.conflictDup 4 6 8 11)
theorem t126874_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,0,7,11,2,6] [] [] t126874 = true := by
  decide +kernel
def t126873 : CertTree := (.branch false t164217 [(2,t164218),(8,t164219)])
theorem t126873_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,11,7,0,2,6] [] [] t126873 = true := by
  dsimp only [t126873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164217_ok,t164218_ok,t164219_ok]
  decide +kernel
def t126872 : CertTree := (.conflictDup 1 4 4 6)
theorem t126872_ok : checkTreeNode 12 85 12 [1,3,11,5,9,10,0,7,0,2,6] [] [] t126872 = true := by
  decide +kernel
def t126871 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126871_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,0,7,0,2,6] [11] [] t126871 = true := by
  decide +kernel
def t126870 : CertTree := (.branch false t164213 [(2,t164214),(5,t164215),(7,t164216)])
theorem t126870_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,7,0,9,2,6] [] [] t126870 = true := by
  dsimp only [t126870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164213_ok,t164214_ok,t164215_ok,t164216_ok]
  decide +kernel
def t126869 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t126869_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,7,9,11,2,6] [] [] t126869 = true := by
  decide +kernel
def t126868 : CertTree := (.conflictDup 3 5 6 8)
theorem t126868_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,7,9,0,2,6] [] [] t126868 = true := by
  decide +kernel
def t126867 : CertTree := (.conflictDup 2 4 6 8)
theorem t126867_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,7,9,0,2,6] [] [] t126867 = true := by
  decide +kernel
def t126866 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126866_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,7,9,0,2,6] [11] [] t126866 = true := by
  decide +kernel
def t126865 : CertTree := (.branch false t164210 [(2,t164211),(5,t164212)])
theorem t126865_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,7,9,11,2,6] [] [] t126865 = true := by
  dsimp only [t126865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164210_ok,t164211_ok,t164212_ok]
  decide +kernel
def t126864 : CertTree := (.branch false t164207 [(2,t164208),(8,t164209)])
theorem t126864_ok : checkTreeNode 12 85 12 [1,3,0,5,10,11,7,9,0,2,6] [] [] t126864 = true := by
  dsimp only [t126864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164207_ok,t164208_ok,t164209_ok]
  decide +kernel
def t126863 : CertTree := (.conflictDup 2 4 6 8)
theorem t126863_ok : checkTreeNode 12 85 12 [1,3,11,5,10,0,7,9,0,2,6] [] [] t126863 = true := by
  decide +kernel
def t126862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126862_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,7,9,0,2,6] [11] [] t126862 = true := by
  decide +kernel
def t126861 : CertTree := (.conflictDup 6 8 8 11)
theorem t126861_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,7,11,10,2,6] [] [] t126861 = true := by
  decide +kernel
def t126860 : CertTree := (.conflictDup 3 5 5 7)
theorem t126860_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,7,0,10,2,6] [] [] t126860 = true := by
  decide +kernel
def t126859 : CertTree := (.conflictDup 2 4 5 7)
theorem t126859_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,7,0,10,2,6] [] [] t126859 = true := by
  decide +kernel
def t126858 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126858_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,7,0,10,2,6] [11] [] t126858 = true := by
  decide +kernel
def t126857 : CertTree := (.branch false t164204 [(2,t164205),(4,t164206)])
theorem t126857_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,7,10,11,2,6] [] [] t126857 = true := by
  dsimp only [t126857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164204_ok,t164205_ok,t164206_ok]
  decide +kernel
def t126856 : CertTree := (.conflictDup 3 5 5 7)
theorem t126856_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,7,10,0,2,6] [] [] t126856 = true := by
  decide +kernel
def t126855 : CertTree := (.conflictDup 2 4 5 7)
theorem t126855_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,7,10,0,2,6] [] [] t126855 = true := by
  decide +kernel
def t126854 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126854_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,7,10,0,2,6] [11] [] t126854 = true := by
  decide +kernel
def t126853 : CertTree := (.conflictDup 4 6 8 11)
theorem t126853_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,7,0,11,2,6] [] [] t126853 = true := by
  decide +kernel
def t126852 : CertTree := (.branch false t164201 [(2,t164202),(8,t164203)])
theorem t126852_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,7,11,0,2,6] [] [] t126852 = true := by
  dsimp only [t126852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164201_ok,t164202_ok,t164203_ok]
  decide +kernel
def t126851 : CertTree := (.conflictDup 2 4 5 7)
theorem t126851_ok : checkTreeNode 12 85 12 [1,3,11,5,10,9,7,0,0,2,6] [] [] t126851 = true := by
  decide +kernel
def t126850 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126850_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,7,0,0,2,6] [11] [] t126850 = true := by
  decide +kernel
def t126849 : CertTree := (.conflictDup 6 8 8 11)
theorem t126849_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,11,10,2,6] [] [] t126849 = true := by
  decide +kernel
def t126848 : CertTree := (.conflictDup 5 7 8 11)
theorem t126848_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,7,0,10,2,6] [] [] t126848 = true := by
  decide +kernel
def t126847 : CertTree := (.conflictDup 1 3 3 5)
theorem t126847_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,7,0,10,2,6] [] [] t126847 = true := by
  decide +kernel
def t126846 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126846_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,0,10,2,6] [11] [] t126846 = true := by
  decide +kernel
def t126845 : CertTree := (.branch false t164198 [(2,t164199),(5,t164200)])
theorem t126845_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,10,11,2,6] [] [] t126845 = true := by
  dsimp only [t126845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164198_ok,t164199_ok,t164200_ok]
  decide +kernel
def t126844 : CertTree := (.branch false t164195 [(2,t164196),(8,t164197)])
theorem t126844_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,7,10,0,2,6] [] [] t126844 = true := by
  dsimp only [t126844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164195_ok,t164196_ok,t164197_ok]
  decide +kernel
def t126843 : CertTree := (.conflictDup 1 3 3 5)
theorem t126843_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,7,10,0,2,6] [] [] t126843 = true := by
  decide +kernel
def t126842 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126842_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,10,0,2,6] [11] [] t126842 = true := by
  decide +kernel
def t126841 : CertTree := (.conflictDup 4 6 8 11)
theorem t126841_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,7,0,11,2,6] [] [] t126841 = true := by
  decide +kernel
def t126840 : CertTree := (.branch false t164192 [(2,t164193),(8,t164194)])
theorem t126840_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,7,11,0,2,6] [] [] t126840 = true := by
  dsimp only [t126840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164192_ok,t164193_ok,t164194_ok]
  decide +kernel
def t126839 : CertTree := (.conflictDup 1 4 4 6)
theorem t126839_ok : checkTreeNode 12 85 12 [1,3,11,5,9,10,7,0,0,2,6] [] [] t126839 = true := by
  decide +kernel
def t126838 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126838_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,7,0,0,2,6] [11] [] t126838 = true := by
  decide +kernel
def t126837 : CertTree := (.conflictDup 5 7 8 11)
theorem t126837_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,11,9,10,2,6] [] [] t126837 = true := by
  decide +kernel
def t126836 : CertTree := (.conflictDup 4 6 8 11)
theorem t126836_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,0,9,10,2,6] [] [] t126836 = true := by
  decide +kernel
def t126835 : CertTree := (.conflictDup 1 4 7 9)
theorem t126835_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,0,9,10,2,6] [] [] t126835 = true := by
  decide +kernel
def t126834 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t126834_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,0,9,10,2,6] [11] [] t126834 = true := by
  decide +kernel
def t126833 : CertTree := (.conflictDup 6 8 8 11)
theorem t126833_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,10,9,11,2,6] [] [] t126833 = true := by
  decide +kernel
def t126832 : CertTree := (.branch false t164189 [(2,t164190),(8,t164191)])
theorem t126832_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,10,9,0,2,6] [] [] t126832 = true := by
  dsimp only [t126832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164189_ok,t164190_ok,t164191_ok]
  decide +kernel
def t126831 : CertTree := (.conflictDup 1 4 6 8)
theorem t126831_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,10,9,0,2,6] [] [] t126831 = true := by
  decide +kernel
def t126830 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126830_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,10,9,0,2,6] [11] [] t126830 = true := by
  decide +kernel
def t126829 : CertTree := (.conflictDup 3 6 7 10)
theorem t126829_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,0,9,11,2,6] [] [] t126829 = true := by
  decide +kernel
def t126828 : CertTree := (.branch false t164186 [(2,t164187),(8,t164188)])
theorem t126828_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,11,9,0,2,6] [] [] t126828 = true := by
  dsimp only [t126828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164186_ok,t164187_ok,t164188_ok]
  decide +kernel
def t126827 : CertTree := (.conflictDup 0 3 3 5)
theorem t126827_ok : checkTreeNode 12 85 12 [1,3,11,5,10,7,0,9,0,2,6] [] [] t126827 = true := by
  decide +kernel
def t126826 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126826_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,0,9,0,2,6] [11] [] t126826 = true := by
  decide +kernel
def t126825 : CertTree := (.advance 8 10 t164185)
theorem t126825_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,11,10,2,6] [] [] t126825 = true := by
  dsimp only [t126825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164185_ok]
  decide +kernel
def t126824 : CertTree := (.conflictDup 4 6 8 11)
theorem t126824_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,9,0,10,2,6] [] [] t126824 = true := by
  decide +kernel
def t126823 : CertTree := (.conflictDup 2 4 5 7)
theorem t126823_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,9,0,10,2,6] [] [] t126823 = true := by
  decide +kernel
def t126822 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126822_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,0,10,2,6] [11] [] t126822 = true := by
  decide +kernel
def t126821 : CertTree := (.conflictDup 6 8 8 11)
theorem t126821_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,10,11,2,6] [] [] t126821 = true := by
  decide +kernel
def t126820 : CertTree := (.conflictDup 3 5 5 7)
theorem t126820_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,9,10,0,2,6] [] [] t126820 = true := by
  decide +kernel
def t126819 : CertTree := (.conflictDup 1 4 6 8)
theorem t126819_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,9,10,0,2,6] [] [] t126819 = true := by
  decide +kernel
def t126818 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126818_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,10,0,2,6] [11] [] t126818 = true := by
  decide +kernel
def t126817 : CertTree := (.branch false t164182 [(2,t164183),(7,t164184)])
theorem t126817_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,9,0,11,2,6] [] [] t126817 = true := by
  dsimp only [t126817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164182_ok,t164183_ok,t164184_ok]
  decide +kernel
def t126816 : CertTree := (.branch false t164179 [(2,t164180),(8,t164181)])
theorem t126816_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,9,11,0,2,6] [] [] t126816 = true := by
  dsimp only [t126816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164179_ok,t164180_ok,t164181_ok]
  decide +kernel
def t126815 : CertTree := (.conflictDup 2 4 5 7)
theorem t126815_ok : checkTreeNode 12 85 12 [1,3,11,5,10,7,9,0,0,2,6] [] [] t126815 = true := by
  decide +kernel
def t126814 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126814_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,9,0,0,2,6] [11] [] t126814 = true := by
  decide +kernel
def t126813 : CertTree := (.conflictDup 3 6 7 9)
theorem t126813_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,0,11,10,2,6] [] [] t126813 = true := by
  decide +kernel
def t126812 : CertTree := (.conflictDup 5 7 8 11)
theorem t126812_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,11,0,10,2,6] [] [] t126812 = true := by
  decide +kernel
def t126811 : CertTree := (.conflictDup 2 4 4 6)
theorem t126811_ok : checkTreeNode 12 85 12 [1,3,11,5,9,7,0,0,10,2,6] [] [] t126811 = true := by
  decide +kernel
def t126810 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t126810_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,0,0,10,2,6] [11] [] t126810 = true := by
  decide +kernel
def t126809 : CertTree := (.conflictDup 3 6 7 9)
theorem t126809_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,0,10,11,2,6] [] [] t126809 = true := by
  decide +kernel
def t126808 : CertTree := (.conflictDup 3 6 6 8)
theorem t126808_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,11,10,0,2,6] [] [] t126808 = true := by
  decide +kernel
def t126807 : CertTree := (.conflictDup 2 4 4 6)
theorem t126807_ok : checkTreeNode 12 85 12 [1,3,11,5,9,7,0,10,0,2,6] [] [] t126807 = true := by
  decide +kernel
def t126806 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126806_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,0,10,0,2,6] [11] [] t126806 = true := by
  decide +kernel
def t126805 : CertTree := (.branch false t164176 [(2,t164177),(7,t164178)])
theorem t126805_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,10,0,11,2,6] [] [] t126805 = true := by
  dsimp only [t126805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164176_ok,t164177_ok,t164178_ok]
  decide +kernel
def t126804 : CertTree := (.conflictDup 3 6 6 8)
theorem t126804_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,10,11,0,2,6] [] [] t126804 = true := by
  decide +kernel
def t126803 : CertTree := (.conflictDup 2 4 4 6)
theorem t126803_ok : checkTreeNode 12 85 12 [1,3,11,5,9,7,10,0,0,2,6] [] [] t126803 = true := by
  decide +kernel
def t126802 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126802_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,10,0,0,2,6] [11] [] t126802 = true := by
  decide +kernel
def t126801 : CertTree := (.conflictDup 6 8 8 11)
theorem t126801_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,10,9,11,2,6] [] [] t126801 = true := by
  decide +kernel
def t126800 : CertTree := (.advance 3 5 t164175)
theorem t126800_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,10,9,0,2,6] [] [] t126800 = true := by
  dsimp only [t126800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164175_ok]
  decide +kernel
def t126799 : CertTree := (.conflictDup 1 4 6 8)
theorem t126799_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,10,9,0,2,6] [] [] t126799 = true := by
  decide +kernel
def t126798 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126798_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,10,9,0,2,6] [11] [] t126798 = true := by
  decide +kernel
def t126797 : CertTree := (.conflictDup 3 6 7 10)
theorem t126797_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,0,9,11,2,6] [] [] t126797 = true := by
  decide +kernel
def t126796 : CertTree := (.advance 3 5 t164174)
theorem t126796_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,11,9,0,2,6] [] [] t126796 = true := by
  dsimp only [t126796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164174_ok]
  decide +kernel
def t126795 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t126795_ok : checkTreeNode 12 85 12 [1,3,11,5,7,10,0,9,0,2,6] [] [] t126795 = true := by
  decide +kernel
def t126794 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126794_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,0,9,0,2,6] [11] [] t126794 = true := by
  decide +kernel
def t126793 : CertTree := (.conflictDup 6 8 8 11)
theorem t126793_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,10,11,2,6] [] [] t126793 = true := by
  decide +kernel
def t126792 : CertTree := (.advance 3 5 t164173)
theorem t126792_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,9,10,0,2,6] [] [] t126792 = true := by
  dsimp only [t126792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164173_ok]
  decide +kernel
def t126791 : CertTree := (.conflictDup 1 4 6 8)
theorem t126791_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,9,10,0,2,6] [] [] t126791 = true := by
  decide +kernel
def t126790 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126790_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,10,0,2,6] [11] [] t126790 = true := by
  decide +kernel
def t126789 : CertTree := (.conflictDup 5 7 8 11)
theorem t126789_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,9,0,11,2,6] [] [] t126789 = true := by
  decide +kernel
def t126788 : CertTree := (.advance 3 5 t164172)
theorem t126788_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,9,11,0,2,6] [] [] t126788 = true := by
  dsimp only [t126788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164172_ok]
  decide +kernel
def t126787 : CertTree := (.conflictDup 1 4 5 7)
theorem t126787_ok : checkTreeNode 12 85 12 [1,3,11,5,7,10,9,0,0,2,6] [] [] t126787 = true := by
  decide +kernel
def t126786 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126786_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,9,0,0,2,6] [11] [] t126786 = true := by
  decide +kernel
def t126785 : CertTree := (.conflictDup 3 6 7 9)
theorem t126785_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,0,10,11,2,6] [] [] t126785 = true := by
  decide +kernel
def t126784 : CertTree := (.conflictDup 3 6 6 8)
theorem t126784_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,11,10,0,2,6] [] [] t126784 = true := by
  decide +kernel
def t126783 : CertTree := (.conflictDup 2 4 4 6)
theorem t126783_ok : checkTreeNode 12 85 12 [1,3,11,5,7,9,0,10,0,2,6] [] [] t126783 = true := by
  decide +kernel
def t126782 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126782_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,0,10,0,2,6] [11] [] t126782 = true := by
  decide +kernel
def t126781 : CertTree := (.conflictDup 5 7 8 11)
theorem t126781_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,10,0,11,2,6] [] [] t126781 = true := by
  decide +kernel
def t126780 : CertTree := (.conflictDup 3 6 6 8)
theorem t126780_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,10,11,0,2,6] [] [] t126780 = true := by
  decide +kernel
def t126779 : CertTree := (.conflictDup 1 4 5 7)
theorem t126779_ok : checkTreeNode 12 85 12 [1,3,11,5,7,9,10,0,0,2,6] [] [] t126779 = true := by
  decide +kernel
def t126778 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126778_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,10,0,0,2,6] [11] [] t126778 = true := by
  decide +kernel
def t90041 : CertTree := (.dual 9997 [(333,p 0x9a2394834518828c2),(667,p 0x89e31482c418820c2),(333,p 0x89e314824418820c2),(667,p 0x1a294a)] [])
theorem t90041_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,9,7,10,2,6] [] [] t90041 = true := by
  decide +kernel
def t90040 : CertTree := (.branch false t126891 [(2,t126892),(4,t126893),(8,t126894)])
theorem t90040_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,9,7,0,2,6] [] [] t90040 = true := by
  dsimp only [t90040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126891_ok,t126892_ok,t126893_ok,t126894_ok]
  decide +kernel
def t90039 : CertTree := (.branch false t126887 [(2,t126888),(5,t126889),(8,t126890)])
theorem t90039_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,9,7,0,2,6] [] [] t90039 = true := by
  dsimp only [t90039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126887_ok,t126888_ok,t126889_ok,t126890_ok]
  decide +kernel
def t90038 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t90038_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,9,7,0,2,6] [] [] t90038 = true := by
  decide +kernel
def t90037 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90037_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,9,7,0,2,6] [10] [] t90037 = true := by
  decide +kernel
def t90036 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t90036_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,0,7,10,2,6] [] [] t90036 = true := by
  decide +kernel
def t90035 : CertTree := (.branch false t126883 [(2,t126884),(4,t126885),(8,t126886)])
theorem t90035_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,10,7,0,2,6] [] [] t90035 = true := by
  dsimp only [t90035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126883_ok,t126884_ok,t126885_ok,t126886_ok]
  decide +kernel
def t90034 : CertTree := (.branch false t126879 [(2,t126880),(6,t126881),(8,t126882)])
theorem t90034_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,0,7,0,2,6] [] [] t90034 = true := by
  dsimp only [t90034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126879_ok,t126880_ok,t126881_ok,t126882_ok]
  decide +kernel
def t90033 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t90033_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,0,7,0,2,6] [] [] t90033 = true := by
  decide +kernel
def t90032 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90032_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,0,7,0,2,6] [10] [] t90032 = true := by
  decide +kernel
def t90031 : CertTree := (.dual 10002 [(1667,p 0x133c6314318824418820c2),(3333,p 0x1e318c)] [])
theorem t90031_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,0,7,10,2,6] [] [] t90031 = true := by
  decide +kernel
def t90030 : CertTree := (.branch false t126875 [(2,t126876),(5,t126877),(8,t126878)])
theorem t90030_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,10,7,0,2,6] [] [] t90030 = true := by
  dsimp only [t90030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126875_ok,t126876_ok,t126877_ok,t126878_ok]
  decide +kernel
def t90029 : CertTree := (.branch false t126871 [(2,t126872),(6,t126873),(8,t126874)])
theorem t90029_ok : checkTreeNode 12 85 11 [1,3,0,5,9,10,0,7,0,2,6] [] [] t90029 = true := by
  dsimp only [t90029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126871_ok,t126872_ok,t126873_ok,t126874_ok]
  decide +kernel
def t90028 : CertTree := (.conflictDup 0 3 3 5)
theorem t90028_ok : checkTreeNode 12 85 11 [1,3,10,5,9,0,0,7,0,2,6] [] [] t90028 = true := by
  decide +kernel
def t90027 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90027_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,0,7,0,2,6] [10] [] t90027 = true := by
  decide +kernel
def t90026 : CertTree := (.conflictDup 6 8 8 11)
theorem t90026_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,10,9,2,6] [] [] t90026 = true := by
  decide +kernel
def t90025 : CertTree := (.conflictDup 5 7 8 11)
theorem t90025_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,7,0,9,2,6] [] [] t90025 = true := by
  decide +kernel
def t90024 : CertTree := (.advance 8 10 t126870)
theorem t90024_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,7,0,9,2,6] [] [] t90024 = true := by
  dsimp only [t90024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126870_ok]
  decide +kernel
def t90023 : CertTree := (.dual 8 [(1,p 0x4c941c79a2948),(1,p 0x44841c79a2948),(1,p 0x44841c7962948)] [])
theorem t90023_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,7,0,9,2,6] [] [] t90023 = true := by
  decide +kernel
def t90022 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t90022_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,0,9,2,6] [10] [] t90022 = true := by
  decide +kernel
def t90021 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t90021_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,9,10,2,6] [] [] t90021 = true := by
  decide +kernel
def t90020 : CertTree := (.branch false t126866 [(2,t126867),(4,t126868),(8,t126869)])
theorem t90020_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,7,9,0,2,6] [] [] t90020 = true := by
  dsimp only [t90020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126866_ok,t126867_ok,t126868_ok,t126869_ok]
  decide +kernel
def t90019 : CertTree := (.branch false t126862 [(2,t126863),(5,t126864),(8,t126865)])
theorem t90019_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,7,9,0,2,6] [] [] t90019 = true := by
  dsimp only [t90019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126862_ok,t126863_ok,t126864_ok,t126865_ok]
  decide +kernel
def t90018 : CertTree := (.dual 10002 [(417,p 0x5cb4a05a4e4511ca40a51852882942),(833,p 0xb92940949c8962948),(2083,p 0x94a47962948)] [])
theorem t90018_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,7,9,0,2,6] [] [] t90018 = true := by
  decide +kernel
def t90017 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90017_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,9,0,2,6] [10] [] t90017 = true := by
  decide +kernel
def t90016 : CertTree := (.branch false t126858 [(2,t126859),(4,t126860),(7,t126861)])
theorem t90016_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,0,10,2,6] [] [] t90016 = true := by
  dsimp only [t90016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126858_ok,t126859_ok,t126860_ok,t126861_ok]
  decide +kernel
def t90015 : CertTree := (.branch false t126854 [(2,t126855),(4,t126856),(8,t126857)])
theorem t90015_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,10,0,2,6] [] [] t90015 = true := by
  dsimp only [t90015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126854_ok,t126855_ok,t126856_ok,t126857_ok]
  decide +kernel
def t90014 : CertTree := (.branch false t126850 [(2,t126851),(7,t126852),(8,t126853)])
theorem t90014_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,7,0,0,2,6] [] [] t90014 = true := by
  dsimp only [t90014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126850_ok,t126851_ok,t126852_ok,t126853_ok]
  decide +kernel
def t90013 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t90013_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,7,0,0,2,6] [] [] t90013 = true := by
  decide +kernel
def t90012 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90012_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,0,0,2,6] [10] [] t90012 = true := by
  decide +kernel
def t90011 : CertTree := (.branch false t126846 [(2,t126847),(5,t126848),(7,t126849)])
theorem t90011_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,7,0,10,2,6] [] [] t90011 = true := by
  dsimp only [t90011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126846_ok,t126847_ok,t126848_ok,t126849_ok]
  decide +kernel
def t90010 : CertTree := (.branch false t126842 [(2,t126843),(5,t126844),(8,t126845)])
theorem t90010_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,7,10,0,2,6] [] [] t90010 = true := by
  dsimp only [t90010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126842_ok,t126843_ok,t126844_ok,t126845_ok]
  decide +kernel
def t90009 : CertTree := (.branch false t126838 [(2,t126839),(7,t126840),(8,t126841)])
theorem t90009_ok : checkTreeNode 12 85 11 [1,3,0,5,9,10,7,0,0,2,6] [] [] t90009 = true := by
  dsimp only [t90009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126838_ok,t126839_ok,t126840_ok,t126841_ok]
  decide +kernel
def t90008 : CertTree := (.conflictDup 0 3 3 5)
theorem t90008_ok : checkTreeNode 12 85 11 [1,3,10,5,9,0,7,0,0,2,6] [] [] t90008 = true := by
  decide +kernel
def t90007 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90007_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,7,0,0,2,6] [10] [] t90007 = true := by
  decide +kernel
def t90006 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t90006_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,10,9,2,6] [] [] t90006 = true := by
  decide +kernel
def t90005 : CertTree := (.conflictDup 5 7 8 11)
theorem t90005_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,10,0,9,2,6] [] [] t90005 = true := by
  decide +kernel
def t90004 : CertTree := (.conflictDup 4 6 8 11)
theorem t90004_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,0,0,9,2,6] [] [] t90004 = true := by
  decide +kernel
def t90003 : CertTree := (.dual 10001 [(1667,p 0x55120e61a3148),(1666,p 0x113c7398314a)] [])
theorem t90003_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,0,0,9,2,6] [] [] t90003 = true := by
  decide +kernel
def t90002 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t90002_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,0,9,2,6] [10] [] t90002 = true := by
  decide +kernel
def t90001 : CertTree := (.branch false t126834 [(2,t126835),(4,t126836),(6,t126837)])
theorem t90001_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,9,10,2,6] [] [] t90001 = true := by
  dsimp only [t90001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126834_ok,t126835_ok,t126836_ok,t126837_ok]
  decide +kernel
def t90000 : CertTree := (.branch false t126830 [(2,t126831),(4,t126832),(8,t126833)])
theorem t90000_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,10,9,0,2,6] [] [] t90000 = true := by
  dsimp only [t90000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126830_ok,t126831_ok,t126832_ok,t126833_ok]
  decide +kernel
def t89999 : CertTree := (.branch false t126826 [(2,t126827),(6,t126828),(8,t126829)])
theorem t89999_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,0,9,0,2,6] [] [] t89999 = true := by
  dsimp only [t89999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126826_ok,t126827_ok,t126828_ok,t126829_ok]
  decide +kernel
def t89998 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t89998_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,0,9,0,2,6] [] [] t89998 = true := by
  decide +kernel
def t89997 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89997_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,9,0,2,6] [10] [] t89997 = true := by
  decide +kernel
def t89996 : CertTree := (.branch false t126822 [(2,t126823),(4,t126824),(7,t126825)])
theorem t89996_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,0,10,2,6] [] [] t89996 = true := by
  dsimp only [t89996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126822_ok,t126823_ok,t126824_ok,t126825_ok]
  decide +kernel
def t89995 : CertTree := (.branch false t126818 [(2,t126819),(4,t126820),(8,t126821)])
theorem t89995_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,10,0,2,6] [] [] t89995 = true := by
  dsimp only [t89995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126818_ok,t126819_ok,t126820_ok,t126821_ok]
  decide +kernel
def t89994 : CertTree := (.branch false t126814 [(2,t126815),(7,t126816),(8,t126817)])
theorem t89994_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,9,0,0,2,6] [] [] t89994 = true := by
  dsimp only [t89994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126814_ok,t126815_ok,t126816_ok,t126817_ok]
  decide +kernel
def t89993 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t89993_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,9,0,0,2,6] [] [] t89993 = true := by
  decide +kernel
def t89992 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89992_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,0,0,2,6] [10] [] t89992 = true := by
  decide +kernel
def t89991 : CertTree := (.branch false t126810 [(2,t126811),(6,t126812),(7,t126813)])
theorem t89991_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,0,0,10,2,6] [] [] t89991 = true := by
  dsimp only [t89991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126810_ok,t126811_ok,t126812_ok,t126813_ok]
  decide +kernel
def t89990 : CertTree := (.branch false t126806 [(2,t126807),(6,t126808),(8,t126809)])
theorem t89990_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,0,10,0,2,6] [] [] t89990 = true := by
  dsimp only [t89990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126806_ok,t126807_ok,t126808_ok,t126809_ok]
  decide +kernel
def t89989 : CertTree := (.branch false t126802 [(2,t126803),(7,t126804),(8,t126805)])
theorem t89989_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,10,0,0,2,6] [] [] t89989 = true := by
  dsimp only [t89989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126802_ok,t126803_ok,t126804_ok,t126805_ok]
  decide +kernel
def t89988 : CertTree := (.conflictDup 0 3 3 5)
theorem t89988_ok : checkTreeNode 12 85 11 [1,3,10,5,9,7,0,0,0,2,6] [] [] t89988 = true := by
  decide +kernel
def t89987 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t89987_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,0,0,0,2,6] [10] [] t89987 = true := by
  decide +kernel
def t89986 : CertTree := (.conflictDup 3 5 8 10)
theorem t89986_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,9,10,2,6] [] [] t89986 = true := by
  decide +kernel
def t89985 : CertTree := (.branch false t126798 [(2,t126799),(5,t126800),(8,t126801)])
theorem t89985_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,10,9,0,2,6] [] [] t89985 = true := by
  dsimp only [t89985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126798_ok,t126799_ok,t126800_ok,t126801_ok]
  decide +kernel
def t89984 : CertTree := (.branch false t126794 [(2,t126795),(6,t126796),(8,t126797)])
theorem t89984_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,0,9,0,2,6] [] [] t89984 = true := by
  dsimp only [t89984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126794_ok,t126795_ok,t126796_ok,t126797_ok]
  decide +kernel
def t89983 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t89983_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,0,9,0,2,6] [] [] t89983 = true := by
  decide +kernel
def t89982 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t89982_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,9,0,2,6] [10] [] t89982 = true := by
  decide +kernel
def t89981 : CertTree := (.conflictDup 3 5 8 10)
theorem t89981_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,0,10,2,6] [] [] t89981 = true := by
  decide +kernel
def t89980 : CertTree := (.branch false t126790 [(2,t126791),(5,t126792),(8,t126793)])
theorem t89980_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,10,0,2,6] [] [] t89980 = true := by
  dsimp only [t89980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126790_ok,t126791_ok,t126792_ok,t126793_ok]
  decide +kernel
def t89979 : CertTree := (.branch false t126786 [(2,t126787),(7,t126788),(8,t126789)])
theorem t89979_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,9,0,0,2,6] [] [] t89979 = true := by
  dsimp only [t89979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126786_ok,t126787_ok,t126788_ok,t126789_ok]
  decide +kernel
def t89978 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t89978_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,9,0,0,2,6] [] [] t89978 = true := by
  decide +kernel
def t89977 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89977_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,0,0,2,6] [10] [] t89977 = true := by
  decide +kernel
def t89976 : CertTree := (.conflictDup 3 5 8 10)
theorem t89976_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,0,10,2,6] [] [] t89976 = true := by
  decide +kernel
def t89975 : CertTree := (.branch false t126782 [(2,t126783),(6,t126784),(8,t126785)])
theorem t89975_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,10,0,2,6] [] [] t89975 = true := by
  dsimp only [t89975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126782_ok,t126783_ok,t126784_ok,t126785_ok]
  decide +kernel
def t89974 : CertTree := (.branch false t126778 [(2,t126779),(7,t126780),(8,t126781)])
theorem t89974_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,10,0,0,2,6] [] [] t89974 = true := by
  dsimp only [t89974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126778_ok,t126779_ok,t126780_ok,t126781_ok]
  decide +kernel
def t89973 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t89973_ok : checkTreeNode 12 85 11 [1,3,10,5,7,9,0,0,0,2,6] [] [] t89973 = true := by
  decide +kernel
def t89972 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t89972_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,0,0,2,6] [10] [] t89972 = true := by
  decide +kernel
def t54276 : CertTree := (.dual 10003 [(1429,p 0x2689e31482c418820c2),(1428,p 0x79a294a)] [])
theorem t54276_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,7,9,2,6] [] [] t54276 = true := by
  decide +kernel
def t54275 : CertTree := (.branch false t90037 [(2,t90038),(4,t90039),(5,t90040),(8,t90041)])
theorem t54275_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,9,7,0,2,6] [] [] t54275 = true := by
  dsimp only [t54275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90037_ok,t90038_ok,t90039_ok,t90040_ok,t90041_ok]
  decide +kernel
def t54274 : CertTree := (.branch false t90032 [(2,t90033),(4,t90034),(6,t90035),(8,t90036)])
theorem t54274_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,0,7,0,2,6] [] [] t54274 = true := by
  dsimp only [t54274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90032_ok,t90033_ok,t90034_ok,t90035_ok,t90036_ok]
  decide +kernel
def t54273 : CertTree := (.branch false t90027 [(2,t90028),(5,t90029),(6,t90030),(8,t90031)])
theorem t54273_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,0,7,0,2,6] [] [] t54273 = true := by
  dsimp only [t54273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90027_ok,t90028_ok,t90029_ok,t90030_ok,t90031_ok]
  decide +kernel
def t54272 : CertTree := (.dual 10000 [(64,p 0xb96941344f18a40c51852882942),(1019,p 0x2e5a504d13c62902946),(63,p 0x2e4a504d13c62902946),(128,p 0x1725282289e2948),(382,p 0x2d292279a2948),(446,p 0x94a479a314a),(382,p 0x79a294a)] [])
theorem t54272_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,0,7,0,2,6] [] [] t54272 = true := by
  decide +kernel
def t54271 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t54271_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,7,0,2,6] [9] [] t54271 = true := by
  decide +kernel
def t54270 : CertTree := (.branch false t90022 [(2,t90023),(4,t90024),(5,t90025),(7,t90026)])
theorem t54270_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,0,9,2,6] [] [] t54270 = true := by
  dsimp only [t54270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90022_ok,t90023_ok,t90024_ok,t90025_ok,t90026_ok]
  decide +kernel
def t54269 : CertTree := (.branch false t90017 [(2,t90018),(4,t90019),(5,t90020),(8,t90021)])
theorem t54269_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,9,0,2,6] [] [] t54269 = true := by
  dsimp only [t54269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90017_ok,t90018_ok,t90019_ok,t90020_ok,t90021_ok]
  decide +kernel
def t54268 : CertTree := (.branch false t90012 [(2,t90013),(4,t90014),(7,t90015),(8,t90016)])
theorem t54268_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,7,0,0,2,6] [] [] t54268 = true := by
  dsimp only [t54268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90012_ok,t90013_ok,t90014_ok,t90015_ok,t90016_ok]
  decide +kernel
def t54267 : CertTree := (.branch false t90007 [(2,t90008),(5,t90009),(7,t90010),(8,t90011)])
theorem t54267_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,7,0,0,2,6] [] [] t54267 = true := by
  dsimp only [t54267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90007_ok,t90008_ok,t90009_ok,t90010_ok,t90011_ok]
  decide +kernel
def t54266 : CertTree := (.dual 10002 [(55,p 0xbae5a0e4d11ca40c51862883142),(164,p 0xbae5a0e4d11ca40c51852882942),(54,p 0xbae4a0e45118a40c51852882942),(765,p 0x2eb9283913c62902946),(55,p 0x2ea9083913c62902946),(492,p 0x1744841c79a2948),(328,p 0x1321081e294a),(218,p 0x21081a294a)] [])
theorem t54266_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,7,0,0,2,6] [] [] t54266 = true := by
  decide +kernel
def t54265 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t54265_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,0,0,2,6] [9] [] t54265 = true := by
  decide +kernel
def t54264 : CertTree := (.branch false t90002 [(2,t90003),(4,t90004),(6,t90005),(7,t90006)])
theorem t54264_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,0,9,2,6] [] [] t54264 = true := by
  dsimp only [t54264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90002_ok,t90003_ok,t90004_ok,t90005_ok,t90006_ok]
  decide +kernel
def t54263 : CertTree := (.branch false t89997 [(2,t89998),(4,t89999),(6,t90000),(8,t90001)])
theorem t54263_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,9,0,2,6] [] [] t54263 = true := by
  dsimp only [t54263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89997_ok,t89998_ok,t89999_ok,t90000_ok,t90001_ok]
  decide +kernel
def t54262 : CertTree := (.branch false t89992 [(2,t89993),(4,t89994),(7,t89995),(8,t89996)])
theorem t54262_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,9,0,0,2,6] [] [] t54262 = true := by
  dsimp only [t54262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89992_ok,t89993_ok,t89994_ok,t89995_ok,t89996_ok]
  decide +kernel
def t54261 : CertTree := (.branch false t89987 [(2,t89988),(6,t89989),(7,t89990),(8,t89991)])
theorem t54261_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,0,0,0,2,6] [] [] t54261 = true := by
  dsimp only [t54261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89987_ok,t89988_ok,t89989_ok,t89990_ok,t89991_ok]
  decide +kernel
def t54260 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t54260_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,0,0,0,2,6] [] [] t54260 = true := by
  decide +kernel
def t54259 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t54259_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,0,0,2,6] [9] [] t54259 = true := by
  decide +kernel
def t54258 : CertTree := (.dual 10000 [(1111,p 0x5513c731431882c518828c2),(4445,p 0x89e318c)] [])
theorem t54258_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,0,9,2,6] [] [] t54258 = true := by
  decide +kernel
def t54257 : CertTree := (.branch false t89982 [(2,t89983),(5,t89984),(6,t89985),(8,t89986)])
theorem t54257_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,9,0,2,6] [] [] t54257 = true := by
  dsimp only [t54257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89982_ok,t89983_ok,t89984_ok,t89985_ok,t89986_ok]
  decide +kernel
def t54256 : CertTree := (.branch false t89977 [(2,t89978),(5,t89979),(7,t89980),(8,t89981)])
theorem t54256_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,9,0,0,2,6] [] [] t54256 = true := by
  dsimp only [t54256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89977_ok,t89978_ok,t89979_ok,t89980_ok,t89981_ok]
  decide +kernel
def t54255 : CertTree := (.branch false t89972 [(2,t89973),(6,t89974),(7,t89975),(8,t89976)])
theorem t54255_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,0,0,0,2,6] [] [] t54255 = true := by
  dsimp only [t54255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89972_ok,t89973_ok,t89974_ok,t89975_ok,t89976_ok]
  decide +kernel
def t54254 : CertTree := (.conflictDup 1 3 3 5)
theorem t54254_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,0,0,0,2,6] [] [] t54254 = true := by
  decide +kernel
def t54253 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t54253_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,0,0,2,6] [9] [] t54253 = true := by
  decide +kernel
def t28922 : CertTree := (.branch false t54271 [(2,t54272),(4,t54273),(5,t54274),(6,t54275),(8,t54276)])
theorem t28922_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,7,0,2,6] [] [] t28922 = true := by
  dsimp only [t28922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54271_ok,t54272_ok,t54273_ok,t54274_ok,t54275_ok,t54276_ok]
  decide +kernel
def t28921 : CertTree := (.branch false t54265 [(2,t54266),(4,t54267),(5,t54268),(7,t54269),(8,t54270)])
theorem t28921_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,7,0,0,2,6] [] [] t28921 = true := by
  dsimp only [t28921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54265_ok,t54266_ok,t54267_ok,t54268_ok,t54269_ok,t54270_ok]
  decide +kernel
def t28920 : CertTree := (.branch false t54259 [(2,t54260),(4,t54261),(6,t54262),(7,t54263),(8,t54264)])
theorem t28920_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,0,0,0,2,6] [] [] t28920 = true := by
  dsimp only [t28920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54259_ok,t54260_ok,t54261_ok,t54262_ok,t54263_ok,t54264_ok]
  decide +kernel
def t28919 : CertTree := (.branch false t54253 [(2,t54254),(5,t54255),(6,t54256),(7,t54257),(8,t54258)])
theorem t28919_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,0,0,0,2,6] [] [] t28919 = true := by
  dsimp only [t28919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54253_ok,t54254_ok,t54255_ok,t54256_ok,t54257_ok,t54258_ok]
  decide +kernel
def t14674 : CertTree := (.dual 10002 [(1667,p 0xaa279a294824418820c2),(3333,p 0x2279a294a),(1667,p 0x79a294a)] [])
theorem t14674_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,0,7,2,6] [] [] t14674 = true := by
  decide +kernel
def t14673 : CertTree := (.advance 9 11 t28922)
theorem t14673_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,7,0,2,6] [] [] t14673 = true := by
  dsimp only [t14673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28922_ok]
  decide +kernel
def t14672 : CertTree := (.advance 9 11 t28921)
theorem t14672_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,7,0,0,2,6] [] [] t14672 = true := by
  dsimp only [t14672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28921_ok]
  decide +kernel
def t14671 : CertTree := (.advance 9 11 t28920)
theorem t14671_ok : checkTreeNode 12 85 8 [1,3,0,5,0,7,0,0,0,2,6] [] [] t14671 = true := by
  dsimp only [t14671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28920_ok]
  decide +kernel
def t14670 : CertTree := (.advance 9 11 t28919)
theorem t14670_ok : checkTreeNode 12 85 8 [1,3,0,5,7,0,0,0,0,2,6] [] [] t14670 = true := by
  dsimp only [t14670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28919_ok]
  decide +kernel
def t14669 : CertTree := (.dual 48 [(2,p 0x175d74d11ca40c51852882942),(1,p 0x5d74d13c62902946),(2,p 0x2eba289e3148),(3,p 0x2e8a279a2948),(1,p 0x2279a294a)] [])
theorem t14669_ok : checkTreeNode 12 85 8 [1,3,7,5,0,0,0,0,0,2,6] [] [] t14669 = true := by
  decide +kernel
def t14668 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t14668_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,0,0,2,6] [7] [] t14668 = true := by
  decide +kernel
def t6844 : CertTree := (.branch false t14668 [(2,t14669),(4,t14670),(5,t14671),(6,t14672),(7,t14673),(8,t14674)])
theorem t6844_ok : checkTreeNode 12 85 7 [1,3,0,5,0,0,0,0,0,2,6] [] [] t6844 = true := by
  dsimp only [t6844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14668_ok,t14669_ok,t14670_ok,t14671_ok,t14672_ok,t14673_ok,t14674_ok]
  decide +kernel
end Pure12L85
