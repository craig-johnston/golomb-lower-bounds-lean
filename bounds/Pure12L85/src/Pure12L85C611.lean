import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206531 : CertTree := (.conflictDup 5 7 8 11)
theorem t206531_ok : checkTreeNode 12 85 15 [1,8,0,4,6,7,12,11,14,3,2] [] [] t206531 = true := by
  decide +kernel
def t206530 : CertTree := (.conflictDup 0 3 6 8)
theorem t206530_ok : checkTreeNode 12 85 15 [1,8,14,4,6,7,12,11,0,3,2] [] [] t206530 = true := by
  decide +kernel
def t206529 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206529_ok : checkTreeNode 12 85 15 [1,8,0,4,6,7,12,11,0,3,2] [14] [] t206529 = true := by
  decide +kernel
def t206528 : CertTree := (.conflictDup 3 6 8 10)
theorem t206528_ok : checkTreeNode 12 85 15 [1,8,0,4,6,7,11,12,14,3,2] [] [] t206528 = true := by
  decide +kernel
def t206527 : CertTree := (.conflictDup 0 3 6 8)
theorem t206527_ok : checkTreeNode 12 85 15 [1,8,14,4,6,7,11,12,0,3,2] [] [] t206527 = true := by
  decide +kernel
def t206526 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206526_ok : checkTreeNode 12 85 15 [1,8,0,4,6,7,11,12,0,3,2] [14] [] t206526 = true := by
  decide +kernel
def t197207 : CertTree := (.conflictDup 3 6 7 11)
theorem t197207_ok : checkTreeNode 12 85 14 [1,8,0,4,6,13,12,7,11,3,2] [] [] t197207 = true := by
  decide +kernel
def t197206 : CertTree := (.conflictDup 2 5 7 11)
theorem t197206_ok : checkTreeNode 12 85 14 [1,8,13,4,6,0,12,7,11,3,2] [] [] t197206 = true := by
  decide +kernel
def t197205 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197205_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,12,7,11,3,2] [13] [] t197205 = true := by
  decide +kernel
def t197204 : CertTree := (.conflictDup 5 7 7 11)
theorem t197204_ok : checkTreeNode 12 85 14 [1,8,0,4,6,13,11,7,12,3,2] [] [] t197204 = true := by
  decide +kernel
def t197203 : CertTree := (.conflictDup 2 4 8 11)
theorem t197203_ok : checkTreeNode 12 85 14 [1,8,13,4,6,0,11,7,12,3,2] [] [] t197203 = true := by
  decide +kernel
def t197202 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197202_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,11,7,12,3,2] [13] [] t197202 = true := by
  decide +kernel
def t197201 : CertTree := (.conflictDup 6 8 8 11)
theorem t197201_ok : checkTreeNode 12 85 14 [1,8,12,4,6,0,11,7,13,3,2] [] [] t197201 = true := by
  decide +kernel
def t197200 : CertTree := (.conflictDup 0 5 5 8)
theorem t197200_ok : checkTreeNode 12 85 14 [1,8,12,4,6,13,11,7,0,3,2] [] [] t197200 = true := by
  decide +kernel
def t197199 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197199_ok : checkTreeNode 12 85 14 [1,8,12,4,6,0,11,7,0,3,2] [13] [] t197199 = true := by
  decide +kernel
def t197198 : CertTree := (.conflictDup 5 7 7 10)
theorem t197198_ok : checkTreeNode 12 85 14 [1,8,0,4,6,11,12,7,13,3,2] [] [] t197198 = true := by
  decide +kernel
def t197197 : CertTree := (.conflictDup 2 5 5 7)
theorem t197197_ok : checkTreeNode 12 85 14 [1,8,13,4,6,11,12,7,0,3,2] [] [] t197197 = true := by
  decide +kernel
def t197196 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197196_ok : checkTreeNode 12 85 14 [1,8,0,4,6,11,12,7,0,3,2] [13] [] t197196 = true := by
  decide +kernel
def t197195 : CertTree := (.conflictDup 4 7 7 10)
theorem t197195_ok : checkTreeNode 12 85 14 [1,8,0,4,6,13,7,12,11,3,2] [] [] t197195 = true := by
  decide +kernel
def t197194 : CertTree := (.conflictDup 0 4 7 10)
theorem t197194_ok : checkTreeNode 12 85 14 [1,8,13,4,6,0,7,12,11,3,2] [] [] t197194 = true := by
  decide +kernel
def t197193 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197193_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,7,12,11,3,2] [13] [] t197193 = true := by
  decide +kernel
def t197192 : CertTree := (.conflictDup 3 7 7 11)
theorem t197192_ok : checkTreeNode 12 85 14 [1,8,0,4,6,12,7,13,11,3,2] [] [] t197192 = true := by
  decide +kernel
def t197191 : CertTree := (.conflictDup 1 4 4 7)
theorem t197191_ok : checkTreeNode 12 85 14 [1,8,13,4,6,12,7,0,11,3,2] [] [] t197191 = true := by
  decide +kernel
def t197190 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197190_ok : checkTreeNode 12 85 14 [1,8,0,4,6,12,7,0,11,3,2] [13] [] t197190 = true := by
  decide +kernel
def t197189 : CertTree := (.conflictDup 4 7 7 10)
theorem t197189_ok : checkTreeNode 12 85 14 [1,8,0,4,6,13,7,11,12,3,2] [] [] t197189 = true := by
  decide +kernel
def t197188 : CertTree := (.conflictDup 2 4 8 11)
theorem t197188_ok : checkTreeNode 12 85 14 [1,8,13,4,6,0,7,11,12,3,2] [] [] t197188 = true := by
  decide +kernel
def t197187 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197187_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,7,11,12,3,2] [13] [] t197187 = true := by
  decide +kernel
def t197186 : CertTree := (.conflictDup 6 8 8 11)
theorem t197186_ok : checkTreeNode 12 85 14 [1,8,12,4,6,0,7,11,13,3,2] [] [] t197186 = true := by
  decide +kernel
def t197185 : CertTree := (.conflictDup 0 5 5 8)
theorem t197185_ok : checkTreeNode 12 85 14 [1,8,12,4,6,13,7,11,0,3,2] [] [] t197185 = true := by
  decide +kernel
def t197184 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197184_ok : checkTreeNode 12 85 14 [1,8,12,4,6,0,7,11,0,3,2] [13] [] t197184 = true := by
  decide +kernel
def t197183 : CertTree := (.conflictDup 5 7 8 11)
theorem t197183_ok : checkTreeNode 12 85 14 [1,8,0,4,6,11,7,12,13,3,2] [] [] t197183 = true := by
  decide +kernel
def t197182 : CertTree := (.conflictDup 2 4 4 6)
theorem t197182_ok : checkTreeNode 12 85 14 [1,8,13,4,6,11,7,12,0,3,2] [] [] t197182 = true := by
  decide +kernel
def t197181 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197181_ok : checkTreeNode 12 85 14 [1,8,0,4,6,11,7,12,0,3,2] [13] [] t197181 = true := by
  decide +kernel
def t197180 : CertTree := (.branch false t206529 [(2,t206530),(8,t206531)])
theorem t197180_ok : checkTreeNode 12 85 14 [1,8,0,4,6,7,12,11,0,3,2] [] [] t197180 = true := by
  dsimp only [t197180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206529_ok,t206530_ok,t206531_ok]
  decide +kernel
def t197179 : CertTree := (.branch false t206526 [(2,t206527),(8,t206528)])
theorem t197179_ok : checkTreeNode 12 85 14 [1,8,0,4,6,7,11,12,0,3,2] [] [] t197179 = true := by
  dsimp only [t197179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206526_ok,t206527_ok,t206528_ok]
  decide +kernel
def t197178 : CertTree := (.conflictDup 5 7 7 11)
theorem t197178_ok : checkTreeNode 12 85 14 [1,7,0,4,6,13,12,9,11,3,2] [] [] t197178 = true := by
  decide +kernel
def t197177 : CertTree := (.conflictDup 0 4 7 11)
theorem t197177_ok : checkTreeNode 12 85 14 [1,7,13,4,6,0,12,9,11,3,2] [] [] t197177 = true := by
  decide +kernel
def t197176 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197176_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,12,9,11,3,2] [13] [] t197176 = true := by
  decide +kernel
def t197175 : CertTree := (.conflictDup 5 7 7 11)
theorem t197175_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,13,9,11,3,2] [] [] t197175 = true := by
  decide +kernel
def t197174 : CertTree := (.conflictDup 0 4 7 11)
theorem t197174_ok : checkTreeNode 12 85 14 [1,7,13,4,6,12,0,9,11,3,2] [] [] t197174 = true := by
  decide +kernel
def t197173 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197173_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,0,9,11,3,2] [13] [] t197173 = true := by
  decide +kernel
def t197172 : CertTree := (.conflictDup 5 7 7 10)
theorem t197172_ok : checkTreeNode 12 85 14 [1,7,0,4,6,13,11,9,12,3,2] [] [] t197172 = true := by
  decide +kernel
def t197171 : CertTree := (.conflictDup 2 4 8 11)
theorem t197171_ok : checkTreeNode 12 85 14 [1,7,13,4,6,0,11,9,12,3,2] [] [] t197171 = true := by
  decide +kernel
def t197170 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197170_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,11,9,12,3,2] [13] [] t197170 = true := by
  decide +kernel
def t197169 : CertTree := (.conflictDup 4 6 8 11)
theorem t197169_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,11,9,13,3,2] [] [] t197169 = true := by
  decide +kernel
def t197168 : CertTree := (.conflictDup 1 3 6 8)
theorem t197168_ok : checkTreeNode 12 85 14 [1,7,13,4,6,12,11,9,0,3,2] [] [] t197168 = true := by
  decide +kernel
def t197167 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197167_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,11,9,0,3,2] [13] [] t197167 = true := by
  decide +kernel
def t197166 : CertTree := (.conflictDup 4 7 7 11)
theorem t197166_ok : checkTreeNode 12 85 14 [1,7,0,4,6,13,9,12,11,3,2] [] [] t197166 = true := by
  decide +kernel
def t197165 : CertTree := (.conflictDup 2 5 7 9)
theorem t197165_ok : checkTreeNode 12 85 14 [1,7,13,4,6,0,9,12,11,3,2] [] [] t197165 = true := by
  decide +kernel
def t197164 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197164_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,9,12,11,3,2] [13] [] t197164 = true := by
  decide +kernel
def t197163 : CertTree := (.conflictDup 4 7 7 10)
theorem t197163_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,9,13,11,3,2] [] [] t197163 = true := by
  decide +kernel
def t197162 : CertTree := (.conflictDup 0 3 5 7)
theorem t197162_ok : checkTreeNode 12 85 14 [1,7,13,4,6,12,9,0,11,3,2] [] [] t197162 = true := by
  decide +kernel
def t197161 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197161_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,9,0,11,3,2] [13] [] t197161 = true := by
  decide +kernel
def t197160 : CertTree := (.conflictDup 4 7 7 11)
theorem t197160_ok : checkTreeNode 12 85 14 [1,7,0,4,6,13,9,11,12,3,2] [] [] t197160 = true := by
  decide +kernel
def t197159 : CertTree := (.conflictDup 2 4 8 11)
theorem t197159_ok : checkTreeNode 12 85 14 [1,7,13,4,6,0,9,11,12,3,2] [] [] t197159 = true := by
  decide +kernel
def t197158 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197158_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,9,11,12,3,2] [13] [] t197158 = true := by
  decide +kernel
def t197157 : CertTree := (.conflictDup 4 6 8 11)
theorem t197157_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,9,11,13,3,2] [] [] t197157 = true := by
  decide +kernel
def t197156 : CertTree := (.conflictDup 1 3 6 8)
theorem t197156_ok : checkTreeNode 12 85 14 [1,7,13,4,6,12,9,11,0,3,2] [] [] t197156 = true := by
  decide +kernel
def t197155 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197155_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,9,11,0,3,2] [13] [] t197155 = true := by
  decide +kernel
def t197154 : CertTree := (.conflictDup 4 7 7 10)
theorem t197154_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,12,11,13,3,2] [] [] t197154 = true := by
  decide +kernel
def t197153 : CertTree := (.conflictDup 2 5 6 8)
theorem t197153_ok : checkTreeNode 12 85 14 [1,7,13,4,6,9,12,11,0,3,2] [] [] t197153 = true := by
  decide +kernel
def t197152 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197152_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,12,11,0,3,2] [13] [] t197152 = true := by
  decide +kernel
def t197151 : CertTree := (.conflictDup 3 7 7 11)
theorem t197151_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,11,12,13,3,2] [] [] t197151 = true := by
  decide +kernel
def t197150 : CertTree := (.conflictDup 2 5 6 8)
theorem t197150_ok : checkTreeNode 12 85 14 [1,7,13,4,6,9,11,12,0,3,2] [] [] t197150 = true := by
  decide +kernel
def t197149 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197149_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,11,12,0,3,2] [13] [] t197149 = true := by
  decide +kernel
def t177304 : CertTree := (.branch false t197205 [(2,t197206),(5,t197207)])
theorem t177304_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,12,7,11,3,2] [] [] t177304 = true := by
  dsimp only [t177304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197205_ok,t197206_ok,t197207_ok]
  decide +kernel
def t177303 : CertTree := (.conflictDup 4 6 7 9)
theorem t177303_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,0,7,11,3,2] [] [] t177303 = true := by
  decide +kernel
def t177302 : CertTree := (.conflictDup 2 4 8 11)
theorem t177302_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,0,7,11,3,2] [] [] t177302 = true := by
  decide +kernel
def t177301 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t177301_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,0,7,11,3,2] [12] [] t177301 = true := by
  decide +kernel
def t177300 : CertTree := (.branch false t197202 [(2,t197203),(5,t197204)])
theorem t177300_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,11,7,12,3,2] [] [] t177300 = true := by
  dsimp only [t177300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197202_ok,t197203_ok,t197204_ok]
  decide +kernel
def t177299 : CertTree := (.conflictDup 4 6 6 8)
theorem t177299_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,11,7,0,3,2] [] [] t177299 = true := by
  decide +kernel
def t177298 : CertTree := (.branch false t197199 [(5,t197200),(8,t197201)])
theorem t177298_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,11,7,0,3,2] [] [] t177298 = true := by
  dsimp only [t177298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197199_ok,t197200_ok,t197201_ok]
  decide +kernel
def t177297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177297_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,11,7,0,3,2] [12] [] t177297 = true := by
  decide +kernel
def t177296 : CertTree := (.conflictDup 4 6 8 11)
theorem t177296_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,0,7,12,3,2] [] [] t177296 = true := by
  decide +kernel
def t177295 : CertTree := (.branch false t197196 [(2,t197197),(8,t197198)])
theorem t177295_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,12,7,0,3,2] [] [] t177295 = true := by
  dsimp only [t177295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197196_ok,t197197_ok,t197198_ok]
  decide +kernel
def t177294 : CertTree := (.conflictDup 0 3 3 6)
theorem t177294_ok : checkTreeNode 12 85 13 [1,8,12,4,6,11,0,7,0,3,2] [] [] t177294 = true := by
  decide +kernel
def t177293 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177293_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,0,7,0,3,2] [12] [] t177293 = true := by
  decide +kernel
def t177292 : CertTree := (.branch false t197193 [(2,t197194),(5,t197195)])
theorem t177292_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,7,12,11,3,2] [] [] t177292 = true := by
  dsimp only [t177292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197193_ok,t197194_ok,t197195_ok]
  decide +kernel
def t177291 : CertTree := (.branch false t197190 [(2,t197191),(7,t197192)])
theorem t177291_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,7,0,11,3,2] [] [] t177291 = true := by
  dsimp only [t177291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197190_ok,t197191_ok,t197192_ok]
  decide +kernel
def t177290 : CertTree := (.conflictDup 2 4 8 11)
theorem t177290_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,7,0,11,3,2] [] [] t177290 = true := by
  decide +kernel
def t177289 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t177289_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,7,0,11,3,2] [12] [] t177289 = true := by
  decide +kernel
def t177288 : CertTree := (.branch false t197187 [(2,t197188),(5,t197189)])
theorem t177288_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,7,11,12,3,2] [] [] t177288 = true := by
  dsimp only [t177288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197187_ok,t197188_ok,t197189_ok]
  decide +kernel
def t177287 : CertTree := (.conflictDup 4 6 6 8)
theorem t177287_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,7,11,0,3,2] [] [] t177287 = true := by
  decide +kernel
def t177286 : CertTree := (.branch false t197184 [(5,t197185),(8,t197186)])
theorem t177286_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,7,11,0,3,2] [] [] t177286 = true := by
  dsimp only [t177286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197184_ok,t197185_ok,t197186_ok]
  decide +kernel
def t177285 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177285_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,7,11,0,3,2] [12] [] t177285 = true := by
  decide +kernel
def t177284 : CertTree := (.conflictDup 4 6 8 11)
theorem t177284_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,7,0,12,3,2] [] [] t177284 = true := by
  decide +kernel
def t177283 : CertTree := (.branch false t197181 [(2,t197182),(8,t197183)])
theorem t177283_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,7,12,0,3,2] [] [] t177283 = true := by
  dsimp only [t177283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197181_ok,t197182_ok,t197183_ok]
  decide +kernel
def t177282 : CertTree := (.conflictDup 1 4 4 7)
theorem t177282_ok : checkTreeNode 12 85 13 [1,8,12,4,6,11,7,0,0,3,2] [] [] t177282 = true := by
  decide +kernel
def t177281 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177281_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,7,0,0,3,2] [12] [] t177281 = true := by
  decide +kernel
def t177280 : CertTree := (.conflictDup 2 4 8 10)
theorem t177280_ok : checkTreeNode 12 85 13 [1,8,11,4,6,0,7,0,12,3,2] [] [] t177280 = true := by
  decide +kernel
def t177279 : CertTree := (.conflictDup 1 3 6 8)
theorem t177279_ok : checkTreeNode 12 85 13 [1,8,11,4,6,0,7,12,0,3,2] [] [] t177279 = true := by
  decide +kernel
def t177278 : CertTree := (.conflictDup 1 3 5 7)
theorem t177278_ok : checkTreeNode 12 85 13 [1,8,11,4,6,12,7,0,0,3,2] [] [] t177278 = true := by
  decide +kernel
def t177277 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t177277_ok : checkTreeNode 12 85 13 [1,8,11,4,6,0,7,0,0,3,2] [12] [] t177277 = true := by
  decide +kernel
def t177276 : CertTree := (.conflictDup 3 6 8 11)
theorem t177276_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,0,11,12,3,2] [] [] t177276 = true := by
  decide +kernel
def t177275 : CertTree := (.advance 4 6 t197180)
theorem t177275_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,12,11,0,3,2] [] [] t177275 = true := by
  dsimp only [t177275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197180_ok]
  decide +kernel
def t177274 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t177274_ok : checkTreeNode 12 85 13 [1,8,12,4,6,7,0,11,0,3,2] [] [] t177274 = true := by
  decide +kernel
def t177273 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177273_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,0,11,0,3,2] [12] [] t177273 = true := by
  decide +kernel
def t177272 : CertTree := (.conflictDup 3 6 8 11)
theorem t177272_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,11,0,12,3,2] [] [] t177272 = true := by
  decide +kernel
def t177271 : CertTree := (.advance 4 6 t197179)
theorem t177271_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,11,12,0,3,2] [] [] t177271 = true := by
  dsimp only [t177271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197179_ok]
  decide +kernel
def t177270 : CertTree := (.conflictDup 1 4 4 7)
theorem t177270_ok : checkTreeNode 12 85 13 [1,8,12,4,6,7,11,0,0,3,2] [] [] t177270 = true := by
  decide +kernel
def t177269 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177269_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,11,0,0,3,2] [12] [] t177269 = true := by
  decide +kernel
def t177268 : CertTree := (.branch false t197176 [(2,t197177),(5,t197178)])
theorem t177268_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,12,9,11,3,2] [] [] t177268 = true := by
  dsimp only [t177268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197176_ok,t197177_ok,t197178_ok]
  decide +kernel
def t177267 : CertTree := (.branch false t197173 [(2,t197174),(6,t197175)])
theorem t177267_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,0,9,11,3,2] [] [] t177267 = true := by
  dsimp only [t177267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197173_ok,t197174_ok,t197175_ok]
  decide +kernel
def t177266 : CertTree := (.conflictDup 2 4 8 11)
theorem t177266_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,0,9,11,3,2] [] [] t177266 = true := by
  decide +kernel
def t177265 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t177265_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,0,9,11,3,2] [12] [] t177265 = true := by
  decide +kernel
def t177264 : CertTree := (.branch false t197170 [(2,t197171),(5,t197172)])
theorem t177264_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,11,9,12,3,2] [] [] t177264 = true := by
  dsimp only [t177264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197170_ok,t197171_ok,t197172_ok]
  decide +kernel
def t177263 : CertTree := (.branch false t197167 [(2,t197168),(8,t197169)])
theorem t177263_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,11,9,0,3,2] [] [] t177263 = true := by
  dsimp only [t177263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197167_ok,t197168_ok,t197169_ok]
  decide +kernel
def t177262 : CertTree := (.conflictDup 0 3 6 8)
theorem t177262_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,11,9,0,3,2] [] [] t177262 = true := by
  decide +kernel
def t177261 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177261_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,11,9,0,3,2] [12] [] t177261 = true := by
  decide +kernel
def t177260 : CertTree := (.conflictDup 4 6 8 11)
theorem t177260_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,0,9,12,3,2] [] [] t177260 = true := by
  decide +kernel
def t177259 : CertTree := (.conflictDup 3 6 6 8)
theorem t177259_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,12,9,0,3,2] [] [] t177259 = true := by
  decide +kernel
def t177258 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t177258_ok : checkTreeNode 12 85 13 [1,7,12,4,6,11,0,9,0,3,2] [] [] t177258 = true := by
  decide +kernel
def t177257 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177257_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,0,9,0,3,2] [12] [] t177257 = true := by
  decide +kernel
def t177256 : CertTree := (.branch false t197164 [(2,t197165),(5,t197166)])
theorem t177256_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,9,12,11,3,2] [] [] t177256 = true := by
  dsimp only [t177256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197164_ok,t197165_ok,t197166_ok]
  decide +kernel
def t177255 : CertTree := (.branch false t197161 [(2,t197162),(7,t197163)])
theorem t177255_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,9,0,11,3,2] [] [] t177255 = true := by
  dsimp only [t177255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197161_ok,t197162_ok,t197163_ok]
  decide +kernel
def t177254 : CertTree := (.conflictDup 2 4 8 11)
theorem t177254_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,9,0,11,3,2] [] [] t177254 = true := by
  decide +kernel
def t177253 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t177253_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,9,0,11,3,2] [12] [] t177253 = true := by
  decide +kernel
def t177252 : CertTree := (.branch false t197158 [(2,t197159),(5,t197160)])
theorem t177252_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,9,11,12,3,2] [] [] t177252 = true := by
  dsimp only [t177252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197158_ok,t197159_ok,t197160_ok]
  decide +kernel
def t177251 : CertTree := (.branch false t197155 [(2,t197156),(8,t197157)])
theorem t177251_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,9,11,0,3,2] [] [] t177251 = true := by
  dsimp only [t177251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197155_ok,t197156_ok,t197157_ok]
  decide +kernel
def t177250 : CertTree := (.conflictDup 0 3 6 8)
theorem t177250_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,9,11,0,3,2] [] [] t177250 = true := by
  decide +kernel
def t177249 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177249_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,9,11,0,3,2] [12] [] t177249 = true := by
  decide +kernel
def t177248 : CertTree := (.conflictDup 4 6 8 11)
theorem t177248_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,9,0,12,3,2] [] [] t177248 = true := by
  decide +kernel
def t177247 : CertTree := (.conflictDup 3 6 6 8)
theorem t177247_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,9,12,0,3,2] [] [] t177247 = true := by
  decide +kernel
def t177246 : CertTree := (.conflictDup 0 3 5 7)
theorem t177246_ok : checkTreeNode 12 85 13 [1,7,12,4,6,11,9,0,0,3,2] [] [] t177246 = true := by
  decide +kernel
def t177245 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177245_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,9,0,0,3,2] [12] [] t177245 = true := by
  decide +kernel
def t177244 : CertTree := (.conflictDup 4 6 8 10)
theorem t177244_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,0,11,12,3,2] [] [] t177244 = true := by
  decide +kernel
def t177243 : CertTree := (.branch false t197152 [(2,t197153),(8,t197154)])
theorem t177243_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,12,11,0,3,2] [] [] t177243 = true := by
  dsimp only [t177243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197152_ok,t197153_ok,t197154_ok]
  decide +kernel
def t177242 : CertTree := (.conflictDup 1 3 3 6)
theorem t177242_ok : checkTreeNode 12 85 13 [1,7,12,4,6,9,0,11,0,3,2] [] [] t177242 = true := by
  decide +kernel
def t177241 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177241_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,0,11,0,3,2] [12] [] t177241 = true := by
  decide +kernel
def t177240 : CertTree := (.conflictDup 4 6 8 10)
theorem t177240_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,11,0,12,3,2] [] [] t177240 = true := by
  decide +kernel
def t177239 : CertTree := (.branch false t197149 [(2,t197150),(8,t197151)])
theorem t177239_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,11,12,0,3,2] [] [] t177239 = true := by
  dsimp only [t177239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197149_ok,t197150_ok,t197151_ok]
  decide +kernel
def t177238 : CertTree := (.conflictDup 0 3 5 7)
theorem t177238_ok : checkTreeNode 12 85 13 [1,7,12,4,6,9,11,0,0,3,2] [] [] t177238 = true := by
  decide +kernel
def t177237 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177237_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,11,0,0,3,2] [12] [] t177237 = true := by
  decide +kernel
def t144281 : CertTree := (.branch false t177301 [(2,t177302),(5,t177303),(6,t177304)])
theorem t144281_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,0,7,11,3,2] [] [] t144281 = true := by
  dsimp only [t144281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177301_ok,t177302_ok,t177303_ok,t177304_ok]
  decide +kernel
def t144280 : CertTree := (.branch false t177297 [(2,t177298),(5,t177299),(8,t177300)])
theorem t144280_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,11,7,0,3,2] [] [] t144280 = true := by
  dsimp only [t144280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177297_ok,t177298_ok,t177299_ok,t177300_ok]
  decide +kernel
def t144279 : CertTree := (.branch false t177293 [(2,t177294),(6,t177295),(8,t177296)])
theorem t144279_ok : checkTreeNode 12 85 12 [1,8,0,4,6,11,0,7,0,3,2] [] [] t144279 = true := by
  dsimp only [t144279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177293_ok,t177294_ok,t177295_ok,t177296_ok]
  decide +kernel
def t144278 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t144278_ok : checkTreeNode 12 85 12 [1,8,11,4,6,0,0,7,0,3,2] [] [] t144278 = true := by
  decide +kernel
def t144277 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144277_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,0,7,0,3,2] [11] [] t144277 = true := by
  decide +kernel
def t144276 : CertTree := (.branch false t177289 [(2,t177290),(5,t177291),(7,t177292)])
theorem t144276_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,7,0,11,3,2] [] [] t144276 = true := by
  dsimp only [t144276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177289_ok,t177290_ok,t177291_ok,t177292_ok]
  decide +kernel
def t144275 : CertTree := (.branch false t177285 [(2,t177286),(5,t177287),(8,t177288)])
theorem t144275_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,7,11,0,3,2] [] [] t144275 = true := by
  dsimp only [t144275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177285_ok,t177286_ok,t177287_ok,t177288_ok]
  decide +kernel
def t144274 : CertTree := (.branch false t177281 [(2,t177282),(7,t177283),(8,t177284)])
theorem t144274_ok : checkTreeNode 12 85 12 [1,8,0,4,6,11,7,0,0,3,2] [] [] t144274 = true := by
  dsimp only [t144274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177281_ok,t177282_ok,t177283_ok,t177284_ok]
  decide +kernel
def t144273 : CertTree := (.branch false t177277 [(5,t177278),(7,t177279),(8,t177280)])
theorem t144273_ok : checkTreeNode 12 85 12 [1,8,11,4,6,0,7,0,0,3,2] [] [] t144273 = true := by
  dsimp only [t144273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177277_ok,t177278_ok,t177279_ok,t177280_ok]
  decide +kernel
def t144272 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t144272_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,7,0,0,3,2] [11] [] t144272 = true := by
  decide +kernel
def t144271 : CertTree := (.dual 2 [(1,p 0x44739c20c6),(1,p 0x2239ce)] [])
theorem t144271_ok : checkTreeNode 12 85 12 [1,8,0,4,6,7,0,0,11,3,2] [] [] t144271 = true := by
  decide +kernel
def t144270 : CertTree := (.branch false t177273 [(2,t177274),(6,t177275),(8,t177276)])
theorem t144270_ok : checkTreeNode 12 85 12 [1,8,0,4,6,7,0,11,0,3,2] [] [] t144270 = true := by
  dsimp only [t144270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177273_ok,t177274_ok,t177275_ok,t177276_ok]
  decide +kernel
def t144269 : CertTree := (.branch false t177269 [(2,t177270),(7,t177271),(8,t177272)])
theorem t144269_ok : checkTreeNode 12 85 12 [1,8,0,4,6,7,11,0,0,3,2] [] [] t144269 = true := by
  dsimp only [t144269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177269_ok,t177270_ok,t177271_ok,t177272_ok]
  decide +kernel
def t144268 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t144268_ok : checkTreeNode 12 85 12 [1,8,11,4,6,7,0,0,0,3,2] [] [] t144268 = true := by
  decide +kernel
def t144267 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t144267_ok : checkTreeNode 12 85 12 [1,8,0,4,6,7,0,0,0,3,2] [11] [] t144267 = true := by
  decide +kernel
def t144266 : CertTree := (.branch false t177265 [(2,t177266),(5,t177267),(6,t177268)])
theorem t144266_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,0,9,11,3,2] [] [] t144266 = true := by
  dsimp only [t144266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177265_ok,t177266_ok,t177267_ok,t177268_ok]
  decide +kernel
def t144265 : CertTree := (.branch false t177261 [(2,t177262),(5,t177263),(8,t177264)])
theorem t144265_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,11,9,0,3,2] [] [] t144265 = true := by
  dsimp only [t144265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177261_ok,t177262_ok,t177263_ok,t177264_ok]
  decide +kernel
def t144264 : CertTree := (.branch false t177257 [(2,t177258),(6,t177259),(8,t177260)])
theorem t144264_ok : checkTreeNode 12 85 12 [1,7,0,4,6,11,0,9,0,3,2] [] [] t144264 = true := by
  dsimp only [t144264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177257_ok,t177258_ok,t177259_ok,t177260_ok]
  decide +kernel
def t144263 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t144263_ok : checkTreeNode 12 85 12 [1,7,11,4,6,0,0,9,0,3,2] [] [] t144263 = true := by
  decide +kernel
def t144262 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144262_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,0,9,0,3,2] [11] [] t144262 = true := by
  decide +kernel
def t144261 : CertTree := (.branch false t177253 [(2,t177254),(5,t177255),(7,t177256)])
theorem t144261_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,9,0,11,3,2] [] [] t144261 = true := by
  dsimp only [t144261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177253_ok,t177254_ok,t177255_ok,t177256_ok]
  decide +kernel
def t144260 : CertTree := (.branch false t177249 [(2,t177250),(5,t177251),(8,t177252)])
theorem t144260_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,9,11,0,3,2] [] [] t144260 = true := by
  dsimp only [t144260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177249_ok,t177250_ok,t177251_ok,t177252_ok]
  decide +kernel
def t144259 : CertTree := (.branch false t177245 [(2,t177246),(7,t177247),(8,t177248)])
theorem t144259_ok : checkTreeNode 12 85 12 [1,7,0,4,6,11,9,0,0,3,2] [] [] t144259 = true := by
  dsimp only [t144259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177245_ok,t177246_ok,t177247_ok,t177248_ok]
  decide +kernel
def t144258 : CertTree := (.dual 11 [(1,p 0xbae420e3c73143988),(1,p 0xbaa420e3c73143188)] [])
theorem t144258_ok : checkTreeNode 12 85 12 [1,7,11,4,6,0,9,0,0,3,2] [] [] t144258 = true := by
  decide +kernel
def t144257 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t144257_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,9,0,0,3,2] [11] [] t144257 = true := by
  decide +kernel
def t144256 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t144256_ok : checkTreeNode 12 85 12 [1,7,0,4,6,9,0,0,11,3,2] [] [] t144256 = true := by
  decide +kernel
def t144255 : CertTree := (.branch false t177241 [(2,t177242),(6,t177243),(8,t177244)])
theorem t144255_ok : checkTreeNode 12 85 12 [1,7,0,4,6,9,0,11,0,3,2] [] [] t144255 = true := by
  dsimp only [t144255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177241_ok,t177242_ok,t177243_ok,t177244_ok]
  decide +kernel
def t144254 : CertTree := (.branch false t177237 [(2,t177238),(7,t177239),(8,t177240)])
theorem t144254_ok : checkTreeNode 12 85 12 [1,7,0,4,6,9,11,0,0,3,2] [] [] t144254 = true := by
  dsimp only [t144254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177237_ok,t177238_ok,t177239_ok,t177240_ok]
  decide +kernel
def t144253 : CertTree := (.conflictDup 2 4 4 6)
theorem t144253_ok : checkTreeNode 12 85 12 [1,7,11,4,6,9,0,0,0,3,2] [] [] t144253 = true := by
  decide +kernel
def t144252 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t144252_ok : checkTreeNode 12 85 12 [1,7,0,4,6,9,0,0,0,3,2] [11] [] t144252 = true := by
  decide +kernel
def t105249 : CertTree := (.branch false t144277 [(2,t144278),(5,t144279),(6,t144280),(8,t144281)])
theorem t105249_ok : checkTreeNode 12 85 11 [1,8,0,4,6,0,0,7,0,3,2] [] [] t105249 = true := by
  dsimp only [t105249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144277_ok,t144278_ok,t144279_ok,t144280_ok,t144281_ok]
  decide +kernel
def t105248 : CertTree := (.branch false t144272 [(2,t144273),(5,t144274),(7,t144275),(8,t144276)])
theorem t105248_ok : checkTreeNode 12 85 11 [1,8,0,4,6,0,7,0,0,3,2] [] [] t105248 = true := by
  dsimp only [t105248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144272_ok,t144273_ok,t144274_ok,t144275_ok,t144276_ok]
  decide +kernel
def t105247 : CertTree := (.branch false t144267 [(2,t144268),(6,t144269),(7,t144270),(8,t144271)])
theorem t105247_ok : checkTreeNode 12 85 11 [1,8,0,4,6,7,0,0,0,3,2] [] [] t105247 = true := by
  dsimp only [t105247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144267_ok,t144268_ok,t144269_ok,t144270_ok,t144271_ok]
  decide +kernel
def t105246 : CertTree := (.branch false t144262 [(2,t144263),(5,t144264),(6,t144265),(8,t144266)])
theorem t105246_ok : checkTreeNode 12 85 11 [1,7,0,4,6,0,0,9,0,3,2] [] [] t105246 = true := by
  dsimp only [t105246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144262_ok,t144263_ok,t144264_ok,t144265_ok,t144266_ok]
  decide +kernel
def t105245 : CertTree := (.branch false t144257 [(2,t144258),(5,t144259),(7,t144260),(8,t144261)])
theorem t105245_ok : checkTreeNode 12 85 11 [1,7,0,4,6,0,9,0,0,3,2] [] [] t105245 = true := by
  dsimp only [t105245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144257_ok,t144258_ok,t144259_ok,t144260_ok,t144261_ok]
  decide +kernel
def t105244 : CertTree := (.branch false t144252 [(2,t144253),(6,t144254),(7,t144255),(8,t144256)])
theorem t105244_ok : checkTreeNode 12 85 11 [1,7,0,4,6,9,0,0,0,3,2] [] [] t105244 = true := by
  dsimp only [t105244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144252_ok,t144253_ok,t144254_ok,t144255_ok,t144256_ok]
  decide +kernel
def t67459 : CertTree := (.dual 10001 [(1667,p 0x78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t67459_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,8,7,9,3,2] [] [] t67459 = true := by
  decide +kernel
def t67458 : CertTree := (.conflictDup 4 6 6 8)
theorem t67458_ok : checkTreeNode 12 85 10 [1,0,0,4,6,9,8,7,0,3,2] [] [] t67458 = true := by
  decide +kernel
def t67457 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e44831441881cc3162882),(926,p 0x5cb4a05a4e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t67457_ok : checkTreeNode 12 85 10 [1,0,9,4,6,0,8,7,0,3,2] [] [] t67457 = true := by
  decide +kernel
def t67456 : CertTree := (.conflictDup 0 2 3 5)
theorem t67456_ok : checkTreeNode 12 85 10 [1,9,0,4,6,0,8,7,0,3,2] [] [] t67456 = true := by
  decide +kernel
def t67455 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67455_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,8,7,0,3,2] [9] [] t67455 = true := by
  decide +kernel
def t67454 : CertTree := (.conflictDup 4 6 8 11)
theorem t67454_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,0,7,9,3,2] [] [] t67454 = true := by
  decide +kernel
def t67453 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67453_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,9,7,0,3,2] [] [] t67453 = true := by
  decide +kernel
def t67452 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67452_ok : checkTreeNode 12 85 10 [1,0,9,4,6,8,0,7,0,3,2] [] [] t67452 = true := by
  decide +kernel
def t67451 : CertTree := (.conflictDup 0 2 3 5)
theorem t67451_ok : checkTreeNode 12 85 10 [1,9,0,4,6,8,0,7,0,3,2] [] [] t67451 = true := by
  decide +kernel
def t67450 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67450_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,0,7,0,3,2] [9] [] t67450 = true := by
  decide +kernel
def t67449 : CertTree := (.advance 3 5 t105249)
theorem t67449_ok : checkTreeNode 12 85 10 [1,8,0,4,6,0,0,7,0,3,2] [] [] t67449 = true := by
  dsimp only [t67449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105249_ok]
  decide +kernel
def t67448 : CertTree := (.dual 10001 [(1667,p 0x78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t67448_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,7,9,8,3,2] [] [] t67448 = true := by
  decide +kernel
def t67447 : CertTree := (.dual 10005 [(556,p 0x2e5a0e29061082884107962882),(1944,p 0x842048a1082),(833,p 0x21080a1082)] [])
theorem t67447_ok : checkTreeNode 12 85 10 [1,0,0,4,6,9,7,0,8,3,2] [] [] t67447 = true := by
  decide +kernel
def t67446 : CertTree := (.conflictDup 2 4 8 11)
theorem t67446_ok : checkTreeNode 12 85 10 [1,0,9,4,6,0,7,0,8,3,2] [] [] t67446 = true := by
  decide +kernel
def t67445 : CertTree := (.conflictDup 0 2 3 5)
theorem t67445_ok : checkTreeNode 12 85 10 [1,9,0,4,6,0,7,0,8,3,2] [] [] t67445 = true := by
  decide +kernel
def t67444 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t67444_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,7,0,8,3,2] [9] [] t67444 = true := by
  decide +kernel
def t67443 : CertTree := (.dual 10001 [(1667,p 0x78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t67443_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,7,8,9,3,2] [] [] t67443 = true := by
  decide +kernel
def t67442 : CertTree := (.conflictDup 4 6 6 8)
theorem t67442_ok : checkTreeNode 12 85 10 [1,0,0,4,6,9,7,8,0,3,2] [] [] t67442 = true := by
  decide +kernel
def t67441 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e44831441881cc3162882),(926,p 0x5cb4a05a4e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t67441_ok : checkTreeNode 12 85 10 [1,0,9,4,6,0,7,8,0,3,2] [] [] t67441 = true := by
  decide +kernel
def t67440 : CertTree := (.conflictDup 0 2 3 5)
theorem t67440_ok : checkTreeNode 12 85 10 [1,9,0,4,6,0,7,8,0,3,2] [] [] t67440 = true := by
  decide +kernel
def t67439 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67439_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,7,8,0,3,2] [9] [] t67439 = true := by
  decide +kernel
def t67438 : CertTree := (.conflictDup 4 6 8 11)
theorem t67438_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,7,0,9,3,2] [] [] t67438 = true := by
  decide +kernel
def t67437 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67437_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,7,9,0,3,2] [] [] t67437 = true := by
  decide +kernel
def t67436 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67436_ok : checkTreeNode 12 85 10 [1,0,9,4,6,8,7,0,0,3,2] [] [] t67436 = true := by
  decide +kernel
def t67435 : CertTree := (.conflictDup 0 2 3 5)
theorem t67435_ok : checkTreeNode 12 85 10 [1,9,0,4,6,8,7,0,0,3,2] [] [] t67435 = true := by
  decide +kernel
def t67434 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67434_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,7,0,0,3,2] [9] [] t67434 = true := by
  decide +kernel
def t67433 : CertTree := (.advance 3 5 t105248)
theorem t67433_ok : checkTreeNode 12 85 10 [1,8,0,4,6,0,7,0,0,3,2] [] [] t67433 = true := by
  dsimp only [t67433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105248_ok]
  decide +kernel
def t67432 : CertTree := (.conflictDup 3 6 7 9)
theorem t67432_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,0,8,9,3,2] [] [] t67432 = true := by
  decide +kernel
def t67431 : CertTree := (.conflictDup 3 6 6 8)
theorem t67431_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,9,8,0,3,2] [] [] t67431 = true := by
  decide +kernel
def t67430 : CertTree := (.conflictDup 2 4 4 6)
theorem t67430_ok : checkTreeNode 12 85 10 [1,0,9,4,6,7,0,8,0,3,2] [] [] t67430 = true := by
  decide +kernel
def t67429 : CertTree := (.conflictDup 0 2 3 5)
theorem t67429_ok : checkTreeNode 12 85 10 [1,9,0,4,6,7,0,8,0,3,2] [] [] t67429 = true := by
  decide +kernel
def t67428 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67428_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,0,8,0,3,2] [9] [] t67428 = true := by
  decide +kernel
def t67427 : CertTree := (.dual 10006 [(556,p 0x172d071683094147962882),(2222,p 0x842038a1082),(555,p 0x38a1082)] [])
theorem t67427_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,8,0,9,3,2] [] [] t67427 = true := by
  decide +kernel
def t67426 : CertTree := (.conflictDup 3 6 6 8)
theorem t67426_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,8,9,0,3,2] [] [] t67426 = true := by
  decide +kernel
def t67425 : CertTree := (.conflictDup 2 4 4 6)
theorem t67425_ok : checkTreeNode 12 85 10 [1,0,9,4,6,7,8,0,0,3,2] [] [] t67425 = true := by
  decide +kernel
def t67424 : CertTree := (.conflictDup 0 2 3 5)
theorem t67424_ok : checkTreeNode 12 85 10 [1,9,0,4,6,7,8,0,0,3,2] [] [] t67424 = true := by
  decide +kernel
def t67423 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67423_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,8,0,0,3,2] [9] [] t67423 = true := by
  decide +kernel
def t67422 : CertTree := (.advance 3 5 t105247)
theorem t67422_ok : checkTreeNode 12 85 10 [1,8,0,4,6,7,0,0,0,3,2] [] [] t67422 = true := by
  dsimp only [t67422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105247_ok]
  decide +kernel
def t67421 : CertTree := (.dual 2 [(1,p 0x113c631820c6),(1,p 0x89e318c)] [])
theorem t67421_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,0,0,9,3,2] [] [] t67421 = true := by
  decide +kernel
def t67420 : CertTree := (.advance 3 5 t105246)
theorem t67420_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,0,9,0,3,2] [] [] t67420 = true := by
  dsimp only [t67420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105246_ok]
  decide +kernel
def t67419 : CertTree := (.advance 3 5 t105245)
theorem t67419_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,9,0,0,3,2] [] [] t67419 = true := by
  dsimp only [t67419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105245_ok]
  decide +kernel
def t67418 : CertTree := (.advance 3 5 t105244)
theorem t67418_ok : checkTreeNode 12 85 10 [1,7,0,4,6,9,0,0,0,3,2] [] [] t67418 = true := by
  dsimp only [t67418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105244_ok]
  decide +kernel
def t67417 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t67417_ok : checkTreeNode 12 85 10 [1,7,9,4,6,0,0,0,0,3,2] [] [] t67417 = true := by
  decide +kernel
def t67416 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t67416_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,0,0,0,3,2] [9] [] t67416 = true := by
  decide +kernel
def t36288 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t36288_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,0,7,8,3,2] [] [] t36288 = true := by
  decide +kernel
def t36287 : CertTree := (.branch false t67455 [(1,t67456),(2,t67457),(5,t67458),(8,t67459)])
theorem t36287_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,8,7,0,3,2] [] [] t36287 = true := by
  dsimp only [t36287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67455_ok,t67456_ok,t67457_ok,t67458_ok,t67459_ok]
  decide +kernel
def t36286 : CertTree := (.branch false t67450 [(1,t67451),(2,t67452),(6,t67453),(8,t67454)])
theorem t36286_ok : checkTreeNode 12 85 9 [1,0,0,4,6,8,0,7,0,3,2] [] [] t36286 = true := by
  dsimp only [t36286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67450_ok,t67451_ok,t67452_ok,t67453_ok,t67454_ok]
  decide +kernel
def t36285 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t36285_ok : checkTreeNode 12 85 9 [1,0,8,4,6,0,0,7,0,3,2] [] [] t36285 = true := by
  decide +kernel
def t36284 : CertTree := (.advance 0 2 t67449)
theorem t36284_ok : checkTreeNode 12 85 9 [1,8,0,4,6,0,0,7,0,3,2] [] [] t36284 = true := by
  dsimp only [t36284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67449_ok]
  decide +kernel
def t36283 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t36283_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,0,7,0,3,2] [8] [] t36283 = true := by
  decide +kernel
def t36282 : CertTree := (.branch false t67444 [(1,t67445),(2,t67446),(5,t67447),(7,t67448)])
theorem t36282_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,7,0,8,3,2] [] [] t36282 = true := by
  dsimp only [t36282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67444_ok,t67445_ok,t67446_ok,t67447_ok,t67448_ok]
  decide +kernel
def t36281 : CertTree := (.branch false t67439 [(1,t67440),(2,t67441),(5,t67442),(8,t67443)])
theorem t36281_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,7,8,0,3,2] [] [] t36281 = true := by
  dsimp only [t36281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67439_ok,t67440_ok,t67441_ok,t67442_ok,t67443_ok]
  decide +kernel
def t36280 : CertTree := (.branch false t67434 [(1,t67435),(2,t67436),(7,t67437),(8,t67438)])
theorem t36280_ok : checkTreeNode 12 85 9 [1,0,0,4,6,8,7,0,0,3,2] [] [] t36280 = true := by
  dsimp only [t36280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67434_ok,t67435_ok,t67436_ok,t67437_ok,t67438_ok]
  decide +kernel
def t36279 : CertTree := (.dual 9999 [(333,p 0xbae5a0e44831439881cc3162882),(334,p 0xbae5a0e44731439881cc3162882),(333,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t36279_ok : checkTreeNode 12 85 9 [1,0,8,4,6,0,7,0,0,3,2] [] [] t36279 = true := by
  decide +kernel
def t36278 : CertTree := (.advance 0 2 t67433)
theorem t36278_ok : checkTreeNode 12 85 9 [1,8,0,4,6,0,7,0,0,3,2] [] [] t36278 = true := by
  dsimp only [t36278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67433_ok]
  decide +kernel
def t36277 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t36277_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,7,0,0,3,2] [8] [] t36277 = true := by
  decide +kernel
def t36276 : CertTree := (.conflictDup 4 6 8 11)
theorem t36276_ok : checkTreeNode 12 85 9 [1,0,0,4,6,7,0,0,8,3,2] [] [] t36276 = true := by
  decide +kernel
def t36275 : CertTree := (.branch false t67428 [(1,t67429),(2,t67430),(6,t67431),(8,t67432)])
theorem t36275_ok : checkTreeNode 12 85 9 [1,0,0,4,6,7,0,8,0,3,2] [] [] t36275 = true := by
  dsimp only [t36275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67428_ok,t67429_ok,t67430_ok,t67431_ok,t67432_ok]
  decide +kernel
def t36274 : CertTree := (.branch false t67423 [(1,t67424),(2,t67425),(7,t67426),(8,t67427)])
theorem t36274_ok : checkTreeNode 12 85 9 [1,0,0,4,6,7,8,0,0,3,2] [] [] t36274 = true := by
  dsimp only [t36274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67423_ok,t67424_ok,t67425_ok,t67426_ok,t67427_ok]
  decide +kernel
def t36273 : CertTree := (.dual 9999 [(306,p 0xbaeb96730839441c81ce31a3082),(102,p 0x5d74c839839ca1ce4162082),(816,p 0x2eba241cc1ce5122082),(103,p 0x1744f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t36273_ok : checkTreeNode 12 85 9 [1,0,8,4,6,7,0,0,0,3,2] [] [] t36273 = true := by
  decide +kernel
def t36272 : CertTree := (.advance 0 2 t67422)
theorem t36272_ok : checkTreeNode 12 85 9 [1,8,0,4,6,7,0,0,0,3,2] [] [] t36272 = true := by
  dsimp only [t36272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67422_ok]
  decide +kernel
def t36271 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t36271_ok : checkTreeNode 12 85 9 [1,0,0,4,6,7,0,0,0,3,2] [8] [] t36271 = true := by
  decide +kernel
def t36270 : CertTree := (.branch false t67416 [(2,t67417),(5,t67418),(6,t67419),(7,t67420),(8,t67421)])
theorem t36270_ok : checkTreeNode 12 85 9 [1,7,0,4,6,0,0,0,0,3,2] [] [] t36270 = true := by
  dsimp only [t36270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67416_ok,t67417_ok,t67418_ok,t67419_ok,t67420_ok,t67421_ok]
  decide +kernel
def t18422 : CertTree := (.conflictDup 3 5 8 10)
theorem t18422_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,0,7,3,2] [] [] t18422 = true := by
  decide +kernel
def t18421 : CertTree := (.branch false t36283 [(1,t36284),(2,t36285),(5,t36286),(6,t36287),(8,t36288)])
theorem t18421_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,7,0,3,2] [] [] t18421 = true := by
  dsimp only [t18421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36283_ok,t36284_ok,t36285_ok,t36286_ok,t36287_ok,t36288_ok]
  decide +kernel
def t18420 : CertTree := (.branch false t36277 [(1,t36278),(2,t36279),(5,t36280),(7,t36281),(8,t36282)])
theorem t18420_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,7,0,0,3,2] [] [] t18420 = true := by
  dsimp only [t18420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36277_ok,t36278_ok,t36279_ok,t36280_ok,t36281_ok,t36282_ok]
  decide +kernel
def t18419 : CertTree := (.branch false t36271 [(1,t36272),(2,t36273),(6,t36274),(7,t36275),(8,t36276)])
theorem t18419_ok : checkTreeNode 12 85 8 [1,0,0,4,6,7,0,0,0,3,2] [] [] t18419 = true := by
  dsimp only [t18419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36271_ok,t36272_ok,t36273_ok,t36274_ok,t36275_ok,t36276_ok]
  decide +kernel
def t18418 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t18418_ok : checkTreeNode 12 85 8 [1,0,7,4,6,0,0,0,0,3,2] [] [] t18418 = true := by
  decide +kernel
def t18417 : CertTree := (.advance 0 2 t36270)
theorem t18417_ok : checkTreeNode 12 85 8 [1,7,0,4,6,0,0,0,0,3,2] [] [] t18417 = true := by
  dsimp only [t18417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36270_ok]
  decide +kernel
def t18416 : CertTree := (.dual 48 [(2,p 0x2ebae99062873106962882),(1,p 0x2eba688e62863105922082),(2,p 0x2eba288e62863104922082),(3,p 0x174513c631438e1882),(1,p 0x44f18c60a1082)] [])
theorem t18416_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,0,0,3,2] [7] [] t18416 = true := by
  decide +kernel
def t8615 : CertTree := (.branch false t18416 [(1,t18417),(2,t18418),(5,t18419),(6,t18420),(7,t18421),(8,t18422)])
theorem t8615_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,0,0,0,3,2] [] [] t8615 = true := by
  dsimp only [t8615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18416_ok,t18417_ok,t18418_ok,t18419_ok,t18420_ok,t18421_ok,t18422_ok]
  decide +kernel
end Pure12L85
