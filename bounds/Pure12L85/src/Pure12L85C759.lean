import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210260 : CertTree := (.conflictDup 1 3 8 10)
theorem t210260_ok : checkTreeNode 12 85 17 [1,4,16,11,2,8,7,12,14,6,3] [] [] t210260 = true := by
  decide +kernel
def t210259 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210259_ok : checkTreeNode 12 85 17 [1,4,0,11,2,8,7,12,14,6,3] [16] [] t210259 = true := by
  decide +kernel
def t208415 : CertTree := (.conflictDup 3 6 7 9)
theorem t208415_ok : checkTreeNode 12 85 16 [1,4,0,10,2,11,7,15,8,6,3] [] [] t208415 = true := by
  decide +kernel
def t208414 : CertTree := (.conflictDup 0 3 4 7)
theorem t208414_ok : checkTreeNode 12 85 16 [1,4,15,10,2,11,7,0,8,6,3] [] [] t208414 = true := by
  decide +kernel
def t208413 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208413_ok : checkTreeNode 12 85 16 [1,4,0,10,2,11,7,0,8,6,3] [15] [] t208413 = true := by
  decide +kernel
def t208412 : CertTree := (.branch false t210259 [(2,t210260)])
theorem t208412_ok : checkTreeNode 12 85 16 [1,4,0,11,2,8,7,12,14,6,3] [] [] t208412 = true := by
  dsimp only [t208412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210259_ok,t210260_ok]
  decide +kernel
def t202207 : CertTree := (.conflictDup 3 6 8 11)
theorem t202207_ok : checkTreeNode 12 85 15 [1,4,0,11,2,10,8,7,14,6,3] [] [] t202207 = true := by
  decide +kernel
def t202206 : CertTree := (.conflictDup 2 4 5 8)
theorem t202206_ok : checkTreeNode 12 85 15 [1,4,14,11,2,10,8,7,0,6,3] [] [] t202206 = true := by
  decide +kernel
def t202205 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202205_ok : checkTreeNode 12 85 15 [1,4,0,11,2,10,8,7,0,6,3] [14] [] t202205 = true := by
  decide +kernel
def t202204 : CertTree := (.conflictDup 3 6 8 11)
theorem t202204_ok : checkTreeNode 12 85 15 [1,4,0,10,2,11,8,7,14,6,3] [] [] t202204 = true := by
  decide +kernel
def t202203 : CertTree := (.conflictDup 2 5 5 8)
theorem t202203_ok : checkTreeNode 12 85 15 [1,4,14,10,2,11,8,7,0,6,3] [] [] t202203 = true := by
  decide +kernel
def t202202 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202202_ok : checkTreeNode 12 85 15 [1,4,0,10,2,11,8,7,0,6,3] [14] [] t202202 = true := by
  decide +kernel
def t202201 : CertTree := (.conflictDup 3 6 8 11)
theorem t202201_ok : checkTreeNode 12 85 15 [1,4,12,13,2,8,11,7,14,6,3] [] [] t202201 = true := by
  decide +kernel
def t202200 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t202200_ok : checkTreeNode 12 85 15 [1,4,12,13,2,8,11,7,0,6,3] [14] [] t202200 = true := by
  decide +kernel
def t202199 : CertTree := (.conflictDup 5 7 8 10)
theorem t202199_ok : checkTreeNode 12 85 15 [1,4,0,11,2,8,12,7,14,6,3] [] [] t202199 = true := by
  decide +kernel
def t202198 : CertTree := (.conflictDup 0 3 6 8)
theorem t202198_ok : checkTreeNode 12 85 15 [1,4,14,11,2,8,12,7,0,6,3] [] [] t202198 = true := by
  decide +kernel
def t202197 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202197_ok : checkTreeNode 12 85 15 [1,4,0,11,2,8,12,7,0,6,3] [14] [] t202197 = true := by
  decide +kernel
def t202196 : CertTree := (.conflictDup 5 7 8 11)
theorem t202196_ok : checkTreeNode 12 85 15 [1,4,0,8,2,11,12,7,14,6,3] [] [] t202196 = true := by
  decide +kernel
def t202195 : CertTree := (.conflictDup 0 3 6 8)
theorem t202195_ok : checkTreeNode 12 85 15 [1,4,14,8,2,11,12,7,0,6,3] [] [] t202195 = true := by
  decide +kernel
def t202194 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202194_ok : checkTreeNode 12 85 15 [1,4,0,8,2,11,12,7,0,6,3] [14] [] t202194 = true := by
  decide +kernel
def t202193 : CertTree := (.branch false t208413 [(2,t208414),(7,t208415)])
theorem t202193_ok : checkTreeNode 12 85 15 [1,4,0,10,2,11,7,0,8,6,3] [] [] t202193 = true := by
  dsimp only [t202193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208413_ok,t208414_ok,t208415_ok]
  decide +kernel
def t202192 : CertTree := (.conflictDup 3 6 8 11)
theorem t202192_ok : checkTreeNode 12 85 15 [1,4,0,11,2,10,7,8,14,6,3] [] [] t202192 = true := by
  decide +kernel
def t202191 : CertTree := (.conflictDup 2 4 5 8)
theorem t202191_ok : checkTreeNode 12 85 15 [1,4,14,11,2,10,7,8,0,6,3] [] [] t202191 = true := by
  decide +kernel
def t202190 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202190_ok : checkTreeNode 12 85 15 [1,4,0,11,2,10,7,8,0,6,3] [14] [] t202190 = true := by
  decide +kernel
def t202189 : CertTree := (.conflictDup 3 6 8 11)
theorem t202189_ok : checkTreeNode 12 85 15 [1,4,0,10,2,11,7,8,14,6,3] [] [] t202189 = true := by
  decide +kernel
def t202188 : CertTree := (.conflictDup 2 5 5 8)
theorem t202188_ok : checkTreeNode 12 85 15 [1,4,14,10,2,11,7,8,0,6,3] [] [] t202188 = true := by
  decide +kernel
def t202187 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202187_ok : checkTreeNode 12 85 15 [1,4,0,10,2,11,7,8,0,6,3] [14] [] t202187 = true := by
  decide +kernel
def t202186 : CertTree := (.advance 5 7 t208412)
theorem t202186_ok : checkTreeNode 12 85 15 [1,4,0,11,2,8,7,12,14,6,3] [] [] t202186 = true := by
  dsimp only [t202186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208412_ok]
  decide +kernel
def t202185 : CertTree := (.conflictDup 0 3 6 8)
theorem t202185_ok : checkTreeNode 12 85 15 [1,4,14,11,2,8,7,12,0,6,3] [] [] t202185 = true := by
  decide +kernel
def t202184 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202184_ok : checkTreeNode 12 85 15 [1,4,0,11,2,8,7,12,0,6,3] [14] [] t202184 = true := by
  decide +kernel
def t202183 : CertTree := (.conflictDup 4 7 8 10)
theorem t202183_ok : checkTreeNode 12 85 15 [1,4,0,8,2,11,7,12,14,6,3] [] [] t202183 = true := by
  decide +kernel
def t202182 : CertTree := (.conflictDup 0 3 6 8)
theorem t202182_ok : checkTreeNode 12 85 15 [1,4,14,8,2,11,7,12,0,6,3] [] [] t202182 = true := by
  decide +kernel
def t202181 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202181_ok : checkTreeNode 12 85 15 [1,4,0,8,2,11,7,12,0,6,3] [14] [] t202181 = true := by
  decide +kernel
def t202180 : CertTree := (.conflictDup 4 6 8 10)
theorem t202180_ok : checkTreeNode 12 85 15 [1,4,8,0,2,14,7,11,10,6,3] [] [] t202180 = true := by
  decide +kernel
def t202179 : CertTree := (.conflictDup 3 5 8 10)
theorem t202179_ok : checkTreeNode 12 85 15 [1,4,8,14,2,0,7,11,10,6,3] [] [] t202179 = true := by
  decide +kernel
def t202178 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202178_ok : checkTreeNode 12 85 15 [1,4,8,0,2,0,7,11,10,6,3] [14] [] t202178 = true := by
  decide +kernel
def t188161 : CertTree := (.conflictDup 5 7 7 11)
theorem t188161_ok : checkTreeNode 12 85 14 [1,4,0,10,2,13,11,7,8,6,3] [] [] t188161 = true := by
  decide +kernel
def t188160 : CertTree := (.conflictDup 1 3 8 11)
theorem t188160_ok : checkTreeNode 12 85 14 [1,4,13,10,2,0,11,7,8,6,3] [] [] t188160 = true := by
  decide +kernel
def t188159 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188159_ok : checkTreeNode 12 85 14 [1,4,0,10,2,0,11,7,8,6,3] [13] [] t188159 = true := by
  decide +kernel
def t188158 : CertTree := (.branch false t202205 [(2,t202206),(8,t202207)])
theorem t188158_ok : checkTreeNode 12 85 14 [1,4,0,11,2,10,8,7,0,6,3] [] [] t188158 = true := by
  dsimp only [t188158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202205_ok,t202206_ok,t202207_ok]
  decide +kernel
def t188157 : CertTree := (.conflictDup 4 6 6 8)
theorem t188157_ok : checkTreeNode 12 85 14 [1,4,0,10,2,13,8,7,11,6,3] [] [] t188157 = true := by
  decide +kernel
def t188156 : CertTree := (.conflictDup 1 3 8 10)
theorem t188156_ok : checkTreeNode 12 85 14 [1,4,13,10,2,0,8,7,11,6,3] [] [] t188156 = true := by
  decide +kernel
def t188155 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188155_ok : checkTreeNode 12 85 14 [1,4,0,10,2,0,8,7,11,6,3] [13] [] t188155 = true := by
  decide +kernel
def t188154 : CertTree := (.branch false t202202 [(2,t202203),(8,t202204)])
theorem t188154_ok : checkTreeNode 12 85 14 [1,4,0,10,2,11,8,7,0,6,3] [] [] t188154 = true := by
  dsimp only [t188154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202202_ok,t202203_ok,t202204_ok]
  decide +kernel
def t188153 : CertTree := (.conflictDup 6 8 8 11)
theorem t188153_ok : checkTreeNode 12 85 14 [1,4,0,12,2,8,13,7,11,6,3] [] [] t188153 = true := by
  decide +kernel
def t188152 : CertTree := (.conflictDup 1 3 8 10)
theorem t188152_ok : checkTreeNode 12 85 14 [1,4,13,12,2,8,0,7,11,6,3] [] [] t188152 = true := by
  decide +kernel
def t188151 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188151_ok : checkTreeNode 12 85 14 [1,4,0,12,2,8,0,7,11,6,3] [13] [] t188151 = true := by
  decide +kernel
def t188150 : CertTree := (.conflictDup 3 6 8 11)
theorem t188150_ok : checkTreeNode 12 85 14 [1,4,0,12,2,8,11,7,13,6,3] [] [] t188150 = true := by
  decide +kernel
def t188149 : CertTree := (.conflictDup 0 3 6 8)
theorem t188149_ok : checkTreeNode 12 85 14 [1,4,13,12,2,8,11,7,0,6,3] [] [] t188149 = true := by
  decide +kernel
def t188148 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188148_ok : checkTreeNode 12 85 14 [1,4,0,12,2,8,11,7,0,6,3] [13] [] t188148 = true := by
  decide +kernel
def t188147 : CertTree := (.conflictDup 5 7 8 10)
theorem t188147_ok : checkTreeNode 12 85 14 [1,4,12,0,2,8,11,7,13,6,3] [] [] t188147 = true := by
  decide +kernel
def t188146 : CertTree := (.branch false t202200 [(8,t202201)])
theorem t188146_ok : checkTreeNode 12 85 14 [1,4,12,13,2,8,11,7,0,6,3] [] [] t188146 = true := by
  dsimp only [t188146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202200_ok,t202201_ok]
  decide +kernel
def t188145 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188145_ok : checkTreeNode 12 85 14 [1,4,12,0,2,8,11,7,0,6,3] [13] [] t188145 = true := by
  decide +kernel
def t188144 : CertTree := (.branch false t202197 [(2,t202198),(8,t202199)])
theorem t188144_ok : checkTreeNode 12 85 14 [1,4,0,11,2,8,12,7,0,6,3] [] [] t188144 = true := by
  dsimp only [t188144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202197_ok,t202198_ok,t202199_ok]
  decide +kernel
def t188143 : CertTree := (.conflictDup 5 7 8 11)
theorem t188143_ok : checkTreeNode 12 85 14 [1,4,11,0,2,8,13,7,12,6,3] [] [] t188143 = true := by
  decide +kernel
def t188142 : CertTree := (.conflictDup 1 4 7 11)
theorem t188142_ok : checkTreeNode 12 85 14 [1,4,11,13,2,8,0,7,12,6,3] [] [] t188142 = true := by
  decide +kernel
def t188141 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188141_ok : checkTreeNode 12 85 14 [1,4,11,0,2,8,0,7,12,6,3] [13] [] t188141 = true := by
  decide +kernel
def t188140 : CertTree := (.conflictDup 4 7 8 11)
theorem t188140_ok : checkTreeNode 12 85 14 [1,4,11,0,2,8,12,7,13,6,3] [] [] t188140 = true := by
  decide +kernel
def t188139 : CertTree := (.conflictDup 0 4 4 8)
theorem t188139_ok : checkTreeNode 12 85 14 [1,4,11,13,2,8,12,7,0,6,3] [] [] t188139 = true := by
  decide +kernel
def t188138 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188138_ok : checkTreeNode 12 85 14 [1,4,11,0,2,8,12,7,0,6,3] [13] [] t188138 = true := by
  decide +kernel
def t188137 : CertTree := (.conflictDup 4 7 7 11)
theorem t188137_ok : checkTreeNode 12 85 14 [1,4,0,8,2,13,12,7,11,6,3] [] [] t188137 = true := by
  decide +kernel
def t188136 : CertTree := (.conflictDup 1 3 8 10)
theorem t188136_ok : checkTreeNode 12 85 14 [1,4,13,8,2,0,12,7,11,6,3] [] [] t188136 = true := by
  decide +kernel
def t188135 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188135_ok : checkTreeNode 12 85 14 [1,4,0,8,2,0,12,7,11,6,3] [13] [] t188135 = true := by
  decide +kernel
def t188134 : CertTree := (.conflictDup 6 8 8 11)
theorem t188134_ok : checkTreeNode 12 85 14 [1,4,0,8,2,12,13,7,11,6,3] [] [] t188134 = true := by
  decide +kernel
def t188133 : CertTree := (.conflictDup 1 3 8 10)
theorem t188133_ok : checkTreeNode 12 85 14 [1,4,13,8,2,12,0,7,11,6,3] [] [] t188133 = true := by
  decide +kernel
def t188132 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188132_ok : checkTreeNode 12 85 14 [1,4,0,8,2,12,0,7,11,6,3] [13] [] t188132 = true := by
  decide +kernel
def t188131 : CertTree := (.conflictDup 3 6 8 11)
theorem t188131_ok : checkTreeNode 12 85 14 [1,4,0,8,2,12,11,7,13,6,3] [] [] t188131 = true := by
  decide +kernel
def t188130 : CertTree := (.conflictDup 0 3 6 8)
theorem t188130_ok : checkTreeNode 12 85 14 [1,4,13,8,2,12,11,7,0,6,3] [] [] t188130 = true := by
  decide +kernel
def t188129 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188129_ok : checkTreeNode 12 85 14 [1,4,0,8,2,12,11,7,0,6,3] [13] [] t188129 = true := by
  decide +kernel
def t188128 : CertTree := (.branch false t202194 [(2,t202195),(8,t202196)])
theorem t188128_ok : checkTreeNode 12 85 14 [1,4,0,8,2,11,12,7,0,6,3] [] [] t188128 = true := by
  dsimp only [t188128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202194_ok,t202195_ok,t202196_ok]
  decide +kernel
def t188127 : CertTree := (.conflictDup 3 6 7 10)
theorem t188127_ok : checkTreeNode 12 85 14 [1,4,0,10,2,13,7,11,8,6,3] [] [] t188127 = true := by
  decide +kernel
def t188126 : CertTree := (.conflictDup 1 3 8 11)
theorem t188126_ok : checkTreeNode 12 85 14 [1,4,13,10,2,0,7,11,8,6,3] [] [] t188126 = true := by
  decide +kernel
def t188125 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188125_ok : checkTreeNode 12 85 14 [1,4,0,10,2,0,7,11,8,6,3] [13] [] t188125 = true := by
  decide +kernel
def t188124 : CertTree := (.advance 8 10 t202193)
theorem t188124_ok : checkTreeNode 12 85 14 [1,4,0,10,2,11,7,0,8,6,3] [] [] t188124 = true := by
  dsimp only [t188124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202193_ok]
  decide +kernel
def t188123 : CertTree := (.branch false t202190 [(2,t202191),(8,t202192)])
theorem t188123_ok : checkTreeNode 12 85 14 [1,4,0,11,2,10,7,8,0,6,3] [] [] t188123 = true := by
  dsimp only [t188123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202190_ok,t202191_ok,t202192_ok]
  decide +kernel
def t188122 : CertTree := (.conflictDup 5 7 8 11)
theorem t188122_ok : checkTreeNode 12 85 14 [1,4,0,10,2,13,7,8,11,6,3] [] [] t188122 = true := by
  decide +kernel
def t188121 : CertTree := (.conflictDup 1 3 8 10)
theorem t188121_ok : checkTreeNode 12 85 14 [1,4,13,10,2,0,7,8,11,6,3] [] [] t188121 = true := by
  decide +kernel
def t188120 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188120_ok : checkTreeNode 12 85 14 [1,4,0,10,2,0,7,8,11,6,3] [13] [] t188120 = true := by
  decide +kernel
def t188119 : CertTree := (.branch false t202187 [(2,t202188),(8,t202189)])
theorem t188119_ok : checkTreeNode 12 85 14 [1,4,0,10,2,11,7,8,0,6,3] [] [] t188119 = true := by
  dsimp only [t188119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202187_ok,t202188_ok,t202189_ok]
  decide +kernel
def t188118 : CertTree := (.conflictDup 3 6 8 11)
theorem t188118_ok : checkTreeNode 12 85 14 [1,4,0,12,2,8,7,11,13,6,3] [] [] t188118 = true := by
  decide +kernel
def t188117 : CertTree := (.conflictDup 0 3 6 8)
theorem t188117_ok : checkTreeNode 12 85 14 [1,4,13,12,2,8,7,11,0,6,3] [] [] t188117 = true := by
  decide +kernel
def t188116 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188116_ok : checkTreeNode 12 85 14 [1,4,0,12,2,8,7,11,0,6,3] [13] [] t188116 = true := by
  decide +kernel
def t188115 : CertTree := (.branch false t202184 [(2,t202185),(8,t202186)])
theorem t188115_ok : checkTreeNode 12 85 14 [1,4,0,11,2,8,7,12,0,6,3] [] [] t188115 = true := by
  dsimp only [t188115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202184_ok,t202185_ok,t202186_ok]
  decide +kernel
def t188114 : CertTree := (.conflictDup 5 7 8 11)
theorem t188114_ok : checkTreeNode 12 85 14 [1,4,0,8,2,13,7,12,11,6,3] [] [] t188114 = true := by
  decide +kernel
def t188113 : CertTree := (.conflictDup 1 3 8 10)
theorem t188113_ok : checkTreeNode 12 85 14 [1,4,13,8,2,0,7,12,11,6,3] [] [] t188113 = true := by
  decide +kernel
def t188112 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188112_ok : checkTreeNode 12 85 14 [1,4,0,8,2,0,7,12,11,6,3] [13] [] t188112 = true := by
  decide +kernel
def t188111 : CertTree := (.conflictDup 6 8 8 11)
theorem t188111_ok : checkTreeNode 12 85 14 [1,4,0,8,2,12,7,13,11,6,3] [] [] t188111 = true := by
  decide +kernel
def t188110 : CertTree := (.conflictDup 1 3 8 10)
theorem t188110_ok : checkTreeNode 12 85 14 [1,4,13,8,2,12,7,0,11,6,3] [] [] t188110 = true := by
  decide +kernel
def t188109 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188109_ok : checkTreeNode 12 85 14 [1,4,0,8,2,12,7,0,11,6,3] [13] [] t188109 = true := by
  decide +kernel
def t188108 : CertTree := (.conflictDup 3 6 8 11)
theorem t188108_ok : checkTreeNode 12 85 14 [1,4,0,8,2,12,7,11,13,6,3] [] [] t188108 = true := by
  decide +kernel
def t188107 : CertTree := (.conflictDup 0 3 6 8)
theorem t188107_ok : checkTreeNode 12 85 14 [1,4,13,8,2,12,7,11,0,6,3] [] [] t188107 = true := by
  decide +kernel
def t188106 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188106_ok : checkTreeNode 12 85 14 [1,4,0,8,2,12,7,11,0,6,3] [13] [] t188106 = true := by
  decide +kernel
def t188105 : CertTree := (.branch false t202181 [(2,t202182),(8,t202183)])
theorem t188105_ok : checkTreeNode 12 85 14 [1,4,0,8,2,11,7,12,0,6,3] [] [] t188105 = true := by
  dsimp only [t188105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202181_ok,t202182_ok,t202183_ok]
  decide +kernel
def t188104 : CertTree := (.branch false t202178 [(3,t202179),(5,t202180)])
theorem t188104_ok : checkTreeNode 12 85 14 [1,4,8,0,2,0,7,11,10,6,3] [] [] t188104 = true := by
  dsimp only [t188104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202178_ok,t202179_ok,t202180_ok]
  decide +kernel
def t160981 : CertTree := (.branch false t188159 [(2,t188160),(5,t188161)])
theorem t160981_ok : checkTreeNode 12 85 13 [1,4,0,10,2,0,11,7,8,6,3] [] [] t160981 = true := by
  dsimp only [t160981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188159_ok,t188160_ok,t188161_ok]
  decide +kernel
def t160980 : CertTree := (.conflictDup 3 6 6 9)
theorem t160980_ok : checkTreeNode 12 85 13 [1,4,0,11,2,12,8,7,10,6,3] [] [] t160980 = true := by
  decide +kernel
def t160979 : CertTree := (.conflictDup 1 3 8 10)
theorem t160979_ok : checkTreeNode 12 85 13 [1,4,12,11,2,0,8,7,10,6,3] [] [] t160979 = true := by
  decide +kernel
def t160978 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t160978_ok : checkTreeNode 12 85 13 [1,4,0,11,2,0,8,7,10,6,3] [12] [] t160978 = true := by
  decide +kernel
def t160977 : CertTree := (.advance 3 5 t188158)
theorem t160977_ok : checkTreeNode 12 85 13 [1,4,0,11,2,10,8,7,0,6,3] [] [] t160977 = true := by
  dsimp only [t160977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188158_ok]
  decide +kernel
def t160976 : CertTree := (.branch false t188155 [(2,t188156),(5,t188157)])
theorem t160976_ok : checkTreeNode 12 85 13 [1,4,0,10,2,0,8,7,11,6,3] [] [] t160976 = true := by
  dsimp only [t160976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188155_ok,t188156_ok,t188157_ok]
  decide +kernel
def t160975 : CertTree := (.advance 4 6 t188154)
theorem t160975_ok : checkTreeNode 12 85 13 [1,4,0,10,2,11,8,7,0,6,3] [] [] t160975 = true := by
  dsimp only [t160975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188154_ok]
  decide +kernel
def t160974 : CertTree := (.conflictDup 5 7 8 11)
theorem t160974_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,12,7,11,6,3] [] [] t160974 = true := by
  decide +kernel
def t160973 : CertTree := (.branch false t188151 [(2,t188152),(6,t188153)])
theorem t160973_ok : checkTreeNode 12 85 13 [1,4,0,12,2,8,0,7,11,6,3] [] [] t160973 = true := by
  dsimp only [t160973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188151_ok,t188152_ok,t188153_ok]
  decide +kernel
def t160972 : CertTree := (.conflictDup 0 3 8 10)
theorem t160972_ok : checkTreeNode 12 85 13 [1,4,12,0,2,8,0,7,11,6,3] [] [] t160972 = true := by
  decide +kernel
def t160971 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160971_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,0,7,11,6,3] [12] [] t160971 = true := by
  decide +kernel
def t160970 : CertTree := (.conflictDup 4 7 8 11)
theorem t160970_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,11,7,12,6,3] [] [] t160970 = true := by
  decide +kernel
def t160969 : CertTree := (.branch false t188148 [(2,t188149),(8,t188150)])
theorem t160969_ok : checkTreeNode 12 85 13 [1,4,0,12,2,8,11,7,0,6,3] [] [] t160969 = true := by
  dsimp only [t160969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188148_ok,t188149_ok,t188150_ok]
  decide +kernel
def t160968 : CertTree := (.branch false t188145 [(3,t188146),(8,t188147)])
theorem t160968_ok : checkTreeNode 12 85 13 [1,4,12,0,2,8,11,7,0,6,3] [] [] t160968 = true := by
  dsimp only [t160968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188145_ok,t188146_ok,t188147_ok]
  decide +kernel
def t160967 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160967_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,11,7,0,6,3] [12] [] t160967 = true := by
  decide +kernel
def t160966 : CertTree := (.conflictDup 3 6 8 11)
theorem t160966_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,0,7,12,6,3] [] [] t160966 = true := by
  decide +kernel
def t160965 : CertTree := (.advance 3 5 t188144)
theorem t160965_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,12,7,0,6,3] [] [] t160965 = true := by
  dsimp only [t160965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188144_ok]
  decide +kernel
def t160964 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c8),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t160964_ok : checkTreeNode 12 85 13 [1,4,12,11,2,8,0,7,0,6,3] [] [] t160964 = true := by
  decide +kernel
def t160963 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160963_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,0,7,0,6,3] [12] [] t160963 = true := by
  decide +kernel
def t160962 : CertTree := (.branch false t188141 [(3,t188142),(6,t188143)])
theorem t160962_ok : checkTreeNode 12 85 13 [1,4,11,0,2,8,0,7,12,6,3] [] [] t160962 = true := by
  dsimp only [t160962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188141_ok,t188142_ok,t188143_ok]
  decide +kernel
def t160961 : CertTree := (.branch false t188138 [(3,t188139),(8,t188140)])
theorem t160961_ok : checkTreeNode 12 85 13 [1,4,11,0,2,8,12,7,0,6,3] [] [] t160961 = true := by
  dsimp only [t160961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188138_ok,t188139_ok,t188140_ok]
  decide +kernel
def t160960 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c8),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t160960_ok : checkTreeNode 12 85 13 [1,4,11,12,2,8,0,7,0,6,3] [] [] t160960 = true := by
  decide +kernel
def t160959 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160959_ok : checkTreeNode 12 85 13 [1,4,11,0,2,8,0,7,0,6,3] [12] [] t160959 = true := by
  decide +kernel
def t160958 : CertTree := (.branch false t188135 [(2,t188136),(5,t188137)])
theorem t160958_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,12,7,11,6,3] [] [] t160958 = true := by
  dsimp only [t160958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188135_ok,t188136_ok,t188137_ok]
  decide +kernel
def t160957 : CertTree := (.branch false t188132 [(2,t188133),(6,t188134)])
theorem t160957_ok : checkTreeNode 12 85 13 [1,4,0,8,2,12,0,7,11,6,3] [] [] t160957 = true := by
  dsimp only [t160957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188132_ok,t188133_ok,t188134_ok]
  decide +kernel
def t160956 : CertTree := (.conflictDup 2 4 8 11)
theorem t160956_ok : checkTreeNode 12 85 13 [1,4,12,8,2,0,0,7,11,6,3] [] [] t160956 = true := by
  decide +kernel
def t160955 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160955_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,0,7,11,6,3] [12] [] t160955 = true := by
  decide +kernel
def t160954 : CertTree := (.conflictDup 6 8 8 10)
theorem t160954_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,11,7,12,6,3] [] [] t160954 = true := by
  decide +kernel
def t160953 : CertTree := (.branch false t188129 [(2,t188130),(8,t188131)])
theorem t160953_ok : checkTreeNode 12 85 13 [1,4,0,8,2,12,11,7,0,6,3] [] [] t160953 = true := by
  dsimp only [t160953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188129_ok,t188130_ok,t188131_ok]
  decide +kernel
def t160952 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t160952_ok : checkTreeNode 12 85 13 [1,4,12,8,2,0,11,7,0,6,3] [] [] t160952 = true := by
  decide +kernel
def t160951 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160951_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,11,7,0,6,3] [12] [] t160951 = true := by
  decide +kernel
def t160950 : CertTree := (.conflictDup 3 6 8 11)
theorem t160950_ok : checkTreeNode 12 85 13 [1,4,0,8,2,11,0,7,12,6,3] [] [] t160950 = true := by
  decide +kernel
def t160949 : CertTree := (.advance 4 6 t188128)
theorem t160949_ok : checkTreeNode 12 85 13 [1,4,0,8,2,11,12,7,0,6,3] [] [] t160949 = true := by
  dsimp only [t160949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188128_ok]
  decide +kernel
def t160948 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c8),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t160948_ok : checkTreeNode 12 85 13 [1,4,12,8,2,11,0,7,0,6,3] [] [] t160948 = true := by
  decide +kernel
def t160947 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160947_ok : checkTreeNode 12 85 13 [1,4,0,8,2,11,0,7,0,6,3] [12] [] t160947 = true := by
  decide +kernel
def t160946 : CertTree := (.branch false t188125 [(2,t188126),(5,t188127)])
theorem t160946_ok : checkTreeNode 12 85 13 [1,4,0,10,2,0,7,11,8,6,3] [] [] t160946 = true := by
  dsimp only [t160946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188125_ok,t188126_ok,t188127_ok]
  decide +kernel
def t160945 : CertTree := (.advance 4 6 t188124)
theorem t160945_ok : checkTreeNode 12 85 13 [1,4,0,10,2,11,7,0,8,6,3] [] [] t160945 = true := by
  dsimp only [t160945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188124_ok]
  decide +kernel
def t160944 : CertTree := (.conflictDup 5 7 8 11)
theorem t160944_ok : checkTreeNode 12 85 13 [1,4,0,11,2,12,7,8,10,6,3] [] [] t160944 = true := by
  decide +kernel
def t160943 : CertTree := (.conflictDup 1 3 8 10)
theorem t160943_ok : checkTreeNode 12 85 13 [1,4,12,11,2,0,7,8,10,6,3] [] [] t160943 = true := by
  decide +kernel
def t160942 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t160942_ok : checkTreeNode 12 85 13 [1,4,0,11,2,0,7,8,10,6,3] [12] [] t160942 = true := by
  decide +kernel
def t160941 : CertTree := (.advance 3 5 t188123)
theorem t160941_ok : checkTreeNode 12 85 13 [1,4,0,11,2,10,7,8,0,6,3] [] [] t160941 = true := by
  dsimp only [t160941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188123_ok]
  decide +kernel
def t160940 : CertTree := (.branch false t188120 [(2,t188121),(5,t188122)])
theorem t160940_ok : checkTreeNode 12 85 13 [1,4,0,10,2,0,7,8,11,6,3] [] [] t160940 = true := by
  dsimp only [t160940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188120_ok,t188121_ok,t188122_ok]
  decide +kernel
def t160939 : CertTree := (.advance 4 6 t188119)
theorem t160939_ok : checkTreeNode 12 85 13 [1,4,0,10,2,11,7,8,0,6,3] [] [] t160939 = true := by
  dsimp only [t160939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188119_ok]
  decide +kernel
def t160938 : CertTree := (.conflictDup 6 8 8 10)
theorem t160938_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,7,11,12,6,3] [] [] t160938 = true := by
  decide +kernel
def t160937 : CertTree := (.branch false t188116 [(2,t188117),(8,t188118)])
theorem t160937_ok : checkTreeNode 12 85 13 [1,4,0,12,2,8,7,11,0,6,3] [] [] t160937 = true := by
  dsimp only [t160937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188116_ok,t188117_ok,t188118_ok]
  decide +kernel
def t160936 : CertTree := (.conflictDup 0 3 4 7)
theorem t160936_ok : checkTreeNode 12 85 13 [1,4,12,0,2,8,7,11,0,6,3] [] [] t160936 = true := by
  decide +kernel
def t160935 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160935_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,7,11,0,6,3] [12] [] t160935 = true := by
  decide +kernel
def t160934 : CertTree := (.conflictDup 3 6 8 11)
theorem t160934_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,7,0,12,6,3] [] [] t160934 = true := by
  decide +kernel
def t160933 : CertTree := (.advance 3 5 t188115)
theorem t160933_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,7,12,0,6,3] [] [] t160933 = true := by
  dsimp only [t160933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188115_ok]
  decide +kernel
def t160932 : CertTree := (.conflictDup 0 3 4 7)
theorem t160932_ok : checkTreeNode 12 85 13 [1,4,12,11,2,8,7,0,0,6,3] [] [] t160932 = true := by
  decide +kernel
def t160931 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160931_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,7,0,0,6,3] [12] [] t160931 = true := by
  decide +kernel
def t160930 : CertTree := (.branch false t188112 [(2,t188113),(5,t188114)])
theorem t160930_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,7,12,11,6,3] [] [] t160930 = true := by
  dsimp only [t160930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188112_ok,t188113_ok,t188114_ok]
  decide +kernel
def t160929 : CertTree := (.branch false t188109 [(2,t188110),(7,t188111)])
theorem t160929_ok : checkTreeNode 12 85 13 [1,4,0,8,2,12,7,0,11,6,3] [] [] t160929 = true := by
  dsimp only [t160929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188109_ok,t188110_ok,t188111_ok]
  decide +kernel
def t160928 : CertTree := (.conflictDup 2 4 8 11)
theorem t160928_ok : checkTreeNode 12 85 13 [1,4,12,8,2,0,7,0,11,6,3] [] [] t160928 = true := by
  decide +kernel
def t160927 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160927_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,7,0,11,6,3] [12] [] t160927 = true := by
  decide +kernel
def t160926 : CertTree := (.conflictDup 6 8 8 10)
theorem t160926_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,7,11,12,6,3] [] [] t160926 = true := by
  decide +kernel
def t160925 : CertTree := (.branch false t188106 [(2,t188107),(8,t188108)])
theorem t160925_ok : checkTreeNode 12 85 13 [1,4,0,8,2,12,7,11,0,6,3] [] [] t160925 = true := by
  dsimp only [t160925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188106_ok,t188107_ok,t188108_ok]
  decide +kernel
def t160924 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t160924_ok : checkTreeNode 12 85 13 [1,4,12,8,2,0,7,11,0,6,3] [] [] t160924 = true := by
  decide +kernel
def t160923 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160923_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,7,11,0,6,3] [12] [] t160923 = true := by
  decide +kernel
def t160922 : CertTree := (.conflictDup 3 6 8 11)
theorem t160922_ok : checkTreeNode 12 85 13 [1,4,0,8,2,11,7,0,12,6,3] [] [] t160922 = true := by
  decide +kernel
def t160921 : CertTree := (.advance 4 6 t188105)
theorem t160921_ok : checkTreeNode 12 85 13 [1,4,0,8,2,11,7,12,0,6,3] [] [] t160921 = true := by
  dsimp only [t160921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188105_ok]
  decide +kernel
def t160920 : CertTree := (.conflictDup 2 4 4 7)
theorem t160920_ok : checkTreeNode 12 85 13 [1,4,12,8,2,11,7,0,0,6,3] [] [] t160920 = true := by
  decide +kernel
def t160919 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160919_ok : checkTreeNode 12 85 13 [1,4,0,8,2,11,7,0,0,6,3] [12] [] t160919 = true := by
  decide +kernel
def t160918 : CertTree := (.advance 0 3 t188104)
theorem t160918_ok : checkTreeNode 12 85 13 [1,4,8,0,2,0,7,11,10,6,3] [] [] t160918 = true := by
  dsimp only [t160918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188104_ok]
  decide +kernel
def t122704 : CertTree := (.conflictDup 5 7 7 10)
theorem t122704_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,11,7,8,6,3] [] [] t122704 = true := by
  decide +kernel
def t122703 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t122703_ok : checkTreeNode 12 85 12 [1,4,0,11,2,10,0,7,8,6,3] [] [] t122703 = true := by
  decide +kernel
def t122702 : CertTree := (.conflictDup 1 3 7 9)
theorem t122702_ok : checkTreeNode 12 85 12 [1,4,11,0,2,10,0,7,8,6,3] [] [] t122702 = true := by
  decide +kernel
def t122701 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122701_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,0,7,8,6,3] [11] [] t122701 = true := by
  decide +kernel
def t122700 : CertTree := (.advance 3 5 t160981)
theorem t122700_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,11,7,8,6,3] [] [] t122700 = true := by
  dsimp only [t122700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160981_ok]
  decide +kernel
def t122699 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t122699_ok : checkTreeNode 12 85 12 [1,4,0,10,2,11,0,7,8,6,3] [] [] t122699 = true := by
  decide +kernel
def t122698 : CertTree := (.conflictDup 2 4 7 10)
theorem t122698_ok : checkTreeNode 12 85 12 [1,4,11,10,2,0,0,7,8,6,3] [] [] t122698 = true := by
  decide +kernel
def t122697 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122697_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,0,7,8,6,3] [11] [] t122697 = true := by
  decide +kernel
def t122696 : CertTree := (.conflictDup 5 7 8 11)
theorem t122696_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,8,7,10,6,3] [] [] t122696 = true := by
  decide +kernel
def t122695 : CertTree := (.branch false t160978 [(2,t160979),(5,t160980)])
theorem t122695_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,8,7,10,6,3] [] [] t122695 = true := by
  dsimp only [t122695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160978_ok,t160979_ok,t160980_ok]
  decide +kernel
def t122694 : CertTree := (.conflictDup 0 3 8 10)
theorem t122694_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,8,7,10,6,3] [] [] t122694 = true := by
  decide +kernel
def t122693 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122693_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,8,7,10,6,3] [11] [] t122693 = true := by
  decide +kernel
def t122692 : CertTree := (.conflictDup 4 7 8 11)
theorem t122692_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,8,7,11,6,3] [] [] t122692 = true := by
  decide +kernel
def t122691 : CertTree := (.advance 4 6 t160977)
theorem t122691_ok : checkTreeNode 12 85 12 [1,4,0,11,2,10,8,7,0,6,3] [] [] t122691 = true := by
  dsimp only [t122691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160977_ok]
  decide +kernel
def t122690 : CertTree := (.conflictDup 1 3 6 8)
theorem t122690_ok : checkTreeNode 12 85 12 [1,4,11,0,2,10,8,7,0,6,3] [] [] t122690 = true := by
  decide +kernel
def t122689 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122689_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,8,7,0,6,3] [11] [] t122689 = true := by
  decide +kernel
def t122688 : CertTree := (.advance 3 5 t160976)
theorem t122688_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,8,7,11,6,3] [] [] t122688 = true := by
  dsimp only [t122688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160976_ok]
  decide +kernel
def t122687 : CertTree := (.advance 3 5 t160975)
theorem t122687_ok : checkTreeNode 12 85 12 [1,4,0,10,2,11,8,7,0,6,3] [] [] t122687 = true := by
  dsimp only [t122687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160975_ok]
  decide +kernel
def t122686 : CertTree := (.conflictDup 1 3 6 8)
theorem t122686_ok : checkTreeNode 12 85 12 [1,4,11,10,2,0,8,7,0,6,3] [] [] t122686 = true := by
  decide +kernel
def t122685 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t122685_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,8,7,0,6,3] [11] [] t122685 = true := by
  decide +kernel
def t122684 : CertTree := (.branch false t160971 [(2,t160972),(3,t160973),(6,t160974)])
theorem t122684_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,0,7,11,6,3] [] [] t122684 = true := by
  dsimp only [t122684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160971_ok,t160972_ok,t160973_ok,t160974_ok]
  decide +kernel
def t122683 : CertTree := (.branch false t160967 [(2,t160968),(3,t160969),(8,t160970)])
theorem t122683_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,11,7,0,6,3] [] [] t122683 = true := by
  dsimp only [t122683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160967_ok,t160968_ok,t160969_ok,t160970_ok]
  decide +kernel
def t122682 : CertTree := (.branch false t160963 [(2,t160964),(6,t160965),(8,t160966)])
theorem t122682_ok : checkTreeNode 12 85 12 [1,4,0,11,2,8,0,7,0,6,3] [] [] t122682 = true := by
  dsimp only [t122682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160963_ok,t160964_ok,t160965_ok,t160966_ok]
  decide +kernel
def t122681 : CertTree := (.branch false t160959 [(3,t160960),(6,t160961),(8,t160962)])
theorem t122681_ok : checkTreeNode 12 85 12 [1,4,11,0,2,8,0,7,0,6,3] [] [] t122681 = true := by
  dsimp only [t122681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160959_ok,t160960_ok,t160961_ok,t160962_ok]
  decide +kernel
def t122680 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122680_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,0,7,0,6,3] [11] [] t122680 = true := by
  decide +kernel
def t122679 : CertTree := (.branch false t160955 [(2,t160956),(5,t160957),(6,t160958)])
theorem t122679_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,0,7,11,6,3] [] [] t122679 = true := by
  dsimp only [t122679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160955_ok,t160956_ok,t160957_ok,t160958_ok]
  decide +kernel
def t122678 : CertTree := (.branch false t160951 [(2,t160952),(5,t160953),(8,t160954)])
theorem t122678_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,11,7,0,6,3] [] [] t122678 = true := by
  dsimp only [t122678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160951_ok,t160952_ok,t160953_ok,t160954_ok]
  decide +kernel
def t122677 : CertTree := (.branch false t160947 [(2,t160948),(6,t160949),(8,t160950)])
theorem t122677_ok : checkTreeNode 12 85 12 [1,4,0,8,2,11,0,7,0,6,3] [] [] t122677 = true := by
  dsimp only [t122677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160947_ok,t160948_ok,t160949_ok,t160950_ok]
  decide +kernel
def t122676 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t122676_ok : checkTreeNode 12 85 12 [1,4,11,8,2,0,0,7,0,6,3] [] [] t122676 = true := by
  decide +kernel
def t122675 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122675_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,0,7,0,6,3] [11] [] t122675 = true := by
  decide +kernel
def t122674 : CertTree := (.conflictDup 6 8 8 10)
theorem t122674_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,10,7,11,6,3] [] [] t122674 = true := by
  decide +kernel
def t122673 : CertTree := (.conflictDup 0 3 4 6)
theorem t122673_ok : checkTreeNode 12 85 12 [1,4,8,0,2,11,10,7,0,6,3] [] [] t122673 = true := by
  decide +kernel
def t122672 : CertTree := (.conflictDup 0 3 3 5)
theorem t122672_ok : checkTreeNode 12 85 12 [1,4,8,11,2,0,10,7,0,6,3] [] [] t122672 = true := by
  decide +kernel
def t122671 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122671_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,10,7,0,6,3] [11] [] t122671 = true := by
  decide +kernel
def t122670 : CertTree := (.advance 3 5 t160946)
theorem t122670_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,7,11,8,6,3] [] [] t122670 = true := by
  dsimp only [t122670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160946_ok]
  decide +kernel
def t122669 : CertTree := (.advance 3 5 t160945)
theorem t122669_ok : checkTreeNode 12 85 12 [1,4,0,10,2,11,7,0,8,6,3] [] [] t122669 = true := by
  dsimp only [t122669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160945_ok]
  decide +kernel
def t122668 : CertTree := (.dual 10000 [(1333,p 0x2e4a0e3c73143188),(667,p 0x26420e3c73143188)] [])
theorem t122668_ok : checkTreeNode 12 85 12 [1,4,11,10,2,0,7,0,8,6,3] [] [] t122668 = true := by
  decide +kernel
def t122667 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122667_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,7,0,8,6,3] [11] [] t122667 = true := by
  decide +kernel
def t122666 : CertTree := (.conflictDup 5 7 7 9)
theorem t122666_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,7,8,10,6,3] [] [] t122666 = true := by
  decide +kernel
def t122665 : CertTree := (.branch false t160942 [(2,t160943),(5,t160944)])
theorem t122665_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,7,8,10,6,3] [] [] t122665 = true := by
  dsimp only [t122665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160942_ok,t160943_ok,t160944_ok]
  decide +kernel
def t122664 : CertTree := (.conflictDup 0 3 8 10)
theorem t122664_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,7,8,10,6,3] [] [] t122664 = true := by
  decide +kernel
def t122663 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122663_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,7,8,10,6,3] [11] [] t122663 = true := by
  decide +kernel
def t122662 : CertTree := (.conflictDup 5 7 8 10)
theorem t122662_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,7,8,11,6,3] [] [] t122662 = true := by
  decide +kernel
def t122661 : CertTree := (.advance 4 6 t160941)
theorem t122661_ok : checkTreeNode 12 85 12 [1,4,0,11,2,10,7,8,0,6,3] [] [] t122661 = true := by
  dsimp only [t122661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160941_ok]
  decide +kernel
def t122660 : CertTree := (.conflictDup 1 3 6 8)
theorem t122660_ok : checkTreeNode 12 85 12 [1,4,11,0,2,10,7,8,0,6,3] [] [] t122660 = true := by
  decide +kernel
def t122659 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122659_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,7,8,0,6,3] [11] [] t122659 = true := by
  decide +kernel
def t122658 : CertTree := (.advance 3 5 t160940)
theorem t122658_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,7,8,11,6,3] [] [] t122658 = true := by
  dsimp only [t122658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160940_ok]
  decide +kernel
def t122657 : CertTree := (.advance 3 5 t160939)
theorem t122657_ok : checkTreeNode 12 85 12 [1,4,0,10,2,11,7,8,0,6,3] [] [] t122657 = true := by
  dsimp only [t122657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160939_ok]
  decide +kernel
def t122656 : CertTree := (.conflictDup 1 3 6 8)
theorem t122656_ok : checkTreeNode 12 85 12 [1,4,11,10,2,0,7,8,0,6,3] [] [] t122656 = true := by
  decide +kernel
def t122655 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t122655_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,7,8,0,6,3] [11] [] t122655 = true := by
  decide +kernel
def t122654 : CertTree := (.conflictDup 4 7 8 10)
theorem t122654_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,7,0,11,6,3] [] [] t122654 = true := by
  decide +kernel
def t122653 : CertTree := (.branch false t160935 [(2,t160936),(3,t160937),(8,t160938)])
theorem t122653_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,7,11,0,6,3] [] [] t122653 = true := by
  dsimp only [t122653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160935_ok,t160936_ok,t160937_ok,t160938_ok]
  decide +kernel
def t122652 : CertTree := (.branch false t160931 [(2,t160932),(7,t160933),(8,t160934)])
theorem t122652_ok : checkTreeNode 12 85 12 [1,4,0,11,2,8,7,0,0,6,3] [] [] t122652 = true := by
  dsimp only [t122652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160931_ok,t160932_ok,t160933_ok,t160934_ok]
  decide +kernel
def t122651 : CertTree := (.conflictDup 1 3 5 7)
theorem t122651_ok : checkTreeNode 12 85 12 [1,4,11,0,2,8,7,0,0,6,3] [] [] t122651 = true := by
  decide +kernel
def t122650 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t122650_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,7,0,0,6,3] [11] [] t122650 = true := by
  decide +kernel
def t122649 : CertTree := (.branch false t160927 [(2,t160928),(5,t160929),(7,t160930)])
theorem t122649_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,7,0,11,6,3] [] [] t122649 = true := by
  dsimp only [t122649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160927_ok,t160928_ok,t160929_ok,t160930_ok]
  decide +kernel
def t122648 : CertTree := (.branch false t160923 [(2,t160924),(5,t160925),(8,t160926)])
theorem t122648_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,7,11,0,6,3] [] [] t122648 = true := by
  dsimp only [t122648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160923_ok,t160924_ok,t160925_ok,t160926_ok]
  decide +kernel
def t122647 : CertTree := (.branch false t160919 [(2,t160920),(7,t160921),(8,t160922)])
theorem t122647_ok : checkTreeNode 12 85 12 [1,4,0,8,2,11,7,0,0,6,3] [] [] t122647 = true := by
  dsimp only [t122647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160919_ok,t160920_ok,t160921_ok,t160922_ok]
  decide +kernel
def t122646 : CertTree := (.dual 33 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143988),(2,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t122646_ok : checkTreeNode 12 85 12 [1,4,11,8,2,0,7,0,0,6,3] [] [] t122646 = true := by
  decide +kernel
def t122645 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122645_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,7,0,0,6,3] [11] [] t122645 = true := by
  decide +kernel
def t122644 : CertTree := (.advance 1 3 t160918)
theorem t122644_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,7,11,10,6,3] [] [] t122644 = true := by
  dsimp only [t122644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160918_ok]
  decide +kernel
def t122643 : CertTree := (.conflictDup 0 3 4 6)
theorem t122643_ok : checkTreeNode 12 85 12 [1,4,8,0,2,11,7,0,10,6,3] [] [] t122643 = true := by
  decide +kernel
def t122642 : CertTree := (.conflictDup 2 4 8 11)
theorem t122642_ok : checkTreeNode 12 85 12 [1,4,8,11,2,0,7,0,10,6,3] [] [] t122642 = true := by
  decide +kernel
def t122641 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122641_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,7,0,10,6,3] [11] [] t122641 = true := by
  decide +kernel
def t122640 : CertTree := (.conflictDup 6 8 8 10)
theorem t122640_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,7,10,11,6,3] [] [] t122640 = true := by
  decide +kernel
def t122639 : CertTree := (.conflictDup 0 3 4 6)
theorem t122639_ok : checkTreeNode 12 85 12 [1,4,8,0,2,11,7,10,0,6,3] [] [] t122639 = true := by
  decide +kernel
def t122638 : CertTree := (.conflictDup 0 3 3 5)
theorem t122638_ok : checkTreeNode 12 85 12 [1,4,8,11,2,0,7,10,0,6,3] [] [] t122638 = true := by
  decide +kernel
def t122637 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122637_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,7,10,0,6,3] [11] [] t122637 = true := by
  decide +kernel
def t85688 : CertTree := (.conflictDup 6 8 8 11)
theorem t85688_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,10,7,8,6,3] [] [] t85688 = true := by
  decide +kernel
def t85687 : CertTree := (.branch false t122701 [(2,t122702),(3,t122703),(6,t122704)])
theorem t85687_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,0,7,8,6,3] [] [] t85687 = true := by
  dsimp only [t85687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122701_ok,t122702_ok,t122703_ok,t122704_ok]
  decide +kernel
def t85686 : CertTree := (.branch false t122697 [(2,t122698),(5,t122699),(6,t122700)])
theorem t85686_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,0,7,8,6,3] [] [] t85686 = true := by
  dsimp only [t85686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122697_ok,t122698_ok,t122699_ok,t122700_ok]
  decide +kernel
def t85685 : CertTree := (.conflictDup 1 3 8 10)
theorem t85685_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,0,7,8,6,3] [] [] t85685 = true := by
  decide +kernel
def t85684 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t85684_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,0,7,8,6,3] [10] [] t85684 = true := by
  decide +kernel
def t85683 : CertTree := (.branch false t122693 [(2,t122694),(3,t122695),(5,t122696)])
theorem t85683_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,7,10,6,3] [] [] t85683 = true := by
  dsimp only [t85683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122693_ok,t122694_ok,t122695_ok,t122696_ok]
  decide +kernel
def t85682 : CertTree := (.branch false t122689 [(2,t122690),(3,t122691),(8,t122692)])
theorem t85682_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,8,7,0,6,3] [] [] t85682 = true := by
  dsimp only [t85682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122689_ok,t122690_ok,t122691_ok,t122692_ok]
  decide +kernel
def t85681 : CertTree := (.branch false t122685 [(2,t122686),(5,t122687),(8,t122688)])
theorem t85681_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,8,7,0,6,3] [] [] t85681 = true := by
  dsimp only [t85681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122685_ok,t122686_ok,t122687_ok,t122688_ok]
  decide +kernel
def t85680 : CertTree := (.conflictDup 0 3 6 8)
theorem t85680_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,8,7,0,6,3] [] [] t85680 = true := by
  decide +kernel
def t85679 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85679_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,7,0,6,3] [10] [] t85679 = true := by
  decide +kernel
def t85678 : CertTree := (.branch false t122680 [(2,t122681),(3,t122682),(6,t122683),(8,t122684)])
theorem t85678_ok : checkTreeNode 12 85 11 [1,4,0,0,2,8,0,7,0,6,3] [] [] t85678 = true := by
  dsimp only [t85678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122680_ok,t122681_ok,t122682_ok,t122683_ok,t122684_ok]
  decide +kernel
def t85677 : CertTree := (.branch false t122675 [(2,t122676),(5,t122677),(6,t122678),(8,t122679)])
theorem t85677_ok : checkTreeNode 12 85 11 [1,4,0,8,2,0,0,7,0,6,3] [] [] t85677 = true := by
  dsimp only [t85677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122675_ok,t122676_ok,t122677_ok,t122678_ok,t122679_ok]
  decide +kernel
def t85676 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t85676_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,0,7,10,6,3] [] [] t85676 = true := by
  decide +kernel
def t85675 : CertTree := (.branch false t122671 [(3,t122672),(5,t122673),(8,t122674)])
theorem t85675_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,10,7,0,6,3] [] [] t85675 = true := by
  dsimp only [t85675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122671_ok,t122672_ok,t122673_ok,t122674_ok]
  decide +kernel
def t85674 : CertTree := (.conflictDup 1 3 4 6)
theorem t85674_ok : checkTreeNode 12 85 11 [1,4,8,0,2,10,0,7,0,6,3] [] [] t85674 = true := by
  decide +kernel
def t85673 : CertTree := (.conflictDup 1 3 3 5)
theorem t85673_ok : checkTreeNode 12 85 11 [1,4,8,10,2,0,0,7,0,6,3] [] [] t85673 = true := by
  decide +kernel
def t85672 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85672_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,0,7,0,6,3] [10] [] t85672 = true := by
  decide +kernel
def t85671 : CertTree := (.conflictDup 6 8 8 11)
theorem t85671_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,10,8,6,3] [] [] t85671 = true := by
  decide +kernel
def t85670 : CertTree := (.conflictDup 5 7 8 11)
theorem t85670_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,7,0,8,6,3] [] [] t85670 = true := by
  decide +kernel
def t85669 : CertTree := (.branch false t122667 [(2,t122668),(5,t122669),(7,t122670)])
theorem t85669_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,7,0,8,6,3] [] [] t85669 = true := by
  dsimp only [t85669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122667_ok,t122668_ok,t122669_ok,t122670_ok]
  decide +kernel
def t85668 : CertTree := (.conflictDup 1 3 8 10)
theorem t85668_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,7,0,8,6,3] [] [] t85668 = true := by
  decide +kernel
def t85667 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85667_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,0,8,6,3] [10] [] t85667 = true := by
  decide +kernel
def t85666 : CertTree := (.branch false t122663 [(2,t122664),(3,t122665),(5,t122666)])
theorem t85666_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,8,10,6,3] [] [] t85666 = true := by
  dsimp only [t85666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122663_ok,t122664_ok,t122665_ok,t122666_ok]
  decide +kernel
def t85665 : CertTree := (.branch false t122659 [(2,t122660),(3,t122661),(8,t122662)])
theorem t85665_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,7,8,0,6,3] [] [] t85665 = true := by
  dsimp only [t85665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122659_ok,t122660_ok,t122661_ok,t122662_ok]
  decide +kernel
def t85664 : CertTree := (.branch false t122655 [(2,t122656),(5,t122657),(8,t122658)])
theorem t85664_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,7,8,0,6,3] [] [] t85664 = true := by
  dsimp only [t85664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122655_ok,t122656_ok,t122657_ok,t122658_ok]
  decide +kernel
def t85663 : CertTree := (.conflictDup 0 3 6 8)
theorem t85663_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,7,8,0,6,3] [] [] t85663 = true := by
  decide +kernel
def t85662 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85662_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,8,0,6,3] [10] [] t85662 = true := by
  decide +kernel
def t85661 : CertTree := (.branch false t122650 [(2,t122651),(3,t122652),(7,t122653),(8,t122654)])
theorem t85661_ok : checkTreeNode 12 85 11 [1,4,0,0,2,8,7,0,0,6,3] [] [] t85661 = true := by
  dsimp only [t85661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122650_ok,t122651_ok,t122652_ok,t122653_ok,t122654_ok]
  decide +kernel
def t85660 : CertTree := (.branch false t122645 [(2,t122646),(5,t122647),(7,t122648),(8,t122649)])
theorem t85660_ok : checkTreeNode 12 85 11 [1,4,0,8,2,0,7,0,0,6,3] [] [] t85660 = true := by
  dsimp only [t85660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122645_ok,t122646_ok,t122647_ok,t122648_ok,t122649_ok]
  decide +kernel
def t85659 : CertTree := (.branch false t122641 [(3,t122642),(5,t122643),(7,t122644)])
theorem t85659_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,7,0,10,6,3] [] [] t85659 = true := by
  dsimp only [t85659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122641_ok,t122642_ok,t122643_ok,t122644_ok]
  decide +kernel
def t85658 : CertTree := (.branch false t122637 [(3,t122638),(5,t122639),(8,t122640)])
theorem t85658_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,7,10,0,6,3] [] [] t85658 = true := by
  dsimp only [t85658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122637_ok,t122638_ok,t122639_ok,t122640_ok]
  decide +kernel
def t85657 : CertTree := (.conflictDup 1 3 4 6)
theorem t85657_ok : checkTreeNode 12 85 11 [1,4,8,0,2,10,7,0,0,6,3] [] [] t85657 = true := by
  decide +kernel
def t85656 : CertTree := (.conflictDup 1 3 3 5)
theorem t85656_ok : checkTreeNode 12 85 11 [1,4,8,10,2,0,7,0,0,6,3] [] [] t85656 = true := by
  decide +kernel
def t85655 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85655_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,7,0,0,6,3] [10] [] t85655 = true := by
  decide +kernel
def t49753 : CertTree := (.branch false t85684 [(2,t85685),(3,t85686),(5,t85687),(6,t85688)])
theorem t49753_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,0,7,8,6,3] [] [] t49753 = true := by
  dsimp only [t49753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85684_ok,t85685_ok,t85686_ok,t85687_ok,t85688_ok]
  decide +kernel
def t49752 : CertTree := (.branch false t85679 [(2,t85680),(3,t85681),(5,t85682),(8,t85683)])
theorem t49752_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,8,7,0,6,3] [] [] t49752 = true := by
  dsimp only [t49752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85679_ok,t85680_ok,t85681_ok,t85682_ok,t85683_ok]
  decide +kernel
def t49751 : CertTree := (.advance 4 6 t85678)
theorem t49751_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,0,7,0,6,3] [] [] t49751 = true := by
  dsimp only [t49751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85678_ok]
  decide +kernel
def t49750 : CertTree := (.advance 3 5 t85677)
theorem t49750_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,0,7,0,6,3] [] [] t49750 = true := by
  dsimp only [t49750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85677_ok]
  decide +kernel
def t49749 : CertTree := (.branch false t85672 [(3,t85673),(5,t85674),(6,t85675),(8,t85676)])
theorem t49749_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,0,7,0,6,3] [] [] t49749 = true := by
  dsimp only [t49749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85672_ok,t85673_ok,t85674_ok,t85675_ok,t85676_ok]
  decide +kernel
def t49748 : CertTree := (.branch false t85667 [(2,t85668),(3,t85669),(5,t85670),(7,t85671)])
theorem t49748_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,7,0,8,6,3] [] [] t49748 = true := by
  dsimp only [t49748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85667_ok,t85668_ok,t85669_ok,t85670_ok,t85671_ok]
  decide +kernel
def t49747 : CertTree := (.branch false t85662 [(2,t85663),(3,t85664),(5,t85665),(8,t85666)])
theorem t49747_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,7,8,0,6,3] [] [] t49747 = true := by
  dsimp only [t49747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85662_ok,t85663_ok,t85664_ok,t85665_ok,t85666_ok]
  decide +kernel
def t49746 : CertTree := (.advance 4 6 t85661)
theorem t49746_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,7,0,0,6,3] [] [] t49746 = true := by
  dsimp only [t49746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85661_ok]
  decide +kernel
def t49745 : CertTree := (.advance 3 5 t85660)
theorem t49745_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,7,0,0,6,3] [] [] t49745 = true := by
  dsimp only [t49745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85660_ok]
  decide +kernel
def t49744 : CertTree := (.branch false t85655 [(3,t85656),(5,t85657),(7,t85658),(8,t85659)])
theorem t49744_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,7,0,0,6,3] [] [] t49744 = true := by
  dsimp only [t49744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85655_ok,t85656_ok,t85657_ok,t85658_ok,t85659_ok]
  decide +kernel
def t25739 : CertTree := (.advance 9 11 t49753)
theorem t25739_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,7,8,6,3] [] [] t25739 = true := by
  dsimp only [t25739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49753_ok]
  decide +kernel
def t25738 : CertTree := (.advance 9 11 t49752)
theorem t25738_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,8,7,0,6,3] [] [] t25738 = true := by
  dsimp only [t25738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49752_ok]
  decide +kernel
def t25737 : CertTree := (.advance 9 11 t49751)
theorem t25737_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,0,7,0,6,3] [] [] t25737 = true := by
  dsimp only [t25737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49751_ok]
  decide +kernel
def t25736 : CertTree := (.advance 9 11 t49750)
theorem t25736_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,0,7,0,6,3] [] [] t25736 = true := by
  dsimp only [t25736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49750_ok]
  decide +kernel
def t25735 : CertTree := (.advance 9 11 t49749)
theorem t25735_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,0,7,0,6,3] [] [] t25735 = true := by
  dsimp only [t25735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49749_ok]
  decide +kernel
def t25734 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25734_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,7,0,6,3] [8] [] t25734 = true := by
  decide +kernel
def t25733 : CertTree := (.advance 9 11 t49748)
theorem t25733_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,0,8,6,3] [] [] t25733 = true := by
  dsimp only [t25733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49748_ok]
  decide +kernel
def t25732 : CertTree := (.advance 9 11 t49747)
theorem t25732_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,8,0,6,3] [] [] t25732 = true := by
  dsimp only [t25732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49747_ok]
  decide +kernel
def t25731 : CertTree := (.advance 9 11 t49746)
theorem t25731_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,7,0,0,6,3] [] [] t25731 = true := by
  dsimp only [t25731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49746_ok]
  decide +kernel
def t25730 : CertTree := (.advance 9 11 t49745)
theorem t25730_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,7,0,0,6,3] [] [] t25730 = true := by
  dsimp only [t25730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49745_ok]
  decide +kernel
def t25729 : CertTree := (.advance 9 11 t49744)
theorem t25729_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,7,0,0,6,3] [] [] t25729 = true := by
  dsimp only [t25729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49744_ok]
  decide +kernel
def t25728 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25728_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,0,0,6,3] [8] [] t25728 = true := by
  decide +kernel
def t12628 : CertTree := (.branch false t25734 [(2,t25735),(3,t25736),(5,t25737),(6,t25738),(8,t25739)])
theorem t12628_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,7,0,6,3] [] [] t12628 = true := by
  dsimp only [t12628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25734_ok,t25735_ok,t25736_ok,t25737_ok,t25738_ok,t25739_ok]
  decide +kernel
def t12627 : CertTree := (.branch false t25728 [(2,t25729),(3,t25730),(5,t25731),(7,t25732),(8,t25733)])
theorem t12627_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,7,0,0,6,3] [] [] t12627 = true := by
  dsimp only [t12627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25728_ok,t25729_ok,t25730_ok,t25731_ok,t25732_ok,t25733_ok]
  decide +kernel
end Pure12L85
