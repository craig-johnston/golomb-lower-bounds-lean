import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207073 : CertTree := (.conflictDup 2 4 8 11)
theorem t207073_ok : checkTreeNode 12 85 15 [2,1,14,5,8,12,11,7,9,6,4] [] [] t207073 = true := by
  decide +kernel
def t207072 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207072_ok : checkTreeNode 12 85 15 [2,1,0,5,8,12,11,7,9,6,4] [14] [] t207072 = true := by
  decide +kernel
def t198737 : CertTree := (.branch false t207072 [(2,t207073)])
theorem t198737_ok : checkTreeNode 12 85 14 [2,1,0,5,8,12,11,7,9,6,4] [] [] t198737 = true := by
  dsimp only [t198737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207072_ok,t207073_ok]
  decide +kernel
def t198736 : CertTree := (.conflictDup 4 6 6 8)
theorem t198736_ok : checkTreeNode 12 85 14 [2,1,0,5,7,13,11,9,8,6,4] [] [] t198736 = true := by
  decide +kernel
def t198735 : CertTree := (.conflictDup 2 4 8 11)
theorem t198735_ok : checkTreeNode 12 85 14 [2,1,13,5,7,0,11,9,8,6,4] [] [] t198735 = true := by
  decide +kernel
def t198734 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198734_ok : checkTreeNode 12 85 14 [2,1,0,5,7,0,11,9,8,6,4] [13] [] t198734 = true := by
  decide +kernel
def t198733 : CertTree := (.conflictDup 4 7 7 11)
theorem t198733_ok : checkTreeNode 12 85 14 [2,1,0,5,7,13,9,11,8,6,4] [] [] t198733 = true := by
  decide +kernel
def t198732 : CertTree := (.conflictDup 2 4 8 11)
theorem t198732_ok : checkTreeNode 12 85 14 [2,1,13,5,7,0,9,11,8,6,4] [] [] t198732 = true := by
  decide +kernel
def t198731 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198731_ok : checkTreeNode 12 85 14 [2,1,0,5,7,0,9,11,8,6,4] [13] [] t198731 = true := by
  decide +kernel
def t198730 : CertTree := (.conflictDup 4 7 7 11)
theorem t198730_ok : checkTreeNode 12 85 14 [2,1,0,5,7,9,13,11,8,6,4] [] [] t198730 = true := by
  decide +kernel
def t198729 : CertTree := (.conflictDup 2 4 8 11)
theorem t198729_ok : checkTreeNode 12 85 14 [2,1,13,5,7,9,0,11,8,6,4] [] [] t198729 = true := by
  decide +kernel
def t198728 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198728_ok : checkTreeNode 12 85 14 [2,1,0,5,7,9,0,11,8,6,4] [13] [] t198728 = true := by
  decide +kernel
def t198727 : CertTree := (.conflictDup 4 7 7 10)
theorem t198727_ok : checkTreeNode 12 85 14 [2,1,0,5,7,9,11,13,8,6,4] [] [] t198727 = true := by
  decide +kernel
def t198726 : CertTree := (.conflictDup 2 4 8 11)
theorem t198726_ok : checkTreeNode 12 85 14 [2,1,13,5,7,9,11,0,8,6,4] [] [] t198726 = true := by
  decide +kernel
def t198725 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198725_ok : checkTreeNode 12 85 14 [2,1,0,5,7,9,11,0,8,6,4] [13] [] t198725 = true := by
  decide +kernel
def t198724 : CertTree := (.conflictDup 3 6 8 11)
theorem t198724_ok : checkTreeNode 12 85 14 [2,1,0,5,7,11,9,8,13,6,4] [] [] t198724 = true := by
  decide +kernel
def t198723 : CertTree := (.conflictDup 0 5 5 8)
theorem t198723_ok : checkTreeNode 12 85 14 [2,1,13,5,7,11,9,8,0,6,4] [] [] t198723 = true := by
  decide +kernel
def t198722 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198722_ok : checkTreeNode 12 85 14 [2,1,0,5,7,11,9,8,0,6,4] [13] [] t198722 = true := by
  decide +kernel
def t198721 : CertTree := (.conflictDup 6 8 8 10)
theorem t198721_ok : checkTreeNode 12 85 14 [2,1,0,5,7,9,11,8,13,6,4] [] [] t198721 = true := by
  decide +kernel
def t198720 : CertTree := (.conflictDup 1 4 6 8)
theorem t198720_ok : checkTreeNode 12 85 14 [2,1,13,5,7,9,11,8,0,6,4] [] [] t198720 = true := by
  decide +kernel
def t198719 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198719_ok : checkTreeNode 12 85 14 [2,1,0,5,7,9,11,8,0,6,4] [13] [] t198719 = true := by
  decide +kernel
def t198718 : CertTree := (.conflictDup 3 6 8 11)
theorem t198718_ok : checkTreeNode 12 85 14 [2,1,0,5,7,11,8,9,13,6,4] [] [] t198718 = true := by
  decide +kernel
def t198717 : CertTree := (.conflictDup 0 5 5 8)
theorem t198717_ok : checkTreeNode 12 85 14 [2,1,13,5,7,11,8,9,0,6,4] [] [] t198717 = true := by
  decide +kernel
def t198716 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198716_ok : checkTreeNode 12 85 14 [2,1,0,5,7,11,8,9,0,6,4] [13] [] t198716 = true := by
  decide +kernel
def t198715 : CertTree := (.conflictDup 6 8 8 10)
theorem t198715_ok : checkTreeNode 12 85 14 [2,1,0,5,7,9,8,11,13,6,4] [] [] t198715 = true := by
  decide +kernel
def t198714 : CertTree := (.conflictDup 1 4 6 8)
theorem t198714_ok : checkTreeNode 12 85 14 [2,1,13,5,7,9,8,11,0,6,4] [] [] t198714 = true := by
  decide +kernel
def t198713 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198713_ok : checkTreeNode 12 85 14 [2,1,0,5,7,9,8,11,0,6,4] [13] [] t198713 = true := by
  decide +kernel
def t180206 : CertTree := (.conflictDup 3 6 7 10)
theorem t180206_ok : checkTreeNode 12 85 13 [2,1,0,5,11,9,8,7,12,6,4] [] [] t180206 = true := by
  decide +kernel
def t180205 : CertTree := (.conflictDup 0 3 6 8)
theorem t180205_ok : checkTreeNode 12 85 13 [2,1,12,5,11,9,8,7,0,6,4] [] [] t180205 = true := by
  decide +kernel
def t180204 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180204_ok : checkTreeNode 12 85 13 [2,1,0,5,11,9,8,7,0,6,4] [12] [] t180204 = true := by
  decide +kernel
def t180203 : CertTree := (.conflictDup 4 6 8 11)
theorem t180203_ok : checkTreeNode 12 85 13 [2,1,0,5,9,12,8,7,11,6,4] [] [] t180203 = true := by
  decide +kernel
def t180202 : CertTree := (.conflictDup 2 4 8 10)
theorem t180202_ok : checkTreeNode 12 85 13 [2,1,12,5,9,0,8,7,11,6,4] [] [] t180202 = true := by
  decide +kernel
def t180201 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180201_ok : checkTreeNode 12 85 13 [2,1,0,5,9,0,8,7,11,6,4] [12] [] t180201 = true := by
  decide +kernel
def t180200 : CertTree := (.conflictDup 3 6 7 10)
theorem t180200_ok : checkTreeNode 12 85 13 [2,1,0,5,9,11,8,7,12,6,4] [] [] t180200 = true := by
  decide +kernel
def t180199 : CertTree := (.conflictDup 0 3 6 8)
theorem t180199_ok : checkTreeNode 12 85 13 [2,1,12,5,9,11,8,7,0,6,4] [] [] t180199 = true := by
  decide +kernel
def t180198 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180198_ok : checkTreeNode 12 85 13 [2,1,0,5,9,11,8,7,0,6,4] [12] [] t180198 = true := by
  decide +kernel
def t180197 : CertTree := (.conflictDup 3 6 8 11)
theorem t180197_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,11,7,12,6,4] [] [] t180197 = true := by
  decide +kernel
def t180196 : CertTree := (.conflictDup 1 4 6 8)
theorem t180196_ok : checkTreeNode 12 85 13 [2,1,12,5,9,8,11,7,0,6,4] [] [] t180196 = true := by
  decide +kernel
def t180195 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180195_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,11,7,0,6,4] [12] [] t180195 = true := by
  decide +kernel
def t180194 : CertTree := (.advance 3 5 t198737)
theorem t180194_ok : checkTreeNode 12 85 13 [2,1,0,5,8,12,11,7,9,6,4] [] [] t180194 = true := by
  dsimp only [t180194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198737_ok]
  decide +kernel
def t180193 : CertTree := (.conflictDup 0 3 8 10)
theorem t180193_ok : checkTreeNode 12 85 13 [2,1,12,5,8,0,11,7,9,6,4] [] [] t180193 = true := by
  decide +kernel
def t180192 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180192_ok : checkTreeNode 12 85 13 [2,1,0,5,8,0,11,7,9,6,4] [12] [] t180192 = true := by
  decide +kernel
def t180191 : CertTree := (.conflictDup 5 7 8 11)
theorem t180191_ok : checkTreeNode 12 85 13 [2,1,0,5,8,12,9,7,11,6,4] [] [] t180191 = true := by
  decide +kernel
def t180190 : CertTree := (.conflictDup 2 4 8 10)
theorem t180190_ok : checkTreeNode 12 85 13 [2,1,12,5,8,0,9,7,11,6,4] [] [] t180190 = true := by
  decide +kernel
def t180189 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180189_ok : checkTreeNode 12 85 13 [2,1,0,5,8,0,9,7,11,6,4] [12] [] t180189 = true := by
  decide +kernel
def t180188 : CertTree := (.conflictDup 4 6 7 9)
theorem t180188_ok : checkTreeNode 12 85 13 [2,1,0,5,8,11,9,7,12,6,4] [] [] t180188 = true := by
  decide +kernel
def t180187 : CertTree := (.conflictDup 0 4 5 7)
theorem t180187_ok : checkTreeNode 12 85 13 [2,1,12,5,8,11,9,7,0,6,4] [] [] t180187 = true := by
  decide +kernel
def t180186 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180186_ok : checkTreeNode 12 85 13 [2,1,0,5,8,11,9,7,0,6,4] [12] [] t180186 = true := by
  decide +kernel
def t180185 : CertTree := (.conflictDup 3 6 8 11)
theorem t180185_ok : checkTreeNode 12 85 13 [2,1,0,5,8,9,11,7,12,6,4] [] [] t180185 = true := by
  decide +kernel
def t180184 : CertTree := (.conflictDup 1 4 6 8)
theorem t180184_ok : checkTreeNode 12 85 13 [2,1,12,5,8,9,11,7,0,6,4] [] [] t180184 = true := by
  decide +kernel
def t180183 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180183_ok : checkTreeNode 12 85 13 [2,1,0,5,8,9,11,7,0,6,4] [12] [] t180183 = true := by
  decide +kernel
def t180182 : CertTree := (.conflictDup 4 6 8 11)
theorem t180182_ok : checkTreeNode 12 85 13 [2,1,0,5,12,9,7,8,11,6,4] [] [] t180182 = true := by
  decide +kernel
def t180181 : CertTree := (.conflictDup 2 4 8 10)
theorem t180181_ok : checkTreeNode 12 85 13 [2,1,12,5,0,9,7,8,11,6,4] [] [] t180181 = true := by
  decide +kernel
def t180180 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180180_ok : checkTreeNode 12 85 13 [2,1,0,5,0,9,7,8,11,6,4] [12] [] t180180 = true := by
  decide +kernel
def t180179 : CertTree := (.conflictDup 4 6 8 11)
theorem t180179_ok : checkTreeNode 12 85 13 [2,1,0,5,9,12,7,8,11,6,4] [] [] t180179 = true := by
  decide +kernel
def t180178 : CertTree := (.conflictDup 2 4 8 10)
theorem t180178_ok : checkTreeNode 12 85 13 [2,1,12,5,9,0,7,8,11,6,4] [] [] t180178 = true := by
  decide +kernel
def t180177 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180177_ok : checkTreeNode 12 85 13 [2,1,0,5,9,0,7,8,11,6,4] [12] [] t180177 = true := by
  decide +kernel
def t180176 : CertTree := (.conflictDup 5 7 8 10)
theorem t180176_ok : checkTreeNode 12 85 13 [2,1,0,5,9,11,7,8,12,6,4] [] [] t180176 = true := by
  decide +kernel
def t180175 : CertTree := (.conflictDup 0 3 6 8)
theorem t180175_ok : checkTreeNode 12 85 13 [2,1,12,5,9,11,7,8,0,6,4] [] [] t180175 = true := by
  decide +kernel
def t180174 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180174_ok : checkTreeNode 12 85 13 [2,1,0,5,9,11,7,8,0,6,4] [12] [] t180174 = true := by
  decide +kernel
def t180173 : CertTree := (.conflictDup 3 5 8 10)
theorem t180173_ok : checkTreeNode 12 85 13 [2,1,0,5,12,8,7,9,11,6,4] [] [] t180173 = true := by
  decide +kernel
def t180172 : CertTree := (.conflictDup 2 4 8 10)
theorem t180172_ok : checkTreeNode 12 85 13 [2,1,12,5,0,8,7,9,11,6,4] [] [] t180172 = true := by
  decide +kernel
def t180171 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180171_ok : checkTreeNode 12 85 13 [2,1,0,5,0,8,7,9,11,6,4] [12] [] t180171 = true := by
  decide +kernel
def t180170 : CertTree := (.conflictDup 3 6 8 11)
theorem t180170_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,7,11,12,6,4] [] [] t180170 = true := by
  decide +kernel
def t180169 : CertTree := (.conflictDup 1 4 6 8)
theorem t180169_ok : checkTreeNode 12 85 13 [2,1,12,5,9,8,7,11,0,6,4] [] [] t180169 = true := by
  decide +kernel
def t180168 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180168_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,7,11,0,6,4] [12] [] t180168 = true := by
  decide +kernel
def t180167 : CertTree := (.conflictDup 5 7 8 11)
theorem t180167_ok : checkTreeNode 12 85 13 [2,1,0,5,8,12,7,11,9,6,4] [] [] t180167 = true := by
  decide +kernel
def t180166 : CertTree := (.conflictDup 0 3 8 10)
theorem t180166_ok : checkTreeNode 12 85 13 [2,1,12,5,8,0,7,11,9,6,4] [] [] t180166 = true := by
  decide +kernel
def t180165 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180165_ok : checkTreeNode 12 85 13 [2,1,0,5,8,0,7,11,9,6,4] [12] [] t180165 = true := by
  decide +kernel
def t180164 : CertTree := (.conflictDup 4 6 7 9)
theorem t180164_ok : checkTreeNode 12 85 13 [2,1,0,5,8,12,7,9,11,6,4] [] [] t180164 = true := by
  decide +kernel
def t180163 : CertTree := (.conflictDup 2 4 8 10)
theorem t180163_ok : checkTreeNode 12 85 13 [2,1,12,5,8,0,7,9,11,6,4] [] [] t180163 = true := by
  decide +kernel
def t180162 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180162_ok : checkTreeNode 12 85 13 [2,1,0,5,8,0,7,9,11,6,4] [12] [] t180162 = true := by
  decide +kernel
def t180161 : CertTree := (.conflictDup 5 7 8 10)
theorem t180161_ok : checkTreeNode 12 85 13 [2,1,0,5,8,11,7,9,12,6,4] [] [] t180161 = true := by
  decide +kernel
def t180160 : CertTree := (.conflictDup 1 4 5 7)
theorem t180160_ok : checkTreeNode 12 85 13 [2,1,12,5,8,11,7,9,0,6,4] [] [] t180160 = true := by
  decide +kernel
def t180159 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180159_ok : checkTreeNode 12 85 13 [2,1,0,5,8,11,7,9,0,6,4] [12] [] t180159 = true := by
  decide +kernel
def t180158 : CertTree := (.conflictDup 3 6 8 11)
theorem t180158_ok : checkTreeNode 12 85 13 [2,1,0,5,8,9,7,11,12,6,4] [] [] t180158 = true := by
  decide +kernel
def t180157 : CertTree := (.conflictDup 1 4 6 8)
theorem t180157_ok : checkTreeNode 12 85 13 [2,1,12,5,8,9,7,11,0,6,4] [] [] t180157 = true := by
  decide +kernel
def t180156 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180156_ok : checkTreeNode 12 85 13 [2,1,0,5,8,9,7,11,0,6,4] [12] [] t180156 = true := by
  decide +kernel
def t180155 : CertTree := (.conflictDup 4 6 7 9)
theorem t180155_ok : checkTreeNode 12 85 13 [2,1,0,5,12,7,9,11,8,6,4] [] [] t180155 = true := by
  decide +kernel
def t180154 : CertTree := (.conflictDup 1 4 8 11)
theorem t180154_ok : checkTreeNode 12 85 13 [2,1,12,5,0,7,9,11,8,6,4] [] [] t180154 = true := by
  decide +kernel
def t180153 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180153_ok : checkTreeNode 12 85 13 [2,1,0,5,0,7,9,11,8,6,4] [12] [] t180153 = true := by
  decide +kernel
def t180152 : CertTree := (.conflictDup 5 7 8 10)
theorem t180152_ok : checkTreeNode 12 85 13 [2,1,0,5,9,7,11,8,12,6,4] [] [] t180152 = true := by
  decide +kernel
def t180151 : CertTree := (.conflictDup 2 5 5 8)
theorem t180151_ok : checkTreeNode 12 85 13 [2,1,12,5,9,7,11,8,0,6,4] [] [] t180151 = true := by
  decide +kernel
def t180150 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180150_ok : checkTreeNode 12 85 13 [2,1,0,5,9,7,11,8,0,6,4] [12] [] t180150 = true := by
  decide +kernel
def t180149 : CertTree := (.conflictDup 4 6 8 10)
theorem t180149_ok : checkTreeNode 12 85 13 [2,1,0,5,11,7,8,9,12,6,4] [] [] t180149 = true := by
  decide +kernel
def t180148 : CertTree := (.conflictDup 2 4 6 8)
theorem t180148_ok : checkTreeNode 12 85 13 [2,1,12,5,11,7,8,9,0,6,4] [] [] t180148 = true := by
  decide +kernel
def t180147 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180147_ok : checkTreeNode 12 85 13 [2,1,0,5,11,7,8,9,0,6,4] [12] [] t180147 = true := by
  decide +kernel
def t180146 : CertTree := (.conflictDup 3 7 7 10)
theorem t180146_ok : checkTreeNode 12 85 13 [2,1,0,5,9,7,8,11,12,6,4] [] [] t180146 = true := by
  decide +kernel
def t180145 : CertTree := (.conflictDup 2 5 5 8)
theorem t180145_ok : checkTreeNode 12 85 13 [2,1,12,5,9,7,8,11,0,6,4] [] [] t180145 = true := by
  decide +kernel
def t180144 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180144_ok : checkTreeNode 12 85 13 [2,1,0,5,9,7,8,11,0,6,4] [12] [] t180144 = true := by
  decide +kernel
def t180143 : CertTree := (.conflictDup 6 8 8 11)
theorem t180143_ok : checkTreeNode 12 85 13 [2,1,0,5,8,7,9,12,11,6,4] [] [] t180143 = true := by
  decide +kernel
def t180142 : CertTree := (.conflictDup 2 4 8 10)
theorem t180142_ok : checkTreeNode 12 85 13 [2,1,12,5,8,7,9,0,11,6,4] [] [] t180142 = true := by
  decide +kernel
def t180141 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180141_ok : checkTreeNode 12 85 13 [2,1,0,5,8,7,9,0,11,6,4] [12] [] t180141 = true := by
  decide +kernel
def t180140 : CertTree := (.branch false t198734 [(2,t198735),(5,t198736)])
theorem t180140_ok : checkTreeNode 12 85 13 [2,1,0,5,7,0,11,9,8,6,4] [] [] t180140 = true := by
  dsimp only [t180140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198734_ok,t198735_ok,t198736_ok]
  decide +kernel
def t180139 : CertTree := (.branch false t198731 [(2,t198732),(5,t198733)])
theorem t180139_ok : checkTreeNode 12 85 13 [2,1,0,5,7,0,9,11,8,6,4] [] [] t180139 = true := by
  dsimp only [t180139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198731_ok,t198732_ok,t198733_ok]
  decide +kernel
def t180138 : CertTree := (.branch false t198728 [(2,t198729),(6,t198730)])
theorem t180138_ok : checkTreeNode 12 85 13 [2,1,0,5,7,9,0,11,8,6,4] [] [] t180138 = true := by
  dsimp only [t180138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198728_ok,t198729_ok,t198730_ok]
  decide +kernel
def t180137 : CertTree := (.branch false t198725 [(2,t198726),(7,t198727)])
theorem t180137_ok : checkTreeNode 12 85 13 [2,1,0,5,7,9,11,0,8,6,4] [] [] t180137 = true := by
  dsimp only [t180137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198725_ok,t198726_ok,t198727_ok]
  decide +kernel
def t180136 : CertTree := (.branch false t198722 [(2,t198723),(8,t198724)])
theorem t180136_ok : checkTreeNode 12 85 13 [2,1,0,5,7,11,9,8,0,6,4] [] [] t180136 = true := by
  dsimp only [t180136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198722_ok,t198723_ok,t198724_ok]
  decide +kernel
def t180135 : CertTree := (.branch false t198719 [(2,t198720),(8,t198721)])
theorem t180135_ok : checkTreeNode 12 85 13 [2,1,0,5,7,9,11,8,0,6,4] [] [] t180135 = true := by
  dsimp only [t180135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198719_ok,t198720_ok,t198721_ok]
  decide +kernel
def t180134 : CertTree := (.branch false t198716 [(2,t198717),(8,t198718)])
theorem t180134_ok : checkTreeNode 12 85 13 [2,1,0,5,7,11,8,9,0,6,4] [] [] t180134 = true := by
  dsimp only [t180134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198716_ok,t198717_ok,t198718_ok]
  decide +kernel
def t180133 : CertTree := (.branch false t198713 [(2,t198714),(8,t198715)])
theorem t180133_ok : checkTreeNode 12 85 13 [2,1,0,5,7,9,8,11,0,6,4] [] [] t180133 = true := by
  dsimp only [t180133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198713_ok,t198714_ok,t198715_ok]
  decide +kernel
def t148514 : CertTree := (.conflictDup 5 7 8 10)
theorem t148514_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,8,7,11,6,4] [] [] t148514 = true := by
  decide +kernel
def t148513 : CertTree := (.branch false t180204 [(2,t180205),(8,t180206)])
theorem t148513_ok : checkTreeNode 12 85 12 [2,1,0,5,11,9,8,7,0,6,4] [] [] t148513 = true := by
  dsimp only [t148513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180204_ok,t180205_ok,t180206_ok]
  decide +kernel
def t148512 : CertTree := (.conflictDup 1 4 5 7)
theorem t148512_ok : checkTreeNode 12 85 12 [2,1,11,5,0,9,8,7,0,6,4] [] [] t148512 = true := by
  decide +kernel
def t148511 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148511_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,8,7,0,6,4] [11] [] t148511 = true := by
  decide +kernel
def t148510 : CertTree := (.branch false t180201 [(2,t180202),(5,t180203)])
theorem t148510_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,8,7,11,6,4] [] [] t148510 = true := by
  dsimp only [t148510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180201_ok,t180202_ok,t180203_ok]
  decide +kernel
def t148509 : CertTree := (.branch false t180198 [(2,t180199),(8,t180200)])
theorem t148509_ok : checkTreeNode 12 85 12 [2,1,0,5,9,11,8,7,0,6,4] [] [] t148509 = true := by
  dsimp only [t148509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180198_ok,t180199_ok,t180200_ok]
  decide +kernel
def t148508 : CertTree := (.conflictDup 0 3 3 5)
theorem t148508_ok : checkTreeNode 12 85 12 [2,1,11,5,9,0,8,7,0,6,4] [] [] t148508 = true := by
  decide +kernel
def t148507 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148507_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,8,7,0,6,4] [11] [] t148507 = true := by
  decide +kernel
def t148506 : CertTree := (.conflictDup 5 7 8 11)
theorem t148506_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,11,7,9,6,4] [] [] t148506 = true := by
  decide +kernel
def t148505 : CertTree := (.conflictDup 4 6 8 11)
theorem t148505_ok : checkTreeNode 12 85 12 [2,1,0,5,11,8,0,7,9,6,4] [] [] t148505 = true := by
  decide +kernel
def t148504 : CertTree := (.conflictDup 0 4 8 11)
theorem t148504_ok : checkTreeNode 12 85 12 [2,1,11,5,0,8,0,7,9,6,4] [] [] t148504 = true := by
  decide +kernel
def t148503 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148503_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,0,7,9,6,4] [11] [] t148503 = true := by
  decide +kernel
def t148502 : CertTree := (.conflictDup 5 7 8 10)
theorem t148502_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,9,7,11,6,4] [] [] t148502 = true := by
  decide +kernel
def t148501 : CertTree := (.conflictDup 3 5 6 8)
theorem t148501_ok : checkTreeNode 12 85 12 [2,1,0,5,11,8,9,7,0,6,4] [] [] t148501 = true := by
  decide +kernel
def t148500 : CertTree := (.conflictDup 2 4 6 8)
theorem t148500_ok : checkTreeNode 12 85 12 [2,1,11,5,0,8,9,7,0,6,4] [] [] t148500 = true := by
  decide +kernel
def t148499 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148499_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,9,7,0,6,4] [11] [] t148499 = true := by
  decide +kernel
def t148498 : CertTree := (.conflictDup 4 6 8 10)
theorem t148498_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,0,7,11,6,4] [] [] t148498 = true := by
  decide +kernel
def t148497 : CertTree := (.branch false t180195 [(2,t180196),(8,t180197)])
theorem t148497_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,11,7,0,6,4] [] [] t148497 = true := by
  dsimp only [t148497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180195_ok,t180196_ok,t180197_ok]
  decide +kernel
def t148496 : CertTree := (.conflictDup 1 4 4 6)
theorem t148496_ok : checkTreeNode 12 85 12 [2,1,11,5,9,8,0,7,0,6,4] [] [] t148496 = true := by
  decide +kernel
def t148495 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148495_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,0,7,0,6,4] [11] [] t148495 = true := by
  decide +kernel
def t148494 : CertTree := (.branch false t180192 [(2,t180193),(5,t180194)])
theorem t148494_ok : checkTreeNode 12 85 12 [2,1,0,5,8,0,11,7,9,6,4] [] [] t148494 = true := by
  dsimp only [t148494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180192_ok,t180193_ok,t180194_ok]
  decide +kernel
def t148493 : CertTree := (.conflictDup 4 6 8 11)
theorem t148493_ok : checkTreeNode 12 85 12 [2,1,0,5,8,11,0,7,9,6,4] [] [] t148493 = true := by
  decide +kernel
def t148492 : CertTree := (.conflictDup 0 4 8 11)
theorem t148492_ok : checkTreeNode 12 85 12 [2,1,11,5,8,0,0,7,9,6,4] [] [] t148492 = true := by
  decide +kernel
def t148491 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148491_ok : checkTreeNode 12 85 12 [2,1,0,5,8,0,0,7,9,6,4] [11] [] t148491 = true := by
  decide +kernel
def t148490 : CertTree := (.branch false t180189 [(2,t180190),(5,t180191)])
theorem t148490_ok : checkTreeNode 12 85 12 [2,1,0,5,8,0,9,7,11,6,4] [] [] t148490 = true := by
  dsimp only [t148490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180189_ok,t180190_ok,t180191_ok]
  decide +kernel
def t148489 : CertTree := (.branch false t180186 [(2,t180187),(8,t180188)])
theorem t148489_ok : checkTreeNode 12 85 12 [2,1,0,5,8,11,9,7,0,6,4] [] [] t148489 = true := by
  dsimp only [t148489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180186_ok,t180187_ok,t180188_ok]
  decide +kernel
def t148488 : CertTree := (.conflictDup 2 4 6 8)
theorem t148488_ok : checkTreeNode 12 85 12 [2,1,11,5,8,0,9,7,0,6,4] [] [] t148488 = true := by
  decide +kernel
def t148487 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148487_ok : checkTreeNode 12 85 12 [2,1,0,5,8,0,9,7,0,6,4] [11] [] t148487 = true := by
  decide +kernel
def t148486 : CertTree := (.conflictDup 4 6 8 10)
theorem t148486_ok : checkTreeNode 12 85 12 [2,1,0,5,8,9,0,7,11,6,4] [] [] t148486 = true := by
  decide +kernel
def t148485 : CertTree := (.branch false t180183 [(2,t180184),(8,t180185)])
theorem t148485_ok : checkTreeNode 12 85 12 [2,1,0,5,8,9,11,7,0,6,4] [] [] t148485 = true := by
  dsimp only [t148485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180183_ok,t180184_ok,t180185_ok]
  decide +kernel
def t148484 : CertTree := (.conflictDup 1 4 4 6)
theorem t148484_ok : checkTreeNode 12 85 12 [2,1,11,5,8,9,0,7,0,6,4] [] [] t148484 = true := by
  decide +kernel
def t148483 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148483_ok : checkTreeNode 12 85 12 [2,1,0,5,8,9,0,7,0,6,4] [11] [] t148483 = true := by
  decide +kernel
def t148482 : CertTree := (.conflictDup 5 7 8 11)
theorem t148482_ok : checkTreeNode 12 85 12 [2,1,0,5,0,11,7,9,8,6,4] [] [] t148482 = true := by
  decide +kernel
def t148481 : CertTree := (.conflictDup 3 5 6 8)
theorem t148481_ok : checkTreeNode 12 85 12 [2,1,0,5,11,0,7,9,8,6,4] [] [] t148481 = true := by
  decide +kernel
def t148480 : CertTree := (.conflictDup 0 3 8 10)
theorem t148480_ok : checkTreeNode 12 85 12 [2,1,11,5,0,0,7,9,8,6,4] [] [] t148480 = true := by
  decide +kernel
def t148479 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t148479_ok : checkTreeNode 12 85 12 [2,1,0,5,0,0,7,9,8,6,4] [11] [] t148479 = true := by
  decide +kernel
def t148478 : CertTree := (.conflictDup 6 8 8 11)
theorem t148478_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,7,11,8,6,4] [] [] t148478 = true := by
  decide +kernel
def t148477 : CertTree := (.conflictDup 3 5 5 7)
theorem t148477_ok : checkTreeNode 12 85 12 [2,1,0,5,11,9,7,0,8,6,4] [] [] t148477 = true := by
  decide +kernel
def t148476 : CertTree := (.conflictDup 0 3 8 10)
theorem t148476_ok : checkTreeNode 12 85 12 [2,1,11,5,0,9,7,0,8,6,4] [] [] t148476 = true := by
  decide +kernel
def t148475 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148475_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,7,0,8,6,4] [11] [] t148475 = true := by
  decide +kernel
def t148474 : CertTree := (.branch false t180180 [(2,t180181),(4,t180182)])
theorem t148474_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,7,8,11,6,4] [] [] t148474 = true := by
  dsimp only [t148474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180180_ok,t180181_ok,t180182_ok]
  decide +kernel
def t148473 : CertTree := (.conflictDup 3 5 5 7)
theorem t148473_ok : checkTreeNode 12 85 12 [2,1,0,5,11,9,7,8,0,6,4] [] [] t148473 = true := by
  decide +kernel
def t148472 : CertTree := (.conflictDup 2 4 5 7)
theorem t148472_ok : checkTreeNode 12 85 12 [2,1,11,5,0,9,7,8,0,6,4] [] [] t148472 = true := by
  decide +kernel
def t148471 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148471_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,7,8,0,6,4] [11] [] t148471 = true := by
  decide +kernel
def t148470 : CertTree := (.branch false t180177 [(2,t180178),(5,t180179)])
theorem t148470_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,7,8,11,6,4] [] [] t148470 = true := by
  dsimp only [t148470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180177_ok,t180178_ok,t180179_ok]
  decide +kernel
def t148469 : CertTree := (.branch false t180174 [(2,t180175),(8,t180176)])
theorem t148469_ok : checkTreeNode 12 85 12 [2,1,0,5,9,11,7,8,0,6,4] [] [] t148469 = true := by
  dsimp only [t148469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180174_ok,t180175_ok,t180176_ok]
  decide +kernel
def t148468 : CertTree := (.conflictDup 0 3 3 5)
theorem t148468_ok : checkTreeNode 12 85 12 [2,1,11,5,9,0,7,8,0,6,4] [] [] t148468 = true := by
  decide +kernel
def t148467 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148467_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,7,8,0,6,4] [11] [] t148467 = true := by
  decide +kernel
def t148466 : CertTree := (.branch false t180171 [(2,t180172),(4,t180173)])
theorem t148466_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,7,9,11,6,4] [] [] t148466 = true := by
  dsimp only [t148466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180171_ok,t180172_ok,t180173_ok]
  decide +kernel
def t148465 : CertTree := (.conflictDup 3 5 6 8)
theorem t148465_ok : checkTreeNode 12 85 12 [2,1,0,5,11,8,7,9,0,6,4] [] [] t148465 = true := by
  decide +kernel
def t148464 : CertTree := (.conflictDup 2 4 6 8)
theorem t148464_ok : checkTreeNode 12 85 12 [2,1,11,5,0,8,7,9,0,6,4] [] [] t148464 = true := by
  decide +kernel
def t148463 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148463_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,7,9,0,6,4] [11] [] t148463 = true := by
  decide +kernel
def t148462 : CertTree := (.conflictDup 4 6 8 10)
theorem t148462_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,7,0,11,6,4] [] [] t148462 = true := by
  decide +kernel
def t148461 : CertTree := (.branch false t180168 [(2,t180169),(8,t180170)])
theorem t148461_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,7,11,0,6,4] [] [] t148461 = true := by
  dsimp only [t148461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180168_ok,t180169_ok,t180170_ok]
  decide +kernel
def t148460 : CertTree := (.conflictDup 1 4 4 6)
theorem t148460_ok : checkTreeNode 12 85 12 [2,1,11,5,9,8,7,0,0,6,4] [] [] t148460 = true := by
  decide +kernel
def t148459 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148459_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,7,0,0,6,4] [11] [] t148459 = true := by
  decide +kernel
def t148458 : CertTree := (.branch false t180165 [(2,t180166),(5,t180167)])
theorem t148458_ok : checkTreeNode 12 85 12 [2,1,0,5,8,0,7,11,9,6,4] [] [] t148458 = true := by
  dsimp only [t148458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180165_ok,t180166_ok,t180167_ok]
  decide +kernel
def t148457 : CertTree := (.conflictDup 4 6 8 11)
theorem t148457_ok : checkTreeNode 12 85 12 [2,1,0,5,8,11,7,0,9,6,4] [] [] t148457 = true := by
  decide +kernel
def t148456 : CertTree := (.conflictDup 0 4 8 11)
theorem t148456_ok : checkTreeNode 12 85 12 [2,1,11,5,8,0,7,0,9,6,4] [] [] t148456 = true := by
  decide +kernel
def t148455 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148455_ok : checkTreeNode 12 85 12 [2,1,0,5,8,0,7,0,9,6,4] [11] [] t148455 = true := by
  decide +kernel
def t148454 : CertTree := (.branch false t180162 [(2,t180163),(5,t180164)])
theorem t148454_ok : checkTreeNode 12 85 12 [2,1,0,5,8,0,7,9,11,6,4] [] [] t148454 = true := by
  dsimp only [t148454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180162_ok,t180163_ok,t180164_ok]
  decide +kernel
def t148453 : CertTree := (.branch false t180159 [(2,t180160),(8,t180161)])
theorem t148453_ok : checkTreeNode 12 85 12 [2,1,0,5,8,11,7,9,0,6,4] [] [] t148453 = true := by
  dsimp only [t148453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180159_ok,t180160_ok,t180161_ok]
  decide +kernel
def t148452 : CertTree := (.conflictDup 2 4 6 8)
theorem t148452_ok : checkTreeNode 12 85 12 [2,1,11,5,8,0,7,9,0,6,4] [] [] t148452 = true := by
  decide +kernel
def t148451 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148451_ok : checkTreeNode 12 85 12 [2,1,0,5,8,0,7,9,0,6,4] [11] [] t148451 = true := by
  decide +kernel
def t148450 : CertTree := (.conflictDup 4 6 8 10)
theorem t148450_ok : checkTreeNode 12 85 12 [2,1,0,5,8,9,7,0,11,6,4] [] [] t148450 = true := by
  decide +kernel
def t148449 : CertTree := (.branch false t180156 [(2,t180157),(8,t180158)])
theorem t148449_ok : checkTreeNode 12 85 12 [2,1,0,5,8,9,7,11,0,6,4] [] [] t148449 = true := by
  dsimp only [t148449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180156_ok,t180157_ok,t180158_ok]
  decide +kernel
def t148448 : CertTree := (.conflictDup 2 4 5 7)
theorem t148448_ok : checkTreeNode 12 85 12 [2,1,11,5,8,9,7,0,0,6,4] [] [] t148448 = true := by
  decide +kernel
def t148447 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148447_ok : checkTreeNode 12 85 12 [2,1,0,5,8,9,7,0,0,6,4] [11] [] t148447 = true := by
  decide +kernel
def t148446 : CertTree := (.conflictDup 5 7 8 11)
theorem t148446_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,11,9,8,6,4] [] [] t148446 = true := by
  decide +kernel
def t148445 : CertTree := (.conflictDup 4 6 8 11)
theorem t148445_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,0,9,8,6,4] [] [] t148445 = true := by
  decide +kernel
def t148444 : CertTree := (.conflictDup 0 3 8 10)
theorem t148444_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,0,9,8,6,4] [] [] t148444 = true := by
  decide +kernel
def t148443 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148443_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,0,9,8,6,4] [11] [] t148443 = true := by
  decide +kernel
def t148442 : CertTree := (.branch false t180153 [(2,t180154),(4,t180155)])
theorem t148442_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,9,11,8,6,4] [] [] t148442 = true := by
  dsimp only [t148442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180153_ok,t180154_ok,t180155_ok]
  decide +kernel
def t148441 : CertTree := (.conflictDup 4 6 8 11)
theorem t148441_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,9,0,8,6,4] [] [] t148441 = true := by
  decide +kernel
def t148440 : CertTree := (.conflictDup 0 3 8 10)
theorem t148440_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,9,0,8,6,4] [] [] t148440 = true := by
  decide +kernel
def t148439 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148439_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,9,0,8,6,4] [11] [] t148439 = true := by
  decide +kernel
def t148438 : CertTree := (.conflictDup 6 8 8 11)
theorem t148438_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,11,8,9,6,4] [] [] t148438 = true := by
  decide +kernel
def t148437 : CertTree := (.conflictDup 3 6 7 10)
theorem t148437_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,0,8,9,6,4] [] [] t148437 = true := by
  decide +kernel
def t148436 : CertTree := (.conflictDup 0 4 8 11)
theorem t148436_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,0,8,9,6,4] [] [] t148436 = true := by
  decide +kernel
def t148435 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148435_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,0,8,9,6,4] [11] [] t148435 = true := by
  decide +kernel
def t148434 : CertTree := (.conflictDup 6 8 8 10)
theorem t148434_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,9,8,11,6,4] [] [] t148434 = true := by
  decide +kernel
def t148433 : CertTree := (.conflictDup 3 5 5 7)
theorem t148433_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,9,8,0,6,4] [] [] t148433 = true := by
  decide +kernel
def t148432 : CertTree := (.conflictDup 1 4 6 8)
theorem t148432_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,9,8,0,6,4] [] [] t148432 = true := by
  decide +kernel
def t148431 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148431_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,9,8,0,6,4] [11] [] t148431 = true := by
  decide +kernel
def t148430 : CertTree := (.conflictDup 3 6 8 11)
theorem t148430_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,0,8,11,6,4] [] [] t148430 = true := by
  decide +kernel
def t148429 : CertTree := (.branch false t180150 [(2,t180151),(8,t180152)])
theorem t148429_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,11,8,0,6,4] [] [] t148429 = true := by
  dsimp only [t148429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180150_ok,t180151_ok,t180152_ok]
  decide +kernel
def t148428 : CertTree := (.conflictDup 2 4 4 6)
theorem t148428_ok : checkTreeNode 12 85 12 [2,1,11,5,9,7,0,8,0,6,4] [] [] t148428 = true := by
  decide +kernel
def t148427 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148427_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,0,8,0,6,4] [11] [] t148427 = true := by
  decide +kernel
def t148426 : CertTree := (.conflictDup 6 8 8 10)
theorem t148426_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,8,9,11,6,4] [] [] t148426 = true := by
  decide +kernel
def t148425 : CertTree := (.branch false t180147 [(2,t180148),(8,t180149)])
theorem t148425_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,8,9,0,6,4] [] [] t148425 = true := by
  dsimp only [t148425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180147_ok,t180148_ok,t180149_ok]
  decide +kernel
def t148424 : CertTree := (.conflictDup 1 4 6 8)
theorem t148424_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,8,9,0,6,4] [] [] t148424 = true := by
  decide +kernel
def t148423 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148423_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,8,9,0,6,4] [11] [] t148423 = true := by
  decide +kernel
def t148422 : CertTree := (.conflictDup 3 6 8 11)
theorem t148422_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,8,0,11,6,4] [] [] t148422 = true := by
  decide +kernel
def t148421 : CertTree := (.branch false t180144 [(2,t180145),(8,t180146)])
theorem t148421_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,8,11,0,6,4] [] [] t148421 = true := by
  dsimp only [t148421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180144_ok,t180145_ok,t180146_ok]
  decide +kernel
def t148420 : CertTree := (.conflictDup 2 4 4 6)
theorem t148420_ok : checkTreeNode 12 85 12 [2,1,11,5,9,7,8,0,0,6,4] [] [] t148420 = true := by
  decide +kernel
def t148419 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148419_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,8,0,0,6,4] [11] [] t148419 = true := by
  decide +kernel
def t148418 : CertTree := (.conflictDup 3 6 7 9)
theorem t148418_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,0,9,11,6,4] [] [] t148418 = true := by
  decide +kernel
def t148417 : CertTree := (.conflictDup 3 6 6 8)
theorem t148417_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,11,9,0,6,4] [] [] t148417 = true := by
  decide +kernel
def t148416 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t148416_ok : checkTreeNode 12 85 12 [2,1,11,5,8,7,0,9,0,6,4] [] [] t148416 = true := by
  decide +kernel
def t148415 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148415_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,0,9,0,6,4] [11] [] t148415 = true := by
  decide +kernel
def t148414 : CertTree := (.branch false t180141 [(2,t180142),(7,t180143)])
theorem t148414_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,9,0,11,6,4] [] [] t148414 = true := by
  dsimp only [t148414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180141_ok,t180142_ok,t180143_ok]
  decide +kernel
def t148413 : CertTree := (.conflictDup 3 6 6 8)
theorem t148413_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,9,11,0,6,4] [] [] t148413 = true := by
  decide +kernel
def t148412 : CertTree := (.conflictDup 2 4 5 7)
theorem t148412_ok : checkTreeNode 12 85 12 [2,1,11,5,8,7,9,0,0,6,4] [] [] t148412 = true := by
  decide +kernel
def t148411 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148411_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,9,0,0,6,4] [11] [] t148411 = true := by
  decide +kernel
def t148410 : CertTree := (.advance 3 5 t180140)
theorem t148410_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,11,9,8,6,4] [] [] t148410 = true := by
  dsimp only [t148410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180140_ok]
  decide +kernel
def t148409 : CertTree := (.conflictDup 4 6 8 11)
theorem t148409_ok : checkTreeNode 12 85 12 [2,1,0,5,7,11,0,9,8,6,4] [] [] t148409 = true := by
  decide +kernel
def t148408 : CertTree := (.conflictDup 0 3 8 10)
theorem t148408_ok : checkTreeNode 12 85 12 [2,1,11,5,7,0,0,9,8,6,4] [] [] t148408 = true := by
  decide +kernel
def t148407 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148407_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,0,9,8,6,4] [11] [] t148407 = true := by
  decide +kernel
def t148406 : CertTree := (.advance 3 5 t180139)
theorem t148406_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,9,11,8,6,4] [] [] t148406 = true := by
  dsimp only [t148406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180139_ok]
  decide +kernel
def t148405 : CertTree := (.conflictDup 4 6 8 11)
theorem t148405_ok : checkTreeNode 12 85 12 [2,1,0,5,7,11,9,0,8,6,4] [] [] t148405 = true := by
  decide +kernel
def t148404 : CertTree := (.conflictDup 0 3 8 10)
theorem t148404_ok : checkTreeNode 12 85 12 [2,1,11,5,7,0,9,0,8,6,4] [] [] t148404 = true := by
  decide +kernel
def t148403 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148403_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,9,0,8,6,4] [11] [] t148403 = true := by
  decide +kernel
def t148402 : CertTree := (.advance 3 5 t180138)
theorem t148402_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,0,11,8,6,4] [] [] t148402 = true := by
  dsimp only [t148402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180138_ok]
  decide +kernel
def t148401 : CertTree := (.advance 3 5 t180137)
theorem t148401_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,11,0,8,6,4] [] [] t148401 = true := by
  dsimp only [t148401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180137_ok]
  decide +kernel
def t148400 : CertTree := (.conflictDup 0 3 8 10)
theorem t148400_ok : checkTreeNode 12 85 12 [2,1,11,5,7,9,0,0,8,6,4] [] [] t148400 = true := by
  decide +kernel
def t148399 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t148399_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,0,0,8,6,4] [11] [] t148399 = true := by
  decide +kernel
def t148398 : CertTree := (.conflictDup 6 8 8 11)
theorem t148398_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,11,8,9,6,4] [] [] t148398 = true := by
  decide +kernel
def t148397 : CertTree := (.conflictDup 3 6 7 10)
theorem t148397_ok : checkTreeNode 12 85 12 [2,1,0,5,7,11,0,8,9,6,4] [] [] t148397 = true := by
  decide +kernel
def t148396 : CertTree := (.conflictDup 0 4 8 11)
theorem t148396_ok : checkTreeNode 12 85 12 [2,1,11,5,7,0,0,8,9,6,4] [] [] t148396 = true := by
  decide +kernel
def t148395 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148395_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,0,8,9,6,4] [11] [] t148395 = true := by
  decide +kernel
def t148394 : CertTree := (.conflictDup 6 8 8 10)
theorem t148394_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,9,8,11,6,4] [] [] t148394 = true := by
  decide +kernel
def t148393 : CertTree := (.advance 3 5 t180136)
theorem t148393_ok : checkTreeNode 12 85 12 [2,1,0,5,7,11,9,8,0,6,4] [] [] t148393 = true := by
  dsimp only [t148393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180136_ok]
  decide +kernel
def t148392 : CertTree := (.conflictDup 1 4 6 8)
theorem t148392_ok : checkTreeNode 12 85 12 [2,1,11,5,7,0,9,8,0,6,4] [] [] t148392 = true := by
  decide +kernel
def t148391 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148391_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,9,8,0,6,4] [11] [] t148391 = true := by
  decide +kernel
def t148390 : CertTree := (.conflictDup 3 6 8 11)
theorem t148390_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,0,8,11,6,4] [] [] t148390 = true := by
  decide +kernel
def t148389 : CertTree := (.advance 3 5 t180135)
theorem t148389_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,11,8,0,6,4] [] [] t148389 = true := by
  dsimp only [t148389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180135_ok]
  decide +kernel
def t148388 : CertTree := (.conflictDup 2 4 4 6)
theorem t148388_ok : checkTreeNode 12 85 12 [2,1,11,5,7,9,0,8,0,6,4] [] [] t148388 = true := by
  decide +kernel
def t148387 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148387_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,0,8,0,6,4] [11] [] t148387 = true := by
  decide +kernel
def t148386 : CertTree := (.conflictDup 6 8 8 11)
theorem t148386_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,8,11,9,6,4] [] [] t148386 = true := by
  decide +kernel
def t148385 : CertTree := (.conflictDup 5 7 8 11)
theorem t148385_ok : checkTreeNode 12 85 12 [2,1,0,5,7,11,8,0,9,6,4] [] [] t148385 = true := by
  decide +kernel
def t148384 : CertTree := (.conflictDup 0 4 8 11)
theorem t148384_ok : checkTreeNode 12 85 12 [2,1,11,5,7,0,8,0,9,6,4] [] [] t148384 = true := by
  decide +kernel
def t148383 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148383_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,8,0,9,6,4] [11] [] t148383 = true := by
  decide +kernel
def t148382 : CertTree := (.conflictDup 6 8 8 10)
theorem t148382_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,8,9,11,6,4] [] [] t148382 = true := by
  decide +kernel
def t148381 : CertTree := (.advance 3 5 t180134)
theorem t148381_ok : checkTreeNode 12 85 12 [2,1,0,5,7,11,8,9,0,6,4] [] [] t148381 = true := by
  dsimp only [t148381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180134_ok]
  decide +kernel
def t148380 : CertTree := (.conflictDup 1 4 6 8)
theorem t148380_ok : checkTreeNode 12 85 12 [2,1,11,5,7,0,8,9,0,6,4] [] [] t148380 = true := by
  decide +kernel
def t148379 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148379_ok : checkTreeNode 12 85 12 [2,1,0,5,7,0,8,9,0,6,4] [11] [] t148379 = true := by
  decide +kernel
def t148378 : CertTree := (.conflictDup 3 6 8 11)
theorem t148378_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,8,0,11,6,4] [] [] t148378 = true := by
  decide +kernel
def t148377 : CertTree := (.advance 3 5 t180133)
theorem t148377_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,8,11,0,6,4] [] [] t148377 = true := by
  dsimp only [t148377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180133_ok]
  decide +kernel
def t148376 : CertTree := (.conflictDup 1 4 5 7)
theorem t148376_ok : checkTreeNode 12 85 12 [2,1,11,5,7,9,8,0,0,6,4] [] [] t148376 = true := by
  decide +kernel
def t148375 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148375_ok : checkTreeNode 12 85 12 [2,1,0,5,7,9,8,0,0,6,4] [11] [] t148375 = true := by
  decide +kernel
def t148374 : CertTree := (.conflictDup 3 6 7 9)
theorem t148374_ok : checkTreeNode 12 85 12 [2,1,0,5,7,8,0,9,11,6,4] [] [] t148374 = true := by
  decide +kernel
def t148373 : CertTree := (.conflictDup 3 6 6 8)
theorem t148373_ok : checkTreeNode 12 85 12 [2,1,0,5,7,8,11,9,0,6,4] [] [] t148373 = true := by
  decide +kernel
def t148372 : CertTree := (.conflictDup 1 3 3 5)
theorem t148372_ok : checkTreeNode 12 85 12 [2,1,11,5,7,8,0,9,0,6,4] [] [] t148372 = true := by
  decide +kernel
def t148371 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148371_ok : checkTreeNode 12 85 12 [2,1,0,5,7,8,0,9,0,6,4] [11] [] t148371 = true := by
  decide +kernel
def t148370 : CertTree := (.conflictDup 5 7 8 10)
theorem t148370_ok : checkTreeNode 12 85 12 [2,1,0,5,7,8,9,0,11,6,4] [] [] t148370 = true := by
  decide +kernel
def t148369 : CertTree := (.conflictDup 3 6 6 8)
theorem t148369_ok : checkTreeNode 12 85 12 [2,1,0,5,7,8,9,11,0,6,4] [] [] t148369 = true := by
  decide +kernel
def t148368 : CertTree := (.conflictDup 1 4 5 7)
theorem t148368_ok : checkTreeNode 12 85 12 [2,1,11,5,7,8,9,0,0,6,4] [] [] t148368 = true := by
  decide +kernel
def t148367 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148367_ok : checkTreeNode 12 85 12 [2,1,0,5,7,8,9,0,0,6,4] [11] [] t148367 = true := by
  decide +kernel
def t108882 : CertTree := (.branch false t148511 [(2,t148512),(4,t148513),(8,t148514)])
theorem t108882_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,8,7,0,6,4] [] [] t108882 = true := by
  dsimp only [t108882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148511_ok,t148512_ok,t148513_ok,t148514_ok]
  decide +kernel
def t108881 : CertTree := (.branch false t148507 [(2,t148508),(5,t148509),(8,t148510)])
theorem t108881_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,8,7,0,6,4] [] [] t108881 = true := by
  dsimp only [t108881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148507_ok,t148508_ok,t148509_ok,t148510_ok]
  decide +kernel
def t108880 : CertTree := (.branch false t148503 [(2,t148504),(4,t148505),(6,t148506)])
theorem t108880_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,0,7,9,6,4] [] [] t108880 = true := by
  dsimp only [t108880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148503_ok,t148504_ok,t148505_ok,t148506_ok]
  decide +kernel
def t108879 : CertTree := (.branch false t148499 [(2,t148500),(4,t148501),(8,t148502)])
theorem t108879_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,9,7,0,6,4] [] [] t108879 = true := by
  dsimp only [t108879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148499_ok,t148500_ok,t148501_ok,t148502_ok]
  decide +kernel
def t108878 : CertTree := (.branch false t148495 [(2,t148496),(6,t148497),(8,t148498)])
theorem t108878_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,0,7,0,6,4] [] [] t108878 = true := by
  dsimp only [t108878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148495_ok,t148496_ok,t148497_ok,t148498_ok]
  decide +kernel
def t108877 : CertTree := (.branch false t148491 [(2,t148492),(5,t148493),(6,t148494)])
theorem t108877_ok : checkTreeNode 12 85 11 [2,1,0,5,8,0,0,7,9,6,4] [] [] t108877 = true := by
  dsimp only [t108877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148491_ok,t148492_ok,t148493_ok,t148494_ok]
  decide +kernel
def t108876 : CertTree := (.branch false t148487 [(2,t148488),(5,t148489),(8,t148490)])
theorem t108876_ok : checkTreeNode 12 85 11 [2,1,0,5,8,0,9,7,0,6,4] [] [] t108876 = true := by
  dsimp only [t108876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148487_ok,t148488_ok,t148489_ok,t148490_ok]
  decide +kernel
def t108875 : CertTree := (.branch false t148483 [(2,t148484),(6,t148485),(8,t148486)])
theorem t108875_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,0,7,0,6,4] [] [] t108875 = true := by
  dsimp only [t108875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148483_ok,t148484_ok,t148485_ok,t148486_ok]
  decide +kernel
def t108874 : CertTree := (.branch false t148479 [(2,t148480),(4,t148481),(5,t148482)])
theorem t108874_ok : checkTreeNode 12 85 11 [2,1,0,5,0,0,7,9,8,6,4] [] [] t108874 = true := by
  dsimp only [t108874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148479_ok,t148480_ok,t148481_ok,t148482_ok]
  decide +kernel
def t108873 : CertTree := (.branch false t148475 [(2,t148476),(4,t148477),(7,t148478)])
theorem t108873_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,7,0,8,6,4] [] [] t108873 = true := by
  dsimp only [t108873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148475_ok,t148476_ok,t148477_ok,t148478_ok]
  decide +kernel
def t108872 : CertTree := (.branch false t148471 [(2,t148472),(4,t148473),(8,t148474)])
theorem t108872_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,7,8,0,6,4] [] [] t108872 = true := by
  dsimp only [t108872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148471_ok,t148472_ok,t148473_ok,t148474_ok]
  decide +kernel
def t108871 : CertTree := (.branch false t148467 [(2,t148468),(5,t148469),(8,t148470)])
theorem t108871_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,7,8,0,6,4] [] [] t108871 = true := by
  dsimp only [t108871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148467_ok,t148468_ok,t148469_ok,t148470_ok]
  decide +kernel
def t108870 : CertTree := (.branch false t148463 [(2,t148464),(4,t148465),(8,t148466)])
theorem t108870_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,7,9,0,6,4] [] [] t108870 = true := by
  dsimp only [t108870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148463_ok,t148464_ok,t148465_ok,t148466_ok]
  decide +kernel
def t108869 : CertTree := (.branch false t148459 [(2,t148460),(7,t148461),(8,t148462)])
theorem t108869_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,7,0,0,6,4] [] [] t108869 = true := by
  dsimp only [t108869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148459_ok,t148460_ok,t148461_ok,t148462_ok]
  decide +kernel
def t108868 : CertTree := (.branch false t148455 [(2,t148456),(5,t148457),(7,t148458)])
theorem t108868_ok : checkTreeNode 12 85 11 [2,1,0,5,8,0,7,0,9,6,4] [] [] t108868 = true := by
  dsimp only [t108868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148455_ok,t148456_ok,t148457_ok,t148458_ok]
  decide +kernel
def t108867 : CertTree := (.branch false t148451 [(2,t148452),(5,t148453),(8,t148454)])
theorem t108867_ok : checkTreeNode 12 85 11 [2,1,0,5,8,0,7,9,0,6,4] [] [] t108867 = true := by
  dsimp only [t108867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148451_ok,t148452_ok,t148453_ok,t148454_ok]
  decide +kernel
def t108866 : CertTree := (.branch false t148447 [(2,t148448),(7,t148449),(8,t148450)])
theorem t108866_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,7,0,0,6,4] [] [] t108866 = true := by
  dsimp only [t108866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148447_ok,t148448_ok,t148449_ok,t148450_ok]
  decide +kernel
def t108865 : CertTree := (.branch false t148443 [(2,t148444),(4,t148445),(6,t148446)])
theorem t108865_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,0,9,8,6,4] [] [] t108865 = true := by
  dsimp only [t108865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148443_ok,t148444_ok,t148445_ok,t148446_ok]
  decide +kernel
def t108864 : CertTree := (.branch false t148439 [(2,t148440),(4,t148441),(7,t148442)])
theorem t108864_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,9,0,8,6,4] [] [] t108864 = true := by
  dsimp only [t108864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148439_ok,t148440_ok,t148441_ok,t148442_ok]
  decide +kernel
def t108863 : CertTree := (.branch false t148435 [(2,t148436),(4,t148437),(6,t148438)])
theorem t108863_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,0,8,9,6,4] [] [] t108863 = true := by
  dsimp only [t108863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148435_ok,t148436_ok,t148437_ok,t148438_ok]
  decide +kernel
def t108862 : CertTree := (.branch false t148431 [(2,t148432),(4,t148433),(8,t148434)])
theorem t108862_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,9,8,0,6,4] [] [] t108862 = true := by
  dsimp only [t108862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148431_ok,t148432_ok,t148433_ok,t148434_ok]
  decide +kernel
def t108861 : CertTree := (.branch false t148427 [(2,t148428),(6,t148429),(8,t148430)])
theorem t108861_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,0,8,0,6,4] [] [] t108861 = true := by
  dsimp only [t108861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148427_ok,t148428_ok,t148429_ok,t148430_ok]
  decide +kernel
def t108860 : CertTree := (.branch false t148423 [(2,t148424),(4,t148425),(8,t148426)])
theorem t108860_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,8,9,0,6,4] [] [] t108860 = true := by
  dsimp only [t108860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148423_ok,t148424_ok,t148425_ok,t148426_ok]
  decide +kernel
def t108859 : CertTree := (.branch false t148419 [(2,t148420),(7,t148421),(8,t148422)])
theorem t108859_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,8,0,0,6,4] [] [] t108859 = true := by
  dsimp only [t108859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148419_ok,t148420_ok,t148421_ok,t148422_ok]
  decide +kernel
def t108858 : CertTree := (.branch false t148415 [(2,t148416),(6,t148417),(8,t148418)])
theorem t108858_ok : checkTreeNode 12 85 11 [2,1,0,5,8,7,0,9,0,6,4] [] [] t108858 = true := by
  dsimp only [t108858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148415_ok,t148416_ok,t148417_ok,t148418_ok]
  decide +kernel
def t108857 : CertTree := (.branch false t148411 [(2,t148412),(7,t148413),(8,t148414)])
theorem t108857_ok : checkTreeNode 12 85 11 [2,1,0,5,8,7,9,0,0,6,4] [] [] t108857 = true := by
  dsimp only [t108857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148411_ok,t148412_ok,t148413_ok,t148414_ok]
  decide +kernel
def t108856 : CertTree := (.branch false t148407 [(2,t148408),(5,t148409),(6,t148410)])
theorem t108856_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,0,9,8,6,4] [] [] t108856 = true := by
  dsimp only [t108856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148407_ok,t148408_ok,t148409_ok,t148410_ok]
  decide +kernel
def t108855 : CertTree := (.branch false t148403 [(2,t148404),(5,t148405),(7,t148406)])
theorem t108855_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,9,0,8,6,4] [] [] t108855 = true := by
  dsimp only [t108855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148403_ok,t148404_ok,t148405_ok,t148406_ok]
  decide +kernel
def t108854 : CertTree := (.branch false t148399 [(2,t148400),(6,t148401),(7,t148402)])
theorem t108854_ok : checkTreeNode 12 85 11 [2,1,0,5,7,9,0,0,8,6,4] [] [] t108854 = true := by
  dsimp only [t108854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148399_ok,t148400_ok,t148401_ok,t148402_ok]
  decide +kernel
def t108853 : CertTree := (.branch false t148395 [(2,t148396),(5,t148397),(6,t148398)])
theorem t108853_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,0,8,9,6,4] [] [] t108853 = true := by
  dsimp only [t108853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148395_ok,t148396_ok,t148397_ok,t148398_ok]
  decide +kernel
def t108852 : CertTree := (.branch false t148391 [(2,t148392),(5,t148393),(8,t148394)])
theorem t108852_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,9,8,0,6,4] [] [] t108852 = true := by
  dsimp only [t108852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148391_ok,t148392_ok,t148393_ok,t148394_ok]
  decide +kernel
def t108851 : CertTree := (.branch false t148387 [(2,t148388),(6,t148389),(8,t148390)])
theorem t108851_ok : checkTreeNode 12 85 11 [2,1,0,5,7,9,0,8,0,6,4] [] [] t108851 = true := by
  dsimp only [t108851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148387_ok,t148388_ok,t148389_ok,t148390_ok]
  decide +kernel
def t108850 : CertTree := (.branch false t148383 [(2,t148384),(5,t148385),(7,t148386)])
theorem t108850_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,8,0,9,6,4] [] [] t108850 = true := by
  dsimp only [t108850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148383_ok,t148384_ok,t148385_ok,t148386_ok]
  decide +kernel
def t108849 : CertTree := (.branch false t148379 [(2,t148380),(5,t148381),(8,t148382)])
theorem t108849_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,8,9,0,6,4] [] [] t108849 = true := by
  dsimp only [t108849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148379_ok,t148380_ok,t148381_ok,t148382_ok]
  decide +kernel
def t108848 : CertTree := (.branch false t148375 [(2,t148376),(7,t148377),(8,t148378)])
theorem t108848_ok : checkTreeNode 12 85 11 [2,1,0,5,7,9,8,0,0,6,4] [] [] t108848 = true := by
  dsimp only [t108848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148375_ok,t148376_ok,t148377_ok,t148378_ok]
  decide +kernel
def t108847 : CertTree := (.branch false t148371 [(2,t148372),(6,t148373),(8,t148374)])
theorem t108847_ok : checkTreeNode 12 85 11 [2,1,0,5,7,8,0,9,0,6,4] [] [] t108847 = true := by
  dsimp only [t108847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148371_ok,t148372_ok,t148373_ok,t148374_ok]
  decide +kernel
def t108846 : CertTree := (.branch false t148367 [(2,t148368),(7,t148369),(8,t148370)])
theorem t108846_ok : checkTreeNode 12 85 11 [2,1,0,5,7,8,9,0,0,6,4] [] [] t108846 = true := by
  dsimp only [t108846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148367_ok,t148368_ok,t148369_ok,t148370_ok]
  decide +kernel
def t70876 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t70876_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,9,7,8,6,4] [] [] t70876 = true := by
  decide +kernel
def t70875 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t70875_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,0,7,8,6,4] [] [] t70875 = true := by
  decide +kernel
def t70874 : CertTree := (.conflictDup 3 5 8 10)
theorem t70874_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,0,7,8,6,4] [] [] t70874 = true := by
  decide +kernel
def t70873 : CertTree := (.conflictDup 1 3 9 11)
theorem t70873_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,0,7,8,6,4] [] [] t70873 = true := by
  decide +kernel
def t70872 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t70872_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,0,7,8,6,4] [9] [] t70872 = true := by
  decide +kernel
def t70871 : CertTree := (.conflictDup 6 8 8 10)
theorem t70871_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,7,9,6,4] [] [] t70871 = true := by
  decide +kernel
def t70870 : CertTree := (.advance 9 11 t108882)
theorem t70870_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,8,7,0,6,4] [] [] t70870 = true := by
  dsimp only [t70870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108882_ok]
  decide +kernel
def t70869 : CertTree := (.advance 9 11 t108881)
theorem t70869_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,8,7,0,6,4] [] [] t70869 = true := by
  dsimp only [t70869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108881_ok]
  decide +kernel
def t70868 : CertTree := (.conflictDup 1 3 9 11)
theorem t70868_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,8,7,0,6,4] [] [] t70868 = true := by
  decide +kernel
def t70867 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70867_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,7,0,6,4] [9] [] t70867 = true := by
  decide +kernel
def t70866 : CertTree := (.advance 9 11 t108880)
theorem t70866_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,7,9,6,4] [] [] t70866 = true := by
  dsimp only [t70866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108880_ok]
  decide +kernel
def t70865 : CertTree := (.advance 9 11 t108879)
theorem t70865_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,9,7,0,6,4] [] [] t70865 = true := by
  dsimp only [t70865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108879_ok]
  decide +kernel
def t70864 : CertTree := (.advance 9 11 t108878)
theorem t70864_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,0,7,0,6,4] [] [] t70864 = true := by
  dsimp only [t70864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108878_ok]
  decide +kernel
def t70863 : CertTree := (.conflictDup 1 3 9 11)
theorem t70863_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,0,7,0,6,4] [] [] t70863 = true := by
  decide +kernel
def t70862 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70862_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,7,0,6,4] [9] [] t70862 = true := by
  decide +kernel
def t70861 : CertTree := (.advance 9 11 t108877)
theorem t70861_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,0,7,9,6,4] [] [] t70861 = true := by
  dsimp only [t70861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108877_ok]
  decide +kernel
def t70860 : CertTree := (.advance 9 11 t108876)
theorem t70860_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,9,7,0,6,4] [] [] t70860 = true := by
  dsimp only [t70860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108876_ok]
  decide +kernel
def t70859 : CertTree := (.advance 9 11 t108875)
theorem t70859_ok : checkTreeNode 12 85 10 [2,1,0,5,8,9,0,7,0,6,4] [] [] t70859 = true := by
  dsimp only [t70859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108875_ok]
  decide +kernel
def t70858 : CertTree := (.conflictDup 1 3 9 11)
theorem t70858_ok : checkTreeNode 12 85 10 [2,1,9,5,8,0,0,7,0,6,4] [] [] t70858 = true := by
  decide +kernel
def t70857 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t70857_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,0,7,0,6,4] [9] [] t70857 = true := by
  decide +kernel
def t70856 : CertTree := (.advance 9 11 t108874)
theorem t70856_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,9,8,6,4] [] [] t70856 = true := by
  dsimp only [t70856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108874_ok]
  decide +kernel
def t70855 : CertTree := (.advance 9 11 t108873)
theorem t70855_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,7,0,8,6,4] [] [] t70855 = true := by
  dsimp only [t70855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108873_ok]
  decide +kernel
def t70854 : CertTree := (.conflictDup 3 5 8 10)
theorem t70854_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,7,0,8,6,4] [] [] t70854 = true := by
  decide +kernel
def t70853 : CertTree := (.conflictDup 1 3 9 11)
theorem t70853_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,7,0,8,6,4] [] [] t70853 = true := by
  decide +kernel
def t70852 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70852_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,0,8,6,4] [9] [] t70852 = true := by
  decide +kernel
def t70851 : CertTree := (.conflictDup 6 8 8 10)
theorem t70851_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,8,9,6,4] [] [] t70851 = true := by
  decide +kernel
def t70850 : CertTree := (.advance 9 11 t108872)
theorem t70850_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,7,8,0,6,4] [] [] t70850 = true := by
  dsimp only [t70850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108872_ok]
  decide +kernel
def t70849 : CertTree := (.advance 9 11 t108871)
theorem t70849_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,7,8,0,6,4] [] [] t70849 = true := by
  dsimp only [t70849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108871_ok]
  decide +kernel
def t70848 : CertTree := (.conflictDup 1 3 9 11)
theorem t70848_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,7,8,0,6,4] [] [] t70848 = true := by
  decide +kernel
def t70847 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70847_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,8,0,6,4] [9] [] t70847 = true := by
  decide +kernel
def t70846 : CertTree := (.conflictDup 5 7 8 10)
theorem t70846_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,0,9,6,4] [] [] t70846 = true := by
  decide +kernel
def t70845 : CertTree := (.advance 9 11 t108870)
theorem t70845_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,9,0,6,4] [] [] t70845 = true := by
  dsimp only [t70845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108870_ok]
  decide +kernel
def t70844 : CertTree := (.advance 9 11 t108869)
theorem t70844_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,7,0,0,6,4] [] [] t70844 = true := by
  dsimp only [t70844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108869_ok]
  decide +kernel
def t70843 : CertTree := (.conflictDup 1 3 9 11)
theorem t70843_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,7,0,0,6,4] [] [] t70843 = true := by
  decide +kernel
def t70842 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70842_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,0,0,6,4] [9] [] t70842 = true := by
  decide +kernel
def t70841 : CertTree := (.advance 9 11 t108868)
theorem t70841_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,7,0,9,6,4] [] [] t70841 = true := by
  dsimp only [t70841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108868_ok]
  decide +kernel
def t70840 : CertTree := (.advance 9 11 t108867)
theorem t70840_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,7,9,0,6,4] [] [] t70840 = true := by
  dsimp only [t70840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108867_ok]
  decide +kernel
def t70839 : CertTree := (.advance 9 11 t108866)
theorem t70839_ok : checkTreeNode 12 85 10 [2,1,0,5,8,9,7,0,0,6,4] [] [] t70839 = true := by
  dsimp only [t70839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108866_ok]
  decide +kernel
def t70838 : CertTree := (.conflictDup 1 3 9 11)
theorem t70838_ok : checkTreeNode 12 85 10 [2,1,9,5,8,0,7,0,0,6,4] [] [] t70838 = true := by
  decide +kernel
def t70837 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t70837_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,7,0,0,6,4] [9] [] t70837 = true := by
  decide +kernel
def t70836 : CertTree := (.advance 9 11 t108865)
theorem t70836_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,9,8,6,4] [] [] t70836 = true := by
  dsimp only [t70836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108865_ok]
  decide +kernel
def t70835 : CertTree := (.advance 9 11 t108864)
theorem t70835_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,9,0,8,6,4] [] [] t70835 = true := by
  dsimp only [t70835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108864_ok]
  decide +kernel
def t70834 : CertTree := (.conflictDup 3 5 8 10)
theorem t70834_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,0,0,8,6,4] [] [] t70834 = true := by
  decide +kernel
def t70833 : CertTree := (.conflictDup 1 3 9 11)
theorem t70833_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,0,0,8,6,4] [] [] t70833 = true := by
  decide +kernel
def t70832 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70832_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,0,8,6,4] [9] [] t70832 = true := by
  decide +kernel
def t70831 : CertTree := (.advance 9 11 t108863)
theorem t70831_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,8,9,6,4] [] [] t70831 = true := by
  dsimp only [t70831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108863_ok]
  decide +kernel
def t70830 : CertTree := (.advance 9 11 t108862)
theorem t70830_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,9,8,0,6,4] [] [] t70830 = true := by
  dsimp only [t70830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108862_ok]
  decide +kernel
def t70829 : CertTree := (.advance 9 11 t108861)
theorem t70829_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,0,8,0,6,4] [] [] t70829 = true := by
  dsimp only [t70829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108861_ok]
  decide +kernel
def t70828 : CertTree := (.conflictDup 1 3 9 11)
theorem t70828_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,0,8,0,6,4] [] [] t70828 = true := by
  decide +kernel
def t70827 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70827_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,8,0,6,4] [9] [] t70827 = true := by
  decide +kernel
def t70826 : CertTree := (.conflictDup 5 7 8 10)
theorem t70826_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,0,9,6,4] [] [] t70826 = true := by
  decide +kernel
def t70825 : CertTree := (.advance 9 11 t108860)
theorem t70825_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,9,0,6,4] [] [] t70825 = true := by
  dsimp only [t70825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108860_ok]
  decide +kernel
def t70824 : CertTree := (.advance 9 11 t108859)
theorem t70824_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,8,0,0,6,4] [] [] t70824 = true := by
  dsimp only [t70824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108859_ok]
  decide +kernel
def t70823 : CertTree := (.conflictDup 1 3 9 11)
theorem t70823_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,8,0,0,6,4] [] [] t70823 = true := by
  decide +kernel
def t70822 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70822_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,0,0,6,4] [9] [] t70822 = true := by
  decide +kernel
def t70821 : CertTree := (.conflictDup 4 6 8 10)
theorem t70821_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,0,9,6,4] [] [] t70821 = true := by
  decide +kernel
def t70820 : CertTree := (.advance 9 11 t108858)
theorem t70820_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,9,0,6,4] [] [] t70820 = true := by
  dsimp only [t70820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108858_ok]
  decide +kernel
def t70819 : CertTree := (.advance 9 11 t108857)
theorem t70819_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,9,0,0,6,4] [] [] t70819 = true := by
  dsimp only [t70819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108857_ok]
  decide +kernel
def t70818 : CertTree := (.conflictDup 1 3 9 11)
theorem t70818_ok : checkTreeNode 12 85 10 [2,1,9,5,8,7,0,0,0,6,4] [] [] t70818 = true := by
  decide +kernel
def t70817 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t70817_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,0,0,6,4] [9] [] t70817 = true := by
  decide +kernel
def t70816 : CertTree := (.advance 9 11 t108856)
theorem t70816_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,0,9,8,6,4] [] [] t70816 = true := by
  dsimp only [t70816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108856_ok]
  decide +kernel
def t70815 : CertTree := (.advance 9 11 t108855)
theorem t70815_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,9,0,8,6,4] [] [] t70815 = true := by
  dsimp only [t70815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108855_ok]
  decide +kernel
def t70814 : CertTree := (.advance 9 11 t108854)
theorem t70814_ok : checkTreeNode 12 85 10 [2,1,0,5,7,9,0,0,8,6,4] [] [] t70814 = true := by
  dsimp only [t70814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108854_ok]
  decide +kernel
def t70813 : CertTree := (.conflictDup 1 3 9 11)
theorem t70813_ok : checkTreeNode 12 85 10 [2,1,9,5,7,0,0,0,8,6,4] [] [] t70813 = true := by
  decide +kernel
def t70812 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t70812_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,0,0,8,6,4] [9] [] t70812 = true := by
  decide +kernel
def t70811 : CertTree := (.advance 9 11 t108853)
theorem t70811_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,0,8,9,6,4] [] [] t70811 = true := by
  dsimp only [t70811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108853_ok]
  decide +kernel
def t70810 : CertTree := (.advance 9 11 t108852)
theorem t70810_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,9,8,0,6,4] [] [] t70810 = true := by
  dsimp only [t70810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108852_ok]
  decide +kernel
def t70809 : CertTree := (.advance 9 11 t108851)
theorem t70809_ok : checkTreeNode 12 85 10 [2,1,0,5,7,9,0,8,0,6,4] [] [] t70809 = true := by
  dsimp only [t70809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108851_ok]
  decide +kernel
def t70808 : CertTree := (.conflictDup 1 3 9 11)
theorem t70808_ok : checkTreeNode 12 85 10 [2,1,9,5,7,0,0,8,0,6,4] [] [] t70808 = true := by
  decide +kernel
def t70807 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t70807_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,0,8,0,6,4] [9] [] t70807 = true := by
  decide +kernel
def t70806 : CertTree := (.advance 9 11 t108850)
theorem t70806_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,8,0,9,6,4] [] [] t70806 = true := by
  dsimp only [t70806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108850_ok]
  decide +kernel
def t70805 : CertTree := (.advance 9 11 t108849)
theorem t70805_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,8,9,0,6,4] [] [] t70805 = true := by
  dsimp only [t70805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108849_ok]
  decide +kernel
def t70804 : CertTree := (.advance 9 11 t108848)
theorem t70804_ok : checkTreeNode 12 85 10 [2,1,0,5,7,9,8,0,0,6,4] [] [] t70804 = true := by
  dsimp only [t70804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108848_ok]
  decide +kernel
def t70803 : CertTree := (.conflictDup 1 3 9 11)
theorem t70803_ok : checkTreeNode 12 85 10 [2,1,9,5,7,0,8,0,0,6,4] [] [] t70803 = true := by
  decide +kernel
def t70802 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t70802_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,8,0,0,6,4] [9] [] t70802 = true := by
  decide +kernel
def t70801 : CertTree := (.conflictDup 4 6 8 10)
theorem t70801_ok : checkTreeNode 12 85 10 [2,1,0,5,7,8,0,0,9,6,4] [] [] t70801 = true := by
  decide +kernel
def t70800 : CertTree := (.advance 9 11 t108847)
theorem t70800_ok : checkTreeNode 12 85 10 [2,1,0,5,7,8,0,9,0,6,4] [] [] t70800 = true := by
  dsimp only [t70800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108847_ok]
  decide +kernel
def t70799 : CertTree := (.advance 9 11 t108846)
theorem t70799_ok : checkTreeNode 12 85 10 [2,1,0,5,7,8,9,0,0,6,4] [] [] t70799 = true := by
  dsimp only [t70799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108846_ok]
  decide +kernel
def t70798 : CertTree := (.conflictDup 1 3 9 11)
theorem t70798_ok : checkTreeNode 12 85 10 [2,1,9,5,7,8,0,0,0,6,4] [] [] t70798 = true := by
  decide +kernel
def t70797 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t70797_ok : checkTreeNode 12 85 10 [2,1,0,5,7,8,0,0,0,6,4] [9] [] t70797 = true := by
  decide +kernel
def t38079 : CertTree := (.branch false t70872 [(2,t70873),(4,t70874),(5,t70875),(6,t70876)])
theorem t38079_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,7,8,6,4] [] [] t38079 = true := by
  dsimp only [t38079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70872_ok,t70873_ok,t70874_ok,t70875_ok,t70876_ok]
  decide +kernel
def t38078 : CertTree := (.branch false t70867 [(2,t70868),(4,t70869),(5,t70870),(8,t70871)])
theorem t38078_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,8,7,0,6,4] [] [] t38078 = true := by
  dsimp only [t38078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70867_ok,t70868_ok,t70869_ok,t70870_ok,t70871_ok]
  decide +kernel
def t38077 : CertTree := (.branch false t70862 [(2,t70863),(4,t70864),(6,t70865),(8,t70866)])
theorem t38077_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,0,7,0,6,4] [] [] t38077 = true := by
  dsimp only [t38077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70862_ok,t70863_ok,t70864_ok,t70865_ok,t70866_ok]
  decide +kernel
def t38076 : CertTree := (.branch false t70857 [(2,t70858),(5,t70859),(6,t70860),(8,t70861)])
theorem t38076_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,0,7,0,6,4] [] [] t38076 = true := by
  dsimp only [t38076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70857_ok,t70858_ok,t70859_ok,t70860_ok,t70861_ok]
  decide +kernel
def t38075 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t38075_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,0,7,0,6,4] [] [] t38075 = true := by
  decide +kernel
def t38074 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t38074_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,7,0,6,4] [8] [] t38074 = true := by
  decide +kernel
def t38073 : CertTree := (.branch false t70852 [(2,t70853),(4,t70854),(5,t70855),(7,t70856)])
theorem t38073_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,0,8,6,4] [] [] t38073 = true := by
  dsimp only [t38073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70852_ok,t70853_ok,t70854_ok,t70855_ok,t70856_ok]
  decide +kernel
def t38072 : CertTree := (.branch false t70847 [(2,t70848),(4,t70849),(5,t70850),(8,t70851)])
theorem t38072_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,8,0,6,4] [] [] t38072 = true := by
  dsimp only [t38072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70847_ok,t70848_ok,t70849_ok,t70850_ok,t70851_ok]
  decide +kernel
def t38071 : CertTree := (.branch false t70842 [(2,t70843),(4,t70844),(7,t70845),(8,t70846)])
theorem t38071_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,7,0,0,6,4] [] [] t38071 = true := by
  dsimp only [t38071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70842_ok,t70843_ok,t70844_ok,t70845_ok,t70846_ok]
  decide +kernel
def t38070 : CertTree := (.branch false t70837 [(2,t70838),(5,t70839),(7,t70840),(8,t70841)])
theorem t38070_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,7,0,0,6,4] [] [] t38070 = true := by
  dsimp only [t38070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70837_ok,t70838_ok,t70839_ok,t70840_ok,t70841_ok]
  decide +kernel
def t38069 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t38069_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,7,0,0,6,4] [] [] t38069 = true := by
  decide +kernel
def t38068 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t38068_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,0,0,6,4] [8] [] t38068 = true := by
  decide +kernel
def t38067 : CertTree := (.branch false t70832 [(2,t70833),(4,t70834),(6,t70835),(7,t70836)])
theorem t38067_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,0,8,6,4] [] [] t38067 = true := by
  dsimp only [t38067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70832_ok,t70833_ok,t70834_ok,t70835_ok,t70836_ok]
  decide +kernel
def t38066 : CertTree := (.branch false t70827 [(2,t70828),(4,t70829),(6,t70830),(8,t70831)])
theorem t38066_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,8,0,6,4] [] [] t38066 = true := by
  dsimp only [t38066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70827_ok,t70828_ok,t70829_ok,t70830_ok,t70831_ok]
  decide +kernel
def t38065 : CertTree := (.branch false t70822 [(2,t70823),(4,t70824),(7,t70825),(8,t70826)])
theorem t38065_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,8,0,0,6,4] [] [] t38065 = true := by
  dsimp only [t38065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70822_ok,t70823_ok,t70824_ok,t70825_ok,t70826_ok]
  decide +kernel
def t38064 : CertTree := (.branch false t70817 [(2,t70818),(6,t70819),(7,t70820),(8,t70821)])
theorem t38064_ok : checkTreeNode 12 85 9 [2,1,0,5,8,7,0,0,0,6,4] [] [] t38064 = true := by
  dsimp only [t38064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70817_ok,t70818_ok,t70819_ok,t70820_ok,t70821_ok]
  decide +kernel
def t38063 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t38063_ok : checkTreeNode 12 85 9 [2,1,8,5,0,7,0,0,0,6,4] [] [] t38063 = true := by
  decide +kernel
def t38062 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t38062_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,0,0,6,4] [8] [] t38062 = true := by
  decide +kernel
def t38061 : CertTree := (.branch false t70812 [(2,t70813),(5,t70814),(6,t70815),(7,t70816)])
theorem t38061_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,0,8,6,4] [] [] t38061 = true := by
  dsimp only [t38061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70812_ok,t70813_ok,t70814_ok,t70815_ok,t70816_ok]
  decide +kernel
def t38060 : CertTree := (.branch false t70807 [(2,t70808),(5,t70809),(6,t70810),(8,t70811)])
theorem t38060_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,8,0,6,4] [] [] t38060 = true := by
  dsimp only [t38060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70807_ok,t70808_ok,t70809_ok,t70810_ok,t70811_ok]
  decide +kernel
def t38059 : CertTree := (.branch false t70802 [(2,t70803),(5,t70804),(7,t70805),(8,t70806)])
theorem t38059_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,8,0,0,6,4] [] [] t38059 = true := by
  dsimp only [t38059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70802_ok,t70803_ok,t70804_ok,t70805_ok,t70806_ok]
  decide +kernel
def t38058 : CertTree := (.branch false t70797 [(2,t70798),(6,t70799),(7,t70800),(8,t70801)])
theorem t38058_ok : checkTreeNode 12 85 9 [2,1,0,5,7,8,0,0,0,6,4] [] [] t38058 = true := by
  dsimp only [t38058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70797_ok,t70798_ok,t70799_ok,t70800_ok,t70801_ok]
  decide +kernel
def t38057 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t38057_ok : checkTreeNode 12 85 9 [2,1,8,5,7,0,0,0,0,6,4] [] [] t38057 = true := by
  decide +kernel
def t38056 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t38056_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,0,0,6,4] [8] [] t38056 = true := by
  decide +kernel
def t19083 : CertTree := (.branch false t38074 [(2,t38075),(4,t38076),(5,t38077),(6,t38078),(8,t38079)])
theorem t19083_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,7,0,6,4] [] [] t19083 = true := by
  dsimp only [t19083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38074_ok,t38075_ok,t38076_ok,t38077_ok,t38078_ok,t38079_ok]
  decide +kernel
def t19082 : CertTree := (.branch false t38068 [(2,t38069),(4,t38070),(5,t38071),(7,t38072),(8,t38073)])
theorem t19082_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,7,0,0,6,4] [] [] t19082 = true := by
  dsimp only [t19082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38068_ok,t38069_ok,t38070_ok,t38071_ok,t38072_ok,t38073_ok]
  decide +kernel
def t19081 : CertTree := (.branch false t38062 [(2,t38063),(4,t38064),(6,t38065),(7,t38066),(8,t38067)])
theorem t19081_ok : checkTreeNode 12 85 8 [2,1,0,5,0,7,0,0,0,6,4] [] [] t19081 = true := by
  dsimp only [t19081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38062_ok,t38063_ok,t38064_ok,t38065_ok,t38066_ok,t38067_ok]
  decide +kernel
def t19080 : CertTree := (.branch false t38056 [(2,t38057),(5,t38058),(6,t38059),(7,t38060),(8,t38061)])
theorem t19080_ok : checkTreeNode 12 85 8 [2,1,0,5,7,0,0,0,0,6,4] [] [] t19080 = true := by
  dsimp only [t19080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38056_ok,t38057_ok,t38058_ok,t38059_ok,t38060_ok,t38061_ok]
  decide +kernel
end Pure12L85
