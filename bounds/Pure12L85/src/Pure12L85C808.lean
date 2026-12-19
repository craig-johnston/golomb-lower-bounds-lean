import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210472 : CertTree := (.conflictDup 0 4 8 11)
theorem t210472_ok : checkTreeNode 12 85 17 [1,3,11,9,10,7,5,13,16,6,2] [] [] t210472 = true := by
  decide +kernel
def t210471 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210471_ok : checkTreeNode 12 85 17 [1,3,11,9,10,7,5,13,0,6,2] [16] [] t210471 = true := by
  decide +kernel
def t209023 : CertTree := (.branch false t210471 [(8,t210472)])
theorem t209023_ok : checkTreeNode 12 85 16 [1,3,11,9,10,7,5,13,0,6,2] [] [] t209023 = true := by
  dsimp only [t209023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210471_ok,t210472_ok]
  decide +kernel
def t204403 : CertTree := (.advance 0 3 t209023)
theorem t204403_ok : checkTreeNode 12 85 15 [1,3,11,9,10,7,5,13,0,6,2] [] [] t204403 = true := by
  dsimp only [t204403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209023_ok]
  decide +kernel
def t193209 : CertTree := (.conflictDup 5 7 8 11)
theorem t193209_ok : checkTreeNode 12 85 14 [1,3,0,11,9,13,5,7,10,6,2] [] [] t193209 = true := by
  decide +kernel
def t193208 : CertTree := (.conflictDup 1 3 8 10)
theorem t193208_ok : checkTreeNode 12 85 14 [1,3,13,11,9,0,5,7,10,6,2] [] [] t193208 = true := by
  decide +kernel
def t193207 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193207_ok : checkTreeNode 12 85 14 [1,3,0,11,9,0,5,7,10,6,2] [13] [] t193207 = true := by
  decide +kernel
def t193206 : CertTree := (.conflictDup 4 6 8 10)
theorem t193206_ok : checkTreeNode 12 85 14 [1,3,0,11,9,10,5,7,13,6,2] [] [] t193206 = true := by
  decide +kernel
def t193205 : CertTree := (.conflictDup 2 4 4 7)
theorem t193205_ok : checkTreeNode 12 85 14 [1,3,13,11,9,10,5,7,0,6,2] [] [] t193205 = true := by
  decide +kernel
def t193204 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193204_ok : checkTreeNode 12 85 14 [1,3,0,11,9,10,5,7,0,6,2] [13] [] t193204 = true := by
  decide +kernel
def t193203 : CertTree := (.conflictDup 3 5 8 10)
theorem t193203_ok : checkTreeNode 12 85 14 [1,3,0,10,9,11,5,7,13,6,2] [] [] t193203 = true := by
  decide +kernel
def t193202 : CertTree := (.conflictDup 2 4 5 8)
theorem t193202_ok : checkTreeNode 12 85 14 [1,3,13,10,9,11,5,7,0,6,2] [] [] t193202 = true := by
  decide +kernel
def t193201 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193201_ok : checkTreeNode 12 85 14 [1,3,0,10,9,11,5,7,0,6,2] [13] [] t193201 = true := by
  decide +kernel
def t193200 : CertTree := (.conflictDup 2 4 8 11)
theorem t193200_ok : checkTreeNode 12 85 14 [1,3,11,10,9,0,5,7,13,6,2] [] [] t193200 = true := by
  decide +kernel
def t193199 : CertTree := (.conflictDup 0 4 5 8)
theorem t193199_ok : checkTreeNode 12 85 14 [1,3,11,10,9,13,5,7,0,6,2] [] [] t193199 = true := by
  decide +kernel
def t193198 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t193198_ok : checkTreeNode 12 85 14 [1,3,11,10,9,0,5,7,0,6,2] [13] [] t193198 = true := by
  decide +kernel
def t193197 : CertTree := (.conflictDup 5 7 8 11)
theorem t193197_ok : checkTreeNode 12 85 14 [1,3,0,9,11,13,5,7,10,6,2] [] [] t193197 = true := by
  decide +kernel
def t193196 : CertTree := (.conflictDup 1 3 8 10)
theorem t193196_ok : checkTreeNode 12 85 14 [1,3,13,9,11,0,5,7,10,6,2] [] [] t193196 = true := by
  decide +kernel
def t193195 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193195_ok : checkTreeNode 12 85 14 [1,3,0,9,11,0,5,7,10,6,2] [13] [] t193195 = true := by
  decide +kernel
def t193194 : CertTree := (.conflictDup 4 6 6 9)
theorem t193194_ok : checkTreeNode 12 85 14 [1,3,0,9,13,10,5,7,11,6,2] [] [] t193194 = true := by
  decide +kernel
def t193193 : CertTree := (.conflictDup 0 3 8 10)
theorem t193193_ok : checkTreeNode 12 85 14 [1,3,13,9,0,10,5,7,11,6,2] [] [] t193193 = true := by
  decide +kernel
def t193192 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193192_ok : checkTreeNode 12 85 14 [1,3,0,9,0,10,5,7,11,6,2] [13] [] t193192 = true := by
  decide +kernel
def t193191 : CertTree := (.conflictDup 4 6 8 11)
theorem t193191_ok : checkTreeNode 12 85 14 [1,3,0,9,11,10,5,7,13,6,2] [] [] t193191 = true := by
  decide +kernel
def t193190 : CertTree := (.conflictDup 2 4 5 8)
theorem t193190_ok : checkTreeNode 12 85 14 [1,3,13,9,11,10,5,7,0,6,2] [] [] t193190 = true := by
  decide +kernel
def t193189 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193189_ok : checkTreeNode 12 85 14 [1,3,0,9,11,10,5,7,0,6,2] [13] [] t193189 = true := by
  decide +kernel
def t193188 : CertTree := (.conflictDup 4 6 8 11)
theorem t193188_ok : checkTreeNode 12 85 14 [1,3,0,9,10,11,5,7,13,6,2] [] [] t193188 = true := by
  decide +kernel
def t193187 : CertTree := (.conflictDup 1 3 5 7)
theorem t193187_ok : checkTreeNode 12 85 14 [1,3,13,9,10,11,5,7,0,6,2] [] [] t193187 = true := by
  decide +kernel
def t193186 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193186_ok : checkTreeNode 12 85 14 [1,3,0,9,10,11,5,7,0,6,2] [13] [] t193186 = true := by
  decide +kernel
def t193185 : CertTree := (.conflictDup 3 5 8 10)
theorem t193185_ok : checkTreeNode 12 85 14 [1,3,11,9,10,0,5,7,13,6,2] [] [] t193185 = true := by
  decide +kernel
def t193184 : CertTree := (.conflictDup 1 4 4 6)
theorem t193184_ok : checkTreeNode 12 85 14 [1,3,11,9,10,13,5,7,0,6,2] [] [] t193184 = true := by
  decide +kernel
def t193183 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t193183_ok : checkTreeNode 12 85 14 [1,3,11,9,10,0,5,7,0,6,2] [13] [] t193183 = true := by
  decide +kernel
def t193182 : CertTree := (.conflictDup 4 6 7 9)
theorem t193182_ok : checkTreeNode 12 85 14 [1,3,0,10,13,7,5,11,9,6,2] [] [] t193182 = true := by
  decide +kernel
def t193181 : CertTree := (.conflictDup 0 3 8 11)
theorem t193181_ok : checkTreeNode 12 85 14 [1,3,13,10,0,7,5,11,9,6,2] [] [] t193181 = true := by
  decide +kernel
def t193180 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193180_ok : checkTreeNode 12 85 14 [1,3,0,10,0,7,5,11,9,6,2] [13] [] t193180 = true := by
  decide +kernel
def t193179 : CertTree := (.conflictDup 3 6 7 10)
theorem t193179_ok : checkTreeNode 12 85 14 [1,3,0,10,11,7,5,13,9,6,2] [] [] t193179 = true := by
  decide +kernel
def t193178 : CertTree := (.conflictDup 0 3 8 11)
theorem t193178_ok : checkTreeNode 12 85 14 [1,3,13,10,11,7,5,0,9,6,2] [] [] t193178 = true := by
  decide +kernel
def t193177 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193177_ok : checkTreeNode 12 85 14 [1,3,0,10,11,7,5,0,9,6,2] [13] [] t193177 = true := by
  decide +kernel
def t193176 : CertTree := (.conflictDup 4 7 7 10)
theorem t193176_ok : checkTreeNode 12 85 14 [1,3,0,11,13,7,5,9,10,6,2] [] [] t193176 = true := by
  decide +kernel
def t193175 : CertTree := (.conflictDup 1 3 8 10)
theorem t193175_ok : checkTreeNode 12 85 14 [1,3,13,11,0,7,5,9,10,6,2] [] [] t193175 = true := by
  decide +kernel
def t193174 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193174_ok : checkTreeNode 12 85 14 [1,3,0,11,0,7,5,9,10,6,2] [13] [] t193174 = true := by
  decide +kernel
def t193173 : CertTree := (.conflictDup 4 6 7 9)
theorem t193173_ok : checkTreeNode 12 85 14 [1,3,0,10,13,7,5,9,11,6,2] [] [] t193173 = true := by
  decide +kernel
def t193172 : CertTree := (.conflictDup 0 3 8 10)
theorem t193172_ok : checkTreeNode 12 85 14 [1,3,13,10,0,7,5,9,11,6,2] [] [] t193172 = true := by
  decide +kernel
def t193171 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193171_ok : checkTreeNode 12 85 14 [1,3,0,10,0,7,5,9,11,6,2] [13] [] t193171 = true := by
  decide +kernel
def t193170 : CertTree := (.conflictDup 4 7 8 11)
theorem t193170_ok : checkTreeNode 12 85 14 [1,3,0,11,9,7,5,10,13,6,2] [] [] t193170 = true := by
  decide +kernel
def t193169 : CertTree := (.conflictDup 1 3 4 6)
theorem t193169_ok : checkTreeNode 12 85 14 [1,3,13,11,9,7,5,10,0,6,2] [] [] t193169 = true := by
  decide +kernel
def t193168 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193168_ok : checkTreeNode 12 85 14 [1,3,0,11,9,7,5,10,0,6,2] [13] [] t193168 = true := by
  decide +kernel
def t193167 : CertTree := (.conflictDup 6 8 8 11)
theorem t193167_ok : checkTreeNode 12 85 14 [1,3,11,9,0,7,5,13,10,6,2] [] [] t193167 = true := by
  decide +kernel
def t193166 : CertTree := (.conflictDup 2 4 4 6)
theorem t193166_ok : checkTreeNode 12 85 14 [1,3,11,9,13,7,5,0,10,6,2] [] [] t193166 = true := by
  decide +kernel
def t193165 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t193165_ok : checkTreeNode 12 85 14 [1,3,11,9,0,7,5,0,10,6,2] [13] [] t193165 = true := by
  decide +kernel
def t193164 : CertTree := (.conflictDup 3 6 7 11)
theorem t193164_ok : checkTreeNode 12 85 14 [1,3,0,9,13,7,5,10,11,6,2] [] [] t193164 = true := by
  decide +kernel
def t193163 : CertTree := (.conflictDup 0 3 8 10)
theorem t193163_ok : checkTreeNode 12 85 14 [1,3,13,9,0,7,5,10,11,6,2] [] [] t193163 = true := by
  decide +kernel
def t193162 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193162_ok : checkTreeNode 12 85 14 [1,3,0,9,0,7,5,10,11,6,2] [13] [] t193162 = true := by
  decide +kernel
def t193161 : CertTree := (.conflictDup 4 7 7 9)
theorem t193161_ok : checkTreeNode 12 85 14 [1,3,0,9,11,7,5,10,13,6,2] [] [] t193161 = true := by
  decide +kernel
def t193160 : CertTree := (.conflictDup 2 4 5 8)
theorem t193160_ok : checkTreeNode 12 85 14 [1,3,13,9,11,7,5,10,0,6,2] [] [] t193160 = true := by
  decide +kernel
def t193159 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193159_ok : checkTreeNode 12 85 14 [1,3,0,9,11,7,5,10,0,6,2] [13] [] t193159 = true := by
  decide +kernel
def t193158 : CertTree := (.conflictDup 3 5 8 10)
theorem t193158_ok : checkTreeNode 12 85 14 [1,3,0,9,10,7,5,11,13,6,2] [] [] t193158 = true := by
  decide +kernel
def t193157 : CertTree := (.conflictDup 1 3 6 8)
theorem t193157_ok : checkTreeNode 12 85 14 [1,3,13,9,10,7,5,11,0,6,2] [] [] t193157 = true := by
  decide +kernel
def t193156 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193156_ok : checkTreeNode 12 85 14 [1,3,0,9,10,7,5,11,0,6,2] [13] [] t193156 = true := by
  decide +kernel
def t193155 : CertTree := (.conflictDup 3 5 8 10)
theorem t193155_ok : checkTreeNode 12 85 14 [1,3,11,9,10,7,5,0,13,6,2] [] [] t193155 = true := by
  decide +kernel
def t193154 : CertTree := (.advance 1 3 t204403)
theorem t193154_ok : checkTreeNode 12 85 14 [1,3,11,9,10,7,5,13,0,6,2] [] [] t193154 = true := by
  dsimp only [t193154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204403_ok]
  decide +kernel
def t193153 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t193153_ok : checkTreeNode 12 85 14 [1,3,11,9,10,7,5,0,0,6,2] [13] [] t193153 = true := by
  decide +kernel
def t170102 : CertTree := (.conflictDup 4 6 8 11)
theorem t170102_ok : checkTreeNode 12 85 13 [1,3,0,6,7,12,11,5,9,8,2] [] [] t170102 = true := by
  decide +kernel
def t170101 : CertTree := (.conflictDup 0 4 7 10)
theorem t170101_ok : checkTreeNode 12 85 13 [1,3,12,6,7,0,11,5,9,8,2] [] [] t170101 = true := by
  decide +kernel
def t170100 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170100_ok : checkTreeNode 12 85 13 [1,3,0,6,7,0,11,5,9,8,2] [12] [] t170100 = true := by
  decide +kernel
def t170099 : CertTree := (.conflictDup 5 7 8 11)
theorem t170099_ok : checkTreeNode 12 85 13 [1,3,0,6,7,12,9,5,11,8,2] [] [] t170099 = true := by
  decide +kernel
def t170098 : CertTree := (.conflictDup 1 4 8 11)
theorem t170098_ok : checkTreeNode 12 85 13 [1,3,12,6,7,0,9,5,11,8,2] [] [] t170098 = true := by
  decide +kernel
def t170097 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170097_ok : checkTreeNode 12 85 13 [1,3,0,6,7,0,9,5,11,8,2] [12] [] t170097 = true := by
  decide +kernel
def t170096 : CertTree := (.conflictDup 5 7 8 10)
theorem t170096_ok : checkTreeNode 12 85 13 [1,3,0,6,7,11,9,5,12,8,2] [] [] t170096 = true := by
  decide +kernel
def t170095 : CertTree := (.conflictDup 2 5 5 8)
theorem t170095_ok : checkTreeNode 12 85 13 [1,3,12,6,7,11,9,5,0,8,2] [] [] t170095 = true := by
  decide +kernel
def t170094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170094_ok : checkTreeNode 12 85 13 [1,3,0,6,7,11,9,5,0,8,2] [12] [] t170094 = true := by
  decide +kernel
def t170061 : CertTree := (.conflictDup 4 6 7 9)
theorem t170061_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,5,12,7,6,2] [] [] t170061 = true := by
  decide +kernel
def t170060 : CertTree := (.conflictDup 1 3 8 11)
theorem t170060_ok : checkTreeNode 12 85 13 [1,3,12,11,10,9,5,0,7,6,2] [] [] t170060 = true := by
  decide +kernel
def t170059 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170059_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,5,0,7,6,2] [12] [] t170059 = true := by
  decide +kernel
def t170058 : CertTree := (.conflictDup 4 7 7 11)
theorem t170058_ok : checkTreeNode 12 85 13 [1,3,0,10,12,9,5,11,7,6,2] [] [] t170058 = true := by
  decide +kernel
def t170057 : CertTree := (.conflictDup 1 3 8 11)
theorem t170057_ok : checkTreeNode 12 85 13 [1,3,12,10,0,9,5,11,7,6,2] [] [] t170057 = true := by
  decide +kernel
def t170056 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170056_ok : checkTreeNode 12 85 13 [1,3,0,10,0,9,5,11,7,6,2] [12] [] t170056 = true := by
  decide +kernel
def t170055 : CertTree := (.conflictDup 4 7 7 10)
theorem t170055_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,5,12,7,6,2] [] [] t170055 = true := by
  decide +kernel
def t170054 : CertTree := (.conflictDup 1 3 8 11)
theorem t170054_ok : checkTreeNode 12 85 13 [1,3,12,10,11,9,5,0,7,6,2] [] [] t170054 = true := by
  decide +kernel
def t170053 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170053_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,5,0,7,6,2] [12] [] t170053 = true := by
  decide +kernel
def t170052 : CertTree := (.conflictDup 4 7 7 11)
theorem t170052_ok : checkTreeNode 12 85 13 [1,3,0,10,9,12,5,11,7,6,2] [] [] t170052 = true := by
  decide +kernel
def t170051 : CertTree := (.conflictDup 1 3 8 11)
theorem t170051_ok : checkTreeNode 12 85 13 [1,3,12,10,9,0,5,11,7,6,2] [] [] t170051 = true := by
  decide +kernel
def t170050 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170050_ok : checkTreeNode 12 85 13 [1,3,0,10,9,0,5,11,7,6,2] [12] [] t170050 = true := by
  decide +kernel
def t170049 : CertTree := (.conflictDup 4 7 7 10)
theorem t170049_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,5,12,7,6,2] [] [] t170049 = true := by
  decide +kernel
def t170048 : CertTree := (.conflictDup 1 3 8 11)
theorem t170048_ok : checkTreeNode 12 85 13 [1,3,12,10,9,11,5,0,7,6,2] [] [] t170048 = true := by
  decide +kernel
def t170047 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170047_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,5,0,7,6,2] [12] [] t170047 = true := by
  decide +kernel
def t170046 : CertTree := (.conflictDup 3 6 6 11)
theorem t170046_ok : checkTreeNode 12 85 13 [1,3,0,9,10,12,5,11,7,6,2] [] [] t170046 = true := by
  decide +kernel
def t170045 : CertTree := (.conflictDup 1 3 8 11)
theorem t170045_ok : checkTreeNode 12 85 13 [1,3,12,9,10,0,5,11,7,6,2] [] [] t170045 = true := by
  decide +kernel
def t170044 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170044_ok : checkTreeNode 12 85 13 [1,3,0,9,10,0,5,11,7,6,2] [12] [] t170044 = true := by
  decide +kernel
def t170043 : CertTree := (.conflictDup 3 5 7 9)
theorem t170043_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,5,12,7,6,2] [] [] t170043 = true := by
  decide +kernel
def t170042 : CertTree := (.conflictDup 1 3 8 11)
theorem t170042_ok : checkTreeNode 12 85 13 [1,3,12,9,10,11,5,0,7,6,2] [] [] t170042 = true := by
  decide +kernel
def t170041 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170041_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,5,0,7,6,2] [12] [] t170041 = true := by
  decide +kernel
def t170040 : CertTree := (.branch false t193207 [(2,t193208),(5,t193209)])
theorem t170040_ok : checkTreeNode 12 85 13 [1,3,0,11,9,0,5,7,10,6,2] [] [] t170040 = true := by
  dsimp only [t170040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193207_ok,t193208_ok,t193209_ok]
  decide +kernel
def t170039 : CertTree := (.branch false t193204 [(2,t193205),(8,t193206)])
theorem t170039_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,5,7,0,6,2] [] [] t170039 = true := by
  dsimp only [t170039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193204_ok,t193205_ok,t193206_ok]
  decide +kernel
def t170038 : CertTree := (.branch false t193201 [(2,t193202),(8,t193203)])
theorem t170038_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,5,7,0,6,2] [] [] t170038 = true := by
  dsimp only [t170038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193201_ok,t193202_ok,t193203_ok]
  decide +kernel
def t170037 : CertTree := (.branch false t193198 [(5,t193199),(8,t193200)])
theorem t170037_ok : checkTreeNode 12 85 13 [1,3,11,10,9,0,5,7,0,6,2] [] [] t170037 = true := by
  dsimp only [t170037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193198_ok,t193199_ok,t193200_ok]
  decide +kernel
def t170036 : CertTree := (.branch false t193195 [(2,t193196),(5,t193197)])
theorem t170036_ok : checkTreeNode 12 85 13 [1,3,0,9,11,0,5,7,10,6,2] [] [] t170036 = true := by
  dsimp only [t170036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193195_ok,t193196_ok,t193197_ok]
  decide +kernel
def t170035 : CertTree := (.branch false t193192 [(2,t193193),(4,t193194)])
theorem t170035_ok : checkTreeNode 12 85 13 [1,3,0,9,0,10,5,7,11,6,2] [] [] t170035 = true := by
  dsimp only [t170035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193192_ok,t193193_ok,t193194_ok]
  decide +kernel
def t170034 : CertTree := (.branch false t193189 [(2,t193190),(8,t193191)])
theorem t170034_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,5,7,0,6,2] [] [] t170034 = true := by
  dsimp only [t170034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193189_ok,t193190_ok,t193191_ok]
  decide +kernel
def t170033 : CertTree := (.branch false t193186 [(2,t193187),(8,t193188)])
theorem t170033_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,5,7,0,6,2] [] [] t170033 = true := by
  dsimp only [t170033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193186_ok,t193187_ok,t193188_ok]
  decide +kernel
def t170032 : CertTree := (.branch false t193183 [(5,t193184),(8,t193185)])
theorem t170032_ok : checkTreeNode 12 85 13 [1,3,11,9,10,0,5,7,0,6,2] [] [] t170032 = true := by
  dsimp only [t170032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193183_ok,t193184_ok,t193185_ok]
  decide +kernel
def t170031 : CertTree := (.branch false t193180 [(2,t193181),(4,t193182)])
theorem t170031_ok : checkTreeNode 12 85 13 [1,3,0,10,0,7,5,11,9,6,2] [] [] t170031 = true := by
  dsimp only [t170031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193180_ok,t193181_ok,t193182_ok]
  decide +kernel
def t170030 : CertTree := (.branch false t193177 [(2,t193178),(7,t193179)])
theorem t170030_ok : checkTreeNode 12 85 13 [1,3,0,10,11,7,5,0,9,6,2] [] [] t170030 = true := by
  dsimp only [t170030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193177_ok,t193178_ok,t193179_ok]
  decide +kernel
def t170029 : CertTree := (.branch false t193174 [(2,t193175),(4,t193176)])
theorem t170029_ok : checkTreeNode 12 85 13 [1,3,0,11,0,7,5,9,10,6,2] [] [] t170029 = true := by
  dsimp only [t170029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193174_ok,t193175_ok,t193176_ok]
  decide +kernel
def t170028 : CertTree := (.branch false t193171 [(2,t193172),(4,t193173)])
theorem t170028_ok : checkTreeNode 12 85 13 [1,3,0,10,0,7,5,9,11,6,2] [] [] t170028 = true := by
  dsimp only [t170028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193171_ok,t193172_ok,t193173_ok]
  decide +kernel
def t170027 : CertTree := (.branch false t193168 [(2,t193169),(8,t193170)])
theorem t170027_ok : checkTreeNode 12 85 13 [1,3,0,11,9,7,5,10,0,6,2] [] [] t170027 = true := by
  dsimp only [t170027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193168_ok,t193169_ok,t193170_ok]
  decide +kernel
def t170026 : CertTree := (.branch false t193165 [(4,t193166),(7,t193167)])
theorem t170026_ok : checkTreeNode 12 85 13 [1,3,11,9,0,7,5,0,10,6,2] [] [] t170026 = true := by
  dsimp only [t170026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193165_ok,t193166_ok,t193167_ok]
  decide +kernel
def t170025 : CertTree := (.branch false t193162 [(2,t193163),(4,t193164)])
theorem t170025_ok : checkTreeNode 12 85 13 [1,3,0,9,0,7,5,10,11,6,2] [] [] t170025 = true := by
  dsimp only [t170025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193162_ok,t193163_ok,t193164_ok]
  decide +kernel
def t170024 : CertTree := (.branch false t193159 [(2,t193160),(8,t193161)])
theorem t170024_ok : checkTreeNode 12 85 13 [1,3,0,9,11,7,5,10,0,6,2] [] [] t170024 = true := by
  dsimp only [t170024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193159_ok,t193160_ok,t193161_ok]
  decide +kernel
def t170023 : CertTree := (.branch false t193156 [(2,t193157),(8,t193158)])
theorem t170023_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,5,11,0,6,2] [] [] t170023 = true := by
  dsimp only [t170023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193156_ok,t193157_ok,t193158_ok]
  decide +kernel
def t170022 : CertTree := (.branch false t193153 [(7,t193154),(8,t193155)])
theorem t170022_ok : checkTreeNode 12 85 13 [1,3,11,9,10,7,5,0,0,6,2] [] [] t170022 = true := by
  dsimp only [t170022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193153_ok,t193154_ok,t193155_ok]
  decide +kernel
def t134922 : CertTree := (.branch false t170100 [(2,t170101),(5,t170102)])
theorem t134922_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,11,5,9,8,2] [] [] t134922 = true := by
  dsimp only [t134922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170100_ok,t170101_ok,t170102_ok]
  decide +kernel
def t134921 : CertTree := (.conflictDup 3 6 7 11)
theorem t134921_ok : checkTreeNode 12 85 12 [1,3,0,6,7,11,0,5,9,8,2] [] [] t134921 = true := by
  decide +kernel
def t134920 : CertTree := (.conflictDup 2 4 8 10)
theorem t134920_ok : checkTreeNode 12 85 12 [1,3,11,6,7,0,0,5,9,8,2] [] [] t134920 = true := by
  decide +kernel
def t134919 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t134919_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,0,5,9,8,2] [11] [] t134919 = true := by
  decide +kernel
def t134918 : CertTree := (.branch false t170097 [(2,t170098),(5,t170099)])
theorem t134918_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,9,5,11,8,2] [] [] t134918 = true := by
  dsimp only [t134918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170097_ok,t170098_ok,t170099_ok]
  decide +kernel
def t134917 : CertTree := (.branch false t170094 [(2,t170095),(8,t170096)])
theorem t134917_ok : checkTreeNode 12 85 12 [1,3,0,6,7,11,9,5,0,8,2] [] [] t134917 = true := by
  dsimp only [t134917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170094_ok,t170095_ok,t170096_ok]
  decide +kernel
def t134916 : CertTree := (.conflictDup 1 3 6 8)
theorem t134916_ok : checkTreeNode 12 85 12 [1,3,11,6,7,0,9,5,0,8,2] [] [] t134916 = true := by
  decide +kernel
def t134915 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134915_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,9,5,0,8,2] [11] [] t134915 = true := by
  decide +kernel
def t134914 : CertTree := (.conflictDup 4 6 7 9)
theorem t134914_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,0,5,11,8,2] [] [] t134914 = true := by
  decide +kernel
def t134913 : CertTree := (.conflictDup 4 6 6 8)
theorem t134913_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,11,5,0,8,2] [] [] t134913 = true := by
  decide +kernel
def t134912 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t134912_ok : checkTreeNode 12 85 12 [1,3,11,6,7,9,0,5,0,8,2] [] [] t134912 = true := by
  decide +kernel
def t134911 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134911_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,0,5,0,8,2] [11] [] t134911 = true := by
  decide +kernel
def t134910 : CertTree := (.conflictDup 3 6 8 10)
theorem t134910_ok : checkTreeNode 12 85 12 [1,3,0,6,7,8,9,5,11,10,2] [] [] t134910 = true := by
  decide +kernel
def t134909 : CertTree := (.conflictDup 1 3 6 8)
theorem t134909_ok : checkTreeNode 12 85 12 [1,3,11,6,7,8,9,5,0,10,2] [] [] t134909 = true := by
  decide +kernel
def t134908 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t134908_ok : checkTreeNode 12 85 12 [1,3,0,6,7,8,9,5,0,10,2] [11] [] t134908 = true := by
  decide +kernel
def t134882 : CertTree := (.conflictDup 4 7 7 10)
theorem t134882_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,5,11,7,6,2] [] [] t134882 = true := by
  decide +kernel
def t134881 : CertTree := (.branch false t170059 [(2,t170060),(7,t170061)])
theorem t134881_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,5,0,7,6,2] [] [] t134881 = true := by
  dsimp only [t134881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170059_ok,t170060_ok,t170061_ok]
  decide +kernel
def t134880 : CertTree := (.conflictDup 0 3 8 11)
theorem t134880_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,5,0,7,6,2] [] [] t134880 = true := by
  decide +kernel
def t134879 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t134879_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,5,0,7,6,2] [11] [] t134879 = true := by
  decide +kernel
def t134878 : CertTree := (.branch false t170056 [(2,t170057),(4,t170058)])
theorem t134878_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,5,11,7,6,2] [] [] t134878 = true := by
  dsimp only [t134878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170056_ok,t170057_ok,t170058_ok]
  decide +kernel
def t134877 : CertTree := (.branch false t170053 [(2,t170054),(7,t170055)])
theorem t134877_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,5,0,7,6,2] [] [] t134877 = true := by
  dsimp only [t134877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170053_ok,t170054_ok,t170055_ok]
  decide +kernel
def t134876 : CertTree := (.conflictDup 0 3 8 11)
theorem t134876_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,5,0,7,6,2] [] [] t134876 = true := by
  decide +kernel
def t134875 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134875_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,5,0,7,6,2] [11] [] t134875 = true := by
  decide +kernel
def t134874 : CertTree := (.branch false t170050 [(2,t170051),(5,t170052)])
theorem t134874_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,5,11,7,6,2] [] [] t134874 = true := by
  dsimp only [t134874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170050_ok,t170051_ok,t170052_ok]
  decide +kernel
def t134873 : CertTree := (.branch false t170047 [(2,t170048),(7,t170049)])
theorem t134873_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,5,0,7,6,2] [] [] t134873 = true := by
  dsimp only [t134873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170047_ok,t170048_ok,t170049_ok]
  decide +kernel
def t134872 : CertTree := (.conflictDup 0 3 8 11)
theorem t134872_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,5,0,7,6,2] [] [] t134872 = true := by
  decide +kernel
def t134871 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134871_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,5,0,7,6,2] [11] [] t134871 = true := by
  decide +kernel
def t134870 : CertTree := (.branch false t170044 [(2,t170045),(5,t170046)])
theorem t134870_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,5,11,7,6,2] [] [] t134870 = true := by
  dsimp only [t134870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170044_ok,t170045_ok,t170046_ok]
  decide +kernel
def t134869 : CertTree := (.branch false t170041 [(2,t170042),(7,t170043)])
theorem t134869_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,5,0,7,6,2] [] [] t134869 = true := by
  dsimp only [t134869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170041_ok,t170042_ok,t170043_ok]
  decide +kernel
def t134868 : CertTree := (.conflictDup 0 3 8 11)
theorem t134868_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,5,0,7,6,2] [] [] t134868 = true := by
  decide +kernel
def t134867 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134867_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,5,0,7,6,2] [11] [] t134867 = true := by
  decide +kernel
def t134866 : CertTree := (.conflictDup 4 6 8 11)
theorem t134866_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,5,7,11,6,2] [] [] t134866 = true := by
  decide +kernel
def t134865 : CertTree := (.conflictDup 3 5 5 8)
theorem t134865_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,5,7,0,6,2] [] [] t134865 = true := by
  decide +kernel
def t134864 : CertTree := (.conflictDup 1 3 5 7)
theorem t134864_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,5,7,0,6,2] [] [] t134864 = true := by
  decide +kernel
def t134863 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134863_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,5,7,0,6,2] [11] [] t134863 = true := by
  decide +kernel
def t134862 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t134862_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,5,7,11,6,2] [] [] t134862 = true := by
  decide +kernel
def t134861 : CertTree := (.conflictDup 3 5 5 8)
theorem t134861_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,5,7,0,6,2] [] [] t134861 = true := by
  decide +kernel
def t134860 : CertTree := (.conflictDup 2 4 5 8)
theorem t134860_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,5,7,0,6,2] [] [] t134860 = true := by
  decide +kernel
def t134859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134859_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,5,7,0,6,2] [11] [] t134859 = true := by
  decide +kernel
def t134858 : CertTree := (.conflictDup 5 7 8 10)
theorem t134858_ok : checkTreeNode 12 85 12 [1,3,0,0,9,11,5,7,10,6,2] [] [] t134858 = true := by
  decide +kernel
def t134857 : CertTree := (.advance 6 8 t170040)
theorem t134857_ok : checkTreeNode 12 85 12 [1,3,0,11,9,0,5,7,10,6,2] [] [] t134857 = true := by
  dsimp only [t134857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170040_ok]
  decide +kernel
def t134856 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(2,p 0x63182108)] [])
theorem t134856_ok : checkTreeNode 12 85 12 [1,3,11,0,9,0,5,7,10,6,2] [] [] t134856 = true := by
  decide +kernel
def t134855 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134855_ok : checkTreeNode 12 85 12 [1,3,0,0,9,0,5,7,10,6,2] [11] [] t134855 = true := by
  decide +kernel
def t134854 : CertTree := (.conflictDup 4 6 8 11)
theorem t134854_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,5,7,11,6,2] [] [] t134854 = true := by
  decide +kernel
def t134853 : CertTree := (.advance 6 8 t170039)
theorem t134853_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,5,7,0,6,2] [] [] t134853 = true := by
  dsimp only [t134853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170039_ok]
  decide +kernel
def t134852 : CertTree := (.conflictDup 0 3 5 7)
theorem t134852_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,5,7,0,6,2] [] [] t134852 = true := by
  decide +kernel
def t134851 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134851_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,5,7,0,6,2] [11] [] t134851 = true := by
  decide +kernel
def t134850 : CertTree := (.conflictDup 3 5 8 11)
theorem t134850_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,5,7,11,6,2] [] [] t134850 = true := by
  decide +kernel
def t134849 : CertTree := (.advance 6 8 t170038)
theorem t134849_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,5,7,0,6,2] [] [] t134849 = true := by
  dsimp only [t134849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170038_ok]
  decide +kernel
def t134848 : CertTree := (.advance 6 8 t170037)
theorem t134848_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,5,7,0,6,2] [] [] t134848 = true := by
  dsimp only [t134848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170037_ok]
  decide +kernel
def t134847 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134847_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,5,7,0,6,2] [11] [] t134847 = true := by
  decide +kernel
def t134846 : CertTree := (.conflictDup 5 7 8 10)
theorem t134846_ok : checkTreeNode 12 85 12 [1,3,0,9,0,11,5,7,10,6,2] [] [] t134846 = true := by
  decide +kernel
def t134845 : CertTree := (.advance 6 8 t170036)
theorem t134845_ok : checkTreeNode 12 85 12 [1,3,0,9,11,0,5,7,10,6,2] [] [] t134845 = true := by
  dsimp only [t134845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170036_ok]
  decide +kernel
def t134844 : CertTree := (.conflictDup 1 4 7 10)
theorem t134844_ok : checkTreeNode 12 85 12 [1,3,11,9,0,0,5,7,10,6,2] [] [] t134844 = true := by
  decide +kernel
def t134843 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134843_ok : checkTreeNode 12 85 12 [1,3,0,9,0,0,5,7,10,6,2] [11] [] t134843 = true := by
  decide +kernel
def t134842 : CertTree := (.advance 6 8 t170035)
theorem t134842_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,5,7,11,6,2] [] [] t134842 = true := by
  dsimp only [t134842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170035_ok]
  decide +kernel
def t134841 : CertTree := (.advance 6 8 t170034)
theorem t134841_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,5,7,0,6,2] [] [] t134841 = true := by
  dsimp only [t134841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170034_ok]
  decide +kernel
def t134840 : CertTree := (.conflictDup 0 3 5 7)
theorem t134840_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,5,7,0,6,2] [] [] t134840 = true := by
  decide +kernel
def t134839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134839_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,5,7,0,6,2] [11] [] t134839 = true := by
  decide +kernel
def t134838 : CertTree := (.conflictDup 3 5 8 11)
theorem t134838_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,5,7,11,6,2] [] [] t134838 = true := by
  decide +kernel
def t134837 : CertTree := (.advance 6 8 t170033)
theorem t134837_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,5,7,0,6,2] [] [] t134837 = true := by
  dsimp only [t134837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170033_ok]
  decide +kernel
def t134836 : CertTree := (.advance 6 8 t170032)
theorem t134836_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,5,7,0,6,2] [] [] t134836 = true := by
  dsimp only [t134836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170032_ok]
  decide +kernel
def t134835 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134835_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,5,7,0,6,2] [11] [] t134835 = true := by
  decide +kernel
def t134834 : CertTree := (.advance 5 7 t170031)
theorem t134834_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,5,11,9,6,2] [] [] t134834 = true := by
  dsimp only [t134834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170031_ok]
  decide +kernel
def t134833 : CertTree := (.advance 5 7 t170030)
theorem t134833_ok : checkTreeNode 12 85 12 [1,3,0,10,11,7,5,0,9,6,2] [] [] t134833 = true := by
  dsimp only [t134833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170030_ok]
  decide +kernel
def t134832 : CertTree := (.conflictDup 0 3 8 10)
theorem t134832_ok : checkTreeNode 12 85 12 [1,3,11,10,0,7,5,0,9,6,2] [] [] t134832 = true := by
  decide +kernel
def t134831 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134831_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,5,0,9,6,2] [11] [] t134831 = true := by
  decide +kernel
def t134830 : CertTree := (.conflictDup 4 6 8 11)
theorem t134830_ok : checkTreeNode 12 85 12 [1,3,0,0,11,7,5,9,10,6,2] [] [] t134830 = true := by
  decide +kernel
def t134829 : CertTree := (.advance 5 7 t170029)
theorem t134829_ok : checkTreeNode 12 85 12 [1,3,0,11,0,7,5,9,10,6,2] [] [] t134829 = true := by
  dsimp only [t134829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170029_ok]
  decide +kernel
def t134828 : CertTree := (.conflictDup 1 3 6 8)
theorem t134828_ok : checkTreeNode 12 85 12 [1,3,11,0,0,7,5,9,10,6,2] [] [] t134828 = true := by
  decide +kernel
def t134827 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t134827_ok : checkTreeNode 12 85 12 [1,3,0,0,0,7,5,9,10,6,2] [11] [] t134827 = true := by
  decide +kernel
def t134826 : CertTree := (.conflictDup 4 6 8 10)
theorem t134826_ok : checkTreeNode 12 85 12 [1,3,0,0,10,7,5,9,11,6,2] [] [] t134826 = true := by
  decide +kernel
def t134825 : CertTree := (.conflictDup 3 5 5 8)
theorem t134825_ok : checkTreeNode 12 85 12 [1,3,0,11,10,7,5,9,0,6,2] [] [] t134825 = true := by
  decide +kernel
def t134824 : CertTree := (.conflictDup 1 3 6 8)
theorem t134824_ok : checkTreeNode 12 85 12 [1,3,11,0,10,7,5,9,0,6,2] [] [] t134824 = true := by
  decide +kernel
def t134823 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134823_ok : checkTreeNode 12 85 12 [1,3,0,0,10,7,5,9,0,6,2] [11] [] t134823 = true := by
  decide +kernel
def t134822 : CertTree := (.advance 5 7 t170028)
theorem t134822_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,5,9,11,6,2] [] [] t134822 = true := by
  dsimp only [t134822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170028_ok]
  decide +kernel
def t134821 : CertTree := (.conflictDup 3 5 5 8)
theorem t134821_ok : checkTreeNode 12 85 12 [1,3,0,10,11,7,5,9,0,6,2] [] [] t134821 = true := by
  decide +kernel
def t134820 : CertTree := (.conflictDup 1 3 6 8)
theorem t134820_ok : checkTreeNode 12 85 12 [1,3,11,10,0,7,5,9,0,6,2] [] [] t134820 = true := by
  decide +kernel
def t134819 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134819_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,5,9,0,6,2] [11] [] t134819 = true := by
  decide +kernel
def t134818 : CertTree := (.conflictDup 4 7 7 9)
theorem t134818_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,5,10,11,6,2] [] [] t134818 = true := by
  decide +kernel
def t134817 : CertTree := (.advance 5 7 t170027)
theorem t134817_ok : checkTreeNode 12 85 12 [1,3,0,11,9,7,5,10,0,6,2] [] [] t134817 = true := by
  dsimp only [t134817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170027_ok]
  decide +kernel
def t134816 : CertTree := (.conflictDup 0 3 6 8)
theorem t134816_ok : checkTreeNode 12 85 12 [1,3,11,0,9,7,5,10,0,6,2] [] [] t134816 = true := by
  decide +kernel
def t134815 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134815_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,5,10,0,6,2] [11] [] t134815 = true := by
  decide +kernel
def t134814 : CertTree := (.conflictDup 3 5 8 11)
theorem t134814_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,5,0,11,6,2] [] [] t134814 = true := by
  decide +kernel
def t134813 : CertTree := (.conflictDup 4 6 6 8)
theorem t134813_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,5,11,0,6,2] [] [] t134813 = true := by
  decide +kernel
def t134812 : CertTree := (.conflictDup 2 4 4 7)
theorem t134812_ok : checkTreeNode 12 85 12 [1,3,11,10,9,7,5,0,0,6,2] [] [] t134812 = true := by
  decide +kernel
def t134811 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134811_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,5,0,0,6,2] [11] [] t134811 = true := by
  decide +kernel
def t134810 : CertTree := (.conflictDup 6 8 8 10)
theorem t134810_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,11,10,6,2] [] [] t134810 = true := by
  decide +kernel
def t134809 : CertTree := (.conflictDup 4 6 8 11)
theorem t134809_ok : checkTreeNode 12 85 12 [1,3,0,9,11,7,5,0,10,6,2] [] [] t134809 = true := by
  decide +kernel
def t134808 : CertTree := (.advance 5 7 t170026)
theorem t134808_ok : checkTreeNode 12 85 12 [1,3,11,9,0,7,5,0,10,6,2] [] [] t134808 = true := by
  dsimp only [t134808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170026_ok]
  decide +kernel
def t134807 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134807_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,0,10,6,2] [11] [] t134807 = true := by
  decide +kernel
def t134806 : CertTree := (.advance 5 7 t170025)
theorem t134806_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,10,11,6,2] [] [] t134806 = true := by
  dsimp only [t134806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170025_ok]
  decide +kernel
def t134805 : CertTree := (.advance 5 7 t170024)
theorem t134805_ok : checkTreeNode 12 85 12 [1,3,0,9,11,7,5,10,0,6,2] [] [] t134805 = true := by
  dsimp only [t134805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170024_ok]
  decide +kernel
def t134804 : CertTree := (.conflictDup 0 3 6 8)
theorem t134804_ok : checkTreeNode 12 85 12 [1,3,11,9,0,7,5,10,0,6,2] [] [] t134804 = true := by
  decide +kernel
def t134803 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134803_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,10,0,6,2] [11] [] t134803 = true := by
  decide +kernel
def t134802 : CertTree := (.conflictDup 3 5 8 11)
theorem t134802_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,5,0,11,6,2] [] [] t134802 = true := by
  decide +kernel
def t134801 : CertTree := (.advance 5 7 t170023)
theorem t134801_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,5,11,0,6,2] [] [] t134801 = true := by
  dsimp only [t134801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170023_ok]
  decide +kernel
def t134800 : CertTree := (.advance 5 7 t170022)
theorem t134800_ok : checkTreeNode 12 85 12 [1,3,11,9,10,7,5,0,0,6,2] [] [] t134800 = true := by
  dsimp only [t134800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170022_ok]
  decide +kernel
def t134799 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134799_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,5,0,0,6,2] [11] [] t134799 = true := by
  decide +kernel
def t96666 : CertTree := (.branch false t134919 [(2,t134920),(5,t134921),(6,t134922)])
theorem t96666_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,0,5,9,8,2] [] [] t96666 = true := by
  dsimp only [t96666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134919_ok,t134920_ok,t134921_ok,t134922_ok]
  decide +kernel
def t96665 : CertTree := (.branch false t134915 [(2,t134916),(5,t134917),(8,t134918)])
theorem t96665_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,9,5,0,8,2] [] [] t96665 = true := by
  dsimp only [t96665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134915_ok,t134916_ok,t134917_ok,t134918_ok]
  decide +kernel
def t96664 : CertTree := (.branch false t134911 [(2,t134912),(6,t134913),(8,t134914)])
theorem t96664_ok : checkTreeNode 12 85 11 [1,3,0,6,7,9,0,5,0,8,2] [] [] t96664 = true := by
  dsimp only [t96664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134911_ok,t134912_ok,t134913_ok,t134914_ok]
  decide +kernel
def t96663 : CertTree := (.conflictDup 3 6 8 11)
theorem t96663_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,5,10,9,2] [] [] t96663 = true := by
  decide +kernel
def t96662 : CertTree := (.conflictDup 4 6 6 8)
theorem t96662_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,10,5,0,9,2] [] [] t96662 = true := by
  decide +kernel
def t96661 : CertTree := (.conflictDup 1 3 3 5)
theorem t96661_ok : checkTreeNode 12 85 11 [1,3,10,6,7,8,0,5,0,9,2] [] [] t96661 = true := by
  decide +kernel
def t96660 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t96660_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,5,0,9,2] [10] [] t96660 = true := by
  decide +kernel
def t96659 : CertTree := (.conflictDup 3 6 8 11)
theorem t96659_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,5,9,10,2] [] [] t96659 = true := by
  decide +kernel
def t96658 : CertTree := (.conflictDup 4 6 6 8)
theorem t96658_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,10,5,9,0,2] [] [] t96658 = true := by
  decide +kernel
def t96657 : CertTree := (.conflictDup 0 3 7 9)
theorem t96657_ok : checkTreeNode 12 85 11 [1,3,10,6,7,8,0,5,9,0,2] [] [] t96657 = true := by
  decide +kernel
def t96656 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96656_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,5,9,0,2] [10] [] t96656 = true := by
  decide +kernel
def t96655 : CertTree := (.branch false t134908 [(2,t134909),(8,t134910)])
theorem t96655_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,9,5,0,10,2] [] [] t96655 = true := by
  dsimp only [t96655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134908_ok,t134909_ok,t134910_ok]
  decide +kernel
def t96654 : CertTree := (.conflictDup 4 6 7 9)
theorem t96654_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,9,5,10,0,2] [] [] t96654 = true := by
  decide +kernel
def t96653 : CertTree := (.conflictDup 0 3 6 8)
theorem t96653_ok : checkTreeNode 12 85 11 [1,3,10,6,7,8,9,5,0,0,2] [] [] t96653 = true := by
  decide +kernel
def t96652 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96652_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,9,5,0,0,2] [10] [] t96652 = true := by
  decide +kernel
def t96646 : CertTree := (.conflictDup 6 8 8 11)
theorem t96646_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,5,10,7,6,2] [] [] t96646 = true := by
  decide +kernel
def t96645 : CertTree := (.branch false t134879 [(2,t134880),(3,t134881),(7,t134882)])
theorem t96645_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,5,0,7,6,2] [] [] t96645 = true := by
  dsimp only [t96645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134879_ok,t134880_ok,t134881_ok,t134882_ok]
  decide +kernel
def t96644 : CertTree := (.branch false t134875 [(2,t134876),(4,t134877),(7,t134878)])
theorem t96644_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,5,0,7,6,2] [] [] t96644 = true := by
  dsimp only [t96644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134875_ok,t134876_ok,t134877_ok,t134878_ok]
  decide +kernel
def t96643 : CertTree := (.conflictDup 1 3 8 10)
theorem t96643_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,5,0,7,6,2] [] [] t96643 = true := by
  decide +kernel
def t96642 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t96642_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,5,0,7,6,2] [10] [] t96642 = true := by
  decide +kernel
def t96641 : CertTree := (.conflictDup 6 8 8 11)
theorem t96641_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,5,10,7,6,2] [] [] t96641 = true := by
  decide +kernel
def t96640 : CertTree := (.conflictDup 5 7 8 11)
theorem t96640_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,5,0,7,6,2] [] [] t96640 = true := by
  decide +kernel
def t96639 : CertTree := (.branch false t134871 [(2,t134872),(5,t134873),(7,t134874)])
theorem t96639_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,5,0,7,6,2] [] [] t96639 = true := by
  dsimp only [t96639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134871_ok,t134872_ok,t134873_ok,t134874_ok]
  decide +kernel
def t96638 : CertTree := (.conflictDup 1 3 8 10)
theorem t96638_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,5,0,7,6,2] [] [] t96638 = true := by
  decide +kernel
def t96637 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t96637_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,5,0,7,6,2] [10] [] t96637 = true := by
  decide +kernel
def t96636 : CertTree := (.conflictDup 6 8 8 11)
theorem t96636_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,5,10,7,6,2] [] [] t96636 = true := by
  decide +kernel
def t96635 : CertTree := (.conflictDup 5 7 8 11)
theorem t96635_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,5,0,7,6,2] [] [] t96635 = true := by
  decide +kernel
def t96634 : CertTree := (.branch false t134867 [(2,t134868),(5,t134869),(7,t134870)])
theorem t96634_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,5,0,7,6,2] [] [] t96634 = true := by
  dsimp only [t96634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134867_ok,t134868_ok,t134869_ok,t134870_ok]
  decide +kernel
def t96633 : CertTree := (.conflictDup 1 3 8 10)
theorem t96633_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,5,0,7,6,2] [] [] t96633 = true := by
  decide +kernel
def t96632 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t96632_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,5,0,7,6,2] [10] [] t96632 = true := by
  decide +kernel
def t96631 : CertTree := (.dual 5 [(1,p 0x3cd24418818c2)] [])
theorem t96631_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,5,7,10,6,2] [] [] t96631 = true := by
  decide +kernel
def t96630 : CertTree := (.branch false t134863 [(2,t134864),(3,t134865),(8,t134866)])
theorem t96630_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,5,7,0,6,2] [] [] t96630 = true := by
  dsimp only [t96630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134863_ok,t134864_ok,t134865_ok,t134866_ok]
  decide +kernel
def t96629 : CertTree := (.branch false t134859 [(2,t134860),(4,t134861),(8,t134862)])
theorem t96629_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,5,7,0,6,2] [] [] t96629 = true := by
  dsimp only [t96629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134859_ok,t134860_ok,t134861_ok,t134862_ok]
  decide +kernel
def t96628 : CertTree := (.conflictDup 0 3 5 7)
theorem t96628_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,5,7,0,6,2] [] [] t96628 = true := by
  decide +kernel
def t96627 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t96627_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,5,7,0,6,2] [10] [] t96627 = true := by
  decide +kernel
def t96626 : CertTree := (.branch false t134855 [(2,t134856),(3,t134857),(5,t134858)])
theorem t96626_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,5,7,10,6,2] [] [] t96626 = true := by
  dsimp only [t96626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134855_ok,t134856_ok,t134857_ok,t134858_ok]
  decide +kernel
def t96625 : CertTree := (.branch false t134851 [(2,t134852),(3,t134853),(8,t134854)])
theorem t96625_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,5,7,0,6,2] [] [] t96625 = true := by
  dsimp only [t96625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134851_ok,t134852_ok,t134853_ok,t134854_ok]
  decide +kernel
def t96624 : CertTree := (.branch false t134847 [(2,t134848),(5,t134849),(8,t134850)])
theorem t96624_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,5,7,0,6,2] [] [] t96624 = true := by
  dsimp only [t96624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134847_ok,t134848_ok,t134849_ok,t134850_ok]
  decide +kernel
def t96623 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t96623_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,5,7,0,6,2] [] [] t96623 = true := by
  decide +kernel
def t96622 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96622_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,5,7,0,6,2] [10] [] t96622 = true := by
  decide +kernel
def t96621 : CertTree := (.branch false t134843 [(2,t134844),(4,t134845),(5,t134846)])
theorem t96621_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,5,7,10,6,2] [] [] t96621 = true := by
  dsimp only [t96621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134843_ok,t134844_ok,t134845_ok,t134846_ok]
  decide +kernel
def t96620 : CertTree := (.branch false t134839 [(2,t134840),(4,t134841),(8,t134842)])
theorem t96620_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,5,7,0,6,2] [] [] t96620 = true := by
  dsimp only [t96620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134839_ok,t134840_ok,t134841_ok,t134842_ok]
  decide +kernel
def t96619 : CertTree := (.branch false t134835 [(2,t134836),(5,t134837),(8,t134838)])
theorem t96619_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,5,7,0,6,2] [] [] t96619 = true := by
  dsimp only [t96619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134835_ok,t134836_ok,t134837_ok,t134838_ok]
  decide +kernel
def t96618 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t96618_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,5,7,0,6,2] [] [] t96618 = true := by
  decide +kernel
def t96617 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96617_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,5,7,0,6,2] [10] [] t96617 = true := by
  decide +kernel
def t96616 : CertTree := (.conflictDup 6 8 8 10)
theorem t96616_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,5,10,9,6,2] [] [] t96616 = true := by
  decide +kernel
def t96615 : CertTree := (.conflictDup 4 6 8 11)
theorem t96615_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,5,0,9,6,2] [] [] t96615 = true := by
  decide +kernel
def t96614 : CertTree := (.branch false t134831 [(2,t134832),(4,t134833),(7,t134834)])
theorem t96614_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,5,0,9,6,2] [] [] t96614 = true := by
  dsimp only [t96614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134831_ok,t134832_ok,t134833_ok,t134834_ok]
  decide +kernel
def t96613 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t96613_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,5,0,9,6,2] [] [] t96613 = true := by
  decide +kernel
def t96612 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t96612_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,5,0,9,6,2] [10] [] t96612 = true := by
  decide +kernel
def t96611 : CertTree := (.branch false t134827 [(2,t134828),(3,t134829),(4,t134830)])
theorem t96611_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,5,9,10,6,2] [] [] t96611 = true := by
  dsimp only [t96611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134827_ok,t134828_ok,t134829_ok,t134830_ok]
  decide +kernel
def t96610 : CertTree := (.branch false t134823 [(2,t134824),(3,t134825),(8,t134826)])
theorem t96610_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,5,9,0,6,2] [] [] t96610 = true := by
  dsimp only [t96610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134823_ok,t134824_ok,t134825_ok,t134826_ok]
  decide +kernel
def t96609 : CertTree := (.branch false t134819 [(2,t134820),(4,t134821),(8,t134822)])
theorem t96609_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,5,9,0,6,2] [] [] t96609 = true := by
  dsimp only [t96609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134819_ok,t134820_ok,t134821_ok,t134822_ok]
  decide +kernel
def t96608 : CertTree := (.conflictDup 0 3 6 8)
theorem t96608_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,5,9,0,6,2] [] [] t96608 = true := by
  decide +kernel
def t96607 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t96607_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,5,9,0,6,2] [10] [] t96607 = true := by
  decide +kernel
def t96606 : CertTree := (.conflictDup 4 6 8 10)
theorem t96606_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,5,0,10,6,2] [] [] t96606 = true := by
  decide +kernel
def t96605 : CertTree := (.branch false t134815 [(2,t134816),(3,t134817),(8,t134818)])
theorem t96605_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,5,10,0,6,2] [] [] t96605 = true := by
  dsimp only [t96605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134815_ok,t134816_ok,t134817_ok,t134818_ok]
  decide +kernel
def t96604 : CertTree := (.branch false t134811 [(2,t134812),(7,t134813),(8,t134814)])
theorem t96604_ok : checkTreeNode 12 85 11 [1,3,0,10,9,7,5,0,0,6,2] [] [] t96604 = true := by
  dsimp only [t96604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134811_ok,t134812_ok,t134813_ok,t134814_ok]
  decide +kernel
def t96603 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t96603_ok : checkTreeNode 12 85 11 [1,3,10,0,9,7,5,0,0,6,2] [] [] t96603 = true := by
  decide +kernel
def t96602 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96602_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,5,0,0,6,2] [10] [] t96602 = true := by
  decide +kernel
def t96601 : CertTree := (.branch false t134807 [(2,t134808),(4,t134809),(7,t134810)])
theorem t96601_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,0,10,6,2] [] [] t96601 = true := by
  dsimp only [t96601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134807_ok,t134808_ok,t134809_ok,t134810_ok]
  decide +kernel
def t96600 : CertTree := (.branch false t134803 [(2,t134804),(4,t134805),(8,t134806)])
theorem t96600_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,10,0,6,2] [] [] t96600 = true := by
  dsimp only [t96600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134803_ok,t134804_ok,t134805_ok,t134806_ok]
  decide +kernel
def t96599 : CertTree := (.branch false t134799 [(2,t134800),(7,t134801),(8,t134802)])
theorem t96599_ok : checkTreeNode 12 85 11 [1,3,0,9,10,7,5,0,0,6,2] [] [] t96599 = true := by
  dsimp only [t96599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134799_ok,t134800_ok,t134801_ok,t134802_ok]
  decide +kernel
def t96598 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t96598_ok : checkTreeNode 12 85 11 [1,3,10,9,0,7,5,0,0,6,2] [] [] t96598 = true := by
  decide +kernel
def t96597 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96597_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,0,0,6,2] [10] [] t96597 = true := by
  decide +kernel
def t59168 : CertTree := (.advance 9 11 t96666)
theorem t59168_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,0,5,9,8,2] [] [] t59168 = true := by
  dsimp only [t59168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96666_ok]
  decide +kernel
def t59167 : CertTree := (.advance 9 11 t96665)
theorem t59167_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,9,5,0,8,2] [] [] t59167 = true := by
  dsimp only [t59167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96665_ok]
  decide +kernel
def t59166 : CertTree := (.advance 9 11 t96664)
theorem t59166_ok : checkTreeNode 12 85 10 [1,3,0,6,7,9,0,5,0,8,2] [] [] t59166 = true := by
  dsimp only [t59166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96664_ok]
  decide +kernel
def t59165 : CertTree := (.conflictDup 0 3 3 5)
theorem t59165_ok : checkTreeNode 12 85 10 [1,3,9,6,7,0,0,5,0,8,2] [] [] t59165 = true := by
  decide +kernel
def t59164 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t59164_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,0,5,0,8,2] [9] [] t59164 = true := by
  decide +kernel
def t59163 : CertTree := (.branch false t96660 [(2,t96661),(6,t96662),(8,t96663)])
theorem t59163_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,5,0,9,2] [] [] t59163 = true := by
  dsimp only [t59163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96660_ok,t96661_ok,t96662_ok,t96663_ok]
  decide +kernel
def t59162 : CertTree := (.branch false t96656 [(2,t96657),(6,t96658),(9,t96659)])
theorem t59162_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,5,9,0,2] [] [] t59162 = true := by
  dsimp only [t59162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96656_ok,t96657_ok,t96658_ok,t96659_ok]
  decide +kernel
def t59161 : CertTree := (.branch false t96652 [(2,t96653),(8,t96654),(9,t96655)])
theorem t59161_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,9,5,0,0,2] [] [] t59161 = true := by
  dsimp only [t59161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96652_ok,t96653_ok,t96654_ok,t96655_ok]
  decide +kernel
def t59160 : CertTree := (.conflictDup 2 4 4 6)
theorem t59160_ok : checkTreeNode 12 85 10 [1,3,9,6,7,8,0,5,0,0,2] [] [] t59160 = true := by
  decide +kernel
def t59159 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t59159_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,5,0,0,2] [9] [] t59159 = true := by
  decide +kernel
def t59153 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t59153_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,5,9,7,6,2] [] [] t59153 = true := by
  decide +kernel
def t59152 : CertTree := (.branch false t96642 [(2,t96643),(3,t96644),(4,t96645),(7,t96646)])
theorem t59152_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,5,0,7,6,2] [] [] t59152 = true := by
  dsimp only [t59152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96642_ok,t96643_ok,t96644_ok,t96645_ok,t96646_ok]
  decide +kernel
def t59151 : CertTree := (.branch false t96637 [(2,t96638),(3,t96639),(5,t96640),(7,t96641)])
theorem t59151_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,5,0,7,6,2] [] [] t59151 = true := by
  dsimp only [t59151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96637_ok,t96638_ok,t96639_ok,t96640_ok,t96641_ok]
  decide +kernel
def t59150 : CertTree := (.branch false t96632 [(2,t96633),(4,t96634),(5,t96635),(7,t96636)])
theorem t59150_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,5,0,7,6,2] [] [] t59150 = true := by
  dsimp only [t59150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96632_ok,t96633_ok,t96634_ok,t96635_ok,t96636_ok]
  decide +kernel
def t59149 : CertTree := (.conflictDup 0 3 8 10)
theorem t59149_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,5,0,7,6,2] [] [] t59149 = true := by
  decide +kernel
def t59148 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t59148_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,5,0,7,6,2] [9] [] t59148 = true := by
  decide +kernel
def t59147 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t59147_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,5,7,9,6,2] [] [] t59147 = true := by
  decide +kernel
def t59146 : CertTree := (.branch false t96627 [(2,t96628),(3,t96629),(4,t96630),(8,t96631)])
theorem t59146_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,5,7,0,6,2] [] [] t59146 = true := by
  dsimp only [t59146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96627_ok,t96628_ok,t96629_ok,t96630_ok,t96631_ok]
  decide +kernel
def t59145 : CertTree := (.branch false t96622 [(2,t96623),(3,t96624),(5,t96625),(8,t96626)])
theorem t59145_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,5,7,0,6,2] [] [] t59145 = true := by
  dsimp only [t59145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96622_ok,t96623_ok,t96624_ok,t96625_ok,t96626_ok]
  decide +kernel
def t59144 : CertTree := (.branch false t96617 [(2,t96618),(4,t96619),(5,t96620),(8,t96621)])
theorem t59144_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,5,7,0,6,2] [] [] t59144 = true := by
  dsimp only [t59144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96617_ok,t96618_ok,t96619_ok,t96620_ok,t96621_ok]
  decide +kernel
def t59143 : CertTree := (.conflictDup 1 3 6 8)
theorem t59143_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,5,7,0,6,2] [] [] t59143 = true := by
  decide +kernel
def t59142 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t59142_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,5,7,0,6,2] [9] [] t59142 = true := by
  decide +kernel
def t59141 : CertTree := (.branch false t96612 [(2,t96613),(3,t96614),(4,t96615),(7,t96616)])
theorem t59141_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,0,9,6,2] [] [] t59141 = true := by
  dsimp only [t59141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96612_ok,t96613_ok,t96614_ok,t96615_ok,t96616_ok]
  decide +kernel
def t59140 : CertTree := (.branch false t96607 [(2,t96608),(3,t96609),(4,t96610),(8,t96611)])
theorem t59140_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,9,0,6,2] [] [] t59140 = true := by
  dsimp only [t59140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96607_ok,t96608_ok,t96609_ok,t96610_ok,t96611_ok]
  decide +kernel
def t59139 : CertTree := (.branch false t96602 [(2,t96603),(3,t96604),(7,t96605),(8,t96606)])
theorem t59139_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,5,0,0,6,2] [] [] t59139 = true := by
  dsimp only [t59139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96602_ok,t96603_ok,t96604_ok,t96605_ok,t96606_ok]
  decide +kernel
def t59138 : CertTree := (.branch false t96597 [(2,t96598),(4,t96599),(7,t96600),(8,t96601)])
theorem t59138_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,5,0,0,6,2] [] [] t59138 = true := by
  dsimp only [t59138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96597_ok,t96598_ok,t96599_ok,t96600_ok,t96601_ok]
  decide +kernel
def t59137 : CertTree := (.conflictDup 1 3 5 7)
theorem t59137_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,5,0,0,6,2] [] [] t59137 = true := by
  decide +kernel
def t59136 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t59136_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,0,0,6,2] [9] [] t59136 = true := by
  decide +kernel
def t31356 : CertTree := (.branch false t59164 [(2,t59165),(5,t59166),(6,t59167),(8,t59168)])
theorem t31356_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,5,0,8,2] [] [] t31356 = true := by
  dsimp only [t31356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59164_ok,t59165_ok,t59166_ok,t59167_ok,t59168_ok]
  decide +kernel
def t31355 : CertTree := (.conflictDup 3 5 7 9)
theorem t31355_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,5,8,0,2] [] [] t31355 = true := by
  decide +kernel
def t31354 : CertTree := (.conflictDup 3 5 6 8)
theorem t31354_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,8,5,0,0,2] [] [] t31354 = true := by
  decide +kernel
def t31353 : CertTree := (.branch false t59159 [(2,t59160),(6,t59161),(8,t59162),(9,t59163)])
theorem t31353_ok : checkTreeNode 12 85 9 [1,3,0,6,7,8,0,5,0,0,2] [] [] t31353 = true := by
  dsimp only [t31353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59159_ok,t59160_ok,t59161_ok,t59162_ok,t59163_ok]
  decide +kernel
def t31352 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t31352_ok : checkTreeNode 12 85 9 [1,3,8,6,7,0,0,5,0,0,2] [] [] t31352 = true := by
  decide +kernel
def t31351 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t31351_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,5,0,0,2] [8] [] t31351 = true := by
  decide +kernel
def t31338 : CertTree := (.branch false t59148 [(2,t59149),(3,t59150),(4,t59151),(5,t59152),(7,t59153)])
theorem t31338_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,0,7,6,2] [] [] t31338 = true := by
  dsimp only [t31338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59148_ok,t59149_ok,t59150_ok,t59151_ok,t59152_ok,t59153_ok]
  decide +kernel
def t31337 : CertTree := (.branch false t59142 [(2,t59143),(3,t59144),(4,t59145),(5,t59146),(8,t59147)])
theorem t31337_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,7,0,6,2] [] [] t31337 = true := by
  dsimp only [t31337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59142_ok,t59143_ok,t59144_ok,t59145_ok,t59146_ok,t59147_ok]
  decide +kernel
def t31336 : CertTree := (.branch false t59136 [(2,t59137),(3,t59138),(4,t59139),(7,t59140),(8,t59141)])
theorem t31336_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,0,0,6,2] [] [] t31336 = true := by
  dsimp only [t31336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59136_ok,t59137_ok,t59138_ok,t59139_ok,t59140_ok,t59141_ok]
  decide +kernel
def t15633 : CertTree := (.branch false t31351 [(2,t31352),(5,t31353),(6,t31354),(8,t31355),(9,t31356)])
theorem t15633_ok : checkTreeNode 12 85 8 [1,3,0,6,7,0,0,5,0,0,2] [] [] t15633 = true := by
  dsimp only [t15633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31351_ok,t31352_ok,t31353_ok,t31354_ok,t31355_ok,t31356_ok]
  decide +kernel
def t15632 : CertTree := (.dual 10000 [(833,p 0xbae5a504d13c62902946),(417,p 0xbae4a504513452902946),(417,p 0x5d725282279a2948),(416,p 0x1725292279a2948),(417,p 0x172529226962948)] [])
theorem t15632_ok : checkTreeNode 12 85 8 [1,3,7,6,0,0,0,5,0,0,2] [] [] t15632 = true := by
  decide +kernel
def t15631 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t15631_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,5,0,0,2] [7] [] t15631 = true := by
  decide +kernel
def t15623 : CertTree := (.advance 9 11 t31338)
theorem t15623_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,0,7,6,2] [] [] t15623 = true := by
  dsimp only [t15623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31338_ok]
  decide +kernel
def t15622 : CertTree := (.advance 9 11 t31337)
theorem t15622_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,7,0,6,2] [] [] t15622 = true := by
  dsimp only [t15622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31337_ok]
  decide +kernel
def t15621 : CertTree := (.advance 9 11 t31336)
theorem t15621_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,5,0,0,6,2] [] [] t15621 = true := by
  dsimp only [t15621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31336_ok]
  decide +kernel
end Pure12L85
