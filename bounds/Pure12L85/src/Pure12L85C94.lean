import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207170 : CertTree := (.conflictDup 4 7 7 9)
theorem t207170_ok : checkTreeNode 12 85 15 [5,1,0,10,9,11,2,14,8,4,3] [] [] t207170 = true := by
  decide +kernel
def t207169 : CertTree := (.conflictDup 1 3 8 11)
theorem t207169_ok : checkTreeNode 12 85 15 [5,1,14,10,9,11,2,0,8,4,3] [] [] t207169 = true := by
  decide +kernel
def t207168 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207168_ok : checkTreeNode 12 85 15 [5,1,0,10,9,11,2,0,8,4,3] [14] [] t207168 = true := by
  decide +kernel
def t207167 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t207167_ok : checkTreeNode 12 85 15 [5,1,0,9,10,11,2,14,8,4,3] [] [] t207167 = true := by
  decide +kernel
def t207166 : CertTree := (.conflictDup 1 3 8 11)
theorem t207166_ok : checkTreeNode 12 85 15 [5,1,14,9,10,11,2,0,8,4,3] [] [] t207166 = true := by
  decide +kernel
def t207165 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207165_ok : checkTreeNode 12 85 15 [5,1,0,9,10,11,2,0,8,4,3] [14] [] t207165 = true := by
  decide +kernel
def t207164 : CertTree := (.conflictDup 6 8 8 11)
theorem t207164_ok : checkTreeNode 12 85 15 [5,1,0,8,11,10,2,14,9,4,3] [] [] t207164 = true := by
  decide +kernel
def t207163 : CertTree := (.conflictDup 1 4 4 7)
theorem t207163_ok : checkTreeNode 12 85 15 [5,1,14,8,11,10,2,0,9,4,3] [] [] t207163 = true := by
  decide +kernel
def t207162 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207162_ok : checkTreeNode 12 85 15 [5,1,0,8,11,10,2,0,9,4,3] [14] [] t207162 = true := by
  decide +kernel
def t199180 : CertTree := (.branch false t207168 [(2,t207169),(7,t207170)])
theorem t199180_ok : checkTreeNode 12 85 14 [5,1,0,10,9,11,2,0,8,4,3] [] [] t199180 = true := by
  dsimp only [t199180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207168_ok,t207169_ok,t207170_ok]
  decide +kernel
def t199179 : CertTree := (.branch false t207165 [(2,t207166),(7,t207167)])
theorem t199179_ok : checkTreeNode 12 85 14 [5,1,0,9,10,11,2,0,8,4,3] [] [] t199179 = true := by
  dsimp only [t199179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207165_ok,t207166_ok,t207167_ok]
  decide +kernel
def t199178 : CertTree := (.conflictDup 6 8 8 10)
theorem t199178_ok : checkTreeNode 12 85 14 [5,1,0,9,12,8,2,13,11,4,3] [] [] t199178 = true := by
  decide +kernel
def t199177 : CertTree := (.conflictDup 2 4 4 7)
theorem t199177_ok : checkTreeNode 12 85 14 [5,1,13,9,12,8,2,0,11,4,3] [] [] t199177 = true := by
  decide +kernel
def t199176 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199176_ok : checkTreeNode 12 85 14 [5,1,0,9,12,8,2,0,11,4,3] [13] [] t199176 = true := by
  decide +kernel
def t199175 : CertTree := (.conflictDup 3 5 8 11)
theorem t199175_ok : checkTreeNode 12 85 14 [5,1,0,9,11,8,2,12,13,4,3] [] [] t199175 = true := by
  decide +kernel
def t199174 : CertTree := (.conflictDup 1 3 6 8)
theorem t199174_ok : checkTreeNode 12 85 14 [5,1,13,9,11,8,2,12,0,4,3] [] [] t199174 = true := by
  decide +kernel
def t199173 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199173_ok : checkTreeNode 12 85 14 [5,1,0,9,11,8,2,12,0,4,3] [13] [] t199173 = true := by
  decide +kernel
def t199172 : CertTree := (.conflictDup 4 6 8 10)
theorem t199172_ok : checkTreeNode 12 85 14 [5,1,0,10,8,9,2,12,13,4,3] [] [] t199172 = true := by
  decide +kernel
def t199171 : CertTree := (.conflictDup 1 3 6 8)
theorem t199171_ok : checkTreeNode 12 85 14 [5,1,13,10,8,9,2,12,0,4,3] [] [] t199171 = true := by
  decide +kernel
def t199170 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199170_ok : checkTreeNode 12 85 14 [5,1,0,10,8,9,2,12,0,4,3] [13] [] t199170 = true := by
  decide +kernel
def t199169 : CertTree := (.branch false t207162 [(2,t207163),(7,t207164)])
theorem t199169_ok : checkTreeNode 12 85 14 [5,1,0,8,11,10,2,0,9,4,3] [] [] t199169 = true := by
  dsimp only [t199169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207162_ok,t207163_ok,t207164_ok]
  decide +kernel
def t199168 : CertTree := (.conflictDup 4 7 7 9)
theorem t199168_ok : checkTreeNode 12 85 14 [5,1,0,8,12,9,2,13,10,4,3] [] [] t199168 = true := by
  decide +kernel
def t199167 : CertTree := (.conflictDup 1 3 8 10)
theorem t199167_ok : checkTreeNode 12 85 14 [5,1,13,8,12,9,2,0,10,4,3] [] [] t199167 = true := by
  decide +kernel
def t199166 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199166_ok : checkTreeNode 12 85 14 [5,1,0,8,12,9,2,0,10,4,3] [13] [] t199166 = true := by
  decide +kernel
def t199165 : CertTree := (.conflictDup 3 7 7 10)
theorem t199165_ok : checkTreeNode 12 85 14 [5,1,0,8,10,9,2,12,13,4,3] [] [] t199165 = true := by
  decide +kernel
def t199164 : CertTree := (.conflictDup 1 3 6 8)
theorem t199164_ok : checkTreeNode 12 85 14 [5,1,13,8,10,9,2,12,0,4,3] [] [] t199164 = true := by
  decide +kernel
def t199163 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199163_ok : checkTreeNode 12 85 14 [5,1,0,8,10,9,2,12,0,4,3] [13] [] t199163 = true := by
  decide +kernel
def t199162 : CertTree := (.conflictDup 6 8 8 10)
theorem t199162_ok : checkTreeNode 12 85 14 [5,1,0,8,9,10,2,13,11,4,3] [] [] t199162 = true := by
  decide +kernel
def t199161 : CertTree := (.conflictDup 2 4 4 7)
theorem t199161_ok : checkTreeNode 12 85 14 [5,1,13,8,9,10,2,0,11,4,3] [] [] t199161 = true := by
  decide +kernel
def t199160 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199160_ok : checkTreeNode 12 85 14 [5,1,0,8,9,10,2,0,11,4,3] [13] [] t199160 = true := by
  decide +kernel
def t181253 : CertTree := (.advance 5 7 t199180)
theorem t181253_ok : checkTreeNode 12 85 13 [5,1,0,10,9,11,2,0,8,4,3] [] [] t181253 = true := by
  dsimp only [t181253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199180_ok]
  decide +kernel
def t181252 : CertTree := (.advance 5 7 t199179)
theorem t181252_ok : checkTreeNode 12 85 13 [5,1,0,9,10,11,2,0,8,4,3] [] [] t181252 = true := by
  dsimp only [t181252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199179_ok]
  decide +kernel
def t181251 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t181251_ok : checkTreeNode 12 85 13 [5,1,0,9,0,8,2,12,11,4,3] [] [] t181251 = true := by
  decide +kernel
def t181250 : CertTree := (.branch false t199176 [(2,t199177),(7,t199178)])
theorem t181250_ok : checkTreeNode 12 85 13 [5,1,0,9,12,8,2,0,11,4,3] [] [] t181250 = true := by
  dsimp only [t181250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199176_ok,t199177_ok,t199178_ok]
  decide +kernel
def t181249 : CertTree := (.conflictDup 0 3 8 11)
theorem t181249_ok : checkTreeNode 12 85 13 [5,1,12,9,0,8,2,0,11,4,3] [] [] t181249 = true := by
  decide +kernel
def t181248 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181248_ok : checkTreeNode 12 85 13 [5,1,0,9,0,8,2,0,11,4,3] [12] [] t181248 = true := by
  decide +kernel
def t181247 : CertTree := (.conflictDup 4 6 8 11)
theorem t181247_ok : checkTreeNode 12 85 13 [5,1,0,9,11,8,2,0,12,4,3] [] [] t181247 = true := by
  decide +kernel
def t181246 : CertTree := (.branch false t199173 [(2,t199174),(8,t199175)])
theorem t181246_ok : checkTreeNode 12 85 13 [5,1,0,9,11,8,2,12,0,4,3] [] [] t181246 = true := by
  dsimp only [t181246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199173_ok,t199174_ok,t199175_ok]
  decide +kernel
def t181245 : CertTree := (.conflictDup 2 4 4 7)
theorem t181245_ok : checkTreeNode 12 85 13 [5,1,12,9,11,8,2,0,0,4,3] [] [] t181245 = true := by
  decide +kernel
def t181244 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181244_ok : checkTreeNode 12 85 13 [5,1,0,9,11,8,2,0,0,4,3] [12] [] t181244 = true := by
  decide +kernel
def t181243 : CertTree := (.conflictDup 4 7 8 11)
theorem t181243_ok : checkTreeNode 12 85 13 [5,1,0,10,8,9,2,0,12,4,3] [] [] t181243 = true := by
  decide +kernel
def t181242 : CertTree := (.branch false t199170 [(2,t199171),(8,t199172)])
theorem t181242_ok : checkTreeNode 12 85 13 [5,1,0,10,8,9,2,12,0,4,3] [] [] t181242 = true := by
  dsimp only [t181242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199170_ok,t199171_ok,t199172_ok]
  decide +kernel
def t181241 : CertTree := (.conflictDup 0 3 3 5)
theorem t181241_ok : checkTreeNode 12 85 13 [5,1,12,10,8,9,2,0,0,4,3] [] [] t181241 = true := by
  decide +kernel
def t181240 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181240_ok : checkTreeNode 12 85 13 [5,1,0,10,8,9,2,0,0,4,3] [12] [] t181240 = true := by
  decide +kernel
def t181239 : CertTree := (.advance 8 10 t199169)
theorem t181239_ok : checkTreeNode 12 85 13 [5,1,0,8,11,10,2,0,9,4,3] [] [] t181239 = true := by
  dsimp only [t181239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199169_ok]
  decide +kernel
def t181238 : CertTree := (.conflictDup 6 8 8 10)
theorem t181238_ok : checkTreeNode 12 85 13 [5,1,0,8,0,9,2,12,10,4,3] [] [] t181238 = true := by
  decide +kernel
def t181237 : CertTree := (.branch false t199166 [(2,t199167),(7,t199168)])
theorem t181237_ok : checkTreeNode 12 85 13 [5,1,0,8,12,9,2,0,10,4,3] [] [] t181237 = true := by
  dsimp only [t181237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199166_ok,t199167_ok,t199168_ok]
  decide +kernel
def t181236 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t181236_ok : checkTreeNode 12 85 13 [5,1,12,8,0,9,2,0,10,4,3] [] [] t181236 = true := by
  decide +kernel
def t181235 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181235_ok : checkTreeNode 12 85 13 [5,1,0,8,0,9,2,0,10,4,3] [12] [] t181235 = true := by
  decide +kernel
def t181234 : CertTree := (.conflictDup 4 6 8 11)
theorem t181234_ok : checkTreeNode 12 85 13 [5,1,0,8,10,9,2,0,12,4,3] [] [] t181234 = true := by
  decide +kernel
def t181233 : CertTree := (.branch false t199163 [(2,t199164),(8,t199165)])
theorem t181233_ok : checkTreeNode 12 85 13 [5,1,0,8,10,9,2,12,0,4,3] [] [] t181233 = true := by
  dsimp only [t181233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199163_ok,t199164_ok,t199165_ok]
  decide +kernel
def t181232 : CertTree := (.conflictDup 1 4 4 7)
theorem t181232_ok : checkTreeNode 12 85 13 [5,1,12,8,10,9,2,0,0,4,3] [] [] t181232 = true := by
  decide +kernel
def t181231 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181231_ok : checkTreeNode 12 85 13 [5,1,0,8,10,9,2,0,0,4,3] [12] [] t181231 = true := by
  decide +kernel
def t181230 : CertTree := (.branch false t199160 [(2,t199161),(7,t199162)])
theorem t181230_ok : checkTreeNode 12 85 13 [5,1,0,8,9,10,2,0,11,4,3] [] [] t181230 = true := by
  dsimp only [t181230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199160_ok,t199161_ok,t199162_ok]
  decide +kernel
def t150282 : CertTree := (.conflictDup 3 5 7 9)
theorem t150282_ok : checkTreeNode 12 85 12 [5,1,0,10,9,0,2,11,8,4,3] [] [] t150282 = true := by
  decide +kernel
def t150281 : CertTree := (.advance 8 10 t181253)
theorem t150281_ok : checkTreeNode 12 85 12 [5,1,0,10,9,11,2,0,8,4,3] [] [] t150281 = true := by
  dsimp only [t150281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181253_ok]
  decide +kernel
def t150280 : CertTree := (.conflictDup 1 3 8 10)
theorem t150280_ok : checkTreeNode 12 85 12 [5,1,11,10,9,0,2,0,8,4,3] [] [] t150280 = true := by
  decide +kernel
def t150279 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150279_ok : checkTreeNode 12 85 12 [5,1,0,10,9,0,2,0,8,4,3] [11] [] t150279 = true := by
  decide +kernel
def t150278 : CertTree := (.conflictDup 3 5 7 9)
theorem t150278_ok : checkTreeNode 12 85 12 [5,1,0,9,10,0,2,11,8,4,3] [] [] t150278 = true := by
  decide +kernel
def t150277 : CertTree := (.advance 8 10 t181252)
theorem t150277_ok : checkTreeNode 12 85 12 [5,1,0,9,10,11,2,0,8,4,3] [] [] t150277 = true := by
  dsimp only [t150277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181252_ok]
  decide +kernel
def t150276 : CertTree := (.conflictDup 1 3 8 10)
theorem t150276_ok : checkTreeNode 12 85 12 [5,1,11,9,10,0,2,0,8,4,3] [] [] t150276 = true := by
  decide +kernel
def t150275 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150275_ok : checkTreeNode 12 85 12 [5,1,0,9,10,0,2,0,8,4,3] [11] [] t150275 = true := by
  decide +kernel
def t150274 : CertTree := (.branch false t181248 [(2,t181249),(4,t181250),(7,t181251)])
theorem t150274_ok : checkTreeNode 12 85 12 [5,1,0,9,0,8,2,0,11,4,3] [] [] t150274 = true := by
  dsimp only [t150274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181248_ok,t181249_ok,t181250_ok,t181251_ok]
  decide +kernel
def t150273 : CertTree := (.dual 10001 [(141,p 0x5cb4a05a4e2d262641483c718838c2),(704,p 0x5cb4a05a4e25262239482c518820c2),(1127,p 0x4a5214a50e18c4)] [])
theorem t150273_ok : checkTreeNode 12 85 12 [5,1,0,9,0,8,2,11,0,4,3] [] [] t150273 = true := by
  decide +kernel
def t150272 : CertTree := (.branch false t181244 [(2,t181245),(7,t181246),(8,t181247)])
theorem t150272_ok : checkTreeNode 12 85 12 [5,1,0,9,11,8,2,0,0,4,3] [] [] t150272 = true := by
  dsimp only [t150272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181244_ok,t181245_ok,t181246_ok,t181247_ok]
  decide +kernel
def t150271 : CertTree := (.dual 5 [(1,p 0x5d121071a2948),(1,p 0x1544841c294a),(1,p 0x8420294a)] [])
theorem t150271_ok : checkTreeNode 12 85 12 [5,1,11,9,0,8,2,0,0,4,3] [] [] t150271 = true := by
  decide +kernel
def t150270 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150270_ok : checkTreeNode 12 85 12 [5,1,0,9,0,8,2,0,0,4,3] [11] [] t150270 = true := by
  decide +kernel
def t150269 : CertTree := (.conflictDup 6 8 8 10)
theorem t150269_ok : checkTreeNode 12 85 12 [5,1,0,10,8,0,2,11,9,4,3] [] [] t150269 = true := by
  decide +kernel
def t150268 : CertTree := (.conflictDup 5 7 8 10)
theorem t150268_ok : checkTreeNode 12 85 12 [5,1,0,10,8,11,2,0,9,4,3] [] [] t150268 = true := by
  decide +kernel
def t150267 : CertTree := (.dual 10 [(1,p 0x1325071e398a),(2,p 0x1321071e318a)] [])
theorem t150267_ok : checkTreeNode 12 85 12 [5,1,11,10,8,0,2,0,9,4,3] [] [] t150267 = true := by
  decide +kernel
def t150266 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150266_ok : checkTreeNode 12 85 12 [5,1,0,10,8,0,2,0,9,4,3] [11] [] t150266 = true := by
  decide +kernel
def t150265 : CertTree := (.branch false t181240 [(2,t181241),(7,t181242),(8,t181243)])
theorem t150265_ok : checkTreeNode 12 85 12 [5,1,0,10,8,9,2,0,0,4,3] [] [] t150265 = true := by
  dsimp only [t150265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181240_ok,t181241_ok,t181242_ok,t181243_ok]
  decide +kernel
def t150264 : CertTree := (.conflictDup 4 6 8 11)
theorem t150264_ok : checkTreeNode 12 85 12 [5,1,0,9,8,10,2,0,11,4,3] [] [] t150264 = true := by
  decide +kernel
def t150263 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150263_ok : checkTreeNode 12 85 12 [5,1,0,9,8,10,2,11,0,4,3] [] [] t150263 = true := by
  decide +kernel
def t150262 : CertTree := (.conflictDup 1 3 5 7)
theorem t150262_ok : checkTreeNode 12 85 12 [5,1,11,9,8,10,2,0,0,4,3] [] [] t150262 = true := by
  decide +kernel
def t150261 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150261_ok : checkTreeNode 12 85 12 [5,1,0,9,8,10,2,0,0,4,3] [11] [] t150261 = true := by
  decide +kernel
def t150260 : CertTree := (.conflictDup 6 8 8 10)
theorem t150260_ok : checkTreeNode 12 85 12 [5,1,0,8,0,10,2,11,9,4,3] [] [] t150260 = true := by
  decide +kernel
def t150259 : CertTree := (.advance 5 7 t181239)
theorem t150259_ok : checkTreeNode 12 85 12 [5,1,0,8,11,10,2,0,9,4,3] [] [] t150259 = true := by
  dsimp only [t150259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181239_ok]
  decide +kernel
def t150258 : CertTree := (.conflictDup 1 3 5 7)
theorem t150258_ok : checkTreeNode 12 85 12 [5,1,11,8,0,10,2,0,9,4,3] [] [] t150258 = true := by
  decide +kernel
def t150257 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150257_ok : checkTreeNode 12 85 12 [5,1,0,8,0,10,2,0,9,4,3] [11] [] t150257 = true := by
  decide +kernel
def t150256 : CertTree := (.conflictDup 6 8 8 10)
theorem t150256_ok : checkTreeNode 12 85 12 [5,1,0,8,10,0,2,11,9,4,3] [] [] t150256 = true := by
  decide +kernel
def t150255 : CertTree := (.conflictDup 5 7 8 10)
theorem t150255_ok : checkTreeNode 12 85 12 [5,1,0,8,10,11,2,0,9,4,3] [] [] t150255 = true := by
  decide +kernel
def t150254 : CertTree := (.dual 10000 [(3333,p 0x4c841c398c),(3334,p 0x318c)] [])
theorem t150254_ok : checkTreeNode 12 85 12 [5,1,11,8,10,0,2,0,9,4,3] [] [] t150254 = true := by
  decide +kernel
def t150253 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150253_ok : checkTreeNode 12 85 12 [5,1,0,8,10,0,2,0,9,4,3] [11] [] t150253 = true := by
  decide +kernel
def t150252 : CertTree := (.branch false t181235 [(2,t181236),(4,t181237),(7,t181238)])
theorem t150252_ok : checkTreeNode 12 85 12 [5,1,0,8,0,9,2,0,10,4,3] [] [] t150252 = true := by
  dsimp only [t150252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181235_ok,t181236_ok,t181237_ok,t181238_ok]
  decide +kernel
def t150251 : CertTree := (.branch false t181231 [(2,t181232),(7,t181233),(8,t181234)])
theorem t150251_ok : checkTreeNode 12 85 12 [5,1,0,8,10,9,2,0,0,4,3] [] [] t150251 = true := by
  dsimp only [t150251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181231_ok,t181232_ok,t181233_ok,t181234_ok]
  decide +kernel
def t150250 : CertTree := (.advance 5 7 t181230)
theorem t150250_ok : checkTreeNode 12 85 12 [5,1,0,8,9,10,2,0,11,4,3] [] [] t150250 = true := by
  dsimp only [t150250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181230_ok]
  decide +kernel
def t150249 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150249_ok : checkTreeNode 12 85 12 [5,1,0,8,9,10,2,11,0,4,3] [] [] t150249 = true := by
  decide +kernel
def t150248 : CertTree := (.conflictDup 1 3 5 7)
theorem t150248_ok : checkTreeNode 12 85 12 [5,1,11,8,9,10,2,0,0,4,3] [] [] t150248 = true := by
  decide +kernel
def t150247 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150247_ok : checkTreeNode 12 85 12 [5,1,0,8,9,10,2,0,0,4,3] [11] [] t150247 = true := by
  decide +kernel
def t110842 : CertTree := (.conflictDup 6 8 8 10)
theorem t110842_ok : checkTreeNode 12 85 11 [5,1,0,0,9,0,2,10,8,4,3] [] [] t110842 = true := by
  decide +kernel
def t110841 : CertTree := (.conflictDup 5 7 8 10)
theorem t110841_ok : checkTreeNode 12 85 11 [5,1,0,0,9,10,2,0,8,4,3] [] [] t110841 = true := by
  decide +kernel
def t110840 : CertTree := (.branch false t150279 [(2,t150280),(5,t150281),(7,t150282)])
theorem t110840_ok : checkTreeNode 12 85 11 [5,1,0,10,9,0,2,0,8,4,3] [] [] t110840 = true := by
  dsimp only [t110840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150279_ok,t150280_ok,t150281_ok,t150282_ok]
  decide +kernel
def t110839 : CertTree := (.dual 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] [])
theorem t110839_ok : checkTreeNode 12 85 11 [5,1,10,0,9,0,2,0,8,4,3] [] [] t110839 = true := by
  decide +kernel
def t110838 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110838_ok : checkTreeNode 12 85 11 [5,1,0,0,9,0,2,0,8,4,3] [10] [] t110838 = true := by
  decide +kernel
def t110837 : CertTree := (.conflictDup 6 8 8 10)
theorem t110837_ok : checkTreeNode 12 85 11 [5,1,0,9,0,0,2,10,8,4,3] [] [] t110837 = true := by
  decide +kernel
def t110836 : CertTree := (.conflictDup 5 7 8 10)
theorem t110836_ok : checkTreeNode 12 85 11 [5,1,0,9,0,10,2,0,8,4,3] [] [] t110836 = true := by
  decide +kernel
def t110835 : CertTree := (.branch false t150275 [(2,t150276),(5,t150277),(7,t150278)])
theorem t110835_ok : checkTreeNode 12 85 11 [5,1,0,9,10,0,2,0,8,4,3] [] [] t110835 = true := by
  dsimp only [t110835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150275_ok,t150276_ok,t150277_ok,t150278_ok]
  decide +kernel
def t110834 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t110834_ok : checkTreeNode 12 85 11 [5,1,10,9,0,0,2,0,8,4,3] [] [] t110834 = true := by
  decide +kernel
def t110833 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110833_ok : checkTreeNode 12 85 11 [5,1,0,9,0,0,2,0,8,4,3] [10] [] t110833 = true := by
  decide +kernel
def t110832 : CertTree := (.branch false t150270 [(2,t150271),(4,t150272),(7,t150273),(8,t150274)])
theorem t110832_ok : checkTreeNode 12 85 11 [5,1,0,9,0,8,2,0,0,4,3] [] [] t110832 = true := by
  dsimp only [t110832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150270_ok,t150271_ok,t150272_ok,t150273_ok,t150274_ok]
  decide +kernel
def t110831 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110831_ok : checkTreeNode 12 85 11 [5,1,0,0,8,0,2,10,9,4,3] [] [] t110831 = true := by
  decide +kernel
def t110830 : CertTree := (.dual 10000 [(1667,p 0x992838b1c318818c2),(1666,p 0x890838b1c318818c2)] [])
theorem t110830_ok : checkTreeNode 12 85 11 [5,1,0,0,8,10,2,0,9,4,3] [] [] t110830 = true := by
  decide +kernel
def t110829 : CertTree := (.branch false t150266 [(2,t150267),(5,t150268),(7,t150269)])
theorem t110829_ok : checkTreeNode 12 85 11 [5,1,0,10,8,0,2,0,9,4,3] [] [] t110829 = true := by
  dsimp only [t110829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150266_ok,t150267_ok,t150268_ok,t150269_ok]
  decide +kernel
def t110828 : CertTree := (.conflictDup 0 3 8 11)
theorem t110828_ok : checkTreeNode 12 85 11 [5,1,10,0,8,0,2,0,9,4,3] [] [] t110828 = true := by
  decide +kernel
def t110827 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110827_ok : checkTreeNode 12 85 11 [5,1,0,0,8,0,2,0,9,4,3] [10] [] t110827 = true := by
  decide +kernel
def t110826 : CertTree := (.conflictDup 4 6 8 11)
theorem t110826_ok : checkTreeNode 12 85 11 [5,1,0,0,8,9,2,0,10,4,3] [] [] t110826 = true := by
  decide +kernel
def t110825 : CertTree := (.dual 10000 [(3333,p 0x16948b1c318818c2),(3334,p 0x2108)] [])
theorem t110825_ok : checkTreeNode 12 85 11 [5,1,0,0,8,9,2,10,0,4,3] [] [] t110825 = true := by
  decide +kernel
def t110824 : CertTree := (.advance 5 7 t150265)
theorem t110824_ok : checkTreeNode 12 85 11 [5,1,0,10,8,9,2,0,0,4,3] [] [] t110824 = true := by
  dsimp only [t110824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150265_ok]
  decide +kernel
def t110823 : CertTree := (.conflictDup 1 3 5 7)
theorem t110823_ok : checkTreeNode 12 85 11 [5,1,10,0,8,9,2,0,0,4,3] [] [] t110823 = true := by
  decide +kernel
def t110822 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110822_ok : checkTreeNode 12 85 11 [5,1,0,0,8,9,2,0,0,4,3] [10] [] t110822 = true := by
  decide +kernel
def t110821 : CertTree := (.conflictDup 3 5 8 11)
theorem t110821_ok : checkTreeNode 12 85 11 [5,1,0,9,8,0,2,0,10,4,3] [] [] t110821 = true := by
  decide +kernel
def t110820 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t110820_ok : checkTreeNode 12 85 11 [5,1,0,9,8,0,2,10,0,4,3] [] [] t110820 = true := by
  decide +kernel
def t110819 : CertTree := (.branch false t150261 [(2,t150262),(7,t150263),(8,t150264)])
theorem t110819_ok : checkTreeNode 12 85 11 [5,1,0,9,8,10,2,0,0,4,3] [] [] t110819 = true := by
  dsimp only [t110819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150261_ok,t150262_ok,t150263_ok,t150264_ok]
  decide +kernel
def t110818 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t110818_ok : checkTreeNode 12 85 11 [5,1,10,9,8,0,2,0,0,4,3] [] [] t110818 = true := by
  decide +kernel
def t110817 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110817_ok : checkTreeNode 12 85 11 [5,1,0,9,8,0,2,0,0,4,3] [10] [] t110817 = true := by
  decide +kernel
def t110816 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110816_ok : checkTreeNode 12 85 11 [5,1,0,8,0,0,2,10,9,4,3] [] [] t110816 = true := by
  decide +kernel
def t110815 : CertTree := (.branch false t150257 [(2,t150258),(4,t150259),(7,t150260)])
theorem t110815_ok : checkTreeNode 12 85 11 [5,1,0,8,0,10,2,0,9,4,3] [] [] t110815 = true := by
  dsimp only [t110815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150257_ok,t150258_ok,t150259_ok,t150260_ok]
  decide +kernel
def t110814 : CertTree := (.branch false t150253 [(2,t150254),(5,t150255),(7,t150256)])
theorem t110814_ok : checkTreeNode 12 85 11 [5,1,0,8,10,0,2,0,9,4,3] [] [] t110814 = true := by
  dsimp only [t110814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150253_ok,t150254_ok,t150255_ok,t150256_ok]
  decide +kernel
def t110813 : CertTree := (.conflictDup 0 3 8 11)
theorem t110813_ok : checkTreeNode 12 85 11 [5,1,10,8,0,0,2,0,9,4,3] [] [] t110813 = true := by
  decide +kernel
def t110812 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110812_ok : checkTreeNode 12 85 11 [5,1,0,8,0,0,2,0,9,4,3] [10] [] t110812 = true := by
  decide +kernel
def t110811 : CertTree := (.advance 5 7 t150252)
theorem t110811_ok : checkTreeNode 12 85 11 [5,1,0,8,0,9,2,0,10,4,3] [] [] t110811 = true := by
  dsimp only [t110811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150252_ok]
  decide +kernel
def t110810 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e25262239482c518820c2),(1667,p 0x4a5214a50e18c4),(833,p 0x294a)] [])
theorem t110810_ok : checkTreeNode 12 85 11 [5,1,0,8,0,9,2,10,0,4,3] [] [] t110810 = true := by
  decide +kernel
def t110809 : CertTree := (.advance 5 7 t150251)
theorem t110809_ok : checkTreeNode 12 85 11 [5,1,0,8,10,9,2,0,0,4,3] [] [] t110809 = true := by
  dsimp only [t110809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150251_ok]
  decide +kernel
def t110808 : CertTree := (.conflictDup 1 3 5 7)
theorem t110808_ok : checkTreeNode 12 85 11 [5,1,10,8,0,9,2,0,0,4,3] [] [] t110808 = true := by
  decide +kernel
def t110807 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110807_ok : checkTreeNode 12 85 11 [5,1,0,8,0,9,2,0,0,4,3] [10] [] t110807 = true := by
  decide +kernel
def t110806 : CertTree := (.conflictDup 3 5 8 11)
theorem t110806_ok : checkTreeNode 12 85 11 [5,1,0,8,9,0,2,0,10,4,3] [] [] t110806 = true := by
  decide +kernel
def t110805 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t110805_ok : checkTreeNode 12 85 11 [5,1,0,8,9,0,2,10,0,4,3] [] [] t110805 = true := by
  decide +kernel
def t110804 : CertTree := (.branch false t150247 [(2,t150248),(7,t150249),(8,t150250)])
theorem t110804_ok : checkTreeNode 12 85 11 [5,1,0,8,9,10,2,0,0,4,3] [] [] t110804 = true := by
  dsimp only [t110804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150247_ok,t150248_ok,t150249_ok,t150250_ok]
  decide +kernel
def t110803 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t110803_ok : checkTreeNode 12 85 11 [5,1,10,8,9,0,2,0,0,4,3] [] [] t110803 = true := by
  decide +kernel
def t110802 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110802_ok : checkTreeNode 12 85 11 [5,1,0,8,9,0,2,0,0,4,3] [10] [] t110802 = true := by
  decide +kernel
def t72784 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t72784_ok : checkTreeNode 12 85 10 [5,1,0,0,0,0,2,9,8,4,3] [] [] t72784 = true := by
  decide +kernel
def t72783 : CertTree := (.dual 5 [(1,p 0x22420e34b1c318818c2),(1,p 0x1121071648e18c4),(1,p 0x2108162108),(1,p 0x2108)] [])
theorem t72783_ok : checkTreeNode 12 85 10 [5,1,0,0,0,9,2,0,8,4,3] [] [] t72783 = true := by
  decide +kernel
def t72782 : CertTree := (.branch false t110838 [(2,t110839),(3,t110840),(5,t110841),(7,t110842)])
theorem t72782_ok : checkTreeNode 12 85 10 [5,1,0,0,9,0,2,0,8,4,3] [] [] t72782 = true := by
  dsimp only [t72782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110838_ok,t110839_ok,t110840_ok,t110841_ok,t110842_ok]
  decide +kernel
def t72781 : CertTree := (.branch false t110833 [(2,t110834),(4,t110835),(5,t110836),(7,t110837)])
theorem t72781_ok : checkTreeNode 12 85 10 [5,1,0,9,0,0,2,0,8,4,3] [] [] t72781 = true := by
  dsimp only [t72781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110833_ok,t110834_ok,t110835_ok,t110836_ok,t110837_ok]
  decide +kernel
def t72780 : CertTree := (.conflictDup 0 3 8 11)
theorem t72780_ok : checkTreeNode 12 85 10 [5,1,9,0,0,0,2,0,8,4,3] [] [] t72780 = true := by
  decide +kernel
def t72779 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t72779_ok : checkTreeNode 12 85 10 [5,1,0,0,0,0,2,0,8,4,3] [9] [] t72779 = true := by
  decide +kernel
def t72778 : CertTree := (.dual 5 [(1,p 0x22420e34b1c318818c2),(1,p 0x1121071648e18c4),(1,p 0x2108162108),(1,p 0x2108)] [])
theorem t72778_ok : checkTreeNode 12 85 10 [5,1,0,0,0,8,2,0,9,4,3] [] [] t72778 = true := by
  decide +kernel
def t72777 : CertTree := (.dual 25 [(2,p 0xb96940b49c524c44f2c518820c2),(3,p 0x4a522c91c318818c2),(4,p 0x162108)] [])
theorem t72777_ok : checkTreeNode 12 85 10 [5,1,0,0,0,8,2,9,0,4,3] [] [] t72777 = true := by
  decide +kernel
def t72776 : CertTree := (.dual 10000 [(3333,p 0x5d1210710830b1c318818c2),(3334,p 0x2108)] [])
theorem t72776_ok : checkTreeNode 12 85 10 [5,1,0,0,9,8,2,0,0,4,3] [] [] t72776 = true := by
  decide +kernel
def t72775 : CertTree := (.advance 5 7 t110832)
theorem t72775_ok : checkTreeNode 12 85 10 [5,1,0,9,0,8,2,0,0,4,3] [] [] t72775 = true := by
  dsimp only [t72775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110832_ok]
  decide +kernel
def t72774 : CertTree := (.conflictDup 1 3 5 7)
theorem t72774_ok : checkTreeNode 12 85 10 [5,1,9,0,0,8,2,0,0,4,3] [] [] t72774 = true := by
  decide +kernel
def t72773 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72773_ok : checkTreeNode 12 85 10 [5,1,0,0,0,8,2,0,0,4,3] [9] [] t72773 = true := by
  decide +kernel
def t72772 : CertTree := (.branch false t110827 [(2,t110828),(3,t110829),(5,t110830),(7,t110831)])
theorem t72772_ok : checkTreeNode 12 85 10 [5,1,0,0,8,0,2,0,9,4,3] [] [] t72772 = true := by
  dsimp only [t72772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110827_ok,t110828_ok,t110829_ok,t110830_ok,t110831_ok]
  decide +kernel
def t72771 : CertTree := (.dual 9998 [(476,p 0xb96940b49c990628f2c518828c2),(476,p 0xb96940b49c890628f2c518820c2),(953,p 0x12948731848e18c4)] [])
theorem t72771_ok : checkTreeNode 12 85 10 [5,1,0,0,8,0,2,9,0,4,3] [] [] t72771 = true := by
  decide +kernel
def t72770 : CertTree := (.branch false t110822 [(2,t110823),(3,t110824),(7,t110825),(8,t110826)])
theorem t72770_ok : checkTreeNode 12 85 10 [5,1,0,0,8,9,2,0,0,4,3] [] [] t72770 = true := by
  dsimp only [t72770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110822_ok,t110823_ok,t110824_ok,t110825_ok,t110826_ok]
  decide +kernel
def t72769 : CertTree := (.branch false t110817 [(2,t110818),(5,t110819),(7,t110820),(8,t110821)])
theorem t72769_ok : checkTreeNode 12 85 10 [5,1,0,9,8,0,2,0,0,4,3] [] [] t72769 = true := by
  dsimp only [t72769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110817_ok,t110818_ok,t110819_ok,t110820_ok,t110821_ok]
  decide +kernel
def t72768 : CertTree := (.dual 16 [(1,p 0xbae5a0e44831478a41852082902),(1,p 0x5d121071e398a2c420c2104),(2,p 0x2a89083873182108)] [])
theorem t72768_ok : checkTreeNode 12 85 10 [5,1,9,0,8,0,2,0,0,4,3] [] [] t72768 = true := by
  decide +kernel
def t72767 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72767_ok : checkTreeNode 12 85 10 [5,1,0,0,8,0,2,0,0,4,3] [9] [] t72767 = true := by
  decide +kernel
def t72766 : CertTree := (.branch false t110812 [(2,t110813),(4,t110814),(5,t110815),(7,t110816)])
theorem t72766_ok : checkTreeNode 12 85 10 [5,1,0,8,0,0,2,0,9,4,3] [] [] t72766 = true := by
  dsimp only [t72766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110812_ok,t110813_ok,t110814_ok,t110815_ok,t110816_ok]
  decide +kernel
def t72765 : CertTree := (.dual 9999 [(476,p 0xb96940b49c9a2394834518828c2),(476,p 0xb96940b49c9a239482c518820c2),(477,p 0x25291e294a1c318818c2)] [])
theorem t72765_ok : checkTreeNode 12 85 10 [5,1,0,8,0,0,2,9,0,4,3] [] [] t72765 = true := by
  decide +kernel
def t72764 : CertTree := (.branch false t110807 [(2,t110808),(4,t110809),(7,t110810),(8,t110811)])
theorem t72764_ok : checkTreeNode 12 85 10 [5,1,0,8,0,9,2,0,0,4,3] [] [] t72764 = true := by
  dsimp only [t72764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110807_ok,t110808_ok,t110809_ok,t110810_ok,t110811_ok]
  decide +kernel
def t72763 : CertTree := (.branch false t110802 [(2,t110803),(5,t110804),(7,t110805),(8,t110806)])
theorem t72763_ok : checkTreeNode 12 85 10 [5,1,0,8,9,0,2,0,0,4,3] [] [] t72763 = true := by
  dsimp only [t72763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110802_ok,t110803_ok,t110804_ok,t110805_ok,t110806_ok]
  decide +kernel
def t72762 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t72762_ok : checkTreeNode 12 85 10 [5,1,9,8,0,0,2,0,0,4,3] [] [] t72762 = true := by
  decide +kernel
def t72761 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72761_ok : checkTreeNode 12 85 10 [5,1,0,8,0,0,2,0,0,4,3] [9] [] t72761 = true := by
  decide +kernel
def t39330 : CertTree := (.branch false t72779 [(2,t72780),(3,t72781),(4,t72782),(5,t72783),(7,t72784)])
theorem t39330_ok : checkTreeNode 12 85 9 [5,1,0,0,0,0,2,0,8,4,3] [] [] t39330 = true := by
  dsimp only [t39330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72779_ok,t72780_ok,t72781_ok,t72782_ok,t72783_ok,t72784_ok]
  decide +kernel
def t39329 : CertTree := (.dual 10003 [(237,p 0x172d2816939544f34518828c2),(414,p 0x172d2816939344f34518828c2),(237,p 0x172d2816939344f2c518820c2),(59,p 0x172d281493913cb24418820c2),(414,p 0x12948f2c91c318818c2)] [])
theorem t39329_ok : checkTreeNode 12 85 9 [5,1,0,0,0,0,2,8,0,4,3] [] [] t39329 = true := by
  decide +kernel
def t39328 : CertTree := (.branch false t72773 [(2,t72774),(3,t72775),(4,t72776),(7,t72777),(8,t72778)])
theorem t39328_ok : checkTreeNode 12 85 9 [5,1,0,0,0,8,2,0,0,4,3] [] [] t39328 = true := by
  dsimp only [t39328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72773_ok,t72774_ok,t72775_ok,t72776_ok,t72777_ok,t72778_ok]
  decide +kernel
def t39327 : CertTree := (.branch false t72767 [(2,t72768),(3,t72769),(5,t72770),(7,t72771),(8,t72772)])
theorem t39327_ok : checkTreeNode 12 85 9 [5,1,0,0,8,0,2,0,0,4,3] [] [] t39327 = true := by
  dsimp only [t39327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72767_ok,t72768_ok,t72769_ok,t72770_ok,t72771_ok,t72772_ok]
  decide +kernel
def t39326 : CertTree := (.branch false t72761 [(2,t72762),(4,t72763),(5,t72764),(7,t72765),(8,t72766)])
theorem t39326_ok : checkTreeNode 12 85 9 [5,1,0,8,0,0,2,0,0,4,3] [] [] t39326 = true := by
  dsimp only [t39326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72761_ok,t72762_ok,t72763_ok,t72764_ok,t72765_ok,t72766_ok]
  decide +kernel
def t39325 : CertTree := (.dual 5 [(1,p 0xba2420e3cb24420c2104),(1,p 0x1544841c7962108),(1,p 0x84206962108)] [])
theorem t39325_ok : checkTreeNode 12 85 9 [5,1,8,0,0,0,2,0,0,4,3] [] [] t39325 = true := by
  decide +kernel
def t39324 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t39324_ok : checkTreeNode 12 85 9 [5,1,0,0,0,0,2,0,0,4,3] [8] [] t39324 = true := by
  decide +kernel
def t19516 : CertTree := (.branch false t39324 [(2,t39325),(3,t39326),(4,t39327),(5,t39328),(7,t39329),(8,t39330)])
theorem t19516_ok : checkTreeNode 12 85 8 [5,1,0,0,0,0,2,0,0,4,3] [] [] t19516 = true := by
  dsimp only [t19516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39324_ok,t39325_ok,t39326_ok,t39327_ok,t39328_ok,t39329_ok,t39330_ok]
  decide +kernel
def t8960 : CertTree := (.advance 9 11 t19516)
theorem t8960_ok : checkTreeNode 12 85 7 [5,1,0,0,0,0,2,0,0,4,3] [] [] t8960 = true := by
  dsimp only [t8960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19516_ok]
  decide +kernel
def t3387 : CertTree := (.dual 9999 [(769,p 0x172d072a79e58a3109),(769,p 0x1121071e6963863107),(770,p 0x1a5963863105)] [])
theorem t3387_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,2,0,5,4,3] [] [] t3387 = true := by
  decide +kernel
def t3386 : CertTree := (.conflictDup 6 8 9 11)
theorem t3386_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,2,5,0,4,3] [] [] t3386 = true := by
  decide +kernel
def t3385 : CertTree := (.conflictDup 5 7 9 11)
theorem t3385_ok : checkTreeNode 12 85 6 [0,1,0,0,0,5,2,0,0,4,3] [] [] t3385 = true := by
  decide +kernel
def t3384 : CertTree := (.dual 10000 [(106,p 0x2eb9683972cc52288e310f),(639,p 0x2eb96839120c51e58a310b),(851,p 0x2e890838f18c5163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t3384_ok : checkTreeNode 12 85 6 [0,1,0,0,5,0,2,0,0,4,3] [] [] t3384 = true := by
  decide +kernel
def t3383 : CertTree := (.dual 10002 [(213,p 0x2eb9683933c729058a310b),(425,p 0x2eb9683913c729058a310b),(213,p 0x2eb9683913c729058a3109),(426,p 0x2e99283913c72904883109),(425,p 0xe6305),(3404,p 0x3)] [])
theorem t3383_ok : checkTreeNode 12 85 6 [0,1,0,5,0,0,2,0,0,4,3] [] [] t3383 = true := by
  decide +kernel
def t3382 : CertTree := (.dual 48 [(2,p 0x2eb96839344f18830a410b),(1,p 0x2eb9283913cd1483084109),(2,p 0x2eb9083913cd1083084109),(3,p 0x5d121071e68a4207),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t3382_ok : checkTreeNode 12 85 6 [0,1,5,0,0,0,2,0,0,4,3] [] [] t3382 = true := by
  decide +kernel
def t3381 : CertTree := (.advance 0 2 t8960)
theorem t3381_ok : checkTreeNode 12 85 6 [5,1,0,0,0,0,2,0,0,4,3] [] [] t3381 = true := by
  dsimp only [t3381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8960_ok]
  decide +kernel
def t3380 : CertTree := (.dual 48 [(2,p 0x5d72d072689e68a310b),(1,p 0x5d725072279a5883109),(2,p 0x5d721072279a4883109),(3,p 0x5d121071e6963863107),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t3380_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,2,0,0,4,3] [5] [] t3380 = true := by
  decide +kernel
def t1036 : CertTree := (.dual 8 [(1,p 0x5d75513c729058a3109),(1,p 0xc6305),(2,p 0x3)] [])
theorem t1036_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,0,0,0,2,3] [] [] t1036 = true := by
  decide +kernel
def t1035 : CertTree := (.conflictDup 1 3 9 11)
theorem t1035_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,0,0,0,2,3] [] [] t1035 = true := by
  decide +kernel
def t1034 : CertTree := (.conflictDup 0 2 9 11)
theorem t1034_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,0,0,0,2,3] [] [] t1034 = true := by
  decide +kernel
def t1033 : CertTree := (.dual 48 [(2,p 0xbaeba689e68a310b),(1,p 0xbae9a279a5883109),(2,p 0xbae8a279a4883109),(3,p 0xba289e6963863107),(1,p 0x2279a5884205),(15,p 0x3)] [])
theorem t1033_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,0,0,2,3] [4] [] t1033 = true := by
  decide +kernel
def t1013 : CertTree := (.dual 10 [(1,p 0x2e9a279a5883109),(1,p 0x2289e6963863107),(1,p 0x2279a5884205),(1,p 0x3)] [])
theorem t1013_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,0,2,4,3] [] [] t1013 = true := by
  decide +kernel
def t1012 : CertTree := (.dual 48 [(2,p 0xb96a48b520ba689e68a310b),(1,p 0xb96a48b5209a279a5883109),(2,p 0xb96a48b5208a279a4883109),(3,p 0x5cb52489e6963863107),(1,p 0xb52879a5884205),(15,p 0x3)] [])
theorem t1012_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,4,2,0,3] [] [] t1012 = true := by
  decide +kernel
def t1011 : CertTree := (.dual 10000 [(113,p 0xb96a4972d072689e58a310b),(338,p 0xb96a4972d072679e58a310b),(112,p 0xb96a4972d072679e58a3109),(85,p 0xb96a49325072279e4883107),(789,p 0xb96a49325071e7964883107),(225,p 0xb96a49321071e7963863107),(366,p 0x1729491e5884205)] [])
theorem t1011_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,4,0,2,0,3] [] [] t1011 = true := by
  decide +kernel
def t1010 : CertTree := (.dual 10000 [(156,p 0xb96a4975cb39899e68c310d),(469,p 0xb96a4974c939879e4883109),(156,p 0xb96a4974c939879a4883109),(157,p 0xb96a49744839879a4883109),(312,p 0xb96a4933c739879a4883107),(625,p 0xb96a4933c73986963863107)] [])
theorem t1010_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,0,0,2,0,3] [] [] t1010 = true := by
  decide +kernel
def t1009 : CertTree := (.dual 10003 [(93,p 0xb96a4975d324c51e68a310b),(561,p 0xb96a4975d320c51e68a310b),(94,p 0xb96a4975d320c51e58a310b),(327,p 0xb96a4933cf1cc5163863107),(514,p 0xb96a4933cd18c5163863107),(93,p 0xb96a48f3463145863185),(94,p 0x1729490e7385),(3271,p 0x3)] [])
theorem t1009_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,0,0,2,0,3] [] [] t1009 = true := by
  decide +kernel
def t1008 : CertTree := (.dual 10003 [(714,p 0xb96a4974d13c72905883109),(715,p 0xb96a4974d13c62905883109),(357,p 0x5cb52479e58a5205),(714,p 0x3)] [])
theorem t1008_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,0,0,2,0,3] [] [] t1008 = true := by
  decide +kernel
def t1007 : CertTree := (.dual 10002 [(244,p 0xb96a4975d344f18830a410b),(61,p 0xb96a4974d13cd14830a410b),(549,p 0xb96a4974d13cd1483084109),(61,p 0xb96a4974cf3cb1483084109),(183,p 0xb96a4974cf3cb1483084107),(61,p 0xb96a4934cf3cb1483084107),(670,p 0x5cb52499e79e4884187)] [])
theorem t1007_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,0,0,2,0,3] [] [] t1007 = true := by
  decide +kernel
def t1005 : CertTree := (.dual 48 [(2,p 0x172d492eba689e68a310b),(1,p 0x172d492e9a279a5883109),(2,p 0x172d492e8a279a4883109),(3,p 0x172d492289e6963863107),(1,p 0x2d4a2279a5884205),(15,p 0x3)] [])
theorem t1005_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,0,2,0,3] [4] [] t1005 = true := by
  decide +kernel
def t995 : CertTree := (.branch false t3380 [(0,t3381),(2,t3382),(3,t3383),(4,t3384),(5,t3385),(7,t3386),(8,t3387)])
theorem t995_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,2,0,0,4,3] [] [] t995 = true := by
  dsimp only [t995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3380_ok,t3381_ok,t3382_ok,t3383_ok,t3384_ok,t3385_ok,t3386_ok,t3387_ok]
  decide +kernel
end Pure12L85
