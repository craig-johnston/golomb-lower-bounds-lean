import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207161 : CertTree := (.conflictDup 6 8 8 11)
theorem t207161_ok : checkTreeNode 12 85 15 [4,1,0,8,11,10,2,14,7,6,3] [] [] t207161 = true := by
  decide +kernel
def t207160 : CertTree := (.conflictDup 1 4 4 7)
theorem t207160_ok : checkTreeNode 12 85 15 [4,1,14,8,11,10,2,0,7,6,3] [] [] t207160 = true := by
  decide +kernel
def t207159 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207159_ok : checkTreeNode 12 85 15 [4,1,0,8,11,10,2,0,7,6,3] [14] [] t207159 = true := by
  decide +kernel
def t207158 : CertTree := (.conflictDup 4 6 8 10)
theorem t207158_ok : checkTreeNode 12 85 15 [4,1,0,7,12,8,2,11,14,6,3] [] [] t207158 = true := by
  decide +kernel
def t207157 : CertTree := (.conflictDup 2 4 5 8)
theorem t207157_ok : checkTreeNode 12 85 15 [4,1,14,7,12,8,2,11,0,6,3] [] [] t207157 = true := by
  decide +kernel
def t207156 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207156_ok : checkTreeNode 12 85 15 [4,1,0,7,12,8,2,11,0,6,3] [14] [] t207156 = true := by
  decide +kernel
def t199186 : CertTree := (.conflictDup 3 6 7 10)
theorem t199186_ok : checkTreeNode 12 85 14 [4,1,0,6,10,8,7,13,2,9,3] [] [] t199186 = true := by
  decide +kernel
def t199185 : CertTree := (.conflictDup 1 3 8 11)
theorem t199185_ok : checkTreeNode 12 85 14 [4,1,13,6,10,8,7,0,2,9,3] [] [] t199185 = true := by
  decide +kernel
def t199184 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199184_ok : checkTreeNode 12 85 14 [4,1,0,6,10,8,7,0,2,9,3] [13] [] t199184 = true := by
  decide +kernel
def t199183 : CertTree := (.conflictDup 5 7 7 9)
theorem t199183_ok : checkTreeNode 12 85 14 [4,1,0,6,10,7,8,13,2,9,3] [] [] t199183 = true := by
  decide +kernel
def t199182 : CertTree := (.conflictDup 1 3 8 11)
theorem t199182_ok : checkTreeNode 12 85 14 [4,1,13,6,10,7,8,0,2,9,3] [] [] t199182 = true := by
  decide +kernel
def t199181 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199181_ok : checkTreeNode 12 85 14 [4,1,0,6,10,7,8,0,2,9,3] [13] [] t199181 = true := by
  decide +kernel
def t199159 : CertTree := (.branch false t207159 [(2,t207160),(7,t207161)])
theorem t199159_ok : checkTreeNode 12 85 14 [4,1,0,8,11,10,2,0,7,6,3] [] [] t199159 = true := by
  dsimp only [t199159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207159_ok,t207160_ok,t207161_ok]
  decide +kernel
def t199158 : CertTree := (.conflictDup 3 7 7 11)
theorem t199158_ok : checkTreeNode 12 85 14 [4,1,0,7,11,10,2,13,8,6,3] [] [] t199158 = true := by
  decide +kernel
def t199157 : CertTree := (.conflictDup 1 3 8 10)
theorem t199157_ok : checkTreeNode 12 85 14 [4,1,13,7,11,10,2,0,8,6,3] [] [] t199157 = true := by
  decide +kernel
def t199156 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199156_ok : checkTreeNode 12 85 14 [4,1,0,7,11,10,2,0,8,6,3] [13] [] t199156 = true := by
  decide +kernel
def t199155 : CertTree := (.branch false t207156 [(2,t207157),(8,t207158)])
theorem t199155_ok : checkTreeNode 12 85 14 [4,1,0,7,12,8,2,11,0,6,3] [] [] t199155 = true := by
  dsimp only [t199155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207156_ok,t207157_ok,t207158_ok]
  decide +kernel
def t199154 : CertTree := (.conflictDup 5 8 8 11)
theorem t199154_ok : checkTreeNode 12 85 14 [4,1,0,7,11,8,2,12,13,6,3] [] [] t199154 = true := by
  decide +kernel
def t199153 : CertTree := (.conflictDup 1 3 6 8)
theorem t199153_ok : checkTreeNode 12 85 14 [4,1,13,7,11,8,2,12,0,6,3] [] [] t199153 = true := by
  decide +kernel
def t199152 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199152_ok : checkTreeNode 12 85 14 [4,1,0,7,11,8,2,12,0,6,3] [13] [] t199152 = true := by
  decide +kernel
def t181255 : CertTree := (.branch false t199184 [(2,t199185),(7,t199186)])
theorem t181255_ok : checkTreeNode 12 85 13 [4,1,0,6,10,8,7,0,2,9,3] [] [] t181255 = true := by
  dsimp only [t181255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199184_ok,t199185_ok,t199186_ok]
  decide +kernel
def t181254 : CertTree := (.branch false t199181 [(2,t199182),(7,t199183)])
theorem t181254_ok : checkTreeNode 12 85 13 [4,1,0,6,10,7,8,0,2,9,3] [] [] t181254 = true := by
  dsimp only [t181254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199181_ok,t199182_ok,t199183_ok]
  decide +kernel
def t181229 : CertTree := (.advance 8 10 t199159)
theorem t181229_ok : checkTreeNode 12 85 13 [4,1,0,8,11,10,2,0,7,6,3] [] [] t181229 = true := by
  dsimp only [t181229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199159_ok]
  decide +kernel
def t181228 : CertTree := (.conflictDup 3 7 7 10)
theorem t181228_ok : checkTreeNode 12 85 13 [4,1,0,8,7,11,2,12,10,6,3] [] [] t181228 = true := by
  decide +kernel
def t181227 : CertTree := (.conflictDup 1 3 5 7)
theorem t181227_ok : checkTreeNode 12 85 13 [4,1,12,8,7,11,2,0,10,6,3] [] [] t181227 = true := by
  decide +kernel
def t181226 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181226_ok : checkTreeNode 12 85 13 [4,1,0,8,7,11,2,0,10,6,3] [12] [] t181226 = true := by
  decide +kernel
def t181225 : CertTree := (.branch false t199156 [(2,t199157),(7,t199158)])
theorem t181225_ok : checkTreeNode 12 85 13 [4,1,0,7,11,10,2,0,8,6,3] [] [] t181225 = true := by
  dsimp only [t181225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199156_ok,t199157_ok,t199158_ok]
  decide +kernel
def t181224 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t181224_ok : checkTreeNode 12 85 13 [4,1,0,7,0,8,2,12,11,6,3] [] [] t181224 = true := by
  decide +kernel
def t181223 : CertTree := (.conflictDup 4 6 8 11)
theorem t181223_ok : checkTreeNode 12 85 13 [4,1,0,7,12,8,2,0,11,6,3] [] [] t181223 = true := by
  decide +kernel
def t181222 : CertTree := (.conflictDup 1 4 8 11)
theorem t181222_ok : checkTreeNode 12 85 13 [4,1,12,7,0,8,2,0,11,6,3] [] [] t181222 = true := by
  decide +kernel
def t181221 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181221_ok : checkTreeNode 12 85 13 [4,1,0,7,0,8,2,0,11,6,3] [12] [] t181221 = true := by
  decide +kernel
def t181220 : CertTree := (.conflictDup 5 8 8 11)
theorem t181220_ok : checkTreeNode 12 85 13 [4,1,0,7,0,8,2,11,12,6,3] [] [] t181220 = true := by
  decide +kernel
def t181219 : CertTree := (.advance 6 8 t199155)
theorem t181219_ok : checkTreeNode 12 85 13 [4,1,0,7,12,8,2,11,0,6,3] [] [] t181219 = true := by
  dsimp only [t181219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199155_ok]
  decide +kernel
def t181218 : CertTree := (.conflictDup 1 3 6 8)
theorem t181218_ok : checkTreeNode 12 85 13 [4,1,12,7,0,8,2,11,0,6,3] [] [] t181218 = true := by
  decide +kernel
def t181217 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t181217_ok : checkTreeNode 12 85 13 [4,1,0,7,0,8,2,11,0,6,3] [12] [] t181217 = true := by
  decide +kernel
def t181216 : CertTree := (.conflictDup 4 7 8 11)
theorem t181216_ok : checkTreeNode 12 85 13 [4,1,0,7,11,8,2,0,12,6,3] [] [] t181216 = true := by
  decide +kernel
def t181215 : CertTree := (.branch false t199152 [(2,t199153),(8,t199154)])
theorem t181215_ok : checkTreeNode 12 85 13 [4,1,0,7,11,8,2,12,0,6,3] [] [] t181215 = true := by
  dsimp only [t181215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199152_ok,t199153_ok,t199154_ok]
  decide +kernel
def t181214 : CertTree := (.conflictDup 2 4 4 6)
theorem t181214_ok : checkTreeNode 12 85 13 [4,1,12,7,11,8,2,0,0,6,3] [] [] t181214 = true := by
  decide +kernel
def t181213 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181213_ok : checkTreeNode 12 85 13 [4,1,0,7,11,8,2,0,0,6,3] [12] [] t181213 = true := by
  decide +kernel
def t150324 : CertTree := (.advance 9 11 t181255)
theorem t150324_ok : checkTreeNode 12 85 12 [4,1,0,6,10,8,7,0,2,9,3] [] [] t150324 = true := by
  dsimp only [t150324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181255_ok]
  decide +kernel
def t150323 : CertTree := (.advance 9 11 t181254)
theorem t150323_ok : checkTreeNode 12 85 12 [4,1,0,6,10,7,8,0,2,9,3] [] [] t150323 = true := by
  dsimp only [t150323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181254_ok]
  decide +kernel
def t150246 : CertTree := (.conflictDup 6 8 8 10)
theorem t150246_ok : checkTreeNode 12 85 12 [4,1,0,10,8,0,2,11,7,6,3] [] [] t150246 = true := by
  decide +kernel
def t150245 : CertTree := (.conflictDup 5 7 8 10)
theorem t150245_ok : checkTreeNode 12 85 12 [4,1,0,10,8,11,2,0,7,6,3] [] [] t150245 = true := by
  decide +kernel
def t150244 : CertTree := (.conflictDup 0 3 8 11)
theorem t150244_ok : checkTreeNode 12 85 12 [4,1,11,10,8,0,2,0,7,6,3] [] [] t150244 = true := by
  decide +kernel
def t150243 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150243_ok : checkTreeNode 12 85 12 [4,1,0,10,8,0,2,0,7,6,3] [11] [] t150243 = true := by
  decide +kernel
def t150242 : CertTree := (.conflictDup 6 8 8 10)
theorem t150242_ok : checkTreeNode 12 85 12 [4,1,0,8,0,10,2,11,7,6,3] [] [] t150242 = true := by
  decide +kernel
def t150241 : CertTree := (.advance 5 7 t181229)
theorem t150241_ok : checkTreeNode 12 85 12 [4,1,0,8,11,10,2,0,7,6,3] [] [] t150241 = true := by
  dsimp only [t150241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181229_ok]
  decide +kernel
def t150240 : CertTree := (.conflictDup 0 3 8 11)
theorem t150240_ok : checkTreeNode 12 85 12 [4,1,11,8,0,10,2,0,7,6,3] [] [] t150240 = true := by
  decide +kernel
def t150239 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150239_ok : checkTreeNode 12 85 12 [4,1,0,8,0,10,2,0,7,6,3] [11] [] t150239 = true := by
  decide +kernel
def t150238 : CertTree := (.conflictDup 6 8 8 10)
theorem t150238_ok : checkTreeNode 12 85 12 [4,1,0,8,10,0,2,11,7,6,3] [] [] t150238 = true := by
  decide +kernel
def t150237 : CertTree := (.conflictDup 5 7 8 10)
theorem t150237_ok : checkTreeNode 12 85 12 [4,1,0,8,10,11,2,0,7,6,3] [] [] t150237 = true := by
  decide +kernel
def t150236 : CertTree := (.conflictDup 0 3 8 11)
theorem t150236_ok : checkTreeNode 12 85 12 [4,1,11,8,10,0,2,0,7,6,3] [] [] t150236 = true := by
  decide +kernel
def t150235 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150235_ok : checkTreeNode 12 85 12 [4,1,0,8,10,0,2,0,7,6,3] [11] [] t150235 = true := by
  decide +kernel
def t150234 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t150234_ok : checkTreeNode 12 85 12 [4,1,0,8,7,0,2,11,10,6,3] [] [] t150234 = true := by
  decide +kernel
def t150233 : CertTree := (.branch false t181226 [(2,t181227),(7,t181228)])
theorem t150233_ok : checkTreeNode 12 85 12 [4,1,0,8,7,11,2,0,10,6,3] [] [] t150233 = true := by
  dsimp only [t150233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181226_ok,t181227_ok,t181228_ok]
  decide +kernel
def t150232 : CertTree := (.conflictDup 2 4 8 11)
theorem t150232_ok : checkTreeNode 12 85 12 [4,1,11,8,7,0,2,0,10,6,3] [] [] t150232 = true := by
  decide +kernel
def t150231 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150231_ok : checkTreeNode 12 85 12 [4,1,0,8,7,0,2,0,10,6,3] [11] [] t150231 = true := by
  decide +kernel
def t150230 : CertTree := (.conflictDup 4 6 8 10)
theorem t150230_ok : checkTreeNode 12 85 12 [4,1,0,8,7,10,2,0,11,6,3] [] [] t150230 = true := by
  decide +kernel
def t150229 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150229_ok : checkTreeNode 12 85 12 [4,1,0,8,7,10,2,11,0,6,3] [] [] t150229 = true := by
  decide +kernel
def t150228 : CertTree := (.conflictDup 1 3 5 7)
theorem t150228_ok : checkTreeNode 12 85 12 [4,1,11,8,7,10,2,0,0,6,3] [] [] t150228 = true := by
  decide +kernel
def t150227 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150227_ok : checkTreeNode 12 85 12 [4,1,0,8,7,10,2,0,0,6,3] [11] [] t150227 = true := by
  decide +kernel
def t150226 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150226_ok : checkTreeNode 12 85 12 [4,1,0,7,0,10,2,11,8,6,3] [] [] t150226 = true := by
  decide +kernel
def t150225 : CertTree := (.advance 5 7 t181225)
theorem t150225_ok : checkTreeNode 12 85 12 [4,1,0,7,11,10,2,0,8,6,3] [] [] t150225 = true := by
  dsimp only [t150225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181225_ok]
  decide +kernel
def t150224 : CertTree := (.conflictDup 1 3 5 7)
theorem t150224_ok : checkTreeNode 12 85 12 [4,1,11,7,0,10,2,0,8,6,3] [] [] t150224 = true := by
  decide +kernel
def t150223 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150223_ok : checkTreeNode 12 85 12 [4,1,0,7,0,10,2,0,8,6,3] [11] [] t150223 = true := by
  decide +kernel
def t150222 : CertTree := (.branch false t181221 [(2,t181222),(4,t181223),(7,t181224)])
theorem t150222_ok : checkTreeNode 12 85 12 [4,1,0,7,0,8,2,0,11,6,3] [] [] t150222 = true := by
  dsimp only [t150222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181221_ok,t181222_ok,t181223_ok,t181224_ok]
  decide +kernel
def t150221 : CertTree := (.branch false t181217 [(2,t181218),(4,t181219),(8,t181220)])
theorem t150221_ok : checkTreeNode 12 85 12 [4,1,0,7,0,8,2,11,0,6,3] [] [] t150221 = true := by
  dsimp only [t150221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181217_ok,t181218_ok,t181219_ok,t181220_ok]
  decide +kernel
def t150220 : CertTree := (.branch false t181213 [(2,t181214),(7,t181215),(8,t181216)])
theorem t150220_ok : checkTreeNode 12 85 12 [4,1,0,7,11,8,2,0,0,6,3] [] [] t150220 = true := by
  dsimp only [t150220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181213_ok,t181214_ok,t181215_ok,t181216_ok]
  decide +kernel
def t150219 : CertTree := (.dual 5 [(1,p 0x5d121071a2948),(1,p 0x1544841c294a),(1,p 0x8420294a)] [])
theorem t150219_ok : checkTreeNode 12 85 12 [4,1,11,7,0,8,2,0,0,6,3] [] [] t150219 = true := by
  decide +kernel
def t150218 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150218_ok : checkTreeNode 12 85 12 [4,1,0,7,0,8,2,0,0,6,3] [11] [] t150218 = true := by
  decide +kernel
def t150217 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t150217_ok : checkTreeNode 12 85 12 [4,1,0,7,8,0,2,11,10,6,3] [] [] t150217 = true := by
  decide +kernel
def t150216 : CertTree := (.conflictDup 4 6 8 11)
theorem t150216_ok : checkTreeNode 12 85 12 [4,1,0,7,8,11,2,0,10,6,3] [] [] t150216 = true := by
  decide +kernel
def t150215 : CertTree := (.conflictDup 1 4 8 11)
theorem t150215_ok : checkTreeNode 12 85 12 [4,1,11,7,8,0,2,0,10,6,3] [] [] t150215 = true := by
  decide +kernel
def t150214 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150214_ok : checkTreeNode 12 85 12 [4,1,0,7,8,0,2,0,10,6,3] [11] [] t150214 = true := by
  decide +kernel
def t150213 : CertTree := (.conflictDup 4 7 8 11)
theorem t150213_ok : checkTreeNode 12 85 12 [4,1,0,7,8,10,2,0,11,6,3] [] [] t150213 = true := by
  decide +kernel
def t150212 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150212_ok : checkTreeNode 12 85 12 [4,1,0,7,8,10,2,11,0,6,3] [] [] t150212 = true := by
  decide +kernel
def t150211 : CertTree := (.conflictDup 1 3 5 7)
theorem t150211_ok : checkTreeNode 12 85 12 [4,1,11,7,8,10,2,0,0,6,3] [] [] t150211 = true := by
  decide +kernel
def t150210 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150210_ok : checkTreeNode 12 85 12 [4,1,0,7,8,10,2,0,0,6,3] [11] [] t150210 = true := by
  decide +kernel
def t110872 : CertTree := (.conflictDup 7 9 9 11)
theorem t110872_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,7,10,2,9,3] [] [] t110872 = true := by
  decide +kernel
def t110871 : CertTree := (.advance 8 10 t150324)
theorem t110871_ok : checkTreeNode 12 85 11 [4,1,0,6,10,8,7,0,2,9,3] [] [] t110871 = true := by
  dsimp only [t110871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150324_ok]
  decide +kernel
def t110870 : CertTree := (.conflictDup 1 3 8 10)
theorem t110870_ok : checkTreeNode 12 85 11 [4,1,10,6,0,8,7,0,2,9,3] [] [] t110870 = true := by
  decide +kernel
def t110869 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110869_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,7,0,2,9,3] [10] [] t110869 = true := by
  decide +kernel
def t110868 : CertTree := (.conflictDup 7 9 9 11)
theorem t110868_ok : checkTreeNode 12 85 11 [4,1,0,6,0,7,8,10,2,9,3] [] [] t110868 = true := by
  decide +kernel
def t110867 : CertTree := (.advance 8 10 t150323)
theorem t110867_ok : checkTreeNode 12 85 11 [4,1,0,6,10,7,8,0,2,9,3] [] [] t110867 = true := by
  dsimp only [t110867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150323_ok]
  decide +kernel
def t110866 : CertTree := (.conflictDup 1 3 8 10)
theorem t110866_ok : checkTreeNode 12 85 11 [4,1,10,6,0,7,8,0,2,9,3] [] [] t110866 = true := by
  decide +kernel
def t110865 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110865_ok : checkTreeNode 12 85 11 [4,1,0,6,0,7,8,0,2,9,3] [10] [] t110865 = true := by
  decide +kernel
def t110801 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110801_ok : checkTreeNode 12 85 11 [4,1,0,0,8,0,2,10,7,6,3] [] [] t110801 = true := by
  decide +kernel
def t110800 : CertTree := (.dual 10000 [(1667,p 0x992838b1c318818c2),(1666,p 0x890838b1c318818c2)] [])
theorem t110800_ok : checkTreeNode 12 85 11 [4,1,0,0,8,10,2,0,7,6,3] [] [] t110800 = true := by
  decide +kernel
def t110799 : CertTree := (.branch false t150243 [(2,t150244),(5,t150245),(7,t150246)])
theorem t110799_ok : checkTreeNode 12 85 11 [4,1,0,10,8,0,2,0,7,6,3] [] [] t110799 = true := by
  dsimp only [t110799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150243_ok,t150244_ok,t150245_ok,t150246_ok]
  decide +kernel
def t110798 : CertTree := (.dual 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] [])
theorem t110798_ok : checkTreeNode 12 85 11 [4,1,10,0,8,0,2,0,7,6,3] [] [] t110798 = true := by
  decide +kernel
def t110797 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110797_ok : checkTreeNode 12 85 11 [4,1,0,0,8,0,2,0,7,6,3] [10] [] t110797 = true := by
  decide +kernel
def t110796 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110796_ok : checkTreeNode 12 85 11 [4,1,0,8,0,0,2,10,7,6,3] [] [] t110796 = true := by
  decide +kernel
def t110795 : CertTree := (.branch false t150239 [(2,t150240),(4,t150241),(7,t150242)])
theorem t110795_ok : checkTreeNode 12 85 11 [4,1,0,8,0,10,2,0,7,6,3] [] [] t110795 = true := by
  dsimp only [t110795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150239_ok,t150240_ok,t150241_ok,t150242_ok]
  decide +kernel
def t110794 : CertTree := (.branch false t150235 [(2,t150236),(5,t150237),(7,t150238)])
theorem t110794_ok : checkTreeNode 12 85 11 [4,1,0,8,10,0,2,0,7,6,3] [] [] t110794 = true := by
  dsimp only [t110794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150235_ok,t150236_ok,t150237_ok,t150238_ok]
  decide +kernel
def t110793 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t110793_ok : checkTreeNode 12 85 11 [4,1,10,8,0,0,2,0,7,6,3] [] [] t110793 = true := by
  decide +kernel
def t110792 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110792_ok : checkTreeNode 12 85 11 [4,1,0,8,0,0,2,0,7,6,3] [10] [] t110792 = true := by
  decide +kernel
def t110791 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110791_ok : checkTreeNode 12 85 11 [4,1,0,0,7,0,2,10,8,6,3] [] [] t110791 = true := by
  decide +kernel
def t110790 : CertTree := (.conflictDup 4 6 8 11)
theorem t110790_ok : checkTreeNode 12 85 11 [4,1,0,0,7,10,2,0,8,6,3] [] [] t110790 = true := by
  decide +kernel
def t110789 : CertTree := (.conflictDup 3 5 8 11)
theorem t110789_ok : checkTreeNode 12 85 11 [4,1,0,10,7,0,2,0,8,6,3] [] [] t110789 = true := by
  decide +kernel
def t110788 : CertTree := (.dual 2 [(1,p 0x89083873182908)] [])
theorem t110788_ok : checkTreeNode 12 85 11 [4,1,10,0,7,0,2,0,8,6,3] [] [] t110788 = true := by
  decide +kernel
def t110787 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110787_ok : checkTreeNode 12 85 11 [4,1,0,0,7,0,2,0,8,6,3] [10] [] t110787 = true := by
  decide +kernel
def t110786 : CertTree := (.branch false t150231 [(2,t150232),(5,t150233),(7,t150234)])
theorem t110786_ok : checkTreeNode 12 85 11 [4,1,0,8,7,0,2,0,10,6,3] [] [] t110786 = true := by
  dsimp only [t110786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150231_ok,t150232_ok,t150233_ok,t150234_ok]
  decide +kernel
def t110785 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t110785_ok : checkTreeNode 12 85 11 [4,1,0,8,7,0,2,10,0,6,3] [] [] t110785 = true := by
  decide +kernel
def t110784 : CertTree := (.branch false t150227 [(2,t150228),(7,t150229),(8,t150230)])
theorem t110784_ok : checkTreeNode 12 85 11 [4,1,0,8,7,10,2,0,0,6,3] [] [] t110784 = true := by
  dsimp only [t110784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150227_ok,t150228_ok,t150229_ok,t150230_ok]
  decide +kernel
def t110783 : CertTree := (.conflictDup 0 3 3 5)
theorem t110783_ok : checkTreeNode 12 85 11 [4,1,10,8,7,0,2,0,0,6,3] [] [] t110783 = true := by
  decide +kernel
def t110782 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110782_ok : checkTreeNode 12 85 11 [4,1,0,8,7,0,2,0,0,6,3] [10] [] t110782 = true := by
  decide +kernel
def t110781 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110781_ok : checkTreeNode 12 85 11 [4,1,0,7,0,0,2,10,8,6,3] [] [] t110781 = true := by
  decide +kernel
def t110780 : CertTree := (.branch false t150223 [(2,t150224),(4,t150225),(7,t150226)])
theorem t110780_ok : checkTreeNode 12 85 11 [4,1,0,7,0,10,2,0,8,6,3] [] [] t110780 = true := by
  dsimp only [t110780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150223_ok,t150224_ok,t150225_ok,t150226_ok]
  decide +kernel
def t110779 : CertTree := (.conflictDup 3 5 8 11)
theorem t110779_ok : checkTreeNode 12 85 11 [4,1,0,7,10,0,2,0,8,6,3] [] [] t110779 = true := by
  decide +kernel
def t110778 : CertTree := (.conflictDup 2 4 8 11)
theorem t110778_ok : checkTreeNode 12 85 11 [4,1,10,7,0,0,2,0,8,6,3] [] [] t110778 = true := by
  decide +kernel
def t110777 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110777_ok : checkTreeNode 12 85 11 [4,1,0,7,0,0,2,0,8,6,3] [10] [] t110777 = true := by
  decide +kernel
def t110776 : CertTree := (.branch false t150218 [(2,t150219),(4,t150220),(7,t150221),(8,t150222)])
theorem t110776_ok : checkTreeNode 12 85 11 [4,1,0,7,0,8,2,0,0,6,3] [] [] t110776 = true := by
  dsimp only [t110776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150218_ok,t150219_ok,t150220_ok,t150221_ok,t150222_ok]
  decide +kernel
def t110775 : CertTree := (.branch false t150214 [(2,t150215),(5,t150216),(7,t150217)])
theorem t110775_ok : checkTreeNode 12 85 11 [4,1,0,7,8,0,2,0,10,6,3] [] [] t110775 = true := by
  dsimp only [t110775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150214_ok,t150215_ok,t150216_ok,t150217_ok]
  decide +kernel
def t110774 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t110774_ok : checkTreeNode 12 85 11 [4,1,0,7,8,0,2,10,0,6,3] [] [] t110774 = true := by
  decide +kernel
def t110773 : CertTree := (.branch false t150210 [(2,t150211),(7,t150212),(8,t150213)])
theorem t110773_ok : checkTreeNode 12 85 11 [4,1,0,7,8,10,2,0,0,6,3] [] [] t110773 = true := by
  dsimp only [t110773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150210_ok,t150211_ok,t150212_ok,t150213_ok]
  decide +kernel
def t110772 : CertTree := (.conflictDup 0 3 3 5)
theorem t110772_ok : checkTreeNode 12 85 11 [4,1,10,7,8,0,2,0,0,6,3] [] [] t110772 = true := by
  decide +kernel
def t110771 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110771_ok : checkTreeNode 12 85 11 [4,1,0,7,8,0,2,0,0,6,3] [10] [] t110771 = true := by
  decide +kernel
def t72823 : CertTree := (.branch false t110869 [(2,t110870),(4,t110871),(7,t110872)])
theorem t72823_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,7,0,2,9,3] [] [] t72823 = true := by
  dsimp only [t72823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110869_ok,t110870_ok,t110871_ok,t110872_ok]
  decide +kernel
def t72822 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72822_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,7,9,2,0,3] [] [] t72822 = true := by
  decide +kernel
def t72821 : CertTree := (.conflictDup 3 5 5 7)
theorem t72821_ok : checkTreeNode 12 85 10 [4,1,0,6,9,8,7,0,2,0,3] [] [] t72821 = true := by
  decide +kernel
def t72820 : CertTree := (.conflictDup 2 4 5 7)
theorem t72820_ok : checkTreeNode 12 85 10 [4,1,9,6,0,8,7,0,2,0,3] [] [] t72820 = true := by
  decide +kernel
def t72819 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72819_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,7,0,2,0,3] [9] [] t72819 = true := by
  decide +kernel
def t72818 : CertTree := (.branch false t110865 [(2,t110866),(4,t110867),(7,t110868)])
theorem t72818_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,0,2,9,3] [] [] t72818 = true := by
  dsimp only [t72818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110865_ok,t110866_ok,t110867_ok,t110868_ok]
  decide +kernel
def t72817 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72817_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,9,2,0,3] [] [] t72817 = true := by
  decide +kernel
def t72816 : CertTree := (.conflictDup 3 5 5 7)
theorem t72816_ok : checkTreeNode 12 85 10 [4,1,0,6,9,7,8,0,2,0,3] [] [] t72816 = true := by
  decide +kernel
def t72815 : CertTree := (.conflictDup 2 4 5 7)
theorem t72815_ok : checkTreeNode 12 85 10 [4,1,9,6,0,7,8,0,2,0,3] [] [] t72815 = true := by
  decide +kernel
def t72814 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72814_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,0,2,0,3] [9] [] t72814 = true := by
  decide +kernel
def t72813 : CertTree := (.conflictDup 3 5 8 11)
theorem t72813_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,0,2,9,3] [] [] t72813 = true := by
  decide +kernel
def t72812 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c839839ca24418820c2)] [])
theorem t72812_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,9,2,0,3] [] [] t72812 = true := by
  decide +kernel
def t72811 : CertTree := (.dual 8 [(1,p 0x2e5a925c941c4a0c2c518820c2)] [])
theorem t72811_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,9,0,2,0,3] [] [] t72811 = true := by
  decide +kernel
def t72810 : CertTree := (.conflictDup 2 4 4 6)
theorem t72810_ok : checkTreeNode 12 85 10 [4,1,9,6,8,7,0,0,2,0,3] [] [] t72810 = true := by
  decide +kernel
def t72809 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72809_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,0,2,0,3] [9] [] t72809 = true := by
  decide +kernel
def t72808 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t72808_ok : checkTreeNode 12 85 10 [4,1,0,6,7,8,0,0,2,9,3] [] [] t72808 = true := by
  decide +kernel
def t72807 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c839839ca24418820c2)] [])
theorem t72807_ok : checkTreeNode 12 85 10 [4,1,0,6,7,8,0,9,2,0,3] [] [] t72807 = true := by
  decide +kernel
def t72806 : CertTree := (.dual 8 [(1,p 0x2e5a925c941c4a0c2c518820c2)] [])
theorem t72806_ok : checkTreeNode 12 85 10 [4,1,0,6,7,8,9,0,2,0,3] [] [] t72806 = true := by
  decide +kernel
def t72805 : CertTree := (.conflictDup 2 4 4 6)
theorem t72805_ok : checkTreeNode 12 85 10 [4,1,9,6,7,8,0,0,2,0,3] [] [] t72805 = true := by
  decide +kernel
def t72804 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72804_ok : checkTreeNode 12 85 10 [4,1,0,6,7,8,0,0,2,0,3] [9] [] t72804 = true := by
  decide +kernel
def t72760 : CertTree := (.branch false t110797 [(2,t110798),(3,t110799),(5,t110800),(7,t110801)])
theorem t72760_ok : checkTreeNode 12 85 10 [4,1,0,0,8,0,2,0,7,6,3] [] [] t72760 = true := by
  dsimp only [t72760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110797_ok,t110798_ok,t110799_ok,t110800_ok,t110801_ok]
  decide +kernel
def t72759 : CertTree := (.branch false t110792 [(2,t110793),(4,t110794),(5,t110795),(7,t110796)])
theorem t72759_ok : checkTreeNode 12 85 10 [4,1,0,8,0,0,2,0,7,6,3] [] [] t72759 = true := by
  dsimp only [t72759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110792_ok,t110793_ok,t110794_ok,t110795_ok,t110796_ok]
  decide +kernel
def t72758 : CertTree := (.branch false t110787 [(2,t110788),(3,t110789),(5,t110790),(7,t110791)])
theorem t72758_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,2,0,8,6,3] [] [] t72758 = true := by
  dsimp only [t72758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110787_ok,t110788_ok,t110789_ok,t110790_ok,t110791_ok]
  decide +kernel
def t72757 : CertTree := (.branch false t110782 [(2,t110783),(5,t110784),(7,t110785),(8,t110786)])
theorem t72757_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,2,0,0,6,3] [] [] t72757 = true := by
  dsimp only [t72757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110782_ok,t110783_ok,t110784_ok,t110785_ok,t110786_ok]
  decide +kernel
def t72756 : CertTree := (.branch false t110777 [(2,t110778),(4,t110779),(5,t110780),(7,t110781)])
theorem t72756_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,2,0,8,6,3] [] [] t72756 = true := by
  dsimp only [t72756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110777_ok,t110778_ok,t110779_ok,t110780_ok,t110781_ok]
  decide +kernel
def t72755 : CertTree := (.advance 5 7 t110776)
theorem t72755_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,2,0,0,6,3] [] [] t72755 = true := by
  dsimp only [t72755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110776_ok]
  decide +kernel
def t72754 : CertTree := (.branch false t110771 [(2,t110772),(5,t110773),(7,t110774),(8,t110775)])
theorem t72754_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,2,0,0,6,3] [] [] t72754 = true := by
  dsimp only [t72754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110771_ok,t110772_ok,t110773_ok,t110774_ok,t110775_ok]
  decide +kernel
def t39378 : CertTree := (.dual 20 [(1,p 0x5cb41c99e39482c518820c2),(2,p 0x54941c79e314824418820c2),(2,p 0x1a294a)] [])
theorem t39378_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,0,2,8,3] [] [] t39378 = true := by
  decide +kernel
def t39377 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t39377_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,8,2,0,3] [] [] t39377 = true := by
  decide +kernel
def t39376 : CertTree := (.branch false t72819 [(2,t72820),(4,t72821),(7,t72822),(9,t72823)])
theorem t39376_ok : checkTreeNode 12 85 9 [4,1,0,6,0,8,7,0,2,0,3] [] [] t39376 = true := by
  dsimp only [t39376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72819_ok,t72820_ok,t72821_ok,t72822_ok,t72823_ok]
  decide +kernel
def t39375 : CertTree := (.dual 10001 [(769,p 0x172d492e5a0e4c731439882c518828c2),(385,p 0x172d492e4a0e3c731439882c518820c2),(1538,p 0xa528318c)] [])
theorem t39375_ok : checkTreeNode 12 85 9 [4,1,0,6,8,0,7,0,2,0,3] [] [] t39375 = true := by
  decide +kernel
def t39374 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t39374_ok : checkTreeNode 12 85 9 [4,1,8,6,0,0,7,0,2,0,3] [] [] t39374 = true := by
  decide +kernel
def t39373 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t39373_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,0,2,0,3] [8] [] t39373 = true := by
  decide +kernel
def t39372 : CertTree := (.dual 10002 [(1667,p 0x5d31ce61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t39372_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,0,2,8,3] [] [] t39372 = true := by
  decide +kernel
def t39371 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t39371_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,8,2,0,3] [] [] t39371 = true := by
  decide +kernel
def t39370 : CertTree := (.branch false t72814 [(2,t72815),(4,t72816),(7,t72817),(9,t72818)])
theorem t39370_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,8,0,2,0,3] [] [] t39370 = true := by
  dsimp only [t39370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72814_ok,t72815_ok,t72816_ok,t72817_ok,t72818_ok]
  decide +kernel
def t39369 : CertTree := (.branch false t72809 [(2,t72810),(6,t72811),(7,t72812),(9,t72813)])
theorem t39369_ok : checkTreeNode 12 85 9 [4,1,0,6,8,7,0,0,2,0,3] [] [] t39369 = true := by
  dsimp only [t39369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72809_ok,t72810_ok,t72811_ok,t72812_ok,t72813_ok]
  decide +kernel
def t39368 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t39368_ok : checkTreeNode 12 85 9 [4,1,8,6,0,7,0,0,2,0,3] [] [] t39368 = true := by
  decide +kernel
def t39367 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t39367_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,0,2,0,3] [8] [] t39367 = true := by
  decide +kernel
def t39366 : CertTree := (.conflictDup 3 5 8 11)
theorem t39366_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,0,2,8,3] [] [] t39366 = true := by
  decide +kernel
def t39365 : CertTree := (.dual 16 [(1,p 0x172d4916a4154c831439882c518828c2),(1,p 0x172d4916a41344731431882c418820c2),(1,p 0xa528318c)] [])
theorem t39365_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,8,2,0,3] [] [] t39365 = true := by
  decide +kernel
def t39364 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t39364_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,8,0,2,0,3] [] [] t39364 = true := by
  decide +kernel
def t39363 : CertTree := (.branch false t72804 [(2,t72805),(6,t72806),(7,t72807),(9,t72808)])
theorem t39363_ok : checkTreeNode 12 85 9 [4,1,0,6,7,8,0,0,2,0,3] [] [] t39363 = true := by
  dsimp only [t39363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72804_ok,t72805_ok,t72806_ok,t72807_ok,t72808_ok]
  decide +kernel
def t39362 : CertTree := (.conflictDup 0 3 3 5)
theorem t39362_ok : checkTreeNode 12 85 9 [4,1,8,6,7,0,0,0,2,0,3] [] [] t39362 = true := by
  decide +kernel
def t39361 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t39361_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,0,2,0,3] [8] [] t39361 = true := by
  decide +kernel
def t39323 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t39323_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,2,8,7,6,3] [] [] t39323 = true := by
  decide +kernel
def t39322 : CertTree := (.dual 2 [(1,p 0x1121071648e18c4),(1,p 0x162108)] [])
theorem t39322_ok : checkTreeNode 12 85 9 [4,1,0,0,0,8,2,0,7,6,3] [] [] t39322 = true := by
  decide +kernel
def t39321 : CertTree := (.advance 9 11 t72760)
theorem t39321_ok : checkTreeNode 12 85 9 [4,1,0,0,8,0,2,0,7,6,3] [] [] t39321 = true := by
  dsimp only [t39321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72760_ok]
  decide +kernel
def t39320 : CertTree := (.advance 9 11 t72759)
theorem t39320_ok : checkTreeNode 12 85 9 [4,1,0,8,0,0,2,0,7,6,3] [] [] t39320 = true := by
  dsimp only [t39320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72759_ok]
  decide +kernel
def t39319 : CertTree := (.conflictDup 1 3 9 11)
theorem t39319_ok : checkTreeNode 12 85 9 [4,1,8,0,0,0,2,0,7,6,3] [] [] t39319 = true := by
  decide +kernel
def t39318 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t39318_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,2,0,7,6,3] [8] [] t39318 = true := by
  decide +kernel
def t39317 : CertTree := (.advance 9 11 t72758)
theorem t39317_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,2,0,8,6,3] [] [] t39317 = true := by
  dsimp only [t39317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72758_ok]
  decide +kernel
def t39316 : CertTree := (.dual 9998 [(377,p 0xb96940b49c990628f34518828c2),(189,p 0xb96940b49c990628f2c518828c2),(189,p 0xb96940b49c990628f2c518820c2),(188,p 0xb96940b49c890628d2c518820c2),(755,p 0x12948731848e18c4)] [])
theorem t39316_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,2,8,0,6,3] [] [] t39316 = true := by
  decide +kernel
def t39315 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061482913c718838c2),(416,p 0x5d3210710830d1c318818c2),(834,p 0x2e890838b1c318818c2)] [])
theorem t39315_ok : checkTreeNode 12 85 9 [4,1,0,0,7,8,2,0,0,6,3] [] [] t39315 = true := by
  decide +kernel
def t39314 : CertTree := (.advance 9 11 t72757)
theorem t39314_ok : checkTreeNode 12 85 9 [4,1,0,8,7,0,2,0,0,6,3] [] [] t39314 = true := by
  dsimp only [t39314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72757_ok]
  decide +kernel
def t39313 : CertTree := (.conflictDup 1 3 9 11)
theorem t39313_ok : checkTreeNode 12 85 9 [4,1,8,0,7,0,2,0,0,6,3] [] [] t39313 = true := by
  decide +kernel
def t39312 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t39312_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,2,0,0,6,3] [8] [] t39312 = true := by
  decide +kernel
def t39311 : CertTree := (.advance 9 11 t72756)
theorem t39311_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,2,0,8,6,3] [] [] t39311 = true := by
  dsimp only [t39311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72756_ok]
  decide +kernel
def t39310 : CertTree := (.dual 10001 [(333,p 0xb96940b49c9a239482c518828c2),(334,p 0xb96940b49c9a239482c518820c2),(333,p 0xb96940b49c8a239482c518820c2),(333,p 0x25291e294a1c318818c2),(334,p 0xf14a50e18c4)] [])
theorem t39310_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,2,8,0,6,3] [] [] t39310 = true := by
  decide +kernel
def t39309 : CertTree := (.advance 9 11 t72755)
theorem t39309_ok : checkTreeNode 12 85 9 [4,1,0,7,0,8,2,0,0,6,3] [] [] t39309 = true := by
  dsimp only [t39309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72755_ok]
  decide +kernel
def t39308 : CertTree := (.advance 9 11 t72754)
theorem t39308_ok : checkTreeNode 12 85 9 [4,1,0,7,8,0,2,0,0,6,3] [] [] t39308 = true := by
  dsimp only [t39308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72754_ok]
  decide +kernel
def t39307 : CertTree := (.conflictDup 1 3 9 11)
theorem t39307_ok : checkTreeNode 12 85 9 [4,1,8,7,0,0,2,0,0,6,3] [] [] t39307 = true := by
  decide +kernel
def t39306 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t39306_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,2,0,0,6,3] [8] [] t39306 = true := by
  decide +kernel
def t19544 : CertTree := (.dual 10003 [(1429,p 0xba689e31482c418820c2),(1428,p 0x79a294a)] [])
theorem t19544_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,0,2,7,3] [] [] t19544 = true := by
  decide +kernel
def t19543 : CertTree := (.dual 10003 [(278,p 0x2e5a922d482e9a239482c518828c2),(278,p 0x2e5a922d482a9a239482c518828c2),(833,p 0x2e5a922d482689a314824418820c2),(833,p 0x294a1a294a)] [])
theorem t19543_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,7,2,0,3] [] [] t19543 = true := by
  decide +kernel
def t19542 : CertTree := (.branch false t39373 [(2,t39374),(4,t39375),(5,t39376),(7,t39377),(9,t39378)])
theorem t19542_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,7,0,2,0,3] [] [] t19542 = true := by
  dsimp only [t19542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39373_ok,t39374_ok,t39375_ok,t39376_ok,t39377_ok,t39378_ok]
  decide +kernel
def t19541 : CertTree := (.branch false t39367 [(2,t39368),(4,t39369),(6,t39370),(7,t39371),(9,t39372)])
theorem t19541_ok : checkTreeNode 12 85 8 [4,1,0,6,0,7,0,0,2,0,3] [] [] t19541 = true := by
  dsimp only [t19541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39367_ok,t39368_ok,t39369_ok,t39370_ok,t39371_ok,t39372_ok]
  decide +kernel
def t19540 : CertTree := (.branch false t39361 [(2,t39362),(5,t39363),(6,t39364),(7,t39365),(9,t39366)])
theorem t19540_ok : checkTreeNode 12 85 8 [4,1,0,6,7,0,0,0,2,0,3] [] [] t19540 = true := by
  dsimp only [t19540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39361_ok,t39362_ok,t39363_ok,t39364_ok,t39365_ok,t39366_ok]
  decide +kernel
def t19539 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t19539_ok : checkTreeNode 12 85 8 [4,1,7,6,0,0,0,0,2,0,3] [] [] t19539 = true := by
  decide +kernel
def t19538 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t19538_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,0,2,0,3] [7] [] t19538 = true := by
  decide +kernel
def t19515 : CertTree := (.branch false t39318 [(2,t39319),(3,t39320),(4,t39321),(5,t39322),(7,t39323)])
theorem t19515_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,2,0,7,6,3] [] [] t19515 = true := by
  dsimp only [t19515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39318_ok,t39319_ok,t39320_ok,t39321_ok,t39322_ok,t39323_ok]
  decide +kernel
def t19514 : CertTree := (.conflictDup 6 8 9 11)
theorem t19514_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,2,7,0,6,3] [] [] t19514 = true := by
  decide +kernel
def t19513 : CertTree := (.conflictDup 5 7 9 11)
theorem t19513_ok : checkTreeNode 12 85 8 [4,1,0,0,0,7,2,0,0,6,3] [] [] t19513 = true := by
  decide +kernel
def t19512 : CertTree := (.branch false t39312 [(2,t39313),(3,t39314),(5,t39315),(7,t39316),(8,t39317)])
theorem t19512_ok : checkTreeNode 12 85 8 [4,1,0,0,7,0,2,0,0,6,3] [] [] t19512 = true := by
  dsimp only [t19512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39312_ok,t39313_ok,t39314_ok,t39315_ok,t39316_ok,t39317_ok]
  decide +kernel
def t19511 : CertTree := (.branch false t39306 [(2,t39307),(4,t39308),(5,t39309),(7,t39310),(8,t39311)])
theorem t19511_ok : checkTreeNode 12 85 8 [4,1,0,7,0,0,2,0,0,6,3] [] [] t19511 = true := by
  dsimp only [t19511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39306_ok,t39307_ok,t39308_ok,t39309_ok,t39310_ok,t39311_ok]
  decide +kernel
def t19510 : CertTree := (.dual 9999 [(270,p 0x175cb41c89e58a41852082102),(1081,p 0x1744841c79a58841842082102),(1622,p 0x1544841c7962108),(1081,p 0x1344841c7962108)] [])
theorem t19510_ok : checkTreeNode 12 85 8 [4,1,7,0,0,0,2,0,0,6,3] [] [] t19510 = true := by
  decide +kernel
def t19509 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t19509_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,2,0,0,6,3] [7] [] t19509 = true := by
  decide +kernel
def t8971 : CertTree := (.branch false t19538 [(2,t19539),(4,t19540),(5,t19541),(6,t19542),(7,t19543),(9,t19544)])
theorem t8971_ok : checkTreeNode 12 85 7 [4,1,0,6,0,0,0,0,2,0,3] [] [] t8971 = true := by
  dsimp only [t8971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19538_ok,t19539_ok,t19540_ok,t19541_ok,t19542_ok,t19543_ok,t19544_ok]
  decide +kernel
def t8970 : CertTree := (.dual 10002 [(52,p 0x5cb524ba699e78c41862083102),(206,p 0x5cb524ba689e68a41852082102),(618,p 0x5cb524ba689e68a41842082102),(206,p 0x5cb524ba679e58a41842082102),(413,p 0x2e5a924d33cd2c420c2104),(464,p 0x5cb52499e79a2108),(1031,p 0x79a294a)] [])
theorem t8970_ok : checkTreeNode 12 85 7 [4,1,6,0,0,0,0,0,2,0,3] [] [] t8970 = true := by
  decide +kernel
def t8969 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t8969_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,0,2,0,3] [6] [] t8969 = true := by
  decide +kernel
def t8959 : CertTree := (.branch false t19509 [(2,t19510),(3,t19511),(4,t19512),(5,t19513),(7,t19514),(8,t19515)])
theorem t8959_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,2,0,0,6,3] [] [] t8959 = true := by
  dsimp only [t8959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19509_ok,t19510_ok,t19511_ok,t19512_ok,t19513_ok,t19514_ok,t19515_ok]
  decide +kernel
end Pure12L85
