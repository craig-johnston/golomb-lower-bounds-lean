import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t183972 : CertTree := (.conflictDup 4 7 7 10)
theorem t183972_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,6,12,8,7,2] [] [] t183972 = true := by
  decide +kernel
def t183971 : CertTree := (.conflictDup 0 3 8 11)
theorem t183971_ok : checkTreeNode 12 85 13 [4,1,12,3,11,10,6,0,8,7,2] [] [] t183971 = true := by
  decide +kernel
def t183970 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183970_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,6,0,8,7,2] [12] [] t183970 = true := by
  decide +kernel
def t183969 : CertTree := (.conflictDup 4 6 8 11)
theorem t183969_ok : checkTreeNode 12 85 13 [4,1,0,3,12,8,6,10,11,7,2] [] [] t183969 = true := by
  decide +kernel
def t183968 : CertTree := (.conflictDup 0 4 8 11)
theorem t183968_ok : checkTreeNode 12 85 13 [4,1,12,3,0,8,6,10,11,7,2] [] [] t183968 = true := by
  decide +kernel
def t183967 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183967_ok : checkTreeNode 12 85 13 [4,1,0,3,0,8,6,10,11,7,2] [12] [] t183967 = true := by
  decide +kernel
def t183966 : CertTree := (.conflictDup 3 6 8 11)
theorem t183966_ok : checkTreeNode 12 85 13 [4,1,0,3,10,8,6,11,12,7,2] [] [] t183966 = true := by
  decide +kernel
def t183965 : CertTree := (.conflictDup 0 3 6 8)
theorem t183965_ok : checkTreeNode 12 85 13 [4,1,12,3,10,8,6,11,0,7,2] [] [] t183965 = true := by
  decide +kernel
def t183964 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183964_ok : checkTreeNode 12 85 13 [4,1,0,3,10,8,6,11,0,7,2] [12] [] t183964 = true := by
  decide +kernel
def t183963 : CertTree := (.conflictDup 3 6 7 9)
theorem t183963_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,6,12,9,8,2] [] [] t183963 = true := by
  decide +kernel
def t183962 : CertTree := (.conflictDup 0 3 8 10)
theorem t183962_ok : checkTreeNode 12 85 13 [4,1,12,3,11,7,6,0,9,8,2] [] [] t183962 = true := by
  decide +kernel
def t183961 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183961_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,6,0,9,8,2] [12] [] t183961 = true := by
  decide +kernel
def t183960 : CertTree := (.conflictDup 4 6 8 10)
theorem t183960_ok : checkTreeNode 12 85 13 [4,1,0,3,12,7,6,9,11,8,2] [] [] t183960 = true := by
  decide +kernel
def t183959 : CertTree := (.conflictDup 0 4 7 9)
theorem t183959_ok : checkTreeNode 12 85 13 [4,1,12,3,0,7,6,9,11,8,2] [] [] t183959 = true := by
  decide +kernel
def t183958 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183958_ok : checkTreeNode 12 85 13 [4,1,0,3,0,7,6,9,11,8,2] [12] [] t183958 = true := by
  decide +kernel
def t154265 : CertTree := (.conflictDup 6 8 8 11)
theorem t154265_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,6,11,8,7,2] [] [] t154265 = true := by
  decide +kernel
def t154264 : CertTree := (.branch false t183970 [(2,t183971),(7,t183972)])
theorem t154264_ok : checkTreeNode 12 85 12 [4,1,0,3,11,10,6,0,8,7,2] [] [] t154264 = true := by
  dsimp only [t154264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183970_ok,t183971_ok,t183972_ok]
  decide +kernel
def t154263 : CertTree := (.conflictDup 1 4 8 10)
theorem t154263_ok : checkTreeNode 12 85 12 [4,1,11,3,0,10,6,0,8,7,2] [] [] t154263 = true := by
  decide +kernel
def t154262 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154262_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,6,0,8,7,2] [11] [] t154262 = true := by
  decide +kernel
def t154261 : CertTree := (.conflictDup 6 8 8 11)
theorem t154261_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,6,11,8,7,2] [] [] t154261 = true := by
  decide +kernel
def t154260 : CertTree := (.conflictDup 5 7 8 11)
theorem t154260_ok : checkTreeNode 12 85 12 [4,1,0,3,10,11,6,0,8,7,2] [] [] t154260 = true := by
  decide +kernel
def t154259 : CertTree := (.conflictDup 1 4 8 10)
theorem t154259_ok : checkTreeNode 12 85 12 [4,1,11,3,10,0,6,0,8,7,2] [] [] t154259 = true := by
  decide +kernel
def t154258 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154258_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,6,0,8,7,2] [11] [] t154258 = true := by
  decide +kernel
def t154257 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t154257_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,6,8,11,7,2] [] [] t154257 = true := by
  decide +kernel
def t154256 : CertTree := (.conflictDup 3 5 6 8)
theorem t154256_ok : checkTreeNode 12 85 12 [4,1,0,3,11,10,6,8,0,7,2] [] [] t154256 = true := by
  decide +kernel
def t154255 : CertTree := (.conflictDup 2 4 6 8)
theorem t154255_ok : checkTreeNode 12 85 12 [4,1,11,3,0,10,6,8,0,7,2] [] [] t154255 = true := by
  decide +kernel
def t154254 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154254_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,6,8,0,7,2] [11] [] t154254 = true := by
  decide +kernel
def t154253 : CertTree := (.conflictDup 6 8 8 10)
theorem t154253_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,6,11,10,7,2] [] [] t154253 = true := by
  decide +kernel
def t154252 : CertTree := (.conflictDup 4 6 8 11)
theorem t154252_ok : checkTreeNode 12 85 12 [4,1,0,3,11,8,6,0,10,7,2] [] [] t154252 = true := by
  decide +kernel
def t154251 : CertTree := (.conflictDup 0 4 8 11)
theorem t154251_ok : checkTreeNode 12 85 12 [4,1,11,3,0,8,6,0,10,7,2] [] [] t154251 = true := by
  decide +kernel
def t154250 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154250_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,6,0,10,7,2] [11] [] t154250 = true := by
  decide +kernel
def t154249 : CertTree := (.branch false t183967 [(2,t183968),(4,t183969)])
theorem t154249_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,6,10,11,7,2] [] [] t154249 = true := by
  dsimp only [t154249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183967_ok,t183968_ok,t183969_ok]
  decide +kernel
def t154248 : CertTree := (.conflictDup 3 5 5 7)
theorem t154248_ok : checkTreeNode 12 85 12 [4,1,0,3,11,8,6,10,0,7,2] [] [] t154248 = true := by
  decide +kernel
def t154247 : CertTree := (.conflictDup 0 3 6 8)
theorem t154247_ok : checkTreeNode 12 85 12 [4,1,11,3,0,8,6,10,0,7,2] [] [] t154247 = true := by
  decide +kernel
def t154246 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154246_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,6,10,0,7,2] [11] [] t154246 = true := by
  decide +kernel
def t154245 : CertTree := (.conflictDup 4 6 8 10)
theorem t154245_ok : checkTreeNode 12 85 12 [4,1,0,3,10,8,6,0,11,7,2] [] [] t154245 = true := by
  decide +kernel
def t154244 : CertTree := (.branch false t183964 [(2,t183965),(8,t183966)])
theorem t154244_ok : checkTreeNode 12 85 12 [4,1,0,3,10,8,6,11,0,7,2] [] [] t154244 = true := by
  dsimp only [t154244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183964_ok,t183965_ok,t183966_ok]
  decide +kernel
def t154243 : CertTree := (.conflictDup 2 4 5 7)
theorem t154243_ok : checkTreeNode 12 85 12 [4,1,11,3,10,8,6,0,0,7,2] [] [] t154243 = true := by
  decide +kernel
def t154242 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154242_ok : checkTreeNode 12 85 12 [4,1,0,3,10,8,6,0,0,7,2] [11] [] t154242 = true := by
  decide +kernel
def t154241 : CertTree := (.conflictDup 6 8 8 11)
theorem t154241_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,6,11,7,8,2] [] [] t154241 = true := by
  decide +kernel
def t154240 : CertTree := (.conflictDup 5 7 8 11)
theorem t154240_ok : checkTreeNode 12 85 12 [4,1,0,3,9,11,6,0,7,8,2] [] [] t154240 = true := by
  decide +kernel
def t154239 : CertTree := (.conflictDup 1 4 8 10)
theorem t154239_ok : checkTreeNode 12 85 12 [4,1,11,3,9,0,6,0,7,8,2] [] [] t154239 = true := by
  decide +kernel
def t154238 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154238_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,6,0,7,8,2] [11] [] t154238 = true := by
  decide +kernel
def t154237 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154237_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,6,7,11,8,2] [] [] t154237 = true := by
  decide +kernel
def t154236 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t154236_ok : checkTreeNode 12 85 12 [4,1,0,3,11,9,6,7,0,8,2] [] [] t154236 = true := by
  decide +kernel
def t154235 : CertTree := (.conflictDup 1 4 5 7)
theorem t154235_ok : checkTreeNode 12 85 12 [4,1,11,3,0,9,6,7,0,8,2] [] [] t154235 = true := by
  decide +kernel
def t154234 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154234_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,6,7,0,8,2] [11] [] t154234 = true := by
  decide +kernel
def t154233 : CertTree := (.conflictDup 6 8 8 10)
theorem t154233_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,6,11,9,8,2] [] [] t154233 = true := by
  decide +kernel
def t154232 : CertTree := (.branch false t183961 [(2,t183962),(7,t183963)])
theorem t154232_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,6,0,9,8,2] [] [] t154232 = true := by
  dsimp only [t154232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183961_ok,t183962_ok,t183963_ok]
  decide +kernel
def t154231 : CertTree := (.conflictDup 0 4 8 11)
theorem t154231_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,6,0,9,8,2] [] [] t154231 = true := by
  decide +kernel
def t154230 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154230_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,6,0,9,8,2] [11] [] t154230 = true := by
  decide +kernel
def t154229 : CertTree := (.branch false t183958 [(2,t183959),(4,t183960)])
theorem t154229_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,6,9,11,8,2] [] [] t154229 = true := by
  dsimp only [t154229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183958_ok,t183959_ok,t183960_ok]
  decide +kernel
def t154228 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t154228_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,6,9,0,8,2] [] [] t154228 = true := by
  decide +kernel
def t154227 : CertTree := (.conflictDup 1 4 6 8)
theorem t154227_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,6,9,0,8,2] [] [] t154227 = true := by
  decide +kernel
def t154226 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154226_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,6,9,0,8,2] [11] [] t154226 = true := by
  decide +kernel
def t114403 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t114403_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,6,10,8,7,2] [] [] t114403 = true := by
  decide +kernel
def t114402 : CertTree := (.branch false t154262 [(2,t154263),(4,t154264),(7,t154265)])
theorem t114402_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,6,0,8,7,2] [] [] t114402 = true := by
  dsimp only [t114402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154262_ok,t154263_ok,t154264_ok,t154265_ok]
  decide +kernel
def t114401 : CertTree := (.branch false t154258 [(2,t154259),(5,t154260),(7,t154261)])
theorem t114401_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,6,0,8,7,2] [] [] t114401 = true := by
  dsimp only [t114401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154258_ok,t154259_ok,t154260_ok,t154261_ok]
  decide +kernel
def t114400 : CertTree := (.conflictDup 0 3 8 10)
theorem t114400_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,6,0,8,7,2] [] [] t114400 = true := by
  decide +kernel
def t114399 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114399_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,6,0,8,7,2] [10] [] t114399 = true := by
  decide +kernel
def t114398 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t114398_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,6,8,10,7,2] [] [] t114398 = true := by
  decide +kernel
def t114397 : CertTree := (.branch false t154254 [(2,t154255),(4,t154256),(8,t154257)])
theorem t114397_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,6,8,0,7,2] [] [] t114397 = true := by
  dsimp only [t114397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154254_ok,t154255_ok,t154256_ok,t154257_ok]
  decide +kernel
def t114396 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114396_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,6,8,0,7,2] [] [] t114396 = true := by
  decide +kernel
def t114395 : CertTree := (.conflictDup 1 4 6 8)
theorem t114395_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,6,8,0,7,2] [] [] t114395 = true := by
  decide +kernel
def t114394 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114394_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,6,8,0,7,2] [10] [] t114394 = true := by
  decide +kernel
def t114393 : CertTree := (.branch false t154250 [(2,t154251),(4,t154252),(7,t154253)])
theorem t114393_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,6,0,10,7,2] [] [] t114393 = true := by
  dsimp only [t114393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154250_ok,t154251_ok,t154252_ok,t154253_ok]
  decide +kernel
def t114392 : CertTree := (.branch false t154246 [(2,t154247),(4,t154248),(8,t154249)])
theorem t114392_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,6,10,0,7,2] [] [] t114392 = true := by
  dsimp only [t114392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154246_ok,t154247_ok,t154248_ok,t154249_ok]
  decide +kernel
def t114391 : CertTree := (.branch false t154242 [(2,t154243),(7,t154244),(8,t154245)])
theorem t114391_ok : checkTreeNode 12 85 11 [4,1,0,3,10,8,6,0,0,7,2] [] [] t114391 = true := by
  dsimp only [t114391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154242_ok,t154243_ok,t154244_ok,t154245_ok]
  decide +kernel
def t114390 : CertTree := (.conflictDup 1 4 5 7)
theorem t114390_ok : checkTreeNode 12 85 11 [4,1,10,3,0,8,6,0,0,7,2] [] [] t114390 = true := by
  decide +kernel
def t114389 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114389_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,6,0,0,7,2] [10] [] t114389 = true := by
  decide +kernel
def t114388 : CertTree := (.branch false t154238 [(2,t154239),(5,t154240),(7,t154241)])
theorem t114388_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,6,0,7,8,2] [] [] t114388 = true := by
  dsimp only [t114388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154238_ok,t154239_ok,t154240_ok,t154241_ok]
  decide +kernel
def t114387 : CertTree := (.conflictDup 6 8 8 10)
theorem t114387_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,6,10,7,9,2] [] [] t114387 = true := by
  decide +kernel
def t114386 : CertTree := (.conflictDup 4 6 8 11)
theorem t114386_ok : checkTreeNode 12 85 11 [4,1,0,3,10,8,6,0,7,9,2] [] [] t114386 = true := by
  decide +kernel
def t114385 : CertTree := (.conflictDup 1 3 9 11)
theorem t114385_ok : checkTreeNode 12 85 11 [4,1,10,3,0,8,6,0,7,9,2] [] [] t114385 = true := by
  decide +kernel
def t114384 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114384_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,6,0,7,9,2] [10] [] t114384 = true := by
  decide +kernel
def t114383 : CertTree := (.branch false t154234 [(2,t154235),(4,t154236),(8,t154237)])
theorem t114383_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,6,7,0,8,2] [] [] t114383 = true := by
  dsimp only [t114383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154234_ok,t154235_ok,t154236_ok,t154237_ok]
  decide +kernel
def t114382 : CertTree := (.conflictDup 5 8 8 11)
theorem t114382_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,6,7,10,9,2] [] [] t114382 = true := by
  decide +kernel
def t114381 : CertTree := (.conflictDup 3 5 6 8)
theorem t114381_ok : checkTreeNode 12 85 11 [4,1,0,3,10,8,6,7,0,9,2] [] [] t114381 = true := by
  decide +kernel
def t114380 : CertTree := (.conflictDup 1 3 9 11)
theorem t114380_ok : checkTreeNode 12 85 11 [4,1,10,3,0,8,6,7,0,9,2] [] [] t114380 = true := by
  decide +kernel
def t114379 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t114379_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,6,7,0,9,2] [10] [] t114379 = true := by
  decide +kernel
def t114378 : CertTree := (.branch false t154230 [(2,t154231),(4,t154232),(7,t154233)])
theorem t114378_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,6,0,9,8,2] [] [] t114378 = true := by
  dsimp only [t114378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154230_ok,t154231_ok,t154232_ok,t154233_ok]
  decide +kernel
def t114377 : CertTree := (.branch false t154226 [(2,t154227),(4,t154228),(8,t154229)])
theorem t114377_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,6,9,0,8,2] [] [] t114377 = true := by
  dsimp only [t114377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154226_ok,t154227_ok,t154228_ok,t154229_ok]
  decide +kernel
def t114376 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t114376_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,6,10,8,9,2] [] [] t114376 = true := by
  decide +kernel
def t114375 : CertTree := (.conflictDup 4 6 8 10)
theorem t114375_ok : checkTreeNode 12 85 11 [4,1,0,3,10,7,6,0,8,9,2] [] [] t114375 = true := by
  decide +kernel
def t114374 : CertTree := (.conflictDup 1 3 9 11)
theorem t114374_ok : checkTreeNode 12 85 11 [4,1,10,3,0,7,6,0,8,9,2] [] [] t114374 = true := by
  decide +kernel
def t114373 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114373_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,6,0,8,9,2] [10] [] t114373 = true := by
  decide +kernel
def t114372 : CertTree := (.conflictDup 5 8 8 11)
theorem t114372_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,6,8,10,9,2] [] [] t114372 = true := by
  decide +kernel
def t114371 : CertTree := (.conflictDup 3 5 5 7)
theorem t114371_ok : checkTreeNode 12 85 11 [4,1,0,3,10,7,6,8,0,9,2] [] [] t114371 = true := by
  decide +kernel
def t114370 : CertTree := (.conflictDup 1 3 9 11)
theorem t114370_ok : checkTreeNode 12 85 11 [4,1,10,3,0,7,6,8,0,9,2] [] [] t114370 = true := by
  decide +kernel
def t114369 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t114369_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,6,8,0,9,2] [10] [] t114369 = true := by
  decide +kernel
def t75278 : CertTree := (.branch false t114399 [(2,t114400),(4,t114401),(5,t114402),(7,t114403)])
theorem t75278_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,6,0,8,7,2] [] [] t75278 = true := by
  dsimp only [t75278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114399_ok,t114400_ok,t114401_ok,t114402_ok,t114403_ok]
  decide +kernel
def t75277 : CertTree := (.branch false t114394 [(2,t114395),(4,t114396),(5,t114397),(8,t114398)])
theorem t75277_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,6,8,0,7,2] [] [] t75277 = true := by
  dsimp only [t75277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114394_ok,t114395_ok,t114396_ok,t114397_ok,t114398_ok]
  decide +kernel
def t75276 : CertTree := (.branch false t114389 [(2,t114390),(4,t114391),(7,t114392),(8,t114393)])
theorem t75276_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,6,0,0,7,2] [] [] t75276 = true := by
  dsimp only [t75276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114389_ok,t114390_ok,t114391_ok,t114392_ok,t114393_ok]
  decide +kernel
def t75275 : CertTree := (.conflictDup 6 8 8 10)
theorem t75275_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,6,9,7,8,2] [] [] t75275 = true := by
  decide +kernel
def t75274 : CertTree := (.conflictDup 5 7 8 10)
theorem t75274_ok : checkTreeNode 12 85 10 [4,1,0,3,0,9,6,0,7,8,2] [] [] t75274 = true := by
  decide +kernel
def t75273 : CertTree := (.advance 9 11 t114388)
theorem t75273_ok : checkTreeNode 12 85 10 [4,1,0,3,9,0,6,0,7,8,2] [] [] t75273 = true := by
  dsimp only [t75273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114388_ok]
  decide +kernel
def t75272 : CertTree := (.conflictDup 1 3 9 11)
theorem t75272_ok : checkTreeNode 12 85 10 [4,1,9,3,0,0,6,0,7,8,2] [] [] t75272 = true := by
  decide +kernel
def t75271 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75271_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,6,0,7,8,2] [9] [] t75271 = true := by
  decide +kernel
def t75270 : CertTree := (.branch false t114384 [(2,t114385),(4,t114386),(7,t114387)])
theorem t75270_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,6,0,7,9,2] [] [] t75270 = true := by
  dsimp only [t75270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114384_ok,t114385_ok,t114386_ok,t114387_ok]
  decide +kernel
def t75269 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75269_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,6,9,7,0,2] [] [] t75269 = true := by
  decide +kernel
def t75268 : CertTree := (.dual 10002 [(667,p 0xb96a4972d07128308414420834618828c2),(333,p 0x2e5a9254941c420c2c518820c2)] [])
theorem t75268_ok : checkTreeNode 12 85 10 [4,1,0,3,9,8,6,0,7,0,2] [] [] t75268 = true := by
  decide +kernel
def t75267 : CertTree := (.conflictDup 0 3 5 7)
theorem t75267_ok : checkTreeNode 12 85 10 [4,1,9,3,0,8,6,0,7,0,2] [] [] t75267 = true := by
  decide +kernel
def t75266 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75266_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,6,0,7,0,2] [9] [] t75266 = true := by
  decide +kernel
def t75265 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t75265_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,6,7,9,8,2] [] [] t75265 = true := by
  decide +kernel
def t75264 : CertTree := (.advance 9 11 t114383)
theorem t75264_ok : checkTreeNode 12 85 10 [4,1,0,3,0,9,6,7,0,8,2] [] [] t75264 = true := by
  dsimp only [t75264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114383_ok]
  decide +kernel
def t75263 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t75263_ok : checkTreeNode 12 85 10 [4,1,0,3,9,0,6,7,0,8,2] [] [] t75263 = true := by
  decide +kernel
def t75262 : CertTree := (.conflictDup 1 3 9 11)
theorem t75262_ok : checkTreeNode 12 85 10 [4,1,9,3,0,0,6,7,0,8,2] [] [] t75262 = true := by
  decide +kernel
def t75261 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75261_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,6,7,0,8,2] [9] [] t75261 = true := by
  decide +kernel
def t75260 : CertTree := (.branch false t114379 [(2,t114380),(4,t114381),(8,t114382)])
theorem t75260_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,6,7,0,9,2] [] [] t75260 = true := by
  dsimp only [t75260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114379_ok,t114380_ok,t114381_ok,t114382_ok]
  decide +kernel
def t75259 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75259_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,6,7,9,0,2] [] [] t75259 = true := by
  decide +kernel
def t75258 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t75258_ok : checkTreeNode 12 85 10 [4,1,0,3,9,8,6,7,0,0,2] [] [] t75258 = true := by
  decide +kernel
def t75257 : CertTree := (.conflictDup 1 4 6 8)
theorem t75257_ok : checkTreeNode 12 85 10 [4,1,9,3,0,8,6,7,0,0,2] [] [] t75257 = true := by
  decide +kernel
def t75256 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75256_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,6,7,0,0,2] [9] [] t75256 = true := by
  decide +kernel
def t75255 : CertTree := (.advance 9 11 t114378)
theorem t75255_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,0,9,8,2] [] [] t75255 = true := by
  dsimp only [t75255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114378_ok]
  decide +kernel
def t75254 : CertTree := (.advance 9 11 t114377)
theorem t75254_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,9,0,8,2] [] [] t75254 = true := by
  dsimp only [t75254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114377_ok]
  decide +kernel
def t75253 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] [])
theorem t75253_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,6,0,0,8,2] [] [] t75253 = true := by
  decide +kernel
def t75252 : CertTree := (.conflictDup 1 3 9 11)
theorem t75252_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,6,0,0,8,2] [] [] t75252 = true := by
  decide +kernel
def t75251 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t75251_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,0,0,8,2] [9] [] t75251 = true := by
  decide +kernel
def t75250 : CertTree := (.branch false t114373 [(2,t114374),(4,t114375),(7,t114376)])
theorem t75250_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,0,8,9,2] [] [] t75250 = true := by
  dsimp only [t75250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114373_ok,t114374_ok,t114375_ok,t114376_ok]
  decide +kernel
def t75249 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75249_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,9,8,0,2] [] [] t75249 = true := by
  decide +kernel
def t75248 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75248_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,6,0,8,0,2] [] [] t75248 = true := by
  decide +kernel
def t75247 : CertTree := (.conflictDup 1 4 5 7)
theorem t75247_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,6,0,8,0,2] [] [] t75247 = true := by
  decide +kernel
def t75246 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75246_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,0,8,0,2] [9] [] t75246 = true := by
  decide +kernel
def t75245 : CertTree := (.branch false t114369 [(2,t114370),(4,t114371),(8,t114372)])
theorem t75245_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,8,0,9,2] [] [] t75245 = true := by
  dsimp only [t75245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114369_ok,t114370_ok,t114371_ok,t114372_ok]
  decide +kernel
def t75244 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75244_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,8,9,0,2] [] [] t75244 = true := by
  decide +kernel
def t75243 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t75243_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,6,8,0,0,2] [] [] t75243 = true := by
  decide +kernel
def t75242 : CertTree := (.conflictDup 0 3 6 8)
theorem t75242_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,6,8,0,0,2] [] [] t75242 = true := by
  decide +kernel
def t75241 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75241_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,6,8,0,0,2] [9] [] t75241 = true := by
  decide +kernel
def t40459 : CertTree := (.advance 9 11 t75278)
theorem t40459_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,0,8,7,2] [] [] t40459 = true := by
  dsimp only [t40459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75278_ok]
  decide +kernel
def t40458 : CertTree := (.advance 9 11 t75277)
theorem t40458_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,8,0,7,2] [] [] t40458 = true := by
  dsimp only [t40458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75277_ok]
  decide +kernel
def t40457 : CertTree := (.advance 9 11 t75276)
theorem t40457_ok : checkTreeNode 12 85 9 [4,1,0,3,0,8,6,0,0,7,2] [] [] t40457 = true := by
  dsimp only [t40457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75276_ok]
  decide +kernel
def t40456 : CertTree := (.dual 9 [(1,p 0xbae4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t40456_ok : checkTreeNode 12 85 9 [4,1,0,3,8,0,6,0,0,7,2] [] [] t40456 = true := by
  decide +kernel
def t40455 : CertTree := (.conflictDup 1 3 9 11)
theorem t40455_ok : checkTreeNode 12 85 9 [4,1,8,3,0,0,6,0,0,7,2] [] [] t40455 = true := by
  decide +kernel
def t40454 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t40454_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,0,0,7,2] [8] [] t40454 = true := by
  decide +kernel
def t40453 : CertTree := (.branch false t75271 [(2,t75272),(4,t75273),(5,t75274),(7,t75275)])
theorem t40453_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,0,7,8,2] [] [] t40453 = true := by
  dsimp only [t40453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75271_ok,t75272_ok,t75273_ok,t75274_ok,t75275_ok]
  decide +kernel
def t40452 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40452_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,8,7,0,2] [] [] t40452 = true := by
  decide +kernel
def t40451 : CertTree := (.branch false t75266 [(2,t75267),(4,t75268),(7,t75269),(9,t75270)])
theorem t40451_ok : checkTreeNode 12 85 9 [4,1,0,3,0,8,6,0,7,0,2] [] [] t40451 = true := by
  dsimp only [t40451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75266_ok,t75267_ok,t75268_ok,t75269_ok,t75270_ok]
  decide +kernel
def t40450 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t40450_ok : checkTreeNode 12 85 9 [4,1,0,3,8,0,6,0,7,0,2] [] [] t40450 = true := by
  decide +kernel
def t40449 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t40449_ok : checkTreeNode 12 85 9 [4,1,8,3,0,0,6,0,7,0,2] [] [] t40449 = true := by
  decide +kernel
def t40448 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t40448_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,0,7,0,2] [8] [] t40448 = true := by
  decide +kernel
def t40447 : CertTree := (.branch false t75261 [(2,t75262),(4,t75263),(5,t75264),(8,t75265)])
theorem t40447_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,7,0,8,2] [] [] t40447 = true := by
  dsimp only [t40447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75261_ok,t75262_ok,t75263_ok,t75264_ok,t75265_ok]
  decide +kernel
def t40446 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40446_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,7,8,0,2] [] [] t40446 = true := by
  decide +kernel
def t40445 : CertTree := (.branch false t75256 [(2,t75257),(4,t75258),(8,t75259),(9,t75260)])
theorem t40445_ok : checkTreeNode 12 85 9 [4,1,0,3,0,8,6,7,0,0,2] [] [] t40445 = true := by
  dsimp only [t40445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75256_ok,t75257_ok,t75258_ok,t75259_ok,t75260_ok]
  decide +kernel
def t40444 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40444_ok : checkTreeNode 12 85 9 [4,1,0,3,8,0,6,7,0,0,2] [] [] t40444 = true := by
  decide +kernel
def t40443 : CertTree := (.conflictDup 0 3 6 8)
theorem t40443_ok : checkTreeNode 12 85 9 [4,1,8,3,0,0,6,7,0,0,2] [] [] t40443 = true := by
  decide +kernel
def t40442 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t40442_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,6,7,0,0,2] [8] [] t40442 = true := by
  decide +kernel
def t40441 : CertTree := (.branch false t75251 [(2,t75252),(4,t75253),(7,t75254),(8,t75255)])
theorem t40441_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,6,0,0,8,2] [] [] t40441 = true := by
  dsimp only [t40441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75251_ok,t75252_ok,t75253_ok,t75254_ok,t75255_ok]
  decide +kernel
def t40440 : CertTree := (.branch false t75246 [(2,t75247),(4,t75248),(7,t75249),(9,t75250)])
theorem t40440_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,6,0,8,0,2] [] [] t40440 = true := by
  dsimp only [t40440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75246_ok,t75247_ok,t75248_ok,t75249_ok,t75250_ok]
  decide +kernel
def t40439 : CertTree := (.branch false t75241 [(2,t75242),(4,t75243),(8,t75244),(9,t75245)])
theorem t40439_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,6,8,0,0,2] [] [] t40439 = true := by
  dsimp only [t40439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75241_ok,t75242_ok,t75243_ok,t75244_ok,t75245_ok]
  decide +kernel
def t40438 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t40438_ok : checkTreeNode 12 85 9 [4,1,0,3,8,7,6,0,0,0,2] [] [] t40438 = true := by
  decide +kernel
def t40437 : CertTree := (.conflictDup 0 3 5 7)
theorem t40437_ok : checkTreeNode 12 85 9 [4,1,8,3,0,7,6,0,0,0,2] [] [] t40437 = true := by
  decide +kernel
def t40436 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t40436_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,6,0,0,0,2] [8] [] t40436 = true := by
  decide +kernel
def t19879 : CertTree := (.branch false t40454 [(2,t40455),(4,t40456),(5,t40457),(7,t40458),(8,t40459)])
theorem t19879_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,6,0,0,7,2] [] [] t19879 = true := by
  dsimp only [t19879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40454_ok,t40455_ok,t40456_ok,t40457_ok,t40458_ok,t40459_ok]
  decide +kernel
def t19878 : CertTree := (.branch false t40448 [(2,t40449),(4,t40450),(5,t40451),(7,t40452),(9,t40453)])
theorem t19878_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,6,0,7,0,2] [] [] t19878 = true := by
  dsimp only [t19878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40448_ok,t40449_ok,t40450_ok,t40451_ok,t40452_ok,t40453_ok]
  decide +kernel
def t19877 : CertTree := (.branch false t40442 [(2,t40443),(4,t40444),(5,t40445),(8,t40446),(9,t40447)])
theorem t19877_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,6,7,0,0,2] [] [] t19877 = true := by
  dsimp only [t19877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40442_ok,t40443_ok,t40444_ok,t40445_ok,t40446_ok,t40447_ok]
  decide +kernel
def t19876 : CertTree := (.branch false t40436 [(2,t40437),(4,t40438),(7,t40439),(8,t40440),(9,t40441)])
theorem t19876_ok : checkTreeNode 12 85 8 [4,1,0,3,0,7,6,0,0,0,2] [] [] t19876 = true := by
  dsimp only [t19876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40436_ok,t40437_ok,t40438_ok,t40439_ok,t40440_ok,t40441_ok]
  decide +kernel
def t19875 : CertTree := (.dual 4999 [(345,p 0x2ebae5a0e4c8314398834518828c2),(172,p 0x2ebae4a0e44731439882c518828c2),(345,p 0x5c94a4318c)] [])
theorem t19875_ok : checkTreeNode 12 85 8 [4,1,0,3,7,0,6,0,0,0,2] [] [] t19875 = true := by
  decide +kernel
def t19874 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t19874_ok : checkTreeNode 12 85 8 [4,1,7,3,0,0,6,0,0,0,2] [] [] t19874 = true := by
  decide +kernel
def t19873 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t19873_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,6,0,0,0,2] [7] [] t19873 = true := by
  decide +kernel
def t9109 : CertTree := (.branch false t19873 [(2,t19874),(4,t19875),(5,t19876),(7,t19877),(8,t19878),(9,t19879)])
theorem t9109_ok : checkTreeNode 12 85 7 [4,1,0,3,0,0,6,0,0,0,2] [] [] t9109 = true := by
  dsimp only [t9109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19873_ok,t19874_ok,t19875_ok,t19876_ok,t19877_ok,t19878_ok,t19879_ok]
  decide +kernel
end Pure12L85
