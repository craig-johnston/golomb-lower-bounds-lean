import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t147175 : CertTree := (.conflictDup 5 7 7 9)
theorem t147175_ok : checkTreeNode 12 85 12 [2,1,0,4,10,9,8,11,6,7,5] [] [] t147175 = true := by
  decide +kernel
def t147174 : CertTree := (.conflictDup 1 3 9 11)
theorem t147174_ok : checkTreeNode 12 85 12 [2,1,11,4,10,9,8,0,6,7,5] [] [] t147174 = true := by
  decide +kernel
def t147173 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t147173_ok : checkTreeNode 12 85 12 [2,1,0,4,10,9,8,0,6,7,5] [11] [] t147173 = true := by
  decide +kernel
def t107262 : CertTree := (.conflictDup 6 8 8 11)
theorem t107262_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,8,10,6,7,5] [] [] t107262 = true := by
  decide +kernel
def t107261 : CertTree := (.branch false t147173 [(2,t147174),(7,t147175)])
theorem t107261_ok : checkTreeNode 12 85 11 [2,1,0,4,10,9,8,0,6,7,5] [] [] t107261 = true := by
  dsimp only [t107261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147173_ok,t147174_ok,t147175_ok]
  decide +kernel
def t107260 : CertTree := (.conflictDup 0 3 8 10)
theorem t107260_ok : checkTreeNode 12 85 11 [2,1,10,4,0,9,8,0,6,7,5] [] [] t107260 = true := by
  decide +kernel
def t107259 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107259_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,8,0,6,7,5] [10] [] t107259 = true := by
  decide +kernel
def t107258 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107258_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,9,10,6,7,5] [] [] t107258 = true := by
  decide +kernel
def t107257 : CertTree := (.conflictDup 4 6 8 11)
theorem t107257_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,9,0,6,7,5] [] [] t107257 = true := by
  decide +kernel
def t107256 : CertTree := (.conflictDup 0 3 8 10)
theorem t107256_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,9,0,6,7,5] [] [] t107256 = true := by
  decide +kernel
def t107255 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107255_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,9,0,6,7,5] [10] [] t107255 = true := by
  decide +kernel
def t107254 : CertTree := (.conflictDup 6 8 8 11)
theorem t107254_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,9,10,6,8,5] [] [] t107254 = true := by
  decide +kernel
def t107253 : CertTree := (.conflictDup 3 5 8 10)
theorem t107253_ok : checkTreeNode 12 85 11 [2,1,0,4,10,7,9,0,6,8,5] [] [] t107253 = true := by
  decide +kernel
def t107252 : CertTree := (.conflictDup 0 3 9 11)
theorem t107252_ok : checkTreeNode 12 85 11 [2,1,10,4,0,7,9,0,6,8,5] [] [] t107252 = true := by
  decide +kernel
def t107251 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107251_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,9,0,6,8,5] [10] [] t107251 = true := by
  decide +kernel
def t107250 : CertTree := (.conflictDup 6 8 8 10)
theorem t107250_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,6,10,9,7,5] [] [] t107250 = true := by
  decide +kernel
def t107249 : CertTree := (.conflictDup 3 5 5 7)
theorem t107249_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,6,0,9,7,5] [] [] t107249 = true := by
  decide +kernel
def t107248 : CertTree := (.conflictDup 2 4 5 7)
theorem t107248_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,6,0,9,7,5] [] [] t107248 = true := by
  decide +kernel
def t107247 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107247_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,6,0,9,7,5] [10] [] t107247 = true := by
  decide +kernel
def t69180 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t69180_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,8,9,6,7,5] [] [] t69180 = true := by
  decide +kernel
def t69179 : CertTree := (.branch false t107259 [(2,t107260),(4,t107261),(7,t107262)])
theorem t69179_ok : checkTreeNode 12 85 10 [2,1,0,4,0,9,8,0,6,7,5] [] [] t69179 = true := by
  dsimp only [t69179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107259_ok,t107260_ok,t107261_ok,t107262_ok]
  decide +kernel
def t69178 : CertTree := (.conflictDup 3 5 8 10)
theorem t69178_ok : checkTreeNode 12 85 10 [2,1,0,4,9,0,8,0,6,7,5] [] [] t69178 = true := by
  decide +kernel
def t69177 : CertTree := (.conflictDup 0 3 9 11)
theorem t69177_ok : checkTreeNode 12 85 10 [2,1,9,4,0,0,8,0,6,7,5] [] [] t69177 = true := by
  decide +kernel
def t69176 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69176_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,8,0,6,7,5] [9] [] t69176 = true := by
  decide +kernel
def t69175 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69175_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,9,6,7,5] [] [] t69175 = true := by
  decide +kernel
def t69174 : CertTree := (.branch false t107255 [(2,t107256),(4,t107257),(7,t107258)])
theorem t69174_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,9,0,6,7,5] [] [] t69174 = true := by
  dsimp only [t69174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107255_ok,t107256_ok,t107257_ok,t107258_ok]
  decide +kernel
def t69173 : CertTree := (.conflictDup 3 5 8 10)
theorem t69173_ok : checkTreeNode 12 85 10 [2,1,0,4,9,8,0,0,6,7,5] [] [] t69173 = true := by
  decide +kernel
def t69172 : CertTree := (.conflictDup 0 3 9 11)
theorem t69172_ok : checkTreeNode 12 85 10 [2,1,9,4,0,8,0,0,6,7,5] [] [] t69172 = true := by
  decide +kernel
def t69171 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69171_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,0,6,7,5] [9] [] t69171 = true := by
  decide +kernel
def t69170 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69170_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,9,6,8,5] [] [] t69170 = true := by
  decide +kernel
def t69169 : CertTree := (.branch false t107251 [(2,t107252),(4,t107253),(7,t107254)])
theorem t69169_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,9,0,6,8,5] [] [] t69169 = true := by
  dsimp only [t69169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107251_ok,t107252_ok,t107253_ok,t107254_ok]
  decide +kernel
def t69168 : CertTree := (.conflictDup 3 5 9 11)
theorem t69168_ok : checkTreeNode 12 85 10 [2,1,0,4,9,7,0,0,6,8,5] [] [] t69168 = true := by
  decide +kernel
def t69167 : CertTree := (.conflictDup 2 4 9 11)
theorem t69167_ok : checkTreeNode 12 85 10 [2,1,9,4,0,7,0,0,6,8,5] [] [] t69167 = true := by
  decide +kernel
def t69166 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69166_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,0,6,8,5] [9] [] t69166 = true := by
  decide +kernel
def t69165 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69165_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,6,9,7,5] [] [] t69165 = true := by
  decide +kernel
def t69164 : CertTree := (.dual 9999 [(833,p 0x5cb4a0524e25262239482c518828c2),(417,p 0x2e525025271a314824418820c2)] [])
theorem t69164_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,9,6,0,7,5] [] [] t69164 = true := by
  decide +kernel
def t69163 : CertTree := (.dual 12 [(1,p 0x5cb4a0b92730839441c834618830c2)] [])
theorem t69163_ok : checkTreeNode 12 85 10 [2,1,0,4,9,8,0,6,0,7,5] [] [] t69163 = true := by
  decide +kernel
def t69162 : CertTree := (.conflictDup 0 3 9 11)
theorem t69162_ok : checkTreeNode 12 85 10 [2,1,9,4,0,8,0,6,0,7,5] [] [] t69162 = true := by
  decide +kernel
def t69161 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69161_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,6,0,7,5] [9] [] t69161 = true := by
  decide +kernel
def t69160 : CertTree := (.conflictDup 6 8 8 10)
theorem t69160_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,6,9,8,7,5] [] [] t69160 = true := by
  decide +kernel
def t69159 : CertTree := (.conflictDup 5 7 8 10)
theorem t69159_ok : checkTreeNode 12 85 10 [2,1,0,4,0,9,6,0,8,7,5] [] [] t69159 = true := by
  decide +kernel
def t69158 : CertTree := (.dual 9999 [(370,p 0x2e5a0e4c831439882c518828c2),(741,p 0x2e520e44731439882c518828c2)] [])
theorem t69158_ok : checkTreeNode 12 85 10 [2,1,0,4,9,0,6,0,8,7,5] [] [] t69158 = true := by
  decide +kernel
def t69157 : CertTree := (.conflictDup 0 3 9 11)
theorem t69157_ok : checkTreeNode 12 85 10 [2,1,9,4,0,0,6,0,8,7,5] [] [] t69157 = true := by
  decide +kernel
def t69156 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69156_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,6,0,8,7,5] [9] [] t69156 = true := by
  decide +kernel
def t69155 : CertTree := (.branch false t107247 [(2,t107248),(4,t107249),(7,t107250)])
theorem t69155_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,6,0,9,7,5] [] [] t69155 = true := by
  dsimp only [t69155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107247_ok,t107248_ok,t107249_ok,t107250_ok]
  decide +kernel
def t69154 : CertTree := (.dual 10000 [(667,p 0x5cb4a0524e25262239482c518828c2),(666,p 0x2e525025271e314824418820c2)] [])
theorem t69154_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,6,9,0,7,5] [] [] t69154 = true := by
  decide +kernel
def t69153 : CertTree := (.dual 9999 [(833,p 0x2eb948389418420a2c518828c2),(278,p 0x1754941c420c2c518828c2)] [])
theorem t69153_ok : checkTreeNode 12 85 10 [2,1,0,4,9,8,6,0,0,7,5] [] [] t69153 = true := by
  decide +kernel
def t69152 : CertTree := (.conflictDup 0 3 9 11)
theorem t69152_ok : checkTreeNode 12 85 10 [2,1,9,4,0,8,6,0,0,7,5] [] [] t69152 = true := by
  decide +kernel
def t69151 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69151_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,6,0,0,7,5] [9] [] t69151 = true := by
  decide +kernel
def t37035 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t37035_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,8,6,7,5] [] [] t37035 = true := by
  decide +kernel
def t37034 : CertTree := (.branch false t69176 [(2,t69177),(4,t69178),(5,t69179),(7,t69180)])
theorem t37034_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,8,0,6,7,5] [] [] t37034 = true := by
  dsimp only [t37034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69176_ok,t69177_ok,t69178_ok,t69179_ok,t69180_ok]
  decide +kernel
def t37033 : CertTree := (.branch false t69171 [(2,t69172),(4,t69173),(6,t69174),(7,t69175)])
theorem t37033_ok : checkTreeNode 12 85 9 [2,1,0,4,0,8,0,0,6,7,5] [] [] t37033 = true := by
  dsimp only [t37033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69171_ok,t69172_ok,t69173_ok,t69174_ok,t69175_ok]
  decide +kernel
def t37032 : CertTree := (.conflictDup 3 5 9 11)
theorem t37032_ok : checkTreeNode 12 85 9 [2,1,0,4,8,0,0,0,6,7,5] [] [] t37032 = true := by
  decide +kernel
def t37031 : CertTree := (.conflictDup 2 4 9 11)
theorem t37031_ok : checkTreeNode 12 85 9 [2,1,8,4,0,0,0,0,6,7,5] [] [] t37031 = true := by
  decide +kernel
def t37030 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t37030_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,0,6,7,5] [8] [] t37030 = true := by
  decide +kernel
def t37029 : CertTree := (.branch false t69166 [(2,t69167),(4,t69168),(6,t69169),(7,t69170)])
theorem t37029_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,0,6,8,5] [] [] t37029 = true := by
  dsimp only [t37029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69166_ok,t69167_ok,t69168_ok,t69169_ok,t69170_ok]
  decide +kernel
def t37028 : CertTree := (.dual 33 [(1,p 0x172d4916a41728e626414834618830c2),(3,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t37028_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,8,6,0,5] [] [] t37028 = true := by
  decide +kernel
def t37027 : CertTree := (.dual 9 [(1,p 0x172d492e520e25061e39482c518828c2)] [])
theorem t37027_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,8,0,6,0,5] [] [] t37027 = true := by
  decide +kernel
def t37026 : CertTree := (.dual 10005 [(312,p 0x172d492eb92730839439c834618830c2),(313,p 0x172d492eb92730839439c834518828c2),(313,p 0x172d492ea92730839439c834518828c2)] [])
theorem t37026_ok : checkTreeNode 12 85 9 [2,1,0,4,8,7,0,0,6,0,5] [] [] t37026 = true := by
  decide +kernel
def t37025 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t37025_ok : checkTreeNode 12 85 9 [2,1,8,4,0,7,0,0,6,0,5] [] [] t37025 = true := by
  decide +kernel
def t37024 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t37024_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,0,6,0,5] [8] [] t37024 = true := by
  decide +kernel
def t37023 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t37023_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,6,8,7,5] [] [] t37023 = true := by
  decide +kernel
def t37022 : CertTree := (.dual 9999 [(833,p 0xb96940a49c9a239482c518828c2),(417,p 0xb94940949c89a314824418820c2)] [])
theorem t37022_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,8,6,0,7,5] [] [] t37022 = true := by
  decide +kernel
def t37021 : CertTree := (.branch false t69161 [(2,t69162),(4,t69163),(6,t69164),(8,t69165)])
theorem t37021_ok : checkTreeNode 12 85 9 [2,1,0,4,0,8,0,6,0,7,5] [] [] t37021 = true := by
  dsimp only [t37021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69161_ok,t69162_ok,t69163_ok,t69164_ok,t69165_ok]
  decide +kernel
def t37020 : CertTree := (.conflictDup 3 5 9 11)
theorem t37020_ok : checkTreeNode 12 85 9 [2,1,0,4,8,0,0,6,0,7,5] [] [] t37020 = true := by
  decide +kernel
def t37019 : CertTree := (.conflictDup 2 4 9 11)
theorem t37019_ok : checkTreeNode 12 85 9 [2,1,8,4,0,0,0,6,0,7,5] [] [] t37019 = true := by
  decide +kernel
def t37018 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t37018_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,6,0,7,5] [8] [] t37018 = true := by
  decide +kernel
def t37017 : CertTree := (.branch false t69156 [(2,t69157),(4,t69158),(5,t69159),(7,t69160)])
theorem t37017_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,6,0,8,7,5] [] [] t37017 = true := by
  dsimp only [t37017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69156_ok,t69157_ok,t69158_ok,t69159_ok,t69160_ok]
  decide +kernel
def t37016 : CertTree := (.dual 10000 [(667,p 0xb96940a49c9a239482c518828c2),(666,p 0xb94940949c89e314824418820c2)] [])
theorem t37016_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,6,8,0,7,5] [] [] t37016 = true := by
  decide +kernel
def t37015 : CertTree := (.branch false t69151 [(2,t69152),(4,t69153),(7,t69154),(8,t69155)])
theorem t37015_ok : checkTreeNode 12 85 9 [2,1,0,4,0,8,6,0,0,7,5] [] [] t37015 = true := by
  dsimp only [t37015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69151_ok,t69152_ok,t69153_ok,t69154_ok,t69155_ok]
  decide +kernel
def t37014 : CertTree := (.conflictDup 3 5 9 11)
theorem t37014_ok : checkTreeNode 12 85 9 [2,1,0,4,8,0,6,0,0,7,5] [] [] t37014 = true := by
  decide +kernel
def t37013 : CertTree := (.conflictDup 2 4 9 11)
theorem t37013_ok : checkTreeNode 12 85 9 [2,1,8,4,0,0,6,0,0,7,5] [] [] t37013 = true := by
  decide +kernel
def t37012 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37012_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,6,0,0,7,5] [8] [] t37012 = true := by
  decide +kernel
def t18650 : CertTree := (.branch false t37030 [(2,t37031),(4,t37032),(5,t37033),(6,t37034),(7,t37035)])
theorem t18650_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,0,6,7,5] [] [] t18650 = true := by
  dsimp only [t18650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37030_ok,t37031_ok,t37032_ok,t37033_ok,t37034_ok,t37035_ok]
  decide +kernel
def t18649 : CertTree := (.dual 10004 [(455,p 0x2e5a922d482a9a239482c518828c2),(454,p 0x2e5a922d482689e31482c418820c2),(455,p 0x2e5a922d482689e314824418820c2),(454,p 0x294a1a294a)] [])
theorem t18649_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,7,6,0,5] [] [] t18649 = true := by
  decide +kernel
def t18648 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c99e39482c518828c2),(1,p 0xa528318c)] [])
theorem t18648_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,7,0,6,0,5] [] [] t18648 = true := by
  decide +kernel
def t18647 : CertTree := (.branch false t37024 [(2,t37025),(4,t37026),(6,t37027),(7,t37028),(9,t37029)])
theorem t18647_ok : checkTreeNode 12 85 8 [2,1,0,4,0,7,0,0,6,0,5] [] [] t18647 = true := by
  dsimp only [t18647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37024_ok,t37025_ok,t37026_ok,t37027_ok,t37028_ok,t37029_ok]
  decide +kernel
def t18646 : CertTree := (.dual 9999 [(270,p 0x2e5a925d74c8314398834518828c2),(811,p 0x2e5a925d344731439882c518828c2),(1351,p 0xb52889e318c),(271,p 0xa528318c)] [])
theorem t18646_ok : checkTreeNode 12 85 8 [2,1,0,4,7,0,0,0,6,0,5] [] [] t18646 = true := by
  decide +kernel
def t18645 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t18645_ok : checkTreeNode 12 85 8 [2,1,7,4,0,0,0,0,6,0,5] [] [] t18645 = true := by
  decide +kernel
def t18644 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t18644_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,0,6,0,5] [7] [] t18644 = true := by
  decide +kernel
def t18643 : CertTree := (.branch false t37018 [(2,t37019),(4,t37020),(5,t37021),(6,t37022),(8,t37023)])
theorem t18643_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,6,0,7,5] [] [] t18643 = true := by
  dsimp only [t18643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37018_ok,t37019_ok,t37020_ok,t37021_ok,t37022_ok,t37023_ok]
  decide +kernel
def t18642 : CertTree := (.dual 17 [(1,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2)] [])
theorem t18642_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,6,7,0,5] [] [] t18642 = true := by
  decide +kernel
def t18641 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb94940949c89e314824418820c2)] [])
theorem t18641_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,7,6,0,0,5] [] [] t18641 = true := by
  decide +kernel
def t18640 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t18640_ok : checkTreeNode 12 85 8 [2,1,0,4,0,7,0,6,0,0,5] [] [] t18640 = true := by
  decide +kernel
def t18639 : CertTree := (.dual 17 [(1,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2)] [])
theorem t18639_ok : checkTreeNode 12 85 8 [2,1,0,4,7,0,0,6,0,0,5] [] [] t18639 = true := by
  decide +kernel
def t18638 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t18638_ok : checkTreeNode 12 85 8 [2,1,7,4,0,0,0,6,0,0,5] [] [] t18638 = true := by
  decide +kernel
def t18637 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t18637_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,6,0,0,5] [7] [] t18637 = true := by
  decide +kernel
def t18636 : CertTree := (.branch false t37012 [(2,t37013),(4,t37014),(5,t37015),(7,t37016),(8,t37017)])
theorem t18636_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,6,0,0,7,5] [] [] t18636 = true := by
  dsimp only [t18636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37012_ok,t37013_ok,t37014_ok,t37015_ok,t37016_ok,t37017_ok]
  decide +kernel
def t18635 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c99e39482c518828c2),(1,p 0xa528318c)] [])
theorem t18635_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,6,0,7,0,5] [] [] t18635 = true := by
  decide +kernel
def t18634 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb94940949c89e314824418820c2)] [])
theorem t18634_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,6,7,0,0,5] [] [] t18634 = true := by
  decide +kernel
def t18633 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t18633_ok : checkTreeNode 12 85 8 [2,1,0,4,0,7,6,0,0,0,5] [] [] t18633 = true := by
  decide +kernel
def t18632 : CertTree := (.dual 10003 [(769,p 0x2ebae5a0e4c8314398834518828c2),(257,p 0x2ebaa4a0e44731439882c518828c2),(512,p 0x5494a4318c)] [])
theorem t18632_ok : checkTreeNode 12 85 8 [2,1,0,4,7,0,6,0,0,0,5] [] [] t18632 = true := by
  decide +kernel
def t18631 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t18631_ok : checkTreeNode 12 85 8 [2,1,7,4,0,0,6,0,0,0,5] [] [] t18631 = true := by
  decide +kernel
def t18630 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t18630_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,6,0,0,0,5] [7] [] t18630 = true := by
  decide +kernel
def t8674 : CertTree := (.branch false t18644 [(2,t18645),(4,t18646),(5,t18647),(6,t18648),(7,t18649),(9,t18650)])
theorem t8674_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,0,0,6,0,5] [] [] t8674 = true := by
  dsimp only [t8674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18644_ok,t18645_ok,t18646_ok,t18647_ok,t18648_ok,t18649_ok,t18650_ok]
  decide +kernel
def t8673 : CertTree := (.branch false t18637 [(2,t18638),(4,t18639),(5,t18640),(6,t18641),(8,t18642),(9,t18643)])
theorem t8673_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,0,6,0,0,5] [] [] t8673 = true := by
  dsimp only [t8673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18637_ok,t18638_ok,t18639_ok,t18640_ok,t18641_ok,t18642_ok,t18643_ok]
  decide +kernel
def t8672 : CertTree := (.branch false t18630 [(2,t18631),(4,t18632),(5,t18633),(7,t18634),(8,t18635),(9,t18636)])
theorem t8672_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,6,0,0,0,5] [] [] t8672 = true := by
  dsimp only [t8672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18630_ok,t18631_ok,t18632_ok,t18633_ok,t18634_ok,t18635_ok,t18636_ok]
  decide +kernel
end Pure12L85
