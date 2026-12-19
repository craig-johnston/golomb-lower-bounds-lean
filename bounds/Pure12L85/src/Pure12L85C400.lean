import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200957 : CertTree := (.conflictDup 6 8 8 11)
theorem t200957_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,5,13,8,7,3] [] [] t200957 = true := by
  decide +kernel
def t200956 : CertTree := (.conflictDup 1 4 8 11)
theorem t200956_ok : checkTreeNode 12 85 14 [2,4,13,1,11,9,5,0,8,7,3] [] [] t200956 = true := by
  decide +kernel
def t200955 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200955_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,5,0,8,7,3] [13] [] t200955 = true := by
  decide +kernel
def t185052 : CertTree := (.branch false t200955 [(2,t200956),(7,t200957)])
theorem t185052_ok : checkTreeNode 12 85 13 [2,4,0,1,11,9,5,0,8,7,3] [] [] t185052 = true := by
  dsimp only [t185052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200955_ok,t200956_ok,t200957_ok]
  decide +kernel
def t156056 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156056_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,8,5,11,7,3] [] [] t156056 = true := by
  decide +kernel
def t156055 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t156055_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,8,5,0,7,3] [] [] t156055 = true := by
  decide +kernel
def t156054 : CertTree := (.conflictDup 0 3 5 7)
theorem t156054_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,8,5,0,7,3] [] [] t156054 = true := by
  decide +kernel
def t156053 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156053_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,8,5,0,7,3] [11] [] t156053 = true := by
  decide +kernel
def t156052 : CertTree := (.conflictDup 5 7 8 11)
theorem t156052_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,11,5,9,7,3] [] [] t156052 = true := by
  decide +kernel
def t156051 : CertTree := (.conflictDup 4 6 8 11)
theorem t156051_ok : checkTreeNode 12 85 12 [2,4,0,1,11,8,0,5,9,7,3] [] [] t156051 = true := by
  decide +kernel
def t156050 : CertTree := (.conflictDup 1 4 8 10)
theorem t156050_ok : checkTreeNode 12 85 12 [2,4,11,1,0,8,0,5,9,7,3] [] [] t156050 = true := by
  decide +kernel
def t156049 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156049_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,0,5,9,7,3] [11] [] t156049 = true := by
  decide +kernel
def t156048 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156048_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,9,5,11,7,3] [] [] t156048 = true := by
  decide +kernel
def t156047 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t156047_ok : checkTreeNode 12 85 12 [2,4,0,1,11,8,9,5,0,7,3] [] [] t156047 = true := by
  decide +kernel
def t156046 : CertTree := (.conflictDup 0 3 5 7)
theorem t156046_ok : checkTreeNode 12 85 12 [2,4,11,1,0,8,9,5,0,7,3] [] [] t156046 = true := by
  decide +kernel
def t156045 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156045_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,9,5,0,7,3] [11] [] t156045 = true := by
  decide +kernel
def t156044 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156044_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,5,11,8,7,3] [] [] t156044 = true := by
  decide +kernel
def t156043 : CertTree := (.advance 3 5 t185052)
theorem t156043_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,5,0,8,7,3] [] [] t156043 = true := by
  dsimp only [t156043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185052_ok]
  decide +kernel
def t156042 : CertTree := (.conflictDup 0 4 8 11)
theorem t156042_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,5,0,8,7,3] [] [] t156042 = true := by
  decide +kernel
def t156041 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156041_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,5,0,8,7,3] [11] [] t156041 = true := by
  decide +kernel
def t156040 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156040_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,5,8,11,7,3] [] [] t156040 = true := by
  decide +kernel
def t156039 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t156039_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,5,8,0,7,3] [] [] t156039 = true := by
  decide +kernel
def t156038 : CertTree := (.dual 2 [(1,p 0x2929162948)] [])
theorem t156038_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,5,8,0,7,3] [] [] t156038 = true := by
  decide +kernel
def t156037 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156037_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,5,8,0,7,3] [11] [] t156037 = true := by
  decide +kernel
def t156036 : CertTree := (.conflictDup 6 8 8 10)
theorem t156036_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,5,11,9,7,3] [] [] t156036 = true := by
  decide +kernel
def t156035 : CertTree := (.conflictDup 4 6 8 11)
theorem t156035_ok : checkTreeNode 12 85 12 [2,4,0,1,11,8,5,0,9,7,3] [] [] t156035 = true := by
  decide +kernel
def t156034 : CertTree := (.conflictDup 1 4 8 10)
theorem t156034_ok : checkTreeNode 12 85 12 [2,4,11,1,0,8,5,0,9,7,3] [] [] t156034 = true := by
  decide +kernel
def t156033 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156033_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,5,0,9,7,3] [11] [] t156033 = true := by
  decide +kernel
def t156032 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156032_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,5,9,11,7,3] [] [] t156032 = true := by
  decide +kernel
def t156031 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a3c718830c2),(1429,p 0x4a52)] [])
theorem t156031_ok : checkTreeNode 12 85 12 [2,4,0,1,11,8,5,9,0,7,3] [] [] t156031 = true := by
  decide +kernel
def t156030 : CertTree := (.dual 2 [(1,p 0x2929162948)] [])
theorem t156030_ok : checkTreeNode 12 85 12 [2,4,11,1,0,8,5,9,0,7,3] [] [] t156030 = true := by
  decide +kernel
def t156029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156029_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,5,9,0,7,3] [11] [] t156029 = true := by
  decide +kernel
def t116163 : CertTree := (.branch false t156053 [(2,t156054),(4,t156055),(8,t156056)])
theorem t116163_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,8,5,0,7,3] [] [] t116163 = true := by
  dsimp only [t116163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156053_ok,t156054_ok,t156055_ok,t156056_ok]
  decide +kernel
def t116162 : CertTree := (.branch false t156049 [(2,t156050),(4,t156051),(6,t156052)])
theorem t116162_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,0,5,9,7,3] [] [] t116162 = true := by
  dsimp only [t116162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156049_ok,t156050_ok,t156051_ok,t156052_ok]
  decide +kernel
def t116161 : CertTree := (.branch false t156045 [(2,t156046),(4,t156047),(8,t156048)])
theorem t116161_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,9,5,0,7,3] [] [] t116161 = true := by
  dsimp only [t116161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156045_ok,t156046_ok,t156047_ok,t156048_ok]
  decide +kernel
def t116160 : CertTree := (.conflictDup 5 7 8 10)
theorem t116160_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,10,5,9,8,3] [] [] t116160 = true := by
  decide +kernel
def t116159 : CertTree := (.conflictDup 3 5 9 11)
theorem t116159_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,0,5,9,8,3] [] [] t116159 = true := by
  decide +kernel
def t116158 : CertTree := (.conflictDup 2 4 9 11)
theorem t116158_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,0,5,9,8,3] [] [] t116158 = true := by
  decide +kernel
def t116157 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116157_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,5,9,8,3] [10] [] t116157 = true := by
  decide +kernel
def t116156 : CertTree := (.branch false t156041 [(2,t156042),(4,t156043),(7,t156044)])
theorem t116156_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,5,0,8,7,3] [] [] t116156 = true := by
  dsimp only [t116156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156041_ok,t156042_ok,t156043_ok,t156044_ok]
  decide +kernel
def t116155 : CertTree := (.branch false t156037 [(2,t156038),(4,t156039),(8,t156040)])
theorem t116155_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,5,8,0,7,3] [] [] t116155 = true := by
  dsimp only [t116155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156037_ok,t156038_ok,t156039_ok,t156040_ok]
  decide +kernel
def t116154 : CertTree := (.branch false t156033 [(2,t156034),(4,t156035),(7,t156036)])
theorem t116154_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,5,0,9,7,3] [] [] t116154 = true := by
  dsimp only [t116154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156033_ok,t156034_ok,t156035_ok,t156036_ok]
  decide +kernel
def t116153 : CertTree := (.branch false t156029 [(2,t156030),(4,t156031),(8,t156032)])
theorem t116153_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,5,9,0,7,3] [] [] t116153 = true := by
  dsimp only [t116153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156029_ok,t156030_ok,t156031_ok,t156032_ok]
  decide +kernel
def t116152 : CertTree := (.conflictDup 6 8 8 10)
theorem t116152_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,5,10,7,8,3] [] [] t116152 = true := by
  decide +kernel
def t116151 : CertTree := (.conflictDup 3 5 9 11)
theorem t116151_ok : checkTreeNode 12 85 11 [2,4,0,1,10,9,5,0,7,8,3] [] [] t116151 = true := by
  decide +kernel
def t116150 : CertTree := (.conflictDup 2 4 9 11)
theorem t116150_ok : checkTreeNode 12 85 11 [2,4,10,1,0,9,5,0,7,8,3] [] [] t116150 = true := by
  decide +kernel
def t116149 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116149_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,5,0,7,8,3] [10] [] t116149 = true := by
  decide +kernel
def t116148 : CertTree := (.dual 20 [(2,p 0x1e39482c418820c2),(1,p 0x1a314824418820c2),(1,p 0x162948)] [])
theorem t116148_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,5,10,7,9,3] [] [] t116148 = true := by
  decide +kernel
def t116147 : CertTree := (.conflictDup 3 6 8 11)
theorem t116147_ok : checkTreeNode 12 85 11 [2,4,0,1,10,8,5,0,7,9,3] [] [] t116147 = true := by
  decide +kernel
def t116146 : CertTree := (.conflictDup 0 3 8 10)
theorem t116146_ok : checkTreeNode 12 85 11 [2,4,10,1,0,8,5,0,7,9,3] [] [] t116146 = true := by
  decide +kernel
def t116145 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116145_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,5,0,7,9,3] [10] [] t116145 = true := by
  decide +kernel
def t116144 : CertTree := (.dual 20 [(2,p 0x1e39482c418820c2),(1,p 0x1a314824418820c2),(1,p 0x162948)] [])
theorem t116144_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,5,10,9,8,3] [] [] t116144 = true := by
  decide +kernel
def t116143 : CertTree := (.conflictDup 3 5 9 11)
theorem t116143_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,5,0,9,8,3] [] [] t116143 = true := by
  decide +kernel
def t116142 : CertTree := (.conflictDup 2 4 9 11)
theorem t116142_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,5,0,9,8,3] [] [] t116142 = true := by
  decide +kernel
def t116141 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116141_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,5,0,9,8,3] [10] [] t116141 = true := by
  decide +kernel
def t116140 : CertTree := (.conflictDup 5 8 8 11)
theorem t116140_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,5,9,10,8,3] [] [] t116140 = true := by
  decide +kernel
def t116139 : CertTree := (.conflictDup 3 5 9 11)
theorem t116139_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,5,9,0,8,3] [] [] t116139 = true := by
  decide +kernel
def t116138 : CertTree := (.conflictDup 2 4 9 11)
theorem t116138_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,5,9,0,8,3] [] [] t116138 = true := by
  decide +kernel
def t116137 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116137_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,5,9,0,8,3] [10] [] t116137 = true := by
  decide +kernel
def t77067 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t77067_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,8,5,9,7,3] [] [] t77067 = true := by
  decide +kernel
def t77066 : CertTree := (.advance 9 11 t116163)
theorem t77066_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,8,5,0,7,3] [] [] t77066 = true := by
  dsimp only [t77066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116163_ok]
  decide +kernel
def t77065 : CertTree := (.conflictDup 3 5 9 11)
theorem t77065_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,8,5,0,7,3] [] [] t77065 = true := by
  decide +kernel
def t77064 : CertTree := (.conflictDup 2 4 9 11)
theorem t77064_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,8,5,0,7,3] [] [] t77064 = true := by
  decide +kernel
def t77063 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77063_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,8,5,0,7,3] [9] [] t77063 = true := by
  decide +kernel
def t77062 : CertTree := (.advance 9 11 t116162)
theorem t77062_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,0,5,9,7,3] [] [] t77062 = true := by
  dsimp only [t77062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116162_ok]
  decide +kernel
def t77061 : CertTree := (.advance 9 11 t116161)
theorem t77061_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,9,5,0,7,3] [] [] t77061 = true := by
  dsimp only [t77061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116161_ok]
  decide +kernel
def t77060 : CertTree := (.conflictDup 3 5 9 11)
theorem t77060_ok : checkTreeNode 12 85 10 [2,4,0,1,9,8,0,5,0,7,3] [] [] t77060 = true := by
  decide +kernel
def t77059 : CertTree := (.conflictDup 2 4 9 11)
theorem t77059_ok : checkTreeNode 12 85 10 [2,4,9,1,0,8,0,5,0,7,3] [] [] t77059 = true := by
  decide +kernel
def t77058 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77058_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,0,5,0,7,3] [9] [] t77058 = true := by
  decide +kernel
def t77057 : CertTree := (.branch false t116157 [(2,t116158),(4,t116159),(6,t116160)])
theorem t77057_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,5,9,8,3] [] [] t77057 = true := by
  dsimp only [t77057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116157_ok,t116158_ok,t116159_ok,t116160_ok]
  decide +kernel
def t77056 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e252622414834518828c2),(1,p 0x2e525025271a314824418820c2)] [])
theorem t77056_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,9,5,0,8,3] [] [] t77056 = true := by
  decide +kernel
def t77055 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t77055_ok : checkTreeNode 12 85 10 [2,4,0,1,9,7,0,5,0,8,3] [] [] t77055 = true := by
  decide +kernel
def t77054 : CertTree := (.dual 10003 [(426,p 0x5cb4a0990730f18a40c51862882942),(106,p 0xb92941120e61a3148),(1596,p 0xb92941120e61a2948),(106,p 0x992941120e61a2948),(213,p 0x739c294a)] [])
theorem t77054_ok : checkTreeNode 12 85 10 [2,4,9,1,0,7,0,5,0,8,3] [] [] t77054 = true := by
  decide +kernel
def t77053 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77053_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,5,0,8,3] [9] [] t77053 = true := by
  decide +kernel
def t77052 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t77052_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,5,9,8,7,3] [] [] t77052 = true := by
  decide +kernel
def t77051 : CertTree := (.advance 9 11 t116156)
theorem t77051_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,5,0,8,7,3] [] [] t77051 = true := by
  dsimp only [t77051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116156_ok]
  decide +kernel
def t77050 : CertTree := (.conflictDup 3 5 9 11)
theorem t77050_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,5,0,8,7,3] [] [] t77050 = true := by
  decide +kernel
def t77049 : CertTree := (.conflictDup 2 4 9 11)
theorem t77049_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,5,0,8,7,3] [] [] t77049 = true := by
  decide +kernel
def t77048 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77048_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,5,0,8,7,3] [9] [] t77048 = true := by
  decide +kernel
def t77047 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t77047_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,5,8,9,7,3] [] [] t77047 = true := by
  decide +kernel
def t77046 : CertTree := (.advance 9 11 t116155)
theorem t77046_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,5,8,0,7,3] [] [] t77046 = true := by
  dsimp only [t77046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116155_ok]
  decide +kernel
def t77045 : CertTree := (.conflictDup 3 5 9 11)
theorem t77045_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,5,8,0,7,3] [] [] t77045 = true := by
  decide +kernel
def t77044 : CertTree := (.conflictDup 2 4 9 11)
theorem t77044_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,5,8,0,7,3] [] [] t77044 = true := by
  decide +kernel
def t77043 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77043_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,5,8,0,7,3] [9] [] t77043 = true := by
  decide +kernel
def t77042 : CertTree := (.advance 9 11 t116154)
theorem t77042_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,5,0,9,7,3] [] [] t77042 = true := by
  dsimp only [t77042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116154_ok]
  decide +kernel
def t77041 : CertTree := (.advance 9 11 t116153)
theorem t77041_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,5,9,0,7,3] [] [] t77041 = true := by
  dsimp only [t77041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116153_ok]
  decide +kernel
def t77040 : CertTree := (.conflictDup 3 5 9 11)
theorem t77040_ok : checkTreeNode 12 85 10 [2,4,0,1,9,8,5,0,0,7,3] [] [] t77040 = true := by
  decide +kernel
def t77039 : CertTree := (.conflictDup 2 4 9 11)
theorem t77039_ok : checkTreeNode 12 85 10 [2,4,9,1,0,8,5,0,0,7,3] [] [] t77039 = true := by
  decide +kernel
def t77038 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77038_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,5,0,0,7,3] [9] [] t77038 = true := by
  decide +kernel
def t77037 : CertTree := (.dual 10004 [(146,p 0xba241483c718830c2),(631,p 0x89e39482c518820c2),(485,p 0x89e314824418820c2),(49,p 0x7962948),(48,p 0x6962948),(49,p 0x318c)] [])
theorem t77037_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,5,9,7,8,3] [] [] t77037 = true := by
  decide +kernel
def t77036 : CertTree := (.branch false t116149 [(2,t116150),(4,t116151),(7,t116152)])
theorem t77036_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,5,0,7,8,3] [] [] t77036 = true := by
  dsimp only [t77036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116149_ok,t116150_ok,t116151_ok,t116152_ok]
  decide +kernel
def t77035 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t77035_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,5,0,7,8,3] [] [] t77035 = true := by
  decide +kernel
def t77034 : CertTree := (.conflictDup 0 3 8 10)
theorem t77034_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,5,0,7,8,3] [] [] t77034 = true := by
  decide +kernel
def t77033 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77033_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,5,0,7,8,3] [9] [] t77033 = true := by
  decide +kernel
def t77032 : CertTree := (.branch false t116145 [(2,t116146),(4,t116147),(7,t116148)])
theorem t77032_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,5,0,7,9,3] [] [] t77032 = true := by
  dsimp only [t77032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116145_ok,t116146_ok,t116147_ok,t116148_ok]
  decide +kernel
def t77031 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t77031_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,5,9,7,0,3] [] [] t77031 = true := by
  decide +kernel
def t77030 : CertTree := (.dual 9999 [(526,p 0xb96a4972d0716830941442083c718830c2),(527,p 0x172d49264a0e24418818c2)] [])
theorem t77030_ok : checkTreeNode 12 85 10 [2,4,0,1,9,8,5,0,7,0,3] [] [] t77030 = true := by
  decide +kernel
def t77029 : CertTree := (.conflictDup 1 3 5 7)
theorem t77029_ok : checkTreeNode 12 85 10 [2,4,9,1,0,8,5,0,7,0,3] [] [] t77029 = true := by
  decide +kernel
def t77028 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t77028_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,5,0,7,0,3] [9] [] t77028 = true := by
  decide +kernel
def t77027 : CertTree := (.branch false t116141 [(2,t116142),(4,t116143),(7,t116144)])
theorem t77027_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,5,0,9,8,3] [] [] t77027 = true := by
  dsimp only [t77027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116141_ok,t116142_ok,t116143_ok,t116144_ok]
  decide +kernel
def t77026 : CertTree := (.branch false t116137 [(2,t116138),(4,t116139),(8,t116140)])
theorem t77026_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,5,9,0,8,3] [] [] t77026 = true := by
  dsimp only [t77026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116137_ok,t116138_ok,t116139_ok,t116140_ok]
  decide +kernel
def t77025 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] [])
theorem t77025_ok : checkTreeNode 12 85 10 [2,4,0,1,9,7,5,0,0,8,3] [] [] t77025 = true := by
  decide +kernel
def t77024 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t77024_ok : checkTreeNode 12 85 10 [2,4,9,1,0,7,5,0,0,8,3] [] [] t77024 = true := by
  decide +kernel
def t77023 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77023_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,5,0,0,8,3] [9] [] t77023 = true := by
  decide +kernel
def t41679 : CertTree := (.dual 10005 [(455,p 0x2e9a2414834518828c2),(909,p 0x2689a314824418820c2),(454,p 0x6962948)] [])
theorem t41679_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,0,5,8,7,3] [] [] t41679 = true := by
  decide +kernel
def t41678 : CertTree := (.branch false t77063 [(2,t77064),(4,t77065),(5,t77066),(8,t77067)])
theorem t41678_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,8,5,0,7,3] [] [] t41678 = true := by
  dsimp only [t41678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77063_ok,t77064_ok,t77065_ok,t77066_ok,t77067_ok]
  decide +kernel
def t41677 : CertTree := (.branch false t77058 [(2,t77059),(4,t77060),(6,t77061),(8,t77062)])
theorem t41677_ok : checkTreeNode 12 85 9 [2,4,0,1,0,8,0,5,0,7,3] [] [] t41677 = true := by
  dsimp only [t41677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77058_ok,t77059_ok,t77060_ok,t77061_ok,t77062_ok]
  decide +kernel
def t41676 : CertTree := (.dual 8 [(1,p 0xb96941344731439882c518820c2),(1,p 0x25291e318c)] [])
theorem t41676_ok : checkTreeNode 12 85 9 [2,4,0,1,8,0,0,5,0,7,3] [] [] t41676 = true := by
  decide +kernel
def t41675 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t41675_ok : checkTreeNode 12 85 9 [2,4,8,1,0,0,0,5,0,7,3] [] [] t41675 = true := by
  decide +kernel
def t41674 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41674_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,0,5,0,7,3] [8] [] t41674 = true := by
  decide +kernel
def t41673 : CertTree := (.branch false t77053 [(2,t77054),(4,t77055),(6,t77056),(8,t77057)])
theorem t41673_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,0,5,0,8,3] [] [] t41673 = true := by
  dsimp only [t41673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77053_ok,t77054_ok,t77055_ok,t77056_ok,t77057_ok]
  decide +kernel
def t41672 : CertTree := (.dual 17 [(1,p 0x172d4916a41724e622414834618828c2),(1,p 0x172d4916a41320e61a314824418820c2)] [])
theorem t41672_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,0,5,8,0,3] [] [] t41672 = true := by
  decide +kernel
def t41671 : CertTree := (.dual 5000 [(128,p 0x175cb4a05a4e292622414834618830c2),(385,p 0x175cb4a04a4e25261e39482c418820c2),(128,p 0x5d725281a314824418820c2)] [])
theorem t41671_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,8,5,0,0,3] [] [] t41671 = true := by
  decide +kernel
def t41670 : CertTree := (.dual 10002 [(526,p 0x175cb4a0b92730839441c834618828c2),(527,p 0xbae5a504c839841ca2c518820c2),(1052,p 0x2a4a52)] [])
theorem t41670_ok : checkTreeNode 12 85 9 [2,4,0,1,8,7,0,5,0,0,3] [] [] t41670 = true := by
  decide +kernel
def t41669 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t41669_ok : checkTreeNode 12 85 9 [2,4,8,1,0,7,0,5,0,0,3] [] [] t41669 = true := by
  decide +kernel
def t41668 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t41668_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,0,5,0,0,3] [8] [] t41668 = true := by
  decide +kernel
def t41667 : CertTree := (.branch false t77048 [(2,t77049),(4,t77050),(5,t77051),(7,t77052)])
theorem t41667_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,5,0,8,7,3] [] [] t41667 = true := by
  dsimp only [t41667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77048_ok,t77049_ok,t77050_ok,t77051_ok,t77052_ok]
  decide +kernel
def t41666 : CertTree := (.branch false t77043 [(2,t77044),(4,t77045),(5,t77046),(8,t77047)])
theorem t41666_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,5,8,0,7,3] [] [] t41666 = true := by
  dsimp only [t41666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77043_ok,t77044_ok,t77045_ok,t77046_ok,t77047_ok]
  decide +kernel
def t41665 : CertTree := (.branch false t77038 [(2,t77039),(4,t77040),(7,t77041),(8,t77042)])
theorem t41665_ok : checkTreeNode 12 85 9 [2,4,0,1,0,8,5,0,0,7,3] [] [] t41665 = true := by
  dsimp only [t41665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77038_ok,t77039_ok,t77040_ok,t77041_ok,t77042_ok]
  decide +kernel
def t41664 : CertTree := (.dual 8 [(1,p 0xbae4a0e44731439882c518820c2),(1,p 0x4c8420318c)] [])
theorem t41664_ok : checkTreeNode 12 85 9 [2,4,0,1,8,0,5,0,0,7,3] [] [] t41664 = true := by
  decide +kernel
def t41663 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t41663_ok : checkTreeNode 12 85 9 [2,4,8,1,0,0,5,0,0,7,3] [] [] t41663 = true := by
  decide +kernel
def t41662 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t41662_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,5,0,0,7,3] [8] [] t41662 = true := by
  decide +kernel
def t41661 : CertTree := (.branch false t77033 [(2,t77034),(4,t77035),(5,t77036),(7,t77037)])
theorem t41661_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,5,0,7,8,3] [] [] t41661 = true := by
  dsimp only [t41661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77033_ok,t77034_ok,t77035_ok,t77036_ok,t77037_ok]
  decide +kernel
def t41660 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t41660_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,5,8,7,0,3] [] [] t41660 = true := by
  decide +kernel
def t41659 : CertTree := (.branch false t77028 [(2,t77029),(4,t77030),(7,t77031),(9,t77032)])
theorem t41659_ok : checkTreeNode 12 85 9 [2,4,0,1,0,8,5,0,7,0,3] [] [] t41659 = true := by
  dsimp only [t41659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77028_ok,t77029_ok,t77030_ok,t77031_ok,t77032_ok]
  decide +kernel
def t41658 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t41658_ok : checkTreeNode 12 85 9 [2,4,0,1,8,0,5,0,7,0,3] [] [] t41658 = true := by
  decide +kernel
def t41657 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41657_ok : checkTreeNode 12 85 9 [2,4,8,1,0,0,5,0,7,0,3] [] [] t41657 = true := by
  decide +kernel
def t41656 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41656_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,5,0,7,0,3] [8] [] t41656 = true := by
  decide +kernel
def t41655 : CertTree := (.branch false t77023 [(2,t77024),(4,t77025),(7,t77026),(8,t77027)])
theorem t41655_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,5,0,0,8,3] [] [] t41655 = true := by
  dsimp only [t41655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77023_ok,t77024_ok,t77025_ok,t77026_ok,t77027_ok]
  decide +kernel
def t41654 : CertTree := (.dual 13 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t41654_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,5,0,8,0,3] [] [] t41654 = true := by
  decide +kernel
def t41653 : CertTree := (.dual 5000 [(128,p 0x175cb4a05a4e292622414834618830c2),(385,p 0x175cb4a04a4e25261e39482c418820c2),(128,p 0x5d725281a314824418820c2)] [])
theorem t41653_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,5,8,0,0,3] [] [] t41653 = true := by
  decide +kernel
def t41652 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t41652_ok : checkTreeNode 12 85 9 [2,4,0,1,8,7,5,0,0,0,3] [] [] t41652 = true := by
  decide +kernel
def t41651 : CertTree := (.conflictDup 1 3 5 7)
theorem t41651_ok : checkTreeNode 12 85 9 [2,4,8,1,0,7,5,0,0,0,3] [] [] t41651 = true := by
  decide +kernel
def t41650 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t41650_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,5,0,0,0,3] [8] [] t41650 = true := by
  decide +kernel
def t20598 : CertTree := (.branch false t41674 [(2,t41675),(4,t41676),(5,t41677),(6,t41678),(8,t41679)])
theorem t20598_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,5,0,7,3] [] [] t20598 = true := by
  dsimp only [t20598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41674_ok,t41675_ok,t41676_ok,t41677_ok,t41678_ok,t41679_ok]
  decide +kernel
def t20597 : CertTree := (.dual 10003 [(385,p 0x2e5a922d482e9a2414834618828c2),(961,p 0x2e5a922d482689a314824418820c2),(577,p 0x2d4a1e6962948)] [])
theorem t20597_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,5,7,0,3] [] [] t20597 = true := by
  decide +kernel
def t20596 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2414834518828c2),(1,p 0x2eb94940949c89a314824418820c2)] [])
theorem t20596_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,7,5,0,0,3] [] [] t20596 = true := by
  decide +kernel
def t20595 : CertTree := (.branch false t41668 [(2,t41669),(4,t41670),(6,t41671),(8,t41672),(9,t41673)])
theorem t20595_ok : checkTreeNode 12 85 8 [2,4,0,1,0,7,0,5,0,0,3] [] [] t20595 = true := by
  dsimp only [t20595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41668_ok,t41669_ok,t41670_ok,t41671_ok,t41672_ok,t41673_ok]
  decide +kernel
def t20594 : CertTree := (.dual 10000 [(833,p 0x2eb96941344831439882c518828c2),(278,p 0x2eb96941344731431882c518828c2),(1667,p 0x1725291e318c)] [])
theorem t20594_ok : checkTreeNode 12 85 8 [2,4,0,1,7,0,0,5,0,0,3] [] [] t20594 = true := by
  decide +kernel
def t20593 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t20593_ok : checkTreeNode 12 85 8 [2,4,7,1,0,0,0,5,0,0,3] [] [] t20593 = true := by
  decide +kernel
def t20592 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t20592_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,5,0,0,3] [7] [] t20592 = true := by
  decide +kernel
def t20591 : CertTree := (.branch false t41662 [(2,t41663),(4,t41664),(5,t41665),(7,t41666),(8,t41667)])
theorem t20591_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,5,0,0,7,3] [] [] t20591 = true := by
  dsimp only [t20591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41662_ok,t41663_ok,t41664_ok,t41665_ok,t41666_ok,t41667_ok]
  decide +kernel
def t20590 : CertTree := (.branch false t41656 [(2,t41657),(4,t41658),(5,t41659),(7,t41660),(9,t41661)])
theorem t20590_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,5,0,7,0,3] [] [] t20590 = true := by
  dsimp only [t20590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41656_ok,t41657_ok,t41658_ok,t41659_ok,t41660_ok,t41661_ok]
  decide +kernel
def t20589 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2414834518828c2),(1,p 0x2eb94940949c89a314824418820c2)] [])
theorem t20589_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,5,7,0,0,3] [] [] t20589 = true := by
  decide +kernel
def t20588 : CertTree := (.branch false t41650 [(2,t41651),(4,t41652),(7,t41653),(8,t41654),(9,t41655)])
theorem t20588_ok : checkTreeNode 12 85 8 [2,4,0,1,0,7,5,0,0,0,3] [] [] t20588 = true := by
  dsimp only [t20588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41650_ok,t41651_ok,t41652_ok,t41653_ok,t41654_ok,t41655_ok]
  decide +kernel
def t20587 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5c94a4318c)] [])
theorem t20587_ok : checkTreeNode 12 85 8 [2,4,0,1,7,0,5,0,0,0,3] [] [] t20587 = true := by
  decide +kernel
def t20586 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t20586_ok : checkTreeNode 12 85 8 [2,4,7,1,0,0,5,0,0,0,3] [] [] t20586 = true := by
  decide +kernel
def t20585 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20585_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,5,0,0,0,3] [7] [] t20585 = true := by
  decide +kernel
def t9552 : CertTree := (.branch false t20592 [(2,t20593),(4,t20594),(5,t20595),(6,t20596),(8,t20597),(9,t20598)])
theorem t9552_ok : checkTreeNode 12 85 7 [2,4,0,1,0,0,0,5,0,0,3] [] [] t9552 = true := by
  dsimp only [t9552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20592_ok,t20593_ok,t20594_ok,t20595_ok,t20596_ok,t20597_ok,t20598_ok]
  decide +kernel
def t9551 : CertTree := (.branch false t20585 [(2,t20586),(4,t20587),(5,t20588),(7,t20589),(8,t20590),(9,t20591)])
theorem t9551_ok : checkTreeNode 12 85 7 [2,4,0,1,0,0,5,0,0,0,3] [] [] t9551 = true := by
  dsimp only [t9551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20585_ok,t20586_ok,t20587_ok,t20588_ok,t20589_ok,t20590_ok,t20591_ok]
  decide +kernel
def t3806 : CertTree := (.advance 0 2 t9552)
theorem t3806_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,0,5,0,0,3] [] [] t3806 = true := by
  dsimp only [t3806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9552_ok]
  decide +kernel
def t3805 : CertTree := (.advance 0 2 t9551)
theorem t3805_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,5,0,0,0,3] [] [] t3805 = true := by
  dsimp only [t3805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9551_ok]
  decide +kernel
end Pure12L85
