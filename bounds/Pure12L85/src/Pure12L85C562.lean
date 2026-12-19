import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t192091 : CertTree := (.conflictDup 3 5 8 11)
theorem t192091_ok : checkTreeNode 12 85 14 [1,9,0,6,12,8,7,4,13,2,3] [] [] t192091 = true := by
  decide +kernel
def t192090 : CertTree := (.conflictDup 2 4 5 8)
theorem t192090_ok : checkTreeNode 12 85 14 [1,9,13,6,12,8,7,4,0,2,3] [] [] t192090 = true := by
  decide +kernel
def t192089 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192089_ok : checkTreeNode 12 85 14 [1,9,0,6,12,8,7,4,0,2,3] [13] [] t192089 = true := by
  decide +kernel
def t192088 : CertTree := (.conflictDup 2 4 8 11)
theorem t192088_ok : checkTreeNode 12 85 14 [1,9,12,6,0,8,7,4,13,2,3] [] [] t192088 = true := by
  decide +kernel
def t192087 : CertTree := (.conflictDup 3 5 5 8)
theorem t192087_ok : checkTreeNode 12 85 14 [1,9,12,6,13,8,7,4,0,2,3] [] [] t192087 = true := by
  decide +kernel
def t192086 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192086_ok : checkTreeNode 12 85 14 [1,9,12,6,0,8,7,4,0,2,3] [13] [] t192086 = true := by
  decide +kernel
def t192085 : CertTree := (.conflictDup 3 5 8 11)
theorem t192085_ok : checkTreeNode 12 85 14 [1,8,0,6,12,10,7,4,13,2,3] [] [] t192085 = true := by
  decide +kernel
def t192084 : CertTree := (.conflictDup 1 3 5 8)
theorem t192084_ok : checkTreeNode 12 85 14 [1,8,13,6,12,10,7,4,0,2,3] [] [] t192084 = true := by
  decide +kernel
def t192083 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192083_ok : checkTreeNode 12 85 14 [1,8,0,6,12,10,7,4,0,2,3] [13] [] t192083 = true := by
  decide +kernel
def t192082 : CertTree := (.conflictDup 4 6 7 11)
theorem t192082_ok : checkTreeNode 12 85 14 [1,8,0,6,10,12,7,4,13,2,3] [] [] t192082 = true := by
  decide +kernel
def t192081 : CertTree := (.conflictDup 2 4 5 7)
theorem t192081_ok : checkTreeNode 12 85 14 [1,8,13,6,10,12,7,4,0,2,3] [] [] t192081 = true := by
  decide +kernel
def t192080 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192080_ok : checkTreeNode 12 85 14 [1,8,0,6,10,12,7,4,0,2,3] [13] [] t192080 = true := by
  decide +kernel
def t192079 : CertTree := (.conflictDup 2 4 8 11)
theorem t192079_ok : checkTreeNode 12 85 14 [1,8,12,6,10,0,7,4,13,2,3] [] [] t192079 = true := by
  decide +kernel
def t192078 : CertTree := (.conflictDup 1 3 5 7)
theorem t192078_ok : checkTreeNode 12 85 14 [1,8,12,6,10,13,7,4,0,2,3] [] [] t192078 = true := by
  decide +kernel
def t192077 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192077_ok : checkTreeNode 12 85 14 [1,8,12,6,10,0,7,4,0,2,3] [13] [] t192077 = true := by
  decide +kernel
def t192076 : CertTree := (.conflictDup 4 6 8 11)
theorem t192076_ok : checkTreeNode 12 85 14 [1,9,0,6,11,7,8,4,13,2,3] [] [] t192076 = true := by
  decide +kernel
def t192075 : CertTree := (.conflictDup 2 4 5 8)
theorem t192075_ok : checkTreeNode 12 85 14 [1,9,13,6,11,7,8,4,0,2,3] [] [] t192075 = true := by
  decide +kernel
def t192074 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192074_ok : checkTreeNode 12 85 14 [1,9,0,6,11,7,8,4,0,2,3] [13] [] t192074 = true := by
  decide +kernel
def t192073 : CertTree := (.conflictDup 5 7 8 10)
theorem t192073_ok : checkTreeNode 12 85 14 [1,9,11,6,0,7,8,4,13,2,3] [] [] t192073 = true := by
  decide +kernel
def t192072 : CertTree := (.conflictDup 3 5 5 8)
theorem t192072_ok : checkTreeNode 12 85 14 [1,9,11,6,13,7,8,4,0,2,3] [] [] t192072 = true := by
  decide +kernel
def t192071 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192071_ok : checkTreeNode 12 85 14 [1,9,11,6,0,7,8,4,0,2,3] [13] [] t192071 = true := by
  decide +kernel
def t168118 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168118_ok : checkTreeNode 12 85 13 [1,9,0,6,0,8,7,4,12,2,3] [] [] t168118 = true := by
  decide +kernel
def t168117 : CertTree := (.branch false t192089 [(2,t192090),(8,t192091)])
theorem t168117_ok : checkTreeNode 12 85 13 [1,9,0,6,12,8,7,4,0,2,3] [] [] t168117 = true := by
  dsimp only [t168117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192089_ok,t192090_ok,t192091_ok]
  decide +kernel
def t168116 : CertTree := (.branch false t192086 [(4,t192087),(8,t192088)])
theorem t168116_ok : checkTreeNode 12 85 13 [1,9,12,6,0,8,7,4,0,2,3] [] [] t168116 = true := by
  dsimp only [t168116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192086_ok,t192087_ok,t192088_ok]
  decide +kernel
def t168115 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t168115_ok : checkTreeNode 12 85 13 [1,9,0,6,0,8,7,4,0,2,3] [12] [] t168115 = true := by
  decide +kernel
def t168114 : CertTree := (.conflictDup 1 3 8 11)
theorem t168114_ok : checkTreeNode 12 85 13 [1,9,8,6,0,0,7,4,12,2,3] [] [] t168114 = true := by
  decide +kernel
def t168113 : CertTree := (.conflictDup 1 4 5 8)
theorem t168113_ok : checkTreeNode 12 85 13 [1,9,8,6,0,12,7,4,0,2,3] [] [] t168113 = true := by
  decide +kernel
def t168112 : CertTree := (.conflictDup 0 3 3 5)
theorem t168112_ok : checkTreeNode 12 85 13 [1,9,8,6,12,0,7,4,0,2,3] [] [] t168112 = true := by
  decide +kernel
def t168111 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t168111_ok : checkTreeNode 12 85 13 [1,9,8,6,0,0,7,4,0,2,3] [12] [] t168111 = true := by
  decide +kernel
def t168110 : CertTree := (.conflictDup 5 7 8 11)
theorem t168110_ok : checkTreeNode 12 85 13 [1,8,0,6,0,10,7,4,12,2,3] [] [] t168110 = true := by
  decide +kernel
def t168109 : CertTree := (.branch false t192083 [(2,t192084),(8,t192085)])
theorem t168109_ok : checkTreeNode 12 85 13 [1,8,0,6,12,10,7,4,0,2,3] [] [] t168109 = true := by
  dsimp only [t168109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192083_ok,t192084_ok,t192085_ok]
  decide +kernel
def t168108 : CertTree := (.conflictDup 0 3 5 8)
theorem t168108_ok : checkTreeNode 12 85 13 [1,8,12,6,0,10,7,4,0,2,3] [] [] t168108 = true := by
  decide +kernel
def t168107 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t168107_ok : checkTreeNode 12 85 13 [1,8,0,6,0,10,7,4,0,2,3] [12] [] t168107 = true := by
  decide +kernel
def t168106 : CertTree := (.conflictDup 3 5 7 9)
theorem t168106_ok : checkTreeNode 12 85 13 [1,8,0,6,10,0,7,4,12,2,3] [] [] t168106 = true := by
  decide +kernel
def t168105 : CertTree := (.branch false t192080 [(2,t192081),(8,t192082)])
theorem t168105_ok : checkTreeNode 12 85 13 [1,8,0,6,10,12,7,4,0,2,3] [] [] t168105 = true := by
  dsimp only [t168105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192080_ok,t192081_ok,t192082_ok]
  decide +kernel
def t168104 : CertTree := (.branch false t192077 [(5,t192078),(8,t192079)])
theorem t168104_ok : checkTreeNode 12 85 13 [1,8,12,6,10,0,7,4,0,2,3] [] [] t168104 = true := by
  dsimp only [t168104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192077_ok,t192078_ok,t192079_ok]
  decide +kernel
def t168103 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168103_ok : checkTreeNode 12 85 13 [1,8,0,6,10,0,7,4,0,2,3] [12] [] t168103 = true := by
  decide +kernel
def t168102 : CertTree := (.conflictDup 1 3 7 10)
theorem t168102_ok : checkTreeNode 12 85 13 [1,8,10,6,0,0,7,4,12,2,3] [] [] t168102 = true := by
  decide +kernel
def t168101 : CertTree := (.conflictDup 0 3 5 7)
theorem t168101_ok : checkTreeNode 12 85 13 [1,8,10,6,0,12,7,4,0,2,3] [] [] t168101 = true := by
  decide +kernel
def t168100 : CertTree := (.conflictDup 1 3 3 5)
theorem t168100_ok : checkTreeNode 12 85 13 [1,8,10,6,12,0,7,4,0,2,3] [] [] t168100 = true := by
  decide +kernel
def t168099 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t168099_ok : checkTreeNode 12 85 13 [1,8,10,6,0,0,7,4,0,2,3] [12] [] t168099 = true := by
  decide +kernel
def t168098 : CertTree := (.branch false t192074 [(2,t192075),(8,t192076)])
theorem t168098_ok : checkTreeNode 12 85 13 [1,9,0,6,11,7,8,4,0,2,3] [] [] t168098 = true := by
  dsimp only [t168098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192074_ok,t192075_ok,t192076_ok]
  decide +kernel
def t168097 : CertTree := (.branch false t192071 [(4,t192072),(8,t192073)])
theorem t168097_ok : checkTreeNode 12 85 13 [1,9,11,6,0,7,8,4,0,2,3] [] [] t168097 = true := by
  dsimp only [t168097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192071_ok,t192072_ok,t192073_ok]
  decide +kernel
def t168096 : CertTree := (.conflictDup 2 4 8 10)
theorem t168096_ok : checkTreeNode 12 85 13 [1,10,8,6,0,7,9,4,12,2,3] [] [] t168096 = true := by
  decide +kernel
def t168095 : CertTree := (.conflictDup 0 3 4 6)
theorem t168095_ok : checkTreeNode 12 85 13 [1,10,8,6,12,7,9,4,0,2,3] [] [] t168095 = true := by
  decide +kernel
def t168094 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t168094_ok : checkTreeNode 12 85 13 [1,10,8,6,0,7,9,4,0,2,3] [12] [] t168094 = true := by
  decide +kernel
def t168093 : CertTree := (.conflictDup 4 6 8 11)
theorem t168093_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,11,4,12,2,3] [] [] t168093 = true := by
  decide +kernel
def t168092 : CertTree := (.conflictDup 2 4 5 7)
theorem t168092_ok : checkTreeNode 12 85 13 [1,8,12,6,10,7,11,4,0,2,3] [] [] t168092 = true := by
  decide +kernel
def t168091 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168091_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,11,4,0,2,3] [12] [] t168091 = true := by
  decide +kernel
def t168090 : CertTree := (.conflictDup 6 8 8 10)
theorem t168090_ok : checkTreeNode 12 85 13 [1,8,0,6,7,11,10,4,12,2,3] [] [] t168090 = true := by
  decide +kernel
def t168089 : CertTree := (.conflictDup 2 5 5 8)
theorem t168089_ok : checkTreeNode 12 85 13 [1,8,12,6,7,11,10,4,0,2,3] [] [] t168089 = true := by
  decide +kernel
def t168088 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168088_ok : checkTreeNode 12 85 13 [1,8,0,6,7,11,10,4,0,2,3] [12] [] t168088 = true := by
  decide +kernel
def t168087 : CertTree := (.conflictDup 2 4 8 11)
theorem t168087_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,10,4,12,2,3] [] [] t168087 = true := by
  decide +kernel
def t168086 : CertTree := (.conflictDup 0 4 5 8)
theorem t168086_ok : checkTreeNode 12 85 13 [1,8,11,6,7,12,10,4,0,2,3] [] [] t168086 = true := by
  decide +kernel
def t168085 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168085_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,10,4,0,2,3] [12] [] t168085 = true := by
  decide +kernel
def t168084 : CertTree := (.conflictDup 4 6 8 11)
theorem t168084_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,11,4,12,2,3] [] [] t168084 = true := by
  decide +kernel
def t168083 : CertTree := (.conflictDup 2 5 5 8)
theorem t168083_ok : checkTreeNode 12 85 13 [1,8,12,6,7,10,11,4,0,2,3] [] [] t168083 = true := by
  decide +kernel
def t168082 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168082_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,11,4,0,2,3] [12] [] t168082 = true := by
  decide +kernel
def t168081 : CertTree := (.conflictDup 1 3 7 10)
theorem t168081_ok : checkTreeNode 12 85 13 [1,8,10,6,7,0,11,4,12,2,3] [] [] t168081 = true := by
  decide +kernel
def t168080 : CertTree := (.conflictDup 2 5 5 7)
theorem t168080_ok : checkTreeNode 12 85 13 [1,8,10,6,7,12,11,4,0,2,3] [] [] t168080 = true := by
  decide +kernel
def t168079 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168079_ok : checkTreeNode 12 85 13 [1,8,10,6,7,0,11,4,0,2,3] [12] [] t168079 = true := by
  decide +kernel
def t168078 : CertTree := (.conflictDup 3 5 8 11)
theorem t168078_ok : checkTreeNode 12 85 13 [1,8,7,6,11,0,10,4,12,2,3] [] [] t168078 = true := by
  decide +kernel
def t168077 : CertTree := (.conflictDup 0 4 5 7)
theorem t168077_ok : checkTreeNode 12 85 13 [1,8,7,6,11,12,10,4,0,2,3] [] [] t168077 = true := by
  decide +kernel
def t168076 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168076_ok : checkTreeNode 12 85 13 [1,8,7,6,11,0,10,4,0,2,3] [12] [] t168076 = true := by
  decide +kernel
def t168075 : CertTree := (.conflictDup 3 5 8 11)
theorem t168075_ok : checkTreeNode 12 85 13 [1,7,0,6,11,10,9,4,12,2,3] [] [] t168075 = true := by
  decide +kernel
def t168074 : CertTree := (.conflictDup 1 3 5 7)
theorem t168074_ok : checkTreeNode 12 85 13 [1,7,12,6,11,10,9,4,0,2,3] [] [] t168074 = true := by
  decide +kernel
def t168073 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168073_ok : checkTreeNode 12 85 13 [1,7,0,6,11,10,9,4,0,2,3] [12] [] t168073 = true := by
  decide +kernel
def t168072 : CertTree := (.conflictDup 4 6 7 11)
theorem t168072_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,9,4,12,2,3] [] [] t168072 = true := by
  decide +kernel
def t168071 : CertTree := (.conflictDup 0 3 5 7)
theorem t168071_ok : checkTreeNode 12 85 13 [1,7,12,6,10,11,9,4,0,2,3] [] [] t168071 = true := by
  decide +kernel
def t168070 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168070_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,9,4,0,2,3] [12] [] t168070 = true := by
  decide +kernel
def t168069 : CertTree := (.conflictDup 2 4 8 11)
theorem t168069_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,9,4,12,2,3] [] [] t168069 = true := by
  decide +kernel
def t168068 : CertTree := (.conflictDup 0 4 5 8)
theorem t168068_ok : checkTreeNode 12 85 13 [1,7,11,6,10,12,9,4,0,2,3] [] [] t168068 = true := by
  decide +kernel
def t168067 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168067_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,9,4,0,2,3] [12] [] t168067 = true := by
  decide +kernel
def t168066 : CertTree := (.conflictDup 3 5 8 11)
theorem t168066_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,10,4,12,2,3] [] [] t168066 = true := by
  decide +kernel
def t168065 : CertTree := (.conflictDup 1 3 5 7)
theorem t168065_ok : checkTreeNode 12 85 13 [1,7,12,6,11,9,10,4,0,2,3] [] [] t168065 = true := by
  decide +kernel
def t168064 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168064_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,10,4,0,2,3] [12] [] t168064 = true := by
  decide +kernel
def t168063 : CertTree := (.conflictDup 3 5 7 9)
theorem t168063_ok : checkTreeNode 12 85 13 [1,7,0,6,10,9,11,4,12,2,3] [] [] t168063 = true := by
  decide +kernel
def t168062 : CertTree := (.conflictDup 0 3 5 7)
theorem t168062_ok : checkTreeNode 12 85 13 [1,7,12,6,10,9,11,4,0,2,3] [] [] t168062 = true := by
  decide +kernel
def t168061 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168061_ok : checkTreeNode 12 85 13 [1,7,0,6,10,9,11,4,0,2,3] [12] [] t168061 = true := by
  decide +kernel
def t168060 : CertTree := (.conflictDup 6 8 8 10)
theorem t168060_ok : checkTreeNode 12 85 13 [1,7,0,6,9,11,10,4,12,2,3] [] [] t168060 = true := by
  decide +kernel
def t168059 : CertTree := (.conflictDup 1 4 5 8)
theorem t168059_ok : checkTreeNode 12 85 13 [1,7,12,6,9,11,10,4,0,2,3] [] [] t168059 = true := by
  decide +kernel
def t168058 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168058_ok : checkTreeNode 12 85 13 [1,7,0,6,9,11,10,4,0,2,3] [12] [] t168058 = true := by
  decide +kernel
def t168057 : CertTree := (.conflictDup 2 4 8 11)
theorem t168057_ok : checkTreeNode 12 85 13 [1,7,11,6,9,0,10,4,12,2,3] [] [] t168057 = true := by
  decide +kernel
def t168056 : CertTree := (.conflictDup 2 5 5 8)
theorem t168056_ok : checkTreeNode 12 85 13 [1,7,11,6,9,12,10,4,0,2,3] [] [] t168056 = true := by
  decide +kernel
def t168055 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168055_ok : checkTreeNode 12 85 13 [1,7,11,6,9,0,10,4,0,2,3] [12] [] t168055 = true := by
  decide +kernel
def t168054 : CertTree := (.conflictDup 1 3 8 11)
theorem t168054_ok : checkTreeNode 12 85 13 [1,7,10,6,9,11,0,4,12,2,3] [] [] t168054 = true := by
  decide +kernel
def t168053 : CertTree := (.conflictDup 2 4 6 8)
theorem t168053_ok : checkTreeNode 12 85 13 [1,7,10,6,9,11,12,4,0,2,3] [] [] t168053 = true := by
  decide +kernel
def t168052 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168052_ok : checkTreeNode 12 85 13 [1,7,10,6,9,11,0,4,0,2,3] [12] [] t168052 = true := by
  decide +kernel
def t168051 : CertTree := (.conflictDup 0 3 8 11)
theorem t168051_ok : checkTreeNode 12 85 13 [1,7,9,6,0,11,10,4,12,2,3] [] [] t168051 = true := by
  decide +kernel
def t168050 : CertTree := (.conflictDup 0 4 4 6)
theorem t168050_ok : checkTreeNode 12 85 13 [1,7,9,6,12,11,10,4,0,2,3] [] [] t168050 = true := by
  decide +kernel
def t168049 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t168049_ok : checkTreeNode 12 85 13 [1,7,9,6,0,11,10,4,0,2,3] [12] [] t168049 = true := by
  decide +kernel
def t132579 : CertTree := (.branch false t168115 [(2,t168116),(4,t168117),(8,t168118)])
theorem t132579_ok : checkTreeNode 12 85 12 [1,9,0,6,0,8,7,4,0,2,3] [] [] t132579 = true := by
  dsimp only [t132579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168115_ok,t168116_ok,t168117_ok,t168118_ok]
  decide +kernel
def t132578 : CertTree := (.branch false t168111 [(4,t168112),(5,t168113),(8,t168114)])
theorem t132578_ok : checkTreeNode 12 85 12 [1,9,8,6,0,0,7,4,0,2,3] [] [] t132578 = true := by
  dsimp only [t132578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168111_ok,t168112_ok,t168113_ok,t168114_ok]
  decide +kernel
def t132577 : CertTree := (.branch false t168107 [(2,t168108),(4,t168109),(8,t168110)])
theorem t132577_ok : checkTreeNode 12 85 12 [1,8,0,6,0,10,7,4,0,2,3] [] [] t132577 = true := by
  dsimp only [t132577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168107_ok,t168108_ok,t168109_ok,t168110_ok]
  decide +kernel
def t132576 : CertTree := (.branch false t168103 [(2,t168104),(5,t168105),(8,t168106)])
theorem t132576_ok : checkTreeNode 12 85 12 [1,8,0,6,10,0,7,4,0,2,3] [] [] t132576 = true := by
  dsimp only [t132576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168103_ok,t168104_ok,t168105_ok,t168106_ok]
  decide +kernel
def t132575 : CertTree := (.branch false t168099 [(4,t168100),(5,t168101),(8,t168102)])
theorem t132575_ok : checkTreeNode 12 85 12 [1,8,10,6,0,0,7,4,0,2,3] [] [] t132575 = true := by
  dsimp only [t132575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168099_ok,t168100_ok,t168101_ok,t168102_ok]
  decide +kernel
def t132574 : CertTree := (.conflictDup 5 7 7 9)
theorem t132574_ok : checkTreeNode 12 85 12 [1,9,0,6,0,7,8,4,11,2,3] [] [] t132574 = true := by
  decide +kernel
def t132573 : CertTree := (.advance 6 8 t168098)
theorem t132573_ok : checkTreeNode 12 85 12 [1,9,0,6,11,7,8,4,0,2,3] [] [] t132573 = true := by
  dsimp only [t132573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168098_ok]
  decide +kernel
def t132572 : CertTree := (.advance 6 8 t168097)
theorem t132572_ok : checkTreeNode 12 85 12 [1,9,11,6,0,7,8,4,0,2,3] [] [] t132572 = true := by
  dsimp only [t132572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168097_ok]
  decide +kernel
def t132571 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132571_ok : checkTreeNode 12 85 12 [1,9,0,6,0,7,8,4,0,2,3] [11] [] t132571 = true := by
  decide +kernel
def t132570 : CertTree := (.conflictDup 4 6 7 9)
theorem t132570_ok : checkTreeNode 12 85 12 [1,9,0,6,8,7,0,4,11,2,3] [] [] t132570 = true := by
  decide +kernel
def t132569 : CertTree := (.conflictDup 4 6 6 8)
theorem t132569_ok : checkTreeNode 12 85 12 [1,9,0,6,8,7,11,4,0,2,3] [] [] t132569 = true := by
  decide +kernel
def t132568 : CertTree := (.conflictDup 0 3 3 6)
theorem t132568_ok : checkTreeNode 12 85 12 [1,9,11,6,8,7,0,4,0,2,3] [] [] t132568 = true := by
  decide +kernel
def t132567 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132567_ok : checkTreeNode 12 85 12 [1,9,0,6,8,7,0,4,0,2,3] [11] [] t132567 = true := by
  decide +kernel
def t132566 : CertTree := (.branch false t168094 [(4,t168095),(8,t168096)])
theorem t132566_ok : checkTreeNode 12 85 12 [1,10,8,6,0,7,9,4,0,2,3] [] [] t132566 = true := by
  dsimp only [t132566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168094_ok,t168095_ok,t168096_ok]
  decide +kernel
def t132565 : CertTree := (.conflictDup 1 3 7 10)
theorem t132565_ok : checkTreeNode 12 85 12 [1,9,8,6,0,7,0,4,11,2,3] [] [] t132565 = true := by
  decide +kernel
def t132564 : CertTree := (.conflictDup 0 3 5 7)
theorem t132564_ok : checkTreeNode 12 85 12 [1,9,8,6,0,7,11,4,0,2,3] [] [] t132564 = true := by
  decide +kernel
def t132563 : CertTree := (.conflictDup 0 3 4 6)
theorem t132563_ok : checkTreeNode 12 85 12 [1,9,8,6,11,7,0,4,0,2,3] [] [] t132563 = true := by
  decide +kernel
def t132562 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132562_ok : checkTreeNode 12 85 12 [1,9,8,6,0,7,0,4,0,2,3] [11] [] t132562 = true := by
  decide +kernel
def t132561 : CertTree := (.conflictDup 5 7 7 10)
theorem t132561_ok : checkTreeNode 12 85 12 [1,8,0,6,0,7,10,4,11,2,3] [] [] t132561 = true := by
  decide +kernel
def t132560 : CertTree := (.conflictDup 3 5 5 7)
theorem t132560_ok : checkTreeNode 12 85 12 [1,8,0,6,11,7,10,4,0,2,3] [] [] t132560 = true := by
  decide +kernel
def t132559 : CertTree := (.conflictDup 2 4 5 7)
theorem t132559_ok : checkTreeNode 12 85 12 [1,8,11,6,0,7,10,4,0,2,3] [] [] t132559 = true := by
  decide +kernel
def t132558 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132558_ok : checkTreeNode 12 85 12 [1,8,0,6,0,7,10,4,0,2,3] [11] [] t132558 = true := by
  decide +kernel
def t132557 : CertTree := (.conflictDup 3 5 8 11)
theorem t132557_ok : checkTreeNode 12 85 12 [1,8,0,6,10,7,0,4,11,2,3] [] [] t132557 = true := by
  decide +kernel
def t132556 : CertTree := (.branch false t168091 [(2,t168092),(8,t168093)])
theorem t132556_ok : checkTreeNode 12 85 12 [1,8,0,6,10,7,11,4,0,2,3] [] [] t132556 = true := by
  dsimp only [t132556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168091_ok,t168092_ok,t168093_ok]
  decide +kernel
def t132555 : CertTree := (.conflictDup 2 4 4 6)
theorem t132555_ok : checkTreeNode 12 85 12 [1,8,11,6,10,7,0,4,0,2,3] [] [] t132555 = true := by
  decide +kernel
def t132554 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132554_ok : checkTreeNode 12 85 12 [1,8,0,6,10,7,0,4,0,2,3] [11] [] t132554 = true := by
  decide +kernel
def t132553 : CertTree := (.conflictDup 2 4 8 11)
theorem t132553_ok : checkTreeNode 12 85 12 [1,8,10,6,0,7,0,4,11,2,3] [] [] t132553 = true := by
  decide +kernel
def t132552 : CertTree := (.conflictDup 1 3 5 7)
theorem t132552_ok : checkTreeNode 12 85 12 [1,8,10,6,0,7,11,4,0,2,3] [] [] t132552 = true := by
  decide +kernel
def t132551 : CertTree := (.conflictDup 1 3 4 6)
theorem t132551_ok : checkTreeNode 12 85 12 [1,8,10,6,11,7,0,4,0,2,3] [] [] t132551 = true := by
  decide +kernel
def t132550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132550_ok : checkTreeNode 12 85 12 [1,8,10,6,0,7,0,4,0,2,3] [11] [] t132550 = true := by
  decide +kernel
def t132549 : CertTree := (.conflictDup 3 5 8 10)
theorem t132549_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,0,4,11,2,3] [] [] t132549 = true := by
  decide +kernel
def t132548 : CertTree := (.conflictDup 4 6 6 8)
theorem t132548_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,11,4,0,2,3] [] [] t132548 = true := by
  decide +kernel
def t132547 : CertTree := (.conflictDup 0 3 3 6)
theorem t132547_ok : checkTreeNode 12 85 12 [1,9,11,6,7,8,0,4,0,2,3] [] [] t132547 = true := by
  decide +kernel
def t132546 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132546_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,0,4,0,2,3] [11] [] t132546 = true := by
  decide +kernel
def t132545 : CertTree := (.conflictDup 3 5 8 10)
theorem t132545_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,10,4,11,2,3] [] [] t132545 = true := by
  decide +kernel
def t132544 : CertTree := (.branch false t168088 [(2,t168089),(8,t168090)])
theorem t132544_ok : checkTreeNode 12 85 12 [1,8,0,6,7,11,10,4,0,2,3] [] [] t132544 = true := by
  dsimp only [t132544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168088_ok,t168089_ok,t168090_ok]
  decide +kernel
def t132543 : CertTree := (.branch false t168085 [(5,t168086),(8,t168087)])
theorem t132543_ok : checkTreeNode 12 85 12 [1,8,11,6,7,0,10,4,0,2,3] [] [] t132543 = true := by
  dsimp only [t132543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168085_ok,t168086_ok,t168087_ok]
  decide +kernel
def t132542 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132542_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,10,4,0,2,3] [11] [] t132542 = true := by
  decide +kernel
def t132541 : CertTree := (.conflictDup 3 5 8 10)
theorem t132541_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,0,4,11,2,3] [] [] t132541 = true := by
  decide +kernel
def t132540 : CertTree := (.branch false t168082 [(2,t168083),(8,t168084)])
theorem t132540_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,11,4,0,2,3] [] [] t132540 = true := by
  dsimp only [t132540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168082_ok,t168083_ok,t168084_ok]
  decide +kernel
def t132539 : CertTree := (.conflictDup 2 4 4 6)
theorem t132539_ok : checkTreeNode 12 85 12 [1,8,11,6,7,10,0,4,0,2,3] [] [] t132539 = true := by
  decide +kernel
def t132538 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132538_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,0,4,0,2,3] [11] [] t132538 = true := by
  decide +kernel
def t132537 : CertTree := (.conflictDup 2 4 8 11)
theorem t132537_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,0,4,11,2,3] [] [] t132537 = true := by
  decide +kernel
def t132536 : CertTree := (.branch false t168079 [(5,t168080),(8,t168081)])
theorem t132536_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,11,4,0,2,3] [] [] t132536 = true := by
  dsimp only [t132536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168079_ok,t168080_ok,t168081_ok]
  decide +kernel
def t132535 : CertTree := (.conflictDup 1 3 4 6)
theorem t132535_ok : checkTreeNode 12 85 12 [1,8,10,6,7,11,0,4,0,2,3] [] [] t132535 = true := by
  decide +kernel
def t132534 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132534_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,0,4,0,2,3] [11] [] t132534 = true := by
  decide +kernel
def t132533 : CertTree := (.conflictDup 1 3 8 11)
theorem t132533_ok : checkTreeNode 12 85 12 [1,9,7,6,0,0,8,4,11,2,3] [] [] t132533 = true := by
  decide +kernel
def t132532 : CertTree := (.conflictDup 0 4 5 8)
theorem t132532_ok : checkTreeNode 12 85 12 [1,9,7,6,0,11,8,4,0,2,3] [] [] t132532 = true := by
  decide +kernel
def t132531 : CertTree := (.conflictDup 0 3 3 5)
theorem t132531_ok : checkTreeNode 12 85 12 [1,9,7,6,11,0,8,4,0,2,3] [] [] t132531 = true := by
  decide +kernel
def t132530 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132530_ok : checkTreeNode 12 85 12 [1,9,7,6,0,0,8,4,0,2,3] [11] [] t132530 = true := by
  decide +kernel
def t132529 : CertTree := (.conflictDup 1 3 8 11)
theorem t132529_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,0,4,11,2,3] [] [] t132529 = true := by
  decide +kernel
def t132528 : CertTree := (.conflictDup 0 4 5 8)
theorem t132528_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,11,4,0,2,3] [] [] t132528 = true := by
  decide +kernel
def t132527 : CertTree := (.conflictDup 0 3 3 5)
theorem t132527_ok : checkTreeNode 12 85 12 [1,9,7,6,11,8,0,4,0,2,3] [] [] t132527 = true := by
  decide +kernel
def t132526 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132526_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,0,4,0,2,3] [11] [] t132526 = true := by
  decide +kernel
def t132525 : CertTree := (.conflictDup 0 3 8 11)
theorem t132525_ok : checkTreeNode 12 85 12 [1,8,7,6,0,0,10,4,11,2,3] [] [] t132525 = true := by
  decide +kernel
def t132524 : CertTree := (.conflictDup 1 4 5 7)
theorem t132524_ok : checkTreeNode 12 85 12 [1,8,7,6,0,11,10,4,0,2,3] [] [] t132524 = true := by
  decide +kernel
def t132523 : CertTree := (.branch false t168076 [(5,t168077),(8,t168078)])
theorem t132523_ok : checkTreeNode 12 85 12 [1,8,7,6,11,0,10,4,0,2,3] [] [] t132523 = true := by
  dsimp only [t132523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168076_ok,t168077_ok,t168078_ok]
  decide +kernel
def t132522 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132522_ok : checkTreeNode 12 85 12 [1,8,7,6,0,0,10,4,0,2,3] [11] [] t132522 = true := by
  decide +kernel
def t132521 : CertTree := (.conflictDup 0 3 8 11)
theorem t132521_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,0,4,11,2,3] [] [] t132521 = true := by
  decide +kernel
def t132520 : CertTree := (.conflictDup 1 3 6 8)
theorem t132520_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,11,4,0,2,3] [] [] t132520 = true := by
  decide +kernel
def t132519 : CertTree := (.conflictDup 1 4 4 6)
theorem t132519_ok : checkTreeNode 12 85 12 [1,8,7,6,11,10,0,4,0,2,3] [] [] t132519 = true := by
  decide +kernel
def t132518 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132518_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,0,4,0,2,3] [11] [] t132518 = true := by
  decide +kernel
def t132517 : CertTree := (.conflictDup 6 8 8 10)
theorem t132517_ok : checkTreeNode 12 85 12 [1,7,0,6,0,10,9,4,11,2,3] [] [] t132517 = true := by
  decide +kernel
def t132516 : CertTree := (.branch false t168073 [(2,t168074),(8,t168075)])
theorem t132516_ok : checkTreeNode 12 85 12 [1,7,0,6,11,10,9,4,0,2,3] [] [] t132516 = true := by
  dsimp only [t132516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168073_ok,t168074_ok,t168075_ok]
  decide +kernel
def t132515 : CertTree := (.conflictDup 0 3 5 7)
theorem t132515_ok : checkTreeNode 12 85 12 [1,7,11,6,0,10,9,4,0,2,3] [] [] t132515 = true := by
  decide +kernel
def t132514 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132514_ok : checkTreeNode 12 85 12 [1,7,0,6,0,10,9,4,0,2,3] [11] [] t132514 = true := by
  decide +kernel
def t132513 : CertTree := (.conflictDup 3 5 8 11)
theorem t132513_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,9,4,11,2,3] [] [] t132513 = true := by
  decide +kernel
def t132512 : CertTree := (.branch false t168070 [(2,t168071),(8,t168072)])
theorem t132512_ok : checkTreeNode 12 85 12 [1,7,0,6,10,11,9,4,0,2,3] [] [] t132512 = true := by
  dsimp only [t132512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168070_ok,t168071_ok,t168072_ok]
  decide +kernel
def t132511 : CertTree := (.branch false t168067 [(5,t168068),(8,t168069)])
theorem t132511_ok : checkTreeNode 12 85 12 [1,7,11,6,10,0,9,4,0,2,3] [] [] t132511 = true := by
  dsimp only [t132511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168067_ok,t168068_ok,t168069_ok]
  decide +kernel
def t132510 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132510_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,9,4,0,2,3] [11] [] t132510 = true := by
  decide +kernel
def t132509 : CertTree := (.conflictDup 2 4 8 11)
theorem t132509_ok : checkTreeNode 12 85 12 [1,7,10,6,0,0,9,4,11,2,3] [] [] t132509 = true := by
  decide +kernel
def t132508 : CertTree := (.conflictDup 0 4 5 8)
theorem t132508_ok : checkTreeNode 12 85 12 [1,7,10,6,0,11,9,4,0,2,3] [] [] t132508 = true := by
  decide +kernel
def t132507 : CertTree := (.conflictDup 1 3 3 5)
theorem t132507_ok : checkTreeNode 12 85 12 [1,7,10,6,11,0,9,4,0,2,3] [] [] t132507 = true := by
  decide +kernel
def t132506 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132506_ok : checkTreeNode 12 85 12 [1,7,10,6,0,0,9,4,0,2,3] [11] [] t132506 = true := by
  decide +kernel
def t132505 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132505_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,10,4,11,2,3] [] [] t132505 = true := by
  decide +kernel
def t132504 : CertTree := (.branch false t168064 [(2,t168065),(8,t168066)])
theorem t132504_ok : checkTreeNode 12 85 12 [1,7,0,6,11,9,10,4,0,2,3] [] [] t132504 = true := by
  dsimp only [t132504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168064_ok,t168065_ok,t168066_ok]
  decide +kernel
def t132503 : CertTree := (.conflictDup 0 3 5 7)
theorem t132503_ok : checkTreeNode 12 85 12 [1,7,11,6,0,9,10,4,0,2,3] [] [] t132503 = true := by
  decide +kernel
def t132502 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132502_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,10,4,0,2,3] [11] [] t132502 = true := by
  decide +kernel
def t132501 : CertTree := (.conflictDup 3 5 8 11)
theorem t132501_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,0,4,11,2,3] [] [] t132501 = true := by
  decide +kernel
def t132500 : CertTree := (.branch false t168061 [(2,t168062),(8,t168063)])
theorem t132500_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,11,4,0,2,3] [] [] t132500 = true := by
  dsimp only [t132500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168061_ok,t168062_ok,t168063_ok]
  decide +kernel
def t132499 : CertTree := (.conflictDup 0 3 4 6)
theorem t132499_ok : checkTreeNode 12 85 12 [1,7,11,6,10,9,0,4,0,2,3] [] [] t132499 = true := by
  decide +kernel
def t132498 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132498_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,0,4,0,2,3] [11] [] t132498 = true := by
  decide +kernel
def t132497 : CertTree := (.conflictDup 2 4 8 11)
theorem t132497_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,0,4,11,2,3] [] [] t132497 = true := by
  decide +kernel
def t132496 : CertTree := (.conflictDup 0 4 5 8)
theorem t132496_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,11,4,0,2,3] [] [] t132496 = true := by
  decide +kernel
def t132495 : CertTree := (.conflictDup 1 3 3 5)
theorem t132495_ok : checkTreeNode 12 85 12 [1,7,10,6,11,9,0,4,0,2,3] [] [] t132495 = true := by
  decide +kernel
def t132494 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132494_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,0,4,0,2,3] [11] [] t132494 = true := by
  decide +kernel
def t132493 : CertTree := (.conflictDup 3 5 7 9)
theorem t132493_ok : checkTreeNode 12 85 12 [1,7,0,6,9,0,10,4,11,2,3] [] [] t132493 = true := by
  decide +kernel
def t132492 : CertTree := (.branch false t168058 [(2,t168059),(8,t168060)])
theorem t132492_ok : checkTreeNode 12 85 12 [1,7,0,6,9,11,10,4,0,2,3] [] [] t132492 = true := by
  dsimp only [t132492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168058_ok,t168059_ok,t168060_ok]
  decide +kernel
def t132491 : CertTree := (.branch false t168055 [(5,t168056),(8,t168057)])
theorem t132491_ok : checkTreeNode 12 85 12 [1,7,11,6,9,0,10,4,0,2,3] [] [] t132491 = true := by
  dsimp only [t132491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168055_ok,t168056_ok,t168057_ok]
  decide +kernel
def t132490 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132490_ok : checkTreeNode 12 85 12 [1,7,0,6,9,0,10,4,0,2,3] [11] [] t132490 = true := by
  decide +kernel
def t132489 : CertTree := (.conflictDup 3 5 7 9)
theorem t132489_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,0,4,11,2,3] [] [] t132489 = true := by
  decide +kernel
def t132488 : CertTree := (.conflictDup 3 5 6 8)
theorem t132488_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,11,4,0,2,3] [] [] t132488 = true := by
  decide +kernel
def t132487 : CertTree := (.conflictDup 0 3 4 6)
theorem t132487_ok : checkTreeNode 12 85 12 [1,7,11,6,9,10,0,4,0,2,3] [] [] t132487 = true := by
  decide +kernel
def t132486 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132486_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,0,4,0,2,3] [11] [] t132486 = true := by
  decide +kernel
def t132485 : CertTree := (.conflictDup 2 4 8 11)
theorem t132485_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,0,4,11,2,3] [] [] t132485 = true := by
  decide +kernel
def t132484 : CertTree := (.conflictDup 3 5 6 8)
theorem t132484_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,11,4,0,2,3] [] [] t132484 = true := by
  decide +kernel
def t132483 : CertTree := (.branch false t168052 [(6,t168053),(8,t168054)])
theorem t132483_ok : checkTreeNode 12 85 12 [1,7,10,6,9,11,0,4,0,2,3] [] [] t132483 = true := by
  dsimp only [t132483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168052_ok,t168053_ok,t168054_ok]
  decide +kernel
def t132482 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132482_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,0,4,0,2,3] [11] [] t132482 = true := by
  decide +kernel
def t132481 : CertTree := (.conflictDup 1 3 8 11)
theorem t132481_ok : checkTreeNode 12 85 12 [1,7,9,6,0,0,10,4,11,2,3] [] [] t132481 = true := by
  decide +kernel
def t132480 : CertTree := (.branch false t168049 [(4,t168050),(8,t168051)])
theorem t132480_ok : checkTreeNode 12 85 12 [1,7,9,6,0,11,10,4,0,2,3] [] [] t132480 = true := by
  dsimp only [t132480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168049_ok,t168050_ok,t168051_ok]
  decide +kernel
def t132479 : CertTree := (.conflictDup 0 3 3 5)
theorem t132479_ok : checkTreeNode 12 85 12 [1,7,9,6,11,0,10,4,0,2,3] [] [] t132479 = true := by
  decide +kernel
def t132478 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132478_ok : checkTreeNode 12 85 12 [1,7,9,6,0,0,10,4,0,2,3] [11] [] t132478 = true := by
  decide +kernel
def t132477 : CertTree := (.conflictDup 1 3 8 11)
theorem t132477_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,0,4,11,2,3] [] [] t132477 = true := by
  decide +kernel
def t132476 : CertTree := (.conflictDup 2 4 6 8)
theorem t132476_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,11,4,0,2,3] [] [] t132476 = true := by
  decide +kernel
def t132475 : CertTree := (.conflictDup 0 3 3 5)
theorem t132475_ok : checkTreeNode 12 85 12 [1,7,9,6,11,10,0,4,0,2,3] [] [] t132475 = true := by
  decide +kernel
def t132474 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132474_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,0,4,0,2,3] [11] [] t132474 = true := by
  decide +kernel
def t94118 : CertTree := (.advance 6 8 t132579)
theorem t94118_ok : checkTreeNode 12 85 11 [1,9,0,6,0,8,7,4,0,2,3] [] [] t94118 = true := by
  dsimp only [t94118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132579_ok]
  decide +kernel
def t94117 : CertTree := (.conflictDup 5 7 7 10)
theorem t94117_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,7,4,10,2,3] [] [] t94117 = true := by
  decide +kernel
def t94116 : CertTree := (.conflictDup 3 5 5 7)
theorem t94116_ok : checkTreeNode 12 85 11 [1,0,8,6,10,9,7,4,0,2,3] [] [] t94116 = true := by
  decide +kernel
def t94115 : CertTree := (.conflictDup 0 2 6 8)
theorem t94115_ok : checkTreeNode 12 85 11 [1,10,8,6,0,9,7,4,0,2,3] [] [] t94115 = true := by
  decide +kernel
def t94114 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t94114_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,7,4,0,2,3] [10] [] t94114 = true := by
  decide +kernel
def t94113 : CertTree := (.advance 6 8 t132578)
theorem t94113_ok : checkTreeNode 12 85 11 [1,9,8,6,0,0,7,4,0,2,3] [] [] t94113 = true := by
  dsimp only [t94113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132578_ok]
  decide +kernel
def t94112 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94112_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,7,4,10,2,3] [] [] t94112 = true := by
  decide +kernel
def t94111 : CertTree := (.advance 6 8 t132577)
theorem t94111_ok : checkTreeNode 12 85 11 [1,8,0,6,0,10,7,4,0,2,3] [] [] t94111 = true := by
  dsimp only [t94111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132577_ok]
  decide +kernel
def t94110 : CertTree := (.advance 6 8 t132576)
theorem t94110_ok : checkTreeNode 12 85 11 [1,8,0,6,10,0,7,4,0,2,3] [] [] t94110 = true := by
  dsimp only [t94110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132576_ok]
  decide +kernel
def t94109 : CertTree := (.advance 6 8 t132575)
theorem t94109_ok : checkTreeNode 12 85 11 [1,8,10,6,0,0,7,4,0,2,3] [] [] t94109 = true := by
  dsimp only [t94109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132575_ok]
  decide +kernel
def t94108 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94108_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,7,4,0,2,3] [10] [] t94108 = true := by
  decide +kernel
def t94107 : CertTree := (.branch false t132571 [(2,t132572),(4,t132573),(8,t132574)])
theorem t94107_ok : checkTreeNode 12 85 11 [1,9,0,6,0,7,8,4,0,2,3] [] [] t94107 = true := by
  dsimp only [t94107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132571_ok,t132572_ok,t132573_ok,t132574_ok]
  decide +kernel
def t94106 : CertTree := (.branch false t132567 [(2,t132568),(6,t132569),(8,t132570)])
theorem t94106_ok : checkTreeNode 12 85 11 [1,9,0,6,8,7,0,4,0,2,3] [] [] t94106 = true := by
  dsimp only [t94106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132567_ok,t132568_ok,t132569_ok,t132570_ok]
  decide +kernel
def t94105 : CertTree := (.conflictDup 5 7 7 10)
theorem t94105_ok : checkTreeNode 12 85 11 [1,0,8,6,0,7,9,4,10,2,3] [] [] t94105 = true := by
  decide +kernel
def t94104 : CertTree := (.conflictDup 3 5 5 7)
theorem t94104_ok : checkTreeNode 12 85 11 [1,0,8,6,10,7,9,4,0,2,3] [] [] t94104 = true := by
  decide +kernel
def t94103 : CertTree := (.advance 0 2 t132566)
theorem t94103_ok : checkTreeNode 12 85 11 [1,10,8,6,0,7,9,4,0,2,3] [] [] t94103 = true := by
  dsimp only [t94103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132566_ok]
  decide +kernel
def t94102 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t94102_ok : checkTreeNode 12 85 11 [1,0,8,6,0,7,9,4,0,2,3] [10] [] t94102 = true := by
  decide +kernel
def t94101 : CertTree := (.branch false t132562 [(4,t132563),(6,t132564),(8,t132565)])
theorem t94101_ok : checkTreeNode 12 85 11 [1,9,8,6,0,7,0,4,0,2,3] [] [] t94101 = true := by
  dsimp only [t94101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132562_ok,t132563_ok,t132564_ok,t132565_ok]
  decide +kernel
def t94100 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t94100_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,0,4,10,2,3] [] [] t94100 = true := by
  decide +kernel
def t94099 : CertTree := (.branch false t132558 [(2,t132559),(4,t132560),(8,t132561)])
theorem t94099_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,10,4,0,2,3] [] [] t94099 = true := by
  dsimp only [t94099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132558_ok,t132559_ok,t132560_ok,t132561_ok]
  decide +kernel
def t94098 : CertTree := (.branch false t132554 [(2,t132555),(6,t132556),(8,t132557)])
theorem t94098_ok : checkTreeNode 12 85 11 [1,8,0,6,10,7,0,4,0,2,3] [] [] t94098 = true := by
  dsimp only [t94098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132554_ok,t132555_ok,t132556_ok,t132557_ok]
  decide +kernel
def t94097 : CertTree := (.branch false t132550 [(4,t132551),(6,t132552),(8,t132553)])
theorem t94097_ok : checkTreeNode 12 85 11 [1,8,10,6,0,7,0,4,0,2,3] [] [] t94097 = true := by
  dsimp only [t94097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132550_ok,t132551_ok,t132552_ok,t132553_ok]
  decide +kernel
def t94096 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94096_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,0,4,0,2,3] [10] [] t94096 = true := by
  decide +kernel
def t94095 : CertTree := (.branch false t132546 [(2,t132547),(6,t132548),(8,t132549)])
theorem t94095_ok : checkTreeNode 12 85 11 [1,9,0,6,7,8,0,4,0,2,3] [] [] t94095 = true := by
  dsimp only [t94095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132546_ok,t132547_ok,t132548_ok,t132549_ok]
  decide +kernel
def t94094 : CertTree := (.dual 10001 [(1667,p 0x89a318a24318818c2),(3333,p 0x1134631418c6)] [])
theorem t94094_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,0,4,10,2,3] [] [] t94094 = true := by
  decide +kernel
def t94093 : CertTree := (.branch false t132542 [(2,t132543),(5,t132544),(8,t132545)])
theorem t94093_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,10,4,0,2,3] [] [] t94093 = true := by
  dsimp only [t94093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132542_ok,t132543_ok,t132544_ok,t132545_ok]
  decide +kernel
def t94092 : CertTree := (.branch false t132538 [(2,t132539),(6,t132540),(8,t132541)])
theorem t94092_ok : checkTreeNode 12 85 11 [1,8,0,6,7,10,0,4,0,2,3] [] [] t94092 = true := by
  dsimp only [t94092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132538_ok,t132539_ok,t132540_ok,t132541_ok]
  decide +kernel
def t94091 : CertTree := (.branch false t132534 [(5,t132535),(6,t132536),(8,t132537)])
theorem t94091_ok : checkTreeNode 12 85 11 [1,8,10,6,7,0,0,4,0,2,3] [] [] t94091 = true := by
  dsimp only [t94091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132534_ok,t132535_ok,t132536_ok,t132537_ok]
  decide +kernel
def t94090 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94090_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,0,4,0,2,3] [10] [] t94090 = true := by
  decide +kernel
def t94089 : CertTree := (.conflictDup 6 8 8 10)
theorem t94089_ok : checkTreeNode 12 85 11 [1,0,7,6,0,9,8,4,10,2,3] [] [] t94089 = true := by
  decide +kernel
def t94088 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t94088_ok : checkTreeNode 12 85 11 [1,0,7,6,10,9,8,4,0,2,3] [] [] t94088 = true := by
  decide +kernel
def t94087 : CertTree := (.conflictDup 1 3 5 7)
theorem t94087_ok : checkTreeNode 12 85 11 [1,10,7,6,0,9,8,4,0,2,3] [] [] t94087 = true := by
  decide +kernel
def t94086 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t94086_ok : checkTreeNode 12 85 11 [1,0,7,6,0,9,8,4,0,2,3] [10] [] t94086 = true := by
  decide +kernel
def t94085 : CertTree := (.branch false t132530 [(4,t132531),(5,t132532),(8,t132533)])
theorem t94085_ok : checkTreeNode 12 85 11 [1,9,7,6,0,0,8,4,0,2,3] [] [] t94085 = true := by
  dsimp only [t94085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132530_ok,t132531_ok,t132532_ok,t132533_ok]
  decide +kernel
def t94084 : CertTree := (.branch false t132526 [(4,t132527),(6,t132528),(8,t132529)])
theorem t94084_ok : checkTreeNode 12 85 11 [1,9,7,6,0,8,0,4,0,2,3] [] [] t94084 = true := by
  dsimp only [t94084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132526_ok,t132527_ok,t132528_ok,t132529_ok]
  decide +kernel
def t94083 : CertTree := (.conflictDup 1 3 8 11)
theorem t94083_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,0,4,10,2,3] [] [] t94083 = true := by
  decide +kernel
def t94082 : CertTree := (.branch false t132522 [(4,t132523),(5,t132524),(8,t132525)])
theorem t94082_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,10,4,0,2,3] [] [] t94082 = true := by
  dsimp only [t94082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132522_ok,t132523_ok,t132524_ok,t132525_ok]
  decide +kernel
def t94081 : CertTree := (.branch false t132518 [(4,t132519),(6,t132520),(8,t132521)])
theorem t94081_ok : checkTreeNode 12 85 11 [1,8,7,6,0,10,0,4,0,2,3] [] [] t94081 = true := by
  dsimp only [t94081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132518_ok,t132519_ok,t132520_ok,t132521_ok]
  decide +kernel
def t94080 : CertTree := (.conflictDup 0 3 3 5)
theorem t94080_ok : checkTreeNode 12 85 11 [1,8,7,6,10,0,0,4,0,2,3] [] [] t94080 = true := by
  decide +kernel
def t94079 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t94079_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,0,4,0,2,3] [10] [] t94079 = true := by
  decide +kernel
def t94078 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94078_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,9,4,10,2,3] [] [] t94078 = true := by
  decide +kernel
def t94077 : CertTree := (.branch false t132514 [(2,t132515),(4,t132516),(8,t132517)])
theorem t94077_ok : checkTreeNode 12 85 11 [1,7,0,6,0,10,9,4,0,2,3] [] [] t94077 = true := by
  dsimp only [t94077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132514_ok,t132515_ok,t132516_ok,t132517_ok]
  decide +kernel
def t94076 : CertTree := (.branch false t132510 [(2,t132511),(5,t132512),(8,t132513)])
theorem t94076_ok : checkTreeNode 12 85 11 [1,7,0,6,10,0,9,4,0,2,3] [] [] t94076 = true := by
  dsimp only [t94076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132510_ok,t132511_ok,t132512_ok,t132513_ok]
  decide +kernel
def t94075 : CertTree := (.branch false t132506 [(4,t132507),(5,t132508),(8,t132509)])
theorem t94075_ok : checkTreeNode 12 85 11 [1,7,10,6,0,0,9,4,0,2,3] [] [] t94075 = true := by
  dsimp only [t94075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132506_ok,t132507_ok,t132508_ok,t132509_ok]
  decide +kernel
def t94074 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94074_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,9,4,0,2,3] [10] [] t94074 = true := by
  decide +kernel
def t94073 : CertTree := (.dual 4 [(1,p 0x111ce61a294824318818c2),(1,p 0x739c294a)] [])
theorem t94073_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,0,4,10,2,3] [] [] t94073 = true := by
  decide +kernel
def t94072 : CertTree := (.branch false t132502 [(2,t132503),(4,t132504),(8,t132505)])
theorem t94072_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,10,4,0,2,3] [] [] t94072 = true := by
  dsimp only [t94072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132502_ok,t132503_ok,t132504_ok,t132505_ok]
  decide +kernel
def t94071 : CertTree := (.branch false t132498 [(2,t132499),(6,t132500),(8,t132501)])
theorem t94071_ok : checkTreeNode 12 85 11 [1,7,0,6,10,9,0,4,0,2,3] [] [] t94071 = true := by
  dsimp only [t94071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132498_ok,t132499_ok,t132500_ok,t132501_ok]
  decide +kernel
def t94070 : CertTree := (.branch false t132494 [(4,t132495),(6,t132496),(8,t132497)])
theorem t94070_ok : checkTreeNode 12 85 11 [1,7,10,6,0,9,0,4,0,2,3] [] [] t94070 = true := by
  dsimp only [t94070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132494_ok,t132495_ok,t132496_ok,t132497_ok]
  decide +kernel
def t94069 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94069_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,0,4,0,2,3] [10] [] t94069 = true := by
  decide +kernel
def t94068 : CertTree := (.conflictDup 3 5 8 11)
theorem t94068_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,0,4,10,2,3] [] [] t94068 = true := by
  decide +kernel
def t94067 : CertTree := (.branch false t132490 [(2,t132491),(5,t132492),(8,t132493)])
theorem t94067_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,10,4,0,2,3] [] [] t94067 = true := by
  dsimp only [t94067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132490_ok,t132491_ok,t132492_ok,t132493_ok]
  decide +kernel
def t94066 : CertTree := (.branch false t132486 [(2,t132487),(6,t132488),(8,t132489)])
theorem t94066_ok : checkTreeNode 12 85 11 [1,7,0,6,9,10,0,4,0,2,3] [] [] t94066 = true := by
  dsimp only [t94066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132486_ok,t132487_ok,t132488_ok,t132489_ok]
  decide +kernel
def t94065 : CertTree := (.branch false t132482 [(5,t132483),(6,t132484),(8,t132485)])
theorem t94065_ok : checkTreeNode 12 85 11 [1,7,10,6,9,0,0,4,0,2,3] [] [] t94065 = true := by
  dsimp only [t94065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132482_ok,t132483_ok,t132484_ok,t132485_ok]
  decide +kernel
def t94064 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94064_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,0,4,0,2,3] [10] [] t94064 = true := by
  decide +kernel
def t94063 : CertTree := (.conflictDup 2 4 8 11)
theorem t94063_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,0,4,10,2,3] [] [] t94063 = true := by
  decide +kernel
def t94062 : CertTree := (.branch false t132478 [(4,t132479),(5,t132480),(8,t132481)])
theorem t94062_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,10,4,0,2,3] [] [] t94062 = true := by
  dsimp only [t94062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132478_ok,t132479_ok,t132480_ok,t132481_ok]
  decide +kernel
def t94061 : CertTree := (.branch false t132474 [(4,t132475),(6,t132476),(8,t132477)])
theorem t94061_ok : checkTreeNode 12 85 11 [1,7,9,6,0,10,0,4,0,2,3] [] [] t94061 = true := by
  dsimp only [t94061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132474_ok,t132475_ok,t132476_ok,t132477_ok]
  decide +kernel
def t94060 : CertTree := (.conflictDup 1 3 3 5)
theorem t94060_ok : checkTreeNode 12 85 11 [1,7,9,6,10,0,0,4,0,2,3] [] [] t94060 = true := by
  decide +kernel
def t94059 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t94059_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,0,4,0,2,3] [10] [] t94059 = true := by
  decide +kernel
def t57282 : CertTree := (.conflictDup 6 8 8 10)
theorem t57282_ok : checkTreeNode 12 85 10 [1,0,0,6,0,8,7,4,9,2,3] [] [] t57282 = true := by
  decide +kernel
def t57281 : CertTree := (.conflictDup 3 5 5 7)
theorem t57281_ok : checkTreeNode 12 85 10 [1,0,0,6,9,8,7,4,0,2,3] [] [] t57281 = true := by
  decide +kernel
def t57280 : CertTree := (.conflictDup 2 4 5 7)
theorem t57280_ok : checkTreeNode 12 85 10 [1,0,9,6,0,8,7,4,0,2,3] [] [] t57280 = true := by
  decide +kernel
def t57279 : CertTree := (.advance 0 2 t94118)
theorem t57279_ok : checkTreeNode 12 85 10 [1,9,0,6,0,8,7,4,0,2,3] [] [] t57279 = true := by
  dsimp only [t57279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94118_ok]
  decide +kernel
def t57278 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t57278_ok : checkTreeNode 12 85 10 [1,0,0,6,0,8,7,4,0,2,3] [9] [] t57278 = true := by
  decide +kernel
def t57277 : CertTree := (.conflictDup 2 4 8 11)
theorem t57277_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,7,4,9,2,3] [] [] t57277 = true := by
  decide +kernel
def t57276 : CertTree := (.branch false t94114 [(1,t94115),(4,t94116),(8,t94117)])
theorem t57276_ok : checkTreeNode 12 85 10 [1,0,8,6,0,9,7,4,0,2,3] [] [] t57276 = true := by
  dsimp only [t57276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94114_ok,t94115_ok,t94116_ok,t94117_ok]
  decide +kernel
def t57275 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57275_ok : checkTreeNode 12 85 10 [1,0,8,6,9,0,7,4,0,2,3] [] [] t57275 = true := by
  decide +kernel
def t57274 : CertTree := (.advance 0 2 t94113)
theorem t57274_ok : checkTreeNode 12 85 10 [1,9,8,6,0,0,7,4,0,2,3] [] [] t57274 = true := by
  dsimp only [t57274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94113_ok]
  decide +kernel
def t57273 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t57273_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,7,4,0,2,3] [9] [] t57273 = true := by
  decide +kernel
def t57272 : CertTree := (.branch false t94108 [(2,t94109),(4,t94110),(5,t94111),(8,t94112)])
theorem t57272_ok : checkTreeNode 12 85 10 [1,8,0,6,0,0,7,4,0,2,3] [] [] t57272 = true := by
  dsimp only [t57272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94108_ok,t94109_ok,t94110_ok,t94111_ok,t94112_ok]
  decide +kernel
def t57271 : CertTree := (.conflictDup 5 7 7 10)
theorem t57271_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,8,4,9,2,3] [] [] t57271 = true := by
  decide +kernel
def t57270 : CertTree := (.conflictDup 3 5 5 7)
theorem t57270_ok : checkTreeNode 12 85 10 [1,0,0,6,9,7,8,4,0,2,3] [] [] t57270 = true := by
  decide +kernel
def t57269 : CertTree := (.conflictDup 2 4 5 7)
theorem t57269_ok : checkTreeNode 12 85 10 [1,0,9,6,0,7,8,4,0,2,3] [] [] t57269 = true := by
  decide +kernel
def t57268 : CertTree := (.advance 0 2 t94107)
theorem t57268_ok : checkTreeNode 12 85 10 [1,9,0,6,0,7,8,4,0,2,3] [] [] t57268 = true := by
  dsimp only [t57268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94107_ok]
  decide +kernel
def t57267 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t57267_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,8,4,0,2,3] [9] [] t57267 = true := by
  decide +kernel
def t57266 : CertTree := (.conflictDup 3 5 8 11)
theorem t57266_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,0,4,9,2,3] [] [] t57266 = true := by
  decide +kernel
def t57265 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t57265_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,9,4,0,2,3] [] [] t57265 = true := by
  decide +kernel
def t57264 : CertTree := (.conflictDup 2 4 4 6)
theorem t57264_ok : checkTreeNode 12 85 10 [1,0,9,6,8,7,0,4,0,2,3] [] [] t57264 = true := by
  decide +kernel
def t57263 : CertTree := (.advance 0 2 t94106)
theorem t57263_ok : checkTreeNode 12 85 10 [1,9,0,6,8,7,0,4,0,2,3] [] [] t57263 = true := by
  dsimp only [t57263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94106_ok]
  decide +kernel
def t57262 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t57262_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,0,4,0,2,3] [9] [] t57262 = true := by
  decide +kernel
def t57261 : CertTree := (.conflictDup 2 4 8 11)
theorem t57261_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,0,4,9,2,3] [] [] t57261 = true := by
  decide +kernel
def t57260 : CertTree := (.branch false t94102 [(1,t94103),(4,t94104),(8,t94105)])
theorem t57260_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,9,4,0,2,3] [] [] t57260 = true := by
  dsimp only [t57260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94102_ok,t94103_ok,t94104_ok,t94105_ok]
  decide +kernel
def t57259 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57259_ok : checkTreeNode 12 85 10 [1,0,8,6,9,7,0,4,0,2,3] [] [] t57259 = true := by
  decide +kernel
def t57258 : CertTree := (.advance 0 2 t94101)
theorem t57258_ok : checkTreeNode 12 85 10 [1,9,8,6,0,7,0,4,0,2,3] [] [] t57258 = true := by
  dsimp only [t57258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94101_ok]
  decide +kernel
def t57257 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t57257_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,0,4,0,2,3] [9] [] t57257 = true := by
  decide +kernel
def t57256 : CertTree := (.branch false t94096 [(2,t94097),(4,t94098),(6,t94099),(8,t94100)])
theorem t57256_ok : checkTreeNode 12 85 10 [1,8,0,6,0,7,0,4,0,2,3] [] [] t57256 = true := by
  dsimp only [t57256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94096_ok,t94097_ok,t94098_ok,t94099_ok,t94100_ok]
  decide +kernel
def t57255 : CertTree := (.conflictDup 4 6 7 10)
theorem t57255_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,0,4,9,2,3] [] [] t57255 = true := by
  decide +kernel
def t57254 : CertTree := (.conflictDup 3 5 6 8)
theorem t57254_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,9,4,0,2,3] [] [] t57254 = true := by
  decide +kernel
def t57253 : CertTree := (.conflictDup 2 4 4 6)
theorem t57253_ok : checkTreeNode 12 85 10 [1,0,9,6,7,8,0,4,0,2,3] [] [] t57253 = true := by
  decide +kernel
def t57252 : CertTree := (.advance 0 2 t94095)
theorem t57252_ok : checkTreeNode 12 85 10 [1,9,0,6,7,8,0,4,0,2,3] [] [] t57252 = true := by
  dsimp only [t57252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94095_ok]
  decide +kernel
def t57251 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t57251_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,0,4,0,2,3] [9] [] t57251 = true := by
  decide +kernel
def t57250 : CertTree := (.branch false t94090 [(2,t94091),(5,t94092),(6,t94093),(8,t94094)])
theorem t57250_ok : checkTreeNode 12 85 10 [1,8,0,6,7,0,0,4,0,2,3] [] [] t57250 = true := by
  dsimp only [t57250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94090_ok,t94091_ok,t94092_ok,t94093_ok,t94094_ok]
  decide +kernel
def t57249 : CertTree := (.conflictDup 2 4 7 9)
theorem t57249_ok : checkTreeNode 12 85 10 [1,0,7,6,0,0,8,4,9,2,3] [] [] t57249 = true := by
  decide +kernel
def t57248 : CertTree := (.branch false t94086 [(1,t94087),(4,t94088),(8,t94089)])
theorem t57248_ok : checkTreeNode 12 85 10 [1,0,7,6,0,9,8,4,0,2,3] [] [] t57248 = true := by
  dsimp only [t57248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94086_ok,t94087_ok,t94088_ok,t94089_ok]
  decide +kernel
def t57247 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57247_ok : checkTreeNode 12 85 10 [1,0,7,6,9,0,8,4,0,2,3] [] [] t57247 = true := by
  decide +kernel
def t57246 : CertTree := (.advance 0 2 t94085)
theorem t57246_ok : checkTreeNode 12 85 10 [1,9,7,6,0,0,8,4,0,2,3] [] [] t57246 = true := by
  dsimp only [t57246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94085_ok]
  decide +kernel
def t57245 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t57245_ok : checkTreeNode 12 85 10 [1,0,7,6,0,0,8,4,0,2,3] [9] [] t57245 = true := by
  decide +kernel
def t57244 : CertTree := (.conflictDup 2 4 7 9)
theorem t57244_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,0,4,9,2,3] [] [] t57244 = true := by
  decide +kernel
def t57243 : CertTree := (.conflictDup 2 4 6 8)
theorem t57243_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,9,4,0,2,3] [] [] t57243 = true := by
  decide +kernel
def t57242 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57242_ok : checkTreeNode 12 85 10 [1,0,7,6,9,8,0,4,0,2,3] [] [] t57242 = true := by
  decide +kernel
def t57241 : CertTree := (.advance 0 2 t94084)
theorem t57241_ok : checkTreeNode 12 85 10 [1,9,7,6,0,8,0,4,0,2,3] [] [] t57241 = true := by
  dsimp only [t57241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94084_ok]
  decide +kernel
def t57240 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t57240_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,0,4,0,2,3] [9] [] t57240 = true := by
  decide +kernel
def t57239 : CertTree := (.branch false t94079 [(4,t94080),(5,t94081),(6,t94082),(8,t94083)])
theorem t57239_ok : checkTreeNode 12 85 10 [1,8,7,6,0,0,0,4,0,2,3] [] [] t57239 = true := by
  dsimp only [t57239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94079_ok,t94080_ok,t94081_ok,t94082_ok,t94083_ok]
  decide +kernel
def t57238 : CertTree := (.dual 2 [(1,p 0x44d2c529020c6)] [])
theorem t57238_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,0,4,9,2,3] [] [] t57238 = true := by
  decide +kernel
def t57237 : CertTree := (.branch false t94074 [(2,t94075),(4,t94076),(5,t94077),(8,t94078)])
theorem t57237_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,9,4,0,2,3] [] [] t57237 = true := by
  dsimp only [t57237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94074_ok,t94075_ok,t94076_ok,t94077_ok,t94078_ok]
  decide +kernel
def t57236 : CertTree := (.branch false t94069 [(2,t94070),(4,t94071),(6,t94072),(8,t94073)])
theorem t57236_ok : checkTreeNode 12 85 10 [1,7,0,6,0,9,0,4,0,2,3] [] [] t57236 = true := by
  dsimp only [t57236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94069_ok,t94070_ok,t94071_ok,t94072_ok,t94073_ok]
  decide +kernel
def t57235 : CertTree := (.branch false t94064 [(2,t94065),(5,t94066),(6,t94067),(8,t94068)])
theorem t57235_ok : checkTreeNode 12 85 10 [1,7,0,6,9,0,0,4,0,2,3] [] [] t57235 = true := by
  dsimp only [t57235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94064_ok,t94065_ok,t94066_ok,t94067_ok,t94068_ok]
  decide +kernel
def t57234 : CertTree := (.branch false t94059 [(4,t94060),(5,t94061),(6,t94062),(8,t94063)])
theorem t57234_ok : checkTreeNode 12 85 10 [1,7,9,6,0,0,0,4,0,2,3] [] [] t57234 = true := by
  dsimp only [t57234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94059_ok,t94060_ok,t94061_ok,t94062_ok,t94063_ok]
  decide +kernel
def t57233 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57233_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,0,4,0,2,3] [9] [] t57233 = true := by
  decide +kernel
def t30568 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30568_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,7,4,8,2,3] [] [] t30568 = true := by
  decide +kernel
def t30567 : CertTree := (.branch false t57278 [(1,t57279),(2,t57280),(4,t57281),(8,t57282)])
theorem t30567_ok : checkTreeNode 12 85 9 [1,0,0,6,0,8,7,4,0,2,3] [] [] t30567 = true := by
  dsimp only [t30567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57278_ok,t57279_ok,t57280_ok,t57281_ok,t57282_ok]
  decide +kernel
def t30566 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30566_ok : checkTreeNode 12 85 9 [1,0,0,6,8,0,7,4,0,2,3] [] [] t30566 = true := by
  decide +kernel
def t30565 : CertTree := (.branch false t57273 [(1,t57274),(4,t57275),(5,t57276),(8,t57277)])
theorem t30565_ok : checkTreeNode 12 85 9 [1,0,8,6,0,0,7,4,0,2,3] [] [] t30565 = true := by
  dsimp only [t30565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57273_ok,t57274_ok,t57275_ok,t57276_ok,t57277_ok]
  decide +kernel
def t30564 : CertTree := (.advance 0 2 t57272)
theorem t30564_ok : checkTreeNode 12 85 9 [1,8,0,6,0,0,7,4,0,2,3] [] [] t30564 = true := by
  dsimp only [t30564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57272_ok]
  decide +kernel
def t30563 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30563_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,7,4,0,2,3] [8] [] t30563 = true := by
  decide +kernel
def t30562 : CertTree := (.dual 10000 [(556,p 0x2641cc3c62904922082),(555,p 0x2241cc3c62904922082),(556,p 0x2241cc34629048e1882),(555,p 0x2239cc34629048a1082)] [])
theorem t30562_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,0,4,8,2,3] [] [] t30562 = true := by
  decide +kernel
def t30561 : CertTree := (.branch false t57267 [(1,t57268),(2,t57269),(4,t57270),(8,t57271)])
theorem t30561_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,8,4,0,2,3] [] [] t30561 = true := by
  dsimp only [t30561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57267_ok,t57268_ok,t57269_ok,t57270_ok,t57271_ok]
  decide +kernel
def t30560 : CertTree := (.branch false t57262 [(1,t57263),(2,t57264),(6,t57265),(8,t57266)])
theorem t30560_ok : checkTreeNode 12 85 9 [1,0,0,6,8,7,0,4,0,2,3] [] [] t30560 = true := by
  dsimp only [t30560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57262_ok,t57263_ok,t57264_ok,t57265_ok,t57266_ok]
  decide +kernel
def t30559 : CertTree := (.branch false t57257 [(1,t57258),(4,t57259),(6,t57260),(8,t57261)])
theorem t30559_ok : checkTreeNode 12 85 9 [1,0,8,6,0,7,0,4,0,2,3] [] [] t30559 = true := by
  dsimp only [t30559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57257_ok,t57258_ok,t57259_ok,t57260_ok,t57261_ok]
  decide +kernel
def t30558 : CertTree := (.advance 0 2 t57256)
theorem t30558_ok : checkTreeNode 12 85 9 [1,8,0,6,0,7,0,4,0,2,3] [] [] t30558 = true := by
  dsimp only [t30558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57256_ok]
  decide +kernel
def t30557 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t30557_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,0,4,0,2,3] [8] [] t30557 = true := by
  decide +kernel
def t30556 : CertTree := (.conflictDup 3 5 8 11)
theorem t30556_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,0,4,8,2,3] [] [] t30556 = true := by
  decide +kernel
def t30555 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30555_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,8,4,0,2,3] [] [] t30555 = true := by
  decide +kernel
def t30554 : CertTree := (.branch false t57251 [(1,t57252),(2,t57253),(6,t57254),(8,t57255)])
theorem t30554_ok : checkTreeNode 12 85 9 [1,0,0,6,7,8,0,4,0,2,3] [] [] t30554 = true := by
  dsimp only [t30554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57251_ok,t57252_ok,t57253_ok,t57254_ok,t57255_ok]
  decide +kernel
def t30553 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t30553_ok : checkTreeNode 12 85 9 [1,0,8,6,7,0,0,4,0,2,3] [] [] t30553 = true := by
  decide +kernel
def t30552 : CertTree := (.advance 0 2 t57250)
theorem t30552_ok : checkTreeNode 12 85 9 [1,8,0,6,7,0,0,4,0,2,3] [] [] t30552 = true := by
  dsimp only [t30552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57250_ok]
  decide +kernel
def t30551 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t30551_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,0,4,0,2,3] [8] [] t30551 = true := by
  decide +kernel
def t30550 : CertTree := (.conflictDup 2 4 8 11)
theorem t30550_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,0,4,8,2,3] [] [] t30550 = true := by
  decide +kernel
def t30549 : CertTree := (.branch false t57245 [(1,t57246),(4,t57247),(5,t57248),(8,t57249)])
theorem t30549_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,8,4,0,2,3] [] [] t30549 = true := by
  dsimp only [t30549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57245_ok,t57246_ok,t57247_ok,t57248_ok,t57249_ok]
  decide +kernel
def t30548 : CertTree := (.branch false t57240 [(1,t57241),(4,t57242),(6,t57243),(8,t57244)])
theorem t30548_ok : checkTreeNode 12 85 9 [1,0,7,6,0,8,0,4,0,2,3] [] [] t30548 = true := by
  dsimp only [t30548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57240_ok,t57241_ok,t57242_ok,t57243_ok,t57244_ok]
  decide +kernel
def t30547 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t30547_ok : checkTreeNode 12 85 9 [1,0,7,6,8,0,0,4,0,2,3] [] [] t30547 = true := by
  decide +kernel
def t30546 : CertTree := (.advance 0 2 t57239)
theorem t30546_ok : checkTreeNode 12 85 9 [1,8,7,6,0,0,0,4,0,2,3] [] [] t30546 = true := by
  dsimp only [t30546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57239_ok]
  decide +kernel
def t30545 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t30545_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,0,4,0,2,3] [8] [] t30545 = true := by
  decide +kernel
def t30544 : CertTree := (.branch false t57233 [(2,t57234),(4,t57235),(5,t57236),(6,t57237),(8,t57238)])
theorem t30544_ok : checkTreeNode 12 85 9 [1,7,0,6,0,0,0,4,0,2,3] [] [] t30544 = true := by
  dsimp only [t30544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57233_ok,t57234_ok,t57235_ok,t57236_ok,t57237_ok,t57238_ok]
  decide +kernel
def t15392 : CertTree := (.dual 10001 [(234,p 0x5d73c72906922082),(351,p 0x54f3c62905922082),(351,p 0x4cf3c629058e1882),(204,p 0x4cf3c629048e1882),(410,p 0x3cf34529048e1882),(146,p 0x3cf34529048a1082),(29,p 0x3cf34529038a1082),(1140,p 0xf34529438a1082)] [])
theorem t15392_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,0,4,7,2,3] [] [] t15392 = true := by
  decide +kernel
def t15391 : CertTree := (.branch false t30563 [(1,t30564),(2,t30565),(4,t30566),(5,t30567),(8,t30568)])
theorem t15391_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,7,4,0,2,3] [] [] t15391 = true := by
  dsimp only [t15391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30563_ok,t30564_ok,t30565_ok,t30566_ok,t30567_ok,t30568_ok]
  decide +kernel
def t15390 : CertTree := (.branch false t30557 [(1,t30558),(2,t30559),(4,t30560),(6,t30561),(8,t30562)])
theorem t15390_ok : checkTreeNode 12 85 8 [1,0,0,6,0,7,0,4,0,2,3] [] [] t15390 = true := by
  dsimp only [t15390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30557_ok,t30558_ok,t30559_ok,t30560_ok,t30561_ok,t30562_ok]
  decide +kernel
def t15389 : CertTree := (.branch false t30551 [(1,t30552),(2,t30553),(5,t30554),(6,t30555),(8,t30556)])
theorem t15389_ok : checkTreeNode 12 85 8 [1,0,0,6,7,0,0,4,0,2,3] [] [] t15389 = true := by
  dsimp only [t15389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30551_ok,t30552_ok,t30553_ok,t30554_ok,t30555_ok,t30556_ok]
  decide +kernel
def t15388 : CertTree := (.branch false t30545 [(1,t30546),(4,t30547),(5,t30548),(6,t30549),(8,t30550)])
theorem t15388_ok : checkTreeNode 12 85 8 [1,0,7,6,0,0,0,4,0,2,3] [] [] t15388 = true := by
  dsimp only [t15388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30545_ok,t30546_ok,t30547_ok,t30548_ok,t30549_ok,t30550_ok]
  decide +kernel
def t15387 : CertTree := (.advance 0 2 t30544)
theorem t15387_ok : checkTreeNode 12 85 8 [1,7,0,6,0,0,0,4,0,2,3] [] [] t15387 = true := by
  dsimp only [t15387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30544_ok]
  decide +kernel
def t15386 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15386_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,0,4,0,2,3] [7] [] t15386 = true := by
  decide +kernel
def t7188 : CertTree := (.branch false t15386 [(1,t15387),(2,t15388),(4,t15389),(5,t15390),(6,t15391),(8,t15392)])
theorem t7188_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,0,4,0,2,3] [] [] t7188 = true := by
  dsimp only [t7188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15386_ok,t15387_ok,t15388_ok,t15389_ok,t15390_ok,t15391_ok,t15392_ok]
  decide +kernel
end Pure12L85
