import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t157689 : CertTree := (.conflictDup 3 6 6 8)
theorem t157689_ok : checkTreeNode 12 85 13 [1,2,0,4,7,10,12,9,6,8,5] [] [] t157689 = true := by
  decide +kernel
def t157688 : CertTree := (.conflictDup 0 4 8 11)
theorem t157688_ok : checkTreeNode 12 85 13 [1,2,12,4,7,10,0,9,6,8,5] [] [] t157688 = true := by
  decide +kernel
def t157687 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157687_ok : checkTreeNode 12 85 13 [1,2,0,4,7,10,0,9,6,8,5] [12] [] t157687 = true := by
  decide +kernel
def t117739 : CertTree := (.conflictDup 5 7 7 9)
theorem t117739_ok : checkTreeNode 12 85 12 [1,2,0,4,10,9,8,11,6,7,5] [] [] t117739 = true := by
  decide +kernel
def t117738 : CertTree := (.conflictDup 0 4 8 11)
theorem t117738_ok : checkTreeNode 12 85 12 [1,2,11,4,10,9,8,0,6,7,5] [] [] t117738 = true := by
  decide +kernel
def t117737 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t117737_ok : checkTreeNode 12 85 12 [1,2,0,4,10,9,8,0,6,7,5] [11] [] t117737 = true := by
  decide +kernel
def t117736 : CertTree := (.branch false t157687 [(2,t157688),(6,t157689)])
theorem t117736_ok : checkTreeNode 12 85 12 [1,2,0,4,7,10,0,9,6,8,5] [] [] t117736 = true := by
  dsimp only [t117736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157687_ok,t157688_ok,t157689_ok]
  decide +kernel
def t117735 : CertTree := (.conflictDup 5 7 7 10)
theorem t117735_ok : checkTreeNode 12 85 12 [1,2,0,4,9,10,11,6,8,7,5] [] [] t117735 = true := by
  decide +kernel
def t117734 : CertTree := (.conflictDup 2 4 8 10)
theorem t117734_ok : checkTreeNode 12 85 12 [1,2,11,4,9,10,0,6,8,7,5] [] [] t117734 = true := by
  decide +kernel
def t117733 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t117733_ok : checkTreeNode 12 85 12 [1,2,0,4,9,10,0,6,8,7,5] [11] [] t117733 = true := by
  decide +kernel
def t79117 : CertTree := (.conflictDup 6 8 8 11)
theorem t79117_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,10,8,6,7,5] [] [] t79117 = true := by
  decide +kernel
def t79116 : CertTree := (.conflictDup 3 5 7 9)
theorem t79116_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,0,8,6,7,5] [] [] t79116 = true := by
  decide +kernel
def t79115 : CertTree := (.conflictDup 1 3 9 11)
theorem t79115_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,0,8,6,7,5] [] [] t79115 = true := by
  decide +kernel
def t79114 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79114_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,0,8,6,7,5] [10] [] t79114 = true := by
  decide +kernel
def t79113 : CertTree := (.conflictDup 6 8 8 11)
theorem t79113_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,10,6,7,5] [] [] t79113 = true := by
  decide +kernel
def t79112 : CertTree := (.branch false t117737 [(2,t117738),(7,t117739)])
theorem t79112_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,8,0,6,7,5] [] [] t79112 = true := by
  dsimp only [t79112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117737_ok,t117738_ok,t117739_ok]
  decide +kernel
def t79111 : CertTree := (.conflictDup 1 3 9 11)
theorem t79111_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,8,0,6,7,5] [] [] t79111 = true := by
  decide +kernel
def t79110 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79110_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,0,6,7,5] [10] [] t79110 = true := by
  decide +kernel
def t79109 : CertTree := (.conflictDup 5 7 8 11)
theorem t79109_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,10,9,6,7,5] [] [] t79109 = true := by
  decide +kernel
def t79108 : CertTree := (.conflictDup 4 6 8 11)
theorem t79108_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,0,9,6,7,5] [] [] t79108 = true := by
  decide +kernel
def t79107 : CertTree := (.conflictDup 1 3 9 11)
theorem t79107_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,0,9,6,7,5] [] [] t79107 = true := by
  decide +kernel
def t79106 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79106_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,0,9,6,7,5] [10] [] t79106 = true := by
  decide +kernel
def t79105 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79105_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,10,6,7,5] [] [] t79105 = true := by
  decide +kernel
def t79104 : CertTree := (.conflictDup 4 6 8 11)
theorem t79104_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,9,0,6,7,5] [] [] t79104 = true := by
  decide +kernel
def t79103 : CertTree := (.conflictDup 1 3 9 11)
theorem t79103_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,9,0,6,7,5] [] [] t79103 = true := by
  decide +kernel
def t79102 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79102_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,0,6,7,5] [10] [] t79102 = true := by
  decide +kernel
def t79101 : CertTree := (.conflictDup 5 7 7 9)
theorem t79101_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,10,6,8,5] [] [] t79101 = true := by
  decide +kernel
def t79100 : CertTree := (.conflictDup 4 6 8 11)
theorem t79100_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,7,0,6,8,5] [] [] t79100 = true := by
  decide +kernel
def t79099 : CertTree := (.conflictDup 0 3 9 11)
theorem t79099_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,7,0,6,8,5] [] [] t79099 = true := by
  decide +kernel
def t79098 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79098_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,0,6,8,5] [10] [] t79098 = true := by
  decide +kernel
def t79097 : CertTree := (.conflictDup 6 8 8 11)
theorem t79097_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,10,9,6,8,5] [] [] t79097 = true := by
  decide +kernel
def t79096 : CertTree := (.conflictDup 3 5 8 10)
theorem t79096_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,0,9,6,8,5] [] [] t79096 = true := by
  decide +kernel
def t79095 : CertTree := (.conflictDup 0 3 9 11)
theorem t79095_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,0,9,6,8,5] [] [] t79095 = true := by
  decide +kernel
def t79094 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79094_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,0,9,6,8,5] [10] [] t79094 = true := by
  decide +kernel
def t79093 : CertTree := (.conflictDup 6 8 8 11)
theorem t79093_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,10,6,8,5] [] [] t79093 = true := by
  decide +kernel
def t79092 : CertTree := (.conflictDup 3 5 8 10)
theorem t79092_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,9,0,6,8,5] [] [] t79092 = true := by
  decide +kernel
def t79091 : CertTree := (.conflictDup 0 3 9 11)
theorem t79091_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,9,0,6,8,5] [] [] t79091 = true := by
  decide +kernel
def t79090 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79090_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,0,6,8,5] [10] [] t79090 = true := by
  decide +kernel
def t79089 : CertTree := (.conflictDup 6 8 8 11)
theorem t79089_ok : checkTreeNode 12 85 11 [1,2,0,4,7,0,10,9,6,8,5] [] [] t79089 = true := by
  decide +kernel
def t79088 : CertTree := (.advance 3 5 t117736)
theorem t79088_ok : checkTreeNode 12 85 11 [1,2,0,4,7,10,0,9,6,8,5] [] [] t79088 = true := by
  dsimp only [t79088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117736_ok]
  decide +kernel
def t79087 : CertTree := (.conflictDup 0 3 9 11)
theorem t79087_ok : checkTreeNode 12 85 11 [1,2,10,4,7,0,0,9,6,8,5] [] [] t79087 = true := by
  decide +kernel
def t79086 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79086_ok : checkTreeNode 12 85 11 [1,2,0,4,7,0,0,9,6,8,5] [10] [] t79086 = true := by
  decide +kernel
def t79085 : CertTree := (.conflictDup 6 8 8 11)
theorem t79085_ok : checkTreeNode 12 85 11 [1,2,0,4,7,0,9,10,6,8,5] [] [] t79085 = true := by
  decide +kernel
def t79084 : CertTree := (.conflictDup 5 7 8 11)
theorem t79084_ok : checkTreeNode 12 85 11 [1,2,0,4,7,10,9,0,6,8,5] [] [] t79084 = true := by
  decide +kernel
def t79083 : CertTree := (.conflictDup 0 3 9 11)
theorem t79083_ok : checkTreeNode 12 85 11 [1,2,10,4,7,0,9,0,6,8,5] [] [] t79083 = true := by
  decide +kernel
def t79082 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79082_ok : checkTreeNode 12 85 11 [1,2,0,4,7,0,9,0,6,8,5] [10] [] t79082 = true := by
  decide +kernel
def t79081 : CertTree := (.conflictDup 4 6 7 9)
theorem t79081_ok : checkTreeNode 12 85 11 [1,2,0,4,7,9,0,10,6,8,5] [] [] t79081 = true := by
  decide +kernel
def t79080 : CertTree := (.conflictDup 5 7 8 11)
theorem t79080_ok : checkTreeNode 12 85 11 [1,2,0,4,7,9,10,0,6,8,5] [] [] t79080 = true := by
  decide +kernel
def t79079 : CertTree := (.conflictDup 0 3 9 11)
theorem t79079_ok : checkTreeNode 12 85 11 [1,2,10,4,7,9,0,0,6,8,5] [] [] t79079 = true := by
  decide +kernel
def t79078 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79078_ok : checkTreeNode 12 85 11 [1,2,0,4,7,9,0,0,6,8,5] [10] [] t79078 = true := by
  decide +kernel
def t79077 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79077_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,10,6,8,7,5] [] [] t79077 = true := by
  decide +kernel
def t79076 : CertTree := (.conflictDup 3 5 7 9)
theorem t79076_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,0,6,8,7,5] [] [] t79076 = true := by
  decide +kernel
def t79075 : CertTree := (.conflictDup 1 3 9 11)
theorem t79075_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,0,6,8,7,5] [] [] t79075 = true := by
  decide +kernel
def t79074 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79074_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,0,6,8,7,5] [10] [] t79074 = true := by
  decide +kernel
def t79073 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79073_ok : checkTreeNode 12 85 11 [1,2,0,4,9,0,10,6,8,7,5] [] [] t79073 = true := by
  decide +kernel
def t79072 : CertTree := (.branch false t117733 [(2,t117734),(6,t117735)])
theorem t79072_ok : checkTreeNode 12 85 11 [1,2,0,4,9,10,0,6,8,7,5] [] [] t79072 = true := by
  dsimp only [t79072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117733_ok,t117734_ok,t117735_ok]
  decide +kernel
def t79071 : CertTree := (.conflictDup 1 3 9 11)
theorem t79071_ok : checkTreeNode 12 85 11 [1,2,10,4,9,0,0,6,8,7,5] [] [] t79071 = true := by
  decide +kernel
def t79070 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79070_ok : checkTreeNode 12 85 11 [1,2,0,4,9,0,0,6,8,7,5] [10] [] t79070 = true := by
  decide +kernel
def t79069 : CertTree := (.conflictDup 5 7 8 10)
theorem t79069_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,6,10,7,5] [] [] t79069 = true := by
  decide +kernel
def t79068 : CertTree := (.conflictDup 3 5 6 8)
theorem t79068_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,8,6,0,7,5] [] [] t79068 = true := by
  decide +kernel
def t79067 : CertTree := (.conflictDup 1 3 9 11)
theorem t79067_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,8,6,0,7,5] [] [] t79067 = true := by
  decide +kernel
def t79066 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79066_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,6,0,7,5] [10] [] t79066 = true := by
  decide +kernel
def t79065 : CertTree := (.conflictDup 6 8 8 10)
theorem t79065_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,10,6,9,7,5] [] [] t79065 = true := by
  decide +kernel
def t79064 : CertTree := (.conflictDup 3 6 7 10)
theorem t79064_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,0,6,9,7,5] [] [] t79064 = true := by
  decide +kernel
def t79063 : CertTree := (.conflictDup 1 3 9 11)
theorem t79063_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,0,6,9,7,5] [] [] t79063 = true := by
  decide +kernel
def t79062 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79062_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,0,6,9,7,5] [10] [] t79062 = true := by
  decide +kernel
def t79061 : CertTree := (.conflictDup 5 7 8 10)
theorem t79061_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,6,10,7,5] [] [] t79061 = true := by
  decide +kernel
def t79060 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79060_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,9,6,0,7,5] [] [] t79060 = true := by
  decide +kernel
def t79059 : CertTree := (.conflictDup 1 3 9 11)
theorem t79059_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,9,6,0,7,5] [] [] t79059 = true := by
  decide +kernel
def t79058 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79058_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,6,0,7,5] [10] [] t79058 = true := by
  decide +kernel
def t79057 : CertTree := (.conflictDup 4 6 8 10)
theorem t79057_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,0,6,10,7,5] [] [] t79057 = true := by
  decide +kernel
def t79056 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79056_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,10,6,0,7,5] [] [] t79056 = true := by
  decide +kernel
def t79055 : CertTree := (.conflictDup 1 3 9 11)
theorem t79055_ok : checkTreeNode 12 85 11 [1,2,10,4,9,8,0,6,0,7,5] [] [] t79055 = true := by
  decide +kernel
def t79054 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79054_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,0,6,0,7,5] [10] [] t79054 = true := by
  decide +kernel
def t79053 : CertTree := (.conflictDup 5 7 8 10)
theorem t79053_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,10,6,9,8,5] [] [] t79053 = true := by
  decide +kernel
def t79052 : CertTree := (.conflictDup 4 6 8 10)
theorem t79052_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,0,6,9,8,5] [] [] t79052 = true := by
  decide +kernel
def t79051 : CertTree := (.conflictDup 0 3 9 11)
theorem t79051_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,0,6,9,8,5] [] [] t79051 = true := by
  decide +kernel
def t79050 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79050_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,0,6,9,8,5] [10] [] t79050 = true := by
  decide +kernel
def t79049 : CertTree := (.conflictDup 5 7 7 9)
theorem t79049_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,6,10,8,5] [] [] t79049 = true := by
  decide +kernel
def t79048 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79048_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,9,6,0,8,5] [] [] t79048 = true := by
  decide +kernel
def t79047 : CertTree := (.conflictDup 0 3 9 11)
theorem t79047_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,9,6,0,8,5] [] [] t79047 = true := by
  decide +kernel
def t79046 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79046_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,6,0,8,5] [10] [] t79046 = true := by
  decide +kernel
def t43203 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t43203_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,9,8,6,7,5] [] [] t43203 = true := by
  decide +kernel
def t43202 : CertTree := (.branch false t79114 [(2,t79115),(4,t79116),(6,t79117)])
theorem t43202_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,0,8,6,7,5] [] [] t43202 = true := by
  dsimp only [t43202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79114_ok,t79115_ok,t79116_ok,t79117_ok]
  decide +kernel
def t43201 : CertTree := (.conflictDup 3 5 8 10)
theorem t43201_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,0,8,6,7,5] [] [] t43201 = true := by
  decide +kernel
def t43200 : CertTree := (.conflictDup 0 3 9 11)
theorem t43200_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,0,8,6,7,5] [] [] t43200 = true := by
  decide +kernel
def t43199 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43199_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,0,8,6,7,5] [9] [] t43199 = true := by
  decide +kernel
def t43198 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t43198_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,9,6,7,5] [] [] t43198 = true := by
  decide +kernel
def t43197 : CertTree := (.branch false t79110 [(2,t79111),(4,t79112),(7,t79113)])
theorem t43197_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,8,0,6,7,5] [] [] t43197 = true := by
  dsimp only [t43197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79110_ok,t79111_ok,t79112_ok,t79113_ok]
  decide +kernel
def t43196 : CertTree := (.conflictDup 3 5 8 10)
theorem t43196_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,8,0,6,7,5] [] [] t43196 = true := by
  decide +kernel
def t43195 : CertTree := (.conflictDup 0 3 9 11)
theorem t43195_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,8,0,6,7,5] [] [] t43195 = true := by
  decide +kernel
def t43194 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t43194_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,0,6,7,5] [9] [] t43194 = true := by
  decide +kernel
def t43193 : CertTree := (.branch false t79106 [(2,t79107),(4,t79108),(6,t79109)])
theorem t43193_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,9,6,7,5] [] [] t43193 = true := by
  dsimp only [t43193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79106_ok,t79107_ok,t79108_ok,t79109_ok]
  decide +kernel
def t43192 : CertTree := (.branch false t79102 [(2,t79103),(4,t79104),(7,t79105)])
theorem t43192_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,9,0,6,7,5] [] [] t43192 = true := by
  dsimp only [t43192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79102_ok,t79103_ok,t79104_ok,t79105_ok]
  decide +kernel
def t43191 : CertTree := (.conflictDup 3 5 8 10)
theorem t43191_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,0,0,6,7,5] [] [] t43191 = true := by
  decide +kernel
def t43190 : CertTree := (.conflictDup 0 3 9 11)
theorem t43190_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,0,0,6,7,5] [] [] t43190 = true := by
  decide +kernel
def t43189 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43189_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,0,6,7,5] [9] [] t43189 = true := by
  decide +kernel
def t43188 : CertTree := (.dual 9999 [(435,p 0xaa241482c518828c2),(869,p 0x89e31482c418820c2)] [])
theorem t43188_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,9,6,8,5] [] [] t43188 = true := by
  decide +kernel
def t43187 : CertTree := (.branch false t79098 [(2,t79099),(4,t79100),(7,t79101)])
theorem t43187_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,7,0,6,8,5] [] [] t43187 = true := by
  dsimp only [t43187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79098_ok,t79099_ok,t79100_ok,t79101_ok]
  decide +kernel
def t43186 : CertTree := (.conflictDup 3 5 9 11)
theorem t43186_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,7,0,6,8,5] [] [] t43186 = true := by
  decide +kernel
def t43185 : CertTree := (.conflictDup 2 4 9 11)
theorem t43185_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,7,0,6,8,5] [] [] t43185 = true := by
  decide +kernel
def t43184 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t43184_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,0,6,8,5] [9] [] t43184 = true := by
  decide +kernel
def t43183 : CertTree := (.conflictDup 5 7 8 10)
theorem t43183_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,0,6,9,5] [] [] t43183 = true := by
  decide +kernel
def t43182 : CertTree := (.conflictDup 5 7 7 9)
theorem t43182_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,9,6,0,5] [] [] t43182 = true := by
  decide +kernel
def t43181 : CertTree := (.dual 9998 [(833,p 0xb96a4972d07128308414420834618830c2),(3334,p 0x5294)] [])
theorem t43181_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,7,0,6,0,5] [] [] t43181 = true := by
  decide +kernel
def t43180 : CertTree := (.conflictDup 1 4 5 7)
theorem t43180_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,7,0,6,0,5] [] [] t43180 = true := by
  decide +kernel
def t43179 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t43179_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,0,6,0,5] [9] [] t43179 = true := by
  decide +kernel
def t43178 : CertTree := (.branch false t79094 [(2,t79095),(4,t79096),(6,t79097)])
theorem t43178_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,9,6,8,5] [] [] t43178 = true := by
  dsimp only [t43178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79094_ok,t79095_ok,t79096_ok,t79097_ok]
  decide +kernel
def t43177 : CertTree := (.branch false t79090 [(2,t79091),(4,t79092),(7,t79093)])
theorem t43177_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,9,0,6,8,5] [] [] t43177 = true := by
  dsimp only [t43177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79090_ok,t79091_ok,t79092_ok,t79093_ok]
  decide +kernel
def t43176 : CertTree := (.conflictDup 3 5 9 11)
theorem t43176_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,0,0,6,8,5] [] [] t43176 = true := by
  decide +kernel
def t43175 : CertTree := (.conflictDup 2 4 9 11)
theorem t43175_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,0,0,6,8,5] [] [] t43175 = true := by
  decide +kernel
def t43174 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43174_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,0,6,8,5] [9] [] t43174 = true := by
  decide +kernel
def t43173 : CertTree := (.conflictDup 7 9 9 11)
theorem t43173_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,8,6,9,5] [] [] t43173 = true := by
  decide +kernel
def t43172 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43172_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,9,8,6,0,5] [] [] t43172 = true := by
  decide +kernel
def t43171 : CertTree := (.dual 9998 [(833,p 0xb96a48b520b92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t43171_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,0,8,6,0,5] [] [] t43171 = true := by
  decide +kernel
def t43170 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t43170_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,0,8,6,0,5] [] [] t43170 = true := by
  decide +kernel
def t43169 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t43169_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,8,6,0,5] [9] [] t43169 = true := by
  decide +kernel
def t43168 : CertTree := (.conflictDup 5 7 8 10)
theorem t43168_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,0,6,9,5] [] [] t43168 = true := by
  decide +kernel
def t43167 : CertTree := (.conflictDup 5 7 7 9)
theorem t43167_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,9,6,0,5] [] [] t43167 = true := by
  decide +kernel
def t43166 : CertTree := (.dual 9998 [(833,p 0xb96a4972d07128308414420834618830c2),(3334,p 0x5294)] [])
theorem t43166_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,8,0,6,0,5] [] [] t43166 = true := by
  decide +kernel
def t43165 : CertTree := (.conflictDup 1 4 5 7)
theorem t43165_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,8,0,6,0,5] [] [] t43165 = true := by
  decide +kernel
def t43164 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t43164_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,0,6,0,5] [9] [] t43164 = true := by
  decide +kernel
def t43163 : CertTree := (.conflictDup 4 6 8 10)
theorem t43163_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,0,6,9,5] [] [] t43163 = true := by
  decide +kernel
def t43162 : CertTree := (.conflictDup 4 6 7 9)
theorem t43162_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,9,6,0,5] [] [] t43162 = true := by
  decide +kernel
def t43161 : CertTree := (.dual 9998 [(833,p 0xb96a4972d07128308414420834618830c2),(3334,p 0x5294)] [])
theorem t43161_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,9,0,6,0,5] [] [] t43161 = true := by
  decide +kernel
def t43160 : CertTree := (.conflictDup 1 4 4 6)
theorem t43160_ok : checkTreeNode 12 85 10 [1,2,9,4,8,7,0,0,6,0,5] [] [] t43160 = true := by
  decide +kernel
def t43159 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t43159_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,0,6,0,5] [9] [] t43159 = true := by
  decide +kernel
def t43158 : CertTree := (.branch false t79086 [(2,t79087),(5,t79088),(6,t79089)])
theorem t43158_ok : checkTreeNode 12 85 10 [1,2,0,4,7,0,0,9,6,8,5] [] [] t43158 = true := by
  dsimp only [t43158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79086_ok,t79087_ok,t79088_ok,t79089_ok]
  decide +kernel
def t43157 : CertTree := (.branch false t79082 [(2,t79083),(5,t79084),(7,t79085)])
theorem t43157_ok : checkTreeNode 12 85 10 [1,2,0,4,7,0,9,0,6,8,5] [] [] t43157 = true := by
  dsimp only [t43157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79082_ok,t79083_ok,t79084_ok,t79085_ok]
  decide +kernel
def t43156 : CertTree := (.branch false t79078 [(2,t79079),(6,t79080),(7,t79081)])
theorem t43156_ok : checkTreeNode 12 85 10 [1,2,0,4,7,9,0,0,6,8,5] [] [] t43156 = true := by
  dsimp only [t43156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79078_ok,t79079_ok,t79080_ok,t79081_ok]
  decide +kernel
def t43155 : CertTree := (.conflictDup 2 4 9 11)
theorem t43155_ok : checkTreeNode 12 85 10 [1,2,9,4,7,0,0,0,6,8,5] [] [] t43155 = true := by
  decide +kernel
def t43154 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t43154_ok : checkTreeNode 12 85 10 [1,2,0,4,7,0,0,0,6,8,5] [9] [] t43154 = true := by
  decide +kernel
def t43153 : CertTree := (.conflictDup 6 8 8 10)
theorem t43153_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,9,6,8,7,5] [] [] t43153 = true := by
  decide +kernel
def t43152 : CertTree := (.branch false t79074 [(2,t79075),(4,t79076),(6,t79077)])
theorem t43152_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,0,6,8,7,5] [] [] t43152 = true := by
  dsimp only [t43152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79074_ok,t79075_ok,t79076_ok,t79077_ok]
  decide +kernel
def t43151 : CertTree := (.branch false t79070 [(2,t79071),(5,t79072),(6,t79073)])
theorem t43151_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,0,6,8,7,5] [] [] t43151 = true := by
  dsimp only [t43151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79070_ok,t79071_ok,t79072_ok,t79073_ok]
  decide +kernel
def t43150 : CertTree := (.conflictDup 0 3 9 11)
theorem t43150_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,0,6,8,7,5] [] [] t43150 = true := by
  decide +kernel
def t43149 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43149_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,0,6,8,7,5] [9] [] t43149 = true := by
  decide +kernel
def t43148 : CertTree := (.dual 9999 [(435,p 0xaa241482c518828c2),(869,p 0x89e31482c418820c2)] [])
theorem t43148_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,6,9,7,5] [] [] t43148 = true := by
  decide +kernel
def t43147 : CertTree := (.branch false t79066 [(2,t79067),(4,t79068),(8,t79069)])
theorem t43147_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,8,6,0,7,5] [] [] t43147 = true := by
  dsimp only [t43147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79066_ok,t79067_ok,t79068_ok,t79069_ok]
  decide +kernel
def t43146 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t43146_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,8,6,0,7,5] [] [] t43146 = true := by
  decide +kernel
def t43145 : CertTree := (.conflictDup 0 3 9 11)
theorem t43145_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,8,6,0,7,5] [] [] t43145 = true := by
  decide +kernel
def t43144 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43144_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,6,0,7,5] [9] [] t43144 = true := by
  decide +kernel
def t43143 : CertTree := (.branch false t79062 [(2,t79063),(4,t79064),(6,t79065)])
theorem t43143_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,6,9,7,5] [] [] t43143 = true := by
  dsimp only [t43143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79062_ok,t79063_ok,t79064_ok,t79065_ok]
  decide +kernel
def t43142 : CertTree := (.branch false t79058 [(2,t79059),(4,t79060),(8,t79061)])
theorem t43142_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,9,6,0,7,5] [] [] t43142 = true := by
  dsimp only [t43142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79058_ok,t79059_ok,t79060_ok,t79061_ok]
  decide +kernel
def t43141 : CertTree := (.branch false t79054 [(2,t79055),(6,t79056),(8,t79057)])
theorem t43141_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,0,6,0,7,5] [] [] t43141 = true := by
  dsimp only [t43141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79054_ok,t79055_ok,t79056_ok,t79057_ok]
  decide +kernel
def t43140 : CertTree := (.conflictDup 0 3 9 11)
theorem t43140_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,0,6,0,7,5] [] [] t43140 = true := by
  decide +kernel
def t43139 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43139_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,6,0,7,5] [9] [] t43139 = true := by
  decide +kernel
def t43138 : CertTree := (.branch false t79050 [(2,t79051),(4,t79052),(6,t79053)])
theorem t43138_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,6,9,8,5] [] [] t43138 = true := by
  dsimp only [t43138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79050_ok,t79051_ok,t79052_ok,t79053_ok]
  decide +kernel
def t43137 : CertTree := (.branch false t79046 [(2,t79047),(4,t79048),(8,t79049)])
theorem t43137_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,9,6,0,8,5] [] [] t43137 = true := by
  dsimp only [t43137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79046_ok,t79047_ok,t79048_ok,t79049_ok]
  decide +kernel
def t43136 : CertTree := (.conflictDup 3 5 9 11)
theorem t43136_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,0,6,0,8,5] [] [] t43136 = true := by
  decide +kernel
def t43135 : CertTree := (.conflictDup 2 4 9 11)
theorem t43135_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,0,6,0,8,5] [] [] t43135 = true := by
  decide +kernel
def t43134 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43134_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,6,0,8,5] [9] [] t43134 = true := by
  decide +kernel
def t43133 : CertTree := (.conflictDup 7 9 9 11)
theorem t43133_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,6,8,9,5] [] [] t43133 = true := by
  decide +kernel
def t43132 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43132_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,9,6,8,0,5] [] [] t43132 = true := by
  decide +kernel
def t43131 : CertTree := (.dual 9998 [(833,p 0xb96a48b520b92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t43131_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,0,6,8,0,5] [] [] t43131 = true := by
  decide +kernel
def t43130 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t43130_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,0,6,8,0,5] [] [] t43130 = true := by
  decide +kernel
def t43129 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t43129_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,6,8,0,5] [9] [] t43129 = true := by
  decide +kernel
def t21734 : CertTree := (.branch false t43199 [(2,t43200),(4,t43201),(5,t43202),(6,t43203)])
theorem t21734_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,8,6,7,5] [] [] t21734 = true := by
  dsimp only [t21734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43199_ok,t43200_ok,t43201_ok,t43202_ok,t43203_ok]
  decide +kernel
def t21733 : CertTree := (.branch false t43194 [(2,t43195),(4,t43196),(5,t43197),(7,t43198)])
theorem t21733_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,8,0,6,7,5] [] [] t21733 = true := by
  dsimp only [t21733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43194_ok,t43195_ok,t43196_ok,t43197_ok,t43198_ok]
  decide +kernel
def t21732 : CertTree := (.branch false t43189 [(2,t43190),(4,t43191),(6,t43192),(7,t43193)])
theorem t21732_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,0,0,6,7,5] [] [] t21732 = true := by
  dsimp only [t21732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43189_ok,t43190_ok,t43191_ok,t43192_ok,t43193_ok]
  decide +kernel
def t21731 : CertTree := (.conflictDup 3 5 9 11)
theorem t21731_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,0,0,6,7,5] [] [] t21731 = true := by
  decide +kernel
def t21730 : CertTree := (.conflictDup 2 4 9 11)
theorem t21730_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,0,0,6,7,5] [] [] t21730 = true := by
  decide +kernel
def t21729 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t21729_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,0,6,7,5] [8] [] t21729 = true := by
  decide +kernel
def t21728 : CertTree := (.branch false t43184 [(2,t43185),(4,t43186),(5,t43187),(7,t43188)])
theorem t21728_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,0,6,8,5] [] [] t21728 = true := by
  dsimp only [t21728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43184_ok,t43185_ok,t43186_ok,t43187_ok,t43188_ok]
  decide +kernel
def t21727 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e314824418820c2)] [])
theorem t21727_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,8,6,0,5] [] [] t21727 = true := by
  decide +kernel
def t21726 : CertTree := (.branch false t43179 [(2,t43180),(4,t43181),(7,t43182),(9,t43183)])
theorem t21726_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,7,0,6,0,5] [] [] t21726 = true := by
  dsimp only [t21726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43179_ok,t43180_ok,t43181_ok,t43182_ok,t43183_ok]
  decide +kernel
def t21725 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t21725_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,7,0,6,0,5] [] [] t21725 = true := by
  decide +kernel
def t21724 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t21724_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,7,0,6,0,5] [] [] t21724 = true := by
  decide +kernel
def t21723 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t21723_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,0,6,0,5] [8] [] t21723 = true := by
  decide +kernel
def t21722 : CertTree := (.branch false t43174 [(2,t43175),(4,t43176),(6,t43177),(7,t43178)])
theorem t21722_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,0,6,8,5] [] [] t21722 = true := by
  dsimp only [t21722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43174_ok,t43175_ok,t43176_ok,t43177_ok,t43178_ok]
  decide +kernel
def t21721 : CertTree := (.branch false t43169 [(2,t43170),(4,t43171),(6,t43172),(9,t43173)])
theorem t21721_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,8,6,0,5] [] [] t21721 = true := by
  dsimp only [t21721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43169_ok,t43170_ok,t43171_ok,t43172_ok,t43173_ok]
  decide +kernel
def t21720 : CertTree := (.branch false t43164 [(2,t43165),(4,t43166),(7,t43167),(9,t43168)])
theorem t21720_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,8,0,6,0,5] [] [] t21720 = true := by
  dsimp only [t21720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43164_ok,t43165_ok,t43166_ok,t43167_ok,t43168_ok]
  decide +kernel
def t21719 : CertTree := (.branch false t43159 [(2,t43160),(6,t43161),(7,t43162),(9,t43163)])
theorem t21719_ok : checkTreeNode 12 85 9 [1,2,0,4,8,7,0,0,6,0,5] [] [] t21719 = true := by
  dsimp only [t21719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43159_ok,t43160_ok,t43161_ok,t43162_ok,t43163_ok]
  decide +kernel
def t21718 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t21718_ok : checkTreeNode 12 85 9 [1,2,8,4,0,7,0,0,6,0,5] [] [] t21718 = true := by
  decide +kernel
def t21717 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t21717_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,0,6,0,5] [8] [] t21717 = true := by
  decide +kernel
def t21716 : CertTree := (.branch false t43154 [(2,t43155),(5,t43156),(6,t43157),(7,t43158)])
theorem t21716_ok : checkTreeNode 12 85 9 [1,2,0,4,7,0,0,0,6,8,5] [] [] t21716 = true := by
  dsimp only [t21716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43154_ok,t43155_ok,t43156_ok,t43157_ok,t43158_ok]
  decide +kernel
def t21715 : CertTree := (.dual 10 [(1,p 0x172d4916a4154c8314398834518828c2)] [])
theorem t21715_ok : checkTreeNode 12 85 9 [1,2,0,4,7,0,0,8,6,0,5] [] [] t21715 = true := by
  decide +kernel
def t21714 : CertTree := (.dual 4999 [(345,p 0x172d492e5a0e4c8314398834518828c2),(172,p 0x172d492e4a0e44731439882c518828c2),(345,p 0xa528318c)] [])
theorem t21714_ok : checkTreeNode 12 85 9 [1,2,0,4,7,0,8,0,6,0,5] [] [] t21714 = true := by
  decide +kernel
def t21713 : CertTree := (.dual 21 [(1,p 0x172d492eb94730939441c834618830c2),(1,p 0x172d492e990730739439c82c518828c2)] [])
theorem t21713_ok : checkTreeNode 12 85 9 [1,2,0,4,7,8,0,0,6,0,5] [] [] t21713 = true := by
  decide +kernel
def t21712 : CertTree := (.conflictDup 0 3 3 5)
theorem t21712_ok : checkTreeNode 12 85 9 [1,2,8,4,7,0,0,0,6,0,5] [] [] t21712 = true := by
  decide +kernel
def t21711 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t21711_ok : checkTreeNode 12 85 9 [1,2,0,4,7,0,0,0,6,0,5] [8] [] t21711 = true := by
  decide +kernel
def t21710 : CertTree := (.branch false t43149 [(2,t43150),(4,t43151),(5,t43152),(6,t43153)])
theorem t21710_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,6,8,7,5] [] [] t21710 = true := by
  dsimp only [t21710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43149_ok,t43150_ok,t43151_ok,t43152_ok,t43153_ok]
  decide +kernel
def t21709 : CertTree := (.branch false t43144 [(2,t43145),(4,t43146),(5,t43147),(8,t43148)])
theorem t21709_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,8,6,0,7,5] [] [] t21709 = true := by
  dsimp only [t21709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43144_ok,t43145_ok,t43146_ok,t43147_ok,t43148_ok]
  decide +kernel
def t21708 : CertTree := (.branch false t43139 [(2,t43140),(4,t43141),(6,t43142),(8,t43143)])
theorem t21708_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,0,6,0,7,5] [] [] t21708 = true := by
  dsimp only [t21708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43139_ok,t43140_ok,t43141_ok,t43142_ok,t43143_ok]
  decide +kernel
def t21707 : CertTree := (.conflictDup 3 5 9 11)
theorem t21707_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,0,6,0,7,5] [] [] t21707 = true := by
  decide +kernel
def t21706 : CertTree := (.conflictDup 2 4 9 11)
theorem t21706_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,0,6,0,7,5] [] [] t21706 = true := by
  decide +kernel
def t21705 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t21705_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,6,0,7,5] [8] [] t21705 = true := by
  decide +kernel
def t21704 : CertTree := (.branch false t43134 [(2,t43135),(4,t43136),(6,t43137),(8,t43138)])
theorem t21704_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,6,0,8,5] [] [] t21704 = true := by
  dsimp only [t21704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43134_ok,t43135_ok,t43136_ok,t43137_ok,t43138_ok]
  decide +kernel
def t21703 : CertTree := (.branch false t43129 [(2,t43130),(4,t43131),(6,t43132),(9,t43133)])
theorem t21703_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,6,8,0,5] [] [] t21703 = true := by
  dsimp only [t21703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43129_ok,t43130_ok,t43131_ok,t43132_ok,t43133_ok]
  decide +kernel
def t21702 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t21702_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,8,6,0,0,5] [] [] t21702 = true := by
  decide +kernel
def t21701 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t21701_ok : checkTreeNode 12 85 9 [1,2,0,4,8,7,0,6,0,0,5] [] [] t21701 = true := by
  decide +kernel
def t21700 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t21700_ok : checkTreeNode 12 85 9 [1,2,8,4,0,7,0,6,0,0,5] [] [] t21700 = true := by
  decide +kernel
def t21699 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t21699_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,6,0,0,5] [8] [] t21699 = true := by
  decide +kernel
def t10496 : CertTree := (.branch false t21729 [(2,t21730),(4,t21731),(5,t21732),(6,t21733),(7,t21734)])
theorem t10496_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,0,6,7,5] [] [] t10496 = true := by
  dsimp only [t10496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21729_ok,t21730_ok,t21731_ok,t21732_ok,t21733_ok,t21734_ok]
  decide +kernel
def t10495 : CertTree := (.dual 10000 [(333,p 0x2e5a922d482e9a239482c518828c2),(334,p 0x2e5a922d482a99e39482c518828c2),(666,p 0x2e5a922d482689a314824418820c2),(1000,p 0x294a1a294a)] [])
theorem t10495_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,7,6,0,5] [] [] t10495 = true := by
  decide +kernel
def t10494 : CertTree := (.branch false t21723 [(2,t21724),(4,t21725),(5,t21726),(7,t21727),(9,t21728)])
theorem t10494_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,7,0,6,0,5] [] [] t10494 = true := by
  dsimp only [t10494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21723_ok,t21724_ok,t21725_ok,t21726_ok,t21727_ok,t21728_ok]
  decide +kernel
def t10493 : CertTree := (.branch false t21717 [(2,t21718),(4,t21719),(6,t21720),(7,t21721),(9,t21722)])
theorem t10493_ok : checkTreeNode 12 85 8 [1,2,0,4,0,7,0,0,6,0,5] [] [] t10493 = true := by
  dsimp only [t10493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21717_ok,t21718_ok,t21719_ok,t21720_ok,t21721_ok,t21722_ok]
  decide +kernel
def t10492 : CertTree := (.branch false t21711 [(2,t21712),(5,t21713),(6,t21714),(7,t21715),(9,t21716)])
theorem t10492_ok : checkTreeNode 12 85 8 [1,2,0,4,7,0,0,0,6,0,5] [] [] t10492 = true := by
  dsimp only [t10492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21711_ok,t21712_ok,t21713_ok,t21714_ok,t21715_ok,t21716_ok]
  decide +kernel
def t10491 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t10491_ok : checkTreeNode 12 85 8 [1,2,7,4,0,0,0,0,6,0,5] [] [] t10491 = true := by
  decide +kernel
def t10490 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t10490_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,0,6,0,5] [7] [] t10490 = true := by
  decide +kernel
def t10489 : CertTree := (.branch false t21705 [(2,t21706),(4,t21707),(5,t21708),(6,t21709),(8,t21710)])
theorem t10489_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,6,0,7,5] [] [] t10489 = true := by
  dsimp only [t10489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21705_ok,t21706_ok,t21707_ok,t21708_ok,t21709_ok,t21710_ok]
  decide +kernel
def t10488 : CertTree := (.dual 10001 [(667,p 0x2e5a922d482a9a239482c518828c2),(666,p 0x2e5a922d482689a314824418820c2),(667,p 0x294a1a294a)] [])
theorem t10488_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,6,7,0,5] [] [] t10488 = true := by
  decide +kernel
def t10487 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t10487_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,7,6,0,0,5] [] [] t10487 = true := by
  decide +kernel
def t10486 : CertTree := (.branch false t21699 [(2,t21700),(4,t21701),(6,t21702),(8,t21703),(9,t21704)])
theorem t10486_ok : checkTreeNode 12 85 8 [1,2,0,4,0,7,0,6,0,0,5] [] [] t10486 = true := by
  dsimp only [t10486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21699_ok,t21700_ok,t21701_ok,t21702_ok,t21703_ok,t21704_ok]
  decide +kernel
def t10485 : CertTree := (.dual 4999 [(345,p 0x2eb9694174c8314398834518828c2),(172,p 0x2eb96941344731439882c518828c2),(345,p 0x5494a4318c)] [])
theorem t10485_ok : checkTreeNode 12 85 8 [1,2,0,4,7,0,0,6,0,0,5] [] [] t10485 = true := by
  decide +kernel
def t10484 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t10484_ok : checkTreeNode 12 85 8 [1,2,7,4,0,0,0,6,0,0,5] [] [] t10484 = true := by
  decide +kernel
def t10483 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t10483_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,6,0,0,5] [7] [] t10483 = true := by
  decide +kernel
def t4274 : CertTree := (.branch false t10490 [(2,t10491),(4,t10492),(5,t10493),(6,t10494),(7,t10495),(9,t10496)])
theorem t4274_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,0,0,6,0,5] [] [] t4274 = true := by
  dsimp only [t4274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10490_ok,t10491_ok,t10492_ok,t10493_ok,t10494_ok,t10495_ok,t10496_ok]
  decide +kernel
def t4273 : CertTree := (.branch false t10483 [(2,t10484),(4,t10485),(5,t10486),(6,t10487),(8,t10488),(9,t10489)])
theorem t4273_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,0,6,0,0,5] [] [] t4273 = true := by
  dsimp only [t4273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10483_ok,t10484_ok,t10485_ok,t10486_ok,t10487_ok,t10488_ok,t10489_ok]
  decide +kernel
end Pure12L85
