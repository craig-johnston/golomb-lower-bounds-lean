import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207406 : CertTree := (.conflictDup 5 8 8 11)
theorem t207406_ok : checkTreeNode 12 85 15 [3,1,11,0,6,10,8,5,14,7,2] [] [] t207406 = true := by
  decide +kernel
def t207405 : CertTree := (.conflictDup 0 4 4 8)
theorem t207405_ok : checkTreeNode 12 85 15 [3,1,11,14,6,10,8,5,0,7,2] [] [] t207405 = true := by
  decide +kernel
def t207404 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207404_ok : checkTreeNode 12 85 15 [3,1,11,0,6,10,8,5,0,7,2] [14] [] t207404 = true := by
  decide +kernel
def t200106 : CertTree := (.branch false t207404 [(3,t207405),(8,t207406)])
theorem t200106_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,8,5,0,7,2] [] [] t200106 = true := by
  dsimp only [t200106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207404_ok,t207405_ok,t207406_ok]
  decide +kernel
def t200105 : CertTree := (.conflictDup 5 8 8 10)
theorem t200105_ok : checkTreeNode 12 85 14 [3,1,0,11,6,9,7,5,13,8,2] [] [] t200105 = true := by
  decide +kernel
def t200104 : CertTree := (.conflictDup 0 3 3 5)
theorem t200104_ok : checkTreeNode 12 85 14 [3,1,13,11,6,9,7,5,0,8,2] [] [] t200104 = true := by
  decide +kernel
def t200103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200103_ok : checkTreeNode 12 85 14 [3,1,0,11,6,9,7,5,0,8,2] [13] [] t200103 = true := by
  decide +kernel
def t200102 : CertTree := (.conflictDup 5 8 8 11)
theorem t200102_ok : checkTreeNode 12 85 14 [3,1,0,9,6,11,7,5,13,8,2] [] [] t200102 = true := by
  decide +kernel
def t200101 : CertTree := (.conflictDup 1 4 5 8)
theorem t200101_ok : checkTreeNode 12 85 14 [3,1,13,9,6,11,7,5,0,8,2] [] [] t200101 = true := by
  decide +kernel
def t200100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200100_ok : checkTreeNode 12 85 14 [3,1,0,9,6,11,7,5,0,8,2] [13] [] t200100 = true := by
  decide +kernel
def t183144 : CertTree := (.conflictDup 4 7 7 10)
theorem t183144_ok : checkTreeNode 12 85 13 [3,1,0,11,6,10,8,5,12,7,2] [] [] t183144 = true := by
  decide +kernel
def t183143 : CertTree := (.conflictDup 1 3 6 8)
theorem t183143_ok : checkTreeNode 12 85 13 [3,1,12,11,6,10,8,5,0,7,2] [] [] t183143 = true := by
  decide +kernel
def t183142 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183142_ok : checkTreeNode 12 85 13 [3,1,0,11,6,10,8,5,0,7,2] [12] [] t183142 = true := by
  decide +kernel
def t183141 : CertTree := (.advance 6 8 t200106)
theorem t183141_ok : checkTreeNode 12 85 13 [3,1,11,0,6,10,8,5,0,7,2] [] [] t183141 = true := by
  dsimp only [t183141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200106_ok]
  decide +kernel
def t183140 : CertTree := (.conflictDup 5 7 8 10)
theorem t183140_ok : checkTreeNode 12 85 13 [3,1,0,10,6,11,8,5,12,7,2] [] [] t183140 = true := by
  decide +kernel
def t183139 : CertTree := (.conflictDup 1 3 6 8)
theorem t183139_ok : checkTreeNode 12 85 13 [3,1,12,10,6,11,8,5,0,7,2] [] [] t183139 = true := by
  decide +kernel
def t183138 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183138_ok : checkTreeNode 12 85 13 [3,1,0,10,6,11,8,5,0,7,2] [12] [] t183138 = true := by
  decide +kernel
def t183137 : CertTree := (.conflictDup 4 7 7 10)
theorem t183137_ok : checkTreeNode 12 85 13 [3,1,0,11,6,8,10,5,12,7,2] [] [] t183137 = true := by
  decide +kernel
def t183136 : CertTree := (.conflictDup 2 4 5 8)
theorem t183136_ok : checkTreeNode 12 85 13 [3,1,12,11,6,8,10,5,0,7,2] [] [] t183136 = true := by
  decide +kernel
def t183135 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183135_ok : checkTreeNode 12 85 13 [3,1,0,11,6,8,10,5,0,7,2] [12] [] t183135 = true := by
  decide +kernel
def t183134 : CertTree := (.conflictDup 3 6 6 9)
theorem t183134_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,11,5,10,7,2] [] [] t183134 = true := by
  decide +kernel
def t183133 : CertTree := (.conflictDup 0 4 7 11)
theorem t183133_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,11,5,10,7,2] [] [] t183133 = true := by
  decide +kernel
def t183132 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183132_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,11,5,10,7,2] [12] [] t183132 = true := by
  decide +kernel
def t183131 : CertTree := (.conflictDup 4 6 8 10)
theorem t183131_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,10,5,11,7,2] [] [] t183131 = true := by
  decide +kernel
def t183130 : CertTree := (.conflictDup 2 4 8 11)
theorem t183130_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,10,5,11,7,2] [] [] t183130 = true := by
  decide +kernel
def t183129 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183129_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,10,5,11,7,2] [12] [] t183129 = true := by
  decide +kernel
def t183128 : CertTree := (.conflictDup 5 7 8 11)
theorem t183128_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,10,5,12,7,2] [] [] t183128 = true := by
  decide +kernel
def t183127 : CertTree := (.conflictDup 2 5 5 8)
theorem t183127_ok : checkTreeNode 12 85 13 [3,1,12,8,6,11,10,5,0,7,2] [] [] t183127 = true := by
  decide +kernel
def t183126 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183126_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,10,5,0,7,2] [12] [] t183126 = true := by
  decide +kernel
def t183125 : CertTree := (.branch false t200103 [(2,t200104),(8,t200105)])
theorem t183125_ok : checkTreeNode 12 85 13 [3,1,0,11,6,9,7,5,0,8,2] [] [] t183125 = true := by
  dsimp only [t183125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200103_ok,t200104_ok,t200105_ok]
  decide +kernel
def t183124 : CertTree := (.branch false t200100 [(2,t200101),(8,t200102)])
theorem t183124_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,7,5,0,8,2] [] [] t183124 = true := by
  dsimp only [t183124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200100_ok,t200101_ok,t200102_ok]
  decide +kernel
def t183123 : CertTree := (.conflictDup 4 7 8 11)
theorem t183123_ok : checkTreeNode 12 85 13 [3,1,0,11,6,7,9,5,12,8,2] [] [] t183123 = true := by
  decide +kernel
def t183122 : CertTree := (.conflictDup 0 3 5 7)
theorem t183122_ok : checkTreeNode 12 85 13 [3,1,12,11,6,7,9,5,0,8,2] [] [] t183122 = true := by
  decide +kernel
def t183121 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183121_ok : checkTreeNode 12 85 13 [3,1,0,11,6,7,9,5,0,8,2] [12] [] t183121 = true := by
  decide +kernel
def t183120 : CertTree := (.conflictDup 5 7 8 10)
theorem t183120_ok : checkTreeNode 12 85 13 [3,1,0,9,6,7,12,5,11,8,2] [] [] t183120 = true := by
  decide +kernel
def t183119 : CertTree := (.conflictDup 2 4 8 11)
theorem t183119_ok : checkTreeNode 12 85 13 [3,1,12,9,6,7,0,5,11,8,2] [] [] t183119 = true := by
  decide +kernel
def t183118 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183118_ok : checkTreeNode 12 85 13 [3,1,0,9,6,7,0,5,11,8,2] [12] [] t183118 = true := by
  decide +kernel
def t183117 : CertTree := (.conflictDup 3 6 8 11)
theorem t183117_ok : checkTreeNode 12 85 13 [3,1,0,9,6,7,11,5,12,8,2] [] [] t183117 = true := by
  decide +kernel
def t183116 : CertTree := (.conflictDup 0 3 6 8)
theorem t183116_ok : checkTreeNode 12 85 13 [3,1,12,9,6,7,11,5,0,8,2] [] [] t183116 = true := by
  decide +kernel
def t183115 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183115_ok : checkTreeNode 12 85 13 [3,1,0,9,6,7,11,5,0,8,2] [12] [] t183115 = true := by
  decide +kernel
def t183114 : CertTree := (.conflictDup 3 6 6 9)
theorem t183114_ok : checkTreeNode 12 85 13 [3,1,0,7,6,12,11,5,9,8,2] [] [] t183114 = true := by
  decide +kernel
def t183113 : CertTree := (.conflictDup 2 4 8 11)
theorem t183113_ok : checkTreeNode 12 85 13 [3,1,12,7,6,0,11,5,9,8,2] [] [] t183113 = true := by
  decide +kernel
def t183112 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183112_ok : checkTreeNode 12 85 13 [3,1,0,7,6,0,11,5,9,8,2] [12] [] t183112 = true := by
  decide +kernel
def t183111 : CertTree := (.conflictDup 5 7 8 10)
theorem t183111_ok : checkTreeNode 12 85 13 [3,1,0,7,6,11,9,5,12,8,2] [] [] t183111 = true := by
  decide +kernel
def t183110 : CertTree := (.conflictDup 2 5 5 8)
theorem t183110_ok : checkTreeNode 12 85 13 [3,1,12,7,6,11,9,5,0,8,2] [] [] t183110 = true := by
  decide +kernel
def t183109 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183109_ok : checkTreeNode 12 85 13 [3,1,0,7,6,11,9,5,0,8,2] [12] [] t183109 = true := by
  decide +kernel
def t183108 : CertTree := (.conflictDup 5 7 8 11)
theorem t183108_ok : checkTreeNode 12 85 13 [3,1,0,7,6,9,12,5,11,8,2] [] [] t183108 = true := by
  decide +kernel
def t183107 : CertTree := (.conflictDup 2 4 8 10)
theorem t183107_ok : checkTreeNode 12 85 13 [3,1,12,7,6,9,0,5,11,8,2] [] [] t183107 = true := by
  decide +kernel
def t183106 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183106_ok : checkTreeNode 12 85 13 [3,1,0,7,6,9,0,5,11,8,2] [12] [] t183106 = true := by
  decide +kernel
def t183105 : CertTree := (.conflictDup 3 6 8 11)
theorem t183105_ok : checkTreeNode 12 85 13 [3,1,0,7,6,9,11,5,12,8,2] [] [] t183105 = true := by
  decide +kernel
def t183104 : CertTree := (.conflictDup 0 3 6 8)
theorem t183104_ok : checkTreeNode 12 85 13 [3,1,12,7,6,9,11,5,0,8,2] [] [] t183104 = true := by
  decide +kernel
def t183103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183103_ok : checkTreeNode 12 85 13 [3,1,0,7,6,9,11,5,0,8,2] [12] [] t183103 = true := by
  decide +kernel
def t153099 : CertTree := (.conflictDup 3 5 6 8)
theorem t153099_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,11,5,8,7,2] [] [] t153099 = true := by
  decide +kernel
def t153098 : CertTree := (.conflictDup 4 6 8 11)
theorem t153098_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,0,5,8,7,2] [] [] t153098 = true := by
  decide +kernel
def t153097 : CertTree := (.conflictDup 0 3 8 10)
theorem t153097_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,0,5,8,7,2] [] [] t153097 = true := by
  decide +kernel
def t153096 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153096_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,0,5,8,7,2] [11] [] t153096 = true := by
  decide +kernel
def t153095 : CertTree := (.conflictDup 5 7 8 11)
theorem t153095_ok : checkTreeNode 12 85 12 [3,1,0,0,6,11,8,5,10,7,2] [] [] t153095 = true := by
  decide +kernel
def t153094 : CertTree := (.conflictDup 3 5 8 10)
theorem t153094_ok : checkTreeNode 12 85 12 [3,1,0,11,6,0,8,5,10,7,2] [] [] t153094 = true := by
  decide +kernel
def t153093 : CertTree := (.conflictDup 0 3 7 9)
theorem t153093_ok : checkTreeNode 12 85 12 [3,1,11,0,6,0,8,5,10,7,2] [] [] t153093 = true := by
  decide +kernel
def t153092 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t153092_ok : checkTreeNode 12 85 12 [3,1,0,0,6,0,8,5,10,7,2] [11] [] t153092 = true := by
  decide +kernel
def t153091 : CertTree := (.conflictDup 5 7 8 10)
theorem t153091_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,8,5,11,7,2] [] [] t153091 = true := by
  decide +kernel
def t153090 : CertTree := (.branch false t183142 [(2,t183143),(8,t183144)])
theorem t153090_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,8,5,0,7,2] [] [] t153090 = true := by
  dsimp only [t153090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183142_ok,t183143_ok,t183144_ok]
  decide +kernel
def t153089 : CertTree := (.advance 1 3 t183141)
theorem t153089_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,8,5,0,7,2] [] [] t153089 = true := by
  dsimp only [t153089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183141_ok]
  decide +kernel
def t153088 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153088_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,8,5,0,7,2] [11] [] t153088 = true := by
  decide +kernel
def t153087 : CertTree := (.conflictDup 3 5 7 9)
theorem t153087_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,8,5,11,7,2] [] [] t153087 = true := by
  decide +kernel
def t153086 : CertTree := (.branch false t183138 [(2,t183139),(8,t183140)])
theorem t153086_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,8,5,0,7,2] [] [] t153086 = true := by
  dsimp only [t153086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183138_ok,t183139_ok,t183140_ok]
  decide +kernel
def t153085 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t153085_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,8,5,0,7,2] [] [] t153085 = true := by
  decide +kernel
def t153084 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153084_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,8,5,0,7,2] [11] [] t153084 = true := by
  decide +kernel
def t153083 : CertTree := (.conflictDup 5 7 8 11)
theorem t153083_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,11,5,10,7,2] [] [] t153083 = true := by
  decide +kernel
def t153082 : CertTree := (.conflictDup 3 5 8 10)
theorem t153082_ok : checkTreeNode 12 85 12 [3,1,0,11,6,8,0,5,10,7,2] [] [] t153082 = true := by
  decide +kernel
def t153081 : CertTree := (.conflictDup 0 3 7 9)
theorem t153081_ok : checkTreeNode 12 85 12 [3,1,11,0,6,8,0,5,10,7,2] [] [] t153081 = true := by
  decide +kernel
def t153080 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t153080_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,0,5,10,7,2] [11] [] t153080 = true := by
  decide +kernel
def t153079 : CertTree := (.conflictDup 5 7 8 10)
theorem t153079_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,10,5,11,7,2] [] [] t153079 = true := by
  decide +kernel
def t153078 : CertTree := (.branch false t183135 [(2,t183136),(8,t183137)])
theorem t153078_ok : checkTreeNode 12 85 12 [3,1,0,11,6,8,10,5,0,7,2] [] [] t153078 = true := by
  dsimp only [t153078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183135_ok,t183136_ok,t183137_ok]
  decide +kernel
def t153077 : CertTree := (.conflictDup 0 3 6 8)
theorem t153077_ok : checkTreeNode 12 85 12 [3,1,11,0,6,8,10,5,0,7,2] [] [] t153077 = true := by
  decide +kernel
def t153076 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153076_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,10,5,0,7,2] [11] [] t153076 = true := by
  decide +kernel
def t153075 : CertTree := (.conflictDup 3 5 7 9)
theorem t153075_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,0,5,11,7,2] [] [] t153075 = true := by
  decide +kernel
def t153074 : CertTree := (.conflictDup 3 5 6 8)
theorem t153074_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,11,5,0,7,2] [] [] t153074 = true := by
  decide +kernel
def t153073 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t153073_ok : checkTreeNode 12 85 12 [3,1,11,10,6,8,0,5,0,7,2] [] [] t153073 = true := by
  decide +kernel
def t153072 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153072_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,0,5,0,7,2] [11] [] t153072 = true := by
  decide +kernel
def t153071 : CertTree := (.branch false t183132 [(2,t183133),(5,t183134)])
theorem t153071_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,11,5,10,7,2] [] [] t153071 = true := by
  dsimp only [t153071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183132_ok,t183133_ok,t183134_ok]
  decide +kernel
def t153070 : CertTree := (.conflictDup 4 6 8 10)
theorem t153070_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,0,5,10,7,2] [] [] t153070 = true := by
  decide +kernel
def t153069 : CertTree := (.conflictDup 2 4 8 11)
theorem t153069_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,0,5,10,7,2] [] [] t153069 = true := by
  decide +kernel
def t153068 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153068_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,0,5,10,7,2] [11] [] t153068 = true := by
  decide +kernel
def t153067 : CertTree := (.branch false t183129 [(2,t183130),(5,t183131)])
theorem t153067_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,10,5,11,7,2] [] [] t153067 = true := by
  dsimp only [t153067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183129_ok,t183130_ok,t183131_ok]
  decide +kernel
def t153066 : CertTree := (.branch false t183126 [(2,t183127),(8,t183128)])
theorem t153066_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,10,5,0,7,2] [] [] t153066 = true := by
  dsimp only [t153066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183126_ok,t183127_ok,t183128_ok]
  decide +kernel
def t153065 : CertTree := (.conflictDup 0 3 6 8)
theorem t153065_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,10,5,0,7,2] [] [] t153065 = true := by
  decide +kernel
def t153064 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153064_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,10,5,0,7,2] [11] [] t153064 = true := by
  decide +kernel
def t153063 : CertTree := (.conflictDup 4 6 7 9)
theorem t153063_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,0,5,11,7,2] [] [] t153063 = true := by
  decide +kernel
def t153062 : CertTree := (.conflictDup 4 6 6 8)
theorem t153062_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,11,5,0,7,2] [] [] t153062 = true := by
  decide +kernel
def t153061 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t153061_ok : checkTreeNode 12 85 12 [3,1,11,8,6,10,0,5,0,7,2] [] [] t153061 = true := by
  decide +kernel
def t153060 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153060_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,0,5,0,7,2] [11] [] t153060 = true := by
  decide +kernel
def t153059 : CertTree := (.conflictDup 5 8 8 11)
theorem t153059_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,7,5,11,8,2] [] [] t153059 = true := by
  decide +kernel
def t153058 : CertTree := (.advance 6 8 t183125)
theorem t153058_ok : checkTreeNode 12 85 12 [3,1,0,11,6,9,7,5,0,8,2] [] [] t153058 = true := by
  dsimp only [t153058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183125_ok]
  decide +kernel
def t153057 : CertTree := (.conflictDup 1 3 6 8)
theorem t153057_ok : checkTreeNode 12 85 12 [3,1,11,0,6,9,7,5,0,8,2] [] [] t153057 = true := by
  decide +kernel
def t153056 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153056_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,7,5,0,8,2] [11] [] t153056 = true := by
  decide +kernel
def t153055 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t153055_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,7,5,11,8,2] [] [] t153055 = true := by
  decide +kernel
def t153054 : CertTree := (.advance 6 8 t183124)
theorem t153054_ok : checkTreeNode 12 85 12 [3,1,0,9,6,11,7,5,0,8,2] [] [] t153054 = true := by
  dsimp only [t153054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183124_ok]
  decide +kernel
def t153053 : CertTree := (.conflictDup 1 3 6 8)
theorem t153053_ok : checkTreeNode 12 85 12 [3,1,11,9,6,0,7,5,0,8,2] [] [] t153053 = true := by
  decide +kernel
def t153052 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153052_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,7,5,0,8,2] [11] [] t153052 = true := by
  decide +kernel
def t153051 : CertTree := (.conflictDup 4 7 7 11)
theorem t153051_ok : checkTreeNode 12 85 12 [3,1,0,0,6,7,11,5,9,8,2] [] [] t153051 = true := by
  decide +kernel
def t153050 : CertTree := (.conflictDup 3 5 8 10)
theorem t153050_ok : checkTreeNode 12 85 12 [3,1,0,11,6,7,0,5,9,8,2] [] [] t153050 = true := by
  decide +kernel
def t153049 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t153049_ok : checkTreeNode 12 85 12 [3,1,11,0,6,7,0,5,9,8,2] [] [] t153049 = true := by
  decide +kernel
def t153048 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t153048_ok : checkTreeNode 12 85 12 [3,1,0,0,6,7,0,5,9,8,2] [11] [] t153048 = true := by
  decide +kernel
def t153047 : CertTree := (.conflictDup 5 8 8 11)
theorem t153047_ok : checkTreeNode 12 85 12 [3,1,0,0,6,7,9,5,11,8,2] [] [] t153047 = true := by
  decide +kernel
def t153046 : CertTree := (.branch false t183121 [(2,t183122),(8,t183123)])
theorem t153046_ok : checkTreeNode 12 85 12 [3,1,0,11,6,7,9,5,0,8,2] [] [] t153046 = true := by
  dsimp only [t153046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183121_ok,t183122_ok,t183123_ok]
  decide +kernel
def t153045 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t153045_ok : checkTreeNode 12 85 12 [3,1,11,0,6,7,9,5,0,8,2] [] [] t153045 = true := by
  decide +kernel
def t153044 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153044_ok : checkTreeNode 12 85 12 [3,1,0,0,6,7,9,5,0,8,2] [11] [] t153044 = true := by
  decide +kernel
def t153043 : CertTree := (.branch false t183118 [(2,t183119),(6,t183120)])
theorem t153043_ok : checkTreeNode 12 85 12 [3,1,0,9,6,7,0,5,11,8,2] [] [] t153043 = true := by
  dsimp only [t153043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183118_ok,t183119_ok,t183120_ok]
  decide +kernel
def t153042 : CertTree := (.branch false t183115 [(2,t183116),(8,t183117)])
theorem t153042_ok : checkTreeNode 12 85 12 [3,1,0,9,6,7,11,5,0,8,2] [] [] t153042 = true := by
  dsimp only [t153042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183115_ok,t183116_ok,t183117_ok]
  decide +kernel
def t153041 : CertTree := (.conflictDup 0 3 3 5)
theorem t153041_ok : checkTreeNode 12 85 12 [3,1,11,9,6,7,0,5,0,8,2] [] [] t153041 = true := by
  decide +kernel
def t153040 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153040_ok : checkTreeNode 12 85 12 [3,1,0,9,6,7,0,5,0,8,2] [11] [] t153040 = true := by
  decide +kernel
def t153039 : CertTree := (.branch false t183112 [(2,t183113),(5,t183114)])
theorem t153039_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,11,5,9,8,2] [] [] t153039 = true := by
  dsimp only [t153039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183112_ok,t183113_ok,t183114_ok]
  decide +kernel
def t153038 : CertTree := (.conflictDup 4 6 8 10)
theorem t153038_ok : checkTreeNode 12 85 12 [3,1,0,7,6,11,0,5,9,8,2] [] [] t153038 = true := by
  decide +kernel
def t153037 : CertTree := (.conflictDup 1 4 8 11)
theorem t153037_ok : checkTreeNode 12 85 12 [3,1,11,7,6,0,0,5,9,8,2] [] [] t153037 = true := by
  decide +kernel
def t153036 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153036_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,0,5,9,8,2] [11] [] t153036 = true := by
  decide +kernel
def t153035 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t153035_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,9,5,11,8,2] [] [] t153035 = true := by
  decide +kernel
def t153034 : CertTree := (.branch false t183109 [(2,t183110),(8,t183111)])
theorem t153034_ok : checkTreeNode 12 85 12 [3,1,0,7,6,11,9,5,0,8,2] [] [] t153034 = true := by
  dsimp only [t153034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183109_ok,t183110_ok,t183111_ok]
  decide +kernel
def t153033 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t153033_ok : checkTreeNode 12 85 12 [3,1,11,7,6,0,9,5,0,8,2] [] [] t153033 = true := by
  decide +kernel
def t153032 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153032_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,9,5,0,8,2] [11] [] t153032 = true := by
  decide +kernel
def t153031 : CertTree := (.branch false t183106 [(2,t183107),(6,t183108)])
theorem t153031_ok : checkTreeNode 12 85 12 [3,1,0,7,6,9,0,5,11,8,2] [] [] t153031 = true := by
  dsimp only [t153031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183106_ok,t183107_ok,t183108_ok]
  decide +kernel
def t153030 : CertTree := (.branch false t183103 [(2,t183104),(8,t183105)])
theorem t153030_ok : checkTreeNode 12 85 12 [3,1,0,7,6,9,11,5,0,8,2] [] [] t153030 = true := by
  dsimp only [t153030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183103_ok,t183104_ok,t183105_ok]
  decide +kernel
def t153029 : CertTree := (.conflictDup 0 3 4 6)
theorem t153029_ok : checkTreeNode 12 85 12 [3,1,11,7,6,9,0,5,0,8,2] [] [] t153029 = true := by
  decide +kernel
def t153028 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153028_ok : checkTreeNode 12 85 12 [3,1,0,7,6,9,0,5,0,8,2] [11] [] t153028 = true := by
  decide +kernel
def t113421 : CertTree := (.conflictDup 6 8 8 10)
theorem t113421_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,10,5,8,7,2] [] [] t113421 = true := by
  decide +kernel
def t113420 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t113420_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,0,5,8,7,2] [] [] t113420 = true := by
  decide +kernel
def t113419 : CertTree := (.branch false t153096 [(2,t153097),(5,t153098),(6,t153099)])
theorem t113419_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,0,5,8,7,2] [] [] t113419 = true := by
  dsimp only [t113419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153096_ok,t153097_ok,t153098_ok,t153099_ok]
  decide +kernel
def t113418 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t113418_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,0,5,8,7,2] [] [] t113418 = true := by
  decide +kernel
def t113417 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t113417_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,0,5,8,7,2] [10] [] t113417 = true := by
  decide +kernel
def t113416 : CertTree := (.branch false t153092 [(2,t153093),(3,t153094),(5,t153095)])
theorem t113416_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,5,10,7,2] [] [] t113416 = true := by
  dsimp only [t113416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153092_ok,t153093_ok,t153094_ok,t153095_ok]
  decide +kernel
def t113415 : CertTree := (.branch false t153088 [(2,t153089),(3,t153090),(8,t153091)])
theorem t113415_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,8,5,0,7,2] [] [] t113415 = true := by
  dsimp only [t113415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153088_ok,t153089_ok,t153090_ok,t153091_ok]
  decide +kernel
def t113414 : CertTree := (.branch false t153084 [(2,t153085),(5,t153086),(8,t153087)])
theorem t113414_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,8,5,0,7,2] [] [] t113414 = true := by
  dsimp only [t113414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153084_ok,t153085_ok,t153086_ok,t153087_ok]
  decide +kernel
def t113413 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t113413_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,8,5,0,7,2] [] [] t113413 = true := by
  decide +kernel
def t113412 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113412_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,5,0,7,2] [10] [] t113412 = true := by
  decide +kernel
def t113411 : CertTree := (.branch false t153080 [(2,t153081),(3,t153082),(6,t153083)])
theorem t113411_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,0,5,10,7,2] [] [] t113411 = true := by
  dsimp only [t113411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153080_ok,t153081_ok,t153082_ok,t153083_ok]
  decide +kernel
def t113410 : CertTree := (.branch false t153076 [(2,t153077),(3,t153078),(8,t153079)])
theorem t113410_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,10,5,0,7,2] [] [] t113410 = true := by
  dsimp only [t113410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153076_ok,t153077_ok,t153078_ok,t153079_ok]
  decide +kernel
def t113409 : CertTree := (.branch false t153072 [(2,t153073),(6,t153074),(8,t153075)])
theorem t113409_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,0,5,0,7,2] [] [] t113409 = true := by
  dsimp only [t113409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153072_ok,t153073_ok,t153074_ok,t153075_ok]
  decide +kernel
def t113408 : CertTree := (.conflictDup 0 3 4 6)
theorem t113408_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,0,5,0,7,2] [] [] t113408 = true := by
  decide +kernel
def t113407 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113407_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,0,5,0,7,2] [10] [] t113407 = true := by
  decide +kernel
def t113406 : CertTree := (.branch false t153068 [(2,t153069),(5,t153070),(6,t153071)])
theorem t113406_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,0,5,10,7,2] [] [] t113406 = true := by
  dsimp only [t113406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153068_ok,t153069_ok,t153070_ok,t153071_ok]
  decide +kernel
def t113405 : CertTree := (.branch false t153064 [(2,t153065),(5,t153066),(8,t153067)])
theorem t113405_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,10,5,0,7,2] [] [] t113405 = true := by
  dsimp only [t113405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153064_ok,t153065_ok,t153066_ok,t153067_ok]
  decide +kernel
def t113404 : CertTree := (.branch false t153060 [(2,t153061),(6,t153062),(8,t153063)])
theorem t113404_ok : checkTreeNode 12 85 11 [3,1,0,8,6,10,0,5,0,7,2] [] [] t113404 = true := by
  dsimp only [t113404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153060_ok,t153061_ok,t153062_ok,t153063_ok]
  decide +kernel
def t113403 : CertTree := (.conflictDup 0 3 3 5)
theorem t113403_ok : checkTreeNode 12 85 11 [3,1,10,8,6,0,0,5,0,7,2] [] [] t113403 = true := by
  decide +kernel
def t113402 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113402_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,0,5,0,7,2] [10] [] t113402 = true := by
  decide +kernel
def t113401 : CertTree := (.conflictDup 5 7 8 11)
theorem t113401_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,10,5,7,9,2] [] [] t113401 = true := by
  decide +kernel
def t113400 : CertTree := (.conflictDup 3 5 8 10)
theorem t113400_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,0,5,7,9,2] [] [] t113400 = true := by
  decide +kernel
def t113399 : CertTree := (.conflictDup 1 3 9 11)
theorem t113399_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,0,5,7,9,2] [] [] t113399 = true := by
  decide +kernel
def t113398 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113398_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,0,5,7,9,2] [10] [] t113398 = true := by
  decide +kernel
def t113397 : CertTree := (.conflictDup 7 9 9 11)
theorem t113397_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,5,7,10,2] [] [] t113397 = true := by
  decide +kernel
def t113396 : CertTree := (.conflictDup 3 5 6 8)
theorem t113396_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,10,5,7,0,2] [] [] t113396 = true := by
  decide +kernel
def t113395 : CertTree := (.conflictDup 0 3 4 6)
theorem t113395_ok : checkTreeNode 12 85 11 [3,1,10,9,6,8,0,5,7,0,2] [] [] t113395 = true := by
  decide +kernel
def t113394 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113394_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,5,7,0,2] [10] [] t113394 = true := by
  decide +kernel
def t113393 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t113393_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,10,5,7,9,2] [] [] t113393 = true := by
  decide +kernel
def t113392 : CertTree := (.conflictDup 4 6 8 10)
theorem t113392_ok : checkTreeNode 12 85 11 [3,1,0,8,6,10,0,5,7,9,2] [] [] t113392 = true := by
  decide +kernel
def t113391 : CertTree := (.conflictDup 1 3 9 11)
theorem t113391_ok : checkTreeNode 12 85 11 [3,1,10,8,6,0,0,5,7,9,2] [] [] t113391 = true := by
  decide +kernel
def t113390 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113390_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,0,5,7,9,2] [10] [] t113390 = true := by
  decide +kernel
def t113389 : CertTree := (.conflictDup 7 9 9 11)
theorem t113389_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,5,7,10,2] [] [] t113389 = true := by
  decide +kernel
def t113388 : CertTree := (.conflictDup 4 6 6 8)
theorem t113388_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,10,5,7,0,2] [] [] t113388 = true := by
  decide +kernel
def t113387 : CertTree := (.conflictDup 0 3 3 5)
theorem t113387_ok : checkTreeNode 12 85 11 [3,1,10,8,6,9,0,5,7,0,2] [] [] t113387 = true := by
  decide +kernel
def t113386 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113386_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,5,7,0,2] [10] [] t113386 = true := by
  decide +kernel
def t113385 : CertTree := (.branch false t153056 [(2,t153057),(3,t153058),(8,t153059)])
theorem t113385_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,7,5,0,8,2] [] [] t113385 = true := by
  dsimp only [t113385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153056_ok,t153057_ok,t153058_ok,t153059_ok]
  decide +kernel
def t113384 : CertTree := (.branch false t153052 [(2,t153053),(5,t153054),(8,t153055)])
theorem t113384_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,7,5,0,8,2] [] [] t113384 = true := by
  dsimp only [t113384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153052_ok,t153053_ok,t153054_ok,t153055_ok]
  decide +kernel
def t113383 : CertTree := (.conflictDup 4 7 8 11)
theorem t113383_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,7,5,10,9,2] [] [] t113383 = true := by
  decide +kernel
def t113382 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t113382_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,7,5,0,9,2] [] [] t113382 = true := by
  decide +kernel
def t113381 : CertTree := (.conflictDup 1 3 9 11)
theorem t113381_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,7,5,0,9,2] [] [] t113381 = true := by
  decide +kernel
def t113380 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t113380_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,7,5,0,9,2] [10] [] t113380 = true := by
  decide +kernel
def t113379 : CertTree := (.branch false t153048 [(2,t153049),(3,t153050),(6,t153051)])
theorem t113379_ok : checkTreeNode 12 85 11 [3,1,0,0,6,7,0,5,9,8,2] [] [] t113379 = true := by
  dsimp only [t113379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153048_ok,t153049_ok,t153050_ok,t153051_ok]
  decide +kernel
def t113378 : CertTree := (.branch false t153044 [(2,t153045),(3,t153046),(8,t153047)])
theorem t113378_ok : checkTreeNode 12 85 11 [3,1,0,0,6,7,9,5,0,8,2] [] [] t113378 = true := by
  dsimp only [t113378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153044_ok,t153045_ok,t153046_ok,t153047_ok]
  decide +kernel
def t113377 : CertTree := (.branch false t153040 [(2,t153041),(6,t153042),(8,t153043)])
theorem t113377_ok : checkTreeNode 12 85 11 [3,1,0,9,6,7,0,5,0,8,2] [] [] t113377 = true := by
  dsimp only [t113377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153040_ok,t153041_ok,t153042_ok,t153043_ok]
  decide +kernel
def t113376 : CertTree := (.conflictDup 3 6 8 11)
theorem t113376_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,0,5,10,9,2] [] [] t113376 = true := by
  decide +kernel
def t113375 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t113375_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,10,5,0,9,2] [] [] t113375 = true := by
  decide +kernel
def t113374 : CertTree := (.conflictDup 1 3 9 11)
theorem t113374_ok : checkTreeNode 12 85 11 [3,1,10,8,6,7,0,5,0,9,2] [] [] t113374 = true := by
  decide +kernel
def t113373 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t113373_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,0,5,0,9,2] [10] [] t113373 = true := by
  decide +kernel
def t113372 : CertTree := (.branch false t153036 [(2,t153037),(5,t153038),(6,t153039)])
theorem t113372_ok : checkTreeNode 12 85 11 [3,1,0,7,6,0,0,5,9,8,2] [] [] t113372 = true := by
  dsimp only [t113372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153036_ok,t153037_ok,t153038_ok,t153039_ok]
  decide +kernel
def t113371 : CertTree := (.branch false t153032 [(2,t153033),(5,t153034),(8,t153035)])
theorem t113371_ok : checkTreeNode 12 85 11 [3,1,0,7,6,0,9,5,0,8,2] [] [] t113371 = true := by
  dsimp only [t113371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153032_ok,t153033_ok,t153034_ok,t153035_ok]
  decide +kernel
def t113370 : CertTree := (.branch false t153028 [(2,t153029),(6,t153030),(8,t153031)])
theorem t113370_ok : checkTreeNode 12 85 11 [3,1,0,7,6,9,0,5,0,8,2] [] [] t113370 = true := by
  dsimp only [t113370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153028_ok,t153029_ok,t153030_ok,t153031_ok]
  decide +kernel
def t113369 : CertTree := (.conflictDup 3 6 8 11)
theorem t113369_ok : checkTreeNode 12 85 11 [3,1,0,7,6,8,0,5,10,9,2] [] [] t113369 = true := by
  decide +kernel
def t113368 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t113368_ok : checkTreeNode 12 85 11 [3,1,0,7,6,8,10,5,0,9,2] [] [] t113368 = true := by
  decide +kernel
def t113367 : CertTree := (.conflictDup 1 3 9 11)
theorem t113367_ok : checkTreeNode 12 85 11 [3,1,10,7,6,8,0,5,0,9,2] [] [] t113367 = true := by
  decide +kernel
def t113366 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t113366_ok : checkTreeNode 12 85 11 [3,1,0,7,6,8,0,5,0,9,2] [10] [] t113366 = true := by
  decide +kernel
def t74620 : CertTree := (.branch false t113417 [(2,t113418),(3,t113419),(5,t113420),(6,t113421)])
theorem t74620_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,0,5,8,7,2] [] [] t74620 = true := by
  dsimp only [t74620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113417_ok,t113418_ok,t113419_ok,t113420_ok,t113421_ok]
  decide +kernel
def t74619 : CertTree := (.branch false t113412 [(2,t113413),(3,t113414),(5,t113415),(8,t113416)])
theorem t74619_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,8,5,0,7,2] [] [] t74619 = true := by
  dsimp only [t74619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113412_ok,t113413_ok,t113414_ok,t113415_ok,t113416_ok]
  decide +kernel
def t74618 : CertTree := (.branch false t113407 [(2,t113408),(3,t113409),(6,t113410),(8,t113411)])
theorem t74618_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,5,0,7,2] [] [] t74618 = true := by
  dsimp only [t74618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113407_ok,t113408_ok,t113409_ok,t113410_ok,t113411_ok]
  decide +kernel
def t74617 : CertTree := (.branch false t113402 [(2,t113403),(5,t113404),(6,t113405),(8,t113406)])
theorem t74617_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,5,0,7,2] [] [] t74617 = true := by
  dsimp only [t74617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113402_ok,t113403_ok,t113404_ok,t113405_ok,t113406_ok]
  decide +kernel
def t74616 : CertTree := (.dual 8 [(1,p 0x990628d2c518820c2)] [])
theorem t74616_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,9,5,7,8,2] [] [] t74616 = true := by
  decide +kernel
def t74615 : CertTree := (.conflictDup 4 6 8 10)
theorem t74615_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,0,5,7,8,2] [] [] t74615 = true := by
  decide +kernel
def t74614 : CertTree := (.conflictDup 3 5 8 10)
theorem t74614_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,0,5,7,8,2] [] [] t74614 = true := by
  decide +kernel
def t74613 : CertTree := (.conflictDup 1 3 9 11)
theorem t74613_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,0,5,7,8,2] [] [] t74613 = true := by
  decide +kernel
def t74612 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t74612_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,0,5,7,8,2] [9] [] t74612 = true := by
  decide +kernel
def t74611 : CertTree := (.branch false t113398 [(2,t113399),(3,t113400),(6,t113401)])
theorem t74611_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,5,7,9,2] [] [] t74611 = true := by
  dsimp only [t74611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113398_ok,t113399_ok,t113400_ok,t113401_ok]
  decide +kernel
def t74610 : CertTree := (.conflictDup 4 6 6 8)
theorem t74610_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,9,5,7,0,2] [] [] t74610 = true := by
  decide +kernel
def t74609 : CertTree := (.branch false t113394 [(2,t113395),(6,t113396),(9,t113397)])
theorem t74609_ok : checkTreeNode 12 85 10 [3,1,0,9,6,8,0,5,7,0,2] [] [] t74609 = true := by
  dsimp only [t74609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113394_ok,t113395_ok,t113396_ok,t113397_ok]
  decide +kernel
def t74608 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t74608_ok : checkTreeNode 12 85 10 [3,1,9,0,6,8,0,5,7,0,2] [] [] t74608 = true := by
  decide +kernel
def t74607 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t74607_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,5,7,0,2] [9] [] t74607 = true := by
  decide +kernel
def t74606 : CertTree := (.branch false t113390 [(2,t113391),(5,t113392),(6,t113393)])
theorem t74606_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,5,7,9,2] [] [] t74606 = true := by
  dsimp only [t74606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113390_ok,t113391_ok,t113392_ok,t113393_ok]
  decide +kernel
def t74605 : CertTree := (.conflictDup 3 5 6 8)
theorem t74605_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,9,5,7,0,2] [] [] t74605 = true := by
  decide +kernel
def t74604 : CertTree := (.branch false t113386 [(2,t113387),(6,t113388),(9,t113389)])
theorem t74604_ok : checkTreeNode 12 85 10 [3,1,0,8,6,9,0,5,7,0,2] [] [] t74604 = true := by
  dsimp only [t74604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113386_ok,t113387_ok,t113388_ok,t113389_ok]
  decide +kernel
def t74603 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t74603_ok : checkTreeNode 12 85 10 [3,1,9,8,6,0,0,5,7,0,2] [] [] t74603 = true := by
  decide +kernel
def t74602 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t74602_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,5,7,0,2] [9] [] t74602 = true := by
  decide +kernel
def t74601 : CertTree := (.dual 8 [(1,p 0x990628d2c518820c2)] [])
theorem t74601_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,7,5,9,8,2] [] [] t74601 = true := by
  decide +kernel
def t74600 : CertTree := (.advance 9 11 t113385)
theorem t74600_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,7,5,0,8,2] [] [] t74600 = true := by
  dsimp only [t74600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113385_ok]
  decide +kernel
def t74599 : CertTree := (.advance 9 11 t113384)
theorem t74599_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,7,5,0,8,2] [] [] t74599 = true := by
  dsimp only [t74599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113384_ok]
  decide +kernel
def t74598 : CertTree := (.conflictDup 1 3 9 11)
theorem t74598_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,7,5,0,8,2] [] [] t74598 = true := by
  decide +kernel
def t74597 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74597_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,7,5,0,8,2] [9] [] t74597 = true := by
  decide +kernel
def t74596 : CertTree := (.branch false t113380 [(2,t113381),(3,t113382),(8,t113383)])
theorem t74596_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,7,5,0,9,2] [] [] t74596 = true := by
  dsimp only [t74596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113380_ok,t113381_ok,t113382_ok,t113383_ok]
  decide +kernel
def t74595 : CertTree := (.conflictDup 4 6 7 9)
theorem t74595_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,7,5,9,0,2] [] [] t74595 = true := by
  decide +kernel
def t74594 : CertTree := (.conflictDup 3 5 5 7)
theorem t74594_ok : checkTreeNode 12 85 10 [3,1,0,9,6,8,7,5,0,0,2] [] [] t74594 = true := by
  decide +kernel
def t74593 : CertTree := (.dual 10000 [(625,p 0x5d72d2812938949868c41862082902),(938,p 0x174c94a02108),(2187,p 0x5c94a42108)] [])
theorem t74593_ok : checkTreeNode 12 85 10 [3,1,9,0,6,8,7,5,0,0,2] [] [] t74593 = true := by
  decide +kernel
def t74592 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t74592_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,7,5,0,0,2] [9] [] t74592 = true := by
  decide +kernel
def t74591 : CertTree := (.advance 9 11 t113379)
theorem t74591_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,0,5,9,8,2] [] [] t74591 = true := by
  dsimp only [t74591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113379_ok]
  decide +kernel
def t74590 : CertTree := (.advance 9 11 t113378)
theorem t74590_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,9,5,0,8,2] [] [] t74590 = true := by
  dsimp only [t74590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113378_ok]
  decide +kernel
def t74589 : CertTree := (.advance 9 11 t113377)
theorem t74589_ok : checkTreeNode 12 85 10 [3,1,0,9,6,7,0,5,0,8,2] [] [] t74589 = true := by
  dsimp only [t74589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113377_ok]
  decide +kernel
def t74588 : CertTree := (.conflictDup 1 3 9 11)
theorem t74588_ok : checkTreeNode 12 85 10 [3,1,9,0,6,7,0,5,0,8,2] [] [] t74588 = true := by
  decide +kernel
def t74587 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t74587_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,0,5,0,8,2] [9] [] t74587 = true := by
  decide +kernel
def t74586 : CertTree := (.branch false t113373 [(2,t113374),(6,t113375),(8,t113376)])
theorem t74586_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,0,5,0,9,2] [] [] t74586 = true := by
  dsimp only [t74586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113373_ok,t113374_ok,t113375_ok,t113376_ok]
  decide +kernel
def t74585 : CertTree := (.conflictDup 3 5 7 9)
theorem t74585_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,0,5,9,0,2] [] [] t74585 = true := by
  decide +kernel
def t74584 : CertTree := (.conflictDup 3 5 6 8)
theorem t74584_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,9,5,0,0,2] [] [] t74584 = true := by
  decide +kernel
def t74583 : CertTree := (.conflictDup 0 3 4 6)
theorem t74583_ok : checkTreeNode 12 85 10 [3,1,9,8,6,7,0,5,0,0,2] [] [] t74583 = true := by
  decide +kernel
def t74582 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t74582_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,0,5,0,0,2] [9] [] t74582 = true := by
  decide +kernel
def t74581 : CertTree := (.advance 9 11 t113372)
theorem t74581_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,0,5,9,8,2] [] [] t74581 = true := by
  dsimp only [t74581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113372_ok]
  decide +kernel
def t74580 : CertTree := (.advance 9 11 t113371)
theorem t74580_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,9,5,0,8,2] [] [] t74580 = true := by
  dsimp only [t74580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113371_ok]
  decide +kernel
def t74579 : CertTree := (.advance 9 11 t113370)
theorem t74579_ok : checkTreeNode 12 85 10 [3,1,0,7,6,9,0,5,0,8,2] [] [] t74579 = true := by
  dsimp only [t74579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113370_ok]
  decide +kernel
def t74578 : CertTree := (.conflictDup 1 3 9 11)
theorem t74578_ok : checkTreeNode 12 85 10 [3,1,9,7,6,0,0,5,0,8,2] [] [] t74578 = true := by
  decide +kernel
def t74577 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t74577_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,0,5,0,8,2] [9] [] t74577 = true := by
  decide +kernel
def t74576 : CertTree := (.branch false t113366 [(2,t113367),(6,t113368),(8,t113369)])
theorem t74576_ok : checkTreeNode 12 85 10 [3,1,0,7,6,8,0,5,0,9,2] [] [] t74576 = true := by
  dsimp only [t74576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113366_ok,t113367_ok,t113368_ok,t113369_ok]
  decide +kernel
def t74575 : CertTree := (.conflictDup 4 6 7 9)
theorem t74575_ok : checkTreeNode 12 85 10 [3,1,0,7,6,8,0,5,9,0,2] [] [] t74575 = true := by
  decide +kernel
def t74574 : CertTree := (.conflictDup 4 6 6 8)
theorem t74574_ok : checkTreeNode 12 85 10 [3,1,0,7,6,8,9,5,0,0,2] [] [] t74574 = true := by
  decide +kernel
def t74573 : CertTree := (.conflictDup 0 3 3 5)
theorem t74573_ok : checkTreeNode 12 85 10 [3,1,9,7,6,8,0,5,0,0,2] [] [] t74573 = true := by
  decide +kernel
def t74572 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t74572_ok : checkTreeNode 12 85 10 [3,1,0,7,6,8,0,5,0,0,2] [9] [] t74572 = true := by
  decide +kernel
def t40161 : CertTree := (.advance 9 11 t74620)
theorem t40161_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,5,8,7,2] [] [] t40161 = true := by
  dsimp only [t40161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74620_ok]
  decide +kernel
def t40160 : CertTree := (.advance 9 11 t74619)
theorem t40160_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,8,5,0,7,2] [] [] t40160 = true := by
  dsimp only [t40160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74619_ok]
  decide +kernel
def t40159 : CertTree := (.advance 9 11 t74618)
theorem t40159_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,0,5,0,7,2] [] [] t40159 = true := by
  dsimp only [t40159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74618_ok]
  decide +kernel
def t40158 : CertTree := (.advance 9 11 t74617)
theorem t40158_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,0,5,0,7,2] [] [] t40158 = true := by
  dsimp only [t40158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74617_ok]
  decide +kernel
def t40157 : CertTree := (.conflictDup 1 3 9 11)
theorem t40157_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,0,5,0,7,2] [] [] t40157 = true := by
  decide +kernel
def t40156 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40156_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,5,0,7,2] [8] [] t40156 = true := by
  decide +kernel
def t40155 : CertTree := (.branch false t74612 [(2,t74613),(3,t74614),(5,t74615),(6,t74616)])
theorem t40155_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,5,7,8,2] [] [] t40155 = true := by
  dsimp only [t40155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74612_ok,t74613_ok,t74614_ok,t74615_ok,t74616_ok]
  decide +kernel
def t40154 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40154_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,8,5,7,0,2] [] [] t40154 = true := by
  decide +kernel
def t40153 : CertTree := (.branch false t74607 [(2,t74608),(3,t74609),(6,t74610),(9,t74611)])
theorem t40153_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,0,5,7,0,2] [] [] t40153 = true := by
  dsimp only [t40153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74607_ok,t74608_ok,t74609_ok,t74610_ok,t74611_ok]
  decide +kernel
def t40152 : CertTree := (.branch false t74602 [(2,t74603),(5,t74604),(6,t74605),(9,t74606)])
theorem t40152_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,0,5,7,0,2] [] [] t40152 = true := by
  dsimp only [t40152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74602_ok,t74603_ok,t74604_ok,t74605_ok,t74606_ok]
  decide +kernel
def t40151 : CertTree := (.conflictDup 0 3 7 9)
theorem t40151_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,0,5,7,0,2] [] [] t40151 = true := by
  decide +kernel
def t40150 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t40150_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,5,7,0,2] [8] [] t40150 = true := by
  decide +kernel
def t40149 : CertTree := (.branch false t74597 [(2,t74598),(3,t74599),(5,t74600),(8,t74601)])
theorem t40149_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,7,5,0,8,2] [] [] t40149 = true := by
  dsimp only [t40149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74597_ok,t74598_ok,t74599_ok,t74600_ok,t74601_ok]
  decide +kernel
def t40148 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40148_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,7,5,8,0,2] [] [] t40148 = true := by
  decide +kernel
def t40147 : CertTree := (.branch false t74592 [(2,t74593),(3,t74594),(8,t74595),(9,t74596)])
theorem t40147_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,7,5,0,0,2] [] [] t40147 = true := by
  dsimp only [t40147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74592_ok,t74593_ok,t74594_ok,t74595_ok,t74596_ok]
  decide +kernel
def t40146 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40146_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,7,5,0,0,2] [] [] t40146 = true := by
  decide +kernel
def t40145 : CertTree := (.conflictDup 0 3 6 8)
theorem t40145_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,7,5,0,0,2] [] [] t40145 = true := by
  decide +kernel
def t40144 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40144_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,7,5,0,0,2] [8] [] t40144 = true := by
  decide +kernel
def t40143 : CertTree := (.branch false t74587 [(2,t74588),(3,t74589),(6,t74590),(8,t74591)])
theorem t40143_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,0,5,0,8,2] [] [] t40143 = true := by
  dsimp only [t40143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74587_ok,t74588_ok,t74589_ok,t74590_ok,t74591_ok]
  decide +kernel
def t40142 : CertTree := (.conflictDup 4 6 7 9)
theorem t40142_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,0,5,8,0,2] [] [] t40142 = true := by
  decide +kernel
def t40141 : CertTree := (.conflictDup 4 6 6 8)
theorem t40141_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,8,5,0,0,2] [] [] t40141 = true := by
  decide +kernel
def t40140 : CertTree := (.branch false t74582 [(2,t74583),(6,t74584),(8,t74585),(9,t74586)])
theorem t40140_ok : checkTreeNode 12 85 9 [3,1,0,8,6,7,0,5,0,0,2] [] [] t40140 = true := by
  dsimp only [t40140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74582_ok,t74583_ok,t74584_ok,t74585_ok,t74586_ok]
  decide +kernel
def t40139 : CertTree := (.dual 16 [(1,p 0x175cb4a0992730839468c41862082902),(3,p 0x2e992940839c2108),(2,p 0xb92948739c2108)] [])
theorem t40139_ok : checkTreeNode 12 85 9 [3,1,8,0,6,7,0,5,0,0,2] [] [] t40139 = true := by
  decide +kernel
def t40138 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40138_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,0,5,0,0,2] [8] [] t40138 = true := by
  decide +kernel
def t40137 : CertTree := (.branch false t74577 [(2,t74578),(5,t74579),(6,t74580),(8,t74581)])
theorem t40137_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,0,5,0,8,2] [] [] t40137 = true := by
  dsimp only [t40137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74577_ok,t74578_ok,t74579_ok,t74580_ok,t74581_ok]
  decide +kernel
def t40136 : CertTree := (.conflictDup 3 5 7 9)
theorem t40136_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,0,5,8,0,2] [] [] t40136 = true := by
  decide +kernel
def t40135 : CertTree := (.conflictDup 3 5 6 8)
theorem t40135_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,8,5,0,0,2] [] [] t40135 = true := by
  decide +kernel
def t40134 : CertTree := (.branch false t74572 [(2,t74573),(6,t74574),(8,t74575),(9,t74576)])
theorem t40134_ok : checkTreeNode 12 85 9 [3,1,0,7,6,8,0,5,0,0,2] [] [] t40134 = true := by
  dsimp only [t40134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74572_ok,t74573_ok,t74574_ok,t74575_ok,t74576_ok]
  decide +kernel
def t40133 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t40133_ok : checkTreeNode 12 85 9 [3,1,8,7,6,0,0,5,0,0,2] [] [] t40133 = true := by
  decide +kernel
def t40132 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t40132_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,0,5,0,0,2] [8] [] t40132 = true := by
  decide +kernel
def t19790 : CertTree := (.branch false t40156 [(2,t40157),(3,t40158),(5,t40159),(6,t40160),(8,t40161)])
theorem t19790_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,0,5,0,7,2] [] [] t19790 = true := by
  dsimp only [t19790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40156_ok,t40157_ok,t40158_ok,t40159_ok,t40160_ok,t40161_ok]
  decide +kernel
def t19789 : CertTree := (.branch false t40150 [(2,t40151),(3,t40152),(5,t40153),(6,t40154),(9,t40155)])
theorem t19789_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,0,5,7,0,2] [] [] t19789 = true := by
  dsimp only [t19789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40150_ok,t40151_ok,t40152_ok,t40153_ok,t40154_ok,t40155_ok]
  decide +kernel
def t19788 : CertTree := (.branch false t40144 [(2,t40145),(3,t40146),(5,t40147),(8,t40148),(9,t40149)])
theorem t19788_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,7,5,0,0,2] [] [] t19788 = true := by
  dsimp only [t19788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40144_ok,t40145_ok,t40146_ok,t40147_ok,t40148_ok,t40149_ok]
  decide +kernel
def t19787 : CertTree := (.branch false t40138 [(2,t40139),(3,t40140),(6,t40141),(8,t40142),(9,t40143)])
theorem t19787_ok : checkTreeNode 12 85 8 [3,1,0,0,6,7,0,5,0,0,2] [] [] t19787 = true := by
  dsimp only [t19787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40138_ok,t40139_ok,t40140_ok,t40141_ok,t40142_ok,t40143_ok]
  decide +kernel
def t19786 : CertTree := (.branch false t40132 [(2,t40133),(5,t40134),(6,t40135),(8,t40136),(9,t40137)])
theorem t19786_ok : checkTreeNode 12 85 8 [3,1,0,7,6,0,0,5,0,0,2] [] [] t19786 = true := by
  dsimp only [t19786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40132_ok,t40133_ok,t40134_ok,t40135_ok,t40136_ok,t40137_ok]
  decide +kernel
def t19785 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t19785_ok : checkTreeNode 12 85 8 [3,1,7,0,6,0,0,5,0,0,2] [] [] t19785 = true := by
  decide +kernel
def t19784 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t19784_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,0,5,0,0,2] [7] [] t19784 = true := by
  decide +kernel
def t9084 : CertTree := (.branch false t19784 [(2,t19785),(3,t19786),(5,t19787),(6,t19788),(8,t19789),(9,t19790)])
theorem t9084_ok : checkTreeNode 12 85 7 [3,1,0,0,6,0,0,5,0,0,2] [] [] t9084 = true := by
  dsimp only [t9084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19784_ok,t19785_ok,t19786_ok,t19787_ok,t19788_ok,t19789_ok,t19790_ok]
  decide +kernel
end Pure12L85
