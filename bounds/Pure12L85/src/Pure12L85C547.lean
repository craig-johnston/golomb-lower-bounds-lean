import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210398 : CertTree := (.conflictDup 1 4 7 11)
theorem t210398_ok : checkTreeNode 12 85 17 [1,14,4,9,12,10,7,16,6,2,3] [] [] t210398 = true := by
  decide +kernel
def t210397 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210397_ok : checkTreeNode 12 85 17 [1,14,4,9,12,10,7,0,6,2,3] [16] [] t210397 = true := by
  decide +kernel
def t208835 : CertTree := (.branch false t210397 [(7,t210398)])
theorem t208835_ok : checkTreeNode 12 85 16 [1,14,4,9,12,10,7,0,6,2,3] [] [] t208835 = true := by
  dsimp only [t208835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210397_ok,t210398_ok]
  decide +kernel
def t203543 : CertTree := (.conflictDup 2 5 7 11)
theorem t203543_ok : checkTreeNode 12 85 15 [1,0,4,9,12,10,7,14,6,2,3] [] [] t203543 = true := by
  decide +kernel
def t203542 : CertTree := (.advance 0 2 t208835)
theorem t203542_ok : checkTreeNode 12 85 15 [1,14,4,9,12,10,7,0,6,2,3] [] [] t203542 = true := by
  dsimp only [t203542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208835_ok]
  decide +kernel
def t203541 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t203541_ok : checkTreeNode 12 85 15 [1,0,4,9,12,10,7,0,6,2,3] [14] [] t203541 = true := by
  decide +kernel
def t203540 : CertTree := (.conflictDup 2 5 7 11)
theorem t203540_ok : checkTreeNode 12 85 15 [1,0,4,9,12,7,10,14,6,2,3] [] [] t203540 = true := by
  decide +kernel
def t203539 : CertTree := (.conflictDup 0 3 4 6)
theorem t203539_ok : checkTreeNode 12 85 15 [1,14,4,9,12,7,10,0,6,2,3] [] [] t203539 = true := by
  decide +kernel
def t203538 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t203538_ok : checkTreeNode 12 85 15 [1,0,4,9,12,7,10,0,6,2,3] [14] [] t203538 = true := by
  decide +kernel
def t191041 : CertTree := (.conflictDup 4 6 7 10)
theorem t191041_ok : checkTreeNode 12 85 14 [1,0,4,10,12,9,7,13,6,2,3] [] [] t191041 = true := by
  decide +kernel
def t191040 : CertTree := (.conflictDup 0 4 4 7)
theorem t191040_ok : checkTreeNode 12 85 14 [1,13,4,10,12,9,7,0,6,2,3] [] [] t191040 = true := by
  decide +kernel
def t191039 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191039_ok : checkTreeNode 12 85 14 [1,0,4,10,12,9,7,0,6,2,3] [13] [] t191039 = true := by
  decide +kernel
def t191038 : CertTree := (.conflictDup 3 5 7 10)
theorem t191038_ok : checkTreeNode 12 85 14 [1,0,4,12,9,10,7,13,6,2,3] [] [] t191038 = true := by
  decide +kernel
def t191037 : CertTree := (.conflictDup 1 3 5 7)
theorem t191037_ok : checkTreeNode 12 85 14 [1,13,4,12,9,10,7,0,6,2,3] [] [] t191037 = true := by
  decide +kernel
def t191036 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191036_ok : checkTreeNode 12 85 14 [1,0,4,12,9,10,7,0,6,2,3] [13] [] t191036 = true := by
  decide +kernel
def t191035 : CertTree := (.branch false t203541 [(1,t203542),(7,t203543)])
theorem t191035_ok : checkTreeNode 12 85 14 [1,0,4,9,12,10,7,0,6,2,3] [] [] t191035 = true := by
  dsimp only [t191035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203541_ok,t203542_ok,t203543_ok]
  decide +kernel
def t191034 : CertTree := (.conflictDup 4 6 7 9)
theorem t191034_ok : checkTreeNode 12 85 14 [1,0,4,10,12,7,9,13,6,2,3] [] [] t191034 = true := by
  decide +kernel
def t191033 : CertTree := (.conflictDup 0 4 4 7)
theorem t191033_ok : checkTreeNode 12 85 14 [1,13,4,10,12,7,9,0,6,2,3] [] [] t191033 = true := by
  decide +kernel
def t191032 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191032_ok : checkTreeNode 12 85 14 [1,0,4,10,12,7,9,0,6,2,3] [13] [] t191032 = true := by
  decide +kernel
def t191031 : CertTree := (.branch false t203538 [(1,t203539),(7,t203540)])
theorem t191031_ok : checkTreeNode 12 85 14 [1,0,4,9,12,7,10,0,6,2,3] [] [] t191031 = true := by
  dsimp only [t191031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203538_ok,t203539_ok,t203540_ok]
  decide +kernel
def t166137 : CertTree := (.conflictDup 4 6 6 8)
theorem t166137_ok : checkTreeNode 12 85 13 [1,0,4,0,10,9,7,12,6,2,3] [] [] t166137 = true := by
  decide +kernel
def t166136 : CertTree := (.conflictDup 2 4 5 7)
theorem t166136_ok : checkTreeNode 12 85 13 [1,0,4,12,10,9,7,0,6,2,3] [] [] t166136 = true := by
  decide +kernel
def t166135 : CertTree := (.conflictDup 1 3 5 7)
theorem t166135_ok : checkTreeNode 12 85 13 [1,12,4,0,10,9,7,0,6,2,3] [] [] t166135 = true := by
  decide +kernel
def t166134 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t166134_ok : checkTreeNode 12 85 13 [1,0,4,0,10,9,7,0,6,2,3] [12] [] t166134 = true := by
  decide +kernel
def t166133 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t166133_ok : checkTreeNode 12 85 13 [1,0,4,10,0,9,7,12,6,2,3] [] [] t166133 = true := by
  decide +kernel
def t166132 : CertTree := (.branch false t191039 [(1,t191040),(7,t191041)])
theorem t166132_ok : checkTreeNode 12 85 13 [1,0,4,10,12,9,7,0,6,2,3] [] [] t166132 = true := by
  dsimp only [t166132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191039_ok,t191040_ok,t191041_ok]
  decide +kernel
def t166131 : CertTree := (.conflictDup 1 3 5 7)
theorem t166131_ok : checkTreeNode 12 85 13 [1,12,4,10,0,9,7,0,6,2,3] [] [] t166131 = true := by
  decide +kernel
def t166130 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166130_ok : checkTreeNode 12 85 13 [1,0,4,10,0,9,7,0,6,2,3] [12] [] t166130 = true := by
  decide +kernel
def t166129 : CertTree := (.conflictDup 4 6 6 8)
theorem t166129_ok : checkTreeNode 12 85 13 [1,0,4,0,9,10,7,12,6,2,3] [] [] t166129 = true := by
  decide +kernel
def t166128 : CertTree := (.branch false t191036 [(1,t191037),(7,t191038)])
theorem t166128_ok : checkTreeNode 12 85 13 [1,0,4,12,9,10,7,0,6,2,3] [] [] t166128 = true := by
  dsimp only [t166128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191036_ok,t191037_ok,t191038_ok]
  decide +kernel
def t166127 : CertTree := (.conflictDup 0 3 5 7)
theorem t166127_ok : checkTreeNode 12 85 13 [1,12,4,0,9,10,7,0,6,2,3] [] [] t166127 = true := by
  decide +kernel
def t166126 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t166126_ok : checkTreeNode 12 85 13 [1,0,4,0,9,10,7,0,6,2,3] [12] [] t166126 = true := by
  decide +kernel
def t166125 : CertTree := (.conflictDup 2 5 7 11)
theorem t166125_ok : checkTreeNode 12 85 13 [1,0,4,10,9,0,7,12,6,2,3] [] [] t166125 = true := by
  decide +kernel
def t166124 : CertTree := (.conflictDup 3 5 5 7)
theorem t166124_ok : checkTreeNode 12 85 13 [1,0,4,10,9,12,7,0,6,2,3] [] [] t166124 = true := by
  decide +kernel
def t166123 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t166123_ok : checkTreeNode 12 85 13 [1,12,4,10,9,0,7,0,6,2,3] [] [] t166123 = true := by
  decide +kernel
def t166122 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t166122_ok : checkTreeNode 12 85 13 [1,0,4,10,9,0,7,0,6,2,3] [12] [] t166122 = true := by
  decide +kernel
def t166121 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t166121_ok : checkTreeNode 12 85 13 [1,0,4,9,0,10,7,12,6,2,3] [] [] t166121 = true := by
  decide +kernel
def t166120 : CertTree := (.advance 2 4 t191035)
theorem t166120_ok : checkTreeNode 12 85 13 [1,0,4,9,12,10,7,0,6,2,3] [] [] t166120 = true := by
  dsimp only [t166120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191035_ok]
  decide +kernel
def t166119 : CertTree := (.conflictDup 0 3 5 7)
theorem t166119_ok : checkTreeNode 12 85 13 [1,12,4,9,0,10,7,0,6,2,3] [] [] t166119 = true := by
  decide +kernel
def t166118 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166118_ok : checkTreeNode 12 85 13 [1,0,4,9,0,10,7,0,6,2,3] [12] [] t166118 = true := by
  decide +kernel
def t166117 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t166117_ok : checkTreeNode 12 85 13 [1,0,4,0,10,7,9,12,6,2,3] [] [] t166117 = true := by
  decide +kernel
def t166116 : CertTree := (.conflictDup 2 4 5 7)
theorem t166116_ok : checkTreeNode 12 85 13 [1,0,4,12,10,7,9,0,6,2,3] [] [] t166116 = true := by
  decide +kernel
def t166115 : CertTree := (.conflictDup 1 3 5 7)
theorem t166115_ok : checkTreeNode 12 85 13 [1,12,4,0,10,7,9,0,6,2,3] [] [] t166115 = true := by
  decide +kernel
def t166114 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t166114_ok : checkTreeNode 12 85 13 [1,0,4,0,10,7,9,0,6,2,3] [12] [] t166114 = true := by
  decide +kernel
def t166113 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t166113_ok : checkTreeNode 12 85 13 [1,0,4,10,0,7,9,12,6,2,3] [] [] t166113 = true := by
  decide +kernel
def t166112 : CertTree := (.branch false t191032 [(1,t191033),(7,t191034)])
theorem t166112_ok : checkTreeNode 12 85 13 [1,0,4,10,12,7,9,0,6,2,3] [] [] t166112 = true := by
  dsimp only [t166112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191032_ok,t191033_ok,t191034_ok]
  decide +kernel
def t166111 : CertTree := (.conflictDup 1 3 5 7)
theorem t166111_ok : checkTreeNode 12 85 13 [1,12,4,10,0,7,9,0,6,2,3] [] [] t166111 = true := by
  decide +kernel
def t166110 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166110_ok : checkTreeNode 12 85 13 [1,0,4,10,0,7,9,0,6,2,3] [12] [] t166110 = true := by
  decide +kernel
def t166109 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t166109_ok : checkTreeNode 12 85 13 [1,0,4,0,9,7,10,12,6,2,3] [] [] t166109 = true := by
  decide +kernel
def t166108 : CertTree := (.conflictDup 2 4 4 6)
theorem t166108_ok : checkTreeNode 12 85 13 [1,0,4,12,9,7,10,0,6,2,3] [] [] t166108 = true := by
  decide +kernel
def t166107 : CertTree := (.conflictDup 0 3 5 7)
theorem t166107_ok : checkTreeNode 12 85 13 [1,12,4,0,9,7,10,0,6,2,3] [] [] t166107 = true := by
  decide +kernel
def t166106 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t166106_ok : checkTreeNode 12 85 13 [1,0,4,0,9,7,10,0,6,2,3] [12] [] t166106 = true := by
  decide +kernel
def t166105 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t166105_ok : checkTreeNode 12 85 13 [1,0,4,9,0,7,10,12,6,2,3] [] [] t166105 = true := by
  decide +kernel
def t166104 : CertTree := (.advance 2 4 t191031)
theorem t166104_ok : checkTreeNode 12 85 13 [1,0,4,9,12,7,10,0,6,2,3] [] [] t166104 = true := by
  dsimp only [t166104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191031_ok]
  decide +kernel
def t166103 : CertTree := (.conflictDup 0 3 5 7)
theorem t166103_ok : checkTreeNode 12 85 13 [1,12,4,9,0,7,10,0,6,2,3] [] [] t166103 = true := by
  decide +kernel
def t166102 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166102_ok : checkTreeNode 12 85 13 [1,0,4,9,0,7,10,0,6,2,3] [12] [] t166102 = true := by
  decide +kernel
def t166101 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t166101_ok : checkTreeNode 12 85 13 [1,0,4,0,7,10,9,12,6,2,3] [] [] t166101 = true := by
  decide +kernel
def t166100 : CertTree := (.conflictDup 3 5 5 7)
theorem t166100_ok : checkTreeNode 12 85 13 [1,0,4,12,7,10,9,0,6,2,3] [] [] t166100 = true := by
  decide +kernel
def t166099 : CertTree := (.conflictDup 0 3 4 6)
theorem t166099_ok : checkTreeNode 12 85 13 [1,12,4,0,7,10,9,0,6,2,3] [] [] t166099 = true := by
  decide +kernel
def t166098 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t166098_ok : checkTreeNode 12 85 13 [1,0,4,0,7,10,9,0,6,2,3] [12] [] t166098 = true := by
  decide +kernel
def t130058 : CertTree := (.branch false t166134 [(1,t166135),(3,t166136),(7,t166137)])
theorem t130058_ok : checkTreeNode 12 85 12 [1,0,4,0,10,9,7,0,6,2,3] [] [] t130058 = true := by
  dsimp only [t130058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166134_ok,t166135_ok,t166136_ok,t166137_ok]
  decide +kernel
def t130057 : CertTree := (.branch false t166130 [(1,t166131),(4,t166132),(7,t166133)])
theorem t130057_ok : checkTreeNode 12 85 12 [1,0,4,10,0,9,7,0,6,2,3] [] [] t130057 = true := by
  dsimp only [t130057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166130_ok,t166131_ok,t166132_ok,t166133_ok]
  decide +kernel
def t130056 : CertTree := (.branch false t166126 [(1,t166127),(3,t166128),(7,t166129)])
theorem t130056_ok : checkTreeNode 12 85 12 [1,0,4,0,9,10,7,0,6,2,3] [] [] t130056 = true := by
  dsimp only [t130056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166126_ok,t166127_ok,t166128_ok,t166129_ok]
  decide +kernel
def t130055 : CertTree := (.branch false t166122 [(1,t166123),(5,t166124),(7,t166125)])
theorem t130055_ok : checkTreeNode 12 85 12 [1,0,4,10,9,0,7,0,6,2,3] [] [] t130055 = true := by
  dsimp only [t130055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166122_ok,t166123_ok,t166124_ok,t166125_ok]
  decide +kernel
def t130054 : CertTree := (.branch false t166118 [(1,t166119),(4,t166120),(7,t166121)])
theorem t130054_ok : checkTreeNode 12 85 12 [1,0,4,9,0,10,7,0,6,2,3] [] [] t130054 = true := by
  dsimp only [t130054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166118_ok,t166119_ok,t166120_ok,t166121_ok]
  decide +kernel
def t130053 : CertTree := (.branch false t166114 [(1,t166115),(3,t166116),(7,t166117)])
theorem t130053_ok : checkTreeNode 12 85 12 [1,0,4,0,10,7,9,0,6,2,3] [] [] t130053 = true := by
  dsimp only [t130053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166114_ok,t166115_ok,t166116_ok,t166117_ok]
  decide +kernel
def t130052 : CertTree := (.branch false t166110 [(1,t166111),(4,t166112),(7,t166113)])
theorem t130052_ok : checkTreeNode 12 85 12 [1,0,4,10,0,7,9,0,6,2,3] [] [] t130052 = true := by
  dsimp only [t130052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166110_ok,t166111_ok,t166112_ok,t166113_ok]
  decide +kernel
def t130051 : CertTree := (.branch false t166106 [(1,t166107),(3,t166108),(7,t166109)])
theorem t130051_ok : checkTreeNode 12 85 12 [1,0,4,0,9,7,10,0,6,2,3] [] [] t130051 = true := by
  dsimp only [t130051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166106_ok,t166107_ok,t166108_ok,t166109_ok]
  decide +kernel
def t130050 : CertTree := (.branch false t166102 [(1,t166103),(4,t166104),(7,t166105)])
theorem t130050_ok : checkTreeNode 12 85 12 [1,0,4,9,0,7,10,0,6,2,3] [] [] t130050 = true := by
  dsimp only [t130050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166102_ok,t166103_ok,t166104_ok,t166105_ok]
  decide +kernel
def t130049 : CertTree := (.branch false t166098 [(1,t166099),(3,t166100),(7,t166101)])
theorem t130049_ok : checkTreeNode 12 85 12 [1,0,4,0,7,10,9,0,6,2,3] [] [] t130049 = true := by
  dsimp only [t130049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166098_ok,t166099_ok,t166100_ok,t166101_ok]
  decide +kernel
def t92468 : CertTree := (.conflictDup 5 7 7 9)
theorem t92468_ok : checkTreeNode 12 85 11 [1,0,4,0,0,9,7,10,6,2,3] [] [] t92468 = true := by
  decide +kernel
def t92467 : CertTree := (.advance 8 11 t130058)
theorem t92467_ok : checkTreeNode 12 85 11 [1,0,4,0,10,9,7,0,6,2,3] [] [] t92467 = true := by
  dsimp only [t92467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130058_ok]
  decide +kernel
def t92466 : CertTree := (.advance 8 11 t130057)
theorem t92466_ok : checkTreeNode 12 85 11 [1,0,4,10,0,9,7,0,6,2,3] [] [] t92466 = true := by
  dsimp only [t92466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130057_ok]
  decide +kernel
def t92465 : CertTree := (.conflictDup 0 2 8 11)
theorem t92465_ok : checkTreeNode 12 85 11 [1,10,4,0,0,9,7,0,6,2,3] [] [] t92465 = true := by
  decide +kernel
def t92464 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t92464_ok : checkTreeNode 12 85 11 [1,0,4,0,0,9,7,0,6,2,3] [10] [] t92464 = true := by
  decide +kernel
def t92463 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92463_ok : checkTreeNode 12 85 11 [1,0,4,0,9,0,7,10,6,2,3] [] [] t92463 = true := by
  decide +kernel
def t92462 : CertTree := (.advance 8 11 t130056)
theorem t92462_ok : checkTreeNode 12 85 11 [1,0,4,0,9,10,7,0,6,2,3] [] [] t92462 = true := by
  dsimp only [t92462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130056_ok]
  decide +kernel
def t92461 : CertTree := (.advance 8 11 t130055)
theorem t92461_ok : checkTreeNode 12 85 11 [1,0,4,10,9,0,7,0,6,2,3] [] [] t92461 = true := by
  dsimp only [t92461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130055_ok]
  decide +kernel
def t92460 : CertTree := (.conflictDup 0 2 8 11)
theorem t92460_ok : checkTreeNode 12 85 11 [1,10,4,0,9,0,7,0,6,2,3] [] [] t92460 = true := by
  decide +kernel
def t92459 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t92459_ok : checkTreeNode 12 85 11 [1,0,4,0,9,0,7,0,6,2,3] [10] [] t92459 = true := by
  decide +kernel
def t92458 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t92458_ok : checkTreeNode 12 85 11 [1,0,4,9,0,0,7,10,6,2,3] [] [] t92458 = true := by
  decide +kernel
def t92457 : CertTree := (.advance 8 11 t130054)
theorem t92457_ok : checkTreeNode 12 85 11 [1,0,4,9,0,10,7,0,6,2,3] [] [] t92457 = true := by
  dsimp only [t92457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130054_ok]
  decide +kernel
def t92456 : CertTree := (.dual 8 [(1,p 0x1729071e398a18c4122082),(1,p 0x421018c60a1082),(2,p 0x318c)] [])
theorem t92456_ok : checkTreeNode 12 85 11 [1,0,4,9,10,0,7,0,6,2,3] [] [] t92456 = true := by
  decide +kernel
def t92455 : CertTree := (.conflictDup 0 2 8 11)
theorem t92455_ok : checkTreeNode 12 85 11 [1,10,4,9,0,0,7,0,6,2,3] [] [] t92455 = true := by
  decide +kernel
def t92454 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t92454_ok : checkTreeNode 12 85 11 [1,0,4,9,0,0,7,0,6,2,3] [10] [] t92454 = true := by
  decide +kernel
def t92453 : CertTree := (.conflictDup 5 7 7 9)
theorem t92453_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,9,10,6,2,3] [] [] t92453 = true := by
  decide +kernel
def t92452 : CertTree := (.advance 8 11 t130053)
theorem t92452_ok : checkTreeNode 12 85 11 [1,0,4,0,10,7,9,0,6,2,3] [] [] t92452 = true := by
  dsimp only [t92452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130053_ok]
  decide +kernel
def t92451 : CertTree := (.advance 8 11 t130052)
theorem t92451_ok : checkTreeNode 12 85 11 [1,0,4,10,0,7,9,0,6,2,3] [] [] t92451 = true := by
  dsimp only [t92451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130052_ok]
  decide +kernel
def t92450 : CertTree := (.conflictDup 0 2 8 11)
theorem t92450_ok : checkTreeNode 12 85 11 [1,10,4,0,0,7,9,0,6,2,3] [] [] t92450 = true := by
  decide +kernel
def t92449 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t92449_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,9,0,6,2,3] [10] [] t92449 = true := by
  decide +kernel
def t92448 : CertTree := (.conflictDup 4 6 7 9)
theorem t92448_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,0,10,6,2,3] [] [] t92448 = true := by
  decide +kernel
def t92447 : CertTree := (.advance 8 11 t130051)
theorem t92447_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,10,0,6,2,3] [] [] t92447 = true := by
  dsimp only [t92447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130051_ok]
  decide +kernel
def t92446 : CertTree := (.dual 10002 [(833,p 0xba641cc1ce5122082),(834,p 0xba239cc1ce5122082),(1666,p 0x39ce)] [])
theorem t92446_ok : checkTreeNode 12 85 11 [1,0,4,10,9,7,0,0,6,2,3] [] [] t92446 = true := by
  decide +kernel
def t92445 : CertTree := (.conflictDup 0 2 8 11)
theorem t92445_ok : checkTreeNode 12 85 11 [1,10,4,0,9,7,0,0,6,2,3] [] [] t92445 = true := by
  decide +kernel
def t92444 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t92444_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,0,0,6,2,3] [10] [] t92444 = true := by
  decide +kernel
def t92443 : CertTree := (.dual 4 [(1,p 0x88e730d14a40e1882)] [])
theorem t92443_ok : checkTreeNode 12 85 11 [1,0,4,9,0,7,0,10,6,2,3] [] [] t92443 = true := by
  decide +kernel
def t92442 : CertTree := (.advance 8 11 t130050)
theorem t92442_ok : checkTreeNode 12 85 11 [1,0,4,9,0,7,10,0,6,2,3] [] [] t92442 = true := by
  dsimp only [t92442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130050_ok]
  decide +kernel
def t92441 : CertTree := (.dual 10002 [(833,p 0xba641cc1ce5122082),(834,p 0xba239cc1ce5122082),(1666,p 0x39ce)] [])
theorem t92441_ok : checkTreeNode 12 85 11 [1,0,4,9,10,7,0,0,6,2,3] [] [] t92441 = true := by
  decide +kernel
def t92440 : CertTree := (.conflictDup 0 2 8 11)
theorem t92440_ok : checkTreeNode 12 85 11 [1,10,4,9,0,7,0,0,6,2,3] [] [] t92440 = true := by
  decide +kernel
def t92439 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t92439_ok : checkTreeNode 12 85 11 [1,0,4,9,0,7,0,0,6,2,3] [10] [] t92439 = true := by
  decide +kernel
def t92438 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t92438_ok : checkTreeNode 12 85 11 [1,0,4,0,7,0,9,10,6,2,3] [] [] t92438 = true := by
  decide +kernel
def t92437 : CertTree := (.advance 8 11 t130049)
theorem t92437_ok : checkTreeNode 12 85 11 [1,0,4,0,7,10,9,0,6,2,3] [] [] t92437 = true := by
  dsimp only [t92437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130049_ok]
  decide +kernel
def t92436 : CertTree := (.dual 4 [(1,p 0xa90838f18c50e1882),(1,p 0x318c)] [])
theorem t92436_ok : checkTreeNode 12 85 11 [1,0,4,10,7,0,9,0,6,2,3] [] [] t92436 = true := by
  decide +kernel
def t92435 : CertTree := (.conflictDup 0 2 8 11)
theorem t92435_ok : checkTreeNode 12 85 11 [1,10,4,0,7,0,9,0,6,2,3] [] [] t92435 = true := by
  decide +kernel
def t92434 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t92434_ok : checkTreeNode 12 85 11 [1,0,4,0,7,0,9,0,6,2,3] [10] [] t92434 = true := by
  decide +kernel
def t55982 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t55982_ok : checkTreeNode 12 85 10 [1,0,4,0,0,0,7,9,6,2,3] [] [] t55982 = true := by
  decide +kernel
def t55981 : CertTree := (.branch false t92464 [(1,t92465),(3,t92466),(4,t92467),(7,t92468)])
theorem t55981_ok : checkTreeNode 12 85 10 [1,0,4,0,0,9,7,0,6,2,3] [] [] t55981 = true := by
  dsimp only [t55981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92464_ok,t92465_ok,t92466_ok,t92467_ok,t92468_ok]
  decide +kernel
def t55980 : CertTree := (.branch false t92459 [(1,t92460),(3,t92461),(5,t92462),(7,t92463)])
theorem t55980_ok : checkTreeNode 12 85 10 [1,0,4,0,9,0,7,0,6,2,3] [] [] t55980 = true := by
  dsimp only [t55980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92459_ok,t92460_ok,t92461_ok,t92462_ok,t92463_ok]
  decide +kernel
def t55979 : CertTree := (.branch false t92454 [(1,t92455),(4,t92456),(5,t92457),(7,t92458)])
theorem t55979_ok : checkTreeNode 12 85 10 [1,0,4,9,0,0,7,0,6,2,3] [] [] t55979 = true := by
  dsimp only [t55979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92454_ok,t92455_ok,t92456_ok,t92457_ok,t92458_ok]
  decide +kernel
def t55978 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t55978_ok : checkTreeNode 12 85 10 [1,9,4,0,0,0,7,0,6,2,3] [] [] t55978 = true := by
  decide +kernel
def t55977 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t55977_ok : checkTreeNode 12 85 10 [1,0,4,0,0,0,7,0,6,2,3] [9] [] t55977 = true := by
  decide +kernel
def t55976 : CertTree := (.dual 10000 [(111,p 0x2e59cc44d1883122082),(1111,p 0x2641cc3cd1483122082),(667,p 0x88e730d14840e1882)] [])
theorem t55976_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,0,9,6,2,3] [] [] t55976 = true := by
  decide +kernel
def t55975 : CertTree := (.branch false t92449 [(1,t92450),(3,t92451),(4,t92452),(7,t92453)])
theorem t55975_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,9,0,6,2,3] [] [] t55975 = true := by
  dsimp only [t55975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92449_ok,t92450_ok,t92451_ok,t92452_ok,t92453_ok]
  decide +kernel
def t55974 : CertTree := (.branch false t92444 [(1,t92445),(3,t92446),(6,t92447),(7,t92448)])
theorem t55974_ok : checkTreeNode 12 85 10 [1,0,4,0,9,7,0,0,6,2,3] [] [] t55974 = true := by
  dsimp only [t55974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92444_ok,t92445_ok,t92446_ok,t92447_ok,t92448_ok]
  decide +kernel
def t55973 : CertTree := (.branch false t92439 [(1,t92440),(4,t92441),(6,t92442),(7,t92443)])
theorem t55973_ok : checkTreeNode 12 85 10 [1,0,4,9,0,7,0,0,6,2,3] [] [] t55973 = true := by
  dsimp only [t55973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92439_ok,t92440_ok,t92441_ok,t92442_ok,t92443_ok]
  decide +kernel
def t55972 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t55972_ok : checkTreeNode 12 85 10 [1,9,4,0,0,7,0,0,6,2,3] [] [] t55972 = true := by
  decide +kernel
def t55971 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t55971_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,0,0,6,2,3] [9] [] t55971 = true := by
  decide +kernel
def t55970 : CertTree := (.dual 9998 [(161,p 0x2e88e628d1483122082),(968,p 0x2688e628d1483122082),(161,p 0x2688e628d14830e1882),(645,p 0x89e318a14840e1882)] [])
theorem t55970_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,0,9,6,2,3] [] [] t55970 = true := by
  decide +kernel
def t55969 : CertTree := (.branch false t92434 [(1,t92435),(3,t92436),(5,t92437),(7,t92438)])
theorem t55969_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,9,0,6,2,3] [] [] t55969 = true := by
  dsimp only [t55969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92434_ok,t92435_ok,t92436_ok,t92437_ok,t92438_ok]
  decide +kernel
def t55968 : CertTree := (.dual 8 [(1,p 0x5d11ce60e728b14830e1882),(1,p 0x2a78e730b14830e1882)] [])
theorem t55968_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,0,0,6,2,3] [] [] t55968 = true := by
  decide +kernel
def t55967 : CertTree := (.dual 6 [(1,p 0x5d33c7314318818c3122082)] [])
theorem t55967_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,0,0,6,2,3] [] [] t55967 = true := by
  decide +kernel
def t55966 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t55966_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,0,0,6,2,3] [] [] t55966 = true := by
  decide +kernel
def t55965 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t55965_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,0,0,6,2,3] [9] [] t55965 = true := by
  decide +kernel
def t29959 : CertTree := (.branch false t55977 [(1,t55978),(3,t55979),(4,t55980),(5,t55981),(7,t55982)])
theorem t29959_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,7,0,6,2,3] [] [] t29959 = true := by
  dsimp only [t29959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55977_ok,t55978_ok,t55979_ok,t55980_ok,t55981_ok,t55982_ok]
  decide +kernel
def t29958 : CertTree := (.branch false t55971 [(1,t55972),(3,t55973),(4,t55974),(6,t55975),(7,t55976)])
theorem t29958_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,0,0,6,2,3] [] [] t29958 = true := by
  dsimp only [t29958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55971_ok,t55972_ok,t55973_ok,t55974_ok,t55975_ok,t55976_ok]
  decide +kernel
def t29957 : CertTree := (.branch false t55965 [(1,t55966),(3,t55967),(5,t55968),(6,t55969),(7,t55970)])
theorem t29957_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,0,0,6,2,3] [] [] t29957 = true := by
  dsimp only [t29957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55965_ok,t55966_ok,t55967_ok,t55968_ok,t55969_ok,t55970_ok]
  decide +kernel
def t15205 : CertTree := (.dual 10000 [(234,p 0x5d73cf1883122082),(351,p 0x54f3cd1483122082),(351,p 0x4cf3cd14830e1882),(204,p 0x4cf3cd10830e1882),(410,p 0x3cf34b10830e1882),(146,p 0x3cf34b10830a1082),(29,p 0xf3cd14840a1082),(1140,p 0xf34b10840a1082)] [])
theorem t15205_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,0,7,6,2,3] [] [] t15205 = true := by
  decide +kernel
def t15204 : CertTree := (.advance 8 10 t29959)
theorem t15204_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,7,0,6,2,3] [] [] t15204 = true := by
  dsimp only [t15204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29959_ok]
  decide +kernel
def t15203 : CertTree := (.advance 8 10 t29958)
theorem t15203_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,0,0,6,2,3] [] [] t15203 = true := by
  dsimp only [t15203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29958_ok]
  decide +kernel
def t15202 : CertTree := (.advance 8 10 t29957)
theorem t15202_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,0,0,6,2,3] [] [] t15202 = true := by
  dsimp only [t15202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29957_ok]
  decide +kernel
def t15201 : CertTree := (.conflictDup 2 4 8 11)
theorem t15201_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,0,0,6,2,3] [] [] t15201 = true := by
  decide +kernel
def t15200 : CertTree := (.conflictDup 1 3 8 11)
theorem t15200_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,0,0,6,2,3] [] [] t15200 = true := by
  decide +kernel
def t15199 : CertTree := (.dual 48 [(2,p 0x175d344f1883162882),(1,p 0x174d13cd1483122082),(2,p 0x174513cd1083122082),(3,p 0x4513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t15199_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,0,0,6,2,3] [7] [] t15199 = true := by
  decide +kernel
def t7153 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t7153_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,0,0,2,3] [6] [] t7153 = true := by
  decide +kernel
def t7152 : CertTree := (.branch false t15199 [(1,t15200),(3,t15201),(4,t15202),(5,t15203),(6,t15204),(7,t15205)])
theorem t7152_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,0,6,2,3] [] [] t7152 = true := by
  dsimp only [t7152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15199_ok,t15200_ok,t15201_ok,t15202_ok,t15203_ok,t15204_ok,t15205_ok]
  decide +kernel
end Pure12L85
