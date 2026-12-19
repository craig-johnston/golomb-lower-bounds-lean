import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210754 : CertTree := (.conflictDup 0 4 7 11)
theorem t210754_ok : checkTreeNode 12 85 17 [1,14,4,8,13,10,7,16,6,3,2] [] [] t210754 = true := by
  decide +kernel
def t210753 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210753_ok : checkTreeNode 12 85 17 [1,14,4,8,13,10,7,0,6,3,2] [16] [] t210753 = true := by
  decide +kernel
def t210752 : CertTree := (.conflictDup 0 4 7 11)
theorem t210752_ok : checkTreeNode 12 85 17 [1,14,4,8,13,7,10,16,6,3,2] [] [] t210752 = true := by
  decide +kernel
def t210751 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210751_ok : checkTreeNode 12 85 17 [1,14,4,8,13,7,10,0,6,3,2] [16] [] t210751 = true := by
  decide +kernel
def t209819 : CertTree := (.branch false t210753 [(7,t210754)])
theorem t209819_ok : checkTreeNode 12 85 16 [1,14,4,8,13,10,7,0,6,3,2] [] [] t209819 = true := by
  dsimp only [t209819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210753_ok,t210754_ok]
  decide +kernel
def t209818 : CertTree := (.branch false t210751 [(7,t210752)])
theorem t209818_ok : checkTreeNode 12 85 16 [1,14,4,8,13,7,10,0,6,3,2] [] [] t209818 = true := by
  dsimp only [t209818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210751_ok,t210752_ok]
  decide +kernel
def t206491 : CertTree := (.conflictDup 2 5 7 11)
theorem t206491_ok : checkTreeNode 12 85 15 [1,0,4,8,13,10,7,14,6,3,2] [] [] t206491 = true := by
  decide +kernel
def t206490 : CertTree := (.advance 0 2 t209819)
theorem t206490_ok : checkTreeNode 12 85 15 [1,14,4,8,13,10,7,0,6,3,2] [] [] t206490 = true := by
  dsimp only [t206490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209819_ok]
  decide +kernel
def t206489 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206489_ok : checkTreeNode 12 85 15 [1,0,4,8,13,10,7,0,6,3,2] [14] [] t206489 = true := by
  decide +kernel
def t206488 : CertTree := (.conflictDup 4 6 7 10)
theorem t206488_ok : checkTreeNode 12 85 15 [1,0,4,8,10,13,7,14,6,3,2] [] [] t206488 = true := by
  decide +kernel
def t206487 : CertTree := (.conflictDup 1 3 3 5)
theorem t206487_ok : checkTreeNode 12 85 15 [1,14,4,8,10,13,7,0,6,3,2] [] [] t206487 = true := by
  decide +kernel
def t206486 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206486_ok : checkTreeNode 12 85 15 [1,0,4,8,10,13,7,0,6,3,2] [14] [] t206486 = true := by
  decide +kernel
def t206485 : CertTree := (.conflictDup 2 5 7 11)
theorem t206485_ok : checkTreeNode 12 85 15 [1,0,4,8,13,7,10,14,6,3,2] [] [] t206485 = true := by
  decide +kernel
def t206484 : CertTree := (.advance 0 2 t209818)
theorem t206484_ok : checkTreeNode 12 85 15 [1,14,4,8,13,7,10,0,6,3,2] [] [] t206484 = true := by
  dsimp only [t206484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209818_ok]
  decide +kernel
def t206483 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206483_ok : checkTreeNode 12 85 15 [1,0,4,8,13,7,10,0,6,3,2] [14] [] t206483 = true := by
  decide +kernel
def t197072 : CertTree := (.conflictDup 3 5 7 10)
theorem t197072_ok : checkTreeNode 12 85 14 [1,0,4,12,10,8,7,13,6,3,2] [] [] t197072 = true := by
  decide +kernel
def t197071 : CertTree := (.conflictDup 0 3 4 6)
theorem t197071_ok : checkTreeNode 12 85 14 [1,13,4,12,10,8,7,0,6,3,2] [] [] t197071 = true := by
  decide +kernel
def t197070 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197070_ok : checkTreeNode 12 85 14 [1,0,4,12,10,8,7,0,6,3,2] [13] [] t197070 = true := by
  decide +kernel
def t197069 : CertTree := (.conflictDup 3 5 7 10)
theorem t197069_ok : checkTreeNode 12 85 14 [1,0,4,10,12,8,7,13,6,3,2] [] [] t197069 = true := by
  decide +kernel
def t197068 : CertTree := (.conflictDup 1 4 4 7)
theorem t197068_ok : checkTreeNode 12 85 14 [1,13,4,10,12,8,7,0,6,3,2] [] [] t197068 = true := by
  decide +kernel
def t197067 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197067_ok : checkTreeNode 12 85 14 [1,0,4,10,12,8,7,0,6,3,2] [13] [] t197067 = true := by
  decide +kernel
def t197066 : CertTree := (.conflictDup 2 5 7 11)
theorem t197066_ok : checkTreeNode 12 85 14 [1,0,4,12,8,10,7,13,6,3,2] [] [] t197066 = true := by
  decide +kernel
def t197065 : CertTree := (.conflictDup 1 3 5 7)
theorem t197065_ok : checkTreeNode 12 85 14 [1,13,4,12,8,10,7,0,6,3,2] [] [] t197065 = true := by
  decide +kernel
def t197064 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197064_ok : checkTreeNode 12 85 14 [1,0,4,12,8,10,7,0,6,3,2] [13] [] t197064 = true := by
  decide +kernel
def t197063 : CertTree := (.conflictDup 2 5 7 10)
theorem t197063_ok : checkTreeNode 12 85 14 [1,0,4,10,8,12,7,13,6,3,2] [] [] t197063 = true := by
  decide +kernel
def t197062 : CertTree := (.conflictDup 1 4 4 7)
theorem t197062_ok : checkTreeNode 12 85 14 [1,13,4,10,8,12,7,0,6,3,2] [] [] t197062 = true := by
  decide +kernel
def t197061 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197061_ok : checkTreeNode 12 85 14 [1,0,4,10,8,12,7,0,6,3,2] [13] [] t197061 = true := by
  decide +kernel
def t197060 : CertTree := (.dual 5001 [(682,p 0x1e314818a3122082),(227,p 0x14a50e1882)] [])
theorem t197060_ok : checkTreeNode 12 85 14 [1,0,4,8,0,10,7,13,6,3,2] [] [] t197060 = true := by
  decide +kernel
def t197059 : CertTree := (.branch false t206489 [(1,t206490),(7,t206491)])
theorem t197059_ok : checkTreeNode 12 85 14 [1,0,4,8,13,10,7,0,6,3,2] [] [] t197059 = true := by
  dsimp only [t197059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206489_ok,t206490_ok,t206491_ok]
  decide +kernel
def t197058 : CertTree := (.conflictDup 1 3 5 7)
theorem t197058_ok : checkTreeNode 12 85 14 [1,13,4,8,0,10,7,0,6,3,2] [] [] t197058 = true := by
  decide +kernel
def t197057 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t197057_ok : checkTreeNode 12 85 14 [1,0,4,8,0,10,7,0,6,3,2] [13] [] t197057 = true := by
  decide +kernel
def t197056 : CertTree := (.conflictDup 2 5 7 10)
theorem t197056_ok : checkTreeNode 12 85 14 [1,0,4,8,10,0,7,13,6,3,2] [] [] t197056 = true := by
  decide +kernel
def t197055 : CertTree := (.branch false t206486 [(1,t206487),(7,t206488)])
theorem t197055_ok : checkTreeNode 12 85 14 [1,0,4,8,10,13,7,0,6,3,2] [] [] t197055 = true := by
  dsimp only [t197055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206486_ok,t206487_ok,t206488_ok]
  decide +kernel
def t197054 : CertTree := (.conflictDup 0 3 3 5)
theorem t197054_ok : checkTreeNode 12 85 14 [1,13,4,8,10,0,7,0,6,3,2] [] [] t197054 = true := by
  decide +kernel
def t197053 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t197053_ok : checkTreeNode 12 85 14 [1,0,4,8,10,0,7,0,6,3,2] [13] [] t197053 = true := by
  decide +kernel
def t197052 : CertTree := (.conflictDup 3 5 7 10)
theorem t197052_ok : checkTreeNode 12 85 14 [1,0,4,12,10,7,8,13,6,3,2] [] [] t197052 = true := by
  decide +kernel
def t197051 : CertTree := (.conflictDup 1 3 4 6)
theorem t197051_ok : checkTreeNode 12 85 14 [1,13,4,12,10,7,8,0,6,3,2] [] [] t197051 = true := by
  decide +kernel
def t197050 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197050_ok : checkTreeNode 12 85 14 [1,0,4,12,10,7,8,0,6,3,2] [13] [] t197050 = true := by
  decide +kernel
def t197049 : CertTree := (.conflictDup 3 5 7 10)
theorem t197049_ok : checkTreeNode 12 85 14 [1,0,4,10,12,7,8,13,6,3,2] [] [] t197049 = true := by
  decide +kernel
def t197048 : CertTree := (.conflictDup 1 4 4 7)
theorem t197048_ok : checkTreeNode 12 85 14 [1,13,4,10,12,7,8,0,6,3,2] [] [] t197048 = true := by
  decide +kernel
def t197047 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197047_ok : checkTreeNode 12 85 14 [1,0,4,10,12,7,8,0,6,3,2] [13] [] t197047 = true := by
  decide +kernel
def t197046 : CertTree := (.conflictDup 2 5 7 11)
theorem t197046_ok : checkTreeNode 12 85 14 [1,0,4,12,8,7,10,13,6,3,2] [] [] t197046 = true := by
  decide +kernel
def t197045 : CertTree := (.conflictDup 1 3 5 7)
theorem t197045_ok : checkTreeNode 12 85 14 [1,13,4,12,8,7,10,0,6,3,2] [] [] t197045 = true := by
  decide +kernel
def t197044 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197044_ok : checkTreeNode 12 85 14 [1,0,4,12,8,7,10,0,6,3,2] [13] [] t197044 = true := by
  decide +kernel
def t197043 : CertTree := (.dual 5001 [(682,p 0x1e314818a3122082),(227,p 0x14a50e1882)] [])
theorem t197043_ok : checkTreeNode 12 85 14 [1,0,4,8,0,7,10,13,6,3,2] [] [] t197043 = true := by
  decide +kernel
def t197042 : CertTree := (.branch false t206483 [(1,t206484),(7,t206485)])
theorem t197042_ok : checkTreeNode 12 85 14 [1,0,4,8,13,7,10,0,6,3,2] [] [] t197042 = true := by
  dsimp only [t197042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206483_ok,t206484_ok,t206485_ok]
  decide +kernel
def t197041 : CertTree := (.conflictDup 1 3 5 7)
theorem t197041_ok : checkTreeNode 12 85 14 [1,13,4,8,0,7,10,0,6,3,2] [] [] t197041 = true := by
  decide +kernel
def t197040 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t197040_ok : checkTreeNode 12 85 14 [1,0,4,8,0,7,10,0,6,3,2] [13] [] t197040 = true := by
  decide +kernel
def t197039 : CertTree := (.conflictDup 3 5 7 9)
theorem t197039_ok : checkTreeNode 12 85 14 [1,0,4,12,7,10,8,13,6,3,2] [] [] t197039 = true := by
  decide +kernel
def t197038 : CertTree := (.conflictDup 0 3 5 7)
theorem t197038_ok : checkTreeNode 12 85 14 [1,13,4,12,7,10,8,0,6,3,2] [] [] t197038 = true := by
  decide +kernel
def t197037 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197037_ok : checkTreeNode 12 85 14 [1,0,4,12,7,10,8,0,6,3,2] [13] [] t197037 = true := by
  decide +kernel
def t197036 : CertTree := (.conflictDup 4 6 7 9)
theorem t197036_ok : checkTreeNode 12 85 14 [1,0,4,10,7,12,8,13,6,3,2] [] [] t197036 = true := by
  decide +kernel
def t197035 : CertTree := (.conflictDup 1 4 4 7)
theorem t197035_ok : checkTreeNode 12 85 14 [1,13,4,10,7,12,8,0,6,3,2] [] [] t197035 = true := by
  decide +kernel
def t197034 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197034_ok : checkTreeNode 12 85 14 [1,0,4,10,7,12,8,0,6,3,2] [13] [] t197034 = true := by
  decide +kernel
def t197033 : CertTree := (.conflictDup 3 5 7 9)
theorem t197033_ok : checkTreeNode 12 85 14 [1,0,4,12,7,8,10,13,6,3,2] [] [] t197033 = true := by
  decide +kernel
def t197032 : CertTree := (.conflictDup 0 3 5 7)
theorem t197032_ok : checkTreeNode 12 85 14 [1,13,4,12,7,8,10,0,6,3,2] [] [] t197032 = true := by
  decide +kernel
def t197031 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197031_ok : checkTreeNode 12 85 14 [1,0,4,12,7,8,10,0,6,3,2] [13] [] t197031 = true := by
  decide +kernel
def t177110 : CertTree := (.conflictDup 4 6 7 9)
theorem t177110_ok : checkTreeNode 12 85 13 [1,0,4,0,10,8,7,12,6,3,2] [] [] t177110 = true := by
  decide +kernel
def t177109 : CertTree := (.branch false t197070 [(1,t197071),(7,t197072)])
theorem t177109_ok : checkTreeNode 12 85 13 [1,0,4,12,10,8,7,0,6,3,2] [] [] t177109 = true := by
  dsimp only [t177109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197070_ok,t197071_ok,t197072_ok]
  decide +kernel
def t177108 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t177108_ok : checkTreeNode 12 85 13 [1,12,4,0,10,8,7,0,6,3,2] [] [] t177108 = true := by
  decide +kernel
def t177107 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t177107_ok : checkTreeNode 12 85 13 [1,0,4,0,10,8,7,0,6,3,2] [12] [] t177107 = true := by
  decide +kernel
def t177106 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177106_ok : checkTreeNode 12 85 13 [1,0,4,10,0,8,7,12,6,3,2] [] [] t177106 = true := by
  decide +kernel
def t177105 : CertTree := (.branch false t197067 [(1,t197068),(7,t197069)])
theorem t177105_ok : checkTreeNode 12 85 13 [1,0,4,10,12,8,7,0,6,3,2] [] [] t177105 = true := by
  dsimp only [t177105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197067_ok,t197068_ok,t197069_ok]
  decide +kernel
def t177104 : CertTree := (.dual 4 [(1,p 0x25081a2948),(1,p 0x9420294a)] [])
theorem t177104_ok : checkTreeNode 12 85 13 [1,12,4,10,0,8,7,0,6,3,2] [] [] t177104 = true := by
  decide +kernel
def t177103 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t177103_ok : checkTreeNode 12 85 13 [1,0,4,10,0,8,7,0,6,3,2] [12] [] t177103 = true := by
  decide +kernel
def t177102 : CertTree := (.conflictDup 4 6 7 9)
theorem t177102_ok : checkTreeNode 12 85 13 [1,0,4,0,8,10,7,12,6,3,2] [] [] t177102 = true := by
  decide +kernel
def t177101 : CertTree := (.branch false t197064 [(1,t197065),(7,t197066)])
theorem t177101_ok : checkTreeNode 12 85 13 [1,0,4,12,8,10,7,0,6,3,2] [] [] t177101 = true := by
  dsimp only [t177101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197064_ok,t197065_ok,t197066_ok]
  decide +kernel
def t177100 : CertTree := (.conflictDup 0 3 5 7)
theorem t177100_ok : checkTreeNode 12 85 13 [1,12,4,0,8,10,7,0,6,3,2] [] [] t177100 = true := by
  decide +kernel
def t177099 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t177099_ok : checkTreeNode 12 85 13 [1,0,4,0,8,10,7,0,6,3,2] [12] [] t177099 = true := by
  decide +kernel
def t177098 : CertTree := (.conflictDup 3 5 7 9)
theorem t177098_ok : checkTreeNode 12 85 13 [1,0,4,10,8,0,7,12,6,3,2] [] [] t177098 = true := by
  decide +kernel
def t177097 : CertTree := (.branch false t197061 [(1,t197062),(7,t197063)])
theorem t177097_ok : checkTreeNode 12 85 13 [1,0,4,10,8,12,7,0,6,3,2] [] [] t177097 = true := by
  dsimp only [t177097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197061_ok,t197062_ok,t197063_ok]
  decide +kernel
def t177096 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t177096_ok : checkTreeNode 12 85 13 [1,12,4,10,8,0,7,0,6,3,2] [] [] t177096 = true := by
  decide +kernel
def t177095 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t177095_ok : checkTreeNode 12 85 13 [1,0,4,10,8,0,7,0,6,3,2] [12] [] t177095 = true := by
  decide +kernel
def t177094 : CertTree := (.branch false t197057 [(1,t197058),(4,t197059),(7,t197060)])
theorem t177094_ok : checkTreeNode 12 85 13 [1,0,4,8,0,10,7,0,6,3,2] [] [] t177094 = true := by
  dsimp only [t177094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197057_ok,t197058_ok,t197059_ok,t197060_ok]
  decide +kernel
def t177093 : CertTree := (.branch false t197053 [(1,t197054),(5,t197055),(7,t197056)])
theorem t177093_ok : checkTreeNode 12 85 13 [1,0,4,8,10,0,7,0,6,3,2] [] [] t177093 = true := by
  dsimp only [t177093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197053_ok,t197054_ok,t197055_ok,t197056_ok]
  decide +kernel
def t177092 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t177092_ok : checkTreeNode 12 85 13 [1,0,4,0,10,7,8,12,6,3,2] [] [] t177092 = true := by
  decide +kernel
def t177091 : CertTree := (.branch false t197050 [(1,t197051),(7,t197052)])
theorem t177091_ok : checkTreeNode 12 85 13 [1,0,4,12,10,7,8,0,6,3,2] [] [] t177091 = true := by
  dsimp only [t177091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197050_ok,t197051_ok,t197052_ok]
  decide +kernel
def t177090 : CertTree := (.conflictDup 0 3 4 6)
theorem t177090_ok : checkTreeNode 12 85 13 [1,12,4,0,10,7,8,0,6,3,2] [] [] t177090 = true := by
  decide +kernel
def t177089 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t177089_ok : checkTreeNode 12 85 13 [1,0,4,0,10,7,8,0,6,3,2] [12] [] t177089 = true := by
  decide +kernel
def t177088 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177088_ok : checkTreeNode 12 85 13 [1,0,4,10,0,7,8,12,6,3,2] [] [] t177088 = true := by
  decide +kernel
def t177087 : CertTree := (.branch false t197047 [(1,t197048),(7,t197049)])
theorem t177087_ok : checkTreeNode 12 85 13 [1,0,4,10,12,7,8,0,6,3,2] [] [] t177087 = true := by
  dsimp only [t177087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197047_ok,t197048_ok,t197049_ok]
  decide +kernel
def t177086 : CertTree := (.dual 4 [(1,p 0x25081a2948),(1,p 0x9420294a)] [])
theorem t177086_ok : checkTreeNode 12 85 13 [1,12,4,10,0,7,8,0,6,3,2] [] [] t177086 = true := by
  decide +kernel
def t177085 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t177085_ok : checkTreeNode 12 85 13 [1,0,4,10,0,7,8,0,6,3,2] [12] [] t177085 = true := by
  decide +kernel
def t177084 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t177084_ok : checkTreeNode 12 85 13 [1,0,4,0,8,7,10,12,6,3,2] [] [] t177084 = true := by
  decide +kernel
def t177083 : CertTree := (.branch false t197044 [(1,t197045),(7,t197046)])
theorem t177083_ok : checkTreeNode 12 85 13 [1,0,4,12,8,7,10,0,6,3,2] [] [] t177083 = true := by
  dsimp only [t177083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197044_ok,t197045_ok,t197046_ok]
  decide +kernel
def t177082 : CertTree := (.conflictDup 0 3 5 7)
theorem t177082_ok : checkTreeNode 12 85 13 [1,12,4,0,8,7,10,0,6,3,2] [] [] t177082 = true := by
  decide +kernel
def t177081 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t177081_ok : checkTreeNode 12 85 13 [1,0,4,0,8,7,10,0,6,3,2] [12] [] t177081 = true := by
  decide +kernel
def t177080 : CertTree := (.branch false t197040 [(1,t197041),(4,t197042),(7,t197043)])
theorem t177080_ok : checkTreeNode 12 85 13 [1,0,4,8,0,7,10,0,6,3,2] [] [] t177080 = true := by
  dsimp only [t177080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197040_ok,t197041_ok,t197042_ok,t197043_ok]
  decide +kernel
def t177079 : CertTree := (.conflictDup 5 7 7 9)
theorem t177079_ok : checkTreeNode 12 85 13 [1,0,4,0,7,10,8,12,6,3,2] [] [] t177079 = true := by
  decide +kernel
def t177078 : CertTree := (.branch false t197037 [(1,t197038),(7,t197039)])
theorem t177078_ok : checkTreeNode 12 85 13 [1,0,4,12,7,10,8,0,6,3,2] [] [] t177078 = true := by
  dsimp only [t177078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197037_ok,t197038_ok,t197039_ok]
  decide +kernel
def t177077 : CertTree := (.conflictDup 0 3 4 6)
theorem t177077_ok : checkTreeNode 12 85 13 [1,12,4,0,7,10,8,0,6,3,2] [] [] t177077 = true := by
  decide +kernel
def t177076 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t177076_ok : checkTreeNode 12 85 13 [1,0,4,0,7,10,8,0,6,3,2] [12] [] t177076 = true := by
  decide +kernel
def t177075 : CertTree := (.conflictDup 2 5 7 10)
theorem t177075_ok : checkTreeNode 12 85 13 [1,0,4,10,7,0,8,12,6,3,2] [] [] t177075 = true := by
  decide +kernel
def t177074 : CertTree := (.branch false t197034 [(1,t197035),(7,t197036)])
theorem t177074_ok : checkTreeNode 12 85 13 [1,0,4,10,7,12,8,0,6,3,2] [] [] t177074 = true := by
  dsimp only [t177074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197034_ok,t197035_ok,t197036_ok]
  decide +kernel
def t177073 : CertTree := (.conflictDup 0 3 3 5)
theorem t177073_ok : checkTreeNode 12 85 13 [1,12,4,10,7,0,8,0,6,3,2] [] [] t177073 = true := by
  decide +kernel
def t177072 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t177072_ok : checkTreeNode 12 85 13 [1,0,4,10,7,0,8,0,6,3,2] [12] [] t177072 = true := by
  decide +kernel
def t177071 : CertTree := (.conflictDup 5 7 7 9)
theorem t177071_ok : checkTreeNode 12 85 13 [1,0,4,0,7,8,10,12,6,3,2] [] [] t177071 = true := by
  decide +kernel
def t177070 : CertTree := (.branch false t197031 [(1,t197032),(7,t197033)])
theorem t177070_ok : checkTreeNode 12 85 13 [1,0,4,12,7,8,10,0,6,3,2] [] [] t177070 = true := by
  dsimp only [t177070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197031_ok,t197032_ok,t197033_ok]
  decide +kernel
def t177069 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t177069_ok : checkTreeNode 12 85 13 [1,12,4,0,7,8,10,0,6,3,2] [] [] t177069 = true := by
  decide +kernel
def t177068 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t177068_ok : checkTreeNode 12 85 13 [1,0,4,0,7,8,10,0,6,3,2] [12] [] t177068 = true := by
  decide +kernel
def t144041 : CertTree := (.branch false t177107 [(1,t177108),(3,t177109),(7,t177110)])
theorem t144041_ok : checkTreeNode 12 85 12 [1,0,4,0,10,8,7,0,6,3,2] [] [] t144041 = true := by
  dsimp only [t144041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177107_ok,t177108_ok,t177109_ok,t177110_ok]
  decide +kernel
def t144040 : CertTree := (.branch false t177103 [(1,t177104),(4,t177105),(7,t177106)])
theorem t144040_ok : checkTreeNode 12 85 12 [1,0,4,10,0,8,7,0,6,3,2] [] [] t144040 = true := by
  dsimp only [t144040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177103_ok,t177104_ok,t177105_ok,t177106_ok]
  decide +kernel
def t144039 : CertTree := (.branch false t177099 [(1,t177100),(3,t177101),(7,t177102)])
theorem t144039_ok : checkTreeNode 12 85 12 [1,0,4,0,8,10,7,0,6,3,2] [] [] t144039 = true := by
  dsimp only [t144039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177099_ok,t177100_ok,t177101_ok,t177102_ok]
  decide +kernel
def t144038 : CertTree := (.branch false t177095 [(1,t177096),(5,t177097),(7,t177098)])
theorem t144038_ok : checkTreeNode 12 85 12 [1,0,4,10,8,0,7,0,6,3,2] [] [] t144038 = true := by
  dsimp only [t144038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177095_ok,t177096_ok,t177097_ok,t177098_ok]
  decide +kernel
def t144037 : CertTree := (.advance 2 4 t177094)
theorem t144037_ok : checkTreeNode 12 85 12 [1,0,4,8,0,10,7,0,6,3,2] [] [] t144037 = true := by
  dsimp only [t144037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177094_ok]
  decide +kernel
def t144036 : CertTree := (.advance 2 4 t177093)
theorem t144036_ok : checkTreeNode 12 85 12 [1,0,4,8,10,0,7,0,6,3,2] [] [] t144036 = true := by
  dsimp only [t144036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177093_ok]
  decide +kernel
def t144035 : CertTree := (.branch false t177089 [(1,t177090),(3,t177091),(7,t177092)])
theorem t144035_ok : checkTreeNode 12 85 12 [1,0,4,0,10,7,8,0,6,3,2] [] [] t144035 = true := by
  dsimp only [t144035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177089_ok,t177090_ok,t177091_ok,t177092_ok]
  decide +kernel
def t144034 : CertTree := (.branch false t177085 [(1,t177086),(4,t177087),(7,t177088)])
theorem t144034_ok : checkTreeNode 12 85 12 [1,0,4,10,0,7,8,0,6,3,2] [] [] t144034 = true := by
  dsimp only [t144034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177085_ok,t177086_ok,t177087_ok,t177088_ok]
  decide +kernel
def t144033 : CertTree := (.branch false t177081 [(1,t177082),(3,t177083),(7,t177084)])
theorem t144033_ok : checkTreeNode 12 85 12 [1,0,4,0,8,7,10,0,6,3,2] [] [] t144033 = true := by
  dsimp only [t144033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177081_ok,t177082_ok,t177083_ok,t177084_ok]
  decide +kernel
def t144032 : CertTree := (.advance 2 4 t177080)
theorem t144032_ok : checkTreeNode 12 85 12 [1,0,4,8,0,7,10,0,6,3,2] [] [] t144032 = true := by
  dsimp only [t144032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177080_ok]
  decide +kernel
def t144031 : CertTree := (.branch false t177076 [(1,t177077),(3,t177078),(7,t177079)])
theorem t144031_ok : checkTreeNode 12 85 12 [1,0,4,0,7,10,8,0,6,3,2] [] [] t144031 = true := by
  dsimp only [t144031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177076_ok,t177077_ok,t177078_ok,t177079_ok]
  decide +kernel
def t144030 : CertTree := (.branch false t177072 [(1,t177073),(5,t177074),(7,t177075)])
theorem t144030_ok : checkTreeNode 12 85 12 [1,0,4,10,7,0,8,0,6,3,2] [] [] t144030 = true := by
  dsimp only [t144030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177072_ok,t177073_ok,t177074_ok,t177075_ok]
  decide +kernel
def t144029 : CertTree := (.branch false t177068 [(1,t177069),(3,t177070),(7,t177071)])
theorem t144029_ok : checkTreeNode 12 85 12 [1,0,4,0,7,8,10,0,6,3,2] [] [] t144029 = true := by
  dsimp only [t144029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177068_ok,t177069_ok,t177070_ok,t177071_ok]
  decide +kernel
def t105143 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t105143_ok : checkTreeNode 12 85 11 [1,0,4,0,0,8,7,10,6,3,2] [] [] t105143 = true := by
  decide +kernel
def t105142 : CertTree := (.advance 8 11 t144041)
theorem t105142_ok : checkTreeNode 12 85 11 [1,0,4,0,10,8,7,0,6,3,2] [] [] t105142 = true := by
  dsimp only [t105142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144041_ok]
  decide +kernel
def t105141 : CertTree := (.advance 8 11 t144040)
theorem t105141_ok : checkTreeNode 12 85 11 [1,0,4,10,0,8,7,0,6,3,2] [] [] t105141 = true := by
  dsimp only [t105141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144040_ok]
  decide +kernel
def t105140 : CertTree := (.conflictDup 0 2 8 11)
theorem t105140_ok : checkTreeNode 12 85 11 [1,10,4,0,0,8,7,0,6,3,2] [] [] t105140 = true := by
  decide +kernel
def t105139 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t105139_ok : checkTreeNode 12 85 11 [1,0,4,0,0,8,7,0,6,3,2] [10] [] t105139 = true := by
  decide +kernel
def t105138 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t105138_ok : checkTreeNode 12 85 11 [1,0,4,0,8,0,7,10,6,3,2] [] [] t105138 = true := by
  decide +kernel
def t105137 : CertTree := (.advance 8 11 t144039)
theorem t105137_ok : checkTreeNode 12 85 11 [1,0,4,0,8,10,7,0,6,3,2] [] [] t105137 = true := by
  dsimp only [t105137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144039_ok]
  decide +kernel
def t105136 : CertTree := (.advance 8 11 t144038)
theorem t105136_ok : checkTreeNode 12 85 11 [1,0,4,10,8,0,7,0,6,3,2] [] [] t105136 = true := by
  dsimp only [t105136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144038_ok]
  decide +kernel
def t105135 : CertTree := (.conflictDup 0 2 8 11)
theorem t105135_ok : checkTreeNode 12 85 11 [1,10,4,0,8,0,7,0,6,3,2] [] [] t105135 = true := by
  decide +kernel
def t105134 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t105134_ok : checkTreeNode 12 85 11 [1,0,4,0,8,0,7,0,6,3,2] [10] [] t105134 = true := by
  decide +kernel
def t105133 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t105133_ok : checkTreeNode 12 85 11 [1,0,4,8,0,0,7,10,6,3,2] [] [] t105133 = true := by
  decide +kernel
def t105132 : CertTree := (.advance 8 11 t144037)
theorem t105132_ok : checkTreeNode 12 85 11 [1,0,4,8,0,10,7,0,6,3,2] [] [] t105132 = true := by
  dsimp only [t105132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144037_ok]
  decide +kernel
def t105131 : CertTree := (.advance 8 11 t144036)
theorem t105131_ok : checkTreeNode 12 85 11 [1,0,4,8,10,0,7,0,6,3,2] [] [] t105131 = true := by
  dsimp only [t105131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144036_ok]
  decide +kernel
def t105130 : CertTree := (.conflictDup 0 2 8 11)
theorem t105130_ok : checkTreeNode 12 85 11 [1,10,4,8,0,0,7,0,6,3,2] [] [] t105130 = true := by
  decide +kernel
def t105129 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t105129_ok : checkTreeNode 12 85 11 [1,0,4,8,0,0,7,0,6,3,2] [10] [] t105129 = true := by
  decide +kernel
def t105128 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t105128_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,8,10,6,3,2] [] [] t105128 = true := by
  decide +kernel
def t105127 : CertTree := (.advance 8 11 t144035)
theorem t105127_ok : checkTreeNode 12 85 11 [1,0,4,0,10,7,8,0,6,3,2] [] [] t105127 = true := by
  dsimp only [t105127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144035_ok]
  decide +kernel
def t105126 : CertTree := (.advance 8 11 t144034)
theorem t105126_ok : checkTreeNode 12 85 11 [1,0,4,10,0,7,8,0,6,3,2] [] [] t105126 = true := by
  dsimp only [t105126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144034_ok]
  decide +kernel
def t105125 : CertTree := (.conflictDup 0 2 8 11)
theorem t105125_ok : checkTreeNode 12 85 11 [1,10,4,0,0,7,8,0,6,3,2] [] [] t105125 = true := by
  decide +kernel
def t105124 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t105124_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,8,0,6,3,2] [10] [] t105124 = true := by
  decide +kernel
def t105123 : CertTree := (.dual 16 [(3,p 0x131ce60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t105123_ok : checkTreeNode 12 85 11 [1,0,4,0,8,7,0,10,6,3,2] [] [] t105123 = true := by
  decide +kernel
def t105122 : CertTree := (.advance 8 11 t144033)
theorem t105122_ok : checkTreeNode 12 85 11 [1,0,4,0,8,7,10,0,6,3,2] [] [] t105122 = true := by
  dsimp only [t105122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144033_ok]
  decide +kernel
def t105121 : CertTree := (.dual 10 [(1,p 0xba239cc1ce5122082),(1,p 0xba239cc1ce50e1882),(2,p 0x39ce)] [])
theorem t105121_ok : checkTreeNode 12 85 11 [1,0,4,10,8,7,0,0,6,3,2] [] [] t105121 = true := by
  decide +kernel
def t105120 : CertTree := (.conflictDup 0 2 8 11)
theorem t105120_ok : checkTreeNode 12 85 11 [1,10,4,0,8,7,0,0,6,3,2] [] [] t105120 = true := by
  decide +kernel
def t105119 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t105119_ok : checkTreeNode 12 85 11 [1,0,4,0,8,7,0,0,6,3,2] [10] [] t105119 = true := by
  decide +kernel
def t105118 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t105118_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,0,10,6,3,2] [] [] t105118 = true := by
  decide +kernel
def t105117 : CertTree := (.advance 8 11 t144032)
theorem t105117_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,10,0,6,3,2] [] [] t105117 = true := by
  dsimp only [t105117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144032_ok]
  decide +kernel
def t105116 : CertTree := (.dual 10002 [(833,p 0xba641cc1ce5122082),(834,p 0xba239cc1ce5122082),(1666,p 0x39ce)] [])
theorem t105116_ok : checkTreeNode 12 85 11 [1,0,4,8,10,7,0,0,6,3,2] [] [] t105116 = true := by
  decide +kernel
def t105115 : CertTree := (.conflictDup 0 2 8 11)
theorem t105115_ok : checkTreeNode 12 85 11 [1,10,4,8,0,7,0,0,6,3,2] [] [] t105115 = true := by
  decide +kernel
def t105114 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t105114_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,0,0,6,3,2] [10] [] t105114 = true := by
  decide +kernel
def t105113 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t105113_ok : checkTreeNode 12 85 11 [1,0,4,0,7,0,8,10,6,3,2] [] [] t105113 = true := by
  decide +kernel
def t105112 : CertTree := (.advance 8 11 t144031)
theorem t105112_ok : checkTreeNode 12 85 11 [1,0,4,0,7,10,8,0,6,3,2] [] [] t105112 = true := by
  dsimp only [t105112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144031_ok]
  decide +kernel
def t105111 : CertTree := (.advance 8 11 t144030)
theorem t105111_ok : checkTreeNode 12 85 11 [1,0,4,10,7,0,8,0,6,3,2] [] [] t105111 = true := by
  dsimp only [t105111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144030_ok]
  decide +kernel
def t105110 : CertTree := (.conflictDup 0 2 8 11)
theorem t105110_ok : checkTreeNode 12 85 11 [1,10,4,0,7,0,8,0,6,3,2] [] [] t105110 = true := by
  decide +kernel
def t105109 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t105109_ok : checkTreeNode 12 85 11 [1,0,4,0,7,0,8,0,6,3,2] [10] [] t105109 = true := by
  decide +kernel
def t105108 : CertTree := (.dual 16 [(3,p 0x131ce60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t105108_ok : checkTreeNode 12 85 11 [1,0,4,0,7,8,0,10,6,3,2] [] [] t105108 = true := by
  decide +kernel
def t105107 : CertTree := (.advance 8 11 t144029)
theorem t105107_ok : checkTreeNode 12 85 11 [1,0,4,0,7,8,10,0,6,3,2] [] [] t105107 = true := by
  dsimp only [t105107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144029_ok]
  decide +kernel
def t105106 : CertTree := (.dual 10002 [(833,p 0xba641cc1ce5122082),(834,p 0xba239cc1ce5122082),(1666,p 0x39ce)] [])
theorem t105106_ok : checkTreeNode 12 85 11 [1,0,4,10,7,8,0,0,6,3,2] [] [] t105106 = true := by
  decide +kernel
def t105105 : CertTree := (.conflictDup 0 2 8 11)
theorem t105105_ok : checkTreeNode 12 85 11 [1,10,4,0,7,8,0,0,6,3,2] [] [] t105105 = true := by
  decide +kernel
def t105104 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t105104_ok : checkTreeNode 12 85 11 [1,0,4,0,7,8,0,0,6,3,2] [10] [] t105104 = true := by
  decide +kernel
def t67345 : CertTree := (.branch false t105139 [(1,t105140),(3,t105141),(4,t105142),(7,t105143)])
theorem t67345_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,7,0,6,3,2] [] [] t67345 = true := by
  dsimp only [t67345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105139_ok,t105140_ok,t105141_ok,t105142_ok,t105143_ok]
  decide +kernel
def t67344 : CertTree := (.branch false t105134 [(1,t105135),(3,t105136),(5,t105137),(7,t105138)])
theorem t67344_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,7,0,6,3,2] [] [] t67344 = true := by
  dsimp only [t67344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105134_ok,t105135_ok,t105136_ok,t105137_ok,t105138_ok]
  decide +kernel
def t67343 : CertTree := (.branch false t105129 [(1,t105130),(4,t105131),(5,t105132),(7,t105133)])
theorem t67343_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,7,0,6,3,2] [] [] t67343 = true := by
  dsimp only [t67343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105129_ok,t105130_ok,t105131_ok,t105132_ok,t105133_ok]
  decide +kernel
def t67342 : CertTree := (.branch false t105124 [(1,t105125),(3,t105126),(4,t105127),(7,t105128)])
theorem t67342_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,8,0,6,3,2] [] [] t67342 = true := by
  dsimp only [t67342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105124_ok,t105125_ok,t105126_ok,t105127_ok,t105128_ok]
  decide +kernel
def t67341 : CertTree := (.branch false t105119 [(1,t105120),(3,t105121),(6,t105122),(7,t105123)])
theorem t67341_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,0,0,6,3,2] [] [] t67341 = true := by
  dsimp only [t67341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105119_ok,t105120_ok,t105121_ok,t105122_ok,t105123_ok]
  decide +kernel
def t67340 : CertTree := (.branch false t105114 [(1,t105115),(4,t105116),(6,t105117),(7,t105118)])
theorem t67340_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,0,0,6,3,2] [] [] t67340 = true := by
  dsimp only [t67340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105114_ok,t105115_ok,t105116_ok,t105117_ok,t105118_ok]
  decide +kernel
def t67339 : CertTree := (.branch false t105109 [(1,t105110),(3,t105111),(5,t105112),(7,t105113)])
theorem t67339_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,8,0,6,3,2] [] [] t67339 = true := by
  dsimp only [t67339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105109_ok,t105110_ok,t105111_ok,t105112_ok,t105113_ok]
  decide +kernel
def t67338 : CertTree := (.branch false t105104 [(1,t105105),(3,t105106),(6,t105107),(7,t105108)])
theorem t67338_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,0,0,6,3,2] [] [] t67338 = true := by
  dsimp only [t67338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105104_ok,t105105_ok,t105106_ok,t105107_ok,t105108_ok]
  decide +kernel
def t36244 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36244_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,7,8,6,3,2] [] [] t36244 = true := by
  decide +kernel
def t36243 : CertTree := (.advance 8 10 t67345)
theorem t36243_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,7,0,6,3,2] [] [] t36243 = true := by
  dsimp only [t36243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67345_ok]
  decide +kernel
def t36242 : CertTree := (.advance 8 10 t67344)
theorem t36242_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,7,0,6,3,2] [] [] t36242 = true := by
  dsimp only [t36242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67344_ok]
  decide +kernel
def t36241 : CertTree := (.advance 8 10 t67343)
theorem t36241_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,7,0,6,3,2] [] [] t36241 = true := by
  dsimp only [t36241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67343_ok]
  decide +kernel
def t36240 : CertTree := (.conflictDup 0 2 8 10)
theorem t36240_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,7,0,6,3,2] [] [] t36240 = true := by
  decide +kernel
def t36239 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t36239_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,7,0,6,3,2] [8] [] t36239 = true := by
  decide +kernel
def t36238 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36238_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,0,8,6,3,2] [] [] t36238 = true := by
  decide +kernel
def t36237 : CertTree := (.advance 8 10 t67342)
theorem t36237_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,8,0,6,3,2] [] [] t36237 = true := by
  dsimp only [t36237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67342_ok]
  decide +kernel
def t36236 : CertTree := (.advance 8 10 t67341)
theorem t36236_ok : checkTreeNode 12 85 9 [1,0,4,0,8,7,0,0,6,3,2] [] [] t36236 = true := by
  dsimp only [t36236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67341_ok]
  decide +kernel
def t36235 : CertTree := (.advance 8 10 t67340)
theorem t36235_ok : checkTreeNode 12 85 9 [1,0,4,8,0,7,0,0,6,3,2] [] [] t36235 = true := by
  dsimp only [t36235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67340_ok]
  decide +kernel
def t36234 : CertTree := (.conflictDup 0 2 8 10)
theorem t36234_ok : checkTreeNode 12 85 9 [1,8,4,0,0,7,0,0,6,3,2] [] [] t36234 = true := by
  decide +kernel
def t36233 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t36233_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,0,0,6,3,2] [8] [] t36233 = true := by
  decide +kernel
def t36232 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36232_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,0,8,6,3,2] [] [] t36232 = true := by
  decide +kernel
def t36231 : CertTree := (.advance 8 10 t67339)
theorem t36231_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,8,0,6,3,2] [] [] t36231 = true := by
  dsimp only [t36231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67339_ok]
  decide +kernel
def t36230 : CertTree := (.advance 8 10 t67338)
theorem t36230_ok : checkTreeNode 12 85 9 [1,0,4,0,7,8,0,0,6,3,2] [] [] t36230 = true := by
  dsimp only [t36230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67338_ok]
  decide +kernel
def t36229 : CertTree := (.dual 10001 [(1667,p 0x1744f18c50e1882),(1666,p 0x44f18c60a1082),(3334,p 0x1e318c)] [])
theorem t36229_ok : checkTreeNode 12 85 9 [1,0,4,8,7,0,0,0,6,3,2] [] [] t36229 = true := by
  decide +kernel
def t36228 : CertTree := (.conflictDup 0 2 8 10)
theorem t36228_ok : checkTreeNode 12 85 9 [1,8,4,0,7,0,0,0,6,3,2] [] [] t36228 = true := by
  decide +kernel
def t36227 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t36227_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,0,0,6,3,2] [8] [] t36227 = true := by
  decide +kernel
def t18407 : CertTree := (.dual 10000 [(111,p 0x5d744d1883122082),(1111,p 0x4d13cd1483122082),(667,p 0x113cd14840e1882),(111,p 0x1a294a)] [])
theorem t18407_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,0,7,6,3,2] [] [] t18407 = true := by
  decide +kernel
def t18406 : CertTree := (.branch false t36239 [(1,t36240),(3,t36241),(4,t36242),(5,t36243),(7,t36244)])
theorem t18406_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,7,0,6,3,2] [] [] t18406 = true := by
  dsimp only [t18406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36239_ok,t36240_ok,t36241_ok,t36242_ok,t36243_ok,t36244_ok]
  decide +kernel
def t18405 : CertTree := (.branch false t36233 [(1,t36234),(3,t36235),(4,t36236),(6,t36237),(7,t36238)])
theorem t18405_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,0,0,6,3,2] [] [] t18405 = true := by
  dsimp only [t18405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36233_ok,t36234_ok,t36235_ok,t36236_ok,t36237_ok,t36238_ok]
  decide +kernel
def t18404 : CertTree := (.branch false t36227 [(1,t36228),(3,t36229),(5,t36230),(6,t36231),(7,t36232)])
theorem t18404_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,0,0,6,3,2] [] [] t18404 = true := by
  dsimp only [t18404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36227_ok,t36228_ok,t36229_ok,t36230_ok,t36231_ok,t36232_ok]
  decide +kernel
def t18403 : CertTree := (.conflictDup 2 4 8 11)
theorem t18403_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,0,0,6,3,2] [] [] t18403 = true := by
  decide +kernel
def t18402 : CertTree := (.conflictDup 1 3 8 11)
theorem t18402_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,0,0,6,3,2] [] [] t18402 = true := by
  decide +kernel
def t18401 : CertTree := (.dual 48 [(2,p 0x175d344f1883162882),(1,p 0x174d13cd1483122082),(2,p 0x174513cd1083122082),(3,p 0x4513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t18401_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,0,0,6,3,2] [7] [] t18401 = true := by
  decide +kernel
def t8612 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t8612_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,0,0,3,2] [6] [] t8612 = true := by
  decide +kernel
def t8611 : CertTree := (.branch false t18401 [(1,t18402),(3,t18403),(4,t18404),(5,t18405),(6,t18406),(7,t18407)])
theorem t8611_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,0,6,3,2] [] [] t8611 = true := by
  dsimp only [t8611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18401_ok,t18402_ok,t18403_ok,t18404_ok,t18405_ok,t18406_ok,t18407_ok]
  decide +kernel
end Pure12L85
