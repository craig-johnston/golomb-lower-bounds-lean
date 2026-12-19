import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224763 : CertTree := (.conflictDup 2 4 7 10)
theorem t224763_ok : checkTreeNode 11 72 15 [6,1,10,9,13,8,4,14,3,2] [] [] t224763 = true := by
  decide +kernel
def t224762 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224762_ok : checkTreeNode 11 72 15 [6,1,10,9,13,8,4,0,3,2] [14] [] t224762 = true := by
  decide +kernel
def t217617 : CertTree := (.conflictDup 2 4 7 10)
theorem t217617_ok : checkTreeNode 11 72 14 [8,1,6,12,11,10,4,13,3,2] [] [] t217617 = true := by
  decide +kernel
def t217616 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t217616_ok : checkTreeNode 11 72 14 [8,1,6,12,11,10,4,0,3,2] [13] [] t217616 = true := by
  decide +kernel
def t217615 : CertTree := (.conflictDup 1 3 7 9)
theorem t217615_ok : checkTreeNode 11 72 14 [6,1,13,10,9,8,4,11,3,2] [] [] t217615 = true := by
  decide +kernel
def t217614 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217614_ok : checkTreeNode 11 72 14 [6,1,0,10,9,8,4,11,3,2] [13] [] t217614 = true := by
  decide +kernel
def t217613 : CertTree := (.conflictDup 1 4 6 9)
theorem t217613_ok : checkTreeNode 11 72 14 [6,1,10,9,0,8,4,13,3,2] [] [] t217613 = true := by
  decide +kernel
def t217612 : CertTree := (.branch false t224762 [(7,t224763)])
theorem t217612_ok : checkTreeNode 11 72 14 [6,1,10,9,13,8,4,0,3,2] [] [] t217612 = true := by
  dsimp only [t217612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224762_ok,t224763_ok]
  decide +kernel
def t217611 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c62902946)] [])
theorem t217611_ok : checkTreeNode 11 72 14 [6,1,10,9,0,8,4,0,3,2] [13] [] t217611 = true := by
  decide +kernel
def t217610 : CertTree := (.conflictDup 0 3 7 9)
theorem t217610_ok : checkTreeNode 11 72 14 [6,1,9,0,11,8,4,13,3,2] [] [] t217610 = true := by
  decide +kernel
def t217609 : CertTree := (.conflictDup 1 4 4 7)
theorem t217609_ok : checkTreeNode 11 72 14 [6,1,9,13,11,8,4,0,3,2] [] [] t217609 = true := by
  decide +kernel
def t217608 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t217608_ok : checkTreeNode 11 72 14 [6,1,9,0,11,8,4,0,3,2] [13] [] t217608 = true := by
  decide +kernel
def t217607 : CertTree := (.conflictDup 0 3 7 9)
theorem t217607_ok : checkTreeNode 11 72 14 [6,1,9,11,0,8,4,13,3,2] [] [] t217607 = true := by
  decide +kernel
def t217606 : CertTree := (.conflictDup 1 4 4 6)
theorem t217606_ok : checkTreeNode 11 72 14 [6,1,9,11,13,8,4,0,3,2] [] [] t217606 = true := by
  decide +kernel
def t217605 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t217605_ok : checkTreeNode 11 72 14 [6,1,9,11,0,8,4,0,3,2] [13] [] t217605 = true := by
  decide +kernel
def t217604 : CertTree := (.conflictDup 0 3 7 9)
theorem t217604_ok : checkTreeNode 11 72 14 [6,1,9,12,8,11,4,13,3,2] [] [] t217604 = true := by
  decide +kernel
def t217603 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t217603_ok : checkTreeNode 11 72 14 [6,1,9,12,8,11,4,0,3,2] [13] [] t217603 = true := by
  decide +kernel
def t217602 : CertTree := (.conflictDup 1 4 7 10)
theorem t217602_ok : checkTreeNode 11 72 14 [6,1,9,8,12,11,4,13,3,2] [] [] t217602 = true := by
  decide +kernel
def t217601 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t217601_ok : checkTreeNode 11 72 14 [6,1,9,8,12,11,4,0,3,2] [13] [] t217601 = true := by
  decide +kernel
def t217600 : CertTree := (.conflictDup 2 4 7 10)
theorem t217600_ok : checkTreeNode 11 72 14 [6,1,8,10,11,12,4,13,3,2] [] [] t217600 = true := by
  decide +kernel
def t217599 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t217599_ok : checkTreeNode 11 72 14 [6,1,8,10,11,12,4,0,3,2] [13] [] t217599 = true := by
  decide +kernel
def t203108 : CertTree := (.conflictDup 4 6 7 9)
theorem t203108_ok : checkTreeNode 11 72 13 [9,1,0,6,8,7,4,12,3,2] [] [] t203108 = true := by
  decide +kernel
def t203107 : CertTree := (.conflictDup 1 4 4 7)
theorem t203107_ok : checkTreeNode 11 72 13 [9,1,12,6,8,7,4,0,3,2] [] [] t203107 = true := by
  decide +kernel
def t203106 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203106_ok : checkTreeNode 11 72 13 [9,1,0,6,8,7,4,0,3,2] [12] [] t203106 = true := by
  decide +kernel
def t203105 : CertTree := (.conflictDup 4 6 7 10)
theorem t203105_ok : checkTreeNode 11 72 13 [8,1,0,6,10,7,4,12,3,2] [] [] t203105 = true := by
  decide +kernel
def t203104 : CertTree := (.conflictDup 0 3 4 7)
theorem t203104_ok : checkTreeNode 11 72 13 [8,1,12,6,10,7,4,0,3,2] [] [] t203104 = true := by
  decide +kernel
def t203103 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203103_ok : checkTreeNode 11 72 13 [8,1,0,6,10,7,4,0,3,2] [12] [] t203103 = true := by
  decide +kernel
def t203102 : CertTree := (.conflictDup 1 4 7 10)
theorem t203102_ok : checkTreeNode 11 72 13 [7,1,10,6,0,9,4,12,3,2] [] [] t203102 = true := by
  decide +kernel
def t203101 : CertTree := (.conflictDup 0 3 3 5)
theorem t203101_ok : checkTreeNode 11 72 13 [7,1,10,6,12,9,4,0,3,2] [] [] t203101 = true := by
  decide +kernel
def t203100 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203100_ok : checkTreeNode 11 72 13 [7,1,10,6,0,9,4,0,3,2] [12] [] t203100 = true := by
  decide +kernel
def t203099 : CertTree := (.conflictDup 1 4 7 10)
theorem t203099_ok : checkTreeNode 11 72 13 [7,1,10,6,9,0,4,12,3,2] [] [] t203099 = true := by
  decide +kernel
def t203098 : CertTree := (.conflictDup 2 4 5 7)
theorem t203098_ok : checkTreeNode 11 72 13 [7,1,10,6,9,12,4,0,3,2] [] [] t203098 = true := by
  decide +kernel
def t203097 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203097_ok : checkTreeNode 11 72 13 [7,1,10,6,9,0,4,0,3,2] [12] [] t203097 = true := by
  decide +kernel
def t203096 : CertTree := (.conflictDup 5 7 7 9)
theorem t203096_ok : checkTreeNode 11 72 13 [9,1,6,0,8,11,4,12,3,2] [] [] t203096 = true := by
  decide +kernel
def t203095 : CertTree := (.conflictDup 1 4 4 6)
theorem t203095_ok : checkTreeNode 11 72 13 [9,1,6,12,8,11,4,0,3,2] [] [] t203095 = true := by
  decide +kernel
def t203094 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203094_ok : checkTreeNode 11 72 13 [9,1,6,0,8,11,4,0,3,2] [12] [] t203094 = true := by
  decide +kernel
def t203093 : CertTree := (.conflictDup 0 3 7 9)
theorem t203093_ok : checkTreeNode 11 72 13 [8,1,6,0,11,10,4,12,3,2] [] [] t203093 = true := by
  decide +kernel
def t203092 : CertTree := (.branch false t217616 [(7,t217617)])
theorem t203092_ok : checkTreeNode 11 72 13 [8,1,6,12,11,10,4,0,3,2] [] [] t203092 = true := by
  dsimp only [t203092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217616_ok,t217617_ok]
  decide +kernel
def t203091 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203091_ok : checkTreeNode 11 72 13 [8,1,6,0,11,10,4,0,3,2] [12] [] t203091 = true := by
  decide +kernel
def t203090 : CertTree := (.branch false t217614 [(2,t217615)])
theorem t203090_ok : checkTreeNode 11 72 13 [6,1,0,10,9,8,4,11,3,2] [] [] t203090 = true := by
  dsimp only [t203090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217614_ok,t217615_ok]
  decide +kernel
def t203089 : CertTree := (.branch false t217611 [(4,t217612),(7,t217613)])
theorem t203089_ok : checkTreeNode 11 72 13 [6,1,10,9,0,8,4,0,3,2] [] [] t203089 = true := by
  dsimp only [t203089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217611_ok,t217612_ok,t217613_ok]
  decide +kernel
def t203088 : CertTree := (.branch false t217608 [(3,t217609),(7,t217610)])
theorem t203088_ok : checkTreeNode 11 72 13 [6,1,9,0,11,8,4,0,3,2] [] [] t203088 = true := by
  dsimp only [t203088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217608_ok,t217609_ok,t217610_ok]
  decide +kernel
def t203087 : CertTree := (.branch false t217605 [(4,t217606),(7,t217607)])
theorem t203087_ok : checkTreeNode 11 72 13 [6,1,9,11,0,8,4,0,3,2] [] [] t203087 = true := by
  dsimp only [t203087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217605_ok,t217606_ok,t217607_ok]
  decide +kernel
def t203086 : CertTree := (.conflictDup 5 7 7 9)
theorem t203086_ok : checkTreeNode 11 72 13 [6,1,9,0,8,11,4,12,3,2] [] [] t203086 = true := by
  decide +kernel
def t203085 : CertTree := (.branch false t217603 [(7,t217604)])
theorem t203085_ok : checkTreeNode 11 72 13 [6,1,9,12,8,11,4,0,3,2] [] [] t203085 = true := by
  dsimp only [t203085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217603_ok,t217604_ok]
  decide +kernel
def t203084 : CertTree := (.dual 6 [(1,p 0x152907162106)] [])
theorem t203084_ok : checkTreeNode 11 72 13 [6,1,9,0,8,11,4,0,3,2] [12] [] t203084 = true := by
  decide +kernel
def t203083 : CertTree := (.conflictDup 1 4 6 10)
theorem t203083_ok : checkTreeNode 11 72 13 [6,1,9,11,8,0,4,12,3,2] [] [] t203083 = true := by
  decide +kernel
def t203082 : CertTree := (.conflictDup 0 3 5 7)
theorem t203082_ok : checkTreeNode 11 72 13 [6,1,9,11,8,12,4,0,3,2] [] [] t203082 = true := by
  decide +kernel
def t203081 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203081_ok : checkTreeNode 11 72 13 [6,1,9,11,8,0,4,0,3,2] [12] [] t203081 = true := by
  decide +kernel
def t203080 : CertTree := (.conflictDup 0 3 7 10)
theorem t203080_ok : checkTreeNode 11 72 13 [6,1,10,8,0,9,4,12,3,2] [] [] t203080 = true := by
  decide +kernel
def t203079 : CertTree := (.conflictDup 0 4 4 7)
theorem t203079_ok : checkTreeNode 11 72 13 [6,1,10,8,12,9,4,0,3,2] [] [] t203079 = true := by
  decide +kernel
def t203078 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203078_ok : checkTreeNode 11 72 13 [6,1,10,8,0,9,4,0,3,2] [12] [] t203078 = true := by
  decide +kernel
def t203077 : CertTree := (.conflictDup 2 4 7 10)
theorem t203077_ok : checkTreeNode 11 72 13 [6,1,9,8,0,11,4,12,3,2] [] [] t203077 = true := by
  decide +kernel
def t203076 : CertTree := (.branch false t217601 [(7,t217602)])
theorem t203076_ok : checkTreeNode 11 72 13 [6,1,9,8,12,11,4,0,3,2] [] [] t203076 = true := by
  dsimp only [t203076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217601_ok,t217602_ok]
  decide +kernel
def t203075 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203075_ok : checkTreeNode 11 72 13 [6,1,9,8,0,11,4,0,3,2] [12] [] t203075 = true := by
  decide +kernel
def t203074 : CertTree := (.conflictDup 2 4 7 10)
theorem t203074_ok : checkTreeNode 11 72 13 [6,1,9,8,11,0,4,12,3,2] [] [] t203074 = true := by
  decide +kernel
def t203073 : CertTree := (.conflictDup 0 3 5 7)
theorem t203073_ok : checkTreeNode 11 72 13 [6,1,9,8,11,12,4,0,3,2] [] [] t203073 = true := by
  decide +kernel
def t203072 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203072_ok : checkTreeNode 11 72 13 [6,1,9,8,11,0,4,0,3,2] [12] [] t203072 = true := by
  decide +kernel
def t203071 : CertTree := (.conflictDup 0 3 7 9)
theorem t203071_ok : checkTreeNode 11 72 13 [6,1,8,0,11,10,4,12,3,2] [] [] t203071 = true := by
  decide +kernel
def t203070 : CertTree := (.conflictDup 1 4 4 6)
theorem t203070_ok : checkTreeNode 11 72 13 [6,1,8,12,11,10,4,0,3,2] [] [] t203070 = true := by
  decide +kernel
def t203069 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t203069_ok : checkTreeNode 11 72 13 [6,1,8,0,11,10,4,0,3,2] [12] [] t203069 = true := by
  decide +kernel
def t203068 : CertTree := (.conflictDup 0 3 7 9)
theorem t203068_ok : checkTreeNode 11 72 13 [6,1,8,11,0,10,4,12,3,2] [] [] t203068 = true := by
  decide +kernel
def t203067 : CertTree := (.conflictDup 0 4 4 7)
theorem t203067_ok : checkTreeNode 11 72 13 [6,1,8,11,12,10,4,0,3,2] [] [] t203067 = true := by
  decide +kernel
def t203066 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203066_ok : checkTreeNode 11 72 13 [6,1,8,11,0,10,4,0,3,2] [12] [] t203066 = true := by
  decide +kernel
def t203065 : CertTree := (.conflictDup 0 3 7 9)
theorem t203065_ok : checkTreeNode 11 72 13 [6,1,8,11,10,0,4,12,3,2] [] [] t203065 = true := by
  decide +kernel
def t203064 : CertTree := (.conflictDup 0 4 4 7)
theorem t203064_ok : checkTreeNode 11 72 13 [6,1,8,11,10,12,4,0,3,2] [] [] t203064 = true := by
  decide +kernel
def t203063 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203063_ok : checkTreeNode 11 72 13 [6,1,8,11,10,0,4,0,3,2] [12] [] t203063 = true := by
  decide +kernel
def t203062 : CertTree := (.conflictDup 0 3 7 9)
theorem t203062_ok : checkTreeNode 11 72 13 [6,1,8,10,11,0,4,12,3,2] [] [] t203062 = true := by
  decide +kernel
def t203061 : CertTree := (.branch false t217599 [(7,t217600)])
theorem t203061_ok : checkTreeNode 11 72 13 [6,1,8,10,11,12,4,0,3,2] [] [] t203061 = true := by
  dsimp only [t203061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217599_ok,t217600_ok]
  decide +kernel
def t203060 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203060_ok : checkTreeNode 11 72 13 [6,1,8,10,11,0,4,0,3,2] [12] [] t203060 = true := by
  decide +kernel
def t176979 : CertTree := (.branch false t203106 [(2,t203107),(7,t203108)])
theorem t176979_ok : checkTreeNode 11 72 12 [9,1,0,6,8,7,4,0,3,2] [] [] t176979 = true := by
  dsimp only [t176979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203106_ok,t203107_ok,t203108_ok]
  decide +kernel
def t176978 : CertTree := (.branch false t203103 [(2,t203104),(7,t203105)])
theorem t176978_ok : checkTreeNode 11 72 12 [8,1,0,6,10,7,4,0,3,2] [] [] t176978 = true := by
  dsimp only [t176978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203103_ok,t203104_ok,t203105_ok]
  decide +kernel
def t176977 : CertTree := (.conflictDup 4 6 6 8)
theorem t176977_ok : checkTreeNode 11 72 12 [9,1,0,6,7,8,4,11,3,2] [] [] t176977 = true := by
  decide +kernel
def t176976 : CertTree := (.conflictDup 1 3 5 7)
theorem t176976_ok : checkTreeNode 11 72 12 [9,1,11,6,7,8,4,0,3,2] [] [] t176976 = true := by
  decide +kernel
def t176975 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176975_ok : checkTreeNode 11 72 12 [9,1,0,6,7,8,4,0,3,2] [11] [] t176975 = true := by
  decide +kernel
def t176974 : CertTree := (.conflictDup 5 7 7 9)
theorem t176974_ok : checkTreeNode 11 72 12 [8,1,0,6,7,10,4,11,3,2] [] [] t176974 = true := by
  decide +kernel
def t176973 : CertTree := (.conflictDup 2 4 4 6)
theorem t176973_ok : checkTreeNode 11 72 12 [8,1,11,6,7,10,4,0,3,2] [] [] t176973 = true := by
  decide +kernel
def t176972 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176972_ok : checkTreeNode 11 72 12 [8,1,0,6,7,10,4,0,3,2] [11] [] t176972 = true := by
  decide +kernel
def t176971 : CertTree := (.conflictDup 3 5 7 10)
theorem t176971_ok : checkTreeNode 11 72 12 [7,1,0,6,10,9,4,11,3,2] [] [] t176971 = true := by
  decide +kernel
def t176970 : CertTree := (.conflictDup 0 3 4 6)
theorem t176970_ok : checkTreeNode 11 72 12 [7,1,11,6,10,9,4,0,3,2] [] [] t176970 = true := by
  decide +kernel
def t176969 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176969_ok : checkTreeNode 11 72 12 [7,1,0,6,10,9,4,0,3,2] [11] [] t176969 = true := by
  decide +kernel
def t176968 : CertTree := (.branch false t203100 [(4,t203101),(7,t203102)])
theorem t176968_ok : checkTreeNode 11 72 12 [7,1,10,6,0,9,4,0,3,2] [] [] t176968 = true := by
  dsimp only [t176968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203100_ok,t203101_ok,t203102_ok]
  decide +kernel
def t176967 : CertTree := (.conflictDup 5 7 7 9)
theorem t176967_ok : checkTreeNode 11 72 12 [7,1,0,6,9,10,4,11,3,2] [] [] t176967 = true := by
  decide +kernel
def t176966 : CertTree := (.conflictDup 0 3 4 6)
theorem t176966_ok : checkTreeNode 11 72 12 [7,1,11,6,9,10,4,0,3,2] [] [] t176966 = true := by
  decide +kernel
def t176965 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176965_ok : checkTreeNode 11 72 12 [7,1,0,6,9,10,4,0,3,2] [11] [] t176965 = true := by
  decide +kernel
def t176964 : CertTree := (.branch false t203097 [(5,t203098),(7,t203099)])
theorem t176964_ok : checkTreeNode 11 72 12 [7,1,10,6,9,0,4,0,3,2] [] [] t176964 = true := by
  dsimp only [t176964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203097_ok,t203098_ok,t203099_ok]
  decide +kernel
def t176963 : CertTree := (.conflictDup 1 4 7 10)
theorem t176963_ok : checkTreeNode 11 72 12 [7,1,9,6,0,0,4,11,3,2] [] [] t176963 = true := by
  decide +kernel
def t176962 : CertTree := (.conflictDup 2 4 5 7)
theorem t176962_ok : checkTreeNode 11 72 12 [7,1,9,6,0,11,4,0,3,2] [] [] t176962 = true := by
  decide +kernel
def t176961 : CertTree := (.conflictDup 0 3 3 5)
theorem t176961_ok : checkTreeNode 11 72 12 [7,1,9,6,11,0,4,0,3,2] [] [] t176961 = true := by
  decide +kernel
def t176960 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t176960_ok : checkTreeNode 11 72 12 [7,1,9,6,0,0,4,0,3,2] [11] [] t176960 = true := by
  decide +kernel
def t176959 : CertTree := (.conflictDup 0 3 7 10)
theorem t176959_ok : checkTreeNode 11 72 12 [9,1,6,0,8,0,4,11,3,2] [] [] t176959 = true := by
  decide +kernel
def t176958 : CertTree := (.branch false t203094 [(3,t203095),(7,t203096)])
theorem t176958_ok : checkTreeNode 11 72 12 [9,1,6,0,8,11,4,0,3,2] [] [] t176958 = true := by
  dsimp only [t176958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203094_ok,t203095_ok,t203096_ok]
  decide +kernel
def t176957 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t176957_ok : checkTreeNode 11 72 12 [9,1,6,11,8,0,4,0,3,2] [] [] t176957 = true := by
  decide +kernel
def t176956 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176956_ok : checkTreeNode 11 72 12 [9,1,6,0,8,0,4,0,3,2] [11] [] t176956 = true := by
  decide +kernel
def t176955 : CertTree := (.conflictDup 5 7 7 9)
theorem t176955_ok : checkTreeNode 11 72 12 [8,1,6,0,0,10,4,11,3,2] [] [] t176955 = true := by
  decide +kernel
def t176954 : CertTree := (.branch false t203091 [(3,t203092),(7,t203093)])
theorem t176954_ok : checkTreeNode 11 72 12 [8,1,6,0,11,10,4,0,3,2] [] [] t176954 = true := by
  dsimp only [t176954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203091_ok,t203092_ok,t203093_ok]
  decide +kernel
def t176953 : CertTree := (.dual 6 [(1,p 0x1529071a2948)] [])
theorem t176953_ok : checkTreeNode 11 72 12 [8,1,6,11,0,10,4,0,3,2] [] [] t176953 = true := by
  decide +kernel
def t176952 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t176952_ok : checkTreeNode 11 72 12 [8,1,6,0,0,10,4,0,3,2] [11] [] t176952 = true := by
  decide +kernel
def t176951 : CertTree := (.conflictDup 0 3 6 8)
theorem t176951_ok : checkTreeNode 11 72 12 [8,1,6,0,10,0,4,11,3,2] [] [] t176951 = true := by
  decide +kernel
def t176950 : CertTree := (.conflictDup 0 3 5 7)
theorem t176950_ok : checkTreeNode 11 72 12 [8,1,6,0,10,11,4,0,3,2] [] [] t176950 = true := by
  decide +kernel
def t176949 : CertTree := (.dual 6 [(1,p 0x1529071e318a)] [])
theorem t176949_ok : checkTreeNode 11 72 12 [8,1,6,11,10,0,4,0,3,2] [] [] t176949 = true := by
  decide +kernel
def t176948 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176948_ok : checkTreeNode 11 72 12 [8,1,6,0,10,0,4,0,3,2] [11] [] t176948 = true := by
  decide +kernel
def t176947 : CertTree := (.advance 5 7 t203090)
theorem t176947_ok : checkTreeNode 11 72 12 [6,1,0,10,9,8,4,11,3,2] [] [] t176947 = true := by
  dsimp only [t176947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203090_ok]
  decide +kernel
def t176946 : CertTree := (.conflictDup 1 3 5 7)
theorem t176946_ok : checkTreeNode 11 72 12 [6,1,11,10,9,8,4,0,3,2] [] [] t176946 = true := by
  decide +kernel
def t176945 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176945_ok : checkTreeNode 11 72 12 [6,1,0,10,9,8,4,0,3,2] [11] [] t176945 = true := by
  decide +kernel
def t176944 : CertTree := (.conflictDup 4 6 6 9)
theorem t176944_ok : checkTreeNode 11 72 12 [6,1,0,9,10,8,4,11,3,2] [] [] t176944 = true := by
  decide +kernel
def t176943 : CertTree := (.conflictDup 1 3 5 7)
theorem t176943_ok : checkTreeNode 11 72 12 [6,1,11,9,10,8,4,0,3,2] [] [] t176943 = true := by
  decide +kernel
def t176942 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176942_ok : checkTreeNode 11 72 12 [6,1,0,9,10,8,4,0,3,2] [11] [] t176942 = true := by
  decide +kernel
def t176941 : CertTree := (.advance 5 7 t203089)
theorem t176941_ok : checkTreeNode 11 72 12 [6,1,10,9,0,8,4,0,3,2] [] [] t176941 = true := by
  dsimp only [t176941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203089_ok]
  decide +kernel
def t176940 : CertTree := (.conflictDup 0 3 7 10)
theorem t176940_ok : checkTreeNode 11 72 12 [6,1,9,0,0,8,4,11,3,2] [] [] t176940 = true := by
  decide +kernel
def t176939 : CertTree := (.advance 5 7 t203088)
theorem t176939_ok : checkTreeNode 11 72 12 [6,1,9,0,11,8,4,0,3,2] [] [] t176939 = true := by
  dsimp only [t176939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203088_ok]
  decide +kernel
def t176938 : CertTree := (.advance 5 7 t203087)
theorem t176938_ok : checkTreeNode 11 72 12 [6,1,9,11,0,8,4,0,3,2] [] [] t176938 = true := by
  dsimp only [t176938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203087_ok]
  decide +kernel
def t176937 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t176937_ok : checkTreeNode 11 72 12 [6,1,9,0,0,8,4,0,3,2] [11] [] t176937 = true := by
  decide +kernel
def t176936 : CertTree := (.conflictDup 3 5 6 9)
theorem t176936_ok : checkTreeNode 11 72 12 [6,1,0,10,8,9,4,11,3,2] [] [] t176936 = true := by
  decide +kernel
def t176935 : CertTree := (.conflictDup 2 4 4 7)
theorem t176935_ok : checkTreeNode 11 72 12 [6,1,11,10,8,9,4,0,3,2] [] [] t176935 = true := by
  decide +kernel
def t176934 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176934_ok : checkTreeNode 11 72 12 [6,1,0,10,8,9,4,0,3,2] [11] [] t176934 = true := by
  decide +kernel
def t176933 : CertTree := (.conflictDup 5 7 7 9)
theorem t176933_ok : checkTreeNode 11 72 12 [6,1,0,9,8,10,4,11,3,2] [] [] t176933 = true := by
  decide +kernel
def t176932 : CertTree := (.conflictDup 0 3 4 6)
theorem t176932_ok : checkTreeNode 11 72 12 [6,1,11,9,8,10,4,0,3,2] [] [] t176932 = true := by
  decide +kernel
def t176931 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176931_ok : checkTreeNode 11 72 12 [6,1,0,9,8,10,4,0,3,2] [11] [] t176931 = true := by
  decide +kernel
def t176930 : CertTree := (.conflictDup 0 3 7 10)
theorem t176930_ok : checkTreeNode 11 72 12 [6,1,9,0,8,0,4,11,3,2] [] [] t176930 = true := by
  decide +kernel
def t176929 : CertTree := (.branch false t203084 [(3,t203085),(7,t203086)])
theorem t176929_ok : checkTreeNode 11 72 12 [6,1,9,0,8,11,4,0,3,2] [] [] t176929 = true := by
  dsimp only [t176929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203084_ok,t203085_ok,t203086_ok]
  decide +kernel
def t176928 : CertTree := (.branch false t203081 [(5,t203082),(7,t203083)])
theorem t176928_ok : checkTreeNode 11 72 12 [6,1,9,11,8,0,4,0,3,2] [] [] t176928 = true := by
  dsimp only [t176928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203081_ok,t203082_ok,t203083_ok]
  decide +kernel
def t176927 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176927_ok : checkTreeNode 11 72 12 [6,1,9,0,8,0,4,0,3,2] [11] [] t176927 = true := by
  decide +kernel
def t176926 : CertTree := (.conflictDup 3 5 6 9)
theorem t176926_ok : checkTreeNode 11 72 12 [6,1,0,8,10,9,4,11,3,2] [] [] t176926 = true := by
  decide +kernel
def t176925 : CertTree := (.conflictDup 2 4 4 6)
theorem t176925_ok : checkTreeNode 11 72 12 [6,1,11,8,10,9,4,0,3,2] [] [] t176925 = true := by
  decide +kernel
def t176924 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176924_ok : checkTreeNode 11 72 12 [6,1,0,8,10,9,4,0,3,2] [11] [] t176924 = true := by
  decide +kernel
def t176923 : CertTree := (.branch false t203078 [(4,t203079),(7,t203080)])
theorem t176923_ok : checkTreeNode 11 72 12 [6,1,10,8,0,9,4,0,3,2] [] [] t176923 = true := by
  dsimp only [t176923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203078_ok,t203079_ok,t203080_ok]
  decide +kernel
def t176922 : CertTree := (.conflictDup 5 7 7 9)
theorem t176922_ok : checkTreeNode 11 72 12 [6,1,0,8,9,10,4,11,3,2] [] [] t176922 = true := by
  decide +kernel
def t176921 : CertTree := (.conflictDup 2 4 4 6)
theorem t176921_ok : checkTreeNode 11 72 12 [6,1,11,8,9,10,4,0,3,2] [] [] t176921 = true := by
  decide +kernel
def t176920 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176920_ok : checkTreeNode 11 72 12 [6,1,0,8,9,10,4,0,3,2] [11] [] t176920 = true := by
  decide +kernel
def t176919 : CertTree := (.conflictDup 0 3 7 10)
theorem t176919_ok : checkTreeNode 11 72 12 [6,1,9,8,0,0,4,11,3,2] [] [] t176919 = true := by
  decide +kernel
def t176918 : CertTree := (.branch false t203075 [(4,t203076),(7,t203077)])
theorem t176918_ok : checkTreeNode 11 72 12 [6,1,9,8,0,11,4,0,3,2] [] [] t176918 = true := by
  dsimp only [t176918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203075_ok,t203076_ok,t203077_ok]
  decide +kernel
def t176917 : CertTree := (.branch false t203072 [(5,t203073),(7,t203074)])
theorem t176917_ok : checkTreeNode 11 72 12 [6,1,9,8,11,0,4,0,3,2] [] [] t176917 = true := by
  dsimp only [t176917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203072_ok,t203073_ok,t203074_ok]
  decide +kernel
def t176916 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t176916_ok : checkTreeNode 11 72 12 [6,1,9,8,0,0,4,0,3,2] [11] [] t176916 = true := by
  decide +kernel
def t176915 : CertTree := (.conflictDup 5 7 7 9)
theorem t176915_ok : checkTreeNode 11 72 12 [6,1,8,0,0,10,4,11,3,2] [] [] t176915 = true := by
  decide +kernel
def t176914 : CertTree := (.branch false t203069 [(3,t203070),(7,t203071)])
theorem t176914_ok : checkTreeNode 11 72 12 [6,1,8,0,11,10,4,0,3,2] [] [] t176914 = true := by
  dsimp only [t176914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203069_ok,t203070_ok,t203071_ok]
  decide +kernel
def t176913 : CertTree := (.branch false t203066 [(4,t203067),(7,t203068)])
theorem t176913_ok : checkTreeNode 11 72 12 [6,1,8,11,0,10,4,0,3,2] [] [] t176913 = true := by
  dsimp only [t176913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203066_ok,t203067_ok,t203068_ok]
  decide +kernel
def t176912 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t176912_ok : checkTreeNode 11 72 12 [6,1,8,0,0,10,4,0,3,2] [11] [] t176912 = true := by
  decide +kernel
def t176911 : CertTree := (.conflictDup 0 3 6 8)
theorem t176911_ok : checkTreeNode 11 72 12 [6,1,8,0,10,0,4,11,3,2] [] [] t176911 = true := by
  decide +kernel
def t176910 : CertTree := (.conflictDup 0 3 5 7)
theorem t176910_ok : checkTreeNode 11 72 12 [6,1,8,0,10,11,4,0,3,2] [] [] t176910 = true := by
  decide +kernel
def t176909 : CertTree := (.branch false t203063 [(5,t203064),(7,t203065)])
theorem t176909_ok : checkTreeNode 11 72 12 [6,1,8,11,10,0,4,0,3,2] [] [] t176909 = true := by
  dsimp only [t176909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203063_ok,t203064_ok,t203065_ok]
  decide +kernel
def t176908 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176908_ok : checkTreeNode 11 72 12 [6,1,8,0,10,0,4,0,3,2] [11] [] t176908 = true := by
  decide +kernel
def t176907 : CertTree := (.conflictDup 2 4 6 9)
theorem t176907_ok : checkTreeNode 11 72 12 [6,1,8,10,0,0,4,11,3,2] [] [] t176907 = true := by
  decide +kernel
def t176906 : CertTree := (.conflictDup 0 3 5 7)
theorem t176906_ok : checkTreeNode 11 72 12 [6,1,8,10,0,11,4,0,3,2] [] [] t176906 = true := by
  decide +kernel
def t176905 : CertTree := (.branch false t203060 [(5,t203061),(7,t203062)])
theorem t176905_ok : checkTreeNode 11 72 12 [6,1,8,10,11,0,4,0,3,2] [] [] t176905 = true := by
  dsimp only [t176905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203060_ok,t203061_ok,t203062_ok]
  decide +kernel
def t176904 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t176904_ok : checkTreeNode 11 72 12 [6,1,8,10,0,0,4,0,3,2] [11] [] t176904 = true := by
  decide +kernel
def t142526 : CertTree := (.advance 5 7 t176979)
theorem t142526_ok : checkTreeNode 11 72 11 [9,1,0,6,8,7,4,0,3,2] [] [] t142526 = true := by
  dsimp only [t142526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176979_ok]
  decide +kernel
def t142525 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t142525_ok : checkTreeNode 11 72 11 [8,1,0,6,0,7,4,10,3,2] [] [] t142525 = true := by
  decide +kernel
def t142524 : CertTree := (.advance 5 7 t176978)
theorem t142524_ok : checkTreeNode 11 72 11 [8,1,0,6,10,7,4,0,3,2] [] [] t142524 = true := by
  dsimp only [t142524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176978_ok]
  decide +kernel
def t142523 : CertTree := (.conflictDup 1 3 5 7)
theorem t142523_ok : checkTreeNode 11 72 11 [8,1,10,6,0,7,4,0,3,2] [] [] t142523 = true := by
  decide +kernel
def t142522 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142522_ok : checkTreeNode 11 72 11 [8,1,0,6,0,7,4,0,3,2] [10] [] t142522 = true := by
  decide +kernel
def t142521 : CertTree := (.branch false t176975 [(2,t176976),(7,t176977)])
theorem t142521_ok : checkTreeNode 11 72 11 [9,1,0,6,7,8,4,0,3,2] [] [] t142521 = true := by
  dsimp only [t142521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176975_ok,t176976_ok,t176977_ok]
  decide +kernel
def t142520 : CertTree := (.conflictDup 3 5 7 9)
theorem t142520_ok : checkTreeNode 11 72 11 [8,1,0,6,7,0,4,10,3,2] [] [] t142520 = true := by
  decide +kernel
def t142519 : CertTree := (.branch false t176972 [(2,t176973),(7,t176974)])
theorem t142519_ok : checkTreeNode 11 72 11 [8,1,0,6,7,10,4,0,3,2] [] [] t142519 = true := by
  dsimp only [t142519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176972_ok,t176973_ok,t176974_ok]
  decide +kernel
def t142518 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t142518_ok : checkTreeNode 11 72 11 [8,1,10,6,7,0,4,0,3,2] [] [] t142518 = true := by
  decide +kernel
def t142517 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142517_ok : checkTreeNode 11 72 11 [8,1,0,6,7,0,4,0,3,2] [10] [] t142517 = true := by
  decide +kernel
def t142516 : CertTree := (.conflictDup 5 7 7 9)
theorem t142516_ok : checkTreeNode 11 72 11 [7,1,0,6,0,9,4,10,3,2] [] [] t142516 = true := by
  decide +kernel
def t142515 : CertTree := (.branch false t176969 [(2,t176970),(7,t176971)])
theorem t142515_ok : checkTreeNode 11 72 11 [7,1,0,6,10,9,4,0,3,2] [] [] t142515 = true := by
  dsimp only [t142515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176969_ok,t176970_ok,t176971_ok]
  decide +kernel
def t142514 : CertTree := (.advance 1 3 t176968)
theorem t142514_ok : checkTreeNode 11 72 11 [7,1,10,6,0,9,4,0,3,2] [] [] t142514 = true := by
  dsimp only [t142514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176968_ok]
  decide +kernel
def t142513 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142513_ok : checkTreeNode 11 72 11 [7,1,0,6,0,9,4,0,3,2] [10] [] t142513 = true := by
  decide +kernel
def t142512 : CertTree := (.conflictDup 3 5 7 10)
theorem t142512_ok : checkTreeNode 11 72 11 [7,1,0,6,9,0,4,10,3,2] [] [] t142512 = true := by
  decide +kernel
def t142511 : CertTree := (.branch false t176965 [(2,t176966),(7,t176967)])
theorem t142511_ok : checkTreeNode 11 72 11 [7,1,0,6,9,10,4,0,3,2] [] [] t142511 = true := by
  dsimp only [t142511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176965_ok,t176966_ok,t176967_ok]
  decide +kernel
def t142510 : CertTree := (.advance 1 3 t176964)
theorem t142510_ok : checkTreeNode 11 72 11 [7,1,10,6,9,0,4,0,3,2] [] [] t142510 = true := by
  dsimp only [t142510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176964_ok]
  decide +kernel
def t142509 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142509_ok : checkTreeNode 11 72 11 [7,1,0,6,9,0,4,0,3,2] [10] [] t142509 = true := by
  decide +kernel
def t142508 : CertTree := (.branch false t176960 [(4,t176961),(5,t176962),(7,t176963)])
theorem t142508_ok : checkTreeNode 11 72 11 [7,1,9,6,0,0,4,0,3,2] [] [] t142508 = true := by
  dsimp only [t142508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176960_ok,t176961_ok,t176962_ok,t176963_ok]
  decide +kernel
def t142507 : CertTree := (.conflictDup 4 6 6 9)
theorem t142507_ok : checkTreeNode 11 72 11 [0,1,6,0,9,8,4,10,3,2] [] [] t142507 = true := by
  decide +kernel
def t142506 : CertTree := (.conflictDup 1 4 4 6)
theorem t142506_ok : checkTreeNode 11 72 11 [0,1,6,10,9,8,4,0,3,2] [] [] t142506 = true := by
  decide +kernel
def t142505 : CertTree := (.conflictDup 0 3 4 6)
theorem t142505_ok : checkTreeNode 11 72 11 [10,1,6,0,9,8,4,0,3,2] [] [] t142505 = true := by
  decide +kernel
def t142504 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t142504_ok : checkTreeNode 11 72 11 [0,1,6,0,9,8,4,0,3,2] [10] [] t142504 = true := by
  decide +kernel
def t142503 : CertTree := (.conflictDup 5 7 7 9)
theorem t142503_ok : checkTreeNode 11 72 11 [0,1,6,0,8,9,4,10,3,2] [] [] t142503 = true := by
  decide +kernel
def t142502 : CertTree := (.conflictDup 1 4 4 6)
theorem t142502_ok : checkTreeNode 11 72 11 [0,1,6,10,8,9,4,0,3,2] [] [] t142502 = true := by
  decide +kernel
def t142501 : CertTree := (.conflictDup 0 3 4 6)
theorem t142501_ok : checkTreeNode 11 72 11 [10,1,6,0,8,9,4,0,3,2] [] [] t142501 = true := by
  decide +kernel
def t142500 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t142500_ok : checkTreeNode 11 72 11 [0,1,6,0,8,9,4,0,3,2] [10] [] t142500 = true := by
  decide +kernel
def t142499 : CertTree := (.branch false t176956 [(3,t176957),(5,t176958),(7,t176959)])
theorem t142499_ok : checkTreeNode 11 72 11 [9,1,6,0,8,0,4,0,3,2] [] [] t142499 = true := by
  dsimp only [t142499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176956_ok,t176957_ok,t176958_ok,t176959_ok]
  decide +kernel
def t142498 : CertTree := (.conflictDup 0 3 7 10)
theorem t142498_ok : checkTreeNode 11 72 11 [8,1,6,0,0,0,4,10,3,2] [] [] t142498 = true := by
  decide +kernel
def t142497 : CertTree := (.branch false t176952 [(3,t176953),(4,t176954),(7,t176955)])
theorem t142497_ok : checkTreeNode 11 72 11 [8,1,6,0,0,10,4,0,3,2] [] [] t142497 = true := by
  dsimp only [t142497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176952_ok,t176953_ok,t176954_ok,t176955_ok]
  decide +kernel
def t142496 : CertTree := (.branch false t176948 [(3,t176949),(5,t176950),(7,t176951)])
theorem t142496_ok : checkTreeNode 11 72 11 [8,1,6,0,10,0,4,0,3,2] [] [] t142496 = true := by
  dsimp only [t142496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176948_ok,t176949_ok,t176950_ok,t176951_ok]
  decide +kernel
def t142495 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e2948),(3333,p 0x1a294a)] [])
theorem t142495_ok : checkTreeNode 11 72 11 [8,1,6,10,0,0,4,0,3,2] [] [] t142495 = true := by
  decide +kernel
def t142494 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t142494_ok : checkTreeNode 11 72 11 [8,1,6,0,0,0,4,0,3,2] [10] [] t142494 = true := by
  decide +kernel
def t142493 : CertTree := (.conflictDup 4 6 6 9)
theorem t142493_ok : checkTreeNode 11 72 11 [6,1,0,0,9,8,4,10,3,2] [] [] t142493 = true := by
  decide +kernel
def t142492 : CertTree := (.branch false t176945 [(2,t176946),(7,t176947)])
theorem t142492_ok : checkTreeNode 11 72 11 [6,1,0,10,9,8,4,0,3,2] [] [] t142492 = true := by
  dsimp only [t142492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176945_ok,t176946_ok,t176947_ok]
  decide +kernel
def t142491 : CertTree := (.conflictDup 0 3 4 6)
theorem t142491_ok : checkTreeNode 11 72 11 [6,1,10,0,9,8,4,0,3,2] [] [] t142491 = true := by
  decide +kernel
def t142490 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142490_ok : checkTreeNode 11 72 11 [6,1,0,0,9,8,4,0,3,2] [10] [] t142490 = true := by
  decide +kernel
def t142489 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t142489_ok : checkTreeNode 11 72 11 [6,1,0,9,0,8,4,10,3,2] [] [] t142489 = true := by
  decide +kernel
def t142488 : CertTree := (.branch false t176942 [(2,t176943),(7,t176944)])
theorem t142488_ok : checkTreeNode 11 72 11 [6,1,0,9,10,8,4,0,3,2] [] [] t142488 = true := by
  dsimp only [t142488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176942_ok,t176943_ok,t176944_ok]
  decide +kernel
def t142487 : CertTree := (.advance 1 3 t176941)
theorem t142487_ok : checkTreeNode 11 72 11 [6,1,10,9,0,8,4,0,3,2] [] [] t142487 = true := by
  dsimp only [t142487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176941_ok]
  decide +kernel
def t142486 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142486_ok : checkTreeNode 11 72 11 [6,1,0,9,0,8,4,0,3,2] [10] [] t142486 = true := by
  decide +kernel
def t142485 : CertTree := (.branch false t176937 [(3,t176938),(4,t176939),(7,t176940)])
theorem t142485_ok : checkTreeNode 11 72 11 [6,1,9,0,0,8,4,0,3,2] [] [] t142485 = true := by
  dsimp only [t142485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176937_ok,t176938_ok,t176939_ok,t176940_ok]
  decide +kernel
def t142484 : CertTree := (.conflictDup 5 7 7 9)
theorem t142484_ok : checkTreeNode 11 72 11 [6,1,0,0,8,9,4,10,3,2] [] [] t142484 = true := by
  decide +kernel
def t142483 : CertTree := (.branch false t176934 [(2,t176935),(7,t176936)])
theorem t142483_ok : checkTreeNode 11 72 11 [6,1,0,10,8,9,4,0,3,2] [] [] t142483 = true := by
  dsimp only [t142483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176934_ok,t176935_ok,t176936_ok]
  decide +kernel
def t142482 : CertTree := (.conflictDup 0 3 4 6)
theorem t142482_ok : checkTreeNode 11 72 11 [6,1,10,0,8,9,4,0,3,2] [] [] t142482 = true := by
  decide +kernel
def t142481 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142481_ok : checkTreeNode 11 72 11 [6,1,0,0,8,9,4,0,3,2] [10] [] t142481 = true := by
  decide +kernel
def t142480 : CertTree := (.conflictDup 3 5 6 9)
theorem t142480_ok : checkTreeNode 11 72 11 [6,1,0,9,8,0,4,10,3,2] [] [] t142480 = true := by
  decide +kernel
def t142479 : CertTree := (.branch false t176931 [(2,t176932),(7,t176933)])
theorem t142479_ok : checkTreeNode 11 72 11 [6,1,0,9,8,10,4,0,3,2] [] [] t142479 = true := by
  dsimp only [t142479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176931_ok,t176932_ok,t176933_ok]
  decide +kernel
def t142478 : CertTree := (.conflictDup 0 3 3 5)
theorem t142478_ok : checkTreeNode 11 72 11 [6,1,10,9,8,0,4,0,3,2] [] [] t142478 = true := by
  decide +kernel
def t142477 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142477_ok : checkTreeNode 11 72 11 [6,1,0,9,8,0,4,0,3,2] [10] [] t142477 = true := by
  decide +kernel
def t142476 : CertTree := (.branch false t176927 [(3,t176928),(5,t176929),(7,t176930)])
theorem t142476_ok : checkTreeNode 11 72 11 [6,1,9,0,8,0,4,0,3,2] [] [] t142476 = true := by
  dsimp only [t142476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176927_ok,t176928_ok,t176929_ok,t176930_ok]
  decide +kernel
def t142475 : CertTree := (.conflictDup 5 7 7 9)
theorem t142475_ok : checkTreeNode 11 72 11 [6,1,0,8,0,9,4,10,3,2] [] [] t142475 = true := by
  decide +kernel
def t142474 : CertTree := (.branch false t176924 [(2,t176925),(7,t176926)])
theorem t142474_ok : checkTreeNode 11 72 11 [6,1,0,8,10,9,4,0,3,2] [] [] t142474 = true := by
  dsimp only [t142474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176924_ok,t176925_ok,t176926_ok]
  decide +kernel
def t142473 : CertTree := (.advance 1 3 t176923)
theorem t142473_ok : checkTreeNode 11 72 11 [6,1,10,8,0,9,4,0,3,2] [] [] t142473 = true := by
  dsimp only [t142473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176923_ok]
  decide +kernel
def t142472 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142472_ok : checkTreeNode 11 72 11 [6,1,0,8,0,9,4,0,3,2] [10] [] t142472 = true := by
  decide +kernel
def t142471 : CertTree := (.conflictDup 3 5 6 9)
theorem t142471_ok : checkTreeNode 11 72 11 [6,1,0,8,9,0,4,10,3,2] [] [] t142471 = true := by
  decide +kernel
def t142470 : CertTree := (.branch false t176920 [(2,t176921),(7,t176922)])
theorem t142470_ok : checkTreeNode 11 72 11 [6,1,0,8,9,10,4,0,3,2] [] [] t142470 = true := by
  dsimp only [t142470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176920_ok,t176921_ok,t176922_ok]
  decide +kernel
def t142469 : CertTree := (.conflictDup 0 3 3 5)
theorem t142469_ok : checkTreeNode 11 72 11 [6,1,10,8,9,0,4,0,3,2] [] [] t142469 = true := by
  decide +kernel
def t142468 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142468_ok : checkTreeNode 11 72 11 [6,1,0,8,9,0,4,0,3,2] [10] [] t142468 = true := by
  decide +kernel
def t142467 : CertTree := (.branch false t176916 [(4,t176917),(5,t176918),(7,t176919)])
theorem t142467_ok : checkTreeNode 11 72 11 [6,1,9,8,0,0,4,0,3,2] [] [] t142467 = true := by
  dsimp only [t142467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176916_ok,t176917_ok,t176918_ok,t176919_ok]
  decide +kernel
def t142466 : CertTree := (.conflictDup 0 3 7 10)
theorem t142466_ok : checkTreeNode 11 72 11 [6,1,8,0,0,0,4,10,3,2] [] [] t142466 = true := by
  decide +kernel
def t142465 : CertTree := (.branch false t176912 [(3,t176913),(4,t176914),(7,t176915)])
theorem t142465_ok : checkTreeNode 11 72 11 [6,1,8,0,0,10,4,0,3,2] [] [] t142465 = true := by
  dsimp only [t142465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176912_ok,t176913_ok,t176914_ok,t176915_ok]
  decide +kernel
def t142464 : CertTree := (.branch false t176908 [(3,t176909),(5,t176910),(7,t176911)])
theorem t142464_ok : checkTreeNode 11 72 11 [6,1,8,0,10,0,4,0,3,2] [] [] t142464 = true := by
  dsimp only [t142464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176908_ok,t176909_ok,t176910_ok,t176911_ok]
  decide +kernel
def t142463 : CertTree := (.branch false t176904 [(4,t176905),(5,t176906),(7,t176907)])
theorem t142463_ok : checkTreeNode 11 72 11 [6,1,8,10,0,0,4,0,3,2] [] [] t142463 = true := by
  dsimp only [t142463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176904_ok,t176905_ok,t176906_ok,t176907_ok]
  decide +kernel
def t142462 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t142462_ok : checkTreeNode 11 72 11 [6,1,8,0,0,0,4,0,3,2] [10] [] t142462 = true := by
  decide +kernel
def t103050 : CertTree := (.conflictDup 3 5 7 10)
theorem t103050_ok : checkTreeNode 11 72 10 [0,1,0,6,8,7,4,9,3,2] [] [] t103050 = true := by
  decide +kernel
def t103049 : CertTree := (.conflictDup 2 4 4 6)
theorem t103049_ok : checkTreeNode 11 72 10 [0,1,9,6,8,7,4,0,3,2] [] [] t103049 = true := by
  decide +kernel
def t103048 : CertTree := (.advance 0 2 t142526)
theorem t103048_ok : checkTreeNode 11 72 10 [9,1,0,6,8,7,4,0,3,2] [] [] t103048 = true := by
  dsimp only [t103048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142526_ok]
  decide +kernel
def t103047 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t103047_ok : checkTreeNode 11 72 10 [0,1,0,6,8,7,4,0,3,2] [9] [] t103047 = true := by
  decide +kernel
def t103046 : CertTree := (.branch false t142522 [(2,t142523),(4,t142524),(7,t142525)])
theorem t103046_ok : checkTreeNode 11 72 10 [8,1,0,6,0,7,4,0,3,2] [] [] t103046 = true := by
  dsimp only [t103046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142522_ok,t142523_ok,t142524_ok,t142525_ok]
  decide +kernel
def t103045 : CertTree := (.conflictDup 5 7 7 9)
theorem t103045_ok : checkTreeNode 11 72 10 [0,1,0,6,7,8,4,9,3,2] [] [] t103045 = true := by
  decide +kernel
def t103044 : CertTree := (.conflictDup 2 4 4 6)
theorem t103044_ok : checkTreeNode 11 72 10 [0,1,9,6,7,8,4,0,3,2] [] [] t103044 = true := by
  decide +kernel
def t103043 : CertTree := (.advance 0 2 t142521)
theorem t103043_ok : checkTreeNode 11 72 10 [9,1,0,6,7,8,4,0,3,2] [] [] t103043 = true := by
  dsimp only [t103043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142521_ok]
  decide +kernel
def t103042 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t103042_ok : checkTreeNode 11 72 10 [0,1,0,6,7,8,4,0,3,2] [9] [] t103042 = true := by
  decide +kernel
def t103041 : CertTree := (.branch false t142517 [(2,t142518),(5,t142519),(7,t142520)])
theorem t103041_ok : checkTreeNode 11 72 10 [8,1,0,6,7,0,4,0,3,2] [] [] t103041 = true := by
  dsimp only [t103041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142517_ok,t142518_ok,t142519_ok,t142520_ok]
  decide +kernel
def t103040 : CertTree := (.dual 2 [(1,p 0x3cb14a40e18c4)] [])
theorem t103040_ok : checkTreeNode 11 72 10 [7,1,0,6,0,0,4,9,3,2] [] [] t103040 = true := by
  decide +kernel
def t103039 : CertTree := (.branch false t142513 [(2,t142514),(4,t142515),(7,t142516)])
theorem t103039_ok : checkTreeNode 11 72 10 [7,1,0,6,0,9,4,0,3,2] [] [] t103039 = true := by
  dsimp only [t103039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142513_ok,t142514_ok,t142515_ok,t142516_ok]
  decide +kernel
def t103038 : CertTree := (.branch false t142509 [(2,t142510),(5,t142511),(7,t142512)])
theorem t103038_ok : checkTreeNode 11 72 10 [7,1,0,6,9,0,4,0,3,2] [] [] t103038 = true := by
  dsimp only [t103038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142509_ok,t142510_ok,t142511_ok,t142512_ok]
  decide +kernel
def t103037 : CertTree := (.advance 1 3 t142508)
theorem t103037_ok : checkTreeNode 11 72 10 [7,1,9,6,0,0,4,0,3,2] [] [] t103037 = true := by
  dsimp only [t103037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142508_ok]
  decide +kernel
def t103036 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t103036_ok : checkTreeNode 11 72 10 [7,1,0,6,0,0,4,0,3,2] [9] [] t103036 = true := by
  decide +kernel
def t103035 : CertTree := (.conflictDup 5 7 7 9)
theorem t103035_ok : checkTreeNode 11 72 10 [0,1,6,0,0,8,4,9,3,2] [] [] t103035 = true := by
  decide +kernel
def t103034 : CertTree := (.branch false t142504 [(0,t142505),(3,t142506),(7,t142507)])
theorem t103034_ok : checkTreeNode 11 72 10 [0,1,6,0,9,8,4,0,3,2] [] [] t103034 = true := by
  dsimp only [t103034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142504_ok,t142505_ok,t142506_ok,t142507_ok]
  decide +kernel
def t103033 : CertTree := (.dual 9 [(1,p 0x2a520e29061e314814a30a5109),(2,p 0xa5285)] [])
theorem t103033_ok : checkTreeNode 11 72 10 [0,1,6,9,0,8,4,0,3,2] [] [] t103033 = true := by
  decide +kernel
def t103032 : CertTree := (.dual 10003 [(1429,p 0x15290710830f2c420c2104),(4285,p 0x162108)] [])
theorem t103032_ok : checkTreeNode 11 72 10 [9,1,6,0,0,8,4,0,3,2] [] [] t103032 = true := by
  decide +kernel
def t103031 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f18830a410b),(2,p 0x54a41c420c3cd1483084109),(2,p 0xa42068a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t103031_ok : checkTreeNode 11 72 10 [0,1,6,0,0,8,4,0,3,2] [9] [] t103031 = true := by
  decide +kernel
def t103030 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t103030_ok : checkTreeNode 11 72 10 [0,1,6,0,8,0,4,9,3,2] [] [] t103030 = true := by
  decide +kernel
def t103029 : CertTree := (.branch false t142500 [(0,t142501),(3,t142502),(7,t142503)])
theorem t103029_ok : checkTreeNode 11 72 10 [0,1,6,0,8,9,4,0,3,2] [] [] t103029 = true := by
  dsimp only [t103029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142500_ok,t142501_ok,t142502_ok,t142503_ok]
  decide +kernel
def t103028 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e6209),(666,p 0xa9483911cc50e6209),(4667,p 0x3)] [])
theorem t103028_ok : checkTreeNode 11 72 10 [0,1,6,9,8,0,4,0,3,2] [] [] t103028 = true := by
  decide +kernel
def t103027 : CertTree := (.advance 0 2 t142499)
theorem t103027_ok : checkTreeNode 11 72 10 [9,1,6,0,8,0,4,0,3,2] [] [] t103027 = true := by
  dsimp only [t103027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142499_ok]
  decide +kernel
def t103026 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t103026_ok : checkTreeNode 11 72 10 [0,1,6,0,8,0,4,0,3,2] [9] [] t103026 = true := by
  decide +kernel
def t103025 : CertTree := (.branch false t142494 [(3,t142495),(4,t142496),(5,t142497),(7,t142498)])
theorem t103025_ok : checkTreeNode 11 72 10 [8,1,6,0,0,0,4,0,3,2] [] [] t103025 = true := by
  dsimp only [t103025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142494_ok,t142495_ok,t142496_ok,t142497_ok,t142498_ok]
  decide +kernel
def t103024 : CertTree := (.conflictDup 5 7 7 9)
theorem t103024_ok : checkTreeNode 11 72 10 [6,1,0,0,0,8,4,9,3,2] [] [] t103024 = true := by
  decide +kernel
def t103023 : CertTree := (.branch false t142490 [(2,t142491),(3,t142492),(7,t142493)])
theorem t103023_ok : checkTreeNode 11 72 10 [6,1,0,0,9,8,4,0,3,2] [] [] t103023 = true := by
  dsimp only [t103023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142490_ok,t142491_ok,t142492_ok,t142493_ok]
  decide +kernel
def t103022 : CertTree := (.branch false t142486 [(2,t142487),(4,t142488),(7,t142489)])
theorem t103022_ok : checkTreeNode 11 72 10 [6,1,0,9,0,8,4,0,3,2] [] [] t103022 = true := by
  dsimp only [t103022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142486_ok,t142487_ok,t142488_ok,t142489_ok]
  decide +kernel
def t103021 : CertTree := (.advance 1 3 t142485)
theorem t103021_ok : checkTreeNode 11 72 10 [6,1,9,0,0,8,4,0,3,2] [] [] t103021 = true := by
  dsimp only [t103021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142485_ok]
  decide +kernel
def t103020 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t103020_ok : checkTreeNode 11 72 10 [6,1,0,0,0,8,4,0,3,2] [9] [] t103020 = true := by
  decide +kernel
def t103019 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t103019_ok : checkTreeNode 11 72 10 [6,1,0,0,8,0,4,9,3,2] [] [] t103019 = true := by
  decide +kernel
def t103018 : CertTree := (.branch false t142481 [(2,t142482),(3,t142483),(7,t142484)])
theorem t103018_ok : checkTreeNode 11 72 10 [6,1,0,0,8,9,4,0,3,2] [] [] t103018 = true := by
  dsimp only [t103018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142481_ok,t142482_ok,t142483_ok,t142484_ok]
  decide +kernel
def t103017 : CertTree := (.branch false t142477 [(2,t142478),(5,t142479),(7,t142480)])
theorem t103017_ok : checkTreeNode 11 72 10 [6,1,0,9,8,0,4,0,3,2] [] [] t103017 = true := by
  dsimp only [t103017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142477_ok,t142478_ok,t142479_ok,t142480_ok]
  decide +kernel
def t103016 : CertTree := (.advance 1 3 t142476)
theorem t103016_ok : checkTreeNode 11 72 10 [6,1,9,0,8,0,4,0,3,2] [] [] t103016 = true := by
  dsimp only [t103016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142476_ok]
  decide +kernel
def t103015 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t103015_ok : checkTreeNode 11 72 10 [6,1,0,0,8,0,4,0,3,2] [9] [] t103015 = true := by
  decide +kernel
def t103014 : CertTree := (.dual 2 [(1,p 0x3cb14a40e18c4)] [])
theorem t103014_ok : checkTreeNode 11 72 10 [6,1,0,8,0,0,4,9,3,2] [] [] t103014 = true := by
  decide +kernel
def t103013 : CertTree := (.branch false t142472 [(2,t142473),(4,t142474),(7,t142475)])
theorem t103013_ok : checkTreeNode 11 72 10 [6,1,0,8,0,9,4,0,3,2] [] [] t103013 = true := by
  dsimp only [t103013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142472_ok,t142473_ok,t142474_ok,t142475_ok]
  decide +kernel
def t103012 : CertTree := (.branch false t142468 [(2,t142469),(5,t142470),(7,t142471)])
theorem t103012_ok : checkTreeNode 11 72 10 [6,1,0,8,9,0,4,0,3,2] [] [] t103012 = true := by
  dsimp only [t103012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142468_ok,t142469_ok,t142470_ok,t142471_ok]
  decide +kernel
def t103011 : CertTree := (.advance 1 3 t142467)
theorem t103011_ok : checkTreeNode 11 72 10 [6,1,9,8,0,0,4,0,3,2] [] [] t103011 = true := by
  dsimp only [t103011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142467_ok]
  decide +kernel
def t103010 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t103010_ok : checkTreeNode 11 72 10 [6,1,0,8,0,0,4,0,3,2] [9] [] t103010 = true := by
  decide +kernel
def t103009 : CertTree := (.branch false t142462 [(3,t142463),(4,t142464),(5,t142465),(7,t142466)])
theorem t103009_ok : checkTreeNode 11 72 10 [6,1,8,0,0,0,4,0,3,2] [] [] t103009 = true := by
  dsimp only [t103009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142462_ok,t142463_ok,t142464_ok,t142465_ok,t142466_ok]
  decide +kernel
def t63779 : CertTree := (.conflictDup 5 7 7 9)
theorem t63779_ok : checkTreeNode 11 72 9 [0,1,0,6,0,7,4,8,3,2] [] [] t63779 = true := by
  decide +kernel
def t63778 : CertTree := (.branch false t103047 [(0,t103048),(2,t103049),(7,t103050)])
theorem t63778_ok : checkTreeNode 11 72 9 [0,1,0,6,8,7,4,0,3,2] [] [] t63778 = true := by
  dsimp only [t63778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103047_ok,t103048_ok,t103049_ok,t103050_ok]
  decide +kernel
def t63777 : CertTree := (.dual 16 [(1,p 0x2a520e29061e394818a30c5109),(1,p 0x15290710830f18a40a5189),(4,p 0x5)] [])
theorem t63777_ok : checkTreeNode 11 72 9 [0,1,8,6,0,7,4,0,3,2] [] [] t63777 = true := by
  decide +kernel
def t63776 : CertTree := (.advance 0 2 t103046)
theorem t63776_ok : checkTreeNode 11 72 9 [8,1,0,6,0,7,4,0,3,2] [] [] t63776 = true := by
  dsimp only [t63776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103046_ok]
  decide +kernel
def t63775 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63775_ok : checkTreeNode 11 72 9 [0,1,0,6,0,7,4,0,3,2] [8] [] t63775 = true := by
  decide +kernel
def t63774 : CertTree := (.conflictDup 3 5 7 10)
theorem t63774_ok : checkTreeNode 11 72 9 [0,1,0,6,7,0,4,8,3,2] [] [] t63774 = true := by
  decide +kernel
def t63773 : CertTree := (.branch false t103042 [(0,t103043),(2,t103044),(7,t103045)])
theorem t63773_ok : checkTreeNode 11 72 9 [0,1,0,6,7,8,4,0,3,2] [] [] t63773 = true := by
  dsimp only [t63773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103042_ok,t103043_ok,t103044_ok,t103045_ok]
  decide +kernel
def t63772 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e6209),(666,p 0xa9483911cc50e6209),(4667,p 0x3)] [])
theorem t63772_ok : checkTreeNode 11 72 9 [0,1,8,6,7,0,4,0,3,2] [] [] t63772 = true := by
  decide +kernel
def t63771 : CertTree := (.advance 0 2 t103041)
theorem t63771_ok : checkTreeNode 11 72 9 [8,1,0,6,7,0,4,0,3,2] [] [] t63771 = true := by
  dsimp only [t63771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103041_ok]
  decide +kernel
def t63770 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63770_ok : checkTreeNode 11 72 9 [0,1,0,6,7,0,4,0,3,2] [8] [] t63770 = true := by
  decide +kernel
def t63769 : CertTree := (.branch false t103036 [(2,t103037),(4,t103038),(5,t103039),(7,t103040)])
theorem t63769_ok : checkTreeNode 11 72 9 [7,1,0,6,0,0,4,0,3,2] [] [] t63769 = true := by
  dsimp only [t63769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103036_ok,t103037_ok,t103038_ok,t103039_ok,t103040_ok]
  decide +kernel
def t63768 : CertTree := (.dual 30 [(1,p 0x1544f18830a410b),(2,p 0x113cd1483084109),(2,p 0x1e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t63768_ok : checkTreeNode 11 72 9 [0,1,6,0,0,0,4,8,3,2] [] [] t63768 = true := by
  decide +kernel
def t63767 : CertTree := (.branch false t103031 [(0,t103032),(3,t103033),(4,t103034),(7,t103035)])
theorem t63767_ok : checkTreeNode 11 72 9 [0,1,6,0,0,8,4,0,3,2] [] [] t63767 = true := by
  dsimp only [t63767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103031_ok,t103032_ok,t103033_ok,t103034_ok,t103035_ok]
  decide +kernel
def t63766 : CertTree := (.branch false t103026 [(0,t103027),(3,t103028),(5,t103029),(7,t103030)])
theorem t63766_ok : checkTreeNode 11 72 9 [0,1,6,0,8,0,4,0,3,2] [] [] t63766 = true := by
  dsimp only [t63766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103026_ok,t103027_ok,t103028_ok,t103029_ok,t103030_ok]
  decide +kernel
def t63765 : CertTree := (.dual 10003 [(455,p 0x54a41c99e314814a30a5109),(909,p 0x54a41c89e294814a30a5109),(1363,p 0x68a5285),(909,p 0xc6305)] [])
theorem t63765_ok : checkTreeNode 11 72 9 [0,1,6,8,0,0,4,0,3,2] [] [] t63765 = true := by
  decide +kernel
def t63764 : CertTree := (.advance 0 2 t103025)
theorem t63764_ok : checkTreeNode 11 72 9 [8,1,6,0,0,0,4,0,3,2] [] [] t63764 = true := by
  dsimp only [t63764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103025_ok]
  decide +kernel
def t63763 : CertTree := (.dual 30 [(1,p 0xa94839544f18830a410b),(2,p 0xa9483913cd1483084109),(2,p 0x29081e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t63763_ok : checkTreeNode 11 72 9 [0,1,6,0,0,0,4,0,3,2] [8] [] t63763 = true := by
  decide +kernel
def t63762 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t63762_ok : checkTreeNode 11 72 9 [6,1,0,0,0,0,4,8,3,2] [] [] t63762 = true := by
  decide +kernel
def t63761 : CertTree := (.branch false t103020 [(2,t103021),(3,t103022),(4,t103023),(7,t103024)])
theorem t63761_ok : checkTreeNode 11 72 9 [6,1,0,0,0,8,4,0,3,2] [] [] t63761 = true := by
  dsimp only [t63761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103020_ok,t103021_ok,t103022_ok,t103023_ok,t103024_ok]
  decide +kernel
def t63760 : CertTree := (.branch false t103015 [(2,t103016),(3,t103017),(5,t103018),(7,t103019)])
theorem t63760_ok : checkTreeNode 11 72 9 [6,1,0,0,8,0,4,0,3,2] [] [] t63760 = true := by
  dsimp only [t63760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103015_ok,t103016_ok,t103017_ok,t103018_ok,t103019_ok]
  decide +kernel
def t63759 : CertTree := (.branch false t103010 [(2,t103011),(4,t103012),(5,t103013),(7,t103014)])
theorem t63759_ok : checkTreeNode 11 72 9 [6,1,0,8,0,0,4,0,3,2] [] [] t63759 = true := by
  dsimp only [t63759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103010_ok,t103011_ok,t103012_ok,t103013_ok,t103014_ok]
  decide +kernel
def t63758 : CertTree := (.advance 1 3 t103009)
theorem t63758_ok : checkTreeNode 11 72 9 [6,1,8,0,0,0,4,0,3,2] [] [] t63758 = true := by
  dsimp only [t63758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103009_ok]
  decide +kernel
def t63757 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t63757_ok : checkTreeNode 11 72 9 [6,1,0,0,0,0,4,0,3,2] [8] [] t63757 = true := by
  decide +kernel
def t32529 : CertTree := (.dual 4 [(1,p 0x112c52904883105),(1,p 0x68a5285)] [])
theorem t32529_ok : checkTreeNode 11 72 8 [0,1,0,6,0,0,4,7,3,2] [] [] t32529 = true := by
  decide +kernel
def t32528 : CertTree := (.branch false t63775 [(0,t63776),(2,t63777),(4,t63778),(7,t63779)])
theorem t32528_ok : checkTreeNode 11 72 8 [0,1,0,6,0,7,4,0,3,2] [] [] t32528 = true := by
  dsimp only [t32528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63775_ok,t63776_ok,t63777_ok,t63778_ok,t63779_ok]
  decide +kernel
def t32527 : CertTree := (.branch false t63770 [(0,t63771),(2,t63772),(5,t63773),(7,t63774)])
theorem t32527_ok : checkTreeNode 11 72 8 [0,1,0,6,7,0,4,0,3,2] [] [] t32527 = true := by
  dsimp only [t32527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63770_ok,t63771_ok,t63772_ok,t63773_ok,t63774_ok]
  decide +kernel
def t32526 : CertTree := (.dual 10002 [(1071,p 0x54a41c79e314814a30a5109),(358,p 0x1529071e68a5209),(1428,p 0x842078a5285),(714,p 0xc6305)] [])
theorem t32526_ok : checkTreeNode 11 72 8 [0,1,7,6,0,0,4,0,3,2] [] [] t32526 = true := by
  decide +kernel
def t32525 : CertTree := (.advance 0 2 t63769)
theorem t32525_ok : checkTreeNode 11 72 8 [7,1,0,6,0,0,4,0,3,2] [] [] t32525 = true := by
  dsimp only [t32525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63769_ok]
  decide +kernel
def t32524 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t32524_ok : checkTreeNode 11 72 8 [0,1,0,6,0,0,4,0,3,2] [7] [] t32524 = true := by
  decide +kernel
def t32523 : CertTree := (.branch false t63763 [(0,t63764),(3,t63765),(4,t63766),(5,t63767),(7,t63768)])
theorem t32523_ok : checkTreeNode 11 72 8 [0,1,6,0,0,0,4,0,3,2] [] [] t32523 = true := by
  dsimp only [t32523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63763_ok,t63764_ok,t63765_ok,t63766_ok,t63767_ok,t63768_ok]
  decide +kernel
def t32522 : CertTree := (.branch false t63757 [(2,t63758),(3,t63759),(4,t63760),(5,t63761),(7,t63762)])
theorem t32522_ok : checkTreeNode 11 72 8 [6,1,0,0,0,0,4,0,3,2] [] [] t32522 = true := by
  dsimp only [t32522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63757_ok,t63758_ok,t63759_ok,t63760_ok,t63761_ok,t63762_ok]
  decide +kernel
def t13796 : CertTree := (.branch false t32524 [(0,t32525),(2,t32526),(4,t32527),(5,t32528),(7,t32529)])
theorem t13796_ok : checkTreeNode 11 72 7 [0,1,0,6,0,0,4,0,3,2] [] [] t13796 = true := by
  dsimp only [t13796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32524_ok,t32525_ok,t32526_ok,t32527_ok,t32528_ok,t32529_ok]
  decide +kernel
def t13795 : CertTree := (.advance 1 3 t32523)
theorem t13795_ok : checkTreeNode 11 72 7 [0,1,6,0,0,0,4,0,3,2] [] [] t13795 = true := by
  dsimp only [t13795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32523_ok]
  decide +kernel
def t13794 : CertTree := (.advance 0 2 t32522)
theorem t13794_ok : checkTreeNode 11 72 7 [6,1,0,0,0,0,4,0,3,2] [] [] t13794 = true := by
  dsimp only [t13794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32522_ok]
  decide +kernel
def t13793 : CertTree := (.dual 30 [(1,p 0x1529072a89e68a310b),(2,p 0x1529072279a5883109),(2,p 0x29081e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t13793_ok : checkTreeNode 11 72 7 [0,1,0,0,0,0,4,0,3,2] [6] [] t13793 = true := by
  decide +kernel
end Pure11L72
