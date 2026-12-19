import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230141 : CertTree := (.conflictDup 3 5 7 10)
theorem t230141_ok : checkTreeNode 11 72 18 [1,9,6,14,8,4,7,17,3,2] [13] [] t230141 = true := by
  decide +kernel
def t230140 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230140_ok : checkTreeNode 11 72 18 [1,9,6,14,8,4,7,0,3,2] [17,13] [] t230140 = true := by
  decide +kernel
def t230139 : CertTree := (.conflictDup 2 4 7 9)
theorem t230139_ok : checkTreeNode 11 72 18 [1,9,6,14,7,4,8,17,3,2] [13] [] t230139 = true := by
  decide +kernel
def t230138 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230138_ok : checkTreeNode 11 72 18 [1,9,6,14,7,4,8,0,3,2] [17,13] [] t230138 = true := by
  decide +kernel
def t230137 : CertTree := (.conflictDup 1 4 7 10)
theorem t230137_ok : checkTreeNode 11 72 18 [1,9,6,7,14,4,8,17,3,2] [11] [] t230137 = true := by
  decide +kernel
def t230136 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230136_ok : checkTreeNode 11 72 18 [1,9,6,7,14,4,8,0,3,2] [17,11] [] t230136 = true := by
  decide +kernel
def t229361 : CertTree := (.branch false t230140 [(7,t230141)])
theorem t229361_ok : checkTreeNode 11 72 17 [1,9,6,14,8,4,7,0,3,2] [13] [] t229361 = true := by
  dsimp only [t229361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230140_ok,t230141_ok]
  decide +kernel
def t229360 : CertTree := (.branch false t230138 [(7,t230139)])
theorem t229360_ok : checkTreeNode 11 72 17 [1,9,6,14,7,4,8,0,3,2] [13] [] t229360 = true := by
  dsimp only [t229360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230138_ok,t230139_ok]
  decide +kernel
def t229359 : CertTree := (.branch false t230136 [(7,t230137)])
theorem t229359_ok : checkTreeNode 11 72 17 [1,9,6,7,14,4,8,0,3,2] [11] [] t229359 = true := by
  dsimp only [t229359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230136_ok,t230137_ok]
  decide +kernel
def t227414 : CertTree := (.advance 0 3 t229361)
theorem t227414_ok : checkTreeNode 11 72 16 [1,9,6,14,8,4,7,0,3,2] [13] [] t227414 = true := by
  dsimp only [t227414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229361_ok]
  decide +kernel
def t227413 : CertTree := (.advance 0 3 t229360)
theorem t227413_ok : checkTreeNode 11 72 16 [1,9,6,14,7,4,8,0,3,2] [13] [] t227413 = true := by
  dsimp only [t227413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229360_ok]
  decide +kernel
def t227412 : CertTree := (.advance 0 3 t229359)
theorem t227412_ok : checkTreeNode 11 72 16 [1,9,6,7,14,4,8,0,3,2] [11] [] t227412 = true := by
  dsimp only [t227412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229359_ok]
  decide +kernel
def t223780 : CertTree := (.conflictDup 4 7 7 10)
theorem t223780_ok : checkTreeNode 11 72 15 [1,9,6,0,8,4,7,14,3,2] [13] [] t223780 = true := by
  decide +kernel
def t223779 : CertTree := (.advance 1 3 t227414)
theorem t223779_ok : checkTreeNode 11 72 15 [1,9,6,14,8,4,7,0,3,2] [13] [] t223779 = true := by
  dsimp only [t223779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227414_ok]
  decide +kernel
def t223778 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223778_ok : checkTreeNode 11 72 15 [1,9,6,0,8,4,7,0,3,2] [14,13] [] t223778 = true := by
  decide +kernel
def t223777 : CertTree := (.conflictDup 4 7 7 10)
theorem t223777_ok : checkTreeNode 11 72 15 [1,9,6,0,7,4,8,14,3,2] [13] [] t223777 = true := by
  decide +kernel
def t223776 : CertTree := (.advance 1 3 t227413)
theorem t223776_ok : checkTreeNode 11 72 15 [1,9,6,14,7,4,8,0,3,2] [13] [] t223776 = true := by
  dsimp only [t223776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227413_ok]
  decide +kernel
def t223775 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223775_ok : checkTreeNode 11 72 15 [1,9,6,0,7,4,8,0,3,2] [14,13] [] t223775 = true := by
  decide +kernel
def t223774 : CertTree := (.conflictDup 1 4 6 8)
theorem t223774_ok : checkTreeNode 11 72 15 [1,9,6,7,0,4,8,14,3,2] [11] [] t223774 = true := by
  decide +kernel
def t223773 : CertTree := (.advance 1 3 t227412)
theorem t223773_ok : checkTreeNode 11 72 15 [1,9,6,7,14,4,8,0,3,2] [11] [] t223773 = true := by
  dsimp only [t223773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227412_ok]
  decide +kernel
def t223772 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t223772_ok : checkTreeNode 11 72 15 [1,9,6,7,0,4,8,0,3,2] [14,11] [] t223772 = true := by
  decide +kernel
def t215128 : CertTree := (.conflictDup 1 4 6 10)
theorem t215128_ok : checkTreeNode 11 72 14 [1,8,6,11,0,4,13,7,3,2] [] [] t215128 = true := by
  decide +kernel
def t215127 : CertTree := (.conflictDup 2 4 4 6)
theorem t215127_ok : checkTreeNode 11 72 14 [1,8,6,11,13,4,0,7,3,2] [] [] t215127 = true := by
  decide +kernel
def t215126 : CertTree := (.dual 2 [(1,p 0x739c318a),(1,p 0x39ce)] [])
theorem t215126_ok : checkTreeNode 11 72 14 [1,8,6,11,0,4,0,7,3,2] [13] [] t215126 = true := by
  decide +kernel
def t215125 : CertTree := (.conflictDup 0 3 7 9)
theorem t215125_ok : checkTreeNode 11 72 14 [1,9,6,0,8,4,7,13,3,2] [] [] t215125 = true := by
  decide +kernel
def t215124 : CertTree := (.conflictDup 2 4 4 7)
theorem t215124_ok : checkTreeNode 11 72 14 [1,9,6,13,8,4,7,0,3,2] [] [] t215124 = true := by
  decide +kernel
def t215123 : CertTree := (.branch false t223778 [(3,t223779),(7,t223780)])
theorem t215123_ok : checkTreeNode 11 72 14 [1,9,6,0,8,4,7,0,3,2] [13] [] t215123 = true := by
  dsimp only [t215123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223778_ok,t223779_ok,t223780_ok]
  decide +kernel
def t215122 : CertTree := (.conflictDup 0 3 7 9)
theorem t215122_ok : checkTreeNode 11 72 14 [1,9,6,8,0,4,7,13,3,2] [12] [] t215122 = true := by
  decide +kernel
def t215121 : CertTree := (.conflictDup 0 4 4 7)
theorem t215121_ok : checkTreeNode 11 72 14 [1,9,6,8,13,4,7,0,3,2] [12] [] t215121 = true := by
  decide +kernel
def t215120 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215120_ok : checkTreeNode 11 72 14 [1,9,6,8,0,4,7,0,3,2] [13,12] [] t215120 = true := by
  decide +kernel
def t215119 : CertTree := (.conflictDup 2 4 7 9)
theorem t215119_ok : checkTreeNode 11 72 14 [1,8,6,10,0,4,7,13,3,2] [12] [] t215119 = true := by
  decide +kernel
def t215118 : CertTree := (.conflictDup 1 4 4 7)
theorem t215118_ok : checkTreeNode 11 72 14 [1,8,6,10,13,4,7,0,3,2] [12] [] t215118 = true := by
  decide +kernel
def t215117 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215117_ok : checkTreeNode 11 72 14 [1,8,6,10,0,4,7,0,3,2] [13,12] [] t215117 = true := by
  decide +kernel
def t215116 : CertTree := (.conflictDup 0 3 7 9)
theorem t215116_ok : checkTreeNode 11 72 14 [1,9,6,0,7,4,8,13,3,2] [] [] t215116 = true := by
  decide +kernel
def t215115 : CertTree := (.conflictDup 2 4 4 7)
theorem t215115_ok : checkTreeNode 11 72 14 [1,9,6,13,7,4,8,0,3,2] [] [] t215115 = true := by
  decide +kernel
def t215114 : CertTree := (.branch false t223775 [(3,t223776),(7,t223777)])
theorem t215114_ok : checkTreeNode 11 72 14 [1,9,6,0,7,4,8,0,3,2] [13] [] t215114 = true := by
  dsimp only [t215114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223775_ok,t223776_ok,t223777_ok]
  decide +kernel
def t215113 : CertTree := (.branch false t223772 [(4,t223773),(7,t223774)])
theorem t215113_ok : checkTreeNode 11 72 14 [1,9,6,7,0,4,8,0,3,2] [11] [] t215113 = true := by
  dsimp only [t215113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223772_ok,t223773_ok,t223774_ok]
  decide +kernel
def t197309 : CertTree := (.branch false t215126 [(4,t215127),(6,t215128)])
theorem t197309_ok : checkTreeNode 11 72 13 [1,8,6,11,0,4,0,7,3,2] [] [] t197309 = true := by
  dsimp only [t197309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215126_ok,t215127_ok,t215128_ok]
  decide +kernel
def t197308 : CertTree := (.branch false t215123 [(3,t215124),(7,t215125)])
theorem t197308_ok : checkTreeNode 11 72 13 [1,9,6,0,8,4,7,0,3,2] [] [] t197308 = true := by
  dsimp only [t197308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215123_ok,t215124_ok,t215125_ok]
  decide +kernel
def t197307 : CertTree := (.conflictDup 1 3 7 9)
theorem t197307_ok : checkTreeNode 11 72 13 [1,9,6,8,0,4,7,12,3,2] [] [] t197307 = true := by
  decide +kernel
def t197306 : CertTree := (.conflictDup 1 4 4 7)
theorem t197306_ok : checkTreeNode 11 72 13 [1,9,6,8,12,4,7,0,3,2] [] [] t197306 = true := by
  decide +kernel
def t197305 : CertTree := (.branch false t215120 [(4,t215121),(7,t215122)])
theorem t197305_ok : checkTreeNode 11 72 13 [1,9,6,8,0,4,7,0,3,2] [12] [] t197305 = true := by
  dsimp only [t197305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215120_ok,t215121_ok,t215122_ok]
  decide +kernel
def t197304 : CertTree := (.conflictDup 0 3 7 9)
theorem t197304_ok : checkTreeNode 11 72 13 [1,8,6,10,0,4,7,12,3,2] [] [] t197304 = true := by
  decide +kernel
def t197303 : CertTree := (.conflictDup 2 4 4 6)
theorem t197303_ok : checkTreeNode 11 72 13 [1,8,6,10,12,4,7,0,3,2] [] [] t197303 = true := by
  decide +kernel
def t197302 : CertTree := (.branch false t215117 [(4,t215118),(7,t215119)])
theorem t197302_ok : checkTreeNode 11 72 13 [1,8,6,10,0,4,7,0,3,2] [12] [] t197302 = true := by
  dsimp only [t197302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215117_ok,t215118_ok,t215119_ok]
  decide +kernel
def t197301 : CertTree := (.branch false t215114 [(3,t215115),(7,t215116)])
theorem t197301_ok : checkTreeNode 11 72 13 [1,9,6,0,7,4,8,0,3,2] [] [] t197301 = true := by
  dsimp only [t197301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215114_ok,t215115_ok,t215116_ok]
  decide +kernel
def t197300 : CertTree := (.conflictDup 3 5 7 10)
theorem t197300_ok : checkTreeNode 11 72 13 [1,8,6,10,7,4,0,12,3,2] [] [] t197300 = true := by
  decide +kernel
def t197299 : CertTree := (.conflictDup 2 4 5 7)
theorem t197299_ok : checkTreeNode 11 72 13 [1,8,6,10,7,4,12,0,3,2] [] [] t197299 = true := by
  decide +kernel
def t197298 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t197298_ok : checkTreeNode 11 72 13 [1,8,6,10,7,4,0,0,3,2] [12] [] t197298 = true := by
  decide +kernel
def t197297 : CertTree := (.advance 2 4 t215113)
theorem t197297_ok : checkTreeNode 11 72 13 [1,9,6,7,0,4,8,0,3,2] [11] [] t197297 = true := by
  dsimp only [t197297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215113_ok]
  decide +kernel
def t169037 : CertTree := (.conflictDup 3 5 6 9)
theorem t169037_ok : checkTreeNode 11 72 12 [1,0,6,8,11,4,9,7,3,2] [] [] t169037 = true := by
  decide +kernel
def t169036 : CertTree := (.conflictDup 0 2 7 10)
theorem t169036_ok : checkTreeNode 11 72 12 [1,11,6,8,0,4,9,7,3,2] [] [] t169036 = true := by
  decide +kernel
def t169035 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t169035_ok : checkTreeNode 11 72 12 [1,0,6,8,0,4,9,7,3,2] [11] [] t169035 = true := by
  decide +kernel
def t169034 : CertTree := (.conflictDup 2 5 6 10)
theorem t169034_ok : checkTreeNode 11 72 12 [1,0,6,8,9,4,11,7,3,2] [] [] t169034 = true := by
  decide +kernel
def t169033 : CertTree := (.conflictDup 0 2 7 10)
theorem t169033_ok : checkTreeNode 11 72 12 [1,11,6,8,9,4,0,7,3,2] [] [] t169033 = true := by
  decide +kernel
def t169032 : CertTree := (.dual 16 [(1,p 0x2a51cc24e5122082),(5,p 0x1ce70a1082)] [])
theorem t169032_ok : checkTreeNode 11 72 12 [1,0,6,8,9,4,0,7,3,2] [11] [] t169032 = true := by
  decide +kernel
def t169031 : CertTree := (.conflictDup 0 3 5 7)
theorem t169031_ok : checkTreeNode 11 72 12 [1,8,6,0,0,4,11,7,3,2] [] [] t169031 = true := by
  decide +kernel
def t169030 : CertTree := (.conflictDup 0 3 4 6)
theorem t169030_ok : checkTreeNode 11 72 12 [1,8,6,0,11,4,0,7,3,2] [] [] t169030 = true := by
  decide +kernel
def t169029 : CertTree := (.advance 7 10 t197309)
theorem t169029_ok : checkTreeNode 11 72 12 [1,8,6,11,0,4,0,7,3,2] [] [] t169029 = true := by
  dsimp only [t169029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197309_ok]
  decide +kernel
def t169028 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169028_ok : checkTreeNode 11 72 12 [1,8,6,0,0,4,0,7,3,2] [11] [] t169028 = true := by
  decide +kernel
def t169027 : CertTree := (.advance 4 6 t197308)
theorem t169027_ok : checkTreeNode 11 72 12 [1,9,6,0,8,4,7,0,3,2] [] [] t169027 = true := by
  dsimp only [t169027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197308_ok]
  decide +kernel
def t169026 : CertTree := (.branch false t197305 [(4,t197306),(7,t197307)])
theorem t169026_ok : checkTreeNode 11 72 12 [1,9,6,8,0,4,7,0,3,2] [] [] t169026 = true := by
  dsimp only [t169026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197305_ok,t197306_ok,t197307_ok]
  decide +kernel
def t169025 : CertTree := (.branch false t197302 [(4,t197303),(7,t197304)])
theorem t169025_ok : checkTreeNode 11 72 12 [1,8,6,10,0,4,7,0,3,2] [] [] t169025 = true := by
  dsimp only [t169025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197302_ok,t197303_ok,t197304_ok]
  decide +kernel
def t169024 : CertTree := (.advance 5 7 t197301)
theorem t169024_ok : checkTreeNode 11 72 12 [1,9,6,0,7,4,8,0,3,2] [] [] t169024 = true := by
  dsimp only [t169024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197301_ok]
  decide +kernel
def t169023 : CertTree := (.branch false t197298 [(6,t197299),(7,t197300)])
theorem t169023_ok : checkTreeNode 11 72 12 [1,8,6,10,7,4,0,0,3,2] [] [] t169023 = true := by
  dsimp only [t169023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197298_ok,t197299_ok,t197300_ok]
  decide +kernel
def t169022 : CertTree := (.conflictDup 0 3 7 10)
theorem t169022_ok : checkTreeNode 11 72 12 [1,9,6,7,0,4,8,11,3,2] [] [] t169022 = true := by
  decide +kernel
def t169021 : CertTree := (.conflictDup 0 4 4 7)
theorem t169021_ok : checkTreeNode 11 72 12 [1,9,6,7,11,4,8,0,3,2] [] [] t169021 = true := by
  decide +kernel
def t169020 : CertTree := (.advance 5 7 t197297)
theorem t169020_ok : checkTreeNode 11 72 12 [1,9,6,7,0,4,8,0,3,2] [11] [] t169020 = true := by
  dsimp only [t169020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197297_ok]
  decide +kernel
def t132389 : CertTree := (.branch false t169035 [(1,t169036),(4,t169037)])
theorem t132389_ok : checkTreeNode 11 72 11 [1,0,6,8,0,4,9,7,3,2] [] [] t132389 = true := by
  dsimp only [t132389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169035_ok,t169036_ok,t169037_ok]
  decide +kernel
def t132388 : CertTree := (.branch false t169032 [(1,t169033),(6,t169034)])
theorem t132388_ok : checkTreeNode 11 72 11 [1,0,6,8,9,4,0,7,3,2] [] [] t132388 = true := by
  dsimp only [t132388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169032_ok,t169033_ok,t169034_ok]
  decide +kernel
def t132387 : CertTree := (.branch false t169028 [(3,t169029),(4,t169030),(6,t169031)])
theorem t132387_ok : checkTreeNode 11 72 11 [1,8,6,0,0,4,0,7,3,2] [] [] t132387 = true := by
  dsimp only [t132387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169028_ok,t169029_ok,t169030_ok,t169031_ok]
  decide +kernel
def t132386 : CertTree := (.conflictDup 2 4 7 10)
theorem t132386_ok : checkTreeNode 11 72 11 [1,0,6,9,8,4,7,10,3,2] [] [] t132386 = true := by
  decide +kernel
def t132385 : CertTree := (.conflictDup 0 2 5 7)
theorem t132385_ok : checkTreeNode 11 72 11 [1,10,6,9,8,4,7,0,3,2] [] [] t132385 = true := by
  decide +kernel
def t132384 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132384_ok : checkTreeNode 11 72 11 [1,0,6,9,8,4,7,0,3,2] [10] [] t132384 = true := by
  decide +kernel
def t132383 : CertTree := (.advance 5 7 t169027)
theorem t132383_ok : checkTreeNode 11 72 11 [1,9,6,0,8,4,7,0,3,2] [] [] t132383 = true := by
  dsimp only [t132383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169027_ok]
  decide +kernel
def t132382 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t132382_ok : checkTreeNode 11 72 11 [1,0,6,0,8,4,7,10,3,2] [9] [] t132382 = true := by
  decide +kernel
def t132381 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132381_ok : checkTreeNode 11 72 11 [1,0,6,10,8,4,7,0,3,2] [9] [] t132381 = true := by
  decide +kernel
def t132380 : CertTree := (.conflictDup 0 2 5 7)
theorem t132380_ok : checkTreeNode 11 72 11 [1,10,6,0,8,4,7,0,3,2] [9] [] t132380 = true := by
  decide +kernel
def t132379 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132379_ok : checkTreeNode 11 72 11 [1,0,6,0,8,4,7,0,3,2] [10,9] [] t132379 = true := by
  decide +kernel
def t132378 : CertTree := (.conflictDup 4 6 7 9)
theorem t132378_ok : checkTreeNode 11 72 11 [1,0,6,8,9,4,7,10,3,2] [] [] t132378 = true := by
  decide +kernel
def t132377 : CertTree := (.conflictDup 0 2 5 7)
theorem t132377_ok : checkTreeNode 11 72 11 [1,10,6,8,9,4,7,0,3,2] [] [] t132377 = true := by
  decide +kernel
def t132376 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132376_ok : checkTreeNode 11 72 11 [1,0,6,8,9,4,7,0,3,2] [10] [] t132376 = true := by
  decide +kernel
def t132375 : CertTree := (.advance 5 7 t169026)
theorem t132375_ok : checkTreeNode 11 72 11 [1,9,6,8,0,4,7,0,3,2] [] [] t132375 = true := by
  dsimp only [t132375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169026_ok]
  decide +kernel
def t132374 : CertTree := (.conflictDup 0 3 7 10)
theorem t132374_ok : checkTreeNode 11 72 11 [1,8,6,0,0,4,7,10,3,2] [] [] t132374 = true := by
  decide +kernel
def t132373 : CertTree := (.conflictDup 1 3 4 6)
theorem t132373_ok : checkTreeNode 11 72 11 [1,8,6,0,10,4,7,0,3,2] [] [] t132373 = true := by
  decide +kernel
def t132372 : CertTree := (.advance 5 7 t169025)
theorem t132372_ok : checkTreeNode 11 72 11 [1,8,6,10,0,4,7,0,3,2] [] [] t132372 = true := by
  dsimp only [t132372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169025_ok]
  decide +kernel
def t132371 : CertTree := (.dual 10000 [(3333,p 0xa4206922106),(3334,p 0x162108)] [])
theorem t132371_ok : checkTreeNode 11 72 11 [1,8,6,0,0,4,7,0,3,2] [10] [] t132371 = true := by
  decide +kernel
def t132370 : CertTree := (.conflictDup 2 4 7 10)
theorem t132370_ok : checkTreeNode 11 72 11 [1,0,6,9,7,4,8,10,3,2] [] [] t132370 = true := by
  decide +kernel
def t132369 : CertTree := (.conflictDup 0 2 4 6)
theorem t132369_ok : checkTreeNode 11 72 11 [1,10,6,9,7,4,8,0,3,2] [] [] t132369 = true := by
  decide +kernel
def t132368 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132368_ok : checkTreeNode 11 72 11 [1,0,6,9,7,4,8,0,3,2] [10] [] t132368 = true := by
  decide +kernel
def t132367 : CertTree := (.advance 4 6 t169024)
theorem t132367_ok : checkTreeNode 11 72 11 [1,9,6,0,7,4,8,0,3,2] [] [] t132367 = true := by
  dsimp only [t132367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169024_ok]
  decide +kernel
def t132366 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t132366_ok : checkTreeNode 11 72 11 [1,0,6,0,7,4,8,10,3,2] [9] [] t132366 = true := by
  decide +kernel
def t132365 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132365_ok : checkTreeNode 11 72 11 [1,0,6,10,7,4,8,0,3,2] [9] [] t132365 = true := by
  decide +kernel
def t132364 : CertTree := (.conflictDup 0 2 4 6)
theorem t132364_ok : checkTreeNode 11 72 11 [1,10,6,0,7,4,8,0,3,2] [9] [] t132364 = true := by
  decide +kernel
def t132363 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132363_ok : checkTreeNode 11 72 11 [1,0,6,0,7,4,8,0,3,2] [10,9] [] t132363 = true := by
  decide +kernel
def t132362 : CertTree := (.conflictDup 3 5 7 10)
theorem t132362_ok : checkTreeNode 11 72 11 [1,0,6,8,7,4,9,10,3,2] [] [] t132362 = true := by
  decide +kernel
def t132361 : CertTree := (.conflictDup 0 2 4 6)
theorem t132361_ok : checkTreeNode 11 72 11 [1,10,6,8,7,4,9,0,3,2] [] [] t132361 = true := by
  decide +kernel
def t132360 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132360_ok : checkTreeNode 11 72 11 [1,0,6,8,7,4,9,0,3,2] [10] [] t132360 = true := by
  decide +kernel
def t132359 : CertTree := (.conflictDup 0 3 7 10)
theorem t132359_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,0,10,3,2] [] [] t132359 = true := by
  decide +kernel
def t132358 : CertTree := (.conflictDup 1 3 5 7)
theorem t132358_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,10,0,3,2] [] [] t132358 = true := by
  decide +kernel
def t132357 : CertTree := (.advance 4 6 t169023)
theorem t132357_ok : checkTreeNode 11 72 11 [1,8,6,10,7,4,0,0,3,2] [] [] t132357 = true := by
  dsimp only [t132357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169023_ok]
  decide +kernel
def t132356 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t132356_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,0,0,3,2] [10] [] t132356 = true := by
  decide +kernel
def t132355 : CertTree := (.conflictDup 5 7 7 9)
theorem t132355_ok : checkTreeNode 11 72 11 [1,0,6,0,7,4,9,10,3,2] [8] [] t132355 = true := by
  decide +kernel
def t132354 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132354_ok : checkTreeNode 11 72 11 [1,0,6,10,7,4,9,0,3,2] [8] [] t132354 = true := by
  decide +kernel
def t132353 : CertTree := (.conflictDup 0 2 4 6)
theorem t132353_ok : checkTreeNode 11 72 11 [1,10,6,0,7,4,9,0,3,2] [8] [] t132353 = true := by
  decide +kernel
def t132352 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132352_ok : checkTreeNode 11 72 11 [1,0,6,0,7,4,9,0,3,2] [10,8] [] t132352 = true := by
  decide +kernel
def t132351 : CertTree := (.branch false t169020 [(4,t169021),(7,t169022)])
theorem t132351_ok : checkTreeNode 11 72 11 [1,9,6,7,0,4,8,0,3,2] [] [] t132351 = true := by
  dsimp only [t132351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169020_ok,t169021_ok,t169022_ok]
  decide +kernel
def t132350 : CertTree := (.conflictDup 0 3 7 10)
theorem t132350_ok : checkTreeNode 11 72 11 [1,8,6,7,0,4,0,10,3,2] [] [] t132350 = true := by
  decide +kernel
def t132349 : CertTree := (.conflictDup 1 3 5 7)
theorem t132349_ok : checkTreeNode 11 72 11 [1,8,6,7,0,4,10,0,3,2] [] [] t132349 = true := by
  decide +kernel
def t132348 : CertTree := (.conflictDup 1 3 4 6)
theorem t132348_ok : checkTreeNode 11 72 11 [1,8,6,7,10,4,0,0,3,2] [] [] t132348 = true := by
  decide +kernel
def t132347 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t132347_ok : checkTreeNode 11 72 11 [1,8,6,7,0,4,0,0,3,2] [10] [] t132347 = true := by
  decide +kernel
def t132346 : CertTree := (.conflictDup 2 4 7 10)
theorem t132346_ok : checkTreeNode 11 72 11 [1,7,6,9,0,4,0,10,3,2] [] [] t132346 = true := by
  decide +kernel
def t132345 : CertTree := (.conflictDup 0 3 5 7)
theorem t132345_ok : checkTreeNode 11 72 11 [1,7,6,9,0,4,10,0,3,2] [] [] t132345 = true := by
  decide +kernel
def t132344 : CertTree := (.conflictDup 0 3 4 6)
theorem t132344_ok : checkTreeNode 11 72 11 [1,7,6,9,10,4,0,0,3,2] [] [] t132344 = true := by
  decide +kernel
def t132343 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t132343_ok : checkTreeNode 11 72 11 [1,7,6,9,0,4,0,0,3,2] [10] [] t132343 = true := by
  decide +kernel
def t92673 : CertTree := (.advance 7 9 t132389)
theorem t92673_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,9,7,3,2] [] [] t92673 = true := by
  dsimp only [t92673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132389_ok]
  decide +kernel
def t92672 : CertTree := (.advance 7 9 t132388)
theorem t92672_ok : checkTreeNode 11 72 10 [1,0,6,8,9,4,0,7,3,2] [] [] t92672 = true := by
  dsimp only [t92672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132388_ok]
  decide +kernel
def t92671 : CertTree := (.conflictDup 0 2 7 9)
theorem t92671_ok : checkTreeNode 11 72 10 [1,9,6,8,0,4,0,7,3,2] [] [] t92671 = true := by
  decide +kernel
def t92670 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t92670_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,0,7,3,2] [9] [] t92670 = true := by
  decide +kernel
def t92669 : CertTree := (.advance 7 9 t132387)
theorem t92669_ok : checkTreeNode 11 72 10 [1,8,6,0,0,4,0,7,3,2] [] [] t92669 = true := by
  dsimp only [t92669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132387_ok]
  decide +kernel
def t92668 : CertTree := (.conflictDup 4 6 7 9)
theorem t92668_ok : checkTreeNode 11 72 10 [1,0,6,0,8,4,7,9,3,2] [] [] t92668 = true := by
  decide +kernel
def t92667 : CertTree := (.branch false t132384 [(1,t132385),(7,t132386)])
theorem t92667_ok : checkTreeNode 11 72 10 [1,0,6,9,8,4,7,0,3,2] [] [] t92667 = true := by
  dsimp only [t92667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132384_ok,t132385_ok,t132386_ok]
  decide +kernel
def t92666 : CertTree := (.advance 0 2 t132383)
theorem t92666_ok : checkTreeNode 11 72 10 [1,9,6,0,8,4,7,0,3,2] [] [] t92666 = true := by
  dsimp only [t92666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132383_ok]
  decide +kernel
def t92665 : CertTree := (.branch false t132379 [(1,t132380),(3,t132381),(7,t132382)])
theorem t92665_ok : checkTreeNode 11 72 10 [1,0,6,0,8,4,7,0,3,2] [9] [] t92665 = true := by
  dsimp only [t92665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132379_ok,t132380_ok,t132381_ok,t132382_ok]
  decide +kernel
def t92664 : CertTree := (.conflictDup 2 4 7 10)
theorem t92664_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,7,9,3,2] [] [] t92664 = true := by
  decide +kernel
def t92663 : CertTree := (.branch false t132376 [(1,t132377),(7,t132378)])
theorem t92663_ok : checkTreeNode 11 72 10 [1,0,6,8,9,4,7,0,3,2] [] [] t92663 = true := by
  dsimp only [t92663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132376_ok,t132377_ok,t132378_ok]
  decide +kernel
def t92662 : CertTree := (.advance 0 2 t132375)
theorem t92662_ok : checkTreeNode 11 72 10 [1,9,6,8,0,4,7,0,3,2] [] [] t92662 = true := by
  dsimp only [t92662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132375_ok]
  decide +kernel
def t92661 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92661_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,7,0,3,2] [9] [] t92661 = true := by
  decide +kernel
def t92660 : CertTree := (.branch false t132371 [(3,t132372),(4,t132373),(7,t132374)])
theorem t92660_ok : checkTreeNode 11 72 10 [1,8,6,0,0,4,7,0,3,2] [] [] t92660 = true := by
  dsimp only [t92660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132371_ok,t132372_ok,t132373_ok,t132374_ok]
  decide +kernel
def t92659 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t92659_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,7,9,3,2] [8] [] t92659 = true := by
  decide +kernel
def t92658 : CertTree := (.dual 9998 [(833,p 0x15290714830f1883122082),(2500,p 0x421010840a1082)] [])
theorem t92658_ok : checkTreeNode 11 72 10 [1,0,6,0,9,4,7,0,3,2] [8] [] t92658 = true := by
  decide +kernel
def t92657 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92657_ok : checkTreeNode 11 72 10 [1,0,6,9,0,4,7,0,3,2] [8] [] t92657 = true := by
  decide +kernel
def t92656 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e68841842082102),(909,p 0x25081a2108),(3637,p 0x162108)] [])
theorem t92656_ok : checkTreeNode 11 72 10 [1,9,6,0,0,4,7,0,3,2] [8] [] t92656 = true := by
  decide +kernel
def t92655 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t92655_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,7,0,3,2] [9,8] [] t92655 = true := by
  decide +kernel
def t92654 : CertTree := (.conflictDup 5 7 7 9)
theorem t92654_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,8,9,3,2] [] [] t92654 = true := by
  decide +kernel
def t92653 : CertTree := (.branch false t132368 [(1,t132369),(7,t132370)])
theorem t92653_ok : checkTreeNode 11 72 10 [1,0,6,9,7,4,8,0,3,2] [] [] t92653 = true := by
  dsimp only [t92653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132368_ok,t132369_ok,t132370_ok]
  decide +kernel
def t92652 : CertTree := (.advance 0 2 t132367)
theorem t92652_ok : checkTreeNode 11 72 10 [1,9,6,0,7,4,8,0,3,2] [] [] t92652 = true := by
  dsimp only [t92652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132367_ok]
  decide +kernel
def t92651 : CertTree := (.branch false t132363 [(1,t132364),(3,t132365),(7,t132366)])
theorem t92651_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,8,0,3,2] [9] [] t92651 = true := by
  dsimp only [t92651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132363_ok,t132364_ok,t132365_ok,t132366_ok]
  decide +kernel
def t92650 : CertTree := (.conflictDup 2 4 7 10)
theorem t92650_ok : checkTreeNode 11 72 10 [1,0,6,8,7,4,0,9,3,2] [] [] t92650 = true := by
  decide +kernel
def t92649 : CertTree := (.branch false t132360 [(1,t132361),(7,t132362)])
theorem t92649_ok : checkTreeNode 11 72 10 [1,0,6,8,7,4,9,0,3,2] [] [] t92649 = true := by
  dsimp only [t92649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132360_ok,t132361_ok,t132362_ok]
  decide +kernel
def t92648 : CertTree := (.conflictDup 1 3 3 5)
theorem t92648_ok : checkTreeNode 11 72 10 [1,9,6,8,7,4,0,0,3,2] [] [] t92648 = true := by
  decide +kernel
def t92647 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92647_ok : checkTreeNode 11 72 10 [1,0,6,8,7,4,0,0,3,2] [9] [] t92647 = true := by
  decide +kernel
def t92646 : CertTree := (.branch false t132356 [(3,t132357),(6,t132358),(7,t132359)])
theorem t92646_ok : checkTreeNode 11 72 10 [1,8,6,0,7,4,0,0,3,2] [] [] t92646 = true := by
  dsimp only [t92646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132356_ok,t132357_ok,t132358_ok,t132359_ok]
  decide +kernel
def t92645 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t92645_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,0,9,3,2] [8] [] t92645 = true := by
  decide +kernel
def t92644 : CertTree := (.branch false t132352 [(1,t132353),(3,t132354),(7,t132355)])
theorem t92644_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,9,0,3,2] [8] [] t92644 = true := by
  dsimp only [t92644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132352_ok,t132353_ok,t132354_ok,t132355_ok]
  decide +kernel
def t92643 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92643_ok : checkTreeNode 11 72 10 [1,0,6,9,7,4,0,0,3,2] [8] [] t92643 = true := by
  decide +kernel
def t92642 : CertTree := (.dual 10000 [(3333,p 0x54f1ce6122106),(3334,p 0x739c2108)] [])
theorem t92642_ok : checkTreeNode 11 72 10 [1,9,6,0,7,4,0,0,3,2] [8] [] t92642 = true := by
  decide +kernel
def t92641 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t92641_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,0,0,3,2] [9,8] [] t92641 = true := by
  decide +kernel
def t92640 : CertTree := (.conflictDup 5 7 7 9)
theorem t92640_ok : checkTreeNode 11 72 10 [1,0,6,7,0,4,8,9,3,2] [] [] t92640 = true := by
  decide +kernel
def t92639 : CertTree := (.conflictDup 2 4 4 6)
theorem t92639_ok : checkTreeNode 11 72 10 [1,0,6,7,9,4,8,0,3,2] [] [] t92639 = true := by
  decide +kernel
def t92638 : CertTree := (.advance 0 2 t132351)
theorem t92638_ok : checkTreeNode 11 72 10 [1,9,6,7,0,4,8,0,3,2] [] [] t92638 = true := by
  dsimp only [t92638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132351_ok]
  decide +kernel
def t92637 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92637_ok : checkTreeNode 11 72 10 [1,0,6,7,0,4,8,0,3,2] [9] [] t92637 = true := by
  decide +kernel
def t92636 : CertTree := (.conflictDup 4 6 7 9)
theorem t92636_ok : checkTreeNode 11 72 10 [1,0,6,7,8,4,0,9,3,2] [] [] t92636 = true := by
  decide +kernel
def t92635 : CertTree := (.conflictDup 2 4 5 7)
theorem t92635_ok : checkTreeNode 11 72 10 [1,0,6,7,8,4,9,0,3,2] [] [] t92635 = true := by
  decide +kernel
def t92634 : CertTree := (.conflictDup 1 3 3 5)
theorem t92634_ok : checkTreeNode 11 72 10 [1,9,6,7,8,4,0,0,3,2] [] [] t92634 = true := by
  decide +kernel
def t92633 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92633_ok : checkTreeNode 11 72 10 [1,0,6,7,8,4,0,0,3,2] [9] [] t92633 = true := by
  decide +kernel
def t92632 : CertTree := (.branch false t132347 [(4,t132348),(6,t132349),(7,t132350)])
theorem t92632_ok : checkTreeNode 11 72 10 [1,8,6,7,0,4,0,0,3,2] [] [] t92632 = true := by
  dsimp only [t92632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132347_ok,t132348_ok,t132349_ok,t132350_ok]
  decide +kernel
def t92631 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t92631_ok : checkTreeNode 11 72 10 [1,0,6,7,0,4,0,9,3,2] [8] [] t92631 = true := by
  decide +kernel
def t92630 : CertTree := (.conflictDup 2 4 5 7)
theorem t92630_ok : checkTreeNode 11 72 10 [1,0,6,7,0,4,9,0,3,2] [8] [] t92630 = true := by
  decide +kernel
def t92629 : CertTree := (.conflictDup 2 4 4 6)
theorem t92629_ok : checkTreeNode 11 72 10 [1,0,6,7,9,4,0,0,3,2] [8] [] t92629 = true := by
  decide +kernel
def t92628 : CertTree := (.dual 10000 [(3333,p 0x153c7398314a),(3334,p 0x739c294a)] [])
theorem t92628_ok : checkTreeNode 11 72 10 [1,9,6,7,0,4,0,0,3,2] [8] [] t92628 = true := by
  decide +kernel
def t92627 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t92627_ok : checkTreeNode 11 72 10 [1,0,6,7,0,4,0,0,3,2] [9,8] [] t92627 = true := by
  decide +kernel
def t92626 : CertTree := (.conflictDup 0 3 7 10)
theorem t92626_ok : checkTreeNode 11 72 10 [1,7,6,0,0,4,0,9,3,2] [] [] t92626 = true := by
  decide +kernel
def t92625 : CertTree := (.conflictDup 1 3 5 7)
theorem t92625_ok : checkTreeNode 11 72 10 [1,7,6,0,0,4,9,0,3,2] [] [] t92625 = true := by
  decide +kernel
def t92624 : CertTree := (.conflictDup 1 3 4 6)
theorem t92624_ok : checkTreeNode 11 72 10 [1,7,6,0,9,4,0,0,3,2] [] [] t92624 = true := by
  decide +kernel
def t92623 : CertTree := (.branch false t132343 [(4,t132344),(6,t132345),(7,t132346)])
theorem t92623_ok : checkTreeNode 11 72 10 [1,7,6,9,0,4,0,0,3,2] [] [] t92623 = true := by
  dsimp only [t92623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132343_ok,t132344_ok,t132345_ok,t132346_ok]
  decide +kernel
def t92622 : CertTree := (.dual 10000 [(3333,p 0x153c73986922106),(3334,p 0x1ce7162108)] [])
theorem t92622_ok : checkTreeNode 11 72 10 [1,7,6,0,0,4,0,0,3,2] [9] [] t92622 = true := by
  decide +kernel
def t92621 : CertTree := (.conflictDup 5 7 7 9)
theorem t92621_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,8,9,3,2] [7] [] t92621 = true := by
  decide +kernel
def t92620 : CertTree := (.dual 9998 [(833,p 0x15290714830f1883122082),(2500,p 0x421010840a1082)] [])
theorem t92620_ok : checkTreeNode 11 72 10 [1,0,6,0,9,4,8,0,3,2] [7] [] t92620 = true := by
  decide +kernel
def t92619 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92619_ok : checkTreeNode 11 72 10 [1,0,6,9,0,4,8,0,3,2] [7] [] t92619 = true := by
  decide +kernel
def t92618 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e68841842082102),(909,p 0x25081a2108),(3637,p 0x162108)] [])
theorem t92618_ok : checkTreeNode 11 72 10 [1,9,6,0,0,4,8,0,3,2] [7] [] t92618 = true := by
  decide +kernel
def t92617 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t92617_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,8,0,3,2] [9,7] [] t92617 = true := by
  decide +kernel
def t56041 : CertTree := (.conflictDup 5 7 7 10)
theorem t56041_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,8,7,3,2] [] [] t56041 = true := by
  decide +kernel
def t56040 : CertTree := (.conflictDup 4 6 7 10)
theorem t56040_ok : checkTreeNode 11 72 9 [1,0,6,0,8,4,0,7,3,2] [] [] t56040 = true := by
  decide +kernel
def t56039 : CertTree := (.branch false t92670 [(1,t92671),(4,t92672),(6,t92673)])
theorem t56039_ok : checkTreeNode 11 72 9 [1,0,6,8,0,4,0,7,3,2] [] [] t56039 = true := by
  dsimp only [t56039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92670_ok,t92671_ok,t92672_ok,t92673_ok]
  decide +kernel
def t56038 : CertTree := (.advance 0 2 t92669)
theorem t56038_ok : checkTreeNode 11 72 9 [1,8,6,0,0,4,0,7,3,2] [] [] t56038 = true := by
  dsimp only [t56038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92669_ok]
  decide +kernel
def t56037 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t56037_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,0,7,3,2] [8] [] t56037 = true := by
  decide +kernel
def t56036 : CertTree := (.conflictDup 5 7 7 9)
theorem t56036_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,7,8,3,2] [] [] t56036 = true := by
  decide +kernel
def t56035 : CertTree := (.branch false t92665 [(1,t92666),(3,t92667),(7,t92668)])
theorem t56035_ok : checkTreeNode 11 72 9 [1,0,6,0,8,4,7,0,3,2] [] [] t56035 = true := by
  dsimp only [t56035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92665_ok,t92666_ok,t92667_ok,t92668_ok]
  decide +kernel
def t56034 : CertTree := (.branch false t92661 [(1,t92662),(4,t92663),(7,t92664)])
theorem t56034_ok : checkTreeNode 11 72 9 [1,0,6,8,0,4,7,0,3,2] [] [] t56034 = true := by
  dsimp only [t56034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92661_ok,t92662_ok,t92663_ok,t92664_ok]
  decide +kernel
def t56033 : CertTree := (.advance 0 2 t92660)
theorem t56033_ok : checkTreeNode 11 72 9 [1,8,6,0,0,4,7,0,3,2] [] [] t56033 = true := by
  dsimp only [t56033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92660_ok]
  decide +kernel
def t56032 : CertTree := (.branch false t92655 [(1,t92656),(3,t92657),(4,t92658),(7,t92659)])
theorem t56032_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,7,0,3,2] [8] [] t56032 = true := by
  dsimp only [t56032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92655_ok,t92656_ok,t92657_ok,t92658_ok,t92659_ok]
  decide +kernel
def t56031 : CertTree := (.conflictDup 4 6 7 9)
theorem t56031_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,0,8,3,2] [] [] t56031 = true := by
  decide +kernel
def t56030 : CertTree := (.branch false t92651 [(1,t92652),(3,t92653),(7,t92654)])
theorem t56030_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,8,0,3,2] [] [] t56030 = true := by
  dsimp only [t56030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92651_ok,t92652_ok,t92653_ok,t92654_ok]
  decide +kernel
def t56029 : CertTree := (.branch false t92647 [(1,t92648),(6,t92649),(7,t92650)])
theorem t56029_ok : checkTreeNode 11 72 9 [1,0,6,8,7,4,0,0,3,2] [] [] t56029 = true := by
  dsimp only [t56029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92647_ok,t92648_ok,t92649_ok,t92650_ok]
  decide +kernel
def t56028 : CertTree := (.advance 0 2 t92646)
theorem t56028_ok : checkTreeNode 11 72 9 [1,8,6,0,7,4,0,0,3,2] [] [] t56028 = true := by
  dsimp only [t56028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92646_ok]
  decide +kernel
def t56027 : CertTree := (.branch false t92641 [(1,t92642),(3,t92643),(6,t92644),(7,t92645)])
theorem t56027_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,0,0,3,2] [8] [] t56027 = true := by
  dsimp only [t56027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92641_ok,t92642_ok,t92643_ok,t92644_ok,t92645_ok]
  decide +kernel
def t56026 : CertTree := (.conflictDup 2 4 7 10)
theorem t56026_ok : checkTreeNode 11 72 9 [1,0,6,7,0,4,0,8,3,2] [] [] t56026 = true := by
  decide +kernel
def t56025 : CertTree := (.branch false t92637 [(1,t92638),(4,t92639),(7,t92640)])
theorem t56025_ok : checkTreeNode 11 72 9 [1,0,6,7,0,4,8,0,3,2] [] [] t56025 = true := by
  dsimp only [t56025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92637_ok,t92638_ok,t92639_ok,t92640_ok]
  decide +kernel
def t56024 : CertTree := (.branch false t92633 [(1,t92634),(6,t92635),(7,t92636)])
theorem t56024_ok : checkTreeNode 11 72 9 [1,0,6,7,8,4,0,0,3,2] [] [] t56024 = true := by
  dsimp only [t56024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92633_ok,t92634_ok,t92635_ok,t92636_ok]
  decide +kernel
def t56023 : CertTree := (.advance 0 2 t92632)
theorem t56023_ok : checkTreeNode 11 72 9 [1,8,6,7,0,4,0,0,3,2] [] [] t56023 = true := by
  dsimp only [t56023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92632_ok]
  decide +kernel
def t56022 : CertTree := (.branch false t92627 [(1,t92628),(4,t92629),(6,t92630),(7,t92631)])
theorem t56022_ok : checkTreeNode 11 72 9 [1,0,6,7,0,4,0,0,3,2] [8] [] t56022 = true := by
  dsimp only [t56022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92627_ok,t92628_ok,t92629_ok,t92630_ok,t92631_ok]
  decide +kernel
def t56021 : CertTree := (.branch false t92622 [(3,t92623),(4,t92624),(6,t92625),(7,t92626)])
theorem t56021_ok : checkTreeNode 11 72 9 [1,7,6,0,0,4,0,0,3,2] [] [] t56021 = true := by
  dsimp only [t56021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92622_ok,t92623_ok,t92624_ok,t92625_ok,t92626_ok]
  decide +kernel
def t56020 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t56020_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,0,8,3,2] [7] [] t56020 = true := by
  decide +kernel
def t56019 : CertTree := (.branch false t92617 [(1,t92618),(3,t92619),(4,t92620),(7,t92621)])
theorem t56019_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,8,0,3,2] [7] [] t56019 = true := by
  dsimp only [t56019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92617_ok,t92618_ok,t92619_ok,t92620_ok,t92621_ok]
  decide +kernel
def t56018 : CertTree := (.dual 10003 [(556,p 0x55528e60e728f1883122082),(1111,p 0x54f1ce60e728b10830e1882),(555,p 0x2a78e730b10830e1882)] [])
theorem t56018_ok : checkTreeNode 11 72 9 [1,0,6,0,8,4,0,0,3,2] [7] [] t56018 = true := by
  decide +kernel
def t56017 : CertTree := (.dual 10000 [(714,p 0x55528e61e394818a3122082),(238,p 0x2a78e730d18a40e1882),(953,p 0x2a78e730d14a40e1882),(476,p 0x39ce14a50a1082)] [])
theorem t56017_ok : checkTreeNode 11 72 9 [1,0,6,8,0,4,0,0,3,2] [7] [] t56017 = true := by
  decide +kernel
def t56016 : CertTree := (.dual 5 [(1,p 0x153c73986962106),(1,p 0x4cf1ce61a2108),(1,p 0x739c2108)] [])
theorem t56016_ok : checkTreeNode 11 72 9 [1,8,6,0,0,4,0,0,3,2] [7] [] t56016 = true := by
  decide +kernel
def t56015 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t56015_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,0,0,3,2] [8,7] [] t56015 = true := by
  decide +kernel
def t28914 : CertTree := (.branch false t56037 [(1,t56038),(3,t56039),(4,t56040),(6,t56041)])
theorem t28914_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,7,3,2] [] [] t28914 = true := by
  dsimp only [t28914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56037_ok,t56038_ok,t56039_ok,t56040_ok,t56041_ok]
  decide +kernel
def t28913 : CertTree := (.branch false t56032 [(1,t56033),(3,t56034),(4,t56035),(7,t56036)])
theorem t28913_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,7,0,3,2] [] [] t28913 = true := by
  dsimp only [t28913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56032_ok,t56033_ok,t56034_ok,t56035_ok,t56036_ok]
  decide +kernel
def t28912 : CertTree := (.branch false t56027 [(1,t56028),(3,t56029),(6,t56030),(7,t56031)])
theorem t28912_ok : checkTreeNode 11 72 8 [1,0,6,0,7,4,0,0,3,2] [] [] t28912 = true := by
  dsimp only [t28912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56027_ok,t56028_ok,t56029_ok,t56030_ok,t56031_ok]
  decide +kernel
def t28911 : CertTree := (.branch false t56022 [(1,t56023),(4,t56024),(6,t56025),(7,t56026)])
theorem t28911_ok : checkTreeNode 11 72 8 [1,0,6,7,0,4,0,0,3,2] [] [] t28911 = true := by
  dsimp only [t28911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56022_ok,t56023_ok,t56024_ok,t56025_ok,t56026_ok]
  decide +kernel
def t28910 : CertTree := (.advance 0 2 t56021)
theorem t28910_ok : checkTreeNode 11 72 8 [1,7,6,0,0,4,0,0,3,2] [] [] t28910 = true := by
  dsimp only [t28910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56021_ok]
  decide +kernel
def t28909 : CertTree := (.branch false t56015 [(1,t56016),(3,t56017),(4,t56018),(6,t56019),(7,t56020)])
theorem t28909_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,0,3,2] [7] [] t28909 = true := by
  dsimp only [t28909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56015_ok,t56016_ok,t56017_ok,t56018_ok,t56019_ok,t56020_ok]
  decide +kernel
def t12069 : CertTree := (.branch false t28909 [(1,t28910),(3,t28911),(4,t28912),(6,t28913),(7,t28914)])
theorem t12069_ok : checkTreeNode 11 72 7 [1,0,6,0,0,4,0,0,3,2] [] [] t12069 = true := by
  dsimp only [t12069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28909_ok,t28910_ok,t28911_ok,t28912_ok,t28913_ok,t28914_ok]
  decide +kernel
end Pure11L72
