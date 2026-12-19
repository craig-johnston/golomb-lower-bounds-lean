import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207729 : CertTree := (.conflictDup 1 4 7 10)
theorem t207729_ok : checkTreeNode 11 72 14 [1,2,13,10,7,5,4,11,8,6] [] [] t207729 = true := by
  decide +kernel
def t207728 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207728_ok : checkTreeNode 11 72 14 [1,2,0,10,7,5,4,11,8,6] [13] [] t207728 = true := by
  decide +kernel
def t207727 : CertTree := (.conflictDup 2 4 7 9)
theorem t207727_ok : checkTreeNode 11 72 14 [1,2,13,8,7,5,4,10,11,6] [] [] t207727 = true := by
  decide +kernel
def t207726 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207726_ok : checkTreeNode 11 72 14 [1,2,0,8,7,5,4,10,11,6] [13] [] t207726 = true := by
  decide +kernel
def t183530 : CertTree := (.conflictDup 3 5 8 10)
theorem t183530_ok : checkTreeNode 11 72 13 [1,2,0,10,8,5,4,7,12,6] [] [] t183530 = true := by
  decide +kernel
def t183529 : CertTree := (.conflictDup 1 4 4 8)
theorem t183529_ok : checkTreeNode 11 72 13 [1,2,12,10,8,5,4,7,0,6] [] [] t183529 = true := by
  decide +kernel
def t183528 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t183528_ok : checkTreeNode 11 72 13 [1,2,0,10,8,5,4,7,0,6] [12] [] t183528 = true := by
  decide +kernel
def t183527 : CertTree := (.conflictDup 3 5 8 10)
theorem t183527_ok : checkTreeNode 11 72 13 [1,2,0,8,10,5,4,7,12,6] [] [] t183527 = true := by
  decide +kernel
def t183526 : CertTree := (.conflictDup 0 3 4 6)
theorem t183526_ok : checkTreeNode 11 72 13 [1,2,12,8,10,5,4,7,0,6] [] [] t183526 = true := by
  decide +kernel
def t183525 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t183525_ok : checkTreeNode 11 72 13 [1,2,0,8,10,5,4,7,0,6] [12] [] t183525 = true := by
  decide +kernel
def t183524 : CertTree := (.branch false t207728 [(2,t207729)])
theorem t183524_ok : checkTreeNode 11 72 13 [1,2,0,10,7,5,4,11,8,6] [] [] t183524 = true := by
  dsimp only [t183524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207728_ok,t207729_ok]
  decide +kernel
def t183523 : CertTree := (.branch false t207726 [(2,t207727)])
theorem t183523_ok : checkTreeNode 11 72 13 [1,2,0,8,7,5,4,10,11,6] [] [] t183523 = true := by
  dsimp only [t183523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207726_ok,t207727_ok]
  decide +kernel
def t151117 : CertTree := (.conflictDup 3 5 5 8)
theorem t151117_ok : checkTreeNode 11 72 12 [1,2,0,8,11,5,4,10,7,6] [] [] t151117 = true := by
  decide +kernel
def t151116 : CertTree := (.conflictDup 1 3 8 10)
theorem t151116_ok : checkTreeNode 11 72 12 [1,2,11,8,0,5,4,10,7,6] [] [] t151116 = true := by
  decide +kernel
def t151115 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151115_ok : checkTreeNode 11 72 12 [1,2,0,8,0,5,4,10,7,6] [11] [] t151115 = true := by
  decide +kernel
def t151114 : CertTree := (.conflictDup 3 5 7 9)
theorem t151114_ok : checkTreeNode 11 72 12 [1,2,0,8,10,5,4,11,7,6] [] [] t151114 = true := by
  decide +kernel
def t151113 : CertTree := (.conflictDup 1 3 8 10)
theorem t151113_ok : checkTreeNode 11 72 12 [1,2,11,8,10,5,4,0,7,6] [] [] t151113 = true := by
  decide +kernel
def t151112 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151112_ok : checkTreeNode 11 72 12 [1,2,0,8,10,5,4,0,7,6] [11] [] t151112 = true := by
  decide +kernel
def t151111 : CertTree := (.branch false t183528 [(2,t183529),(8,t183530)])
theorem t151111_ok : checkTreeNode 11 72 12 [1,2,0,10,8,5,4,7,0,6] [] [] t151111 = true := by
  dsimp only [t151111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183528_ok,t183529_ok,t183530_ok]
  decide +kernel
def t151110 : CertTree := (.branch false t183525 [(2,t183526),(8,t183527)])
theorem t151110_ok : checkTreeNode 11 72 12 [1,2,0,8,10,5,4,7,0,6] [] [] t151110 = true := by
  dsimp only [t151110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183525_ok,t183526_ok,t183527_ok]
  decide +kernel
def t151109 : CertTree := (.advance 4 6 t183524)
theorem t151109_ok : checkTreeNode 11 72 12 [1,2,0,10,7,5,4,11,8,6] [] [] t151109 = true := by
  dsimp only [t151109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183524_ok]
  decide +kernel
def t151108 : CertTree := (.conflictDup 0 3 8 10)
theorem t151108_ok : checkTreeNode 11 72 12 [1,2,11,10,7,5,4,0,8,6] [] [] t151108 = true := by
  decide +kernel
def t151107 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151107_ok : checkTreeNode 11 72 12 [1,2,0,10,7,5,4,0,8,6] [11] [] t151107 = true := by
  decide +kernel
def t151106 : CertTree := (.advance 4 6 t183523)
theorem t151106_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,4,10,11,6] [] [] t151106 = true := by
  dsimp only [t151106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183523_ok]
  decide +kernel
def t151105 : CertTree := (.conflictDup 0 3 6 8)
theorem t151105_ok : checkTreeNode 11 72 12 [1,2,11,8,7,5,4,10,0,6] [] [] t151105 = true := by
  decide +kernel
def t151104 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151104_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,4,10,0,6] [11] [] t151104 = true := by
  decide +kernel
def t151103 : CertTree := (.conflictDup 4 7 7 9)
theorem t151103_ok : checkTreeNode 11 72 12 [1,2,0,7,10,5,4,11,8,6] [] [] t151103 = true := by
  decide +kernel
def t151102 : CertTree := (.conflictDup 0 3 8 10)
theorem t151102_ok : checkTreeNode 11 72 12 [1,2,11,7,10,5,4,0,8,6] [] [] t151102 = true := by
  decide +kernel
def t151101 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151101_ok : checkTreeNode 11 72 12 [1,2,0,7,10,5,4,0,8,6] [11] [] t151101 = true := by
  decide +kernel
def t151100 : CertTree := (.conflictDup 1 4 7 9)
theorem t151100_ok : checkTreeNode 11 72 12 [1,2,10,7,0,5,4,11,8,6] [] [] t151100 = true := by
  decide +kernel
def t151099 : CertTree := (.conflictDup 0 4 4 7)
theorem t151099_ok : checkTreeNode 11 72 12 [1,2,10,7,11,5,4,0,8,6] [] [] t151099 = true := by
  decide +kernel
def t151098 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t151098_ok : checkTreeNode 11 72 12 [1,2,10,7,0,5,4,0,8,6] [11] [] t151098 = true := by
  decide +kernel
def t151097 : CertTree := (.conflictDup 4 6 8 10)
theorem t151097_ok : checkTreeNode 11 72 12 [1,2,0,7,11,5,4,8,10,6] [] [] t151097 = true := by
  decide +kernel
def t151096 : CertTree := (.conflictDup 2 4 7 9)
theorem t151096_ok : checkTreeNode 11 72 12 [1,2,11,7,0,5,4,8,10,6] [] [] t151096 = true := by
  decide +kernel
def t151095 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151095_ok : checkTreeNode 11 72 12 [1,2,0,7,0,5,4,8,10,6] [11] [] t151095 = true := by
  decide +kernel
def t151094 : CertTree := (.conflictDup 3 5 6 8)
theorem t151094_ok : checkTreeNode 11 72 12 [1,2,0,7,8,5,4,11,10,6] [] [] t151094 = true := by
  decide +kernel
def t151093 : CertTree := (.conflictDup 1 3 4 6)
theorem t151093_ok : checkTreeNode 11 72 12 [1,2,11,7,8,5,4,0,10,6] [] [] t151093 = true := by
  decide +kernel
def t151092 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151092_ok : checkTreeNode 11 72 12 [1,2,0,7,8,5,4,0,10,6] [11] [] t151092 = true := by
  decide +kernel
def t151091 : CertTree := (.conflictDup 4 7 8 10)
theorem t151091_ok : checkTreeNode 11 72 12 [1,2,0,7,8,5,4,10,11,6] [] [] t151091 = true := by
  decide +kernel
def t151090 : CertTree := (.conflictDup 0 3 6 8)
theorem t151090_ok : checkTreeNode 11 72 12 [1,2,11,7,8,5,4,10,0,6] [] [] t151090 = true := by
  decide +kernel
def t151089 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151089_ok : checkTreeNode 11 72 12 [1,2,0,7,8,5,4,10,0,6] [11] [] t151089 = true := by
  decide +kernel
def t151088 : CertTree := (.conflictDup 4 6 7 9)
theorem t151088_ok : checkTreeNode 11 72 12 [1,2,0,8,11,5,4,10,6,7] [] [] t151088 = true := by
  decide +kernel
def t151087 : CertTree := (.conflictDup 1 3 8 10)
theorem t151087_ok : checkTreeNode 11 72 12 [1,2,11,8,0,5,4,10,6,7] [] [] t151087 = true := by
  decide +kernel
def t151086 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151086_ok : checkTreeNode 11 72 12 [1,2,0,8,0,5,4,10,6,7] [11] [] t151086 = true := by
  decide +kernel
def t151085 : CertTree := (.conflictDup 4 6 6 8)
theorem t151085_ok : checkTreeNode 11 72 12 [1,2,0,8,10,5,4,11,6,7] [] [] t151085 = true := by
  decide +kernel
def t151084 : CertTree := (.conflictDup 1 3 8 10)
theorem t151084_ok : checkTreeNode 11 72 12 [1,2,11,8,10,5,4,0,6,7] [] [] t151084 = true := by
  decide +kernel
def t151083 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151083_ok : checkTreeNode 11 72 12 [1,2,0,8,10,5,4,0,6,7] [11] [] t151083 = true := by
  decide +kernel
def t151082 : CertTree := (.conflictDup 3 5 7 9)
theorem t151082_ok : checkTreeNode 11 72 12 [1,2,0,10,7,5,4,11,6,8] [] [] t151082 = true := by
  decide +kernel
def t151081 : CertTree := (.conflictDup 0 3 8 10)
theorem t151081_ok : checkTreeNode 11 72 12 [1,2,11,10,7,5,4,0,6,8] [] [] t151081 = true := by
  decide +kernel
def t151080 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151080_ok : checkTreeNode 11 72 12 [1,2,0,10,7,5,4,0,6,8] [11] [] t151080 = true := by
  decide +kernel
def t151079 : CertTree := (.conflictDup 3 5 7 9)
theorem t151079_ok : checkTreeNode 11 72 12 [1,2,0,7,10,5,4,11,6,8] [] [] t151079 = true := by
  decide +kernel
def t151078 : CertTree := (.conflictDup 0 3 8 10)
theorem t151078_ok : checkTreeNode 11 72 12 [1,2,11,7,10,5,4,0,6,8] [] [] t151078 = true := by
  decide +kernel
def t151077 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151077_ok : checkTreeNode 11 72 12 [1,2,0,7,10,5,4,0,6,8] [11] [] t151077 = true := by
  decide +kernel
def t151076 : CertTree := (.conflictDup 2 4 7 9)
theorem t151076_ok : checkTreeNode 11 72 12 [1,2,10,7,0,5,4,11,6,8] [] [] t151076 = true := by
  decide +kernel
def t151075 : CertTree := (.conflictDup 0 4 4 7)
theorem t151075_ok : checkTreeNode 11 72 12 [1,2,10,7,11,5,4,0,6,8] [] [] t151075 = true := by
  decide +kernel
def t151074 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t151074_ok : checkTreeNode 11 72 12 [1,2,10,7,0,5,4,0,6,8] [11] [] t151074 = true := by
  decide +kernel
def t151073 : CertTree := (.conflictDup 3 6 6 9)
theorem t151073_ok : checkTreeNode 11 72 12 [1,2,0,6,11,5,4,10,8,7] [] [] t151073 = true := by
  decide +kernel
def t151072 : CertTree := (.conflictDup 0 3 6 8)
theorem t151072_ok : checkTreeNode 11 72 12 [1,2,11,6,0,5,4,10,8,7] [] [] t151072 = true := by
  decide +kernel
def t151071 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151071_ok : checkTreeNode 11 72 12 [1,2,0,6,0,5,4,10,8,7] [11] [] t151071 = true := by
  decide +kernel
def t151070 : CertTree := (.conflictDup 6 8 8 10)
theorem t151070_ok : checkTreeNode 11 72 12 [1,2,10,6,0,5,4,11,8,7] [] [] t151070 = true := by
  decide +kernel
def t151069 : CertTree := (.conflictDup 2 4 4 6)
theorem t151069_ok : checkTreeNode 11 72 12 [1,2,10,6,11,5,4,0,8,7] [] [] t151069 = true := by
  decide +kernel
def t151068 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t151068_ok : checkTreeNode 11 72 12 [1,2,10,6,0,5,4,0,8,7] [11] [] t151068 = true := by
  decide +kernel
def t112487 : CertTree := (.branch false t151115 [(2,t151116),(4,t151117)])
theorem t112487_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,4,10,7,6] [] [] t112487 = true := by
  dsimp only [t112487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151115_ok,t151116_ok,t151117_ok]
  decide +kernel
def t112486 : CertTree := (.branch false t151112 [(2,t151113),(7,t151114)])
theorem t112486_ok : checkTreeNode 11 72 11 [1,2,0,8,10,5,4,0,7,6] [] [] t112486 = true := by
  dsimp only [t112486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151112_ok,t151113_ok,t151114_ok]
  decide +kernel
def t112485 : CertTree := (.conflictDup 0 3 8 10)
theorem t112485_ok : checkTreeNode 11 72 11 [1,2,10,8,0,5,4,0,7,6] [] [] t112485 = true := by
  decide +kernel
def t112484 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t112484_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,4,0,7,6] [10] [] t112484 = true := by
  decide +kernel
def t112483 : CertTree := (.conflictDup 5 8 8 10)
theorem t112483_ok : checkTreeNode 11 72 11 [1,2,0,0,8,5,4,7,10,6] [] [] t112483 = true := by
  decide +kernel
def t112482 : CertTree := (.advance 6 8 t151111)
theorem t112482_ok : checkTreeNode 11 72 11 [1,2,0,10,8,5,4,7,0,6] [] [] t112482 = true := by
  dsimp only [t112482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151111_ok]
  decide +kernel
def t112481 : CertTree := (.conflictDup 0 3 4 6)
theorem t112481_ok : checkTreeNode 11 72 11 [1,2,10,0,8,5,4,7,0,6] [] [] t112481 = true := by
  decide +kernel
def t112480 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112480_ok : checkTreeNode 11 72 11 [1,2,0,0,8,5,4,7,0,6] [10] [] t112480 = true := by
  decide +kernel
def t112479 : CertTree := (.conflictDup 5 8 8 10)
theorem t112479_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,4,7,10,6] [] [] t112479 = true := by
  decide +kernel
def t112478 : CertTree := (.advance 6 8 t151110)
theorem t112478_ok : checkTreeNode 11 72 11 [1,2,0,8,10,5,4,7,0,6] [] [] t112478 = true := by
  dsimp only [t112478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151110_ok]
  decide +kernel
def t112477 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t112477_ok : checkTreeNode 11 72 11 [1,2,10,8,0,5,4,7,0,6] [] [] t112477 = true := by
  decide +kernel
def t112476 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112476_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,4,7,0,6] [10] [] t112476 = true := by
  decide +kernel
def t112475 : CertTree := (.conflictDup 6 8 8 10)
theorem t112475_ok : checkTreeNode 11 72 11 [1,2,0,0,7,5,4,10,8,6] [] [] t112475 = true := by
  decide +kernel
def t112474 : CertTree := (.branch false t151107 [(2,t151108),(7,t151109)])
theorem t112474_ok : checkTreeNode 11 72 11 [1,2,0,10,7,5,4,0,8,6] [] [] t112474 = true := by
  dsimp only [t112474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151107_ok,t151108_ok,t151109_ok]
  decide +kernel
def t112473 : CertTree := (.conflictDup 1 3 4 6)
theorem t112473_ok : checkTreeNode 11 72 11 [1,2,10,0,7,5,4,0,8,6] [] [] t112473 = true := by
  decide +kernel
def t112472 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112472_ok : checkTreeNode 11 72 11 [1,2,0,0,7,5,4,0,8,6] [10] [] t112472 = true := by
  decide +kernel
def t112471 : CertTree := (.conflictDup 4 7 8 10)
theorem t112471_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,4,0,10,6] [] [] t112471 = true := by
  decide +kernel
def t112470 : CertTree := (.branch false t151104 [(2,t151105),(8,t151106)])
theorem t112470_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,4,10,0,6] [] [] t112470 = true := by
  dsimp only [t112470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151104_ok,t151105_ok,t151106_ok]
  decide +kernel
def t112469 : CertTree := (.conflictDup 1 3 4 6)
theorem t112469_ok : checkTreeNode 11 72 11 [1,2,10,8,7,5,4,0,0,6] [] [] t112469 = true := by
  decide +kernel
def t112468 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t112468_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,4,0,0,6] [10] [] t112468 = true := by
  decide +kernel
def t112467 : CertTree := (.conflictDup 6 8 8 10)
theorem t112467_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,4,10,8,6] [] [] t112467 = true := by
  decide +kernel
def t112466 : CertTree := (.branch false t151101 [(2,t151102),(7,t151103)])
theorem t112466_ok : checkTreeNode 11 72 11 [1,2,0,7,10,5,4,0,8,6] [] [] t112466 = true := by
  dsimp only [t112466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151101_ok,t151102_ok,t151103_ok]
  decide +kernel
def t112465 : CertTree := (.branch false t151098 [(4,t151099),(7,t151100)])
theorem t112465_ok : checkTreeNode 11 72 11 [1,2,10,7,0,5,4,0,8,6] [] [] t112465 = true := by
  dsimp only [t112465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151098_ok,t151099_ok,t151100_ok]
  decide +kernel
def t112464 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t112464_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,4,0,8,6] [10] [] t112464 = true := by
  decide +kernel
def t112463 : CertTree := (.branch false t151095 [(2,t151096),(4,t151097)])
theorem t112463_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,4,8,10,6] [] [] t112463 = true := by
  dsimp only [t112463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151095_ok,t151096_ok,t151097_ok]
  decide +kernel
def t112462 : CertTree := (.conflictDup 3 5 5 8)
theorem t112462_ok : checkTreeNode 11 72 11 [1,2,0,7,10,5,4,8,0,6] [] [] t112462 = true := by
  decide +kernel
def t112461 : CertTree := (.conflictDup 1 3 6 8)
theorem t112461_ok : checkTreeNode 11 72 11 [1,2,10,7,0,5,4,8,0,6] [] [] t112461 = true := by
  decide +kernel
def t112460 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112460_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,4,8,0,6] [10] [] t112460 = true := by
  decide +kernel
def t112459 : CertTree := (.branch false t151092 [(2,t151093),(7,t151094)])
theorem t112459_ok : checkTreeNode 11 72 11 [1,2,0,7,8,5,4,0,10,6] [] [] t112459 = true := by
  dsimp only [t112459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151092_ok,t151093_ok,t151094_ok]
  decide +kernel
def t112458 : CertTree := (.branch false t151089 [(2,t151090),(8,t151091)])
theorem t112458_ok : checkTreeNode 11 72 11 [1,2,0,7,8,5,4,10,0,6] [] [] t112458 = true := by
  dsimp only [t112458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151089_ok,t151090_ok,t151091_ok]
  decide +kernel
def t112457 : CertTree := (.conflictDup 2 4 4 7)
theorem t112457_ok : checkTreeNode 11 72 11 [1,2,10,7,8,5,4,0,0,6] [] [] t112457 = true := by
  decide +kernel
def t112456 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t112456_ok : checkTreeNode 11 72 11 [1,2,0,7,8,5,4,0,0,6] [10] [] t112456 = true := by
  decide +kernel
def t112455 : CertTree := (.branch false t151086 [(2,t151087),(4,t151088)])
theorem t112455_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,4,10,6,7] [] [] t112455 = true := by
  dsimp only [t112455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151086_ok,t151087_ok,t151088_ok]
  decide +kernel
def t112454 : CertTree := (.branch false t151083 [(2,t151084),(7,t151085)])
theorem t112454_ok : checkTreeNode 11 72 11 [1,2,0,8,10,5,4,0,6,7] [] [] t112454 = true := by
  dsimp only [t112454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151083_ok,t151084_ok,t151085_ok]
  decide +kernel
def t112453 : CertTree := (.conflictDup 0 3 8 10)
theorem t112453_ok : checkTreeNode 11 72 11 [1,2,10,8,0,5,4,0,6,7] [] [] t112453 = true := by
  decide +kernel
def t112452 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t112452_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,4,0,6,7] [10] [] t112452 = true := by
  decide +kernel
def t112451 : CertTree := (.conflictDup 6 8 8 10)
theorem t112451_ok : checkTreeNode 11 72 11 [1,2,0,0,7,5,4,10,6,8] [] [] t112451 = true := by
  decide +kernel
def t112450 : CertTree := (.branch false t151080 [(2,t151081),(7,t151082)])
theorem t112450_ok : checkTreeNode 11 72 11 [1,2,0,10,7,5,4,0,6,8] [] [] t112450 = true := by
  dsimp only [t112450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151080_ok,t151081_ok,t151082_ok]
  decide +kernel
def t112449 : CertTree := (.conflictDup 1 3 4 6)
theorem t112449_ok : checkTreeNode 11 72 11 [1,2,10,0,7,5,4,0,6,8] [] [] t112449 = true := by
  decide +kernel
def t112448 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112448_ok : checkTreeNode 11 72 11 [1,2,0,0,7,5,4,0,6,8] [10] [] t112448 = true := by
  decide +kernel
def t112447 : CertTree := (.conflictDup 6 8 8 10)
theorem t112447_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,4,10,6,8] [] [] t112447 = true := by
  decide +kernel
def t112446 : CertTree := (.branch false t151077 [(2,t151078),(7,t151079)])
theorem t112446_ok : checkTreeNode 11 72 11 [1,2,0,7,10,5,4,0,6,8] [] [] t112446 = true := by
  dsimp only [t112446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151077_ok,t151078_ok,t151079_ok]
  decide +kernel
def t112445 : CertTree := (.branch false t151074 [(4,t151075),(7,t151076)])
theorem t112445_ok : checkTreeNode 11 72 11 [1,2,10,7,0,5,4,0,6,8] [] [] t112445 = true := by
  dsimp only [t112445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151074_ok,t151075_ok,t151076_ok]
  decide +kernel
def t112444 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t112444_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,4,0,6,8] [10] [] t112444 = true := by
  decide +kernel
def t112443 : CertTree := (.branch false t151071 [(2,t151072),(4,t151073)])
theorem t112443_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,4,10,8,7] [] [] t112443 = true := by
  dsimp only [t112443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151071_ok,t151072_ok,t151073_ok]
  decide +kernel
def t112442 : CertTree := (.conflictDup 4 6 8 10)
theorem t112442_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,4,0,8,7] [] [] t112442 = true := by
  decide +kernel
def t112441 : CertTree := (.branch false t151068 [(4,t151069),(7,t151070)])
theorem t112441_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,4,0,8,7] [] [] t112441 = true := by
  dsimp only [t112441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151068_ok,t151069_ok,t151070_ok]
  decide +kernel
def t112440 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t112440_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,4,0,8,7] [10] [] t112440 = true := by
  decide +kernel
def t112439 : CertTree := (.conflictDup 5 8 8 10)
theorem t112439_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,4,8,10,7] [] [] t112439 = true := by
  decide +kernel
def t112438 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t112438_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,4,8,0,7] [] [] t112438 = true := by
  decide +kernel
def t112437 : CertTree := (.conflictDup 1 3 6 8)
theorem t112437_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,4,8,0,7] [] [] t112437 = true := by
  decide +kernel
def t112436 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112436_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,4,8,0,7] [10] [] t112436 = true := by
  decide +kernel
def t112435 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t112435_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,4,10,7,8] [] [] t112435 = true := by
  decide +kernel
def t112434 : CertTree := (.conflictDup 4 6 8 10)
theorem t112434_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,4,0,7,8] [] [] t112434 = true := by
  decide +kernel
def t112433 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t112433_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,4,0,7,8] [] [] t112433 = true := by
  decide +kernel
def t112432 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t112432_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,4,0,7,8] [10] [] t112432 = true := by
  decide +kernel
def t73184 : CertTree := (.branch false t112484 [(2,t112485),(4,t112486),(7,t112487)])
theorem t73184_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,4,0,7,6] [] [] t73184 = true := by
  dsimp only [t73184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112484_ok,t112485_ok,t112486_ok,t112487_ok]
  decide +kernel
def t73183 : CertTree := (.branch false t112480 [(2,t112481),(3,t112482),(8,t112483)])
theorem t73183_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,4,7,0,6] [] [] t73183 = true := by
  dsimp only [t73183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112480_ok,t112481_ok,t112482_ok,t112483_ok]
  decide +kernel
def t73182 : CertTree := (.branch false t112476 [(2,t112477),(4,t112478),(8,t112479)])
theorem t73182_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,4,7,0,6] [] [] t73182 = true := by
  dsimp only [t73182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112476_ok,t112477_ok,t112478_ok,t112479_ok]
  decide +kernel
def t73181 : CertTree := (.branch false t112472 [(2,t112473),(3,t112474),(7,t112475)])
theorem t73181_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,4,0,8,6] [] [] t73181 = true := by
  dsimp only [t73181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112472_ok,t112473_ok,t112474_ok,t112475_ok]
  decide +kernel
def t73180 : CertTree := (.branch false t112468 [(2,t112469),(7,t112470),(8,t112471)])
theorem t73180_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,4,0,0,6] [] [] t73180 = true := by
  dsimp only [t73180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112468_ok,t112469_ok,t112470_ok,t112471_ok]
  decide +kernel
def t73179 : CertTree := (.branch false t112464 [(2,t112465),(4,t112466),(7,t112467)])
theorem t73179_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,4,0,8,6] [] [] t73179 = true := by
  dsimp only [t73179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112464_ok,t112465_ok,t112466_ok,t112467_ok]
  decide +kernel
def t73178 : CertTree := (.branch false t112460 [(2,t112461),(4,t112462),(8,t112463)])
theorem t73178_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,4,8,0,6] [] [] t73178 = true := by
  dsimp only [t73178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112460_ok,t112461_ok,t112462_ok,t112463_ok]
  decide +kernel
def t73177 : CertTree := (.branch false t112456 [(2,t112457),(7,t112458),(8,t112459)])
theorem t73177_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,4,0,0,6] [] [] t73177 = true := by
  dsimp only [t73177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112456_ok,t112457_ok,t112458_ok,t112459_ok]
  decide +kernel
def t73176 : CertTree := (.branch false t112452 [(2,t112453),(4,t112454),(7,t112455)])
theorem t73176_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,4,0,6,7] [] [] t73176 = true := by
  dsimp only [t73176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112452_ok,t112453_ok,t112454_ok,t112455_ok]
  decide +kernel
def t73175 : CertTree := (.branch false t112448 [(2,t112449),(3,t112450),(7,t112451)])
theorem t73175_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,4,0,6,8] [] [] t73175 = true := by
  dsimp only [t73175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112448_ok,t112449_ok,t112450_ok,t112451_ok]
  decide +kernel
def t73174 : CertTree := (.branch false t112444 [(2,t112445),(4,t112446),(7,t112447)])
theorem t73174_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,4,0,6,8] [] [] t73174 = true := by
  dsimp only [t73174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112444_ok,t112445_ok,t112446_ok,t112447_ok]
  decide +kernel
def t73173 : CertTree := (.branch false t112440 [(2,t112441),(4,t112442),(7,t112443)])
theorem t73173_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,4,0,8,7] [] [] t73173 = true := by
  dsimp only [t73173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112440_ok,t112441_ok,t112442_ok,t112443_ok]
  decide +kernel
def t73172 : CertTree := (.branch false t112436 [(2,t112437),(4,t112438),(8,t112439)])
theorem t73172_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,4,8,0,7] [] [] t73172 = true := by
  dsimp only [t73172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112436_ok,t112437_ok,t112438_ok,t112439_ok]
  decide +kernel
def t73171 : CertTree := (.branch false t112432 [(2,t112433),(4,t112434),(7,t112435)])
theorem t73171_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,4,0,7,8] [] [] t73171 = true := by
  dsimp only [t73171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112432_ok,t112433_ok,t112434_ok,t112435_ok]
  decide +kernel
def t40833 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t40833_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,4,8,7,6] [] [] t40833 = true := by
  decide +kernel
def t40832 : CertTree := (.conflictDup 4 6 8 10)
theorem t40832_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,4,0,7,6] [] [] t40832 = true := by
  decide +kernel
def t40831 : CertTree := (.advance 5 7 t73184)
theorem t40831_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,4,0,7,6] [] [] t40831 = true := by
  dsimp only [t40831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73184_ok]
  decide +kernel
def t40830 : CertTree := (.dual 4 [(1,p 0x1321071a2108),(1,p 0x2108162108),(1,p 0x162108),(1,p 0x2108)] [])
theorem t40830_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,4,0,7,6] [] [] t40830 = true := by
  decide +kernel
def t40829 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t40829_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,4,0,7,6] [8] [] t40829 = true := by
  decide +kernel
def t40828 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t40828_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,4,7,8,6] [] [] t40828 = true := by
  decide +kernel
def t40827 : CertTree := (.advance 5 7 t73183)
theorem t40827_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,4,7,0,6] [] [] t40827 = true := by
  dsimp only [t40827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73183_ok]
  decide +kernel
def t40826 : CertTree := (.advance 5 7 t73182)
theorem t40826_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,4,7,0,6] [] [] t40826 = true := by
  dsimp only [t40826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73182_ok]
  decide +kernel
def t40825 : CertTree := (.conflictDup 0 3 6 8)
theorem t40825_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,4,7,0,6] [] [] t40825 = true := by
  decide +kernel
def t40824 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t40824_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,4,7,0,6] [8] [] t40824 = true := by
  decide +kernel
def t40823 : CertTree := (.advance 5 7 t73181)
theorem t40823_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,4,0,8,6] [] [] t40823 = true := by
  dsimp only [t40823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73181_ok]
  decide +kernel
def t40822 : CertTree := (.conflictDup 4 6 6 8)
theorem t40822_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,4,8,0,6] [] [] t40822 = true := by
  decide +kernel
def t40821 : CertTree := (.advance 5 7 t73180)
theorem t40821_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,4,0,0,6] [] [] t40821 = true := by
  dsimp only [t40821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73180_ok]
  decide +kernel
def t40820 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t40820_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,4,0,0,6] [] [] t40820 = true := by
  decide +kernel
def t40819 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40819_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,4,0,0,6] [8] [] t40819 = true := by
  decide +kernel
def t40818 : CertTree := (.advance 5 7 t73179)
theorem t40818_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,4,0,8,6] [] [] t40818 = true := by
  dsimp only [t40818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73179_ok]
  decide +kernel
def t40817 : CertTree := (.advance 5 7 t73178)
theorem t40817_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,4,8,0,6] [] [] t40817 = true := by
  dsimp only [t40817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73178_ok]
  decide +kernel
def t40816 : CertTree := (.advance 5 7 t73177)
theorem t40816_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,4,0,0,6] [] [] t40816 = true := by
  dsimp only [t40816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73177_ok]
  decide +kernel
def t40815 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t40815_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,4,0,0,6] [] [] t40815 = true := by
  decide +kernel
def t40814 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t40814_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,4,0,0,6] [8] [] t40814 = true := by
  decide +kernel
def t40813 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t40813_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,4,8,6,7] [] [] t40813 = true := by
  decide +kernel
def t40812 : CertTree := (.conflictDup 4 6 8 10)
theorem t40812_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,4,0,6,7] [] [] t40812 = true := by
  decide +kernel
def t40811 : CertTree := (.advance 5 7 t73176)
theorem t40811_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,4,0,6,7] [] [] t40811 = true := by
  dsimp only [t40811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73176_ok]
  decide +kernel
def t40810 : CertTree := (.dual 4 [(1,p 0x1321071a2108),(1,p 0x2108162108),(1,p 0x162108),(1,p 0x2108)] [])
theorem t40810_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,4,0,6,7] [] [] t40810 = true := by
  decide +kernel
def t40809 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t40809_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,4,0,6,7] [8] [] t40809 = true := by
  decide +kernel
def t40808 : CertTree := (.advance 5 7 t73175)
theorem t40808_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,4,0,6,8] [] [] t40808 = true := by
  dsimp only [t40808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73175_ok]
  decide +kernel
def t40807 : CertTree := (.conflictDup 4 6 6 8)
theorem t40807_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,4,8,6,0] [] [] t40807 = true := by
  decide +kernel
def t40806 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40806_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,4,0,6,0] [] [] t40806 = true := by
  decide +kernel
def t40805 : CertTree := (.dual 9999 [(769,p 0xa94a495290712830941478c41862083102),(2308,p 0xa5284210),(4615,p 0x5294)] [])
theorem t40805_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,4,0,6,0] [] [] t40805 = true := by
  decide +kernel
def t40804 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40804_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,4,0,6,0] [8] [] t40804 = true := by
  decide +kernel
def t40803 : CertTree := (.advance 5 7 t73174)
theorem t40803_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,4,0,6,8] [] [] t40803 = true := by
  dsimp only [t40803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73174_ok]
  decide +kernel
def t40802 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40802_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,4,8,6,0] [] [] t40802 = true := by
  decide +kernel
def t40801 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40801_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,4,0,6,0] [] [] t40801 = true := by
  decide +kernel
def t40800 : CertTree := (.dual 10000 [(385,p 0xa94a495290712830f1ca40e51852882942),(1153,p 0x2a529254941c420c3462902946),(5000,p 0x5294)] [])
theorem t40800_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,4,0,6,0] [] [] t40800 = true := by
  decide +kernel
def t40799 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40799_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,4,0,6,0] [8] [] t40799 = true := by
  decide +kernel
def t40798 : CertTree := (.conflictDup 4 7 8 10)
theorem t40798_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,4,0,8,7] [] [] t40798 = true := by
  decide +kernel
def t40797 : CertTree := (.dual 9998 [(444,p 0x54a4a0524e292612929134618830c2),(667,p 0x15292812938d1c318818c2),(889,p 0xa92940b1c318818c2)] [])
theorem t40797_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,4,8,0,7] [] [] t40797 = true := by
  decide +kernel
def t40796 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t40796_ok : checkTreeNode 11 72 9 [1,2,0,8,6,5,4,0,0,7] [] [] t40796 = true := by
  decide +kernel
def t40795 : CertTree := (.conflictDup 0 3 4 6)
theorem t40795_ok : checkTreeNode 11 72 9 [1,2,8,0,6,5,4,0,0,7] [] [] t40795 = true := by
  decide +kernel
def t40794 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40794_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,4,0,0,7] [8] [] t40794 = true := by
  decide +kernel
def t40793 : CertTree := (.conflictDup 4 7 8 10)
theorem t40793_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,4,0,7,8] [] [] t40793 = true := by
  decide +kernel
def t40792 : CertTree := (.conflictDup 4 7 7 9)
theorem t40792_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,4,8,7,0] [] [] t40792 = true := by
  decide +kernel
def t40791 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t40791_ok : checkTreeNode 11 72 9 [1,2,0,8,6,5,4,0,7,0] [] [] t40791 = true := by
  decide +kernel
def t40790 : CertTree := (.conflictDup 0 3 4 6)
theorem t40790_ok : checkTreeNode 11 72 9 [1,2,8,0,6,5,4,0,7,0] [] [] t40790 = true := by
  decide +kernel
def t40789 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40789_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,4,0,7,0] [8] [] t40789 = true := by
  decide +kernel
def t40788 : CertTree := (.advance 5 7 t73173)
theorem t40788_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,4,0,8,7] [] [] t40788 = true := by
  dsimp only [t40788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73173_ok]
  decide +kernel
def t40787 : CertTree := (.advance 5 7 t73172)
theorem t40787_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,4,8,0,7] [] [] t40787 = true := by
  dsimp only [t40787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73172_ok]
  decide +kernel
def t40786 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t40786_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,4,0,0,7] [] [] t40786 = true := by
  decide +kernel
def t40785 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t40785_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,4,0,0,7] [] [] t40785 = true := by
  decide +kernel
def t40784 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t40784_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,4,0,0,7] [8] [] t40784 = true := by
  decide +kernel
def t40783 : CertTree := (.advance 5 7 t73171)
theorem t40783_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,4,0,7,8] [] [] t40783 = true := by
  dsimp only [t40783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73171_ok]
  decide +kernel
def t40782 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40782_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,4,8,7,0] [] [] t40782 = true := by
  decide +kernel
def t40781 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t40781_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,4,0,7,0] [] [] t40781 = true := by
  decide +kernel
def t40780 : CertTree := (.dual 30 [(1,p 0xa94a49529071483111ca40c51852882942),(2,p 0x2a529254a41c420c3c62902946),(2,p 0x2a529229081a2948),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40780_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,4,0,7,0] [] [] t40780 = true := by
  decide +kernel
def t40779 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40779_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,4,0,7,0] [8] [] t40779 = true := by
  decide +kernel
def t19601 : CertTree := (.branch false t40829 [(2,t40830),(3,t40831),(4,t40832),(7,t40833)])
theorem t19601_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,4,0,7,6] [] [] t19601 = true := by
  dsimp only [t19601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40829_ok,t40830_ok,t40831_ok,t40832_ok,t40833_ok]
  decide +kernel
def t19600 : CertTree := (.branch false t40824 [(2,t40825),(3,t40826),(4,t40827),(8,t40828)])
theorem t19600_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,4,7,0,6] [] [] t19600 = true := by
  dsimp only [t19600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40824_ok,t40825_ok,t40826_ok,t40827_ok,t40828_ok]
  decide +kernel
def t19599 : CertTree := (.branch false t40819 [(2,t40820),(3,t40821),(7,t40822),(8,t40823)])
theorem t19599_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,4,0,0,6] [] [] t19599 = true := by
  dsimp only [t19599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40819_ok,t40820_ok,t40821_ok,t40822_ok,t40823_ok]
  decide +kernel
def t19598 : CertTree := (.branch false t40814 [(2,t40815),(4,t40816),(7,t40817),(8,t40818)])
theorem t19598_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,4,0,0,6] [] [] t19598 = true := by
  dsimp only [t19598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40814_ok,t40815_ok,t40816_ok,t40817_ok,t40818_ok]
  decide +kernel
def t19597 : CertTree := (.conflictDup 1 3 5 7)
theorem t19597_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,4,0,0,6] [] [] t19597 = true := by
  decide +kernel
def t19596 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t19596_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,4,0,0,6] [7] [] t19596 = true := by
  decide +kernel
def t19595 : CertTree := (.branch false t40809 [(2,t40810),(3,t40811),(4,t40812),(7,t40813)])
theorem t19595_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,4,0,6,7] [] [] t19595 = true := by
  dsimp only [t19595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40809_ok,t40810_ok,t40811_ok,t40812_ok,t40813_ok]
  decide +kernel
def t19594 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t19594_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,4,7,6,0] [] [] t19594 = true := by
  decide +kernel
def t19593 : CertTree := (.branch false t40804 [(2,t40805),(3,t40806),(7,t40807),(9,t40808)])
theorem t19593_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,4,0,6,0] [] [] t19593 = true := by
  dsimp only [t19593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40804_ok,t40805_ok,t40806_ok,t40807_ok,t40808_ok]
  decide +kernel
def t19592 : CertTree := (.branch false t40799 [(2,t40800),(4,t40801),(7,t40802),(9,t40803)])
theorem t19592_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,4,0,6,0] [] [] t19592 = true := by
  dsimp only [t19592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40799_ok,t40800_ok,t40801_ok,t40802_ok,t40803_ok]
  decide +kernel
def t19591 : CertTree := (.conflictDup 1 3 5 7)
theorem t19591_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,4,0,6,0] [] [] t19591 = true := by
  decide +kernel
def t19590 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t19590_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,4,0,6,0] [7] [] t19590 = true := by
  decide +kernel
def t19589 : CertTree := (.branch false t40794 [(2,t40795),(3,t40796),(7,t40797),(8,t40798)])
theorem t19589_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,4,0,0,7] [] [] t19589 = true := by
  dsimp only [t19589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40794_ok,t40795_ok,t40796_ok,t40797_ok,t40798_ok]
  decide +kernel
def t19588 : CertTree := (.branch false t40789 [(2,t40790),(3,t40791),(7,t40792),(9,t40793)])
theorem t19588_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,4,0,7,0] [] [] t19588 = true := by
  dsimp only [t19588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40789_ok,t40790_ok,t40791_ok,t40792_ok,t40793_ok]
  decide +kernel
def t19587 : CertTree := (.conflictDup 4 6 6 8)
theorem t19587_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,4,7,0,0] [] [] t19587 = true := by
  decide +kernel
def t19586 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19586_ok : checkTreeNode 11 72 8 [1,2,0,7,6,5,4,0,0,0] [] [] t19586 = true := by
  decide +kernel
def t19585 : CertTree := (.conflictDup 1 3 5 7)
theorem t19585_ok : checkTreeNode 11 72 8 [1,2,7,0,6,5,4,0,0,0] [] [] t19585 = true := by
  decide +kernel
def t19584 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t19584_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,4,0,0,0] [7] [] t19584 = true := by
  decide +kernel
def t19583 : CertTree := (.branch false t40784 [(2,t40785),(4,t40786),(7,t40787),(8,t40788)])
theorem t19583_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,4,0,0,7] [] [] t19583 = true := by
  dsimp only [t19583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40784_ok,t40785_ok,t40786_ok,t40787_ok,t40788_ok]
  decide +kernel
def t19582 : CertTree := (.branch false t40779 [(2,t40780),(4,t40781),(7,t40782),(9,t40783)])
theorem t19582_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,4,0,7,0] [] [] t19582 = true := by
  dsimp only [t19582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40779_ok,t40780_ok,t40781_ok,t40782_ok,t40783_ok]
  decide +kernel
def t19581 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19581_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,4,7,0,0] [] [] t19581 = true := by
  decide +kernel
def t19580 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19580_ok : checkTreeNode 11 72 8 [1,2,0,6,7,5,4,0,0,0] [] [] t19580 = true := by
  decide +kernel
def t19579 : CertTree := (.conflictDup 1 3 5 7)
theorem t19579_ok : checkTreeNode 11 72 8 [1,2,7,6,0,5,4,0,0,0] [] [] t19579 = true := by
  decide +kernel
def t19578 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t19578_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,4,0,0,0] [7] [] t19578 = true := by
  decide +kernel
def t7065 : CertTree := (.branch false t19596 [(2,t19597),(3,t19598),(4,t19599),(7,t19600),(8,t19601)])
theorem t7065_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,4,0,0,6] [] [] t7065 = true := by
  dsimp only [t7065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19596_ok,t19597_ok,t19598_ok,t19599_ok,t19600_ok,t19601_ok]
  decide +kernel
def t7064 : CertTree := (.branch false t19590 [(2,t19591),(3,t19592),(4,t19593),(7,t19594),(9,t19595)])
theorem t7064_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,4,0,6,0] [] [] t7064 = true := by
  dsimp only [t7064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19590_ok,t19591_ok,t19592_ok,t19593_ok,t19594_ok,t19595_ok]
  decide +kernel
def t7063 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t7063_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,4,6,0,0] [] [] t7063 = true := by
  decide +kernel
def t7062 : CertTree := (.branch false t19584 [(2,t19585),(3,t19586),(7,t19587),(8,t19588),(9,t19589)])
theorem t7062_ok : checkTreeNode 11 72 7 [1,2,0,0,6,5,4,0,0,0] [] [] t7062 = true := by
  dsimp only [t7062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19584_ok,t19585_ok,t19586_ok,t19587_ok,t19588_ok,t19589_ok]
  decide +kernel
def t7061 : CertTree := (.branch false t19578 [(2,t19579),(4,t19580),(7,t19581),(8,t19582),(9,t19583)])
theorem t7061_ok : checkTreeNode 11 72 7 [1,2,0,6,0,5,4,0,0,0] [] [] t7061 = true := by
  dsimp only [t7061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19578_ok,t19579_ok,t19580_ok,t19581_ok,t19582_ok,t19583_ok]
  decide +kernel
def t7060 : CertTree := (.conflictDup 0 3 5 7)
theorem t7060_ok : checkTreeNode 11 72 7 [1,2,6,0,0,5,4,0,0,0] [] [] t7060 = true := by
  decide +kernel
def t7059 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f34518828c2),(2,p 0x55554a41c420c3cd2c418820c2),(2,p 0xaaa521034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t7059_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,4,0,0,0] [6] [] t7059 = true := by
  decide +kernel
def t2003 : CertTree := (.branch false t7059 [(2,t7060),(3,t7061),(4,t7062),(7,t7063),(8,t7064),(9,t7065)])
theorem t2003_ok : checkTreeNode 11 72 6 [1,2,0,0,0,5,4,0,0,0] [] [] t2003 = true := by
  dsimp only [t2003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7059_ok,t7060_ok,t7061_ok,t7062_ok,t7063_ok,t7064_ok,t7065_ok]
  decide +kernel
end Pure11L72
