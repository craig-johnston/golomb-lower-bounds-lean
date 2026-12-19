import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230417 : CertTree := (.conflictDup 1 3 5 9)
theorem t230417_ok : checkTreeNode 11 72 19 [1,7,18,5,10,9,3,11,2,4] [] [] t230417 = true := by
  decide +kernel
def t230416 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230416_ok : checkTreeNode 11 72 19 [1,7,0,5,10,9,3,11,2,4] [18] [] t230416 = true := by
  decide +kernel
def t229985 : CertTree := (.branch false t230416 [(2,t230417)])
theorem t229985_ok : checkTreeNode 11 72 18 [1,7,0,5,10,9,3,11,2,4] [] [] t229985 = true := by
  dsimp only [t229985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230416_ok,t230417_ok]
  decide +kernel
def t228937 : CertTree := (.conflictDup 1 3 7 9)
theorem t228937_ok : checkTreeNode 11 72 17 [1,7,11,10,5,9,3,16,2,4] [13] [] t228937 = true := by
  decide +kernel
def t228936 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228936_ok : checkTreeNode 11 72 17 [1,7,11,10,5,9,3,0,2,4] [16,13] [] t228936 = true := by
  decide +kernel
def t228935 : CertTree := (.conflictDup 0 3 6 9)
theorem t228935_ok : checkTreeNode 11 72 17 [1,7,13,10,5,9,3,16,2,4] [11] [] t228935 = true := by
  decide +kernel
def t228934 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228934_ok : checkTreeNode 11 72 17 [1,7,13,10,5,9,3,0,2,4] [16,11] [] t228934 = true := by
  decide +kernel
def t228933 : CertTree := (.conflictDup 4 7 7 9)
theorem t228933_ok : checkTreeNode 11 72 17 [1,7,12,9,5,10,3,16,2,4] [11] [] t228933 = true := by
  decide +kernel
def t228932 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228932_ok : checkTreeNode 11 72 17 [1,7,12,9,5,10,3,0,2,4] [16,11] [] t228932 = true := by
  decide +kernel
def t228931 : CertTree := (.advance 7 10 t229985)
theorem t228931_ok : checkTreeNode 11 72 17 [1,7,0,5,10,9,3,11,2,4] [] [] t228931 = true := by
  dsimp only [t228931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229985_ok]
  decide +kernel
def t226636 : CertTree := (.branch false t228936 [(7,t228937)])
theorem t226636_ok : checkTreeNode 11 72 16 [1,7,11,10,5,9,3,0,2,4] [13] [] t226636 = true := by
  dsimp only [t226636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228936_ok,t228937_ok]
  decide +kernel
def t226635 : CertTree := (.branch false t228934 [(7,t228935)])
theorem t226635_ok : checkTreeNode 11 72 16 [1,7,13,10,5,9,3,0,2,4] [11] [] t226635 = true := by
  dsimp only [t226635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228934_ok,t228935_ok]
  decide +kernel
def t226634 : CertTree := (.branch false t228932 [(7,t228933)])
theorem t226634_ok : checkTreeNode 11 72 16 [1,7,12,9,5,10,3,0,2,4] [11] [] t226634 = true := by
  dsimp only [t226634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228932_ok,t228933_ok]
  decide +kernel
def t226633 : CertTree := (.advance 6 9 t228931)
theorem t226633_ok : checkTreeNode 11 72 16 [1,7,0,5,10,9,3,11,2,4] [] [] t226633 = true := by
  dsimp only [t226633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228931_ok]
  decide +kernel
def t222143 : CertTree := (.conflictDup 3 5 7 9)
theorem t222143_ok : checkTreeNode 11 72 15 [1,8,13,11,5,7,3,14,2,4] [] [] t222143 = true := by
  decide +kernel
def t222142 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t222142_ok : checkTreeNode 11 72 15 [1,8,13,11,5,7,3,0,2,4] [14] [] t222142 = true := by
  decide +kernel
def t222141 : CertTree := (.conflictDup 0 3 7 10)
theorem t222141_ok : checkTreeNode 11 72 15 [1,8,11,13,5,7,3,14,2,4] [] [] t222141 = true := by
  decide +kernel
def t222140 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t222140_ok : checkTreeNode 11 72 15 [1,8,11,13,5,7,3,0,2,4] [14] [] t222140 = true := by
  decide +kernel
def t222139 : CertTree := (.conflictDup 3 6 7 10)
theorem t222139_ok : checkTreeNode 11 72 15 [1,9,0,7,5,8,3,14,2,4] [] [] t222139 = true := by
  decide +kernel
def t222138 : CertTree := (.conflictDup 1 3 3 7)
theorem t222138_ok : checkTreeNode 11 72 15 [1,9,14,7,5,8,3,0,2,4] [] [] t222138 = true := by
  decide +kernel
def t222137 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t222137_ok : checkTreeNode 11 72 15 [1,9,0,7,5,8,3,0,2,4] [14] [] t222137 = true := by
  decide +kernel
def t222136 : CertTree := (.advance 3 5 t226636)
theorem t222136_ok : checkTreeNode 11 72 15 [1,7,11,10,5,9,3,0,2,4] [13] [] t222136 = true := by
  dsimp only [t222136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226636_ok]
  decide +kernel
def t222135 : CertTree := (.advance 3 5 t226635)
theorem t222135_ok : checkTreeNode 11 72 15 [1,7,13,10,5,9,3,0,2,4] [11] [] t222135 = true := by
  dsimp only [t222135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226635_ok]
  decide +kernel
def t222134 : CertTree := (.advance 4 6 t226634)
theorem t222134_ok : checkTreeNode 11 72 15 [1,7,12,9,5,10,3,0,2,4] [11] [] t222134 = true := by
  dsimp only [t222134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226634_ok]
  decide +kernel
def t222133 : CertTree := (.advance 3 5 t226633)
theorem t222133_ok : checkTreeNode 11 72 15 [1,7,0,5,10,9,3,11,2,4] [] [] t222133 = true := by
  dsimp only [t222133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226633_ok]
  decide +kernel
def t211702 : CertTree := (.conflictDup 4 7 7 9)
theorem t211702_ok : checkTreeNode 11 72 14 [1,8,0,11,5,7,3,13,2,4] [] [] t211702 = true := by
  decide +kernel
def t211701 : CertTree := (.branch false t222142 [(7,t222143)])
theorem t211701_ok : checkTreeNode 11 72 14 [1,8,13,11,5,7,3,0,2,4] [] [] t211701 = true := by
  dsimp only [t211701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222142_ok,t222143_ok]
  decide +kernel
def t211700 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t211700_ok : checkTreeNode 11 72 14 [1,8,0,11,5,7,3,0,2,4] [13] [] t211700 = true := by
  decide +kernel
def t211699 : CertTree := (.conflictDup 1 3 7 10)
theorem t211699_ok : checkTreeNode 11 72 14 [1,8,11,0,5,7,3,13,2,4] [] [] t211699 = true := by
  decide +kernel
def t211698 : CertTree := (.branch false t222140 [(7,t222141)])
theorem t211698_ok : checkTreeNode 11 72 14 [1,8,11,13,5,7,3,0,2,4] [] [] t211698 = true := by
  dsimp only [t211698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222140_ok,t222141_ok]
  decide +kernel
def t211697 : CertTree := (.dual 12 [(1,p 0x15290714830a41478c41852082902)] [])
theorem t211697_ok : checkTreeNode 11 72 14 [1,8,11,0,5,7,3,0,2,4] [13] [] t211697 = true := by
  decide +kernel
def t211696 : CertTree := (.branch false t222137 [(2,t222138),(7,t222139)])
theorem t211696_ok : checkTreeNode 11 72 14 [1,9,0,7,5,8,3,0,2,4] [] [] t211696 = true := by
  dsimp only [t211696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222137_ok,t222138_ok,t222139_ok]
  decide +kernel
def t211695 : CertTree := (.conflictDup 4 7 7 10)
theorem t211695_ok : checkTreeNode 11 72 14 [1,9,8,7,5,11,3,13,2,4] [] [] t211695 = true := by
  decide +kernel
def t211694 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211694_ok : checkTreeNode 11 72 14 [1,9,8,7,5,11,3,0,2,4] [13] [] t211694 = true := by
  decide +kernel
def t211693 : CertTree := (.conflictDup 0 3 7 10)
theorem t211693_ok : checkTreeNode 11 72 14 [1,7,11,10,5,9,3,13,2,4] [] [] t211693 = true := by
  decide +kernel
def t211692 : CertTree := (.advance 4 6 t222136)
theorem t211692_ok : checkTreeNode 11 72 14 [1,7,11,10,5,9,3,0,2,4] [13] [] t211692 = true := by
  dsimp only [t211692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222136_ok]
  decide +kernel
def t211691 : CertTree := (.conflictDup 3 5 7 9)
theorem t211691_ok : checkTreeNode 11 72 14 [1,7,0,10,5,9,3,13,2,4] [11] [] t211691 = true := by
  decide +kernel
def t211690 : CertTree := (.advance 4 6 t222135)
theorem t211690_ok : checkTreeNode 11 72 14 [1,7,13,10,5,9,3,0,2,4] [11] [] t211690 = true := by
  dsimp only [t211690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222135_ok]
  decide +kernel
def t211689 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211689_ok : checkTreeNode 11 72 14 [1,7,0,10,5,9,3,0,2,4] [13,11] [] t211689 = true := by
  decide +kernel
def t211688 : CertTree := (.advance 3 5 t222134)
theorem t211688_ok : checkTreeNode 11 72 14 [1,7,12,9,5,10,3,0,2,4] [11] [] t211688 = true := by
  dsimp only [t211688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222134_ok]
  decide +kernel
def t211687 : CertTree := (.conflictDup 4 6 7 9)
theorem t211687_ok : checkTreeNode 11 72 14 [1,9,0,5,7,8,3,13,2,4] [] [] t211687 = true := by
  decide +kernel
def t211686 : CertTree := (.conflictDup 2 4 4 7)
theorem t211686_ok : checkTreeNode 11 72 14 [1,9,13,5,7,8,3,0,2,4] [] [] t211686 = true := by
  decide +kernel
def t211685 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t211685_ok : checkTreeNode 11 72 14 [1,9,0,5,7,8,3,0,2,4] [13] [] t211685 = true := by
  decide +kernel
def t211684 : CertTree := (.conflictDup 0 4 6 10)
theorem t211684_ok : checkTreeNode 11 72 14 [1,9,7,5,0,8,3,13,2,4] [] [] t211684 = true := by
  decide +kernel
def t211683 : CertTree := (.conflictDup 1 4 4 6)
theorem t211683_ok : checkTreeNode 11 72 14 [1,9,7,5,13,8,3,0,2,4] [] [] t211683 = true := by
  decide +kernel
def t211682 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t211682_ok : checkTreeNode 11 72 14 [1,9,7,5,0,8,3,0,2,4] [13] [] t211682 = true := by
  decide +kernel
def t211681 : CertTree := (.advance 6 8 t222133)
theorem t211681_ok : checkTreeNode 11 72 14 [1,7,0,5,10,9,3,11,2,4] [] [] t211681 = true := by
  dsimp only [t211681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222133_ok]
  decide +kernel
def t191114 : CertTree := (.branch false t211700 [(2,t211701),(7,t211702)])
theorem t191114_ok : checkTreeNode 11 72 13 [1,8,0,11,5,7,3,0,2,4] [] [] t191114 = true := by
  dsimp only [t191114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211700_ok,t211701_ok,t211702_ok]
  decide +kernel
def t191113 : CertTree := (.branch false t211697 [(3,t211698),(7,t211699)])
theorem t191113_ok : checkTreeNode 11 72 13 [1,8,11,0,5,7,3,0,2,4] [] [] t191113 = true := by
  dsimp only [t191113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211697_ok,t211698_ok,t211699_ok]
  decide +kernel
def t191112 : CertTree := (.advance 4 6 t211696)
theorem t191112_ok : checkTreeNode 11 72 13 [1,9,0,7,5,8,3,0,2,4] [] [] t191112 = true := by
  dsimp only [t191112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211696_ok]
  decide +kernel
def t191111 : CertTree := (.branch false t211694 [(7,t211695)])
theorem t191111_ok : checkTreeNode 11 72 13 [1,9,8,7,5,11,3,0,2,4] [] [] t191111 = true := by
  dsimp only [t191111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211694_ok,t211695_ok]
  decide +kernel
def t191110 : CertTree := (.branch false t211692 [(7,t211693)])
theorem t191110_ok : checkTreeNode 11 72 13 [1,7,11,10,5,9,3,0,2,4] [] [] t191110 = true := by
  dsimp only [t191110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211692_ok,t211693_ok]
  decide +kernel
def t191109 : CertTree := (.branch false t211689 [(2,t211690),(7,t211691)])
theorem t191109_ok : checkTreeNode 11 72 13 [1,7,0,10,5,9,3,0,2,4] [11] [] t191109 = true := by
  dsimp only [t191109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211689_ok,t211690_ok,t211691_ok]
  decide +kernel
def t191108 : CertTree := (.conflictDup 4 7 7 10)
theorem t191108_ok : checkTreeNode 11 72 13 [1,7,0,9,5,10,3,12,2,4] [11] [] t191108 = true := by
  decide +kernel
def t191107 : CertTree := (.advance 5 7 t211688)
theorem t191107_ok : checkTreeNode 11 72 13 [1,7,12,9,5,10,3,0,2,4] [11] [] t191107 = true := by
  dsimp only [t191107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211688_ok]
  decide +kernel
def t191106 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191106_ok : checkTreeNode 11 72 13 [1,7,0,9,5,10,3,0,2,4] [12,11] [] t191106 = true := by
  decide +kernel
def t191105 : CertTree := (.conflictDup 4 7 7 10)
theorem t191105_ok : checkTreeNode 11 72 13 [1,7,9,0,5,10,3,12,2,4] [11] [] t191105 = true := by
  decide +kernel
def t191104 : CertTree := (.conflictDup 0 3 3 5)
theorem t191104_ok : checkTreeNode 11 72 13 [1,7,9,12,5,10,3,0,2,4] [11] [] t191104 = true := by
  decide +kernel
def t191103 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t191103_ok : checkTreeNode 11 72 13 [1,7,9,0,5,10,3,0,2,4] [12,11] [] t191103 = true := by
  decide +kernel
def t191102 : CertTree := (.conflictDup 4 6 7 10)
theorem t191102_ok : checkTreeNode 11 72 13 [1,8,0,5,11,7,3,12,2,4] [] [] t191102 = true := by
  decide +kernel
def t191101 : CertTree := (.conflictDup 0 3 4 7)
theorem t191101_ok : checkTreeNode 11 72 13 [1,8,12,5,11,7,3,0,2,4] [] [] t191101 = true := by
  decide +kernel
def t191100 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t191100_ok : checkTreeNode 11 72 13 [1,8,0,5,11,7,3,0,2,4] [12] [] t191100 = true := by
  decide +kernel
def t191099 : CertTree := (.conflictDup 1 4 5 9)
theorem t191099_ok : checkTreeNode 11 72 13 [1,8,11,5,0,7,3,12,2,4] [] [] t191099 = true := by
  decide +kernel
def t191098 : CertTree := (.conflictDup 1 3 4 6)
theorem t191098_ok : checkTreeNode 11 72 13 [1,8,11,5,12,7,3,0,2,4] [] [] t191098 = true := by
  decide +kernel
def t191097 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t191097_ok : checkTreeNode 11 72 13 [1,8,11,5,0,7,3,0,2,4] [12] [] t191097 = true := by
  decide +kernel
def t191096 : CertTree := (.branch false t211685 [(2,t211686),(7,t211687)])
theorem t191096_ok : checkTreeNode 11 72 13 [1,9,0,5,7,8,3,0,2,4] [] [] t191096 = true := by
  dsimp only [t191096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211685_ok,t211686_ok,t211687_ok]
  decide +kernel
def t191095 : CertTree := (.branch false t211682 [(4,t211683),(7,t211684)])
theorem t191095_ok : checkTreeNode 11 72 13 [1,9,7,5,0,8,3,0,2,4] [] [] t191095 = true := by
  dsimp only [t191095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211682_ok,t211683_ok,t211684_ok]
  decide +kernel
def t191094 : CertTree := (.advance 7 9 t211681)
theorem t191094_ok : checkTreeNode 11 72 13 [1,7,0,5,10,9,3,11,2,4] [] [] t191094 = true := by
  dsimp only [t191094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211681_ok]
  decide +kernel
def t161575 : CertTree := (.conflictDup 2 4 7 10)
theorem t161575_ok : checkTreeNode 11 72 12 [1,0,9,8,5,7,3,11,2,4] [] [] t161575 = true := by
  decide +kernel
def t161574 : CertTree := (.conflictDup 0 2 4 6)
theorem t161574_ok : checkTreeNode 11 72 12 [1,11,9,8,5,7,3,0,2,4] [] [] t161574 = true := by
  decide +kernel
def t161573 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161573_ok : checkTreeNode 11 72 12 [1,0,9,8,5,7,3,0,2,4] [11] [] t161573 = true := by
  decide +kernel
def t161572 : CertTree := (.conflictDup 2 4 7 10)
theorem t161572_ok : checkTreeNode 11 72 12 [1,0,8,9,5,7,3,11,2,4] [] [] t161572 = true := by
  decide +kernel
def t161571 : CertTree := (.conflictDup 0 2 4 6)
theorem t161571_ok : checkTreeNode 11 72 12 [1,11,8,9,5,7,3,0,2,4] [] [] t161571 = true := by
  decide +kernel
def t161570 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161570_ok : checkTreeNode 11 72 12 [1,0,8,9,5,7,3,0,2,4] [11] [] t161570 = true := by
  decide +kernel
def t161569 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t161569_ok : checkTreeNode 11 72 12 [1,8,0,0,5,7,3,11,2,4] [] [] t161569 = true := by
  decide +kernel
def t161568 : CertTree := (.advance 4 6 t191114)
theorem t161568_ok : checkTreeNode 11 72 12 [1,8,0,11,5,7,3,0,2,4] [] [] t161568 = true := by
  dsimp only [t161568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191114_ok]
  decide +kernel
def t161567 : CertTree := (.advance 4 6 t191113)
theorem t161567_ok : checkTreeNode 11 72 12 [1,8,11,0,5,7,3,0,2,4] [] [] t161567 = true := by
  dsimp only [t161567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191113_ok]
  decide +kernel
def t161566 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t161566_ok : checkTreeNode 11 72 12 [1,8,0,0,5,7,3,0,2,4] [11] [] t161566 = true := by
  decide +kernel
def t161565 : CertTree := (.advance 3 5 t191112)
theorem t161565_ok : checkTreeNode 11 72 12 [1,9,0,7,5,8,3,0,2,4] [] [] t161565 = true := by
  dsimp only [t161565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191112_ok]
  decide +kernel
def t161564 : CertTree := (.conflictDup 1 3 7 10)
theorem t161564_ok : checkTreeNode 11 72 12 [1,9,8,7,5,0,3,11,2,4] [] [] t161564 = true := by
  decide +kernel
def t161563 : CertTree := (.advance 3 5 t191111)
theorem t161563_ok : checkTreeNode 11 72 12 [1,9,8,7,5,11,3,0,2,4] [] [] t161563 = true := by
  dsimp only [t161563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191111_ok]
  decide +kernel
def t161562 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t161562_ok : checkTreeNode 11 72 12 [1,9,8,7,5,0,3,0,2,4] [11] [] t161562 = true := by
  decide +kernel
def t161561 : CertTree := (.conflictDup 5 7 7 9)
theorem t161561_ok : checkTreeNode 11 72 12 [1,8,0,7,5,10,3,11,2,4] [] [] t161561 = true := by
  decide +kernel
def t161560 : CertTree := (.conflictDup 2 4 4 7)
theorem t161560_ok : checkTreeNode 11 72 12 [1,8,11,7,5,10,3,0,2,4] [] [] t161560 = true := by
  decide +kernel
def t161559 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t161559_ok : checkTreeNode 11 72 12 [1,8,0,7,5,10,3,0,2,4] [11] [] t161559 = true := by
  decide +kernel
def t161558 : CertTree := (.conflictDup 2 4 7 10)
theorem t161558_ok : checkTreeNode 11 72 12 [1,8,10,7,5,0,3,11,2,4] [] [] t161558 = true := by
  decide +kernel
def t161557 : CertTree := (.conflictDup 0 3 4 7)
theorem t161557_ok : checkTreeNode 11 72 12 [1,8,10,7,5,11,3,0,2,4] [] [] t161557 = true := by
  decide +kernel
def t161556 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t161556_ok : checkTreeNode 11 72 12 [1,8,10,7,5,0,3,0,2,4] [11] [] t161556 = true := by
  decide +kernel
def t161555 : CertTree := (.conflictDup 0 3 7 10)
theorem t161555_ok : checkTreeNode 11 72 12 [1,9,7,8,5,0,3,11,2,4] [] [] t161555 = true := by
  decide +kernel
def t161554 : CertTree := (.conflictDup 1 3 4 6)
theorem t161554_ok : checkTreeNode 11 72 12 [1,9,7,8,5,11,3,0,2,4] [] [] t161554 = true := by
  decide +kernel
def t161553 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t161553_ok : checkTreeNode 11 72 12 [1,9,7,8,5,0,3,0,2,4] [11] [] t161553 = true := by
  decide +kernel
def t161552 : CertTree := (.conflictDup 4 7 7 10)
theorem t161552_ok : checkTreeNode 11 72 12 [1,7,0,10,5,9,3,11,2,4] [] [] t161552 = true := by
  decide +kernel
def t161551 : CertTree := (.advance 5 7 t191110)
theorem t161551_ok : checkTreeNode 11 72 12 [1,7,11,10,5,9,3,0,2,4] [] [] t161551 = true := by
  dsimp only [t161551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191110_ok]
  decide +kernel
def t161550 : CertTree := (.advance 5 7 t191109)
theorem t161550_ok : checkTreeNode 11 72 12 [1,7,0,10,5,9,3,0,2,4] [11] [] t161550 = true := by
  dsimp only [t161550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191109_ok]
  decide +kernel
def t161549 : CertTree := (.conflictDup 4 6 7 10)
theorem t161549_ok : checkTreeNode 11 72 12 [1,7,0,9,5,11,3,10,2,4] [] [] t161549 = true := by
  decide +kernel
def t161548 : CertTree := (.conflictDup 0 3 6 10)
theorem t161548_ok : checkTreeNode 11 72 12 [1,7,11,9,5,0,3,10,2,4] [] [] t161548 = true := by
  decide +kernel
def t161547 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t161547_ok : checkTreeNode 11 72 12 [1,7,0,9,5,0,3,10,2,4] [11] [] t161547 = true := by
  decide +kernel
def t161546 : CertTree := (.conflictDup 5 7 7 9)
theorem t161546_ok : checkTreeNode 11 72 12 [1,7,0,9,5,10,3,11,2,4] [] [] t161546 = true := by
  decide +kernel
def t161545 : CertTree := (.conflictDup 1 3 4 7)
theorem t161545_ok : checkTreeNode 11 72 12 [1,7,11,9,5,10,3,0,2,4] [] [] t161545 = true := by
  decide +kernel
def t161544 : CertTree := (.branch false t191106 [(2,t191107),(7,t191108)])
theorem t161544_ok : checkTreeNode 11 72 12 [1,7,0,9,5,10,3,0,2,4] [11] [] t161544 = true := by
  dsimp only [t161544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191106_ok,t191107_ok,t191108_ok]
  decide +kernel
def t161543 : CertTree := (.conflictDup 1 3 7 10)
theorem t161543_ok : checkTreeNode 11 72 12 [1,7,10,9,5,0,3,11,2,4] [] [] t161543 = true := by
  decide +kernel
def t161542 : CertTree := (.conflictDup 3 5 5 7)
theorem t161542_ok : checkTreeNode 11 72 12 [1,7,10,9,5,11,3,0,2,4] [] [] t161542 = true := by
  decide +kernel
def t161541 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t161541_ok : checkTreeNode 11 72 12 [1,7,10,9,5,0,3,0,2,4] [11] [] t161541 = true := by
  decide +kernel
def t161540 : CertTree := (.conflictDup 0 3 7 10)
theorem t161540_ok : checkTreeNode 11 72 12 [1,7,9,0,5,10,3,11,2,4] [] [] t161540 = true := by
  decide +kernel
def t161539 : CertTree := (.conflictDup 1 3 3 5)
theorem t161539_ok : checkTreeNode 11 72 12 [1,7,9,11,5,10,3,0,2,4] [] [] t161539 = true := by
  decide +kernel
def t161538 : CertTree := (.branch false t191103 [(3,t191104),(7,t191105)])
theorem t161538_ok : checkTreeNode 11 72 12 [1,7,9,0,5,10,3,0,2,4] [11] [] t161538 = true := by
  dsimp only [t161538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191103_ok,t191104_ok,t191105_ok]
  decide +kernel
def t161537 : CertTree := (.conflictDup 0 3 7 10)
theorem t161537_ok : checkTreeNode 11 72 12 [1,7,9,10,5,0,3,11,2,4] [] [] t161537 = true := by
  decide +kernel
def t161536 : CertTree := (.conflictDup 2 4 4 7)
theorem t161536_ok : checkTreeNode 11 72 12 [1,7,9,10,5,11,3,0,2,4] [] [] t161536 = true := by
  decide +kernel
def t161535 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t161535_ok : checkTreeNode 11 72 12 [1,7,9,10,5,0,3,0,2,4] [11] [] t161535 = true := by
  decide +kernel
def t161534 : CertTree := (.conflictDup 3 5 7 9)
theorem t161534_ok : checkTreeNode 11 72 12 [1,0,9,5,8,7,3,11,2,4] [] [] t161534 = true := by
  decide +kernel
def t161533 : CertTree := (.conflictDup 1 3 3 6)
theorem t161533_ok : checkTreeNode 11 72 12 [1,11,9,5,8,7,3,0,2,4] [] [] t161533 = true := by
  decide +kernel
def t161532 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161532_ok : checkTreeNode 11 72 12 [1,0,9,5,8,7,3,0,2,4] [11] [] t161532 = true := by
  decide +kernel
def t161531 : CertTree := (.conflictDup 2 4 7 9)
theorem t161531_ok : checkTreeNode 11 72 12 [1,0,8,5,9,7,3,11,2,4] [] [] t161531 = true := by
  decide +kernel
def t161530 : CertTree := (.conflictDup 1 3 4 7)
theorem t161530_ok : checkTreeNode 11 72 12 [1,11,8,5,9,7,3,0,2,4] [] [] t161530 = true := by
  decide +kernel
def t161529 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161529_ok : checkTreeNode 11 72 12 [1,0,8,5,9,7,3,0,2,4] [11] [] t161529 = true := by
  decide +kernel
def t161528 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t161528_ok : checkTreeNode 11 72 12 [1,8,0,5,0,7,3,11,2,4] [] [] t161528 = true := by
  decide +kernel
def t161527 : CertTree := (.branch false t191100 [(2,t191101),(7,t191102)])
theorem t161527_ok : checkTreeNode 11 72 12 [1,8,0,5,11,7,3,0,2,4] [] [] t161527 = true := by
  dsimp only [t161527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191100_ok,t191101_ok,t191102_ok]
  decide +kernel
def t161526 : CertTree := (.branch false t191097 [(4,t191098),(7,t191099)])
theorem t161526_ok : checkTreeNode 11 72 12 [1,8,11,5,0,7,3,0,2,4] [] [] t161526 = true := by
  dsimp only [t161526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191097_ok,t191098_ok,t191099_ok]
  decide +kernel
def t161525 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161525_ok : checkTreeNode 11 72 12 [1,8,0,5,0,7,3,0,2,4] [11] [] t161525 = true := by
  decide +kernel
def t161524 : CertTree := (.advance 3 5 t191096)
theorem t161524_ok : checkTreeNode 11 72 12 [1,9,0,5,7,8,3,0,2,4] [] [] t161524 = true := by
  dsimp only [t161524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191096_ok]
  decide +kernel
def t161523 : CertTree := (.conflictDup 1 3 7 10)
theorem t161523_ok : checkTreeNode 11 72 12 [1,9,8,5,7,0,3,11,2,4] [] [] t161523 = true := by
  decide +kernel
def t161522 : CertTree := (.conflictDup 0 3 4 6)
theorem t161522_ok : checkTreeNode 11 72 12 [1,9,8,5,7,11,3,0,2,4] [] [] t161522 = true := by
  decide +kernel
def t161521 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161521_ok : checkTreeNode 11 72 12 [1,9,8,5,7,0,3,0,2,4] [11] [] t161521 = true := by
  decide +kernel
def t161520 : CertTree := (.conflictDup 4 6 7 10)
theorem t161520_ok : checkTreeNode 11 72 12 [1,8,0,5,7,10,3,11,2,4] [] [] t161520 = true := by
  decide +kernel
def t161519 : CertTree := (.conflictDup 0 3 4 7)
theorem t161519_ok : checkTreeNode 11 72 12 [1,8,11,5,7,10,3,0,2,4] [] [] t161519 = true := by
  decide +kernel
def t161518 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t161518_ok : checkTreeNode 11 72 12 [1,8,0,5,7,10,3,0,2,4] [11] [] t161518 = true := by
  decide +kernel
def t161517 : CertTree := (.dual 5 [(1,p 0x1e318a),(2,p 0x318c)] [])
theorem t161517_ok : checkTreeNode 11 72 12 [1,8,10,5,7,0,3,11,2,4] [] [] t161517 = true := by
  decide +kernel
def t161516 : CertTree := (.conflictDup 1 3 4 6)
theorem t161516_ok : checkTreeNode 11 72 12 [1,8,10,5,7,11,3,0,2,4] [] [] t161516 = true := by
  decide +kernel
def t161515 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t161515_ok : checkTreeNode 11 72 12 [1,8,10,5,7,0,3,0,2,4] [11] [] t161515 = true := by
  decide +kernel
def t161514 : CertTree := (.advance 2 4 t191095)
theorem t161514_ok : checkTreeNode 11 72 12 [1,9,7,5,0,8,3,0,2,4] [] [] t161514 = true := by
  dsimp only [t161514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191095_ok]
  decide +kernel
def t161513 : CertTree := (.conflictDup 0 3 7 10)
theorem t161513_ok : checkTreeNode 11 72 12 [1,9,7,5,8,0,3,11,2,4] [] [] t161513 = true := by
  decide +kernel
def t161512 : CertTree := (.conflictDup 0 4 4 7)
theorem t161512_ok : checkTreeNode 11 72 12 [1,9,7,5,8,11,3,0,2,4] [] [] t161512 = true := by
  decide +kernel
def t161511 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161511_ok : checkTreeNode 11 72 12 [1,9,7,5,8,0,3,0,2,4] [11] [] t161511 = true := by
  decide +kernel
def t161510 : CertTree := (.conflictDup 5 7 7 9)
theorem t161510_ok : checkTreeNode 11 72 12 [1,8,7,5,0,10,3,11,2,4] [] [] t161510 = true := by
  decide +kernel
def t161509 : CertTree := (.conflictDup 0 4 4 6)
theorem t161509_ok : checkTreeNode 11 72 12 [1,8,7,5,11,10,3,0,2,4] [] [] t161509 = true := by
  decide +kernel
def t161508 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t161508_ok : checkTreeNode 11 72 12 [1,8,7,5,0,10,3,0,2,4] [11] [] t161508 = true := by
  decide +kernel
def t161507 : CertTree := (.advance 5 7 t191094)
theorem t161507_ok : checkTreeNode 11 72 12 [1,7,0,5,10,9,3,11,2,4] [] [] t161507 = true := by
  dsimp only [t161507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191094_ok]
  decide +kernel
def t161506 : CertTree := (.conflictDup 0 3 4 6)
theorem t161506_ok : checkTreeNode 11 72 12 [1,7,11,5,10,9,3,0,2,4] [] [] t161506 = true := by
  decide +kernel
def t161505 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t161505_ok : checkTreeNode 11 72 12 [1,7,0,5,10,9,3,0,2,4] [11] [] t161505 = true := by
  decide +kernel
def t161504 : CertTree := (.conflictDup 1 3 7 10)
theorem t161504_ok : checkTreeNode 11 72 12 [1,7,10,5,0,9,3,11,2,4] [] [] t161504 = true := by
  decide +kernel
def t161503 : CertTree := (.conflictDup 0 4 4 7)
theorem t161503_ok : checkTreeNode 11 72 12 [1,7,10,5,11,9,3,0,2,4] [] [] t161503 = true := by
  decide +kernel
def t161502 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72903146)] [])
theorem t161502_ok : checkTreeNode 11 72 12 [1,7,10,5,0,9,3,0,2,4] [11] [] t161502 = true := by
  decide +kernel
def t161501 : CertTree := (.conflictDup 3 5 5 7)
theorem t161501_ok : checkTreeNode 11 72 12 [1,7,0,5,9,11,3,10,2,4] [] [] t161501 = true := by
  decide +kernel
def t161500 : CertTree := (.conflictDup 2 4 7 10)
theorem t161500_ok : checkTreeNode 11 72 12 [1,7,11,5,9,0,3,10,2,4] [] [] t161500 = true := by
  decide +kernel
def t161499 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t161499_ok : checkTreeNode 11 72 12 [1,7,0,5,9,0,3,10,2,4] [11] [] t161499 = true := by
  decide +kernel
def t161498 : CertTree := (.conflictDup 5 7 7 9)
theorem t161498_ok : checkTreeNode 11 72 12 [1,7,0,5,9,10,3,11,2,4] [] [] t161498 = true := by
  decide +kernel
def t161497 : CertTree := (.conflictDup 0 3 4 6)
theorem t161497_ok : checkTreeNode 11 72 12 [1,7,11,5,9,10,3,0,2,4] [] [] t161497 = true := by
  decide +kernel
def t161496 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t161496_ok : checkTreeNode 11 72 12 [1,7,0,5,9,10,3,0,2,4] [11] [] t161496 = true := by
  decide +kernel
def t161495 : CertTree := (.conflictDup 1 3 7 10)
theorem t161495_ok : checkTreeNode 11 72 12 [1,7,10,5,9,0,3,11,2,4] [] [] t161495 = true := by
  decide +kernel
def t161494 : CertTree := (.conflictDup 3 5 5 7)
theorem t161494_ok : checkTreeNode 11 72 12 [1,7,10,5,9,11,3,0,2,4] [] [] t161494 = true := by
  decide +kernel
def t161493 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t161493_ok : checkTreeNode 11 72 12 [1,7,10,5,9,0,3,0,2,4] [11] [] t161493 = true := by
  decide +kernel
def t161492 : CertTree := (.conflictDup 0 3 7 10)
theorem t161492_ok : checkTreeNode 11 72 12 [1,7,9,5,0,10,3,11,2,4] [] [] t161492 = true := by
  decide +kernel
def t161491 : CertTree := (.conflictDup 1 4 4 6)
theorem t161491_ok : checkTreeNode 11 72 12 [1,7,9,5,11,10,3,0,2,4] [] [] t161491 = true := by
  decide +kernel
def t161490 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t161490_ok : checkTreeNode 11 72 12 [1,7,9,5,0,10,3,0,2,4] [11] [] t161490 = true := by
  decide +kernel
def t161489 : CertTree := (.conflictDup 0 3 7 10)
theorem t161489_ok : checkTreeNode 11 72 12 [1,7,9,5,10,0,3,11,2,4] [] [] t161489 = true := by
  decide +kernel
def t161488 : CertTree := (.conflictDup 2 4 5 7)
theorem t161488_ok : checkTreeNode 11 72 12 [1,7,9,5,10,11,3,0,2,4] [] [] t161488 = true := by
  decide +kernel
def t161487 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161487_ok : checkTreeNode 11 72 12 [1,7,9,5,10,0,3,0,2,4] [11] [] t161487 = true := by
  decide +kernel
def t125196 : CertTree := (.branch false t161573 [(1,t161574),(7,t161575)])
theorem t125196_ok : checkTreeNode 11 72 11 [1,0,9,8,5,7,3,0,2,4] [] [] t125196 = true := by
  dsimp only [t125196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161573_ok,t161574_ok,t161575_ok]
  decide +kernel
def t125195 : CertTree := (.branch false t161570 [(1,t161571),(7,t161572)])
theorem t125195_ok : checkTreeNode 11 72 11 [1,0,8,9,5,7,3,0,2,4] [] [] t125195 = true := by
  dsimp only [t125195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161570_ok,t161571_ok,t161572_ok]
  decide +kernel
def t125194 : CertTree := (.branch false t161566 [(2,t161567),(3,t161568),(7,t161569)])
theorem t125194_ok : checkTreeNode 11 72 11 [1,8,0,0,5,7,3,0,2,4] [] [] t125194 = true := by
  dsimp only [t125194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161566_ok,t161567_ok,t161568_ok,t161569_ok]
  decide +kernel
def t125193 : CertTree := (.advance 5 7 t161565)
theorem t125193_ok : checkTreeNode 11 72 11 [1,9,0,7,5,8,3,0,2,4] [] [] t125193 = true := by
  dsimp only [t125193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161565_ok]
  decide +kernel
def t125192 : CertTree := (.branch false t161562 [(5,t161563),(7,t161564)])
theorem t125192_ok : checkTreeNode 11 72 11 [1,9,8,7,5,0,3,0,2,4] [] [] t125192 = true := by
  dsimp only [t125192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161562_ok,t161563_ok,t161564_ok]
  decide +kernel
def t125191 : CertTree := (.conflictDup 3 5 7 9)
theorem t125191_ok : checkTreeNode 11 72 11 [1,8,0,7,5,0,3,10,2,4] [] [] t125191 = true := by
  decide +kernel
def t125190 : CertTree := (.branch false t161559 [(2,t161560),(7,t161561)])
theorem t125190_ok : checkTreeNode 11 72 11 [1,8,0,7,5,10,3,0,2,4] [] [] t125190 = true := by
  dsimp only [t125190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161559_ok,t161560_ok,t161561_ok]
  decide +kernel
def t125189 : CertTree := (.branch false t161556 [(5,t161557),(7,t161558)])
theorem t125189_ok : checkTreeNode 11 72 11 [1,8,10,7,5,0,3,0,2,4] [] [] t125189 = true := by
  dsimp only [t125189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161556_ok,t161557_ok,t161558_ok]
  decide +kernel
def t125188 : CertTree := (.dual 13 [(1,p 0x2a520e4c731439882c518828c2),(1,p 0x2a4a0e3c7314318824318818c2)] [])
theorem t125188_ok : checkTreeNode 11 72 11 [1,8,0,7,5,0,3,0,2,4] [10] [] t125188 = true := by
  decide +kernel
def t125187 : CertTree := (.conflictDup 5 7 7 9)
theorem t125187_ok : checkTreeNode 11 72 11 [1,0,7,8,5,9,3,10,2,4] [] [] t125187 = true := by
  decide +kernel
def t125186 : CertTree := (.conflictDup 1 3 4 7)
theorem t125186_ok : checkTreeNode 11 72 11 [1,10,7,8,5,9,3,0,2,4] [] [] t125186 = true := by
  decide +kernel
def t125185 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125185_ok : checkTreeNode 11 72 11 [1,0,7,8,5,9,3,0,2,4] [10] [] t125185 = true := by
  decide +kernel
def t125184 : CertTree := (.branch false t161553 [(5,t161554),(7,t161555)])
theorem t125184_ok : checkTreeNode 11 72 11 [1,9,7,8,5,0,3,0,2,4] [] [] t125184 = true := by
  dsimp only [t125184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161553_ok,t161554_ok,t161555_ok]
  decide +kernel
def t125183 : CertTree := (.conflictDup 0 3 7 10)
theorem t125183_ok : checkTreeNode 11 72 11 [1,8,7,0,5,0,3,10,2,4] [] [] t125183 = true := by
  decide +kernel
def t125182 : CertTree := (.conflictDup 1 3 4 6)
theorem t125182_ok : checkTreeNode 11 72 11 [1,8,7,0,5,10,3,0,2,4] [] [] t125182 = true := by
  decide +kernel
def t125181 : CertTree := (.conflictDup 1 3 3 5)
theorem t125181_ok : checkTreeNode 11 72 11 [1,8,7,10,5,0,3,0,2,4] [] [] t125181 = true := by
  decide +kernel
def t125180 : CertTree := (.dual 16 [(1,p 0x2a520e3c731468a41842082102),(2,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t125180_ok : checkTreeNode 11 72 11 [1,8,7,0,5,0,3,0,2,4] [10] [] t125180 = true := by
  decide +kernel
def t125179 : CertTree := (.conflictDup 5 7 7 9)
theorem t125179_ok : checkTreeNode 11 72 11 [1,7,0,0,5,9,3,10,2,4] [] [] t125179 = true := by
  decide +kernel
def t125178 : CertTree := (.branch false t161550 [(2,t161551),(7,t161552)])
theorem t125178_ok : checkTreeNode 11 72 11 [1,7,0,10,5,9,3,0,2,4] [] [] t125178 = true := by
  dsimp only [t125178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161550_ok,t161551_ok,t161552_ok]
  decide +kernel
def t125177 : CertTree := (.conflictDup 1 3 4 7)
theorem t125177_ok : checkTreeNode 11 72 11 [1,7,10,0,5,9,3,0,2,4] [] [] t125177 = true := by
  decide +kernel
def t125176 : CertTree := (.dual 5 [(1,p 0xa92838d24318818c2),(1,p 0x1218c6)] [])
theorem t125176_ok : checkTreeNode 11 72 11 [1,7,0,0,5,9,3,0,2,4] [10] [] t125176 = true := by
  decide +kernel
def t125175 : CertTree := (.branch false t161547 [(2,t161548),(5,t161549)])
theorem t125175_ok : checkTreeNode 11 72 11 [1,7,0,9,5,0,3,10,2,4] [] [] t125175 = true := by
  dsimp only [t125175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161547_ok,t161548_ok,t161549_ok]
  decide +kernel
def t125174 : CertTree := (.branch false t161544 [(2,t161545),(7,t161546)])
theorem t125174_ok : checkTreeNode 11 72 11 [1,7,0,9,5,10,3,0,2,4] [] [] t125174 = true := by
  dsimp only [t125174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161544_ok,t161545_ok,t161546_ok]
  decide +kernel
def t125173 : CertTree := (.branch false t161541 [(5,t161542),(7,t161543)])
theorem t125173_ok : checkTreeNode 11 72 11 [1,7,10,9,5,0,3,0,2,4] [] [] t125173 = true := by
  dsimp only [t125173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161541_ok,t161542_ok,t161543_ok]
  decide +kernel
def t125172 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t125172_ok : checkTreeNode 11 72 11 [1,7,0,9,5,0,3,0,2,4] [10] [] t125172 = true := by
  decide +kernel
def t125171 : CertTree := (.conflictDup 1 3 7 10)
theorem t125171_ok : checkTreeNode 11 72 11 [1,7,9,0,5,0,3,10,2,4] [] [] t125171 = true := by
  decide +kernel
def t125170 : CertTree := (.branch false t161538 [(3,t161539),(7,t161540)])
theorem t125170_ok : checkTreeNode 11 72 11 [1,7,9,0,5,10,3,0,2,4] [] [] t125170 = true := by
  dsimp only [t125170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161538_ok,t161539_ok,t161540_ok]
  decide +kernel
def t125169 : CertTree := (.branch false t161535 [(5,t161536),(7,t161537)])
theorem t125169_ok : checkTreeNode 11 72 11 [1,7,9,10,5,0,3,0,2,4] [] [] t125169 = true := by
  dsimp only [t125169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161535_ok,t161536_ok,t161537_ok]
  decide +kernel
def t125168 : CertTree := (.dual 16 [(1,p 0x2a520e3c731468a41842082102),(2,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t125168_ok : checkTreeNode 11 72 11 [1,7,9,0,5,0,3,0,2,4] [10] [] t125168 = true := by
  decide +kernel
def t125167 : CertTree := (.branch false t161532 [(1,t161533),(7,t161534)])
theorem t125167_ok : checkTreeNode 11 72 11 [1,0,9,5,8,7,3,0,2,4] [] [] t125167 = true := by
  dsimp only [t125167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161532_ok,t161533_ok,t161534_ok]
  decide +kernel
def t125166 : CertTree := (.branch false t161529 [(1,t161530),(7,t161531)])
theorem t125166_ok : checkTreeNode 11 72 11 [1,0,8,5,9,7,3,0,2,4] [] [] t125166 = true := by
  dsimp only [t125166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161529_ok,t161530_ok,t161531_ok]
  decide +kernel
def t125165 : CertTree := (.branch false t161525 [(2,t161526),(4,t161527),(7,t161528)])
theorem t125165_ok : checkTreeNode 11 72 11 [1,8,0,5,0,7,3,0,2,4] [] [] t125165 = true := by
  dsimp only [t125165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161525_ok,t161526_ok,t161527_ok,t161528_ok]
  decide +kernel
def t125164 : CertTree := (.conflictDup 3 5 7 9)
theorem t125164_ok : checkTreeNode 11 72 11 [1,0,9,5,7,8,3,10,2,4] [] [] t125164 = true := by
  decide +kernel
def t125163 : CertTree := (.conflictDup 0 2 5 7)
theorem t125163_ok : checkTreeNode 11 72 11 [1,10,9,5,7,8,3,0,2,4] [] [] t125163 = true := by
  decide +kernel
def t125162 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125162_ok : checkTreeNode 11 72 11 [1,0,9,5,7,8,3,0,2,4] [10] [] t125162 = true := by
  decide +kernel
def t125161 : CertTree := (.advance 5 7 t161524)
theorem t125161_ok : checkTreeNode 11 72 11 [1,9,0,5,7,8,3,0,2,4] [] [] t125161 = true := by
  dsimp only [t125161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161524_ok]
  decide +kernel
def t125160 : CertTree := (.branch false t161521 [(5,t161522),(7,t161523)])
theorem t125160_ok : checkTreeNode 11 72 11 [1,9,8,5,7,0,3,0,2,4] [] [] t125160 = true := by
  dsimp only [t125160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161521_ok,t161522_ok,t161523_ok]
  decide +kernel
def t125159 : CertTree := (.conflictDup 3 5 7 9)
theorem t125159_ok : checkTreeNode 11 72 11 [1,8,0,5,7,0,3,10,2,4] [] [] t125159 = true := by
  decide +kernel
def t125158 : CertTree := (.branch false t161518 [(2,t161519),(7,t161520)])
theorem t125158_ok : checkTreeNode 11 72 11 [1,8,0,5,7,10,3,0,2,4] [] [] t125158 = true := by
  dsimp only [t125158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161518_ok,t161519_ok,t161520_ok]
  decide +kernel
def t125157 : CertTree := (.branch false t161515 [(5,t161516),(7,t161517)])
theorem t125157_ok : checkTreeNode 11 72 11 [1,8,10,5,7,0,3,0,2,4] [] [] t125157 = true := by
  dsimp only [t125157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161515_ok,t161516_ok,t161517_ok]
  decide +kernel
def t125156 : CertTree := (.dual 13 [(1,p 0x2a520e4c731439882c518828c2),(1,p 0x2a4a0e3c7314318824318818c2)] [])
theorem t125156_ok : checkTreeNode 11 72 11 [1,8,0,5,7,0,3,0,2,4] [10] [] t125156 = true := by
  decide +kernel
def t125155 : CertTree := (.conflictDup 2 4 7 9)
theorem t125155_ok : checkTreeNode 11 72 11 [1,0,7,5,9,8,3,10,2,4] [] [] t125155 = true := by
  decide +kernel
def t125154 : CertTree := (.conflictDup 0 2 5 7)
theorem t125154_ok : checkTreeNode 11 72 11 [1,10,7,5,9,8,3,0,2,4] [] [] t125154 = true := by
  decide +kernel
def t125153 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125153_ok : checkTreeNode 11 72 11 [1,0,7,5,9,8,3,0,2,4] [10] [] t125153 = true := by
  decide +kernel
def t125152 : CertTree := (.advance 5 7 t161514)
theorem t125152_ok : checkTreeNode 11 72 11 [1,9,7,5,0,8,3,0,2,4] [] [] t125152 = true := by
  dsimp only [t125152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161514_ok]
  decide +kernel
def t125151 : CertTree := (.branch false t161511 [(5,t161512),(7,t161513)])
theorem t125151_ok : checkTreeNode 11 72 11 [1,9,7,5,8,0,3,0,2,4] [] [] t125151 = true := by
  dsimp only [t125151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161511_ok,t161512_ok,t161513_ok]
  decide +kernel
def t125150 : CertTree := (.conflictDup 0 3 7 10)
theorem t125150_ok : checkTreeNode 11 72 11 [1,8,7,5,0,0,3,10,2,4] [] [] t125150 = true := by
  decide +kernel
def t125149 : CertTree := (.branch false t161508 [(4,t161509),(7,t161510)])
theorem t125149_ok : checkTreeNode 11 72 11 [1,8,7,5,0,10,3,0,2,4] [] [] t125149 = true := by
  dsimp only [t125149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161508_ok,t161509_ok,t161510_ok]
  decide +kernel
def t125148 : CertTree := (.conflictDup 1 3 3 5)
theorem t125148_ok : checkTreeNode 11 72 11 [1,8,7,5,10,0,3,0,2,4] [] [] t125148 = true := by
  decide +kernel
def t125147 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t125147_ok : checkTreeNode 11 72 11 [1,8,7,5,0,0,3,0,2,4] [10] [] t125147 = true := by
  decide +kernel
def t125146 : CertTree := (.conflictDup 5 7 7 9)
theorem t125146_ok : checkTreeNode 11 72 11 [1,7,0,5,0,9,3,10,2,4] [] [] t125146 = true := by
  decide +kernel
def t125145 : CertTree := (.branch false t161505 [(2,t161506),(7,t161507)])
theorem t125145_ok : checkTreeNode 11 72 11 [1,7,0,5,10,9,3,0,2,4] [] [] t125145 = true := by
  dsimp only [t125145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161505_ok,t161506_ok,t161507_ok]
  decide +kernel
def t125144 : CertTree := (.branch false t161502 [(4,t161503),(7,t161504)])
theorem t125144_ok : checkTreeNode 11 72 11 [1,7,10,5,0,9,3,0,2,4] [] [] t125144 = true := by
  dsimp only [t125144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161502_ok,t161503_ok,t161504_ok]
  decide +kernel
def t125143 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t125143_ok : checkTreeNode 11 72 11 [1,7,0,5,0,9,3,0,2,4] [10] [] t125143 = true := by
  decide +kernel
def t125142 : CertTree := (.branch false t161499 [(2,t161500),(5,t161501)])
theorem t125142_ok : checkTreeNode 11 72 11 [1,7,0,5,9,0,3,10,2,4] [] [] t125142 = true := by
  dsimp only [t125142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161499_ok,t161500_ok,t161501_ok]
  decide +kernel
def t125141 : CertTree := (.branch false t161496 [(2,t161497),(7,t161498)])
theorem t125141_ok : checkTreeNode 11 72 11 [1,7,0,5,9,10,3,0,2,4] [] [] t125141 = true := by
  dsimp only [t125141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161496_ok,t161497_ok,t161498_ok]
  decide +kernel
def t125140 : CertTree := (.branch false t161493 [(5,t161494),(7,t161495)])
theorem t125140_ok : checkTreeNode 11 72 11 [1,7,10,5,9,0,3,0,2,4] [] [] t125140 = true := by
  dsimp only [t125140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161493_ok,t161494_ok,t161495_ok]
  decide +kernel
def t125139 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t125139_ok : checkTreeNode 11 72 11 [1,7,0,5,9,0,3,0,2,4] [10] [] t125139 = true := by
  decide +kernel
def t125138 : CertTree := (.conflictDup 1 3 7 10)
theorem t125138_ok : checkTreeNode 11 72 11 [1,7,9,5,0,0,3,10,2,4] [] [] t125138 = true := by
  decide +kernel
def t125137 : CertTree := (.branch false t161490 [(4,t161491),(7,t161492)])
theorem t125137_ok : checkTreeNode 11 72 11 [1,7,9,5,0,10,3,0,2,4] [] [] t125137 = true := by
  dsimp only [t125137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161490_ok,t161491_ok,t161492_ok]
  decide +kernel
def t125136 : CertTree := (.branch false t161487 [(5,t161488),(7,t161489)])
theorem t125136_ok : checkTreeNode 11 72 11 [1,7,9,5,10,0,3,0,2,4] [] [] t125136 = true := by
  dsimp only [t125136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161487_ok,t161488_ok,t161489_ok]
  decide +kernel
def t125135 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t125135_ok : checkTreeNode 11 72 11 [1,7,9,5,0,0,3,0,2,4] [10] [] t125135 = true := by
  decide +kernel
def t86298 : CertTree := (.conflictDup 4 7 7 10)
theorem t86298_ok : checkTreeNode 11 72 10 [1,0,0,8,5,7,3,9,2,4] [] [] t86298 = true := by
  decide +kernel
def t86297 : CertTree := (.advance 5 7 t125196)
theorem t86297_ok : checkTreeNode 11 72 10 [1,0,9,8,5,7,3,0,2,4] [] [] t86297 = true := by
  dsimp only [t86297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125196_ok]
  decide +kernel
def t86296 : CertTree := (.conflictDup 0 2 5 7)
theorem t86296_ok : checkTreeNode 11 72 10 [1,9,0,8,5,7,3,0,2,4] [] [] t86296 = true := by
  decide +kernel
def t86295 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86295_ok : checkTreeNode 11 72 10 [1,0,0,8,5,7,3,0,2,4] [9] [] t86295 = true := by
  decide +kernel
def t86294 : CertTree := (.conflictDup 4 7 7 10)
theorem t86294_ok : checkTreeNode 11 72 10 [1,0,8,0,5,7,3,9,2,4] [] [] t86294 = true := by
  decide +kernel
def t86293 : CertTree := (.advance 5 7 t125195)
theorem t86293_ok : checkTreeNode 11 72 10 [1,0,8,9,5,7,3,0,2,4] [] [] t86293 = true := by
  dsimp only [t86293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125195_ok]
  decide +kernel
def t86292 : CertTree := (.conflictDup 0 2 5 7)
theorem t86292_ok : checkTreeNode 11 72 10 [1,9,8,0,5,7,3,0,2,4] [] [] t86292 = true := by
  decide +kernel
def t86291 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t86291_ok : checkTreeNode 11 72 10 [1,0,8,0,5,7,3,0,2,4] [9] [] t86291 = true := by
  decide +kernel
def t86290 : CertTree := (.advance 5 7 t125194)
theorem t86290_ok : checkTreeNode 11 72 10 [1,8,0,0,5,7,3,0,2,4] [] [] t86290 = true := by
  dsimp only [t86290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125194_ok]
  decide +kernel
def t86289 : CertTree := (.conflictDup 5 7 7 9)
theorem t86289_ok : checkTreeNode 11 72 10 [1,0,0,7,5,8,3,9,2,4] [] [] t86289 = true := by
  decide +kernel
def t86288 : CertTree := (.conflictDup 2 4 4 7)
theorem t86288_ok : checkTreeNode 11 72 10 [1,0,9,7,5,8,3,0,2,4] [] [] t86288 = true := by
  decide +kernel
def t86287 : CertTree := (.advance 0 2 t125193)
theorem t86287_ok : checkTreeNode 11 72 10 [1,9,0,7,5,8,3,0,2,4] [] [] t86287 = true := by
  dsimp only [t86287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125193_ok]
  decide +kernel
def t86286 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86286_ok : checkTreeNode 11 72 10 [1,0,0,7,5,8,3,0,2,4] [9] [] t86286 = true := by
  decide +kernel
def t86285 : CertTree := (.conflictDup 2 4 7 10)
theorem t86285_ok : checkTreeNode 11 72 10 [1,0,8,7,5,0,3,9,2,4] [] [] t86285 = true := by
  decide +kernel
def t86284 : CertTree := (.conflictDup 3 5 5 7)
theorem t86284_ok : checkTreeNode 11 72 10 [1,0,8,7,5,9,3,0,2,4] [] [] t86284 = true := by
  decide +kernel
def t86283 : CertTree := (.advance 0 2 t125192)
theorem t86283_ok : checkTreeNode 11 72 10 [1,9,8,7,5,0,3,0,2,4] [] [] t86283 = true := by
  dsimp only [t86283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125192_ok]
  decide +kernel
def t86282 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86282_ok : checkTreeNode 11 72 10 [1,0,8,7,5,0,3,0,2,4] [9] [] t86282 = true := by
  decide +kernel
def t86281 : CertTree := (.branch false t125188 [(2,t125189),(5,t125190),(7,t125191)])
theorem t86281_ok : checkTreeNode 11 72 10 [1,8,0,7,5,0,3,0,2,4] [] [] t86281 = true := by
  dsimp only [t86281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125188_ok,t125189_ok,t125190_ok,t125191_ok]
  decide +kernel
def t86280 : CertTree := (.conflictDup 5 7 7 9)
theorem t86280_ok : checkTreeNode 11 72 10 [1,0,7,0,5,8,3,9,2,4] [] [] t86280 = true := by
  decide +kernel
def t86279 : CertTree := (.conflictDup 2 4 4 7)
theorem t86279_ok : checkTreeNode 11 72 10 [1,0,7,9,5,8,3,0,2,4] [] [] t86279 = true := by
  decide +kernel
def t86278 : CertTree := (.conflictDup 1 3 4 7)
theorem t86278_ok : checkTreeNode 11 72 10 [1,9,7,0,5,8,3,0,2,4] [] [] t86278 = true := by
  decide +kernel
def t86277 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t86277_ok : checkTreeNode 11 72 10 [1,0,7,0,5,8,3,0,2,4] [9] [] t86277 = true := by
  decide +kernel
def t86276 : CertTree := (.conflictDup 2 4 7 10)
theorem t86276_ok : checkTreeNode 11 72 10 [1,0,7,8,5,0,3,9,2,4] [] [] t86276 = true := by
  decide +kernel
def t86275 : CertTree := (.branch false t125185 [(1,t125186),(7,t125187)])
theorem t86275_ok : checkTreeNode 11 72 10 [1,0,7,8,5,9,3,0,2,4] [] [] t86275 = true := by
  dsimp only [t86275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125185_ok,t125186_ok,t125187_ok]
  decide +kernel
def t86274 : CertTree := (.advance 0 2 t125184)
theorem t86274_ok : checkTreeNode 11 72 10 [1,9,7,8,5,0,3,0,2,4] [] [] t86274 = true := by
  dsimp only [t86274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125184_ok]
  decide +kernel
def t86273 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86273_ok : checkTreeNode 11 72 10 [1,0,7,8,5,0,3,0,2,4] [9] [] t86273 = true := by
  decide +kernel
def t86272 : CertTree := (.branch false t125180 [(3,t125181),(5,t125182),(7,t125183)])
theorem t86272_ok : checkTreeNode 11 72 10 [1,8,7,0,5,0,3,0,2,4] [] [] t86272 = true := by
  dsimp only [t86272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125180_ok,t125181_ok,t125182_ok,t125183_ok]
  decide +kernel
def t86271 : CertTree := (.dual 4 [(1,p 0x78c628b1c318818c2),(1,p 0x18c61618c6)] [])
theorem t86271_ok : checkTreeNode 11 72 10 [1,7,0,0,5,0,3,9,2,4] [] [] t86271 = true := by
  decide +kernel
def t86270 : CertTree := (.branch false t125176 [(2,t125177),(3,t125178),(7,t125179)])
theorem t86270_ok : checkTreeNode 11 72 10 [1,7,0,0,5,9,3,0,2,4] [] [] t86270 = true := by
  dsimp only [t86270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125176_ok,t125177_ok,t125178_ok,t125179_ok]
  decide +kernel
def t86269 : CertTree := (.branch false t125172 [(2,t125173),(5,t125174),(7,t125175)])
theorem t86269_ok : checkTreeNode 11 72 10 [1,7,0,9,5,0,3,0,2,4] [] [] t86269 = true := by
  dsimp only [t86269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125172_ok,t125173_ok,t125174_ok,t125175_ok]
  decide +kernel
def t86268 : CertTree := (.branch false t125168 [(3,t125169),(5,t125170),(7,t125171)])
theorem t86268_ok : checkTreeNode 11 72 10 [1,7,9,0,5,0,3,0,2,4] [] [] t86268 = true := by
  dsimp only [t86268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125168_ok,t125169_ok,t125170_ok,t125171_ok]
  decide +kernel
def t86267 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628d2c318818c2),(1666,p 0x18c61218c6)] [])
theorem t86267_ok : checkTreeNode 11 72 10 [1,7,0,0,5,0,3,0,2,4] [9] [] t86267 = true := by
  decide +kernel
def t86266 : CertTree := (.conflictDup 4 6 7 10)
theorem t86266_ok : checkTreeNode 11 72 10 [1,0,0,5,8,7,3,9,2,4] [] [] t86266 = true := by
  decide +kernel
def t86265 : CertTree := (.advance 5 7 t125167)
theorem t86265_ok : checkTreeNode 11 72 10 [1,0,9,5,8,7,3,0,2,4] [] [] t86265 = true := by
  dsimp only [t86265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125167_ok]
  decide +kernel
def t86264 : CertTree := (.conflictDup 0 2 5 7)
theorem t86264_ok : checkTreeNode 11 72 10 [1,9,0,5,8,7,3,0,2,4] [] [] t86264 = true := by
  decide +kernel
def t86263 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86263_ok : checkTreeNode 11 72 10 [1,0,0,5,8,7,3,0,2,4] [9] [] t86263 = true := by
  decide +kernel
def t86262 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86262_ok : checkTreeNode 11 72 10 [1,0,8,5,0,7,3,9,2,4] [] [] t86262 = true := by
  decide +kernel
def t86261 : CertTree := (.advance 5 7 t125166)
theorem t86261_ok : checkTreeNode 11 72 10 [1,0,8,5,9,7,3,0,2,4] [] [] t86261 = true := by
  dsimp only [t86261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125166_ok]
  decide +kernel
def t86260 : CertTree := (.conflictDup 0 2 5 7)
theorem t86260_ok : checkTreeNode 11 72 10 [1,9,8,5,0,7,3,0,2,4] [] [] t86260 = true := by
  decide +kernel
def t86259 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86259_ok : checkTreeNode 11 72 10 [1,0,8,5,0,7,3,0,2,4] [9] [] t86259 = true := by
  decide +kernel
def t86258 : CertTree := (.advance 5 7 t125165)
theorem t86258_ok : checkTreeNode 11 72 10 [1,8,0,5,0,7,3,0,2,4] [] [] t86258 = true := by
  dsimp only [t86258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125165_ok]
  decide +kernel
def t86257 : CertTree := (.conflictDup 4 6 7 10)
theorem t86257_ok : checkTreeNode 11 72 10 [1,0,0,5,7,8,3,9,2,4] [] [] t86257 = true := by
  decide +kernel
def t86256 : CertTree := (.branch false t125162 [(1,t125163),(7,t125164)])
theorem t86256_ok : checkTreeNode 11 72 10 [1,0,9,5,7,8,3,0,2,4] [] [] t86256 = true := by
  dsimp only [t86256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125162_ok,t125163_ok,t125164_ok]
  decide +kernel
def t86255 : CertTree := (.advance 0 2 t125161)
theorem t86255_ok : checkTreeNode 11 72 10 [1,9,0,5,7,8,3,0,2,4] [] [] t86255 = true := by
  dsimp only [t86255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125161_ok]
  decide +kernel
def t86254 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86254_ok : checkTreeNode 11 72 10 [1,0,0,5,7,8,3,0,2,4] [9] [] t86254 = true := by
  decide +kernel
def t86253 : CertTree := (.conflictDup 3 5 6 8)
theorem t86253_ok : checkTreeNode 11 72 10 [1,0,8,5,7,0,3,9,2,4] [] [] t86253 = true := by
  decide +kernel
def t86252 : CertTree := (.conflictDup 3 5 5 7)
theorem t86252_ok : checkTreeNode 11 72 10 [1,0,8,5,7,9,3,0,2,4] [] [] t86252 = true := by
  decide +kernel
def t86251 : CertTree := (.advance 0 2 t125160)
theorem t86251_ok : checkTreeNode 11 72 10 [1,9,8,5,7,0,3,0,2,4] [] [] t86251 = true := by
  dsimp only [t86251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125160_ok]
  decide +kernel
def t86250 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86250_ok : checkTreeNode 11 72 10 [1,0,8,5,7,0,3,0,2,4] [9] [] t86250 = true := by
  decide +kernel
def t86249 : CertTree := (.branch false t125156 [(2,t125157),(5,t125158),(7,t125159)])
theorem t86249_ok : checkTreeNode 11 72 10 [1,8,0,5,7,0,3,0,2,4] [] [] t86249 = true := by
  dsimp only [t86249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125156_ok,t125157_ok,t125158_ok,t125159_ok]
  decide +kernel
def t86248 : CertTree := (.conflictDup 5 7 7 9)
theorem t86248_ok : checkTreeNode 11 72 10 [1,0,7,5,0,8,3,9,2,4] [] [] t86248 = true := by
  decide +kernel
def t86247 : CertTree := (.branch false t125153 [(1,t125154),(7,t125155)])
theorem t86247_ok : checkTreeNode 11 72 10 [1,0,7,5,9,8,3,0,2,4] [] [] t86247 = true := by
  dsimp only [t86247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125153_ok,t125154_ok,t125155_ok]
  decide +kernel
def t86246 : CertTree := (.advance 0 2 t125152)
theorem t86246_ok : checkTreeNode 11 72 10 [1,9,7,5,0,8,3,0,2,4] [] [] t86246 = true := by
  dsimp only [t86246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125152_ok]
  decide +kernel
def t86245 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86245_ok : checkTreeNode 11 72 10 [1,0,7,5,0,8,3,0,2,4] [9] [] t86245 = true := by
  decide +kernel
def t86244 : CertTree := (.conflictDup 2 4 6 8)
theorem t86244_ok : checkTreeNode 11 72 10 [1,0,7,5,8,0,3,9,2,4] [] [] t86244 = true := by
  decide +kernel
def t86243 : CertTree := (.conflictDup 2 4 5 7)
theorem t86243_ok : checkTreeNode 11 72 10 [1,0,7,5,8,9,3,0,2,4] [] [] t86243 = true := by
  decide +kernel
def t86242 : CertTree := (.advance 0 2 t125151)
theorem t86242_ok : checkTreeNode 11 72 10 [1,9,7,5,8,0,3,0,2,4] [] [] t86242 = true := by
  dsimp only [t86242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125151_ok]
  decide +kernel
def t86241 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86241_ok : checkTreeNode 11 72 10 [1,0,7,5,8,0,3,0,2,4] [9] [] t86241 = true := by
  decide +kernel
def t86240 : CertTree := (.branch false t125147 [(4,t125148),(5,t125149),(7,t125150)])
theorem t86240_ok : checkTreeNode 11 72 10 [1,8,7,5,0,0,3,0,2,4] [] [] t86240 = true := by
  dsimp only [t86240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125147_ok,t125148_ok,t125149_ok,t125150_ok]
  decide +kernel
def t86239 : CertTree := (.dual 10001 [(1667,p 0x796294824318818c2),(3333,p 0xf2c529018c6)] [])
theorem t86239_ok : checkTreeNode 11 72 10 [1,7,0,5,0,0,3,9,2,4] [] [] t86239 = true := by
  decide +kernel
def t86238 : CertTree := (.branch false t125143 [(2,t125144),(4,t125145),(7,t125146)])
theorem t86238_ok : checkTreeNode 11 72 10 [1,7,0,5,0,9,3,0,2,4] [] [] t86238 = true := by
  dsimp only [t86238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125143_ok,t125144_ok,t125145_ok,t125146_ok]
  decide +kernel
def t86237 : CertTree := (.branch false t125139 [(2,t125140),(5,t125141),(7,t125142)])
theorem t86237_ok : checkTreeNode 11 72 10 [1,7,0,5,9,0,3,0,2,4] [] [] t86237 = true := by
  dsimp only [t86237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125139_ok,t125140_ok,t125141_ok,t125142_ok]
  decide +kernel
def t86236 : CertTree := (.branch false t125135 [(4,t125136),(5,t125137),(7,t125138)])
theorem t86236_ok : checkTreeNode 11 72 10 [1,7,9,5,0,0,3,0,2,4] [] [] t86236 = true := by
  dsimp only [t86236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125135_ok,t125136_ok,t125137_ok,t125138_ok]
  decide +kernel
def t86235 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t86235_ok : checkTreeNode 11 72 10 [1,7,0,5,0,0,3,0,2,4] [9] [] t86235 = true := by
  decide +kernel
def t51824 : CertTree := (.conflictDup 5 7 7 9)
theorem t51824_ok : checkTreeNode 11 72 9 [1,0,0,0,5,7,3,8,2,4] [] [] t51824 = true := by
  decide +kernel
def t51823 : CertTree := (.branch false t86295 [(1,t86296),(2,t86297),(7,t86298)])
theorem t51823_ok : checkTreeNode 11 72 9 [1,0,0,8,5,7,3,0,2,4] [] [] t51823 = true := by
  dsimp only [t51823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86295_ok,t86296_ok,t86297_ok,t86298_ok]
  decide +kernel
def t51822 : CertTree := (.branch false t86291 [(1,t86292),(3,t86293),(7,t86294)])
theorem t51822_ok : checkTreeNode 11 72 9 [1,0,8,0,5,7,3,0,2,4] [] [] t51822 = true := by
  dsimp only [t51822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86291_ok,t86292_ok,t86293_ok,t86294_ok]
  decide +kernel
def t51821 : CertTree := (.advance 0 2 t86290)
theorem t51821_ok : checkTreeNode 11 72 9 [1,8,0,0,5,7,3,0,2,4] [] [] t51821 = true := by
  dsimp only [t51821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86290_ok]
  decide +kernel
def t51820 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t51820_ok : checkTreeNode 11 72 9 [1,0,0,0,5,7,3,0,2,4] [8] [] t51820 = true := by
  decide +kernel
def t51819 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t51819_ok : checkTreeNode 11 72 9 [1,0,0,7,5,0,3,8,2,4] [] [] t51819 = true := by
  decide +kernel
def t51818 : CertTree := (.branch false t86286 [(1,t86287),(2,t86288),(7,t86289)])
theorem t51818_ok : checkTreeNode 11 72 9 [1,0,0,7,5,8,3,0,2,4] [] [] t51818 = true := by
  dsimp only [t51818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86286_ok,t86287_ok,t86288_ok,t86289_ok]
  decide +kernel
def t51817 : CertTree := (.branch false t86282 [(1,t86283),(5,t86284),(7,t86285)])
theorem t51817_ok : checkTreeNode 11 72 9 [1,0,8,7,5,0,3,0,2,4] [] [] t51817 = true := by
  dsimp only [t51817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86282_ok,t86283_ok,t86284_ok,t86285_ok]
  decide +kernel
def t51816 : CertTree := (.advance 0 2 t86281)
theorem t51816_ok : checkTreeNode 11 72 9 [1,8,0,7,5,0,3,0,2,4] [] [] t51816 = true := by
  dsimp only [t51816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86281_ok]
  decide +kernel
def t51815 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t51815_ok : checkTreeNode 11 72 9 [1,0,0,7,5,0,3,0,2,4] [8] [] t51815 = true := by
  decide +kernel
def t51814 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t51814_ok : checkTreeNode 11 72 9 [1,0,7,0,5,0,3,8,2,4] [] [] t51814 = true := by
  decide +kernel
def t51813 : CertTree := (.branch false t86277 [(1,t86278),(3,t86279),(7,t86280)])
theorem t51813_ok : checkTreeNode 11 72 9 [1,0,7,0,5,8,3,0,2,4] [] [] t51813 = true := by
  dsimp only [t51813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86277_ok,t86278_ok,t86279_ok,t86280_ok]
  decide +kernel
def t51812 : CertTree := (.branch false t86273 [(1,t86274),(5,t86275),(7,t86276)])
theorem t51812_ok : checkTreeNode 11 72 9 [1,0,7,8,5,0,3,0,2,4] [] [] t51812 = true := by
  dsimp only [t51812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86273_ok,t86274_ok,t86275_ok,t86276_ok]
  decide +kernel
def t51811 : CertTree := (.advance 0 2 t86272)
theorem t51811_ok : checkTreeNode 11 72 9 [1,8,7,0,5,0,3,0,2,4] [] [] t51811 = true := by
  dsimp only [t51811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86272_ok]
  decide +kernel
def t51810 : CertTree := (.dual 10001 [(714,p 0x54a41c88e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0x44841c78e628b10830e1882)] [])
theorem t51810_ok : checkTreeNode 11 72 9 [1,0,7,0,5,0,3,0,2,4] [8] [] t51810 = true := by
  decide +kernel
def t51809 : CertTree := (.branch false t86267 [(2,t86268),(3,t86269),(5,t86270),(7,t86271)])
theorem t51809_ok : checkTreeNode 11 72 9 [1,7,0,0,5,0,3,0,2,4] [] [] t51809 = true := by
  dsimp only [t51809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86267_ok,t86268_ok,t86269_ok,t86270_ok,t86271_ok]
  decide +kernel
def t51808 : CertTree := (.conflictDup 5 7 7 9)
theorem t51808_ok : checkTreeNode 11 72 9 [1,0,0,5,0,7,3,8,2,4] [] [] t51808 = true := by
  decide +kernel
def t51807 : CertTree := (.branch false t86263 [(1,t86264),(2,t86265),(7,t86266)])
theorem t51807_ok : checkTreeNode 11 72 9 [1,0,0,5,8,7,3,0,2,4] [] [] t51807 = true := by
  dsimp only [t51807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86263_ok,t86264_ok,t86265_ok,t86266_ok]
  decide +kernel
def t51806 : CertTree := (.branch false t86259 [(1,t86260),(4,t86261),(7,t86262)])
theorem t51806_ok : checkTreeNode 11 72 9 [1,0,8,5,0,7,3,0,2,4] [] [] t51806 = true := by
  dsimp only [t51806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86259_ok,t86260_ok,t86261_ok,t86262_ok]
  decide +kernel
def t51805 : CertTree := (.advance 0 2 t86258)
theorem t51805_ok : checkTreeNode 11 72 9 [1,8,0,5,0,7,3,0,2,4] [] [] t51805 = true := by
  dsimp only [t51805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86258_ok]
  decide +kernel
def t51804 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t51804_ok : checkTreeNode 11 72 9 [1,0,0,5,0,7,3,0,2,4] [8] [] t51804 = true := by
  decide +kernel
def t51803 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t51803_ok : checkTreeNode 11 72 9 [1,0,0,5,7,0,3,8,2,4] [] [] t51803 = true := by
  decide +kernel
def t51802 : CertTree := (.branch false t86254 [(1,t86255),(2,t86256),(7,t86257)])
theorem t51802_ok : checkTreeNode 11 72 9 [1,0,0,5,7,8,3,0,2,4] [] [] t51802 = true := by
  dsimp only [t51802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86254_ok,t86255_ok,t86256_ok,t86257_ok]
  decide +kernel
def t51801 : CertTree := (.branch false t86250 [(1,t86251),(5,t86252),(7,t86253)])
theorem t51801_ok : checkTreeNode 11 72 9 [1,0,8,5,7,0,3,0,2,4] [] [] t51801 = true := by
  dsimp only [t51801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86250_ok,t86251_ok,t86252_ok,t86253_ok]
  decide +kernel
def t51800 : CertTree := (.advance 0 2 t86249)
theorem t51800_ok : checkTreeNode 11 72 9 [1,8,0,5,7,0,3,0,2,4] [] [] t51800 = true := by
  dsimp only [t51800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86249_ok]
  decide +kernel
def t51799 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t51799_ok : checkTreeNode 11 72 9 [1,0,0,5,7,0,3,0,2,4] [8] [] t51799 = true := by
  decide +kernel
def t51798 : CertTree := (.dual 2 [(1,p 0x3cb14a40a1082)] [])
theorem t51798_ok : checkTreeNode 11 72 9 [1,0,7,5,0,0,3,8,2,4] [] [] t51798 = true := by
  decide +kernel
def t51797 : CertTree := (.branch false t86245 [(1,t86246),(4,t86247),(7,t86248)])
theorem t51797_ok : checkTreeNode 11 72 9 [1,0,7,5,0,8,3,0,2,4] [] [] t51797 = true := by
  dsimp only [t51797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86245_ok,t86246_ok,t86247_ok,t86248_ok]
  decide +kernel
def t51796 : CertTree := (.branch false t86241 [(1,t86242),(5,t86243),(7,t86244)])
theorem t51796_ok : checkTreeNode 11 72 9 [1,0,7,5,8,0,3,0,2,4] [] [] t51796 = true := by
  dsimp only [t51796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86241_ok,t86242_ok,t86243_ok,t86244_ok]
  decide +kernel
def t51795 : CertTree := (.advance 0 2 t86240)
theorem t51795_ok : checkTreeNode 11 72 9 [1,8,7,5,0,0,3,0,2,4] [] [] t51795 = true := by
  dsimp only [t51795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86240_ok]
  decide +kernel
def t51794 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t51794_ok : checkTreeNode 11 72 9 [1,0,7,5,0,0,3,0,2,4] [8] [] t51794 = true := by
  decide +kernel
def t51793 : CertTree := (.branch false t86235 [(2,t86236),(4,t86237),(5,t86238),(7,t86239)])
theorem t51793_ok : checkTreeNode 11 72 9 [1,7,0,5,0,0,3,0,2,4] [] [] t51793 = true := by
  dsimp only [t51793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86235_ok,t86236_ok,t86237_ok,t86238_ok,t86239_ok]
  decide +kernel
def t26579 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t26579_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,3,7,2,4] [] [] t26579 = true := by
  decide +kernel
def t26578 : CertTree := (.branch false t51820 [(1,t51821),(2,t51822),(3,t51823),(7,t51824)])
theorem t26578_ok : checkTreeNode 11 72 8 [1,0,0,0,5,7,3,0,2,4] [] [] t26578 = true := by
  dsimp only [t26578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51820_ok,t51821_ok,t51822_ok,t51823_ok,t51824_ok]
  decide +kernel
def t26577 : CertTree := (.branch false t51815 [(1,t51816),(2,t51817),(5,t51818),(7,t51819)])
theorem t26577_ok : checkTreeNode 11 72 8 [1,0,0,7,5,0,3,0,2,4] [] [] t26577 = true := by
  dsimp only [t26577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51815_ok,t51816_ok,t51817_ok,t51818_ok,t51819_ok]
  decide +kernel
def t26576 : CertTree := (.branch false t51810 [(1,t51811),(3,t51812),(5,t51813),(7,t51814)])
theorem t26576_ok : checkTreeNode 11 72 8 [1,0,7,0,5,0,3,0,2,4] [] [] t26576 = true := by
  dsimp only [t26576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51810_ok,t51811_ok,t51812_ok,t51813_ok,t51814_ok]
  decide +kernel
def t26575 : CertTree := (.advance 0 2 t51809)
theorem t26575_ok : checkTreeNode 11 72 8 [1,7,0,0,5,0,3,0,2,4] [] [] t26575 = true := by
  dsimp only [t26575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51809_ok]
  decide +kernel
def t26574 : CertTree := (.dual 10002 [(513,p 0xa94839520c51e6962882),(513,p 0xa9483911cc51a5922082),(256,p 0xa92838f1cc51648e1882),(256,p 0x631838a1082)] [])
theorem t26574_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,3,0,2,4] [7] [] t26574 = true := by
  decide +kernel
def t26573 : CertTree := (.dual 9999 [(769,p 0x133c62905922082),(769,p 0x1134529048a1082),(1539,p 0xd2c529048a1082)] [])
theorem t26573_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,3,7,2,4] [] [] t26573 = true := by
  decide +kernel
def t26572 : CertTree := (.branch false t51804 [(1,t51805),(2,t51806),(4,t51807),(7,t51808)])
theorem t26572_ok : checkTreeNode 11 72 8 [1,0,0,5,0,7,3,0,2,4] [] [] t26572 = true := by
  dsimp only [t26572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51804_ok,t51805_ok,t51806_ok,t51807_ok,t51808_ok]
  decide +kernel
def t26571 : CertTree := (.branch false t51799 [(1,t51800),(2,t51801),(5,t51802),(7,t51803)])
theorem t26571_ok : checkTreeNode 11 72 8 [1,0,0,5,7,0,3,0,2,4] [] [] t26571 = true := by
  dsimp only [t26571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51799_ok,t51800_ok,t51801_ok,t51802_ok,t51803_ok]
  decide +kernel
def t26570 : CertTree := (.branch false t51794 [(1,t51795),(4,t51796),(5,t51797),(7,t51798)])
theorem t26570_ok : checkTreeNode 11 72 8 [1,0,7,5,0,0,3,0,2,4] [] [] t26570 = true := by
  dsimp only [t26570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51794_ok,t51795_ok,t51796_ok,t51797_ok,t51798_ok]
  decide +kernel
def t26569 : CertTree := (.advance 0 2 t51793)
theorem t26569_ok : checkTreeNode 11 72 8 [1,7,0,5,0,0,3,0,2,4] [] [] t26569 = true := by
  dsimp only [t26569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51793_ok]
  decide +kernel
def t26568 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t26568_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,3,0,2,4] [7] [] t26568 = true := by
  decide +kernel
def t10984 : CertTree := (.branch false t26574 [(1,t26575),(2,t26576),(3,t26577),(5,t26578),(7,t26579)])
theorem t10984_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,3,0,2,4] [] [] t10984 = true := by
  dsimp only [t10984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26574_ok,t26575_ok,t26576_ok,t26577_ok,t26578_ok,t26579_ok]
  decide +kernel
def t10983 : CertTree := (.branch false t26568 [(1,t26569),(2,t26570),(4,t26571),(5,t26572),(7,t26573)])
theorem t10983_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,3,0,2,4] [] [] t10983 = true := by
  dsimp only [t10983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26568_ok,t26569_ok,t26570_ok,t26571_ok,t26572_ok,t26573_ok]
  decide +kernel
def t3516 : CertTree := (.advance 8 10 t10984)
theorem t3516_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,3,0,2,4] [] [] t3516 = true := by
  dsimp only [t3516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10984_ok]
  decide +kernel
def t3515 : CertTree := (.advance 8 10 t10983)
theorem t3515_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,3,0,2,4] [] [] t3515 = true := by
  dsimp only [t3515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10983_ok]
  decide +kernel
end Pure11L72
