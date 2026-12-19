import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227928 : CertTree := (.conflictDup 0 3 7 10)
theorem t227928_ok : checkTreeNode 11 72 16 [8,1,11,14,7,6,4,15,3,2] [] [] t227928 = true := by
  decide +kernel
def t227927 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227927_ok : checkTreeNode 11 72 16 [8,1,11,14,7,6,4,0,3,2] [15] [] t227927 = true := by
  decide +kernel
def t224766 : CertTree := (.conflictDup 4 7 7 9)
theorem t224766_ok : checkTreeNode 11 72 15 [8,1,11,0,7,6,4,14,3,2] [] [] t224766 = true := by
  decide +kernel
def t224765 : CertTree := (.branch false t227927 [(7,t227928)])
theorem t224765_ok : checkTreeNode 11 72 15 [8,1,11,14,7,6,4,0,3,2] [] [] t224765 = true := by
  dsimp only [t224765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227927_ok,t227928_ok]
  decide +kernel
def t224764 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t224764_ok : checkTreeNode 11 72 15 [8,1,11,0,7,6,4,0,3,2] [14] [] t224764 = true := by
  decide +kernel
def t217902 : CertTree := (.conflictDup 1 3 7 10)
theorem t217902_ok : checkTreeNode 11 72 14 [4,13,1,6,10,8,12,9,2,3] [] [] t217902 = true := by
  decide +kernel
def t217901 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t217901_ok : checkTreeNode 11 72 14 [4,0,1,6,10,8,12,9,2,3] [13] [] t217901 = true := by
  decide +kernel
def t217624 : CertTree := (.branch false t224764 [(3,t224765),(7,t224766)])
theorem t217624_ok : checkTreeNode 11 72 14 [8,1,11,0,7,6,4,0,3,2] [] [] t217624 = true := by
  dsimp only [t217624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224764_ok,t224765_ok,t224766_ok]
  decide +kernel
def t217623 : CertTree := (.conflictDup 2 4 7 10)
theorem t217623_ok : checkTreeNode 11 72 14 [8,1,11,7,0,6,4,13,3,2] [] [] t217623 = true := by
  decide +kernel
def t217622 : CertTree := (.conflictDup 1 4 4 6)
theorem t217622_ok : checkTreeNode 11 72 14 [8,1,11,7,13,6,4,0,3,2] [] [] t217622 = true := by
  decide +kernel
def t217621 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217621_ok : checkTreeNode 11 72 14 [8,1,11,7,0,6,4,0,3,2] [13] [] t217621 = true := by
  decide +kernel
def t217620 : CertTree := (.conflictDup 2 4 6 9)
theorem t217620_ok : checkTreeNode 11 72 14 [7,1,11,9,0,6,4,13,3,2] [] [] t217620 = true := by
  decide +kernel
def t217619 : CertTree := (.conflictDup 0 3 4 6)
theorem t217619_ok : checkTreeNode 11 72 14 [7,1,11,9,13,6,4,0,3,2] [] [] t217619 = true := by
  decide +kernel
def t217618 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217618_ok : checkTreeNode 11 72 14 [7,1,11,9,0,6,4,0,3,2] [13] [] t217618 = true := by
  decide +kernel
def t203524 : CertTree := (.branch false t217901 [(1,t217902)])
theorem t203524_ok : checkTreeNode 11 72 13 [4,0,1,6,10,8,12,9,2,3] [] [] t203524 = true := by
  dsimp only [t203524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217901_ok,t217902_ok]
  decide +kernel
def t203523 : CertTree := (.conflictDup 0 2 3 5)
theorem t203523_ok : checkTreeNode 11 72 13 [4,12,1,6,10,8,0,9,2,3] [] [] t203523 = true := by
  decide +kernel
def t203522 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203522_ok : checkTreeNode 11 72 13 [4,0,1,6,10,8,0,9,2,3] [12] [] t203522 = true := by
  decide +kernel
def t203138 : CertTree := (.conflictDup 4 7 7 10)
theorem t203138_ok : checkTreeNode 11 72 13 [8,1,0,11,7,6,4,12,3,2] [] [] t203138 = true := by
  decide +kernel
def t203137 : CertTree := (.conflictDup 1 3 4 6)
theorem t203137_ok : checkTreeNode 11 72 13 [8,1,12,11,7,6,4,0,3,2] [] [] t203137 = true := by
  decide +kernel
def t203136 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203136_ok : checkTreeNode 11 72 13 [8,1,0,11,7,6,4,0,3,2] [12] [] t203136 = true := by
  decide +kernel
def t203135 : CertTree := (.advance 4 6 t217624)
theorem t203135_ok : checkTreeNode 11 72 13 [8,1,11,0,7,6,4,0,3,2] [] [] t203135 = true := by
  dsimp only [t203135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217624_ok]
  decide +kernel
def t203134 : CertTree := (.conflictDup 4 6 7 10)
theorem t203134_ok : checkTreeNode 11 72 13 [8,1,0,7,11,6,4,12,3,2] [] [] t203134 = true := by
  decide +kernel
def t203133 : CertTree := (.conflictDup 0 3 4 7)
theorem t203133_ok : checkTreeNode 11 72 13 [8,1,12,7,11,6,4,0,3,2] [] [] t203133 = true := by
  decide +kernel
def t203132 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203132_ok : checkTreeNode 11 72 13 [8,1,0,7,11,6,4,0,3,2] [12] [] t203132 = true := by
  decide +kernel
def t203131 : CertTree := (.branch false t217621 [(4,t217622),(7,t217623)])
theorem t203131_ok : checkTreeNode 11 72 13 [8,1,11,7,0,6,4,0,3,2] [] [] t203131 = true := by
  dsimp only [t203131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217621_ok,t217622_ok,t217623_ok]
  decide +kernel
def t203130 : CertTree := (.conflictDup 4 6 7 9)
theorem t203130_ok : checkTreeNode 11 72 13 [7,1,0,11,9,6,4,12,3,2] [] [] t203130 = true := by
  decide +kernel
def t203129 : CertTree := (.conflictDup 0 3 3 5)
theorem t203129_ok : checkTreeNode 11 72 13 [7,1,12,11,9,6,4,0,3,2] [] [] t203129 = true := by
  decide +kernel
def t203128 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203128_ok : checkTreeNode 11 72 13 [7,1,0,11,9,6,4,0,3,2] [12] [] t203128 = true := by
  decide +kernel
def t203127 : CertTree := (.conflictDup 4 6 7 10)
theorem t203127_ok : checkTreeNode 11 72 13 [7,1,0,9,11,6,4,12,3,2] [] [] t203127 = true := by
  decide +kernel
def t203126 : CertTree := (.conflictDup 2 4 4 7)
theorem t203126_ok : checkTreeNode 11 72 13 [7,1,12,9,11,6,4,0,3,2] [] [] t203126 = true := by
  decide +kernel
def t203125 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203125_ok : checkTreeNode 11 72 13 [7,1,0,9,11,6,4,0,3,2] [12] [] t203125 = true := by
  decide +kernel
def t203124 : CertTree := (.branch false t217618 [(4,t217619),(7,t217620)])
theorem t203124_ok : checkTreeNode 11 72 13 [7,1,11,9,0,6,4,0,3,2] [] [] t203124 = true := by
  dsimp only [t203124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217618_ok,t217619_ok,t217620_ok]
  decide +kernel
def t203123 : CertTree := (.conflictDup 4 7 7 10)
theorem t203123_ok : checkTreeNode 11 72 13 [9,1,0,8,6,7,4,12,3,2] [] [] t203123 = true := by
  decide +kernel
def t203122 : CertTree := (.conflictDup 1 3 4 6)
theorem t203122_ok : checkTreeNode 11 72 13 [9,1,12,8,6,7,4,0,3,2] [] [] t203122 = true := by
  decide +kernel
def t203121 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203121_ok : checkTreeNode 11 72 13 [9,1,0,8,6,7,4,0,3,2] [12] [] t203121 = true := by
  decide +kernel
def t203120 : CertTree := (.conflictDup 4 7 7 10)
theorem t203120_ok : checkTreeNode 11 72 13 [8,1,0,10,6,7,4,12,3,2] [] [] t203120 = true := by
  decide +kernel
def t203119 : CertTree := (.conflictDup 1 3 4 6)
theorem t203119_ok : checkTreeNode 11 72 13 [8,1,12,10,6,7,4,0,3,2] [] [] t203119 = true := by
  decide +kernel
def t203118 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203118_ok : checkTreeNode 11 72 13 [8,1,0,10,6,7,4,0,3,2] [12] [] t203118 = true := by
  decide +kernel
def t203117 : CertTree := (.conflictDup 4 6 7 9)
theorem t203117_ok : checkTreeNode 11 72 13 [10,1,7,0,6,9,4,12,3,2] [] [] t203117 = true := by
  decide +kernel
def t203116 : CertTree := (.conflictDup 2 4 4 7)
theorem t203116_ok : checkTreeNode 11 72 13 [10,1,7,12,6,9,4,0,3,2] [] [] t203116 = true := by
  decide +kernel
def t203115 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203115_ok : checkTreeNode 11 72 13 [10,1,7,0,6,9,4,0,3,2] [12] [] t203115 = true := by
  decide +kernel
def t203114 : CertTree := (.conflictDup 4 6 7 9)
theorem t203114_ok : checkTreeNode 11 72 13 [7,1,10,0,6,9,4,12,3,2] [] [] t203114 = true := by
  decide +kernel
def t203113 : CertTree := (.conflictDup 0 3 3 5)
theorem t203113_ok : checkTreeNode 11 72 13 [7,1,10,12,6,9,4,0,3,2] [] [] t203113 = true := by
  decide +kernel
def t203112 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203112_ok : checkTreeNode 11 72 13 [7,1,10,0,6,9,4,0,3,2] [12] [] t203112 = true := by
  decide +kernel
def t203111 : CertTree := (.conflictDup 3 5 7 9)
theorem t203111_ok : checkTreeNode 11 72 13 [7,1,10,9,6,0,4,12,3,2] [] [] t203111 = true := by
  decide +kernel
def t203110 : CertTree := (.conflictDup 0 3 4 6)
theorem t203110_ok : checkTreeNode 11 72 13 [7,1,10,9,6,12,4,0,3,2] [] [] t203110 = true := by
  decide +kernel
def t203109 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203109_ok : checkTreeNode 11 72 13 [7,1,10,9,6,0,4,0,3,2] [12] [] t203109 = true := by
  decide +kernel
def t177531 : CertTree := (.conflictDup 2 5 7 10)
theorem t177531_ok : checkTreeNode 11 72 12 [4,0,1,6,9,10,8,11,2,3] [] [] t177531 = true := by
  decide +kernel
def t177530 : CertTree := (.conflictDup 1 4 5 7)
theorem t177530_ok : checkTreeNode 11 72 12 [4,11,1,6,9,10,8,0,2,3] [] [] t177530 = true := by
  decide +kernel
def t177529 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177529_ok : checkTreeNode 11 72 12 [4,0,1,6,9,10,8,0,2,3] [11] [] t177529 = true := by
  decide +kernel
def t177528 : CertTree := (.branch false t203522 [(1,t203523),(6,t203524)])
theorem t177528_ok : checkTreeNode 11 72 12 [4,0,1,6,10,8,0,9,2,3] [] [] t177528 = true := by
  dsimp only [t177528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203522_ok,t203523_ok,t203524_ok]
  decide +kernel
def t177527 : CertTree := (.conflictDup 4 6 6 8)
theorem t177527_ok : checkTreeNode 11 72 12 [4,0,1,6,11,8,9,10,2,3] [] [] t177527 = true := by
  decide +kernel
def t177526 : CertTree := (.conflictDup 0 2 7 10)
theorem t177526_ok : checkTreeNode 11 72 12 [4,11,1,6,0,8,9,10,2,3] [] [] t177526 = true := by
  decide +kernel
def t177525 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177525_ok : checkTreeNode 11 72 12 [4,0,1,6,0,8,9,10,2,3] [11] [] t177525 = true := by
  decide +kernel
def t177524 : CertTree := (.conflictDup 2 5 7 10)
theorem t177524_ok : checkTreeNode 11 72 12 [4,0,1,6,9,8,10,11,2,3] [] [] t177524 = true := by
  decide +kernel
def t177523 : CertTree := (.conflictDup 1 4 5 7)
theorem t177523_ok : checkTreeNode 11 72 12 [4,11,1,6,9,8,10,0,2,3] [] [] t177523 = true := by
  decide +kernel
def t177522 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177522_ok : checkTreeNode 11 72 12 [4,0,1,6,9,8,10,0,2,3] [11] [] t177522 = true := by
  decide +kernel
def t177020 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t177020_ok : checkTreeNode 11 72 12 [8,1,0,0,7,6,4,11,3,2] [] [] t177020 = true := by
  decide +kernel
def t177019 : CertTree := (.branch false t203136 [(2,t203137),(7,t203138)])
theorem t177019_ok : checkTreeNode 11 72 12 [8,1,0,11,7,6,4,0,3,2] [] [] t177019 = true := by
  dsimp only [t177019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203136_ok,t203137_ok,t203138_ok]
  decide +kernel
def t177018 : CertTree := (.advance 1 3 t203135)
theorem t177018_ok : checkTreeNode 11 72 12 [8,1,11,0,7,6,4,0,3,2] [] [] t177018 = true := by
  dsimp only [t177018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203135_ok]
  decide +kernel
def t177017 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t177017_ok : checkTreeNode 11 72 12 [8,1,0,0,7,6,4,0,3,2] [11] [] t177017 = true := by
  decide +kernel
def t177016 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t177016_ok : checkTreeNode 11 72 12 [8,1,0,7,0,6,4,11,3,2] [] [] t177016 = true := by
  decide +kernel
def t177015 : CertTree := (.branch false t203132 [(2,t203133),(7,t203134)])
theorem t177015_ok : checkTreeNode 11 72 12 [8,1,0,7,11,6,4,0,3,2] [] [] t177015 = true := by
  dsimp only [t177015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203132_ok,t203133_ok,t203134_ok]
  decide +kernel
def t177014 : CertTree := (.advance 1 3 t203131)
theorem t177014_ok : checkTreeNode 11 72 12 [8,1,11,7,0,6,4,0,3,2] [] [] t177014 = true := by
  dsimp only [t177014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203131_ok]
  decide +kernel
def t177013 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t177013_ok : checkTreeNode 11 72 12 [8,1,0,7,0,6,4,0,3,2] [11] [] t177013 = true := by
  decide +kernel
def t177012 : CertTree := (.conflictDup 4 6 6 8)
theorem t177012_ok : checkTreeNode 11 72 12 [7,1,0,0,9,6,4,11,3,2] [] [] t177012 = true := by
  decide +kernel
def t177011 : CertTree := (.branch false t203128 [(2,t203129),(7,t203130)])
theorem t177011_ok : checkTreeNode 11 72 12 [7,1,0,11,9,6,4,0,3,2] [] [] t177011 = true := by
  dsimp only [t177011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203128_ok,t203129_ok,t203130_ok]
  decide +kernel
def t177010 : CertTree := (.conflictDup 0 3 4 7)
theorem t177010_ok : checkTreeNode 11 72 12 [7,1,11,0,9,6,4,0,3,2] [] [] t177010 = true := by
  decide +kernel
def t177009 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t177009_ok : checkTreeNode 11 72 12 [7,1,0,0,9,6,4,0,3,2] [11] [] t177009 = true := by
  decide +kernel
def t177008 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t177008_ok : checkTreeNode 11 72 12 [7,1,0,9,0,6,4,11,3,2] [] [] t177008 = true := by
  decide +kernel
def t177007 : CertTree := (.branch false t203125 [(2,t203126),(7,t203127)])
theorem t177007_ok : checkTreeNode 11 72 12 [7,1,0,9,11,6,4,0,3,2] [] [] t177007 = true := by
  dsimp only [t177007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203125_ok,t203126_ok,t203127_ok]
  decide +kernel
def t177006 : CertTree := (.advance 1 3 t203124)
theorem t177006_ok : checkTreeNode 11 72 12 [7,1,11,9,0,6,4,0,3,2] [] [] t177006 = true := by
  dsimp only [t177006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203124_ok]
  decide +kernel
def t177005 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t177005_ok : checkTreeNode 11 72 12 [7,1,0,9,0,6,4,0,3,2] [11] [] t177005 = true := by
  decide +kernel
def t177004 : CertTree := (.branch false t203121 [(2,t203122),(7,t203123)])
theorem t177004_ok : checkTreeNode 11 72 12 [9,1,0,8,6,7,4,0,3,2] [] [] t177004 = true := by
  dsimp only [t177004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203121_ok,t203122_ok,t203123_ok]
  decide +kernel
def t177003 : CertTree := (.branch false t203118 [(2,t203119),(7,t203120)])
theorem t177003_ok : checkTreeNode 11 72 12 [8,1,0,10,6,7,4,0,3,2] [] [] t177003 = true := by
  dsimp only [t177003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203118_ok,t203119_ok,t203120_ok]
  decide +kernel
def t177002 : CertTree := (.conflictDup 4 6 7 9)
theorem t177002_ok : checkTreeNode 11 72 12 [9,1,0,7,6,8,4,11,3,2] [] [] t177002 = true := by
  decide +kernel
def t177001 : CertTree := (.conflictDup 1 3 5 7)
theorem t177001_ok : checkTreeNode 11 72 12 [9,1,11,7,6,8,4,0,3,2] [] [] t177001 = true := by
  decide +kernel
def t177000 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t177000_ok : checkTreeNode 11 72 12 [9,1,0,7,6,8,4,0,3,2] [11] [] t177000 = true := by
  decide +kernel
def t176999 : CertTree := (.conflictDup 4 6 7 10)
theorem t176999_ok : checkTreeNode 11 72 12 [8,1,0,7,6,10,4,11,3,2] [] [] t176999 = true := by
  decide +kernel
def t176998 : CertTree := (.conflictDup 0 3 4 7)
theorem t176998_ok : checkTreeNode 11 72 12 [8,1,11,7,6,10,4,0,3,2] [] [] t176998 = true := by
  decide +kernel
def t176997 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176997_ok : checkTreeNode 11 72 12 [8,1,0,7,6,10,4,0,3,2] [11] [] t176997 = true := by
  decide +kernel
def t176996 : CertTree := (.branch false t203115 [(3,t203116),(7,t203117)])
theorem t176996_ok : checkTreeNode 11 72 12 [10,1,7,0,6,9,4,0,3,2] [] [] t176996 = true := by
  dsimp only [t176996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203115_ok,t203116_ok,t203117_ok]
  decide +kernel
def t176995 : CertTree := (.dual 10000 [(1667,p 0x1e318a2c420c2104),(1666,p 0x3c63142908)] [])
theorem t176995_ok : checkTreeNode 11 72 12 [9,1,7,0,6,0,4,11,3,2] [] [] t176995 = true := by
  decide +kernel
def t176994 : CertTree := (.conflictDup 0 3 4 6)
theorem t176994_ok : checkTreeNode 11 72 12 [9,1,7,0,6,11,4,0,3,2] [] [] t176994 = true := by
  decide +kernel
def t176993 : CertTree := (.conflictDup 0 3 3 5)
theorem t176993_ok : checkTreeNode 11 72 12 [9,1,7,11,6,0,4,0,3,2] [] [] t176993 = true := by
  decide +kernel
def t176992 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176992_ok : checkTreeNode 11 72 12 [9,1,7,0,6,0,4,0,3,2] [11] [] t176992 = true := by
  decide +kernel
def t176991 : CertTree := (.conflictDup 3 5 7 10)
theorem t176991_ok : checkTreeNode 11 72 12 [7,1,0,10,6,9,4,11,3,2] [] [] t176991 = true := by
  decide +kernel
def t176990 : CertTree := (.conflictDup 0 3 4 7)
theorem t176990_ok : checkTreeNode 11 72 12 [7,1,11,10,6,9,4,0,3,2] [] [] t176990 = true := by
  decide +kernel
def t176989 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176989_ok : checkTreeNode 11 72 12 [7,1,0,10,6,9,4,0,3,2] [11] [] t176989 = true := by
  decide +kernel
def t176988 : CertTree := (.branch false t203112 [(3,t203113),(7,t203114)])
theorem t176988_ok : checkTreeNode 11 72 12 [7,1,10,0,6,9,4,0,3,2] [] [] t176988 = true := by
  dsimp only [t176988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203112_ok,t203113_ok,t203114_ok]
  decide +kernel
def t176987 : CertTree := (.conflictDup 4 6 7 10)
theorem t176987_ok : checkTreeNode 11 72 12 [7,1,0,9,6,10,4,11,3,2] [] [] t176987 = true := by
  decide +kernel
def t176986 : CertTree := (.conflictDup 2 4 4 7)
theorem t176986_ok : checkTreeNode 11 72 12 [7,1,11,9,6,10,4,0,3,2] [] [] t176986 = true := by
  decide +kernel
def t176985 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176985_ok : checkTreeNode 11 72 12 [7,1,0,9,6,10,4,0,3,2] [11] [] t176985 = true := by
  decide +kernel
def t176984 : CertTree := (.branch false t203109 [(5,t203110),(7,t203111)])
theorem t176984_ok : checkTreeNode 11 72 12 [7,1,10,9,6,0,4,0,3,2] [] [] t176984 = true := by
  dsimp only [t176984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203109_ok,t203110_ok,t203111_ok]
  decide +kernel
def t176983 : CertTree := (.dual 10000 [(1667,p 0x1e318a2c420c2104),(1666,p 0x3c63142908)] [])
theorem t176983_ok : checkTreeNode 11 72 12 [7,1,9,0,6,0,4,11,3,2] [] [] t176983 = true := by
  decide +kernel
def t176982 : CertTree := (.conflictDup 0 3 4 6)
theorem t176982_ok : checkTreeNode 11 72 12 [7,1,9,0,6,11,4,0,3,2] [] [] t176982 = true := by
  decide +kernel
def t176981 : CertTree := (.conflictDup 0 3 3 5)
theorem t176981_ok : checkTreeNode 11 72 12 [7,1,9,11,6,0,4,0,3,2] [] [] t176981 = true := by
  decide +kernel
def t176980 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176980_ok : checkTreeNode 11 72 12 [7,1,9,0,6,0,4,0,3,2] [11] [] t176980 = true := by
  decide +kernel
def t143333 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t143333_ok : checkTreeNode 11 72 11 [4,0,1,6,0,9,8,10,2,3] [] [] t143333 = true := by
  decide +kernel
def t143332 : CertTree := (.conflictDup 2 5 5 7)
theorem t143332_ok : checkTreeNode 11 72 11 [4,0,1,6,10,9,8,0,2,3] [] [] t143332 = true := by
  decide +kernel
def t143331 : CertTree := (.conflictDup 1 4 5 7)
theorem t143331_ok : checkTreeNode 11 72 11 [4,10,1,6,0,9,8,0,2,3] [] [] t143331 = true := by
  decide +kernel
def t143330 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143330_ok : checkTreeNode 11 72 11 [4,0,1,6,0,9,8,0,2,3] [10] [] t143330 = true := by
  decide +kernel
def t143329 : CertTree := (.conflictDup 3 5 7 10)
theorem t143329_ok : checkTreeNode 11 72 11 [4,0,1,6,9,0,8,10,2,3] [] [] t143329 = true := by
  decide +kernel
def t143328 : CertTree := (.branch false t177529 [(1,t177530),(7,t177531)])
theorem t143328_ok : checkTreeNode 11 72 11 [4,0,1,6,9,10,8,0,2,3] [] [] t143328 = true := by
  dsimp only [t143328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177529_ok,t177530_ok,t177531_ok]
  decide +kernel
def t143327 : CertTree := (.conflictDup 0 3 3 5)
theorem t143327_ok : checkTreeNode 11 72 11 [4,10,1,6,9,0,8,0,2,3] [] [] t143327 = true := by
  decide +kernel
def t143326 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143326_ok : checkTreeNode 11 72 11 [4,0,1,6,9,0,8,0,2,3] [10] [] t143326 = true := by
  decide +kernel
def t143325 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t143325_ok : checkTreeNode 11 72 11 [4,0,1,6,0,8,10,9,2,3] [] [] t143325 = true := by
  decide +kernel
def t143324 : CertTree := (.advance 7 9 t177528)
theorem t143324_ok : checkTreeNode 11 72 11 [4,0,1,6,10,8,0,9,2,3] [] [] t143324 = true := by
  dsimp only [t143324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177528_ok]
  decide +kernel
def t143323 : CertTree := (.conflictDup 0 2 7 10)
theorem t143323_ok : checkTreeNode 11 72 11 [4,10,1,6,0,8,0,9,2,3] [] [] t143323 = true := by
  decide +kernel
def t143322 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143322_ok : checkTreeNode 11 72 11 [4,0,1,6,0,8,0,9,2,3] [10] [] t143322 = true := by
  decide +kernel
def t143321 : CertTree := (.branch false t177525 [(1,t177526),(4,t177527)])
theorem t143321_ok : checkTreeNode 11 72 11 [4,0,1,6,0,8,9,10,2,3] [] [] t143321 = true := by
  dsimp only [t143321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177525_ok,t177526_ok,t177527_ok]
  decide +kernel
def t143320 : CertTree := (.conflictDup 2 5 5 7)
theorem t143320_ok : checkTreeNode 11 72 11 [4,0,1,6,10,8,9,0,2,3] [] [] t143320 = true := by
  decide +kernel
def t143319 : CertTree := (.conflictDup 1 4 5 7)
theorem t143319_ok : checkTreeNode 11 72 11 [4,10,1,6,0,8,9,0,2,3] [] [] t143319 = true := by
  decide +kernel
def t143318 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143318_ok : checkTreeNode 11 72 11 [4,0,1,6,0,8,9,0,2,3] [10] [] t143318 = true := by
  decide +kernel
def t143317 : CertTree := (.conflictDup 3 5 7 10)
theorem t143317_ok : checkTreeNode 11 72 11 [4,0,1,6,9,8,0,10,2,3] [] [] t143317 = true := by
  decide +kernel
def t143316 : CertTree := (.branch false t177522 [(1,t177523),(7,t177524)])
theorem t143316_ok : checkTreeNode 11 72 11 [4,0,1,6,9,8,10,0,2,3] [] [] t143316 = true := by
  dsimp only [t143316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177522_ok,t177523_ok,t177524_ok]
  decide +kernel
def t143315 : CertTree := (.conflictDup 1 4 4 6)
theorem t143315_ok : checkTreeNode 11 72 11 [4,10,1,6,9,8,0,0,2,3] [] [] t143315 = true := by
  decide +kernel
def t143314 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143314_ok : checkTreeNode 11 72 11 [4,0,1,6,9,8,0,0,2,3] [10] [] t143314 = true := by
  decide +kernel
def t142554 : CertTree := (.branch false t177017 [(2,t177018),(3,t177019),(7,t177020)])
theorem t142554_ok : checkTreeNode 11 72 11 [8,1,0,0,7,6,4,0,3,2] [] [] t142554 = true := by
  dsimp only [t142554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177017_ok,t177018_ok,t177019_ok,t177020_ok]
  decide +kernel
def t142553 : CertTree := (.branch false t177013 [(2,t177014),(4,t177015),(7,t177016)])
theorem t142553_ok : checkTreeNode 11 72 11 [8,1,0,7,0,6,4,0,3,2] [] [] t142553 = true := by
  dsimp only [t142553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177013_ok,t177014_ok,t177015_ok,t177016_ok]
  decide +kernel
def t142552 : CertTree := (.branch false t177009 [(2,t177010),(3,t177011),(7,t177012)])
theorem t142552_ok : checkTreeNode 11 72 11 [7,1,0,0,9,6,4,0,3,2] [] [] t142552 = true := by
  dsimp only [t142552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177009_ok,t177010_ok,t177011_ok,t177012_ok]
  decide +kernel
def t142551 : CertTree := (.branch false t177005 [(2,t177006),(4,t177007),(7,t177008)])
theorem t142551_ok : checkTreeNode 11 72 11 [7,1,0,9,0,6,4,0,3,2] [] [] t142551 = true := by
  dsimp only [t142551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177005_ok,t177006_ok,t177007_ok,t177008_ok]
  decide +kernel
def t142550 : CertTree := (.advance 5 7 t177004)
theorem t142550_ok : checkTreeNode 11 72 11 [9,1,0,8,6,7,4,0,3,2] [] [] t142550 = true := by
  dsimp only [t142550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177004_ok]
  decide +kernel
def t142549 : CertTree := (.conflictDup 4 6 7 9)
theorem t142549_ok : checkTreeNode 11 72 11 [8,1,0,0,6,7,4,10,3,2] [] [] t142549 = true := by
  decide +kernel
def t142548 : CertTree := (.advance 5 7 t177003)
theorem t142548_ok : checkTreeNode 11 72 11 [8,1,0,10,6,7,4,0,3,2] [] [] t142548 = true := by
  dsimp only [t142548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177003_ok]
  decide +kernel
def t142547 : CertTree := (.conflictDup 1 3 5 7)
theorem t142547_ok : checkTreeNode 11 72 11 [8,1,10,0,6,7,4,0,3,2] [] [] t142547 = true := by
  decide +kernel
def t142546 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142546_ok : checkTreeNode 11 72 11 [8,1,0,0,6,7,4,0,3,2] [10] [] t142546 = true := by
  decide +kernel
def t142545 : CertTree := (.branch false t177000 [(2,t177001),(7,t177002)])
theorem t142545_ok : checkTreeNode 11 72 11 [9,1,0,7,6,8,4,0,3,2] [] [] t142545 = true := by
  dsimp only [t142545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177000_ok,t177001_ok,t177002_ok]
  decide +kernel
def t142544 : CertTree := (.conflictDup 3 5 7 9)
theorem t142544_ok : checkTreeNode 11 72 11 [8,1,0,7,6,0,4,10,3,2] [] [] t142544 = true := by
  decide +kernel
def t142543 : CertTree := (.branch false t176997 [(2,t176998),(7,t176999)])
theorem t142543_ok : checkTreeNode 11 72 11 [8,1,0,7,6,10,4,0,3,2] [] [] t142543 = true := by
  dsimp only [t142543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176997_ok,t176998_ok,t176999_ok]
  decide +kernel
def t142542 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t142542_ok : checkTreeNode 11 72 11 [8,1,10,7,6,0,4,0,3,2] [] [] t142542 = true := by
  decide +kernel
def t142541 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142541_ok : checkTreeNode 11 72 11 [8,1,0,7,6,0,4,0,3,2] [10] [] t142541 = true := by
  decide +kernel
def t142540 : CertTree := (.conflictDup 4 6 7 10)
theorem t142540_ok : checkTreeNode 11 72 11 [0,1,7,0,6,9,4,10,3,2] [] [] t142540 = true := by
  decide +kernel
def t142539 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t142539_ok : checkTreeNode 11 72 11 [0,1,7,10,6,9,4,0,3,2] [] [] t142539 = true := by
  decide +kernel
def t142538 : CertTree := (.advance 0 2 t176996)
theorem t142538_ok : checkTreeNode 11 72 11 [10,1,7,0,6,9,4,0,3,2] [] [] t142538 = true := by
  dsimp only [t142538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176996_ok]
  decide +kernel
def t142537 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t142537_ok : checkTreeNode 11 72 11 [0,1,7,0,6,9,4,0,3,2] [10] [] t142537 = true := by
  decide +kernel
def t142536 : CertTree := (.branch false t176992 [(3,t176993),(5,t176994),(7,t176995)])
theorem t142536_ok : checkTreeNode 11 72 11 [9,1,7,0,6,0,4,0,3,2] [] [] t142536 = true := by
  dsimp only [t142536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176992_ok,t176993_ok,t176994_ok,t176995_ok]
  decide +kernel
def t142535 : CertTree := (.conflictDup 4 6 7 10)
theorem t142535_ok : checkTreeNode 11 72 11 [7,1,0,0,6,9,4,10,3,2] [] [] t142535 = true := by
  decide +kernel
def t142534 : CertTree := (.branch false t176989 [(2,t176990),(7,t176991)])
theorem t142534_ok : checkTreeNode 11 72 11 [7,1,0,10,6,9,4,0,3,2] [] [] t142534 = true := by
  dsimp only [t142534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176989_ok,t176990_ok,t176991_ok]
  decide +kernel
def t142533 : CertTree := (.advance 1 3 t176988)
theorem t142533_ok : checkTreeNode 11 72 11 [7,1,10,0,6,9,4,0,3,2] [] [] t142533 = true := by
  dsimp only [t142533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176988_ok]
  decide +kernel
def t142532 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142532_ok : checkTreeNode 11 72 11 [7,1,0,0,6,9,4,0,3,2] [10] [] t142532 = true := by
  decide +kernel
def t142531 : CertTree := (.conflictDup 3 5 7 10)
theorem t142531_ok : checkTreeNode 11 72 11 [7,1,0,9,6,0,4,10,3,2] [] [] t142531 = true := by
  decide +kernel
def t142530 : CertTree := (.branch false t176985 [(2,t176986),(7,t176987)])
theorem t142530_ok : checkTreeNode 11 72 11 [7,1,0,9,6,10,4,0,3,2] [] [] t142530 = true := by
  dsimp only [t142530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176985_ok,t176986_ok,t176987_ok]
  decide +kernel
def t142529 : CertTree := (.advance 1 3 t176984)
theorem t142529_ok : checkTreeNode 11 72 11 [7,1,10,9,6,0,4,0,3,2] [] [] t142529 = true := by
  dsimp only [t142529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176984_ok]
  decide +kernel
def t142528 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142528_ok : checkTreeNode 11 72 11 [7,1,0,9,6,0,4,0,3,2] [10] [] t142528 = true := by
  decide +kernel
def t142527 : CertTree := (.branch false t176980 [(3,t176981),(5,t176982),(7,t176983)])
theorem t142527_ok : checkTreeNode 11 72 11 [7,1,9,0,6,0,4,0,3,2] [] [] t142527 = true := by
  dsimp only [t142527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176980_ok,t176981_ok,t176982_ok,t176983_ok]
  decide +kernel
def t103959 : CertTree := (.dual 10002 [(1000,p 0x99e314818a3122082),(667,p 0x79a294814a3122082)] [])
theorem t103959_ok : checkTreeNode 11 72 10 [4,0,1,6,0,0,8,9,2,3] [] [] t103959 = true := by
  decide +kernel
def t103958 : CertTree := (.branch false t143330 [(1,t143331),(4,t143332),(7,t143333)])
theorem t103958_ok : checkTreeNode 11 72 10 [4,0,1,6,0,9,8,0,2,3] [] [] t103958 = true := by
  dsimp only [t103958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143330_ok,t143331_ok,t143332_ok,t143333_ok]
  decide +kernel
def t103957 : CertTree := (.branch false t143326 [(1,t143327),(5,t143328),(7,t143329)])
theorem t103957_ok : checkTreeNode 11 72 10 [4,0,1,6,9,0,8,0,2,3] [] [] t103957 = true := by
  dsimp only [t103957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143326_ok,t143327_ok,t143328_ok,t143329_ok]
  decide +kernel
def t103956 : CertTree := (.dual 10000 [(3333,p 0x14840f2c52902946),(3334,p 0x318c)] [])
theorem t103956_ok : checkTreeNode 11 72 10 [4,9,1,6,0,0,8,0,2,3] [] [] t103956 = true := by
  decide +kernel
def t103955 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103955_ok : checkTreeNode 11 72 10 [4,0,1,6,0,0,8,0,2,3] [9] [] t103955 = true := by
  decide +kernel
def t103954 : CertTree := (.branch false t143322 [(1,t143323),(4,t143324),(6,t143325)])
theorem t103954_ok : checkTreeNode 11 72 10 [4,0,1,6,0,8,0,9,2,3] [] [] t103954 = true := by
  dsimp only [t103954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143322_ok,t143323_ok,t143324_ok,t143325_ok]
  decide +kernel
def t103953 : CertTree := (.branch false t143318 [(1,t143319),(4,t143320),(7,t143321)])
theorem t103953_ok : checkTreeNode 11 72 10 [4,0,1,6,0,8,9,0,2,3] [] [] t103953 = true := by
  dsimp only [t103953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143318_ok,t143319_ok,t143320_ok,t143321_ok]
  decide +kernel
def t103952 : CertTree := (.branch false t143314 [(1,t143315),(6,t143316),(7,t143317)])
theorem t103952_ok : checkTreeNode 11 72 10 [4,0,1,6,9,8,0,0,2,3] [] [] t103952 = true := by
  dsimp only [t103952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143314_ok,t143315_ok,t143316_ok,t143317_ok]
  decide +kernel
def t103951 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t103951_ok : checkTreeNode 11 72 10 [4,9,1,6,0,8,0,0,2,3] [] [] t103951 = true := by
  decide +kernel
def t103950 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103950_ok : checkTreeNode 11 72 10 [4,0,1,6,0,8,0,0,2,3] [9] [] t103950 = true := by
  decide +kernel
def t103081 : CertTree := (.advance 5 7 t142554)
theorem t103081_ok : checkTreeNode 11 72 10 [8,1,0,0,7,6,4,0,3,2] [] [] t103081 = true := by
  dsimp only [t103081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142554_ok]
  decide +kernel
def t103080 : CertTree := (.conflictDup 4 6 7 10)
theorem t103080_ok : checkTreeNode 11 72 10 [0,1,0,7,8,6,4,9,3,2] [] [] t103080 = true := by
  decide +kernel
def t103079 : CertTree := (.conflictDup 1 3 5 7)
theorem t103079_ok : checkTreeNode 11 72 10 [0,1,9,7,8,6,4,0,3,2] [] [] t103079 = true := by
  decide +kernel
def t103078 : CertTree := (.conflictDup 0 2 5 7)
theorem t103078_ok : checkTreeNode 11 72 10 [9,1,0,7,8,6,4,0,3,2] [] [] t103078 = true := by
  decide +kernel
def t103077 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t103077_ok : checkTreeNode 11 72 10 [0,1,0,7,8,6,4,0,3,2] [9] [] t103077 = true := by
  decide +kernel
def t103076 : CertTree := (.advance 5 7 t142553)
theorem t103076_ok : checkTreeNode 11 72 10 [8,1,0,7,0,6,4,0,3,2] [] [] t103076 = true := by
  dsimp only [t103076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142553_ok]
  decide +kernel
def t103075 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t103075_ok : checkTreeNode 11 72 10 [7,1,0,0,0,6,4,9,3,2] [] [] t103075 = true := by
  decide +kernel
def t103074 : CertTree := (.advance 5 7 t142552)
theorem t103074_ok : checkTreeNode 11 72 10 [7,1,0,0,9,6,4,0,3,2] [] [] t103074 = true := by
  dsimp only [t103074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142552_ok]
  decide +kernel
def t103073 : CertTree := (.advance 5 7 t142551)
theorem t103073_ok : checkTreeNode 11 72 10 [7,1,0,9,0,6,4,0,3,2] [] [] t103073 = true := by
  dsimp only [t103073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142551_ok]
  decide +kernel
def t103072 : CertTree := (.conflictDup 1 3 5 7)
theorem t103072_ok : checkTreeNode 11 72 10 [7,1,9,0,0,6,4,0,3,2] [] [] t103072 = true := by
  decide +kernel
def t103071 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t103071_ok : checkTreeNode 11 72 10 [7,1,0,0,0,6,4,0,3,2] [9] [] t103071 = true := by
  decide +kernel
def t103070 : CertTree := (.conflictDup 3 5 7 10)
theorem t103070_ok : checkTreeNode 11 72 10 [0,1,0,8,6,7,4,9,3,2] [] [] t103070 = true := by
  decide +kernel
def t103069 : CertTree := (.conflictDup 2 4 4 7)
theorem t103069_ok : checkTreeNode 11 72 10 [0,1,9,8,6,7,4,0,3,2] [] [] t103069 = true := by
  decide +kernel
def t103068 : CertTree := (.advance 0 2 t142550)
theorem t103068_ok : checkTreeNode 11 72 10 [9,1,0,8,6,7,4,0,3,2] [] [] t103068 = true := by
  dsimp only [t103068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142550_ok]
  decide +kernel
def t103067 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t103067_ok : checkTreeNode 11 72 10 [0,1,0,8,6,7,4,0,3,2] [9] [] t103067 = true := by
  decide +kernel
def t103066 : CertTree := (.branch false t142546 [(2,t142547),(3,t142548),(7,t142549)])
theorem t103066_ok : checkTreeNode 11 72 10 [8,1,0,0,6,7,4,0,3,2] [] [] t103066 = true := by
  dsimp only [t103066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142546_ok,t142547_ok,t142548_ok,t142549_ok]
  decide +kernel
def t103065 : CertTree := (.conflictDup 4 6 7 10)
theorem t103065_ok : checkTreeNode 11 72 10 [0,1,0,7,6,8,4,9,3,2] [] [] t103065 = true := by
  decide +kernel
def t103064 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t103064_ok : checkTreeNode 11 72 10 [0,1,9,7,6,8,4,0,3,2] [] [] t103064 = true := by
  decide +kernel
def t103063 : CertTree := (.advance 0 2 t142545)
theorem t103063_ok : checkTreeNode 11 72 10 [9,1,0,7,6,8,4,0,3,2] [] [] t103063 = true := by
  dsimp only [t103063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142545_ok]
  decide +kernel
def t103062 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t103062_ok : checkTreeNode 11 72 10 [0,1,0,7,6,8,4,0,3,2] [9] [] t103062 = true := by
  decide +kernel
def t103061 : CertTree := (.branch false t142541 [(2,t142542),(5,t142543),(7,t142544)])
theorem t103061_ok : checkTreeNode 11 72 10 [8,1,0,7,6,0,4,0,3,2] [] [] t103061 = true := by
  dsimp only [t103061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142541_ok,t142542_ok,t142543_ok,t142544_ok]
  decide +kernel
def t103060 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t103060_ok : checkTreeNode 11 72 10 [0,1,7,0,6,0,4,9,3,2] [] [] t103060 = true := by
  decide +kernel
def t103059 : CertTree := (.branch false t142537 [(0,t142538),(3,t142539),(7,t142540)])
theorem t103059_ok : checkTreeNode 11 72 10 [0,1,7,0,6,9,4,0,3,2] [] [] t103059 = true := by
  dsimp only [t103059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142537_ok,t142538_ok,t142539_ok,t142540_ok]
  decide +kernel
def t103058 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e6209),(666,p 0xa9483911cc50e6209),(4667,p 0x3)] [])
theorem t103058_ok : checkTreeNode 11 72 10 [0,1,7,9,6,0,4,0,3,2] [] [] t103058 = true := by
  decide +kernel
def t103057 : CertTree := (.advance 0 2 t142536)
theorem t103057_ok : checkTreeNode 11 72 10 [9,1,7,0,6,0,4,0,3,2] [] [] t103057 = true := by
  dsimp only [t103057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142536_ok]
  decide +kernel
def t103056 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t103056_ok : checkTreeNode 11 72 10 [0,1,7,0,6,0,4,0,3,2] [9] [] t103056 = true := by
  decide +kernel
def t103055 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t103055_ok : checkTreeNode 11 72 10 [7,1,0,0,6,0,4,9,3,2] [] [] t103055 = true := by
  decide +kernel
def t103054 : CertTree := (.branch false t142532 [(2,t142533),(3,t142534),(7,t142535)])
theorem t103054_ok : checkTreeNode 11 72 10 [7,1,0,0,6,9,4,0,3,2] [] [] t103054 = true := by
  dsimp only [t103054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142532_ok,t142533_ok,t142534_ok,t142535_ok]
  decide +kernel
def t103053 : CertTree := (.branch false t142528 [(2,t142529),(5,t142530),(7,t142531)])
theorem t103053_ok : checkTreeNode 11 72 10 [7,1,0,9,6,0,4,0,3,2] [] [] t103053 = true := by
  dsimp only [t103053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142528_ok,t142529_ok,t142530_ok,t142531_ok]
  decide +kernel
def t103052 : CertTree := (.advance 1 3 t142527)
theorem t103052_ok : checkTreeNode 11 72 10 [7,1,9,0,6,0,4,0,3,2] [] [] t103052 = true := by
  dsimp only [t103052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142527_ok]
  decide +kernel
def t103051 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t103051_ok : checkTreeNode 11 72 10 [7,1,0,0,6,0,4,0,3,2] [9] [] t103051 = true := by
  decide +kernel
def t64924 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t64924_ok : checkTreeNode 11 72 9 [4,0,1,6,0,0,0,8,2,3] [] [] t64924 = true := by
  decide +kernel
def t64923 : CertTree := (.branch false t103955 [(1,t103956),(4,t103957),(5,t103958),(7,t103959)])
theorem t64923_ok : checkTreeNode 11 72 9 [4,0,1,6,0,0,8,0,2,3] [] [] t64923 = true := by
  dsimp only [t64923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103955_ok,t103956_ok,t103957_ok,t103958_ok,t103959_ok]
  decide +kernel
def t64922 : CertTree := (.branch false t103950 [(1,t103951),(4,t103952),(6,t103953),(7,t103954)])
theorem t64922_ok : checkTreeNode 11 72 9 [4,0,1,6,0,8,0,0,2,3] [] [] t64922 = true := by
  dsimp only [t64922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103950_ok,t103951_ok,t103952_ok,t103953_ok,t103954_ok]
  decide +kernel
def t64921 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t64921_ok : checkTreeNode 11 72 9 [4,0,1,6,8,0,0,0,2,3] [] [] t64921 = true := by
  decide +kernel
def t64920 : CertTree := (.dual 5 [(1,p 0xaa279a2948),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t64920_ok : checkTreeNode 11 72 9 [4,8,1,6,0,0,0,0,2,3] [] [] t64920 = true := by
  decide +kernel
def t64919 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t64919_ok : checkTreeNode 11 72 9 [4,0,1,6,0,0,0,0,2,3] [8] [] t64919 = true := by
  decide +kernel
def t63802 : CertTree := (.conflictDup 4 6 7 10)
theorem t63802_ok : checkTreeNode 11 72 9 [0,1,0,0,7,6,4,8,3,2] [] [] t63802 = true := by
  decide +kernel
def t63801 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828841078e310b),(3077,p 0x5)] [])
theorem t63801_ok : checkTreeNode 11 72 9 [0,1,0,8,7,6,4,0,3,2] [] [] t63801 = true := by
  decide +kernel
def t63800 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(2917,p 0x5)] [])
theorem t63800_ok : checkTreeNode 11 72 9 [0,1,8,0,7,6,4,0,3,2] [] [] t63800 = true := by
  decide +kernel
def t63799 : CertTree := (.advance 0 2 t103081)
theorem t63799_ok : checkTreeNode 11 72 9 [8,1,0,0,7,6,4,0,3,2] [] [] t63799 = true := by
  dsimp only [t63799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103081_ok]
  decide +kernel
def t63798 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t63798_ok : checkTreeNode 11 72 9 [0,1,0,0,7,6,4,0,3,2] [8] [] t63798 = true := by
  decide +kernel
def t63797 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63797_ok : checkTreeNode 11 72 9 [0,1,0,7,0,6,4,8,3,2] [] [] t63797 = true := by
  decide +kernel
def t63796 : CertTree := (.branch false t103077 [(0,t103078),(2,t103079),(7,t103080)])
theorem t63796_ok : checkTreeNode 11 72 9 [0,1,0,7,8,6,4,0,3,2] [] [] t63796 = true := by
  dsimp only [t63796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103077_ok,t103078_ok,t103079_ok,t103080_ok]
  decide +kernel
def t63795 : CertTree := (.dual 16 [(1,p 0x2a520e29061e394818a30c5109),(1,p 0x15290710830f18a40a5189),(4,p 0x5)] [])
theorem t63795_ok : checkTreeNode 11 72 9 [0,1,8,7,0,6,4,0,3,2] [] [] t63795 = true := by
  decide +kernel
def t63794 : CertTree := (.advance 0 2 t103076)
theorem t63794_ok : checkTreeNode 11 72 9 [8,1,0,7,0,6,4,0,3,2] [] [] t63794 = true := by
  dsimp only [t63794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103076_ok]
  decide +kernel
def t63793 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63793_ok : checkTreeNode 11 72 9 [0,1,0,7,0,6,4,0,3,2] [8] [] t63793 = true := by
  decide +kernel
def t63792 : CertTree := (.branch false t103071 [(2,t103072),(3,t103073),(4,t103074),(7,t103075)])
theorem t63792_ok : checkTreeNode 11 72 9 [7,1,0,0,0,6,4,0,3,2] [] [] t63792 = true := by
  dsimp only [t63792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103071_ok,t103072_ok,t103073_ok,t103074_ok,t103075_ok]
  decide +kernel
def t63791 : CertTree := (.conflictDup 4 6 7 10)
theorem t63791_ok : checkTreeNode 11 72 9 [0,1,0,0,6,7,4,8,3,2] [] [] t63791 = true := by
  decide +kernel
def t63790 : CertTree := (.branch false t103067 [(0,t103068),(2,t103069),(7,t103070)])
theorem t63790_ok : checkTreeNode 11 72 9 [0,1,0,8,6,7,4,0,3,2] [] [] t63790 = true := by
  dsimp only [t63790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103067_ok,t103068_ok,t103069_ok,t103070_ok]
  decide +kernel
def t63789 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(2917,p 0x5)] [])
theorem t63789_ok : checkTreeNode 11 72 9 [0,1,8,0,6,7,4,0,3,2] [] [] t63789 = true := by
  decide +kernel
def t63788 : CertTree := (.advance 0 2 t103066)
theorem t63788_ok : checkTreeNode 11 72 9 [8,1,0,0,6,7,4,0,3,2] [] [] t63788 = true := by
  dsimp only [t63788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103066_ok]
  decide +kernel
def t63787 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t63787_ok : checkTreeNode 11 72 9 [0,1,0,0,6,7,4,0,3,2] [8] [] t63787 = true := by
  decide +kernel
def t63786 : CertTree := (.conflictDup 3 5 7 10)
theorem t63786_ok : checkTreeNode 11 72 9 [0,1,0,7,6,0,4,8,3,2] [] [] t63786 = true := by
  decide +kernel
def t63785 : CertTree := (.branch false t103062 [(0,t103063),(2,t103064),(7,t103065)])
theorem t63785_ok : checkTreeNode 11 72 9 [0,1,0,7,6,8,4,0,3,2] [] [] t63785 = true := by
  dsimp only [t63785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103062_ok,t103063_ok,t103064_ok,t103065_ok]
  decide +kernel
def t63784 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e6209),(666,p 0xa9483911cc50e6209),(4667,p 0x3)] [])
theorem t63784_ok : checkTreeNode 11 72 9 [0,1,8,7,6,0,4,0,3,2] [] [] t63784 = true := by
  decide +kernel
def t63783 : CertTree := (.advance 0 2 t103061)
theorem t63783_ok : checkTreeNode 11 72 9 [8,1,0,7,6,0,4,0,3,2] [] [] t63783 = true := by
  dsimp only [t63783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103061_ok]
  decide +kernel
def t63782 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63782_ok : checkTreeNode 11 72 9 [0,1,0,7,6,0,4,0,3,2] [8] [] t63782 = true := by
  decide +kernel
def t63781 : CertTree := (.branch false t103056 [(0,t103057),(3,t103058),(5,t103059),(7,t103060)])
theorem t63781_ok : checkTreeNode 11 72 9 [0,1,7,0,6,0,4,0,3,2] [] [] t63781 = true := by
  dsimp only [t63781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103056_ok,t103057_ok,t103058_ok,t103059_ok,t103060_ok]
  decide +kernel
def t63780 : CertTree := (.branch false t103051 [(2,t103052),(3,t103053),(5,t103054),(7,t103055)])
theorem t63780_ok : checkTreeNode 11 72 9 [7,1,0,0,6,0,4,0,3,2] [] [] t63780 = true := by
  dsimp only [t63780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103051_ok,t103052_ok,t103053_ok,t103054_ok,t103055_ok]
  decide +kernel
def t33963 : CertTree := (.branch false t64919 [(1,t64920),(4,t64921),(5,t64922),(6,t64923),(7,t64924)])
theorem t33963_ok : checkTreeNode 11 72 8 [4,0,1,6,0,0,0,0,2,3] [] [] t33963 = true := by
  dsimp only [t33963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64919_ok,t64920_ok,t64921_ok,t64922_ok,t64923_ok,t64924_ok]
  decide +kernel
def t32541 : CertTree := (.conflictDup 5 7 7 9)
theorem t32541_ok : checkTreeNode 11 72 8 [0,1,0,0,0,6,4,7,3,2] [] [] t32541 = true := by
  decide +kernel
def t32540 : CertTree := (.branch false t63798 [(0,t63799),(2,t63800),(3,t63801),(7,t63802)])
theorem t32540_ok : checkTreeNode 11 72 8 [0,1,0,0,7,6,4,0,3,2] [] [] t32540 = true := by
  dsimp only [t32540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63798_ok,t63799_ok,t63800_ok,t63801_ok,t63802_ok]
  decide +kernel
def t32539 : CertTree := (.branch false t63793 [(0,t63794),(2,t63795),(4,t63796),(7,t63797)])
theorem t32539_ok : checkTreeNode 11 72 8 [0,1,0,7,0,6,4,0,3,2] [] [] t32539 = true := by
  dsimp only [t32539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63793_ok,t63794_ok,t63795_ok,t63796_ok,t63797_ok]
  decide +kernel
def t32538 : CertTree := (.dual 10001 [(117,p 0x54a41c520c54f1c830e410b),(234,p 0x54a41c420c3cd1483084109),(994,p 0x54a41c420c3cb1083084107),(2749,p 0x5884205)] [])
theorem t32538_ok : checkTreeNode 11 72 8 [0,1,7,0,0,6,4,0,3,2] [] [] t32538 = true := by
  decide +kernel
def t32537 : CertTree := (.advance 0 2 t63792)
theorem t32537_ok : checkTreeNode 11 72 8 [7,1,0,0,0,6,4,0,3,2] [] [] t32537 = true := by
  dsimp only [t32537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63792_ok]
  decide +kernel
def t32536 : CertTree := (.dual 30 [(1,p 0xa94838a41889e68a310b),(2,p 0xa94838841879a5883109),(2,p 0xa4206963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t32536_ok : checkTreeNode 11 72 8 [0,1,0,0,0,6,4,0,3,2] [7] [] t32536 = true := by
  decide +kernel
def t32535 : CertTree := (.dual 10000 [(455,p 0x1318c51a4883109),(227,p 0x1118c51a4883109),(454,p 0x1118c51a4883107),(1591,p 0xd18c5163863105),(228,p 0xd18c5123863105),(227,p 0x18c6084205)] [])
theorem t32535_ok : checkTreeNode 11 72 8 [0,1,0,0,6,0,4,7,3,2] [] [] t32535 = true := by
  decide +kernel
def t32534 : CertTree := (.branch false t63787 [(0,t63788),(2,t63789),(3,t63790),(7,t63791)])
theorem t32534_ok : checkTreeNode 11 72 8 [0,1,0,0,6,7,4,0,3,2] [] [] t32534 = true := by
  dsimp only [t32534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63787_ok,t63788_ok,t63789_ok,t63790_ok,t63791_ok]
  decide +kernel
def t32533 : CertTree := (.branch false t63782 [(0,t63783),(2,t63784),(5,t63785),(7,t63786)])
theorem t32533_ok : checkTreeNode 11 72 8 [0,1,0,7,6,0,4,0,3,2] [] [] t32533 = true := by
  dsimp only [t32533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63782_ok,t63783_ok,t63784_ok,t63785_ok,t63786_ok]
  decide +kernel
def t32532 : CertTree := (.advance 1 3 t63781)
theorem t32532_ok : checkTreeNode 11 72 8 [0,1,7,0,6,0,4,0,3,2] [] [] t32532 = true := by
  dsimp only [t32532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63781_ok]
  decide +kernel
def t32531 : CertTree := (.advance 0 2 t63780)
theorem t32531_ok : checkTreeNode 11 72 8 [7,1,0,0,6,0,4,0,3,2] [] [] t32531 = true := by
  dsimp only [t32531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63780_ok]
  decide +kernel
def t32530 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t32530_ok : checkTreeNode 11 72 8 [0,1,0,0,6,0,4,0,3,2] [7] [] t32530 = true := by
  decide +kernel
def t15054 : CertTree := (.advance 2 4 t33963)
theorem t15054_ok : checkTreeNode 11 72 7 [4,0,1,6,0,0,0,0,2,3] [] [] t15054 = true := by
  dsimp only [t15054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33963_ok]
  decide +kernel
def t15053 : CertTree := (.dual 4 [(1,p 0x2679a5922106),(1,p 0x99e6962108),(1,p 0x1e6962108),(1,p 0x79a294a)] [])
theorem t15053_ok : checkTreeNode 11 72 7 [4,6,1,0,0,0,0,0,2,3] [] [] t15053 = true := by
  decide +kernel
def t15052 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15052_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,0,0,2,3] [6] [] t15052 = true := by
  decide +kernel
def t13799 : CertTree := (.dual 10000 [(455,p 0x2669a4883109),(227,p 0x2269a4883109),(454,p 0x2269a4883107),(1591,p 0x1a6963863105),(228,p 0x1a6923863105),(227,p 0x1a5884205)] [])
theorem t13799_ok : checkTreeNode 11 72 7 [0,1,0,0,0,0,4,6,3,2] [] [] t13799 = true := by
  decide +kernel
def t13798 : CertTree := (.branch false t32536 [(0,t32537),(2,t32538),(3,t32539),(4,t32540),(7,t32541)])
theorem t13798_ok : checkTreeNode 11 72 7 [0,1,0,0,0,6,4,0,3,2] [] [] t13798 = true := by
  dsimp only [t13798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32536_ok,t32537_ok,t32538_ok,t32539_ok,t32540_ok,t32541_ok]
  decide +kernel
def t13797 : CertTree := (.branch false t32530 [(0,t32531),(2,t32532),(3,t32533),(5,t32534),(7,t32535)])
theorem t13797_ok : checkTreeNode 11 72 7 [0,1,0,0,6,0,4,0,3,2] [] [] t13797 = true := by
  dsimp only [t13797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32530_ok,t32531_ok,t32532_ok,t32533_ok,t32534_ok,t32535_ok]
  decide +kernel
end Pure11L72
