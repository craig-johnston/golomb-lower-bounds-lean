import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227386 : CertTree := (.conflictDup 0 3 7 10)
theorem t227386_ok : checkTreeNode 11 72 16 [1,8,11,12,4,6,7,15,3,2] [14] [] t227386 = true := by
  decide +kernel
def t227385 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227385_ok : checkTreeNode 11 72 16 [1,8,11,12,4,6,7,0,3,2] [15,14] [] t227385 = true := by
  decide +kernel
def t227384 : CertTree := (.conflictDup 0 3 7 10)
theorem t227384_ok : checkTreeNode 11 72 16 [1,8,11,14,4,6,7,15,3,2] [12] [] t227384 = true := by
  decide +kernel
def t227383 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227383_ok : checkTreeNode 11 72 16 [1,8,11,14,4,6,7,0,3,2] [15,12] [] t227383 = true := by
  decide +kernel
def t227382 : CertTree := (.conflictDup 2 5 7 10)
theorem t227382_ok : checkTreeNode 11 72 16 [1,12,9,7,4,6,8,15,3,2] [] [] t227382 = true := by
  decide +kernel
def t227381 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227381_ok : checkTreeNode 11 72 16 [1,12,9,7,4,6,8,0,3,2] [15] [] t227381 = true := by
  decide +kernel
def t227380 : CertTree := (.conflictDup 2 4 6 8)
theorem t227380_ok : checkTreeNode 11 72 16 [1,7,11,13,4,6,15,9,3,2] [] [] t227380 = true := by
  decide +kernel
def t227379 : CertTree := (.dual 1 [] [])
theorem t227379_ok : checkTreeNode 11 72 16 [1,7,11,13,4,6,0,9,3,2] [15] [] t227379 = true := by
  decide +kernel
def t227378 : CertTree := (.conflictDup 2 5 6 10)
theorem t227378_ok : checkTreeNode 11 72 16 [1,7,15,9,4,6,12,11,3,2] [] [] t227378 = true := by
  decide +kernel
def t227377 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227377_ok : checkTreeNode 11 72 16 [1,7,0,9,4,6,12,11,3,2] [15] [] t227377 = true := by
  decide +kernel
def t223743 : CertTree := (.conflictDup 1 3 7 10)
theorem t223743_ok : checkTreeNode 11 72 15 [1,8,11,12,4,6,7,14,3,2] [] [] t223743 = true := by
  decide +kernel
def t223742 : CertTree := (.branch false t227385 [(7,t227386)])
theorem t223742_ok : checkTreeNode 11 72 15 [1,8,11,12,4,6,7,0,3,2] [14] [] t223742 = true := by
  dsimp only [t223742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227385_ok,t227386_ok]
  decide +kernel
def t223741 : CertTree := (.conflictDup 1 3 7 10)
theorem t223741_ok : checkTreeNode 11 72 15 [1,8,11,0,4,6,7,14,3,2] [12] [] t223741 = true := by
  decide +kernel
def t223740 : CertTree := (.branch false t227383 [(7,t227384)])
theorem t223740_ok : checkTreeNode 11 72 15 [1,8,11,14,4,6,7,0,3,2] [12] [] t223740 = true := by
  dsimp only [t223740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227383_ok,t227384_ok]
  decide +kernel
def t223739 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223739_ok : checkTreeNode 11 72 15 [1,8,11,0,4,6,7,0,3,2] [14,12] [] t223739 = true := by
  decide +kernel
def t223738 : CertTree := (.branch false t227381 [(7,t227382)])
theorem t223738_ok : checkTreeNode 11 72 15 [1,12,9,7,4,6,8,0,3,2] [] [] t223738 = true := by
  dsimp only [t223738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227381_ok,t227382_ok]
  decide +kernel
def t223737 : CertTree := (.conflictDup 0 5 6 10)
theorem t223737_ok : checkTreeNode 11 72 15 [1,8,12,7,4,6,14,13,3,2] [] [] t223737 = true := by
  decide +kernel
def t223736 : CertTree := (.dual 2 [(1,p 0x1e39cc)] [])
theorem t223736_ok : checkTreeNode 11 72 15 [1,8,12,7,4,6,0,13,3,2] [14] [] t223736 = true := by
  decide +kernel
def t223735 : CertTree := (.branch false t227379 [(6,t227380)])
theorem t223735_ok : checkTreeNode 11 72 15 [1,7,11,13,4,6,0,9,3,2] [] [] t223735 = true := by
  dsimp only [t223735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227379_ok,t227380_ok]
  decide +kernel
def t223734 : CertTree := (.conflictDup 4 7 7 10)
theorem t223734_ok : checkTreeNode 11 72 15 [1,7,13,12,4,6,9,14,3,2] [11] [] t223734 = true := by
  decide +kernel
def t223733 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223733_ok : checkTreeNode 11 72 15 [1,7,13,12,4,6,9,0,3,2] [14,11] [] t223733 = true := by
  decide +kernel
def t223732 : CertTree := (.branch false t227377 [(2,t227378)])
theorem t223732_ok : checkTreeNode 11 72 15 [1,7,0,9,4,6,12,11,3,2] [] [] t223732 = true := by
  dsimp only [t223732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227377_ok,t227378_ok]
  decide +kernel
def t223731 : CertTree := (.conflictDup 0 3 7 9)
theorem t223731_ok : checkTreeNode 11 72 15 [1,7,9,11,4,6,12,14,3,2] [13] [] t223731 = true := by
  decide +kernel
def t223730 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223730_ok : checkTreeNode 11 72 15 [1,7,9,11,4,6,12,0,3,2] [14,13] [] t223730 = true := by
  decide +kernel
def t215040 : CertTree := (.branch false t223742 [(7,t223743)])
theorem t215040_ok : checkTreeNode 11 72 14 [1,8,11,12,4,6,7,0,3,2] [] [] t215040 = true := by
  dsimp only [t215040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223742_ok,t223743_ok]
  decide +kernel
def t215039 : CertTree := (.branch false t223739 [(3,t223740),(7,t223741)])
theorem t215039_ok : checkTreeNode 11 72 14 [1,8,11,0,4,6,7,0,3,2] [12] [] t215039 = true := by
  dsimp only [t215039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223739_ok,t223740_ok,t223741_ok]
  decide +kernel
def t215038 : CertTree := (.advance 5 7 t223738)
theorem t215038_ok : checkTreeNode 11 72 14 [1,12,9,7,4,6,8,0,3,2] [] [] t215038 = true := by
  dsimp only [t215038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223738_ok]
  decide +kernel
def t215037 : CertTree := (.conflictDup 2 6 6 9)
theorem t215037_ok : checkTreeNode 11 72 14 [1,0,8,7,4,6,13,9,3,2] [] [] t215037 = true := by
  decide +kernel
def t215036 : CertTree := (.conflictDup 0 2 7 10)
theorem t215036_ok : checkTreeNode 11 72 14 [1,13,8,7,4,6,0,9,3,2] [] [] t215036 = true := by
  decide +kernel
def t215035 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t215035_ok : checkTreeNode 11 72 14 [1,0,8,7,4,6,0,9,3,2] [13] [] t215035 = true := by
  decide +kernel
def t215034 : CertTree := (.conflictDup 5 7 7 10)
theorem t215034_ok : checkTreeNode 11 72 14 [1,8,0,7,4,6,12,13,3,2] [] [] t215034 = true := by
  decide +kernel
def t215033 : CertTree := (.conflictDup 0 3 4 7)
theorem t215033_ok : checkTreeNode 11 72 14 [1,8,13,7,4,6,12,0,3,2] [] [] t215033 = true := by
  decide +kernel
def t215032 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t215032_ok : checkTreeNode 11 72 14 [1,8,0,7,4,6,12,0,3,2] [13] [] t215032 = true := by
  decide +kernel
def t215031 : CertTree := (.branch false t223736 [(6,t223737)])
theorem t215031_ok : checkTreeNode 11 72 14 [1,8,12,7,4,6,0,13,3,2] [] [] t215031 = true := by
  dsimp only [t215031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223736_ok,t223737_ok]
  decide +kernel
def t215030 : CertTree := (.conflictDup 2 4 5 7)
theorem t215030_ok : checkTreeNode 11 72 14 [1,8,12,7,4,6,13,0,3,2] [] [] t215030 = true := by
  decide +kernel
def t215029 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t215029_ok : checkTreeNode 11 72 14 [1,8,12,7,4,6,0,0,3,2] [13] [] t215029 = true := by
  decide +kernel
def t215028 : CertTree := (.conflictDup 0 3 7 9)
theorem t215028_ok : checkTreeNode 11 72 14 [1,8,7,0,4,6,11,13,3,2] [12] [] t215028 = true := by
  decide +kernel
def t215027 : CertTree := (.conflictDup 3 5 5 7)
theorem t215027_ok : checkTreeNode 11 72 14 [1,8,7,13,4,6,11,0,3,2] [12] [] t215027 = true := by
  decide +kernel
def t215026 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215026_ok : checkTreeNode 11 72 14 [1,8,7,0,4,6,11,0,3,2] [13,12] [] t215026 = true := by
  decide +kernel
def t215025 : CertTree := (.conflictDup 3 6 6 9)
theorem t215025_ok : checkTreeNode 11 72 14 [1,7,0,13,4,6,11,9,3,2] [] [] t215025 = true := by
  decide +kernel
def t215024 : CertTree := (.conflictDup 1 3 6 8)
theorem t215024_ok : checkTreeNode 11 72 14 [1,7,13,0,4,6,11,9,3,2] [] [] t215024 = true := by
  decide +kernel
def t215023 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t215023_ok : checkTreeNode 11 72 14 [1,7,0,0,4,6,11,9,3,2] [13] [] t215023 = true := by
  decide +kernel
def t215022 : CertTree := (.conflictDup 0 3 5 7)
theorem t215022_ok : checkTreeNode 11 72 14 [1,7,11,0,4,6,13,9,3,2] [] [] t215022 = true := by
  decide +kernel
def t215021 : CertTree := (.advance 7 10 t223735)
theorem t215021_ok : checkTreeNode 11 72 14 [1,7,11,13,4,6,0,9,3,2] [] [] t215021 = true := by
  dsimp only [t215021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223735_ok]
  decide +kernel
def t215020 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t215020_ok : checkTreeNode 11 72 14 [1,7,11,0,4,6,0,9,3,2] [13] [] t215020 = true := by
  decide +kernel
def t215019 : CertTree := (.conflictDup 3 5 7 9)
theorem t215019_ok : checkTreeNode 11 72 14 [1,7,0,12,4,6,9,13,3,2] [11] [] t215019 = true := by
  decide +kernel
def t215018 : CertTree := (.branch false t223733 [(7,t223734)])
theorem t215018_ok : checkTreeNode 11 72 14 [1,7,13,12,4,6,9,0,3,2] [11] [] t215018 = true := by
  dsimp only [t215018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223733_ok,t223734_ok]
  decide +kernel
def t215017 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215017_ok : checkTreeNode 11 72 14 [1,7,0,12,4,6,9,0,3,2] [13,11] [] t215017 = true := by
  decide +kernel
def t215016 : CertTree := (.advance 7 9 t223732)
theorem t215016_ok : checkTreeNode 11 72 14 [1,7,0,9,4,6,12,11,3,2] [] [] t215016 = true := by
  dsimp only [t215016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223732_ok]
  decide +kernel
def t215015 : CertTree := (.conflictDup 5 7 7 10)
theorem t215015_ok : checkTreeNode 11 72 14 [1,7,9,11,4,6,12,13,3,2] [] [] t215015 = true := by
  decide +kernel
def t215014 : CertTree := (.branch false t223730 [(7,t223731)])
theorem t215014_ok : checkTreeNode 11 72 14 [1,7,9,11,4,6,12,0,3,2] [13] [] t215014 = true := by
  dsimp only [t215014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223730_ok,t223731_ok]
  decide +kernel
def t197156 : CertTree := (.conflictDup 3 5 7 10)
theorem t197156_ok : checkTreeNode 11 72 13 [1,8,0,12,4,6,7,11,3,2] [] [] t197156 = true := by
  decide +kernel
def t197155 : CertTree := (.conflictDup 0 3 6 9)
theorem t197155_ok : checkTreeNode 11 72 13 [1,8,12,0,4,6,7,11,3,2] [] [] t197155 = true := by
  decide +kernel
def t197154 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t197154_ok : checkTreeNode 11 72 13 [1,8,0,0,4,6,7,11,3,2] [12] [] t197154 = true := by
  decide +kernel
def t197153 : CertTree := (.conflictDup 4 7 7 10)
theorem t197153_ok : checkTreeNode 11 72 13 [1,8,0,11,4,6,7,12,3,2] [] [] t197153 = true := by
  decide +kernel
def t197152 : CertTree := (.conflictDup 0 3 3 6)
theorem t197152_ok : checkTreeNode 11 72 13 [1,8,12,11,4,6,7,0,3,2] [] [] t197152 = true := by
  decide +kernel
def t197151 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t197151_ok : checkTreeNode 11 72 13 [1,8,0,11,4,6,7,0,3,2] [12] [] t197151 = true := by
  decide +kernel
def t197150 : CertTree := (.conflictDup 4 7 7 10)
theorem t197150_ok : checkTreeNode 11 72 13 [1,8,11,0,4,6,7,12,3,2] [] [] t197150 = true := by
  decide +kernel
def t197149 : CertTree := (.advance 5 7 t215040)
theorem t197149_ok : checkTreeNode 11 72 13 [1,8,11,12,4,6,7,0,3,2] [] [] t197149 = true := by
  dsimp only [t197149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215040_ok]
  decide +kernel
def t197148 : CertTree := (.advance 5 7 t215039)
theorem t197148_ok : checkTreeNode 11 72 13 [1,8,11,0,4,6,7,0,3,2] [12] [] t197148 = true := by
  dsimp only [t197148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215039_ok]
  decide +kernel
def t197147 : CertTree := (.conflictDup 3 6 7 10)
theorem t197147_ok : checkTreeNode 11 72 13 [1,0,9,7,4,6,8,12,3,2] [] [] t197147 = true := by
  decide +kernel
def t197146 : CertTree := (.advance 0 2 t215038)
theorem t197146_ok : checkTreeNode 11 72 13 [1,12,9,7,4,6,8,0,3,2] [] [] t197146 = true := by
  dsimp only [t197146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215038_ok]
  decide +kernel
def t197145 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t197145_ok : checkTreeNode 11 72 13 [1,0,9,7,4,6,8,0,3,2] [12] [] t197145 = true := by
  decide +kernel
def t197144 : CertTree := (.branch false t215035 [(1,t215036),(6,t215037)])
theorem t197144_ok : checkTreeNode 11 72 13 [1,0,8,7,4,6,0,9,3,2] [] [] t197144 = true := by
  dsimp only [t197144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215035_ok,t215036_ok,t215037_ok]
  decide +kernel
def t197143 : CertTree := (.conflictDup 3 6 7 10)
theorem t197143_ok : checkTreeNode 11 72 13 [1,8,0,7,4,6,0,12,3,2] [] [] t197143 = true := by
  decide +kernel
def t197142 : CertTree := (.branch false t215032 [(2,t215033),(7,t215034)])
theorem t197142_ok : checkTreeNode 11 72 13 [1,8,0,7,4,6,12,0,3,2] [] [] t197142 = true := by
  dsimp only [t197142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215032_ok,t215033_ok,t215034_ok]
  decide +kernel
def t197141 : CertTree := (.branch false t215029 [(6,t215030),(7,t215031)])
theorem t197141_ok : checkTreeNode 11 72 13 [1,8,12,7,4,6,0,0,3,2] [] [] t197141 = true := by
  dsimp only [t197141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215029_ok,t215030_ok,t215031_ok]
  decide +kernel
def t197140 : CertTree := (.dual 2 [(1,p 0x4c739c18c6)] [])
theorem t197140_ok : checkTreeNode 11 72 13 [1,8,0,7,4,6,0,0,3,2] [12] [] t197140 = true := by
  decide +kernel
def t197139 : CertTree := (.conflictDup 3 6 6 10)
theorem t197139_ok : checkTreeNode 11 72 13 [1,0,7,12,4,6,9,8,3,2] [] [] t197139 = true := by
  decide +kernel
def t197138 : CertTree := (.conflictDup 0 2 7 10)
theorem t197138_ok : checkTreeNode 11 72 13 [1,12,7,0,4,6,9,8,3,2] [] [] t197138 = true := by
  decide +kernel
def t197137 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t197137_ok : checkTreeNode 11 72 13 [1,0,7,0,4,6,9,8,3,2] [12] [] t197137 = true := by
  decide +kernel
def t197136 : CertTree := (.conflictDup 5 7 7 10)
theorem t197136_ok : checkTreeNode 11 72 13 [1,8,7,0,4,6,11,12,3,2] [] [] t197136 = true := by
  decide +kernel
def t197135 : CertTree := (.conflictDup 0 3 3 5)
theorem t197135_ok : checkTreeNode 11 72 13 [1,8,7,12,4,6,11,0,3,2] [] [] t197135 = true := by
  decide +kernel
def t197134 : CertTree := (.branch false t215026 [(3,t215027),(7,t215028)])
theorem t197134_ok : checkTreeNode 11 72 13 [1,8,7,0,4,6,11,0,3,2] [12] [] t197134 = true := by
  dsimp only [t197134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215026_ok,t215027_ok,t215028_ok]
  decide +kernel
def t197133 : CertTree := (.branch false t215023 [(2,t215024),(3,t215025)])
theorem t197133_ok : checkTreeNode 11 72 13 [1,7,0,0,4,6,11,9,3,2] [] [] t197133 = true := by
  dsimp only [t197133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215023_ok,t215024_ok,t215025_ok]
  decide +kernel
def t197132 : CertTree := (.branch false t215020 [(3,t215021),(6,t215022)])
theorem t197132_ok : checkTreeNode 11 72 13 [1,7,11,0,4,6,0,9,3,2] [] [] t197132 = true := by
  dsimp only [t197132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215020_ok,t215021_ok,t215022_ok]
  decide +kernel
def t197131 : CertTree := (.conflictDup 3 5 7 10)
theorem t197131_ok : checkTreeNode 11 72 13 [1,7,0,12,4,6,9,11,3,2] [] [] t197131 = true := by
  decide +kernel
def t197130 : CertTree := (.conflictDup 0 3 6 8)
theorem t197130_ok : checkTreeNode 11 72 13 [1,7,12,0,4,6,9,11,3,2] [] [] t197130 = true := by
  decide +kernel
def t197129 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t197129_ok : checkTreeNode 11 72 13 [1,7,0,0,4,6,9,11,3,2] [12] [] t197129 = true := by
  decide +kernel
def t197128 : CertTree := (.conflictDup 5 7 7 9)
theorem t197128_ok : checkTreeNode 11 72 13 [1,7,0,0,4,6,9,12,3,2] [11] [] t197128 = true := by
  decide +kernel
def t197127 : CertTree := (.branch false t215017 [(2,t215018),(7,t215019)])
theorem t197127_ok : checkTreeNode 11 72 13 [1,7,0,12,4,6,9,0,3,2] [11] [] t197127 = true := by
  dsimp only [t197127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215017_ok,t215018_ok,t215019_ok]
  decide +kernel
def t197126 : CertTree := (.conflictDup 1 3 4 7)
theorem t197126_ok : checkTreeNode 11 72 13 [1,7,12,0,4,6,9,0,3,2] [11] [] t197126 = true := by
  decide +kernel
def t197125 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t197125_ok : checkTreeNode 11 72 13 [1,7,0,0,4,6,9,0,3,2] [12,11] [] t197125 = true := by
  decide +kernel
def t197124 : CertTree := (.advance 3 5 t215016)
theorem t197124_ok : checkTreeNode 11 72 13 [1,7,0,9,4,6,12,11,3,2] [] [] t197124 = true := by
  dsimp only [t197124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215016_ok]
  decide +kernel
def t197123 : CertTree := (.conflictDup 1 3 3 6)
theorem t197123_ok : checkTreeNode 11 72 13 [1,7,12,9,4,6,0,11,3,2] [] [] t197123 = true := by
  decide +kernel
def t197122 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t197122_ok : checkTreeNode 11 72 13 [1,7,0,9,4,6,0,11,3,2] [12] [] t197122 = true := by
  decide +kernel
def t197121 : CertTree := (.conflictDup 5 7 7 10)
theorem t197121_ok : checkTreeNode 11 72 13 [1,7,0,9,4,6,11,12,3,2] [] [] t197121 = true := by
  decide +kernel
def t197120 : CertTree := (.conflictDup 2 4 4 7)
theorem t197120_ok : checkTreeNode 11 72 13 [1,7,12,9,4,6,11,0,3,2] [] [] t197120 = true := by
  decide +kernel
def t197119 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t197119_ok : checkTreeNode 11 72 13 [1,7,0,9,4,6,11,0,3,2] [12] [] t197119 = true := by
  decide +kernel
def t197118 : CertTree := (.conflictDup 0 3 7 10)
theorem t197118_ok : checkTreeNode 11 72 13 [1,7,9,11,4,6,0,12,3,2] [] [] t197118 = true := by
  decide +kernel
def t197117 : CertTree := (.branch false t215014 [(7,t215015)])
theorem t197117_ok : checkTreeNode 11 72 13 [1,7,9,11,4,6,12,0,3,2] [] [] t197117 = true := by
  dsimp only [t197117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215014_ok,t215015_ok]
  decide +kernel
def t197116 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t197116_ok : checkTreeNode 11 72 13 [1,7,9,11,4,6,0,0,3,2] [12] [] t197116 = true := by
  decide +kernel
def t168843 : CertTree := (.branch false t197154 [(2,t197155),(3,t197156)])
theorem t168843_ok : checkTreeNode 11 72 12 [1,8,0,0,4,6,7,11,3,2] [] [] t168843 = true := by
  dsimp only [t168843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197154_ok,t197155_ok,t197156_ok]
  decide +kernel
def t168842 : CertTree := (.branch false t197151 [(2,t197152),(7,t197153)])
theorem t168842_ok : checkTreeNode 11 72 12 [1,8,0,11,4,6,7,0,3,2] [] [] t168842 = true := by
  dsimp only [t168842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197151_ok,t197152_ok,t197153_ok]
  decide +kernel
def t168841 : CertTree := (.branch false t197148 [(3,t197149),(7,t197150)])
theorem t168841_ok : checkTreeNode 11 72 12 [1,8,11,0,4,6,7,0,3,2] [] [] t168841 = true := by
  dsimp only [t168841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197148_ok,t197149_ok,t197150_ok]
  decide +kernel
def t168840 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t168840_ok : checkTreeNode 11 72 12 [1,8,0,0,4,6,7,0,3,2] [11] [] t168840 = true := by
  decide +kernel
def t168839 : CertTree := (.branch false t197145 [(1,t197146),(7,t197147)])
theorem t168839_ok : checkTreeNode 11 72 12 [1,0,9,7,4,6,8,0,3,2] [] [] t168839 = true := by
  dsimp only [t168839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197145_ok,t197146_ok,t197147_ok]
  decide +kernel
def t168838 : CertTree := (.advance 7 9 t197144)
theorem t168838_ok : checkTreeNode 11 72 12 [1,0,8,7,4,6,0,9,3,2] [] [] t168838 = true := by
  dsimp only [t168838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197144_ok]
  decide +kernel
def t168837 : CertTree := (.branch false t197140 [(2,t197141),(6,t197142),(7,t197143)])
theorem t168837_ok : checkTreeNode 11 72 12 [1,8,0,7,4,6,0,0,3,2] [] [] t168837 = true := by
  dsimp only [t168837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197140_ok,t197141_ok,t197142_ok,t197143_ok]
  decide +kernel
def t168836 : CertTree := (.branch false t197137 [(1,t197138),(3,t197139)])
theorem t168836_ok : checkTreeNode 11 72 12 [1,0,7,0,4,6,9,8,3,2] [] [] t168836 = true := by
  dsimp only [t168836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197137_ok,t197138_ok,t197139_ok]
  decide +kernel
def t168835 : CertTree := (.conflictDup 2 4 7 10)
theorem t168835_ok : checkTreeNode 11 72 12 [1,0,7,9,4,6,8,11,3,2] [] [] t168835 = true := by
  decide +kernel
def t168834 : CertTree := (.conflictDup 1 3 4 7)
theorem t168834_ok : checkTreeNode 11 72 12 [1,11,7,9,4,6,8,0,3,2] [] [] t168834 = true := by
  decide +kernel
def t168833 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168833_ok : checkTreeNode 11 72 12 [1,0,7,9,4,6,8,0,3,2] [11] [] t168833 = true := by
  decide +kernel
def t168832 : CertTree := (.conflictDup 5 7 7 9)
theorem t168832_ok : checkTreeNode 11 72 12 [1,0,7,0,4,6,8,11,3,2] [9] [] t168832 = true := by
  decide +kernel
def t168831 : CertTree := (.conflictDup 2 4 4 7)
theorem t168831_ok : checkTreeNode 11 72 12 [1,0,7,11,4,6,8,0,3,2] [9] [] t168831 = true := by
  decide +kernel
def t168830 : CertTree := (.conflictDup 1 3 4 7)
theorem t168830_ok : checkTreeNode 11 72 12 [1,11,7,0,4,6,8,0,3,2] [9] [] t168830 = true := by
  decide +kernel
def t168829 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t168829_ok : checkTreeNode 11 72 12 [1,0,7,0,4,6,8,0,3,2] [11,9] [] t168829 = true := by
  decide +kernel
def t168828 : CertTree := (.conflictDup 0 3 7 10)
theorem t168828_ok : checkTreeNode 11 72 12 [1,8,7,0,4,6,0,11,3,2] [] [] t168828 = true := by
  decide +kernel
def t168827 : CertTree := (.branch false t197134 [(3,t197135),(7,t197136)])
theorem t168827_ok : checkTreeNode 11 72 12 [1,8,7,0,4,6,11,0,3,2] [] [] t168827 = true := by
  dsimp only [t168827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197134_ok,t197135_ok,t197136_ok]
  decide +kernel
def t168826 : CertTree := (.conflictDup 1 3 3 5)
theorem t168826_ok : checkTreeNode 11 72 12 [1,8,7,11,4,6,0,0,3,2] [] [] t168826 = true := by
  decide +kernel
def t168825 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce5162106)] [])
theorem t168825_ok : checkTreeNode 11 72 12 [1,8,7,0,4,6,0,0,3,2] [11] [] t168825 = true := by
  decide +kernel
def t168824 : CertTree := (.advance 7 9 t197133)
theorem t168824_ok : checkTreeNode 11 72 12 [1,7,0,0,4,6,11,9,3,2] [] [] t168824 = true := by
  dsimp only [t168824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197133_ok]
  decide +kernel
def t168823 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t168823_ok : checkTreeNode 11 72 12 [1,7,0,11,4,6,0,9,3,2] [] [] t168823 = true := by
  decide +kernel
def t168822 : CertTree := (.advance 7 9 t197132)
theorem t168822_ok : checkTreeNode 11 72 12 [1,7,11,0,4,6,0,9,3,2] [] [] t168822 = true := by
  dsimp only [t168822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197132_ok]
  decide +kernel
def t168821 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t168821_ok : checkTreeNode 11 72 12 [1,7,0,0,4,6,0,9,3,2] [11] [] t168821 = true := by
  decide +kernel
def t168820 : CertTree := (.branch false t197129 [(2,t197130),(3,t197131)])
theorem t168820_ok : checkTreeNode 11 72 12 [1,7,0,0,4,6,9,11,3,2] [] [] t168820 = true := by
  dsimp only [t168820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197129_ok,t197130_ok,t197131_ok]
  decide +kernel
def t168819 : CertTree := (.conflictDup 3 5 5 7)
theorem t168819_ok : checkTreeNode 11 72 12 [1,7,0,11,4,6,9,0,3,2] [] [] t168819 = true := by
  decide +kernel
def t168818 : CertTree := (.conflictDup 0 3 4 7)
theorem t168818_ok : checkTreeNode 11 72 12 [1,7,11,0,4,6,9,0,3,2] [] [] t168818 = true := by
  decide +kernel
def t168817 : CertTree := (.branch false t197125 [(2,t197126),(3,t197127),(7,t197128)])
theorem t168817_ok : checkTreeNode 11 72 12 [1,7,0,0,4,6,9,0,3,2] [11] [] t168817 = true := by
  dsimp only [t168817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197125_ok,t197126_ok,t197127_ok,t197128_ok]
  decide +kernel
def t168816 : CertTree := (.branch false t197122 [(2,t197123),(6,t197124)])
theorem t168816_ok : checkTreeNode 11 72 12 [1,7,0,9,4,6,0,11,3,2] [] [] t168816 = true := by
  dsimp only [t168816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197122_ok,t197123_ok,t197124_ok]
  decide +kernel
def t168815 : CertTree := (.branch false t197119 [(2,t197120),(7,t197121)])
theorem t168815_ok : checkTreeNode 11 72 12 [1,7,0,9,4,6,11,0,3,2] [] [] t168815 = true := by
  dsimp only [t168815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197119_ok,t197120_ok,t197121_ok]
  decide +kernel
def t168814 : CertTree := (.conflictDup 0 3 3 6)
theorem t168814_ok : checkTreeNode 11 72 12 [1,7,11,9,4,6,0,0,3,2] [] [] t168814 = true := by
  decide +kernel
def t168813 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t168813_ok : checkTreeNode 11 72 12 [1,7,0,9,4,6,0,0,3,2] [11] [] t168813 = true := by
  decide +kernel
def t168812 : CertTree := (.conflictDup 1 3 7 10)
theorem t168812_ok : checkTreeNode 11 72 12 [1,7,9,0,4,6,0,11,3,2] [] [] t168812 = true := by
  decide +kernel
def t168811 : CertTree := (.conflictDup 0 3 5 7)
theorem t168811_ok : checkTreeNode 11 72 12 [1,7,9,0,4,6,11,0,3,2] [] [] t168811 = true := by
  decide +kernel
def t168810 : CertTree := (.branch false t197116 [(6,t197117),(7,t197118)])
theorem t168810_ok : checkTreeNode 11 72 12 [1,7,9,11,4,6,0,0,3,2] [] [] t168810 = true := by
  dsimp only [t168810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197116_ok,t197117_ok,t197118_ok]
  decide +kernel
def t168809 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t168809_ok : checkTreeNode 11 72 12 [1,7,9,0,4,6,0,0,3,2] [11] [] t168809 = true := by
  decide +kernel
def t132194 : CertTree := (.branch false t168840 [(2,t168841),(3,t168842),(7,t168843)])
theorem t132194_ok : checkTreeNode 11 72 11 [1,8,0,0,4,6,7,0,3,2] [] [] t132194 = true := by
  dsimp only [t132194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168840_ok,t168841_ok,t168842_ok,t168843_ok]
  decide +kernel
def t132193 : CertTree := (.advance 3 5 t168839)
theorem t132193_ok : checkTreeNode 11 72 11 [1,0,9,7,4,6,8,0,3,2] [] [] t132193 = true := by
  dsimp only [t132193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168839_ok]
  decide +kernel
def t132192 : CertTree := (.advance 3 5 t168838)
theorem t132192_ok : checkTreeNode 11 72 11 [1,0,8,7,4,6,0,9,3,2] [] [] t132192 = true := by
  dsimp only [t132192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168838_ok]
  decide +kernel
def t132191 : CertTree := (.advance 3 5 t168837)
theorem t132191_ok : checkTreeNode 11 72 11 [1,8,0,7,4,6,0,0,3,2] [] [] t132191 = true := by
  dsimp only [t132191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168837_ok]
  decide +kernel
def t132190 : CertTree := (.advance 7 9 t168836)
theorem t132190_ok : checkTreeNode 11 72 11 [1,0,7,0,4,6,9,8,3,2] [] [] t132190 = true := by
  dsimp only [t132190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168836_ok]
  decide +kernel
def t132189 : CertTree := (.branch false t168833 [(1,t168834),(7,t168835)])
theorem t132189_ok : checkTreeNode 11 72 11 [1,0,7,9,4,6,8,0,3,2] [] [] t132189 = true := by
  dsimp only [t132189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168833_ok,t168834_ok,t168835_ok]
  decide +kernel
def t132188 : CertTree := (.branch false t168829 [(1,t168830),(3,t168831),(7,t168832)])
theorem t132188_ok : checkTreeNode 11 72 11 [1,0,7,0,4,6,8,0,3,2] [9] [] t132188 = true := by
  dsimp only [t132188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168829_ok,t168830_ok,t168831_ok,t168832_ok]
  decide +kernel
def t132187 : CertTree := (.branch false t168825 [(3,t168826),(6,t168827),(7,t168828)])
theorem t132187_ok : checkTreeNode 11 72 11 [1,8,7,0,4,6,0,0,3,2] [] [] t132187 = true := by
  dsimp only [t132187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168825_ok,t168826_ok,t168827_ok,t168828_ok]
  decide +kernel
def t132186 : CertTree := (.branch false t168821 [(2,t168822),(3,t168823),(6,t168824)])
theorem t132186_ok : checkTreeNode 11 72 11 [1,7,0,0,4,6,0,9,3,2] [] [] t132186 = true := by
  dsimp only [t132186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168821_ok,t168822_ok,t168823_ok,t168824_ok]
  decide +kernel
def t132185 : CertTree := (.branch false t168817 [(2,t168818),(3,t168819),(7,t168820)])
theorem t132185_ok : checkTreeNode 11 72 11 [1,7,0,0,4,6,9,0,3,2] [] [] t132185 = true := by
  dsimp only [t132185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168817_ok,t168818_ok,t168819_ok,t168820_ok]
  decide +kernel
def t132184 : CertTree := (.branch false t168813 [(2,t168814),(6,t168815),(7,t168816)])
theorem t132184_ok : checkTreeNode 11 72 11 [1,7,0,9,4,6,0,0,3,2] [] [] t132184 = true := by
  dsimp only [t132184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168813_ok,t168814_ok,t168815_ok,t168816_ok]
  decide +kernel
def t132183 : CertTree := (.branch false t168809 [(3,t168810),(6,t168811),(7,t168812)])
theorem t132183_ok : checkTreeNode 11 72 11 [1,7,9,0,4,6,0,0,3,2] [] [] t132183 = true := by
  dsimp only [t132183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168809_ok,t168810_ok,t168811_ok,t168812_ok]
  decide +kernel
def t92535 : CertTree := (.conflictDup 3 5 7 9)
theorem t92535_ok : checkTreeNode 11 72 10 [1,0,0,8,4,6,7,9,3,2] [] [] t92535 = true := by
  decide +kernel
def t92534 : CertTree := (.conflictDup 2 4 4 7)
theorem t92534_ok : checkTreeNode 11 72 10 [1,0,9,8,4,6,7,0,3,2] [] [] t92534 = true := by
  decide +kernel
def t92533 : CertTree := (.conflictDup 0 2 4 6)
theorem t92533_ok : checkTreeNode 11 72 10 [1,9,0,8,4,6,7,0,3,2] [] [] t92533 = true := by
  decide +kernel
def t92532 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92532_ok : checkTreeNode 11 72 10 [1,0,0,8,4,6,7,0,3,2] [9] [] t92532 = true := by
  decide +kernel
def t92531 : CertTree := (.dual 8 [(1,p 0xf14830e1882),(1,p 0x14840e1882)] [])
theorem t92531_ok : checkTreeNode 11 72 10 [1,0,8,0,4,6,7,9,3,2] [] [] t92531 = true := by
  decide +kernel
def t92530 : CertTree := (.conflictDup 3 5 5 7)
theorem t92530_ok : checkTreeNode 11 72 10 [1,0,8,9,4,6,7,0,3,2] [] [] t92530 = true := by
  decide +kernel
def t92529 : CertTree := (.conflictDup 1 3 4 7)
theorem t92529_ok : checkTreeNode 11 72 10 [1,9,8,0,4,6,7,0,3,2] [] [] t92529 = true := by
  decide +kernel
def t92528 : CertTree := (.dual 16 [(1,p 0x2a520e290614828f1c83162882),(4,p 0x421010840a1082)] [])
theorem t92528_ok : checkTreeNode 11 72 10 [1,0,8,0,4,6,7,0,3,2] [9] [] t92528 = true := by
  decide +kernel
def t92527 : CertTree := (.advance 4 6 t132194)
theorem t92527_ok : checkTreeNode 11 72 10 [1,8,0,0,4,6,7,0,3,2] [] [] t92527 = true := by
  dsimp only [t92527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132194_ok]
  decide +kernel
def t92526 : CertTree := (.conflictDup 5 7 7 10)
theorem t92526_ok : checkTreeNode 11 72 10 [1,0,0,7,4,6,8,9,3,2] [] [] t92526 = true := by
  decide +kernel
def t92525 : CertTree := (.advance 4 6 t132193)
theorem t92525_ok : checkTreeNode 11 72 10 [1,0,9,7,4,6,8,0,3,2] [] [] t92525 = true := by
  dsimp only [t92525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132193_ok]
  decide +kernel
def t92524 : CertTree := (.conflictDup 0 2 4 6)
theorem t92524_ok : checkTreeNode 11 72 10 [1,9,0,7,4,6,8,0,3,2] [] [] t92524 = true := by
  decide +kernel
def t92523 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92523_ok : checkTreeNode 11 72 10 [1,0,0,7,4,6,8,0,3,2] [9] [] t92523 = true := by
  decide +kernel
def t92522 : CertTree := (.advance 4 6 t132192)
theorem t92522_ok : checkTreeNode 11 72 10 [1,0,8,7,4,6,0,9,3,2] [] [] t92522 = true := by
  dsimp only [t92522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132192_ok]
  decide +kernel
def t92521 : CertTree := (.conflictDup 2 4 5 7)
theorem t92521_ok : checkTreeNode 11 72 10 [1,0,8,7,4,6,9,0,3,2] [] [] t92521 = true := by
  decide +kernel
def t92520 : CertTree := (.conflictDup 0 2 4 6)
theorem t92520_ok : checkTreeNode 11 72 10 [1,9,8,7,4,6,0,0,3,2] [] [] t92520 = true := by
  decide +kernel
def t92519 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92519_ok : checkTreeNode 11 72 10 [1,0,8,7,4,6,0,0,3,2] [9] [] t92519 = true := by
  decide +kernel
def t92518 : CertTree := (.advance 4 6 t132191)
theorem t92518_ok : checkTreeNode 11 72 10 [1,8,0,7,4,6,0,0,3,2] [] [] t92518 = true := by
  dsimp only [t92518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132191_ok]
  decide +kernel
def t92517 : CertTree := (.advance 4 6 t132190)
theorem t92517_ok : checkTreeNode 11 72 10 [1,0,7,0,4,6,9,8,3,2] [] [] t92517 = true := by
  dsimp only [t92517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132190_ok]
  decide +kernel
def t92516 : CertTree := (.conflictDup 3 5 7 10)
theorem t92516_ok : checkTreeNode 11 72 10 [1,0,7,9,4,6,0,8,3,2] [] [] t92516 = true := by
  decide +kernel
def t92515 : CertTree := (.conflictDup 0 2 4 6)
theorem t92515_ok : checkTreeNode 11 72 10 [1,9,7,0,4,6,0,8,3,2] [] [] t92515 = true := by
  decide +kernel
def t92514 : CertTree := (.dual 10005 [(556,p 0x1528e612728f1883122082),(833,p 0x1e39cc14840e1882),(1667,p 0x39ce14840a1082)] [])
theorem t92514_ok : checkTreeNode 11 72 10 [1,0,7,0,4,6,0,8,3,2] [9] [] t92514 = true := by
  decide +kernel
def t92513 : CertTree := (.conflictDup 5 7 7 10)
theorem t92513_ok : checkTreeNode 11 72 10 [1,0,7,0,4,6,8,9,3,2] [] [] t92513 = true := by
  decide +kernel
def t92512 : CertTree := (.advance 4 6 t132189)
theorem t92512_ok : checkTreeNode 11 72 10 [1,0,7,9,4,6,8,0,3,2] [] [] t92512 = true := by
  dsimp only [t92512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132189_ok]
  decide +kernel
def t92511 : CertTree := (.conflictDup 0 2 4 6)
theorem t92511_ok : checkTreeNode 11 72 10 [1,9,7,0,4,6,8,0,3,2] [] [] t92511 = true := by
  decide +kernel
def t92510 : CertTree := (.advance 4 6 t132188)
theorem t92510_ok : checkTreeNode 11 72 10 [1,0,7,0,4,6,8,0,3,2] [9] [] t92510 = true := by
  dsimp only [t92510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132188_ok]
  decide +kernel
def t92509 : CertTree := (.conflictDup 3 5 7 9)
theorem t92509_ok : checkTreeNode 11 72 10 [1,0,7,8,4,6,0,9,3,2] [] [] t92509 = true := by
  decide +kernel
def t92508 : CertTree := (.conflictDup 2 4 5 7)
theorem t92508_ok : checkTreeNode 11 72 10 [1,0,7,8,4,6,9,0,3,2] [] [] t92508 = true := by
  decide +kernel
def t92507 : CertTree := (.conflictDup 0 2 4 6)
theorem t92507_ok : checkTreeNode 11 72 10 [1,9,7,8,4,6,0,0,3,2] [] [] t92507 = true := by
  decide +kernel
def t92506 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92506_ok : checkTreeNode 11 72 10 [1,0,7,8,4,6,0,0,3,2] [9] [] t92506 = true := by
  decide +kernel
def t92505 : CertTree := (.advance 4 6 t132187)
theorem t92505_ok : checkTreeNode 11 72 10 [1,8,7,0,4,6,0,0,3,2] [] [] t92505 = true := by
  dsimp only [t92505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132187_ok]
  decide +kernel
def t92504 : CertTree := (.advance 4 6 t132186)
theorem t92504_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,0,9,3,2] [] [] t92504 = true := by
  dsimp only [t92504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132186_ok]
  decide +kernel
def t92503 : CertTree := (.advance 4 6 t132185)
theorem t92503_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,9,0,3,2] [] [] t92503 = true := by
  dsimp only [t92503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132185_ok]
  decide +kernel
def t92502 : CertTree := (.advance 4 6 t132184)
theorem t92502_ok : checkTreeNode 11 72 10 [1,7,0,9,4,6,0,0,3,2] [] [] t92502 = true := by
  dsimp only [t92502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132184_ok]
  decide +kernel
def t92501 : CertTree := (.advance 4 6 t132183)
theorem t92501_ok : checkTreeNode 11 72 10 [1,7,9,0,4,6,0,0,3,2] [] [] t92501 = true := by
  dsimp only [t92501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132183_ok]
  decide +kernel
def t92500 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t92500_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,0,0,3,2] [9] [] t92500 = true := by
  decide +kernel
def t55971 : CertTree := (.conflictDup 5 7 7 10)
theorem t55971_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,7,8,3,2] [] [] t55971 = true := by
  decide +kernel
def t55970 : CertTree := (.branch false t92532 [(1,t92533),(2,t92534),(7,t92535)])
theorem t55970_ok : checkTreeNode 11 72 9 [1,0,0,8,4,6,7,0,3,2] [] [] t55970 = true := by
  dsimp only [t55970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92532_ok,t92533_ok,t92534_ok,t92535_ok]
  decide +kernel
def t55969 : CertTree := (.branch false t92528 [(1,t92529),(3,t92530),(7,t92531)])
theorem t55969_ok : checkTreeNode 11 72 9 [1,0,8,0,4,6,7,0,3,2] [] [] t55969 = true := by
  dsimp only [t55969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92528_ok,t92529_ok,t92530_ok,t92531_ok]
  decide +kernel
def t55968 : CertTree := (.advance 0 2 t92527)
theorem t55968_ok : checkTreeNode 11 72 9 [1,8,0,0,4,6,7,0,3,2] [] [] t55968 = true := by
  dsimp only [t55968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92527_ok]
  decide +kernel
def t55967 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t55967_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,7,0,3,2] [8] [] t55967 = true := by
  decide +kernel
def t55966 : CertTree := (.conflictDup 3 5 7 9)
theorem t55966_ok : checkTreeNode 11 72 9 [1,0,0,7,4,6,0,8,3,2] [] [] t55966 = true := by
  decide +kernel
def t55965 : CertTree := (.branch false t92523 [(1,t92524),(2,t92525),(7,t92526)])
theorem t55965_ok : checkTreeNode 11 72 9 [1,0,0,7,4,6,8,0,3,2] [] [] t55965 = true := by
  dsimp only [t55965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92523_ok,t92524_ok,t92525_ok,t92526_ok]
  decide +kernel
def t55964 : CertTree := (.branch false t92519 [(1,t92520),(6,t92521),(7,t92522)])
theorem t55964_ok : checkTreeNode 11 72 9 [1,0,8,7,4,6,0,0,3,2] [] [] t55964 = true := by
  dsimp only [t55964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92519_ok,t92520_ok,t92521_ok,t92522_ok]
  decide +kernel
def t55963 : CertTree := (.advance 0 2 t92518)
theorem t55963_ok : checkTreeNode 11 72 9 [1,8,0,7,4,6,0,0,3,2] [] [] t55963 = true := by
  dsimp only [t55963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92518_ok]
  decide +kernel
def t55962 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t55962_ok : checkTreeNode 11 72 9 [1,0,0,7,4,6,0,0,3,2] [8] [] t55962 = true := by
  decide +kernel
def t55961 : CertTree := (.branch false t92514 [(1,t92515),(3,t92516),(6,t92517)])
theorem t55961_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,0,8,3,2] [] [] t55961 = true := by
  dsimp only [t55961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92514_ok,t92515_ok,t92516_ok,t92517_ok]
  decide +kernel
def t55960 : CertTree := (.branch false t92510 [(1,t92511),(3,t92512),(7,t92513)])
theorem t55960_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,8,0,3,2] [] [] t55960 = true := by
  dsimp only [t55960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92510_ok,t92511_ok,t92512_ok,t92513_ok]
  decide +kernel
def t55959 : CertTree := (.branch false t92506 [(1,t92507),(6,t92508),(7,t92509)])
theorem t55959_ok : checkTreeNode 11 72 9 [1,0,7,8,4,6,0,0,3,2] [] [] t55959 = true := by
  dsimp only [t55959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92506_ok,t92507_ok,t92508_ok,t92509_ok]
  decide +kernel
def t55958 : CertTree := (.advance 0 2 t92505)
theorem t55958_ok : checkTreeNode 11 72 9 [1,8,7,0,4,6,0,0,3,2] [] [] t55958 = true := by
  dsimp only [t55958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92505_ok]
  decide +kernel
def t55957 : CertTree := (.dual 10001 [(417,p 0x55520e60e728d14830e1882),(833,p 0x5511ce60e728d14830e1882),(1250,p 0x54f1ce60e728b10830e1882)] [])
theorem t55957_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,0,0,3,2] [8] [] t55957 = true := by
  decide +kernel
def t55956 : CertTree := (.branch false t92500 [(2,t92501),(3,t92502),(6,t92503),(7,t92504)])
theorem t55956_ok : checkTreeNode 11 72 9 [1,7,0,0,4,6,0,0,3,2] [] [] t55956 = true := by
  dsimp only [t55956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92500_ok,t92501_ok,t92502_ok,t92503_ok,t92504_ok]
  decide +kernel
def t28888 : CertTree := (.conflictDup 4 6 7 9)
theorem t28888_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,0,7,3,2] [] [] t28888 = true := by
  decide +kernel
def t28887 : CertTree := (.branch false t55967 [(1,t55968),(2,t55969),(3,t55970),(7,t55971)])
theorem t28887_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,7,0,3,2] [] [] t28887 = true := by
  dsimp only [t28887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55967_ok,t55968_ok,t55969_ok,t55970_ok,t55971_ok]
  decide +kernel
def t28886 : CertTree := (.branch false t55962 [(1,t55963),(2,t55964),(6,t55965),(7,t55966)])
theorem t28886_ok : checkTreeNode 11 72 8 [1,0,0,7,4,6,0,0,3,2] [] [] t28886 = true := by
  dsimp only [t28886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55962_ok,t55963_ok,t55964_ok,t55965_ok,t55966_ok]
  decide +kernel
def t28885 : CertTree := (.branch false t55957 [(1,t55958),(3,t55959),(6,t55960),(7,t55961)])
theorem t28885_ok : checkTreeNode 11 72 8 [1,0,7,0,4,6,0,0,3,2] [] [] t28885 = true := by
  dsimp only [t28885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55957_ok,t55958_ok,t55959_ok,t55960_ok,t55961_ok]
  decide +kernel
def t28884 : CertTree := (.advance 0 2 t55956)
theorem t28884_ok : checkTreeNode 11 72 8 [1,7,0,0,4,6,0,0,3,2] [] [] t28884 = true := by
  dsimp only [t28884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55956_ok]
  decide +kernel
def t28883 : CertTree := (.dual 10000 [(769,p 0xaa639cc1ce51a58e1882),(385,p 0xaa639cc1ce51a48e1882),(769,p 0xa9e39cc1ce51a48e1882),(385,p 0xa9e39cc1ce51638e1882),(384,p 0x4cf1ce61638a1082)] [])
theorem t28883_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,0,0,3,2] [7] [] t28883 = true := by
  decide +kernel
def t12064 : CertTree := (.branch false t28883 [(1,t28884),(2,t28885),(3,t28886),(6,t28887),(7,t28888)])
theorem t12064_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,0,0,3,2] [] [] t12064 = true := by
  dsimp only [t12064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28883_ok,t28884_ok,t28885_ok,t28886_ok,t28887_ok,t28888_ok]
  decide +kernel
end Pure11L72
