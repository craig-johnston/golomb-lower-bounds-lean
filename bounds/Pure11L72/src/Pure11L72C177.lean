import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222658 : CertTree := (.conflictDup 1 3 7 9)
theorem t222658_ok : checkTreeNode 11 72 15 [1,14,3,4,5,13,10,11,6,2] [] [] t222658 = true := by
  decide +kernel
def t222657 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t222657_ok : checkTreeNode 11 72 15 [1,0,3,4,5,13,10,11,6,2] [14] [] t222657 = true := by
  decide +kernel
def t212850 : CertTree := (.conflictDup 4 6 7 10)
theorem t212850_ok : checkTreeNode 11 72 14 [1,0,3,4,5,13,11,10,6,2] [] [] t212850 = true := by
  decide +kernel
def t212849 : CertTree := (.conflictDup 1 3 7 9)
theorem t212849_ok : checkTreeNode 11 72 14 [1,13,3,4,5,0,11,10,6,2] [] [] t212849 = true := by
  decide +kernel
def t212848 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t212848_ok : checkTreeNode 11 72 14 [1,0,3,4,5,0,11,10,6,2] [13] [] t212848 = true := by
  decide +kernel
def t212847 : CertTree := (.branch false t222657 [(1,t222658)])
theorem t212847_ok : checkTreeNode 11 72 14 [1,0,3,4,5,13,10,11,6,2] [] [] t212847 = true := by
  dsimp only [t212847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222657_ok,t222658_ok]
  decide +kernel
def t212846 : CertTree := (.conflictDup 0 3 7 9)
theorem t212846_ok : checkTreeNode 11 72 14 [1,13,3,4,5,0,10,11,6,2] [] [] t212846 = true := by
  decide +kernel
def t212845 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t212845_ok : checkTreeNode 11 72 14 [1,0,3,4,5,0,10,11,6,2] [13] [] t212845 = true := by
  decide +kernel
def t212844 : CertTree := (.conflictDup 2 6 6 9)
theorem t212844_ok : checkTreeNode 11 72 14 [1,0,3,4,5,13,11,6,8,2] [] [] t212844 = true := by
  decide +kernel
def t212843 : CertTree := (.conflictDup 1 3 7 10)
theorem t212843_ok : checkTreeNode 11 72 14 [1,13,3,4,5,0,11,6,8,2] [] [] t212843 = true := by
  decide +kernel
def t212842 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t212842_ok : checkTreeNode 11 72 14 [1,0,3,4,5,0,11,6,8,2] [13] [] t212842 = true := by
  decide +kernel
def t193637 : CertTree := (.conflictDup 4 6 6 10)
theorem t193637_ok : checkTreeNode 11 72 13 [1,0,3,4,12,10,9,5,6,2] [] [] t193637 = true := by
  decide +kernel
def t193636 : CertTree := (.conflictDup 0 2 7 10)
theorem t193636_ok : checkTreeNode 11 72 13 [1,12,3,4,0,10,9,5,6,2] [] [] t193636 = true := by
  decide +kernel
def t193635 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193635_ok : checkTreeNode 11 72 13 [1,0,3,4,0,10,9,5,6,2] [12] [] t193635 = true := by
  decide +kernel
def t193634 : CertTree := (.conflictDup 4 6 6 9)
theorem t193634_ok : checkTreeNode 11 72 13 [1,0,3,4,12,9,10,5,6,2] [] [] t193634 = true := by
  decide +kernel
def t193633 : CertTree := (.conflictDup 0 2 7 10)
theorem t193633_ok : checkTreeNode 11 72 13 [1,12,3,4,0,9,10,5,6,2] [] [] t193633 = true := by
  decide +kernel
def t193632 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193632_ok : checkTreeNode 11 72 13 [1,0,3,4,0,9,10,5,6,2] [12] [] t193632 = true := by
  decide +kernel
def t193631 : CertTree := (.conflictDup 3 6 6 9)
theorem t193631_ok : checkTreeNode 11 72 13 [1,0,3,4,10,9,12,5,6,2] [] [] t193631 = true := by
  decide +kernel
def t193630 : CertTree := (.conflictDup 0 2 7 10)
theorem t193630_ok : checkTreeNode 11 72 13 [1,12,3,4,10,9,0,5,6,2] [] [] t193630 = true := by
  decide +kernel
def t193629 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t193629_ok : checkTreeNode 11 72 13 [1,0,3,4,10,9,0,5,6,2] [12] [] t193629 = true := by
  decide +kernel
def t193628 : CertTree := (.conflictDup 2 5 7 10)
theorem t193628_ok : checkTreeNode 11 72 13 [1,0,3,4,12,6,5,9,8,2] [] [] t193628 = true := by
  decide +kernel
def t193627 : CertTree := (.conflictDup 1 4 7 10)
theorem t193627_ok : checkTreeNode 11 72 13 [1,12,3,4,0,6,5,9,8,2] [] [] t193627 = true := by
  decide +kernel
def t193626 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193626_ok : checkTreeNode 11 72 13 [1,0,3,4,0,6,5,9,8,2] [12] [] t193626 = true := by
  decide +kernel
def t193625 : CertTree := (.conflictDup 2 5 7 10)
theorem t193625_ok : checkTreeNode 11 72 13 [1,0,3,4,12,5,6,9,8,2] [] [] t193625 = true := by
  decide +kernel
def t193624 : CertTree := (.conflictDup 1 4 7 10)
theorem t193624_ok : checkTreeNode 11 72 13 [1,12,3,4,0,5,6,9,8,2] [] [] t193624 = true := by
  decide +kernel
def t193623 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193623_ok : checkTreeNode 11 72 13 [1,0,3,4,0,5,6,9,8,2] [12] [] t193623 = true := by
  decide +kernel
def t193622 : CertTree := (.branch false t212848 [(1,t212849),(5,t212850)])
theorem t193622_ok : checkTreeNode 11 72 13 [1,0,3,4,5,0,11,10,6,2] [] [] t193622 = true := by
  dsimp only [t193622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212848_ok,t212849_ok,t212850_ok]
  decide +kernel
def t193621 : CertTree := (.branch false t212845 [(1,t212846),(5,t212847)])
theorem t193621_ok : checkTreeNode 11 72 13 [1,0,3,4,5,0,10,11,6,2] [] [] t193621 = true := by
  dsimp only [t193621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212845_ok,t212846_ok,t212847_ok]
  decide +kernel
def t193620 : CertTree := (.branch false t212842 [(1,t212843),(5,t212844)])
theorem t193620_ok : checkTreeNode 11 72 13 [1,0,3,4,5,0,11,6,8,2] [] [] t193620 = true := by
  dsimp only [t193620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212842_ok,t212843_ok,t212844_ok]
  decide +kernel
def t164634 : CertTree := (.branch false t193635 [(1,t193636),(4,t193637)])
theorem t164634_ok : checkTreeNode 11 72 12 [1,0,3,4,0,10,9,5,6,2] [] [] t164634 = true := by
  dsimp only [t164634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193635_ok,t193636_ok,t193637_ok]
  decide +kernel
def t164633 : CertTree := (.branch false t193632 [(1,t193633),(4,t193634)])
theorem t164633_ok : checkTreeNode 11 72 12 [1,0,3,4,0,9,10,5,6,2] [] [] t164633 = true := by
  dsimp only [t164633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193632_ok,t193633_ok,t193634_ok]
  decide +kernel
def t164632 : CertTree := (.branch false t193629 [(1,t193630),(6,t193631)])
theorem t164632_ok : checkTreeNode 11 72 12 [1,0,3,4,10,9,0,5,6,2] [] [] t164632 = true := by
  dsimp only [t164632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193629_ok,t193630_ok,t193631_ok]
  decide +kernel
def t164631 : CertTree := (.conflictDup 2 5 7 10)
theorem t164631_ok : checkTreeNode 11 72 12 [1,0,3,4,11,9,5,10,6,2] [] [] t164631 = true := by
  decide +kernel
def t164630 : CertTree := (.conflictDup 1 4 7 10)
theorem t164630_ok : checkTreeNode 11 72 12 [1,11,3,4,0,9,5,10,6,2] [] [] t164630 = true := by
  decide +kernel
def t164629 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164629_ok : checkTreeNode 11 72 12 [1,0,3,4,0,9,5,10,6,2] [11] [] t164629 = true := by
  decide +kernel
def t164628 : CertTree := (.conflictDup 4 6 7 10)
theorem t164628_ok : checkTreeNode 11 72 12 [1,0,3,4,9,10,5,11,6,2] [] [] t164628 = true := by
  decide +kernel
def t164627 : CertTree := (.conflictDup 0 3 5 7)
theorem t164627_ok : checkTreeNode 11 72 12 [1,11,3,4,9,10,5,0,6,2] [] [] t164627 = true := by
  decide +kernel
def t164626 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164626_ok : checkTreeNode 11 72 12 [1,0,3,4,9,10,5,0,6,2] [11] [] t164626 = true := by
  decide +kernel
def t164625 : CertTree := (.branch false t193626 [(1,t193627),(4,t193628)])
theorem t164625_ok : checkTreeNode 11 72 12 [1,0,3,4,0,6,5,9,8,2] [] [] t164625 = true := by
  dsimp only [t164625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193626_ok,t193627_ok,t193628_ok]
  decide +kernel
def t164624 : CertTree := (.conflictDup 2 5 7 10)
theorem t164624_ok : checkTreeNode 11 72 12 [1,0,3,4,11,5,9,10,6,2] [] [] t164624 = true := by
  decide +kernel
def t164623 : CertTree := (.conflictDup 1 4 7 10)
theorem t164623_ok : checkTreeNode 11 72 12 [1,11,3,4,0,5,9,10,6,2] [] [] t164623 = true := by
  decide +kernel
def t164622 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164622_ok : checkTreeNode 11 72 12 [1,0,3,4,0,5,9,10,6,2] [11] [] t164622 = true := by
  decide +kernel
def t164621 : CertTree := (.conflictDup 2 6 6 8)
theorem t164621_ok : checkTreeNode 11 72 12 [1,0,3,4,9,5,10,11,6,2] [] [] t164621 = true := by
  decide +kernel
def t164620 : CertTree := (.conflictDup 0 3 5 7)
theorem t164620_ok : checkTreeNode 11 72 12 [1,11,3,4,9,5,10,0,6,2] [] [] t164620 = true := by
  decide +kernel
def t164619 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164619_ok : checkTreeNode 11 72 12 [1,0,3,4,9,5,10,0,6,2] [11] [] t164619 = true := by
  decide +kernel
def t164618 : CertTree := (.branch false t193623 [(1,t193624),(4,t193625)])
theorem t164618_ok : checkTreeNode 11 72 12 [1,0,3,4,0,5,6,9,8,2] [] [] t164618 = true := by
  dsimp only [t164618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193623_ok,t193624_ok,t193625_ok]
  decide +kernel
def t164617 : CertTree := (.advance 2 5 t193622)
theorem t164617_ok : checkTreeNode 11 72 12 [1,0,3,4,5,0,11,10,6,2] [] [] t164617 = true := by
  dsimp only [t164617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193622_ok]
  decide +kernel
def t164616 : CertTree := (.conflictDup 4 6 7 9)
theorem t164616_ok : checkTreeNode 11 72 12 [1,0,3,4,5,11,0,10,6,2] [] [] t164616 = true := by
  decide +kernel
def t164615 : CertTree := (.conflictDup 1 4 7 10)
theorem t164615_ok : checkTreeNode 11 72 12 [1,11,3,4,5,0,0,10,6,2] [] [] t164615 = true := by
  decide +kernel
def t164614 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t164614_ok : checkTreeNode 11 72 12 [1,0,3,4,5,0,0,10,6,2] [11] [] t164614 = true := by
  decide +kernel
def t164613 : CertTree := (.advance 2 5 t193621)
theorem t164613_ok : checkTreeNode 11 72 12 [1,0,3,4,5,0,10,11,6,2] [] [] t164613 = true := by
  dsimp only [t164613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193621_ok]
  decide +kernel
def t164612 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882),(1,p 0x4210)] [])
theorem t164612_ok : checkTreeNode 11 72 12 [1,0,3,4,5,11,10,0,6,2] [] [] t164612 = true := by
  decide +kernel
def t164611 : CertTree := (.conflictDup 0 2 2 5)
theorem t164611_ok : checkTreeNode 11 72 12 [1,11,3,4,5,0,10,0,6,2] [] [] t164611 = true := by
  decide +kernel
def t164610 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t164610_ok : checkTreeNode 11 72 12 [1,0,3,4,5,0,10,0,6,2] [11] [] t164610 = true := by
  decide +kernel
def t164609 : CertTree := (.advance 2 5 t193620)
theorem t164609_ok : checkTreeNode 11 72 12 [1,0,3,4,5,0,11,6,8,2] [] [] t164609 = true := by
  dsimp only [t164609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193620_ok]
  decide +kernel
def t164608 : CertTree := (.conflictDup 4 6 7 10)
theorem t164608_ok : checkTreeNode 11 72 12 [1,0,3,4,5,11,0,6,8,2] [] [] t164608 = true := by
  decide +kernel
def t164607 : CertTree := (.conflictDup 1 3 7 9)
theorem t164607_ok : checkTreeNode 11 72 12 [1,11,3,4,5,0,0,6,8,2] [] [] t164607 = true := by
  decide +kernel
def t164606 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t164606_ok : checkTreeNode 11 72 12 [1,0,3,4,5,0,0,6,8,2] [11] [] t164606 = true := by
  decide +kernel
def t128071 : CertTree := (.advance 7 9 t164634)
theorem t128071_ok : checkTreeNode 11 72 11 [1,0,3,4,0,10,9,5,6,2] [] [] t128071 = true := by
  dsimp only [t128071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164634_ok]
  decide +kernel
def t128070 : CertTree := (.conflictDup 3 5 6 8)
theorem t128070_ok : checkTreeNode 11 72 11 [1,0,3,4,10,0,9,5,6,2] [] [] t128070 = true := by
  decide +kernel
def t128069 : CertTree := (.conflictDup 1 3 7 10)
theorem t128069_ok : checkTreeNode 11 72 11 [1,10,3,4,0,0,9,5,6,2] [] [] t128069 = true := by
  decide +kernel
def t128068 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128068_ok : checkTreeNode 11 72 11 [1,0,3,4,0,0,9,5,6,2] [10] [] t128068 = true := by
  decide +kernel
def t128067 : CertTree := (.advance 7 9 t164633)
theorem t128067_ok : checkTreeNode 11 72 11 [1,0,3,4,0,9,10,5,6,2] [] [] t128067 = true := by
  dsimp only [t128067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164633_ok]
  decide +kernel
def t128066 : CertTree := (.advance 7 9 t164632)
theorem t128066_ok : checkTreeNode 11 72 11 [1,0,3,4,10,9,0,5,6,2] [] [] t128066 = true := by
  dsimp only [t128066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164632_ok]
  decide +kernel
def t128065 : CertTree := (.conflictDup 1 3 7 10)
theorem t128065_ok : checkTreeNode 11 72 11 [1,10,3,4,0,9,0,5,6,2] [] [] t128065 = true := by
  decide +kernel
def t128064 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128064_ok : checkTreeNode 11 72 11 [1,0,3,4,0,9,0,5,6,2] [10] [] t128064 = true := by
  decide +kernel
def t128063 : CertTree := (.conflictDup 5 7 7 9)
theorem t128063_ok : checkTreeNode 11 72 11 [1,0,3,4,0,10,5,9,6,2] [] [] t128063 = true := by
  decide +kernel
def t128062 : CertTree := (.conflictDup 2 5 7 10)
theorem t128062_ok : checkTreeNode 11 72 11 [1,0,3,4,10,0,5,9,6,2] [] [] t128062 = true := by
  decide +kernel
def t128061 : CertTree := (.conflictDup 1 4 7 10)
theorem t128061_ok : checkTreeNode 11 72 11 [1,10,3,4,0,0,5,9,6,2] [] [] t128061 = true := by
  decide +kernel
def t128060 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128060_ok : checkTreeNode 11 72 11 [1,0,3,4,0,0,5,9,6,2] [10] [] t128060 = true := by
  decide +kernel
def t128059 : CertTree := (.branch false t164629 [(1,t164630),(4,t164631)])
theorem t128059_ok : checkTreeNode 11 72 11 [1,0,3,4,0,9,5,10,6,2] [] [] t128059 = true := by
  dsimp only [t128059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164629_ok,t164630_ok,t164631_ok]
  decide +kernel
def t128058 : CertTree := (.conflictDup 3 5 5 7)
theorem t128058_ok : checkTreeNode 11 72 11 [1,0,3,4,10,9,5,0,6,2] [] [] t128058 = true := by
  decide +kernel
def t128057 : CertTree := (.conflictDup 0 3 5 7)
theorem t128057_ok : checkTreeNode 11 72 11 [1,10,3,4,0,9,5,0,6,2] [] [] t128057 = true := by
  decide +kernel
def t128056 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128056_ok : checkTreeNode 11 72 11 [1,0,3,4,0,9,5,0,6,2] [10] [] t128056 = true := by
  decide +kernel
def t128055 : CertTree := (.conflictDup 2 5 7 9)
theorem t128055_ok : checkTreeNode 11 72 11 [1,0,3,4,9,0,5,10,6,2] [] [] t128055 = true := by
  decide +kernel
def t128054 : CertTree := (.branch false t164626 [(1,t164627),(7,t164628)])
theorem t128054_ok : checkTreeNode 11 72 11 [1,0,3,4,9,10,5,0,6,2] [] [] t128054 = true := by
  dsimp only [t128054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164626_ok,t164627_ok,t164628_ok]
  decide +kernel
def t128053 : CertTree := (.conflictDup 1 3 3 5)
theorem t128053_ok : checkTreeNode 11 72 11 [1,10,3,4,9,0,5,0,6,2] [] [] t128053 = true := by
  decide +kernel
def t128052 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128052_ok : checkTreeNode 11 72 11 [1,0,3,4,9,0,5,0,6,2] [10] [] t128052 = true := by
  decide +kernel
def t128051 : CertTree := (.advance 5 7 t164625)
theorem t128051_ok : checkTreeNode 11 72 11 [1,0,3,4,0,6,5,9,8,2] [] [] t128051 = true := by
  dsimp only [t128051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164625_ok]
  decide +kernel
def t128050 : CertTree := (.conflictDup 5 7 7 9)
theorem t128050_ok : checkTreeNode 11 72 11 [1,0,3,4,0,5,10,9,6,2] [] [] t128050 = true := by
  decide +kernel
def t128049 : CertTree := (.conflictDup 2 5 7 10)
theorem t128049_ok : checkTreeNode 11 72 11 [1,0,3,4,10,5,0,9,6,2] [] [] t128049 = true := by
  decide +kernel
def t128048 : CertTree := (.conflictDup 1 4 7 10)
theorem t128048_ok : checkTreeNode 11 72 11 [1,10,3,4,0,5,0,9,6,2] [] [] t128048 = true := by
  decide +kernel
def t128047 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128047_ok : checkTreeNode 11 72 11 [1,0,3,4,0,5,0,9,6,2] [10] [] t128047 = true := by
  decide +kernel
def t128046 : CertTree := (.branch false t164622 [(1,t164623),(4,t164624)])
theorem t128046_ok : checkTreeNode 11 72 11 [1,0,3,4,0,5,9,10,6,2] [] [] t128046 = true := by
  dsimp only [t128046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164622_ok,t164623_ok,t164624_ok]
  decide +kernel
def t128045 : CertTree := (.conflictDup 3 5 5 7)
theorem t128045_ok : checkTreeNode 11 72 11 [1,0,3,4,10,5,9,0,6,2] [] [] t128045 = true := by
  decide +kernel
def t128044 : CertTree := (.conflictDup 0 3 5 7)
theorem t128044_ok : checkTreeNode 11 72 11 [1,10,3,4,0,5,9,0,6,2] [] [] t128044 = true := by
  decide +kernel
def t128043 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128043_ok : checkTreeNode 11 72 11 [1,0,3,4,0,5,9,0,6,2] [10] [] t128043 = true := by
  decide +kernel
def t128042 : CertTree := (.conflictDup 3 6 7 10)
theorem t128042_ok : checkTreeNode 11 72 11 [1,0,3,4,9,5,0,10,6,2] [] [] t128042 = true := by
  decide +kernel
def t128041 : CertTree := (.branch false t164619 [(1,t164620),(7,t164621)])
theorem t128041_ok : checkTreeNode 11 72 11 [1,0,3,4,9,5,10,0,6,2] [] [] t128041 = true := by
  dsimp only [t128041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164619_ok,t164620_ok,t164621_ok]
  decide +kernel
def t128040 : CertTree := (.conflictDup 0 3 4 6)
theorem t128040_ok : checkTreeNode 11 72 11 [1,10,3,4,9,5,0,0,6,2] [] [] t128040 = true := by
  decide +kernel
def t128039 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t128039_ok : checkTreeNode 11 72 11 [1,0,3,4,9,5,0,0,6,2] [10] [] t128039 = true := by
  decide +kernel
def t128038 : CertTree := (.conflictDup 2 5 7 10)
theorem t128038_ok : checkTreeNode 11 72 11 [1,0,3,4,10,5,8,6,9,2] [] [] t128038 = true := by
  decide +kernel
def t128037 : CertTree := (.conflictDup 0 2 8 10)
theorem t128037_ok : checkTreeNode 11 72 11 [1,10,3,4,0,5,8,6,9,2] [] [] t128037 = true := by
  decide +kernel
def t128036 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128036_ok : checkTreeNode 11 72 11 [1,0,3,4,0,5,8,6,9,2] [10] [] t128036 = true := by
  decide +kernel
def t128035 : CertTree := (.advance 5 7 t164618)
theorem t128035_ok : checkTreeNode 11 72 11 [1,0,3,4,0,5,6,9,8,2] [] [] t128035 = true := by
  dsimp only [t128035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164618_ok]
  decide +kernel
def t128034 : CertTree := (.branch false t164614 [(1,t164615),(5,t164616),(6,t164617)])
theorem t128034_ok : checkTreeNode 11 72 11 [1,0,3,4,5,0,0,10,6,2] [] [] t128034 = true := by
  dsimp only [t128034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164614_ok,t164615_ok,t164616_ok,t164617_ok]
  decide +kernel
def t128033 : CertTree := (.branch false t164610 [(1,t164611),(5,t164612),(7,t164613)])
theorem t128033_ok : checkTreeNode 11 72 11 [1,0,3,4,5,0,10,0,6,2] [] [] t128033 = true := by
  dsimp only [t128033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164610_ok,t164611_ok,t164612_ok,t164613_ok]
  decide +kernel
def t128032 : CertTree := (.dual 10002 [(714,p 0x1554739839ca1ce4162882),(715,p 0x5511ce6122082),(2857,p 0x2239ce)] [])
theorem t128032_ok : checkTreeNode 11 72 11 [1,0,3,4,5,10,0,0,6,2] [] [] t128032 = true := by
  decide +kernel
def t128031 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t128031_ok : checkTreeNode 11 72 11 [1,10,3,4,5,0,0,0,6,2] [] [] t128031 = true := by
  decide +kernel
def t128030 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t128030_ok : checkTreeNode 11 72 11 [1,0,3,4,5,0,0,0,6,2] [10] [] t128030 = true := by
  decide +kernel
def t128029 : CertTree := (.branch false t164606 [(1,t164607),(5,t164608),(6,t164609)])
theorem t128029_ok : checkTreeNode 11 72 11 [1,0,3,4,5,0,0,6,8,2] [] [] t128029 = true := by
  dsimp only [t128029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164606_ok,t164607_ok,t164608_ok,t164609_ok]
  decide +kernel
def t88575 : CertTree := (.branch false t128068 [(1,t128069),(4,t128070),(5,t128071)])
theorem t88575_ok : checkTreeNode 11 72 10 [1,0,3,4,0,0,9,5,6,2] [] [] t88575 = true := by
  dsimp only [t88575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128068_ok,t128069_ok,t128070_ok,t128071_ok]
  decide +kernel
def t88574 : CertTree := (.branch false t128064 [(1,t128065),(4,t128066),(6,t128067)])
theorem t88574_ok : checkTreeNode 11 72 10 [1,0,3,4,0,9,0,5,6,2] [] [] t88574 = true := by
  dsimp only [t88574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128064_ok,t128065_ok,t128066_ok,t128067_ok]
  decide +kernel
def t88573 : CertTree := (.conflictDup 3 5 7 10)
theorem t88573_ok : checkTreeNode 11 72 10 [1,0,3,4,9,0,0,5,6,2] [] [] t88573 = true := by
  decide +kernel
def t88572 : CertTree := (.conflictDup 0 3 7 10)
theorem t88572_ok : checkTreeNode 11 72 10 [1,9,3,4,0,0,0,5,6,2] [] [] t88572 = true := by
  decide +kernel
def t88571 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t88571_ok : checkTreeNode 11 72 10 [1,0,3,4,0,0,0,5,6,2] [9] [] t88571 = true := by
  decide +kernel
def t88570 : CertTree := (.conflictDup 5 7 7 10)
theorem t88570_ok : checkTreeNode 11 72 10 [1,0,3,4,0,9,6,5,8,2] [] [] t88570 = true := by
  decide +kernel
def t88569 : CertTree := (.conflictDup 3 5 7 9)
theorem t88569_ok : checkTreeNode 11 72 10 [1,0,3,4,9,0,6,5,8,2] [] [] t88569 = true := by
  decide +kernel
def t88568 : CertTree := (.conflictDup 0 2 8 10)
theorem t88568_ok : checkTreeNode 11 72 10 [1,9,3,4,0,0,6,5,8,2] [] [] t88568 = true := by
  decide +kernel
def t88567 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t88567_ok : checkTreeNode 11 72 10 [1,0,3,4,0,0,6,5,8,2] [9] [] t88567 = true := by
  decide +kernel
def t88566 : CertTree := (.conflictDup 6 8 8 10)
theorem t88566_ok : checkTreeNode 11 72 10 [1,0,3,4,0,8,6,5,9,2] [] [] t88566 = true := by
  decide +kernel
def t88565 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t88565_ok : checkTreeNode 11 72 10 [1,0,3,4,9,8,6,5,0,2] [] [] t88565 = true := by
  decide +kernel
def t88564 : CertTree := (.dual 8 [(1,p 0x2a52503452902946),(1,p 0xa4a4314a),(2,p 0x94a4294a)] [])
theorem t88564_ok : checkTreeNode 11 72 10 [1,9,3,4,0,8,6,5,0,2] [] [] t88564 = true := by
  decide +kernel
def t88563 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88563_ok : checkTreeNode 11 72 10 [1,0,3,4,0,8,6,5,0,2] [9] [] t88563 = true := by
  decide +kernel
def t88562 : CertTree := (.conflictDup 6 8 8 10)
theorem t88562_ok : checkTreeNode 11 72 10 [1,0,3,4,8,0,6,5,9,2] [] [] t88562 = true := by
  decide +kernel
def t88561 : CertTree := (.conflictDup 2 5 5 7)
theorem t88561_ok : checkTreeNode 11 72 10 [1,0,3,4,8,9,6,5,0,2] [] [] t88561 = true := by
  decide +kernel
def t88560 : CertTree := (.conflictDup 1 3 3 5)
theorem t88560_ok : checkTreeNode 11 72 10 [1,9,3,4,8,0,6,5,0,2] [] [] t88560 = true := by
  decide +kernel
def t88559 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t88559_ok : checkTreeNode 11 72 10 [1,0,3,4,8,0,6,5,0,2] [9] [] t88559 = true := by
  decide +kernel
def t88558 : CertTree := (.conflictDup 5 7 7 10)
theorem t88558_ok : checkTreeNode 11 72 10 [1,0,3,4,0,6,9,5,8,2] [] [] t88558 = true := by
  decide +kernel
def t88557 : CertTree := (.conflictDup 4 6 7 10)
theorem t88557_ok : checkTreeNode 11 72 10 [1,0,3,4,9,6,0,5,8,2] [] [] t88557 = true := by
  decide +kernel
def t88556 : CertTree := (.conflictDup 0 2 8 10)
theorem t88556_ok : checkTreeNode 11 72 10 [1,9,3,4,0,6,0,5,8,2] [] [] t88556 = true := by
  decide +kernel
def t88555 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t88555_ok : checkTreeNode 11 72 10 [1,0,3,4,0,6,0,5,8,2] [9] [] t88555 = true := by
  decide +kernel
def t88554 : CertTree := (.conflictDup 5 7 7 9)
theorem t88554_ok : checkTreeNode 11 72 10 [1,0,3,4,0,6,8,5,9,2] [] [] t88554 = true := by
  decide +kernel
def t88553 : CertTree := (.conflictDup 3 5 6 8)
theorem t88553_ok : checkTreeNode 11 72 10 [1,0,3,4,9,6,8,5,0,2] [] [] t88553 = true := by
  decide +kernel
def t88552 : CertTree := (.conflictDup 0 3 6 8)
theorem t88552_ok : checkTreeNode 11 72 10 [1,9,3,4,0,6,8,5,0,2] [] [] t88552 = true := by
  decide +kernel
def t88551 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88551_ok : checkTreeNode 11 72 10 [1,0,3,4,0,6,8,5,0,2] [9] [] t88551 = true := by
  decide +kernel
def t88550 : CertTree := (.conflictDup 4 6 7 9)
theorem t88550_ok : checkTreeNode 11 72 10 [1,0,3,4,8,6,0,5,9,2] [] [] t88550 = true := by
  decide +kernel
def t88549 : CertTree := (.conflictDup 4 6 6 8)
theorem t88549_ok : checkTreeNode 11 72 10 [1,0,3,4,8,6,9,5,0,2] [] [] t88549 = true := by
  decide +kernel
def t88548 : CertTree := (.conflictDup 1 3 3 5)
theorem t88548_ok : checkTreeNode 11 72 10 [1,9,3,4,8,6,0,5,0,2] [] [] t88548 = true := by
  decide +kernel
def t88547 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t88547_ok : checkTreeNode 11 72 10 [1,0,3,4,8,6,0,5,0,2] [9] [] t88547 = true := by
  decide +kernel
def t88546 : CertTree := (.conflictDup 4 6 7 9)
theorem t88546_ok : checkTreeNode 11 72 10 [1,0,3,4,6,8,0,5,9,2] [] [] t88546 = true := by
  decide +kernel
def t88545 : CertTree := (.conflictDup 4 6 6 8)
theorem t88545_ok : checkTreeNode 11 72 10 [1,0,3,4,6,8,9,5,0,2] [] [] t88545 = true := by
  decide +kernel
def t88544 : CertTree := (.conflictDup 0 2 3 5)
theorem t88544_ok : checkTreeNode 11 72 10 [1,9,3,4,6,8,0,5,0,2] [] [] t88544 = true := by
  decide +kernel
def t88543 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t88543_ok : checkTreeNode 11 72 10 [1,0,3,4,6,8,0,5,0,2] [9] [] t88543 = true := by
  decide +kernel
def t88542 : CertTree := (.branch false t128060 [(1,t128061),(4,t128062),(5,t128063)])
theorem t88542_ok : checkTreeNode 11 72 10 [1,0,3,4,0,0,5,9,6,2] [] [] t88542 = true := by
  dsimp only [t88542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128060_ok,t128061_ok,t128062_ok,t128063_ok]
  decide +kernel
def t88541 : CertTree := (.branch false t128056 [(1,t128057),(4,t128058),(7,t128059)])
theorem t88541_ok : checkTreeNode 11 72 10 [1,0,3,4,0,9,5,0,6,2] [] [] t88541 = true := by
  dsimp only [t88541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128056_ok,t128057_ok,t128058_ok,t128059_ok]
  decide +kernel
def t88540 : CertTree := (.branch false t128052 [(1,t128053),(5,t128054),(7,t128055)])
theorem t88540_ok : checkTreeNode 11 72 10 [1,0,3,4,9,0,5,0,6,2] [] [] t88540 = true := by
  dsimp only [t88540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128052_ok,t128053_ok,t128054_ok,t128055_ok]
  decide +kernel
def t88539 : CertTree := (.dual 10000 [(3333,p 0x990838f2c52902946),(3334,p 0x318c)] [])
theorem t88539_ok : checkTreeNode 11 72 10 [1,9,3,4,0,0,5,0,6,2] [] [] t88539 = true := by
  decide +kernel
def t88538 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t88538_ok : checkTreeNode 11 72 10 [1,0,3,4,0,0,5,0,6,2] [9] [] t88538 = true := by
  decide +kernel
def t88537 : CertTree := (.conflictDup 5 7 7 9)
theorem t88537_ok : checkTreeNode 11 72 10 [1,0,3,4,0,9,5,6,8,2] [] [] t88537 = true := by
  decide +kernel
def t88536 : CertTree := (.conflictDup 2 5 7 10)
theorem t88536_ok : checkTreeNode 11 72 10 [1,0,3,4,9,0,5,6,8,2] [] [] t88536 = true := by
  decide +kernel
def t88535 : CertTree := (.conflictDup 0 2 8 10)
theorem t88535_ok : checkTreeNode 11 72 10 [1,9,3,4,0,0,5,6,8,2] [] [] t88535 = true := by
  decide +kernel
def t88534 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t88534_ok : checkTreeNode 11 72 10 [1,0,3,4,0,0,5,6,8,2] [9] [] t88534 = true := by
  decide +kernel
def t88533 : CertTree := (.conflictDup 6 8 8 10)
theorem t88533_ok : checkTreeNode 11 72 10 [1,0,3,4,0,8,5,6,9,2] [] [] t88533 = true := by
  decide +kernel
def t88532 : CertTree := (.conflictDup 3 5 5 7)
theorem t88532_ok : checkTreeNode 11 72 10 [1,0,3,4,9,8,5,6,0,2] [] [] t88532 = true := by
  decide +kernel
def t88531 : CertTree := (.conflictDup 0 3 5 7)
theorem t88531_ok : checkTreeNode 11 72 10 [1,9,3,4,0,8,5,6,0,2] [] [] t88531 = true := by
  decide +kernel
def t88530 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88530_ok : checkTreeNode 11 72 10 [1,0,3,4,0,8,5,6,0,2] [9] [] t88530 = true := by
  decide +kernel
def t88529 : CertTree := (.conflictDup 6 8 8 10)
theorem t88529_ok : checkTreeNode 11 72 10 [1,0,3,4,8,0,5,6,9,2] [] [] t88529 = true := by
  decide +kernel
def t88528 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t88528_ok : checkTreeNode 11 72 10 [1,0,3,4,8,9,5,6,0,2] [] [] t88528 = true := by
  decide +kernel
def t88527 : CertTree := (.conflictDup 1 3 3 5)
theorem t88527_ok : checkTreeNode 11 72 10 [1,9,3,4,8,0,5,6,0,2] [] [] t88527 = true := by
  decide +kernel
def t88526 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t88526_ok : checkTreeNode 11 72 10 [1,0,3,4,8,0,5,6,0,2] [9] [] t88526 = true := by
  decide +kernel
def t88525 : CertTree := (.advance 8 10 t128051)
theorem t88525_ok : checkTreeNode 11 72 10 [1,0,3,4,0,6,5,9,8,2] [] [] t88525 = true := by
  dsimp only [t88525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128051_ok]
  decide +kernel
def t88524 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t88524_ok : checkTreeNode 11 72 10 [1,0,3,4,9,6,5,0,8,2] [] [] t88524 = true := by
  decide +kernel
def t88523 : CertTree := (.conflictDup 0 2 8 10)
theorem t88523_ok : checkTreeNode 11 72 10 [1,9,3,4,0,6,5,0,8,2] [] [] t88523 = true := by
  decide +kernel
def t88522 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t88522_ok : checkTreeNode 11 72 10 [1,0,3,4,0,6,5,0,8,2] [9] [] t88522 = true := by
  decide +kernel
def t88521 : CertTree := (.conflictDup 5 7 8 10)
theorem t88521_ok : checkTreeNode 11 72 10 [1,0,3,4,0,6,5,8,9,2] [] [] t88521 = true := by
  decide +kernel
def t88520 : CertTree := (.conflictDup 3 5 6 8)
theorem t88520_ok : checkTreeNode 11 72 10 [1,0,3,4,9,6,5,8,0,2] [] [] t88520 = true := by
  decide +kernel
def t88519 : CertTree := (.conflictDup 0 3 6 8)
theorem t88519_ok : checkTreeNode 11 72 10 [1,9,3,4,0,6,5,8,0,2] [] [] t88519 = true := by
  decide +kernel
def t88518 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88518_ok : checkTreeNode 11 72 10 [1,0,3,4,0,6,5,8,0,2] [9] [] t88518 = true := by
  decide +kernel
def t88517 : CertTree := (.branch false t128047 [(1,t128048),(4,t128049),(6,t128050)])
theorem t88517_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,0,9,6,2] [] [] t88517 = true := by
  dsimp only [t88517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128047_ok,t128048_ok,t128049_ok,t128050_ok]
  decide +kernel
def t88516 : CertTree := (.branch false t128043 [(1,t128044),(4,t128045),(7,t128046)])
theorem t88516_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,9,0,6,2] [] [] t88516 = true := by
  dsimp only [t88516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128043_ok,t128044_ok,t128045_ok,t128046_ok]
  decide +kernel
def t88515 : CertTree := (.branch false t128039 [(1,t128040),(6,t128041),(7,t128042)])
theorem t88515_ok : checkTreeNode 11 72 10 [1,0,3,4,9,5,0,0,6,2] [] [] t88515 = true := by
  dsimp only [t88515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128039_ok,t128040_ok,t128041_ok,t128042_ok]
  decide +kernel
def t88514 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2948),(1,p 0x113c7398294a)] [])
theorem t88514_ok : checkTreeNode 11 72 10 [1,9,3,4,0,5,0,0,6,2] [] [] t88514 = true := by
  decide +kernel
def t88513 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t88513_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,0,0,6,2] [9] [] t88513 = true := by
  decide +kernel
def t88512 : CertTree := (.conflictDup 5 7 7 9)
theorem t88512_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,9,6,8,2] [] [] t88512 = true := by
  decide +kernel
def t88511 : CertTree := (.conflictDup 2 5 7 10)
theorem t88511_ok : checkTreeNode 11 72 10 [1,0,3,4,9,5,0,6,8,2] [] [] t88511 = true := by
  decide +kernel
def t88510 : CertTree := (.conflictDup 0 2 8 10)
theorem t88510_ok : checkTreeNode 11 72 10 [1,9,3,4,0,5,0,6,8,2] [] [] t88510 = true := by
  decide +kernel
def t88509 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t88509_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,0,6,8,2] [9] [] t88509 = true := by
  decide +kernel
def t88508 : CertTree := (.branch false t128036 [(1,t128037),(4,t128038)])
theorem t88508_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,8,6,9,2] [] [] t88508 = true := by
  dsimp only [t88508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128036_ok,t128037_ok,t128038_ok]
  decide +kernel
def t88507 : CertTree := (.conflictDup 4 6 6 8)
theorem t88507_ok : checkTreeNode 11 72 10 [1,0,3,4,9,5,8,6,0,2] [] [] t88507 = true := by
  decide +kernel
def t88506 : CertTree := (.conflictDup 0 3 5 7)
theorem t88506_ok : checkTreeNode 11 72 10 [1,9,3,4,0,5,8,6,0,2] [] [] t88506 = true := by
  decide +kernel
def t88505 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88505_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,8,6,0,2] [9] [] t88505 = true := by
  decide +kernel
def t88504 : CertTree := (.conflictDup 3 6 7 10)
theorem t88504_ok : checkTreeNode 11 72 10 [1,0,3,4,8,5,0,6,9,2] [] [] t88504 = true := by
  decide +kernel
def t88503 : CertTree := (.conflictDup 2 5 6 8)
theorem t88503_ok : checkTreeNode 11 72 10 [1,0,3,4,8,5,9,6,0,2] [] [] t88503 = true := by
  decide +kernel
def t88502 : CertTree := (.conflictDup 0 3 4 6)
theorem t88502_ok : checkTreeNode 11 72 10 [1,9,3,4,8,5,0,6,0,2] [] [] t88502 = true := by
  decide +kernel
def t88501 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t88501_ok : checkTreeNode 11 72 10 [1,0,3,4,8,5,0,6,0,2] [9] [] t88501 = true := by
  decide +kernel
def t88500 : CertTree := (.advance 8 10 t128035)
theorem t88500_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,6,9,8,2] [] [] t88500 = true := by
  dsimp only [t88500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128035_ok]
  decide +kernel
def t88499 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t88499_ok : checkTreeNode 11 72 10 [1,0,3,4,9,5,6,0,8,2] [] [] t88499 = true := by
  decide +kernel
def t88498 : CertTree := (.conflictDup 0 2 8 10)
theorem t88498_ok : checkTreeNode 11 72 10 [1,9,3,4,0,5,6,0,8,2] [] [] t88498 = true := by
  decide +kernel
def t88497 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t88497_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,6,0,8,2] [9] [] t88497 = true := by
  decide +kernel
def t88496 : CertTree := (.conflictDup 5 7 8 10)
theorem t88496_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,6,8,9,2] [] [] t88496 = true := by
  decide +kernel
def t88495 : CertTree := (.conflictDup 4 6 6 8)
theorem t88495_ok : checkTreeNode 11 72 10 [1,0,3,4,9,5,6,8,0,2] [] [] t88495 = true := by
  decide +kernel
def t88494 : CertTree := (.dual 8 [(1,p 0x2a52503452902946),(1,p 0xa4a4314a),(2,p 0x94a4294a)] [])
theorem t88494_ok : checkTreeNode 11 72 10 [1,9,3,4,0,5,6,8,0,2] [] [] t88494 = true := by
  decide +kernel
def t88493 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88493_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,6,8,0,2] [9] [] t88493 = true := by
  decide +kernel
def t88492 : CertTree := (.branch false t128030 [(1,t128031),(5,t128032),(6,t128033),(7,t128034)])
theorem t88492_ok : checkTreeNode 11 72 10 [1,0,3,4,5,0,0,0,6,2] [] [] t88492 = true := by
  dsimp only [t88492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128030_ok,t128031_ok,t128032_ok,t128033_ok,t128034_ok]
  decide +kernel
def t88491 : CertTree := (.advance 8 10 t128029)
theorem t88491_ok : checkTreeNode 11 72 10 [1,0,3,4,5,0,0,6,8,2] [] [] t88491 = true := by
  dsimp only [t88491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128029_ok]
  decide +kernel
def t53067 : CertTree := (.branch false t88571 [(1,t88572),(4,t88573),(5,t88574),(6,t88575)])
theorem t53067_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,0,5,6,2] [] [] t53067 = true := by
  dsimp only [t53067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88571_ok,t88572_ok,t88573_ok,t88574_ok,t88575_ok]
  decide +kernel
def t53066 : CertTree := (.branch false t88567 [(1,t88568),(4,t88569),(5,t88570)])
theorem t53066_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,6,5,8,2] [] [] t53066 = true := by
  dsimp only [t53066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88567_ok,t88568_ok,t88569_ok,t88570_ok]
  decide +kernel
def t53065 : CertTree := (.branch false t88563 [(1,t88564),(4,t88565),(8,t88566)])
theorem t53065_ok : checkTreeNode 11 72 9 [1,0,3,4,0,8,6,5,0,2] [] [] t53065 = true := by
  dsimp only [t53065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88563_ok,t88564_ok,t88565_ok,t88566_ok]
  decide +kernel
def t53064 : CertTree := (.branch false t88559 [(1,t88560),(5,t88561),(8,t88562)])
theorem t53064_ok : checkTreeNode 11 72 9 [1,0,3,4,8,0,6,5,0,2] [] [] t53064 = true := by
  dsimp only [t53064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88559_ok,t88560_ok,t88561_ok,t88562_ok]
  decide +kernel
def t53063 : CertTree := (.conflictDup 1 3 6 8)
theorem t53063_ok : checkTreeNode 11 72 9 [1,8,3,4,0,0,6,5,0,2] [] [] t53063 = true := by
  decide +kernel
def t53062 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t53062_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,6,5,0,2] [8] [] t53062 = true := by
  decide +kernel
def t53061 : CertTree := (.branch false t88555 [(1,t88556),(4,t88557),(6,t88558)])
theorem t53061_ok : checkTreeNode 11 72 9 [1,0,3,4,0,6,0,5,8,2] [] [] t53061 = true := by
  dsimp only [t53061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88555_ok,t88556_ok,t88557_ok,t88558_ok]
  decide +kernel
def t53060 : CertTree := (.branch false t88551 [(1,t88552),(4,t88553),(8,t88554)])
theorem t53060_ok : checkTreeNode 11 72 9 [1,0,3,4,0,6,8,5,0,2] [] [] t53060 = true := by
  dsimp only [t53060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88551_ok,t88552_ok,t88553_ok,t88554_ok]
  decide +kernel
def t53059 : CertTree := (.branch false t88547 [(1,t88548),(6,t88549),(8,t88550)])
theorem t53059_ok : checkTreeNode 11 72 9 [1,0,3,4,8,6,0,5,0,2] [] [] t53059 = true := by
  dsimp only [t53059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88547_ok,t88548_ok,t88549_ok,t88550_ok]
  decide +kernel
def t53058 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t53058_ok : checkTreeNode 11 72 9 [1,8,3,4,0,6,0,5,0,2] [] [] t53058 = true := by
  decide +kernel
def t53057 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t53057_ok : checkTreeNode 11 72 9 [1,0,3,4,0,6,0,5,0,2] [8] [] t53057 = true := by
  decide +kernel
def t53056 : CertTree := (.conflictDup 3 5 8 10)
theorem t53056_ok : checkTreeNode 11 72 9 [1,0,3,4,6,0,0,5,8,2] [] [] t53056 = true := by
  decide +kernel
def t53055 : CertTree := (.conflictDup 2 5 6 8)
theorem t53055_ok : checkTreeNode 11 72 9 [1,0,3,4,6,0,8,5,0,2] [] [] t53055 = true := by
  decide +kernel
def t53054 : CertTree := (.branch false t88543 [(1,t88544),(6,t88545),(8,t88546)])
theorem t53054_ok : checkTreeNode 11 72 9 [1,0,3,4,6,8,0,5,0,2] [] [] t53054 = true := by
  dsimp only [t53054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88543_ok,t88544_ok,t88545_ok,t88546_ok]
  decide +kernel
def t53053 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t53053_ok : checkTreeNode 11 72 9 [1,8,3,4,6,0,0,5,0,2] [] [] t53053 = true := by
  decide +kernel
def t53052 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t53052_ok : checkTreeNode 11 72 9 [1,0,3,4,6,0,0,5,0,2] [8] [] t53052 = true := by
  decide +kernel
def t53051 : CertTree := (.branch false t88538 [(1,t88539),(4,t88540),(5,t88541),(7,t88542)])
theorem t53051_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,5,0,6,2] [] [] t53051 = true := by
  dsimp only [t53051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88538_ok,t88539_ok,t88540_ok,t88541_ok,t88542_ok]
  decide +kernel
def t53050 : CertTree := (.branch false t88534 [(1,t88535),(4,t88536),(5,t88537)])
theorem t53050_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,5,6,8,2] [] [] t53050 = true := by
  dsimp only [t53050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88534_ok,t88535_ok,t88536_ok,t88537_ok]
  decide +kernel
def t53049 : CertTree := (.branch false t88530 [(1,t88531),(4,t88532),(8,t88533)])
theorem t53049_ok : checkTreeNode 11 72 9 [1,0,3,4,0,8,5,6,0,2] [] [] t53049 = true := by
  dsimp only [t53049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88530_ok,t88531_ok,t88532_ok,t88533_ok]
  decide +kernel
def t53048 : CertTree := (.branch false t88526 [(1,t88527),(5,t88528),(8,t88529)])
theorem t53048_ok : checkTreeNode 11 72 9 [1,0,3,4,8,0,5,6,0,2] [] [] t53048 = true := by
  dsimp only [t53048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88526_ok,t88527_ok,t88528_ok,t88529_ok]
  decide +kernel
def t53047 : CertTree := (.conflictDup 1 3 6 8)
theorem t53047_ok : checkTreeNode 11 72 9 [1,8,3,4,0,0,5,6,0,2] [] [] t53047 = true := by
  decide +kernel
def t53046 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t53046_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,5,6,0,2] [8] [] t53046 = true := by
  decide +kernel
def t53045 : CertTree := (.branch false t88522 [(1,t88523),(4,t88524),(7,t88525)])
theorem t53045_ok : checkTreeNode 11 72 9 [1,0,3,4,0,6,5,0,8,2] [] [] t53045 = true := by
  dsimp only [t53045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88522_ok,t88523_ok,t88524_ok,t88525_ok]
  decide +kernel
def t53044 : CertTree := (.branch false t88518 [(1,t88519),(4,t88520),(8,t88521)])
theorem t53044_ok : checkTreeNode 11 72 9 [1,0,3,4,0,6,5,8,0,2] [] [] t53044 = true := by
  dsimp only [t53044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88518_ok,t88519_ok,t88520_ok,t88521_ok]
  decide +kernel
def t53043 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t53043_ok : checkTreeNode 11 72 9 [1,0,3,4,8,6,5,0,0,2] [] [] t53043 = true := by
  decide +kernel
def t53042 : CertTree := (.conflictDup 1 3 5 7)
theorem t53042_ok : checkTreeNode 11 72 9 [1,8,3,4,0,6,5,0,0,2] [] [] t53042 = true := by
  decide +kernel
def t53041 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53041_ok : checkTreeNode 11 72 9 [1,0,3,4,0,6,5,0,0,2] [8] [] t53041 = true := by
  decide +kernel
def t53040 : CertTree := (.conflictDup 3 5 8 10)
theorem t53040_ok : checkTreeNode 11 72 9 [1,0,3,4,6,0,5,0,8,2] [] [] t53040 = true := by
  decide +kernel
def t53039 : CertTree := (.conflictDup 2 5 6 8)
theorem t53039_ok : checkTreeNode 11 72 9 [1,0,3,4,6,0,5,8,0,2] [] [] t53039 = true := by
  decide +kernel
def t53038 : CertTree := (.conflictDup 2 5 5 7)
theorem t53038_ok : checkTreeNode 11 72 9 [1,0,3,4,6,8,5,0,0,2] [] [] t53038 = true := by
  decide +kernel
def t53037 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t53037_ok : checkTreeNode 11 72 9 [1,8,3,4,6,0,5,0,0,2] [] [] t53037 = true := by
  decide +kernel
def t53036 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t53036_ok : checkTreeNode 11 72 9 [1,0,3,4,6,0,5,0,0,2] [8] [] t53036 = true := by
  decide +kernel
def t53035 : CertTree := (.branch false t88513 [(1,t88514),(4,t88515),(6,t88516),(7,t88517)])
theorem t53035_ok : checkTreeNode 11 72 9 [1,0,3,4,0,5,0,0,6,2] [] [] t53035 = true := by
  dsimp only [t53035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88513_ok,t88514_ok,t88515_ok,t88516_ok,t88517_ok]
  decide +kernel
def t53034 : CertTree := (.branch false t88509 [(1,t88510),(4,t88511),(6,t88512)])
theorem t53034_ok : checkTreeNode 11 72 9 [1,0,3,4,0,5,0,6,8,2] [] [] t53034 = true := by
  dsimp only [t53034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88509_ok,t88510_ok,t88511_ok,t88512_ok]
  decide +kernel
def t53033 : CertTree := (.branch false t88505 [(1,t88506),(4,t88507),(8,t88508)])
theorem t53033_ok : checkTreeNode 11 72 9 [1,0,3,4,0,5,8,6,0,2] [] [] t53033 = true := by
  dsimp only [t53033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88505_ok,t88506_ok,t88507_ok,t88508_ok]
  decide +kernel
def t53032 : CertTree := (.branch false t88501 [(1,t88502),(6,t88503),(8,t88504)])
theorem t53032_ok : checkTreeNode 11 72 9 [1,0,3,4,8,5,0,6,0,2] [] [] t53032 = true := by
  dsimp only [t53032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88501_ok,t88502_ok,t88503_ok,t88504_ok]
  decide +kernel
def t53031 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t53031_ok : checkTreeNode 11 72 9 [1,8,3,4,0,5,0,6,0,2] [] [] t53031 = true := by
  decide +kernel
def t53030 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t53030_ok : checkTreeNode 11 72 9 [1,0,3,4,0,5,0,6,0,2] [8] [] t53030 = true := by
  decide +kernel
def t53029 : CertTree := (.branch false t88497 [(1,t88498),(4,t88499),(7,t88500)])
theorem t53029_ok : checkTreeNode 11 72 9 [1,0,3,4,0,5,6,0,8,2] [] [] t53029 = true := by
  dsimp only [t53029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88497_ok,t88498_ok,t88499_ok,t88500_ok]
  decide +kernel
def t53028 : CertTree := (.branch false t88493 [(1,t88494),(4,t88495),(8,t88496)])
theorem t53028_ok : checkTreeNode 11 72 9 [1,0,3,4,0,5,6,8,0,2] [] [] t53028 = true := by
  dsimp only [t53028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88493_ok,t88494_ok,t88495_ok,t88496_ok]
  decide +kernel
def t53027 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t53027_ok : checkTreeNode 11 72 9 [1,0,3,4,8,5,6,0,0,2] [] [] t53027 = true := by
  decide +kernel
def t53026 : CertTree := (.conflictDup 1 3 5 7)
theorem t53026_ok : checkTreeNode 11 72 9 [1,8,3,4,0,5,6,0,0,2] [] [] t53026 = true := by
  decide +kernel
def t53025 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53025_ok : checkTreeNode 11 72 9 [1,0,3,4,0,5,6,0,0,2] [8] [] t53025 = true := by
  decide +kernel
def t53024 : CertTree := (.advance 3 5 t88492)
theorem t53024_ok : checkTreeNode 11 72 9 [1,0,3,4,5,0,0,0,6,2] [] [] t53024 = true := by
  dsimp only [t53024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88492_ok]
  decide +kernel
def t53023 : CertTree := (.advance 3 5 t88491)
theorem t53023_ok : checkTreeNode 11 72 9 [1,0,3,4,5,0,0,6,8,2] [] [] t53023 = true := by
  dsimp only [t53023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88491_ok]
  decide +kernel
def t53022 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882),(2,p 0x4a52)] [])
theorem t53022_ok : checkTreeNode 11 72 9 [1,0,3,4,5,0,8,6,0,2] [] [] t53022 = true := by
  decide +kernel
def t53021 : CertTree := (.dual 10000 [(833,p 0x54a4a0a90730839439c81ce3162882),(556,p 0xa9494111ce6122082),(2778,p 0x4a52)] [])
theorem t53021_ok : checkTreeNode 11 72 9 [1,0,3,4,5,8,0,6,0,2] [] [] t53021 = true := by
  decide +kernel
def t53020 : CertTree := (.conflictDup 0 2 3 5)
theorem t53020_ok : checkTreeNode 11 72 9 [1,8,3,4,5,0,0,6,0,2] [] [] t53020 = true := by
  decide +kernel
def t53019 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t53019_ok : checkTreeNode 11 72 9 [1,0,3,4,5,0,0,6,0,2] [8] [] t53019 = true := by
  decide +kernel
def t27082 : CertTree := (.advance 8 10 t53067)
theorem t27082_ok : checkTreeNode 11 72 8 [1,0,3,4,0,0,0,5,6,2] [] [] t27082 = true := by
  dsimp only [t27082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53067_ok]
  decide +kernel
def t27081 : CertTree := (.branch false t53062 [(1,t53063),(4,t53064),(5,t53065),(8,t53066)])
theorem t27081_ok : checkTreeNode 11 72 8 [1,0,3,4,0,0,6,5,0,2] [] [] t27081 = true := by
  dsimp only [t27081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53062_ok,t53063_ok,t53064_ok,t53065_ok,t53066_ok]
  decide +kernel
def t27080 : CertTree := (.branch false t53057 [(1,t53058),(4,t53059),(6,t53060),(8,t53061)])
theorem t27080_ok : checkTreeNode 11 72 8 [1,0,3,4,0,6,0,5,0,2] [] [] t27080 = true := by
  dsimp only [t27080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53057_ok,t53058_ok,t53059_ok,t53060_ok,t53061_ok]
  decide +kernel
def t27079 : CertTree := (.branch false t53052 [(1,t53053),(5,t53054),(6,t53055),(8,t53056)])
theorem t27079_ok : checkTreeNode 11 72 8 [1,0,3,4,6,0,0,5,0,2] [] [] t27079 = true := by
  dsimp only [t27079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53052_ok,t53053_ok,t53054_ok,t53055_ok,t53056_ok]
  decide +kernel
def t27078 : CertTree := (.advance 8 10 t53051)
theorem t27078_ok : checkTreeNode 11 72 8 [1,0,3,4,0,0,5,0,6,2] [] [] t27078 = true := by
  dsimp only [t27078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53051_ok]
  decide +kernel
def t27077 : CertTree := (.branch false t53046 [(1,t53047),(4,t53048),(5,t53049),(8,t53050)])
theorem t27077_ok : checkTreeNode 11 72 8 [1,0,3,4,0,0,5,6,0,2] [] [] t27077 = true := by
  dsimp only [t27077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53046_ok,t53047_ok,t53048_ok,t53049_ok,t53050_ok]
  decide +kernel
def t27076 : CertTree := (.branch false t53041 [(1,t53042),(4,t53043),(7,t53044),(8,t53045)])
theorem t27076_ok : checkTreeNode 11 72 8 [1,0,3,4,0,6,5,0,0,2] [] [] t27076 = true := by
  dsimp only [t27076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53041_ok,t53042_ok,t53043_ok,t53044_ok,t53045_ok]
  decide +kernel
def t27075 : CertTree := (.branch false t53036 [(1,t53037),(5,t53038),(7,t53039),(8,t53040)])
theorem t27075_ok : checkTreeNode 11 72 8 [1,0,3,4,6,0,5,0,0,2] [] [] t27075 = true := by
  dsimp only [t27075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53036_ok,t53037_ok,t53038_ok,t53039_ok,t53040_ok]
  decide +kernel
def t27074 : CertTree := (.advance 8 10 t53035)
theorem t27074_ok : checkTreeNode 11 72 8 [1,0,3,4,0,5,0,0,6,2] [] [] t27074 = true := by
  dsimp only [t27074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53035_ok]
  decide +kernel
def t27073 : CertTree := (.branch false t53030 [(1,t53031),(4,t53032),(6,t53033),(8,t53034)])
theorem t27073_ok : checkTreeNode 11 72 8 [1,0,3,4,0,5,0,6,0,2] [] [] t27073 = true := by
  dsimp only [t27073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53030_ok,t53031_ok,t53032_ok,t53033_ok,t53034_ok]
  decide +kernel
def t27072 : CertTree := (.branch false t53025 [(1,t53026),(4,t53027),(7,t53028),(8,t53029)])
theorem t27072_ok : checkTreeNode 11 72 8 [1,0,3,4,0,5,6,0,0,2] [] [] t27072 = true := by
  dsimp only [t27072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53025_ok,t53026_ok,t53027_ok,t53028_ok,t53029_ok]
  decide +kernel
def t27071 : CertTree := (.advance 8 10 t53024)
theorem t27071_ok : checkTreeNode 11 72 8 [1,0,3,4,5,0,0,0,6,2] [] [] t27071 = true := by
  dsimp only [t27071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53024_ok]
  decide +kernel
def t27070 : CertTree := (.branch false t53019 [(1,t53020),(5,t53021),(6,t53022),(8,t53023)])
theorem t27070_ok : checkTreeNode 11 72 8 [1,0,3,4,5,0,0,6,0,2] [] [] t27070 = true := by
  dsimp only [t27070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53019_ok,t53020_ok,t53021_ok,t53022_ok,t53023_ok]
  decide +kernel
def t11138 : CertTree := (.advance 2 4 t27082)
theorem t11138_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,0,5,6,2] [] [] t11138 = true := by
  dsimp only [t11138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27082_ok]
  decide +kernel
def t11137 : CertTree := (.advance 2 4 t27081)
theorem t11137_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,6,5,0,2] [] [] t11137 = true := by
  dsimp only [t11137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27081_ok]
  decide +kernel
def t11136 : CertTree := (.advance 2 4 t27080)
theorem t11136_ok : checkTreeNode 11 72 7 [1,0,3,4,0,6,0,5,0,2] [] [] t11136 = true := by
  dsimp only [t11136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27080_ok]
  decide +kernel
def t11135 : CertTree := (.advance 2 4 t27079)
theorem t11135_ok : checkTreeNode 11 72 7 [1,0,3,4,6,0,0,5,0,2] [] [] t11135 = true := by
  dsimp only [t11135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27079_ok]
  decide +kernel
def t11134 : CertTree := (.conflictDup 0 2 2 4)
theorem t11134_ok : checkTreeNode 11 72 7 [1,6,3,4,0,0,0,5,0,2] [] [] t11134 = true := by
  decide +kernel
def t11133 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t11133_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,0,5,0,2] [6] [] t11133 = true := by
  decide +kernel
def t11132 : CertTree := (.advance 2 4 t27078)
theorem t11132_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,5,0,6,2] [] [] t11132 = true := by
  dsimp only [t11132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27078_ok]
  decide +kernel
def t11131 : CertTree := (.advance 2 4 t27077)
theorem t11131_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,5,6,0,2] [] [] t11131 = true := by
  dsimp only [t11131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27077_ok]
  decide +kernel
def t11130 : CertTree := (.advance 2 4 t27076)
theorem t11130_ok : checkTreeNode 11 72 7 [1,0,3,4,0,6,5,0,0,2] [] [] t11130 = true := by
  dsimp only [t11130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27076_ok]
  decide +kernel
def t11129 : CertTree := (.advance 2 4 t27075)
theorem t11129_ok : checkTreeNode 11 72 7 [1,0,3,4,6,0,5,0,0,2] [] [] t11129 = true := by
  dsimp only [t11129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27075_ok]
  decide +kernel
def t11128 : CertTree := (.conflictDup 0 2 2 4)
theorem t11128_ok : checkTreeNode 11 72 7 [1,6,3,4,0,0,5,0,0,2] [] [] t11128 = true := by
  decide +kernel
def t11127 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11127_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,5,0,0,2] [6] [] t11127 = true := by
  decide +kernel
def t11126 : CertTree := (.advance 2 4 t27074)
theorem t11126_ok : checkTreeNode 11 72 7 [1,0,3,4,0,5,0,0,6,2] [] [] t11126 = true := by
  dsimp only [t11126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27074_ok]
  decide +kernel
def t11125 : CertTree := (.advance 2 4 t27073)
theorem t11125_ok : checkTreeNode 11 72 7 [1,0,3,4,0,5,0,6,0,2] [] [] t11125 = true := by
  dsimp only [t11125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27073_ok]
  decide +kernel
def t11124 : CertTree := (.advance 2 4 t27072)
theorem t11124_ok : checkTreeNode 11 72 7 [1,0,3,4,0,5,6,0,0,2] [] [] t11124 = true := by
  dsimp only [t11124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27072_ok]
  decide +kernel
def t11123 : CertTree := (.dual 10005 [(556,p 0xaaaa94730839441c81ce31a3082),(1111,p 0x1554f1ce60e1882),(555,p 0xa4a439ce)] [])
theorem t11123_ok : checkTreeNode 11 72 7 [1,0,3,4,6,5,0,0,0,2] [] [] t11123 = true := by
  decide +kernel
def t11122 : CertTree := (.conflictDup 0 2 2 4)
theorem t11122_ok : checkTreeNode 11 72 7 [1,6,3,4,0,5,0,0,0,2] [] [] t11122 = true := by
  decide +kernel
def t11121 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t11121_ok : checkTreeNode 11 72 7 [1,0,3,4,0,5,0,0,0,2] [6] [] t11121 = true := by
  decide +kernel
def t11120 : CertTree := (.advance 2 4 t27071)
theorem t11120_ok : checkTreeNode 11 72 7 [1,0,3,4,5,0,0,0,6,2] [] [] t11120 = true := by
  dsimp only [t11120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27071_ok]
  decide +kernel
def t11119 : CertTree := (.advance 2 4 t27070)
theorem t11119_ok : checkTreeNode 11 72 7 [1,0,3,4,5,0,0,6,0,2] [] [] t11119 = true := by
  dsimp only [t11119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27070_ok]
  decide +kernel
def t11118 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t11118_ok : checkTreeNode 11 72 7 [1,0,3,4,5,0,6,0,0,2] [] [] t11118 = true := by
  decide +kernel
def t11117 : CertTree := (.dual 10005 [(556,p 0xaaaa94730839441c81ce31a3082),(1111,p 0x1554f1ce60e1882),(555,p 0xa4a439ce)] [])
theorem t11117_ok : checkTreeNode 11 72 7 [1,0,3,4,5,6,0,0,0,2] [] [] t11117 = true := by
  decide +kernel
def t11116 : CertTree := (.conflictDup 1 3 3 5)
theorem t11116_ok : checkTreeNode 11 72 7 [1,6,3,4,5,0,0,0,0,2] [] [] t11116 = true := by
  decide +kernel
def t11115 : CertTree := (.dual 30 [(1,p 0x15555548314398818c3162882),(2,p 0xaaaaa2398a18c4122082),(2,p 0x5553cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t11115_ok : checkTreeNode 11 72 7 [1,0,3,4,5,0,0,0,0,2] [6] [] t11115 = true := by
  decide +kernel
def t3545 : CertTree := (.conflictDup 2 4 8 10)
theorem t3545_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,0,0,5,2] [] [] t3545 = true := by
  decide +kernel
def t3544 : CertTree := (.branch false t11133 [(1,t11134),(4,t11135),(5,t11136),(6,t11137),(8,t11138)])
theorem t3544_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,0,5,0,2] [] [] t3544 = true := by
  dsimp only [t3544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11133_ok,t11134_ok,t11135_ok,t11136_ok,t11137_ok,t11138_ok]
  decide +kernel
def t3543 : CertTree := (.branch false t11127 [(1,t11128),(4,t11129),(5,t11130),(7,t11131),(8,t11132)])
theorem t3543_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,5,0,0,2] [] [] t3543 = true := by
  dsimp only [t3543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11127_ok,t11128_ok,t11129_ok,t11130_ok,t11131_ok,t11132_ok]
  decide +kernel
def t3542 : CertTree := (.branch false t11121 [(1,t11122),(4,t11123),(6,t11124),(7,t11125),(8,t11126)])
theorem t3542_ok : checkTreeNode 11 72 6 [1,0,3,4,0,5,0,0,0,2] [] [] t3542 = true := by
  dsimp only [t3542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11121_ok,t11122_ok,t11123_ok,t11124_ok,t11125_ok,t11126_ok]
  decide +kernel
def t3541 : CertTree := (.branch false t11115 [(1,t11116),(5,t11117),(6,t11118),(7,t11119),(8,t11120)])
theorem t3541_ok : checkTreeNode 11 72 6 [1,0,3,4,5,0,0,0,0,2] [] [] t3541 = true := by
  dsimp only [t3541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11115_ok,t11116_ok,t11117_ok,t11118_ok,t11119_ok,t11120_ok]
  decide +kernel
def t3540 : CertTree := (.dual 8 [(1,p 0xaaa89e398a14a40a51852882942),(4,p 0x2689e318c)] [])
theorem t3540_ok : checkTreeNode 11 72 6 [1,5,3,4,0,0,0,0,0,2] [] [] t3540 = true := by
  decide +kernel
def t3539 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t3539_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,0,0,0,2] [5] [] t3539 = true := by
  decide +kernel
def t799 : CertTree := (.dual 9999 [(1304,p 0x5555513c62905922082),(435,p 0x5533cd34629048a1082),(435,p 0x52523cd14a50a1082)] [])
theorem t799_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,0,0,0,2] [4] [] t799 = true := by
  decide +kernel
def t793 : CertTree := (.branch false t3539 [(1,t3540),(4,t3541),(5,t3542),(6,t3543),(7,t3544),(8,t3545)])
theorem t793_ok : checkTreeNode 11 72 5 [1,0,3,4,0,0,0,0,0,2] [] [] t793 = true := by
  dsimp only [t793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3539_ok,t3540_ok,t3541_ok,t3542_ok,t3543_ok,t3544_ok,t3545_ok]
  decide +kernel
end Pure11L72
