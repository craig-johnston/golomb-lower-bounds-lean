import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215734 : CertTree := (.conflictDup 2 6 6 10)
theorem t215734_ok : checkTreeNode 11 72 14 [4,1,13,2,9,6,8,12,7,3] [] [] t215734 = true := by
  decide +kernel
def t215733 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215733_ok : checkTreeNode 11 72 14 [4,1,0,2,9,6,8,12,7,3] [13] [] t215733 = true := by
  decide +kernel
def t199016 : CertTree := (.conflictDup 5 7 7 10)
theorem t199016_ok : checkTreeNode 11 72 13 [4,1,0,2,9,12,6,8,7,3] [] [] t199016 = true := by
  decide +kernel
def t199015 : CertTree := (.conflictDup 1 4 7 9)
theorem t199015_ok : checkTreeNode 11 72 13 [4,1,12,2,9,0,6,8,7,3] [] [] t199015 = true := by
  decide +kernel
def t199014 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199014_ok : checkTreeNode 11 72 13 [4,1,0,2,9,0,6,8,7,3] [12] [] t199014 = true := by
  decide +kernel
def t199013 : CertTree := (.conflictDup 3 6 7 9)
theorem t199013_ok : checkTreeNode 11 72 13 [4,1,0,2,9,8,6,12,7,3] [] [] t199013 = true := by
  decide +kernel
def t199012 : CertTree := (.conflictDup 2 4 5 7)
theorem t199012_ok : checkTreeNode 11 72 13 [4,1,12,2,9,8,6,0,7,3] [] [] t199012 = true := by
  decide +kernel
def t199011 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t199011_ok : checkTreeNode 11 72 13 [4,1,0,2,9,8,6,0,7,3] [12] [] t199011 = true := by
  decide +kernel
def t199010 : CertTree := (.conflictDup 2 4 8 10)
theorem t199010_ok : checkTreeNode 11 72 13 [4,1,12,2,8,9,6,7,11,3] [] [] t199010 = true := by
  decide +kernel
def t199009 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t199009_ok : checkTreeNode 11 72 13 [4,1,0,2,8,9,6,7,11,3] [12] [] t199009 = true := by
  decide +kernel
def t199008 : CertTree := (.conflictDup 3 6 7 10)
theorem t199008_ok : checkTreeNode 11 72 13 [4,1,0,2,7,12,6,10,8,3] [] [] t199008 = true := by
  decide +kernel
def t199007 : CertTree := (.conflictDup 2 5 7 10)
theorem t199007_ok : checkTreeNode 11 72 13 [4,1,12,2,7,0,6,10,8,3] [] [] t199007 = true := by
  decide +kernel
def t199006 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199006_ok : checkTreeNode 11 72 13 [4,1,0,2,7,0,6,10,8,3] [12] [] t199006 = true := by
  decide +kernel
def t199005 : CertTree := (.conflictDup 4 7 7 10)
theorem t199005_ok : checkTreeNode 11 72 13 [4,1,0,2,7,10,6,12,8,3] [] [] t199005 = true := by
  decide +kernel
def t199004 : CertTree := (.conflictDup 0 3 4 6)
theorem t199004_ok : checkTreeNode 11 72 13 [4,1,12,2,7,10,6,0,8,3] [] [] t199004 = true := by
  decide +kernel
def t199003 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t199003_ok : checkTreeNode 11 72 13 [4,1,0,2,7,10,6,0,8,3] [12] [] t199003 = true := by
  decide +kernel
def t199002 : CertTree := (.branch false t215733 [(2,t215734)])
theorem t199002_ok : checkTreeNode 11 72 13 [4,1,0,2,9,6,8,12,7,3] [] [] t199002 = true := by
  dsimp only [t199002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215733_ok,t215734_ok]
  decide +kernel
def t199001 : CertTree := (.conflictDup 2 4 5 7)
theorem t199001_ok : checkTreeNode 11 72 13 [4,1,12,2,9,6,8,0,7,3] [] [] t199001 = true := by
  decide +kernel
def t199000 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199000_ok : checkTreeNode 11 72 13 [4,1,0,2,9,6,8,0,7,3] [12] [] t199000 = true := by
  decide +kernel
def t198999 : CertTree := (.conflictDup 5 7 7 9)
theorem t198999_ok : checkTreeNode 11 72 13 [4,1,0,2,7,6,12,10,8,3] [] [] t198999 = true := by
  decide +kernel
def t198998 : CertTree := (.conflictDup 2 5 7 10)
theorem t198998_ok : checkTreeNode 11 72 13 [4,1,12,2,7,6,0,10,8,3] [] [] t198998 = true := by
  decide +kernel
def t198997 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t198997_ok : checkTreeNode 11 72 13 [4,1,0,2,7,6,0,10,8,3] [12] [] t198997 = true := by
  decide +kernel
def t198996 : CertTree := (.conflictDup 4 7 7 10)
theorem t198996_ok : checkTreeNode 11 72 13 [4,1,0,2,7,6,10,12,8,3] [] [] t198996 = true := by
  decide +kernel
def t198995 : CertTree := (.conflictDup 1 3 4 6)
theorem t198995_ok : checkTreeNode 11 72 13 [4,1,12,2,7,6,10,0,8,3] [] [] t198995 = true := by
  decide +kernel
def t198994 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198994_ok : checkTreeNode 11 72 13 [4,1,0,2,7,6,10,0,8,3] [12] [] t198994 = true := by
  decide +kernel
def t198993 : CertTree := (.conflictDup 2 4 8 10)
theorem t198993_ok : checkTreeNode 11 72 13 [4,1,12,2,7,6,10,8,11,3] [] [] t198993 = true := by
  decide +kernel
def t198992 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198992_ok : checkTreeNode 11 72 13 [4,1,0,2,7,6,10,8,11,3] [12] [] t198992 = true := by
  decide +kernel
def t171614 : CertTree := (.branch false t199014 [(2,t199015),(5,t199016)])
theorem t171614_ok : checkTreeNode 11 72 12 [4,1,0,2,9,0,6,8,7,3] [] [] t171614 = true := by
  dsimp only [t171614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199014_ok,t199015_ok,t199016_ok]
  decide +kernel
def t171613 : CertTree := (.conflictDup 4 6 7 10)
theorem t171613_ok : checkTreeNode 11 72 12 [4,1,0,2,11,8,6,9,7,3] [] [] t171613 = true := by
  decide +kernel
def t171612 : CertTree := (.conflictDup 0 3 7 9)
theorem t171612_ok : checkTreeNode 11 72 12 [4,1,11,2,0,8,6,9,7,3] [] [] t171612 = true := by
  decide +kernel
def t171611 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171611_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,6,9,7,3] [11] [] t171611 = true := by
  decide +kernel
def t171610 : CertTree := (.branch false t199011 [(2,t199012),(7,t199013)])
theorem t171610_ok : checkTreeNode 11 72 12 [4,1,0,2,9,8,6,0,7,3] [] [] t171610 = true := by
  dsimp only [t171610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199011_ok,t199012_ok,t199013_ok]
  decide +kernel
def t171609 : CertTree := (.conflictDup 4 6 7 10)
theorem t171609_ok : checkTreeNode 11 72 12 [4,1,0,2,8,11,6,7,9,3] [] [] t171609 = true := by
  decide +kernel
def t171608 : CertTree := (.conflictDup 1 3 8 10)
theorem t171608_ok : checkTreeNode 11 72 12 [4,1,11,2,8,0,6,7,9,3] [] [] t171608 = true := by
  decide +kernel
def t171607 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171607_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,6,7,9,3] [11] [] t171607 = true := by
  decide +kernel
def t171606 : CertTree := (.branch false t199009 [(2,t199010)])
theorem t171606_ok : checkTreeNode 11 72 12 [4,1,0,2,8,9,6,7,11,3] [] [] t171606 = true := by
  dsimp only [t171606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199009_ok,t199010_ok]
  decide +kernel
def t171605 : CertTree := (.conflictDup 2 4 6 8)
theorem t171605_ok : checkTreeNode 11 72 12 [4,1,11,2,8,9,6,7,0,3] [] [] t171605 = true := by
  decide +kernel
def t171604 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171604_ok : checkTreeNode 11 72 12 [4,1,0,2,8,9,6,7,0,3] [11] [] t171604 = true := by
  decide +kernel
def t171603 : CertTree := (.conflictDup 3 7 7 10)
theorem t171603_ok : checkTreeNode 11 72 12 [4,1,0,2,8,7,6,11,9,3] [] [] t171603 = true := by
  decide +kernel
def t171602 : CertTree := (.conflictDup 1 3 8 10)
theorem t171602_ok : checkTreeNode 11 72 12 [4,1,11,2,8,7,6,0,9,3] [] [] t171602 = true := by
  decide +kernel
def t171601 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171601_ok : checkTreeNode 11 72 12 [4,1,0,2,8,7,6,0,9,3] [11] [] t171601 = true := by
  decide +kernel
def t171600 : CertTree := (.branch false t199006 [(2,t199007),(5,t199008)])
theorem t171600_ok : checkTreeNode 11 72 12 [4,1,0,2,7,0,6,10,8,3] [] [] t171600 = true := by
  dsimp only [t171600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199006_ok,t199007_ok,t199008_ok]
  decide +kernel
def t171599 : CertTree := (.branch false t199003 [(2,t199004),(7,t199005)])
theorem t171599_ok : checkTreeNode 11 72 12 [4,1,0,2,7,10,6,0,8,3] [] [] t171599 = true := by
  dsimp only [t171599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199003_ok,t199004_ok,t199005_ok]
  decide +kernel
def t171598 : CertTree := (.conflictDup 4 6 7 9)
theorem t171598_ok : checkTreeNode 11 72 12 [4,1,0,2,7,11,6,8,10,3] [] [] t171598 = true := by
  decide +kernel
def t171597 : CertTree := (.conflictDup 2 4 8 10)
theorem t171597_ok : checkTreeNode 11 72 12 [4,1,11,2,7,0,6,8,10,3] [] [] t171597 = true := by
  decide +kernel
def t171596 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171596_ok : checkTreeNode 11 72 12 [4,1,0,2,7,0,6,8,10,3] [11] [] t171596 = true := by
  decide +kernel
def t171595 : CertTree := (.conflictDup 6 8 8 10)
theorem t171595_ok : checkTreeNode 11 72 12 [4,1,0,2,7,10,6,8,11,3] [] [] t171595 = true := by
  decide +kernel
def t171594 : CertTree := (.conflictDup 1 4 6 8)
theorem t171594_ok : checkTreeNode 11 72 12 [4,1,11,2,7,10,6,8,0,3] [] [] t171594 = true := by
  decide +kernel
def t171593 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171593_ok : checkTreeNode 11 72 12 [4,1,0,2,7,10,6,8,0,3] [11] [] t171593 = true := by
  decide +kernel
def t171592 : CertTree := (.conflictDup 4 7 7 9)
theorem t171592_ok : checkTreeNode 11 72 12 [4,1,0,2,7,8,6,11,10,3] [] [] t171592 = true := by
  decide +kernel
def t171591 : CertTree := (.conflictDup 2 4 8 10)
theorem t171591_ok : checkTreeNode 11 72 12 [4,1,11,2,7,8,6,0,10,3] [] [] t171591 = true := by
  decide +kernel
def t171590 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171590_ok : checkTreeNode 11 72 12 [4,1,0,2,7,8,6,0,10,3] [11] [] t171590 = true := by
  decide +kernel
def t171589 : CertTree := (.conflictDup 5 7 8 10)
theorem t171589_ok : checkTreeNode 11 72 12 [4,1,0,2,7,8,6,10,11,3] [] [] t171589 = true := by
  decide +kernel
def t171588 : CertTree := (.conflictDup 0 3 6 8)
theorem t171588_ok : checkTreeNode 11 72 12 [4,1,11,2,7,8,6,10,0,3] [] [] t171588 = true := by
  decide +kernel
def t171587 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171587_ok : checkTreeNode 11 72 12 [4,1,0,2,7,8,6,10,0,3] [11] [] t171587 = true := by
  decide +kernel
def t171586 : CertTree := (.conflictDup 3 6 7 10)
theorem t171586_ok : checkTreeNode 11 72 12 [4,1,0,2,11,6,8,9,7,3] [] [] t171586 = true := by
  decide +kernel
def t171585 : CertTree := (.conflictDup 0 3 7 9)
theorem t171585_ok : checkTreeNode 11 72 12 [4,1,11,2,0,6,8,9,7,3] [] [] t171585 = true := by
  decide +kernel
def t171584 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t171584_ok : checkTreeNode 11 72 12 [4,1,0,2,0,6,8,9,7,3] [11] [] t171584 = true := by
  decide +kernel
def t171583 : CertTree := (.branch false t199000 [(2,t199001),(7,t199002)])
theorem t171583_ok : checkTreeNode 11 72 12 [4,1,0,2,9,6,8,0,7,3] [] [] t171583 = true := by
  dsimp only [t171583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199000_ok,t199001_ok,t199002_ok]
  decide +kernel
def t171582 : CertTree := (.conflictDup 3 7 7 10)
theorem t171582_ok : checkTreeNode 11 72 12 [4,1,0,2,8,6,7,11,9,3] [] [] t171582 = true := by
  decide +kernel
def t171581 : CertTree := (.conflictDup 1 3 8 10)
theorem t171581_ok : checkTreeNode 11 72 12 [4,1,11,2,8,6,7,0,9,3] [] [] t171581 = true := by
  decide +kernel
def t171580 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171580_ok : checkTreeNode 11 72 12 [4,1,0,2,8,6,7,0,9,3] [11] [] t171580 = true := by
  decide +kernel
def t171579 : CertTree := (.branch false t198997 [(2,t198998),(6,t198999)])
theorem t171579_ok : checkTreeNode 11 72 12 [4,1,0,2,7,6,0,10,8,3] [] [] t171579 = true := by
  dsimp only [t171579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198997_ok,t198998_ok,t198999_ok]
  decide +kernel
def t171578 : CertTree := (.branch false t198994 [(2,t198995),(7,t198996)])
theorem t171578_ok : checkTreeNode 11 72 12 [4,1,0,2,7,6,10,0,8,3] [] [] t171578 = true := by
  dsimp only [t171578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198994_ok,t198995_ok,t198996_ok]
  decide +kernel
def t171577 : CertTree := (.branch false t198992 [(2,t198993)])
theorem t171577_ok : checkTreeNode 11 72 12 [4,1,0,2,7,6,10,8,11,3] [] [] t171577 = true := by
  dsimp only [t171577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198992_ok,t198993_ok]
  decide +kernel
def t171576 : CertTree := (.conflictDup 0 4 6 8)
theorem t171576_ok : checkTreeNode 11 72 12 [4,1,11,2,7,6,10,8,0,3] [] [] t171576 = true := by
  decide +kernel
def t171575 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171575_ok : checkTreeNode 11 72 12 [4,1,0,2,7,6,10,8,0,3] [11] [] t171575 = true := by
  decide +kernel
def t171574 : CertTree := (.conflictDup 5 7 8 10)
theorem t171574_ok : checkTreeNode 11 72 12 [4,1,0,2,7,6,8,10,11,3] [] [] t171574 = true := by
  decide +kernel
def t171573 : CertTree := (.conflictDup 0 4 6 8)
theorem t171573_ok : checkTreeNode 11 72 12 [4,1,11,2,7,6,8,10,0,3] [] [] t171573 = true := by
  decide +kernel
def t171572 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171572_ok : checkTreeNode 11 72 12 [4,1,0,2,7,6,8,10,0,3] [11] [] t171572 = true := by
  decide +kernel
def t136170 : CertTree := (.advance 3 5 t171614)
theorem t136170_ok : checkTreeNode 11 72 11 [4,1,0,2,9,0,6,8,7,3] [] [] t136170 = true := by
  dsimp only [t136170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171614_ok]
  decide +kernel
def t136169 : CertTree := (.branch false t171611 [(2,t171612),(4,t171613)])
theorem t136169_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,6,9,7,3] [] [] t136169 = true := by
  dsimp only [t136169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171611_ok,t171612_ok,t171613_ok]
  decide +kernel
def t136168 : CertTree := (.advance 3 5 t171610)
theorem t136168_ok : checkTreeNode 11 72 11 [4,1,0,2,9,8,6,0,7,3] [] [] t136168 = true := by
  dsimp only [t136168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171610_ok]
  decide +kernel
def t136167 : CertTree := (.conflictDup 3 5 8 10)
theorem t136167_ok : checkTreeNode 11 72 11 [4,1,0,2,10,8,6,7,9,3] [] [] t136167 = true := by
  decide +kernel
def t136166 : CertTree := (.conflictDup 2 4 8 10)
theorem t136166_ok : checkTreeNode 11 72 11 [4,1,10,2,0,8,6,7,9,3] [] [] t136166 = true := by
  decide +kernel
def t136165 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136165_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,6,7,9,3] [10] [] t136165 = true := by
  decide +kernel
def t136164 : CertTree := (.conflictDup 6 8 8 10)
theorem t136164_ok : checkTreeNode 11 72 11 [4,1,0,2,9,8,6,7,10,3] [] [] t136164 = true := by
  decide +kernel
def t136163 : CertTree := (.conflictDup 1 4 6 8)
theorem t136163_ok : checkTreeNode 11 72 11 [4,1,10,2,9,8,6,7,0,3] [] [] t136163 = true := by
  decide +kernel
def t136162 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t136162_ok : checkTreeNode 11 72 11 [4,1,0,2,9,8,6,7,0,3] [10] [] t136162 = true := by
  decide +kernel
def t136161 : CertTree := (.branch false t171607 [(2,t171608),(5,t171609)])
theorem t136161_ok : checkTreeNode 11 72 11 [4,1,0,2,8,0,6,7,9,3] [] [] t136161 = true := by
  dsimp only [t136161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171607_ok,t171608_ok,t171609_ok]
  decide +kernel
def t136160 : CertTree := (.branch false t171604 [(2,t171605),(8,t171606)])
theorem t136160_ok : checkTreeNode 11 72 11 [4,1,0,2,8,9,6,7,0,3] [] [] t136160 = true := by
  dsimp only [t136160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171604_ok,t171605_ok,t171606_ok]
  decide +kernel
def t136159 : CertTree := (.conflictDup 4 6 7 9)
theorem t136159_ok : checkTreeNode 11 72 11 [4,1,0,2,10,7,6,9,8,3] [] [] t136159 = true := by
  decide +kernel
def t136158 : CertTree := (.conflictDup 1 3 8 10)
theorem t136158_ok : checkTreeNode 11 72 11 [4,1,10,2,0,7,6,9,8,3] [] [] t136158 = true := by
  decide +kernel
def t136157 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136157_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,6,9,8,3] [10] [] t136157 = true := by
  decide +kernel
def t136156 : CertTree := (.conflictDup 3 5 8 10)
theorem t136156_ok : checkTreeNode 11 72 11 [4,1,0,2,10,7,6,8,9,3] [] [] t136156 = true := by
  decide +kernel
def t136155 : CertTree := (.conflictDup 2 4 8 10)
theorem t136155_ok : checkTreeNode 11 72 11 [4,1,10,2,0,7,6,8,9,3] [] [] t136155 = true := by
  decide +kernel
def t136154 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136154_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,6,8,9,3] [10] [] t136154 = true := by
  decide +kernel
def t136153 : CertTree := (.conflictDup 5 7 8 10)
theorem t136153_ok : checkTreeNode 11 72 11 [4,1,0,2,9,7,6,8,10,3] [] [] t136153 = true := by
  decide +kernel
def t136152 : CertTree := (.conflictDup 2 5 5 8)
theorem t136152_ok : checkTreeNode 11 72 11 [4,1,10,2,9,7,6,8,0,3] [] [] t136152 = true := by
  decide +kernel
def t136151 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t136151_ok : checkTreeNode 11 72 11 [4,1,0,2,9,7,6,8,0,3] [10] [] t136151 = true := by
  decide +kernel
def t136150 : CertTree := (.branch false t171601 [(2,t171602),(7,t171603)])
theorem t136150_ok : checkTreeNode 11 72 11 [4,1,0,2,8,7,6,0,9,3] [] [] t136150 = true := by
  dsimp only [t136150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171601_ok,t171602_ok,t171603_ok]
  decide +kernel
def t136149 : CertTree := (.advance 8 10 t171600)
theorem t136149_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,6,10,8,3] [] [] t136149 = true := by
  dsimp only [t136149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171600_ok]
  decide +kernel
def t136148 : CertTree := (.advance 8 10 t171599)
theorem t136148_ok : checkTreeNode 11 72 11 [4,1,0,2,7,10,6,0,8,3] [] [] t136148 = true := by
  dsimp only [t136148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171599_ok]
  decide +kernel
def t136147 : CertTree := (.conflictDup 1 3 8 10)
theorem t136147_ok : checkTreeNode 11 72 11 [4,1,10,2,7,0,6,0,8,3] [] [] t136147 = true := by
  decide +kernel
def t136146 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t136146_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,6,0,8,3] [10] [] t136146 = true := by
  decide +kernel
def t136145 : CertTree := (.branch false t171596 [(2,t171597),(5,t171598)])
theorem t136145_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,6,8,10,3] [] [] t136145 = true := by
  dsimp only [t136145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171596_ok,t171597_ok,t171598_ok]
  decide +kernel
def t136144 : CertTree := (.branch false t171593 [(2,t171594),(8,t171595)])
theorem t136144_ok : checkTreeNode 11 72 11 [4,1,0,2,7,10,6,8,0,3] [] [] t136144 = true := by
  dsimp only [t136144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171593_ok,t171594_ok,t171595_ok]
  decide +kernel
def t136143 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136143_ok : checkTreeNode 11 72 11 [4,1,10,2,7,0,6,8,0,3] [] [] t136143 = true := by
  decide +kernel
def t136142 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136142_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,6,8,0,3] [10] [] t136142 = true := by
  decide +kernel
def t136141 : CertTree := (.branch false t171590 [(2,t171591),(7,t171592)])
theorem t136141_ok : checkTreeNode 11 72 11 [4,1,0,2,7,8,6,0,10,3] [] [] t136141 = true := by
  dsimp only [t136141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171590_ok,t171591_ok,t171592_ok]
  decide +kernel
def t136140 : CertTree := (.branch false t171587 [(2,t171588),(8,t171589)])
theorem t136140_ok : checkTreeNode 11 72 11 [4,1,0,2,7,8,6,10,0,3] [] [] t136140 = true := by
  dsimp only [t136140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171587_ok,t171588_ok,t171589_ok]
  decide +kernel
def t136139 : CertTree := (.conflictDup 0 3 4 6)
theorem t136139_ok : checkTreeNode 11 72 11 [4,1,10,2,7,8,6,0,0,3] [] [] t136139 = true := by
  decide +kernel
def t136138 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t136138_ok : checkTreeNode 11 72 11 [4,1,0,2,7,8,6,0,0,3] [10] [] t136138 = true := by
  decide +kernel
def t136137 : CertTree := (.branch false t171584 [(2,t171585),(4,t171586)])
theorem t136137_ok : checkTreeNode 11 72 11 [4,1,0,2,0,6,8,9,7,3] [] [] t136137 = true := by
  dsimp only [t136137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171584_ok,t171585_ok,t171586_ok]
  decide +kernel
def t136136 : CertTree := (.advance 3 5 t171583)
theorem t136136_ok : checkTreeNode 11 72 11 [4,1,0,2,9,6,8,0,7,3] [] [] t136136 = true := by
  dsimp only [t136136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171583_ok]
  decide +kernel
def t136135 : CertTree := (.conflictDup 3 5 8 10)
theorem t136135_ok : checkTreeNode 11 72 11 [4,1,0,2,10,6,8,7,9,3] [] [] t136135 = true := by
  decide +kernel
def t136134 : CertTree := (.conflictDup 2 4 8 10)
theorem t136134_ok : checkTreeNode 11 72 11 [4,1,10,2,0,6,8,7,9,3] [] [] t136134 = true := by
  decide +kernel
def t136133 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136133_ok : checkTreeNode 11 72 11 [4,1,0,2,0,6,8,7,9,3] [10] [] t136133 = true := by
  decide +kernel
def t136132 : CertTree := (.conflictDup 4 6 6 8)
theorem t136132_ok : checkTreeNode 11 72 11 [4,1,0,2,10,6,7,9,8,3] [] [] t136132 = true := by
  decide +kernel
def t136131 : CertTree := (.conflictDup 1 3 8 10)
theorem t136131_ok : checkTreeNode 11 72 11 [4,1,10,2,0,6,7,9,8,3] [] [] t136131 = true := by
  decide +kernel
def t136130 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136130_ok : checkTreeNode 11 72 11 [4,1,0,2,0,6,7,9,8,3] [10] [] t136130 = true := by
  decide +kernel
def t136129 : CertTree := (.conflictDup 3 5 8 10)
theorem t136129_ok : checkTreeNode 11 72 11 [4,1,0,2,10,6,7,8,9,3] [] [] t136129 = true := by
  decide +kernel
def t136128 : CertTree := (.conflictDup 2 4 8 10)
theorem t136128_ok : checkTreeNode 11 72 11 [4,1,10,2,0,6,7,8,9,3] [] [] t136128 = true := by
  decide +kernel
def t136127 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136127_ok : checkTreeNode 11 72 11 [4,1,0,2,0,6,7,8,9,3] [10] [] t136127 = true := by
  decide +kernel
def t136126 : CertTree := (.branch false t171580 [(2,t171581),(7,t171582)])
theorem t136126_ok : checkTreeNode 11 72 11 [4,1,0,2,8,6,7,0,9,3] [] [] t136126 = true := by
  dsimp only [t136126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171580_ok,t171581_ok,t171582_ok]
  decide +kernel
def t136125 : CertTree := (.advance 8 10 t171579)
theorem t136125_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,0,10,8,3] [] [] t136125 = true := by
  dsimp only [t136125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171579_ok]
  decide +kernel
def t136124 : CertTree := (.advance 8 10 t171578)
theorem t136124_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,10,0,8,3] [] [] t136124 = true := by
  dsimp only [t136124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171578_ok]
  decide +kernel
def t136123 : CertTree := (.conflictDup 1 3 8 10)
theorem t136123_ok : checkTreeNode 11 72 11 [4,1,10,2,7,6,0,0,8,3] [] [] t136123 = true := by
  decide +kernel
def t136122 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136122_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,0,0,8,3] [10] [] t136122 = true := by
  decide +kernel
def t136121 : CertTree := (.conflictDup 4 6 8 10)
theorem t136121_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,0,8,10,3] [] [] t136121 = true := by
  decide +kernel
def t136120 : CertTree := (.branch false t171575 [(2,t171576),(8,t171577)])
theorem t136120_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,10,8,0,3] [] [] t136120 = true := by
  dsimp only [t136120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171575_ok,t171576_ok,t171577_ok]
  decide +kernel
def t136119 : CertTree := (.conflictDup 1 4 4 6)
theorem t136119_ok : checkTreeNode 11 72 11 [4,1,10,2,7,6,0,8,0,3] [] [] t136119 = true := by
  decide +kernel
def t136118 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136118_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,0,8,0,3] [10] [] t136118 = true := by
  decide +kernel
def t136117 : CertTree := (.conflictDup 4 6 8 10)
theorem t136117_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,8,0,10,3] [] [] t136117 = true := by
  decide +kernel
def t136116 : CertTree := (.branch false t171572 [(2,t171573),(8,t171574)])
theorem t136116_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,8,10,0,3] [] [] t136116 = true := by
  dsimp only [t136116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171572_ok,t171573_ok,t171574_ok]
  decide +kernel
def t136115 : CertTree := (.conflictDup 1 4 4 6)
theorem t136115_ok : checkTreeNode 11 72 11 [4,1,10,2,7,6,8,0,0,3] [] [] t136115 = true := by
  decide +kernel
def t136114 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t136114_ok : checkTreeNode 11 72 11 [4,1,0,2,7,6,8,0,0,3] [10] [] t136114 = true := by
  decide +kernel
def t97324 : CertTree := (.conflictDup 5 7 7 9)
theorem t97324_ok : checkTreeNode 11 72 10 [4,1,0,2,0,9,6,8,7,3] [] [] t97324 = true := by
  decide +kernel
def t97323 : CertTree := (.advance 8 10 t136170)
theorem t97323_ok : checkTreeNode 11 72 10 [4,1,0,2,9,0,6,8,7,3] [] [] t97323 = true := by
  dsimp only [t97323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136170_ok]
  decide +kernel
def t97322 : CertTree := (.conflictDup 1 3 8 10)
theorem t97322_ok : checkTreeNode 11 72 10 [4,1,9,2,0,0,6,8,7,3] [] [] t97322 = true := by
  decide +kernel
def t97321 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97321_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,6,8,7,3] [9] [] t97321 = true := by
  decide +kernel
def t97320 : CertTree := (.advance 8 10 t136169)
theorem t97320_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,6,9,7,3] [] [] t97320 = true := by
  dsimp only [t97320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136169_ok]
  decide +kernel
def t97319 : CertTree := (.advance 8 10 t136168)
theorem t97319_ok : checkTreeNode 11 72 10 [4,1,0,2,9,8,6,0,7,3] [] [] t97319 = true := by
  dsimp only [t97319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136168_ok]
  decide +kernel
def t97318 : CertTree := (.conflictDup 1 3 8 10)
theorem t97318_ok : checkTreeNode 11 72 10 [4,1,9,2,0,8,6,0,7,3] [] [] t97318 = true := by
  decide +kernel
def t97317 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t97317_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,6,0,7,3] [9] [] t97317 = true := by
  decide +kernel
def t97316 : CertTree := (.conflictDup 5 7 7 9)
theorem t97316_ok : checkTreeNode 11 72 10 [4,1,0,2,0,9,6,7,8,3] [] [] t97316 = true := by
  decide +kernel
def t97315 : CertTree := (.conflictDup 3 5 8 10)
theorem t97315_ok : checkTreeNode 11 72 10 [4,1,0,2,9,0,6,7,8,3] [] [] t97315 = true := by
  decide +kernel
def t97314 : CertTree := (.conflictDup 2 4 8 10)
theorem t97314_ok : checkTreeNode 11 72 10 [4,1,9,2,0,0,6,7,8,3] [] [] t97314 = true := by
  decide +kernel
def t97313 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97313_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,6,7,8,3] [9] [] t97313 = true := by
  decide +kernel
def t97312 : CertTree := (.branch false t136165 [(2,t136166),(4,t136167)])
theorem t97312_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,6,7,9,3] [] [] t97312 = true := by
  dsimp only [t97312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136165_ok,t136166_ok,t136167_ok]
  decide +kernel
def t97311 : CertTree := (.branch false t136162 [(2,t136163),(8,t136164)])
theorem t97311_ok : checkTreeNode 11 72 10 [4,1,0,2,9,8,6,7,0,3] [] [] t97311 = true := by
  dsimp only [t97311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136162_ok,t136163_ok,t136164_ok]
  decide +kernel
def t97310 : CertTree := (.conflictDup 0 3 5 7)
theorem t97310_ok : checkTreeNode 11 72 10 [4,1,9,2,0,8,6,7,0,3] [] [] t97310 = true := by
  decide +kernel
def t97309 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97309_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,6,7,0,3] [9] [] t97309 = true := by
  decide +kernel
def t97308 : CertTree := (.advance 3 5 t136161)
theorem t97308_ok : checkTreeNode 11 72 10 [4,1,0,2,8,0,6,7,9,3] [] [] t97308 = true := by
  dsimp only [t97308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136161_ok]
  decide +kernel
def t97307 : CertTree := (.advance 3 5 t136160)
theorem t97307_ok : checkTreeNode 11 72 10 [4,1,0,2,8,9,6,7,0,3] [] [] t97307 = true := by
  dsimp only [t97307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136160_ok]
  decide +kernel
def t97306 : CertTree := (.conflictDup 1 3 3 5)
theorem t97306_ok : checkTreeNode 11 72 10 [4,1,9,2,8,0,6,7,0,3] [] [] t97306 = true := by
  decide +kernel
def t97305 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97305_ok : checkTreeNode 11 72 10 [4,1,0,2,8,0,6,7,0,3] [9] [] t97305 = true := by
  decide +kernel
def t97304 : CertTree := (.branch false t136157 [(2,t136158),(4,t136159)])
theorem t97304_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,6,9,8,3] [] [] t97304 = true := by
  dsimp only [t97304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136157_ok,t136158_ok,t136159_ok]
  decide +kernel
def t97303 : CertTree := (.conflictDup 3 5 8 10)
theorem t97303_ok : checkTreeNode 11 72 10 [4,1,0,2,9,7,6,0,8,3] [] [] t97303 = true := by
  decide +kernel
def t97302 : CertTree := (.conflictDup 2 4 8 10)
theorem t97302_ok : checkTreeNode 11 72 10 [4,1,9,2,0,7,6,0,8,3] [] [] t97302 = true := by
  decide +kernel
def t97301 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t97301_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,6,0,8,3] [9] [] t97301 = true := by
  decide +kernel
def t97300 : CertTree := (.branch false t136154 [(2,t136155),(4,t136156)])
theorem t97300_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,6,8,9,3] [] [] t97300 = true := by
  dsimp only [t97300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136154_ok,t136155_ok,t136156_ok]
  decide +kernel
def t97299 : CertTree := (.branch false t136151 [(2,t136152),(8,t136153)])
theorem t97299_ok : checkTreeNode 11 72 10 [4,1,0,2,9,7,6,8,0,3] [] [] t97299 = true := by
  dsimp only [t97299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136151_ok,t136152_ok,t136153_ok]
  decide +kernel
def t97298 : CertTree := (.conflictDup 0 3 6 8)
theorem t97298_ok : checkTreeNode 11 72 10 [4,1,9,2,0,7,6,8,0,3] [] [] t97298 = true := by
  decide +kernel
def t97297 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97297_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,6,8,0,3] [9] [] t97297 = true := by
  decide +kernel
def t97296 : CertTree := (.advance 3 5 t136150)
theorem t97296_ok : checkTreeNode 11 72 10 [4,1,0,2,8,7,6,0,9,3] [] [] t97296 = true := by
  dsimp only [t97296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136150_ok]
  decide +kernel
def t97295 : CertTree := (.conflictDup 4 6 6 8)
theorem t97295_ok : checkTreeNode 11 72 10 [4,1,0,2,8,7,6,9,0,3] [] [] t97295 = true := by
  decide +kernel
def t97294 : CertTree := (.conflictDup 1 3 3 5)
theorem t97294_ok : checkTreeNode 11 72 10 [4,1,9,2,8,7,6,0,0,3] [] [] t97294 = true := by
  decide +kernel
def t97293 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t97293_ok : checkTreeNode 11 72 10 [4,1,0,2,8,7,6,0,0,3] [9] [] t97293 = true := by
  decide +kernel
def t97292 : CertTree := (.branch false t136146 [(2,t136147),(5,t136148),(7,t136149)])
theorem t97292_ok : checkTreeNode 11 72 10 [4,1,0,2,7,0,6,0,8,3] [] [] t97292 = true := by
  dsimp only [t97292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136146_ok,t136147_ok,t136148_ok,t136149_ok]
  decide +kernel
def t97291 : CertTree := (.branch false t136142 [(2,t136143),(5,t136144),(8,t136145)])
theorem t97291_ok : checkTreeNode 11 72 10 [4,1,0,2,7,0,6,8,0,3] [] [] t97291 = true := by
  dsimp only [t97291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136142_ok,t136143_ok,t136144_ok,t136145_ok]
  decide +kernel
def t97290 : CertTree := (.branch false t136138 [(2,t136139),(7,t136140),(8,t136141)])
theorem t97290_ok : checkTreeNode 11 72 10 [4,1,0,2,7,8,6,0,0,3] [] [] t97290 = true := by
  dsimp only [t97290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136138_ok,t136139_ok,t136140_ok,t136141_ok]
  decide +kernel
def t97289 : CertTree := (.conflictDup 5 7 7 9)
theorem t97289_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,9,8,7,3] [] [] t97289 = true := by
  decide +kernel
def t97288 : CertTree := (.conflictDup 4 6 7 9)
theorem t97288_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,0,8,7,3] [] [] t97288 = true := by
  decide +kernel
def t97287 : CertTree := (.conflictDup 1 3 8 10)
theorem t97287_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,0,8,7,3] [] [] t97287 = true := by
  decide +kernel
def t97286 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97286_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,0,8,7,3] [9] [] t97286 = true := by
  decide +kernel
def t97285 : CertTree := (.advance 8 10 t136137)
theorem t97285_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,8,9,7,3] [] [] t97285 = true := by
  dsimp only [t97285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136137_ok]
  decide +kernel
def t97284 : CertTree := (.advance 8 10 t136136)
theorem t97284_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,8,0,7,3] [] [] t97284 = true := by
  dsimp only [t97284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136136_ok]
  decide +kernel
def t97283 : CertTree := (.conflictDup 1 3 8 10)
theorem t97283_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,8,0,7,3] [] [] t97283 = true := by
  decide +kernel
def t97282 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t97282_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,8,0,7,3] [9] [] t97282 = true := by
  decide +kernel
def t97281 : CertTree := (.conflictDup 5 7 7 9)
theorem t97281_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,9,7,8,3] [] [] t97281 = true := by
  decide +kernel
def t97280 : CertTree := (.conflictDup 3 5 8 10)
theorem t97280_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,0,7,8,3] [] [] t97280 = true := by
  decide +kernel
def t97279 : CertTree := (.conflictDup 2 4 8 10)
theorem t97279_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,0,7,8,3] [] [] t97279 = true := by
  decide +kernel
def t97278 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97278_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,0,7,8,3] [9] [] t97278 = true := by
  decide +kernel
def t97277 : CertTree := (.branch false t136133 [(2,t136134),(4,t136135)])
theorem t97277_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,8,7,9,3] [] [] t97277 = true := by
  dsimp only [t97277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136133_ok,t136134_ok,t136135_ok]
  decide +kernel
def t97276 : CertTree := (.conflictDup 4 6 6 8)
theorem t97276_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,8,7,0,3] [] [] t97276 = true := by
  decide +kernel
def t97275 : CertTree := (.conflictDup 0 3 5 7)
theorem t97275_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,8,7,0,3] [] [] t97275 = true := by
  decide +kernel
def t97274 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97274_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,8,7,0,3] [9] [] t97274 = true := by
  decide +kernel
def t97273 : CertTree := (.conflictDup 3 6 7 9)
theorem t97273_ok : checkTreeNode 11 72 10 [4,1,0,2,8,6,0,7,9,3] [] [] t97273 = true := by
  decide +kernel
def t97272 : CertTree := (.conflictDup 3 6 6 8)
theorem t97272_ok : checkTreeNode 11 72 10 [4,1,0,2,8,6,9,7,0,3] [] [] t97272 = true := by
  decide +kernel
def t97271 : CertTree := (.conflictDup 0 3 4 6)
theorem t97271_ok : checkTreeNode 11 72 10 [4,1,9,2,8,6,0,7,0,3] [] [] t97271 = true := by
  decide +kernel
def t97270 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97270_ok : checkTreeNode 11 72 10 [4,1,0,2,8,6,0,7,0,3] [9] [] t97270 = true := by
  decide +kernel
def t97269 : CertTree := (.branch false t136130 [(2,t136131),(4,t136132)])
theorem t97269_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,7,9,8,3] [] [] t97269 = true := by
  dsimp only [t97269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136130_ok,t136131_ok,t136132_ok]
  decide +kernel
def t97268 : CertTree := (.conflictDup 3 5 8 10)
theorem t97268_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,7,0,8,3] [] [] t97268 = true := by
  decide +kernel
def t97267 : CertTree := (.conflictDup 2 4 8 10)
theorem t97267_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,7,0,8,3] [] [] t97267 = true := by
  decide +kernel
def t97266 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t97266_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,7,0,8,3] [9] [] t97266 = true := by
  decide +kernel
def t97265 : CertTree := (.branch false t136127 [(2,t136128),(4,t136129)])
theorem t97265_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,7,8,9,3] [] [] t97265 = true := by
  dsimp only [t97265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136127_ok,t136128_ok,t136129_ok]
  decide +kernel
def t97264 : CertTree := (.conflictDup 4 6 6 8)
theorem t97264_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,7,8,0,3] [] [] t97264 = true := by
  decide +kernel
def t97263 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t97263_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,7,8,0,3] [] [] t97263 = true := by
  decide +kernel
def t97262 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97262_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,7,8,0,3] [9] [] t97262 = true := by
  decide +kernel
def t97261 : CertTree := (.advance 3 5 t136126)
theorem t97261_ok : checkTreeNode 11 72 10 [4,1,0,2,8,6,7,0,9,3] [] [] t97261 = true := by
  dsimp only [t97261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136126_ok]
  decide +kernel
def t97260 : CertTree := (.conflictDup 3 6 6 8)
theorem t97260_ok : checkTreeNode 11 72 10 [4,1,0,2,8,6,7,9,0,3] [] [] t97260 = true := by
  decide +kernel
def t97259 : CertTree := (.conflictDup 0 3 4 6)
theorem t97259_ok : checkTreeNode 11 72 10 [4,1,9,2,8,6,7,0,0,3] [] [] t97259 = true := by
  decide +kernel
def t97258 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t97258_ok : checkTreeNode 11 72 10 [4,1,0,2,8,6,7,0,0,3] [9] [] t97258 = true := by
  decide +kernel
def t97257 : CertTree := (.branch false t136122 [(2,t136123),(6,t136124),(7,t136125)])
theorem t97257_ok : checkTreeNode 11 72 10 [4,1,0,2,7,6,0,0,8,3] [] [] t97257 = true := by
  dsimp only [t97257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136122_ok,t136123_ok,t136124_ok,t136125_ok]
  decide +kernel
def t97256 : CertTree := (.branch false t136118 [(2,t136119),(6,t136120),(8,t136121)])
theorem t97256_ok : checkTreeNode 11 72 10 [4,1,0,2,7,6,0,8,0,3] [] [] t97256 = true := by
  dsimp only [t97256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136118_ok,t136119_ok,t136120_ok,t136121_ok]
  decide +kernel
def t97255 : CertTree := (.branch false t136114 [(2,t136115),(7,t136116),(8,t136117)])
theorem t97255_ok : checkTreeNode 11 72 10 [4,1,0,2,7,6,8,0,0,3] [] [] t97255 = true := by
  dsimp only [t97255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136114_ok,t136115_ok,t136116_ok,t136117_ok]
  decide +kernel
def t59585 : CertTree := (.branch false t97321 [(2,t97322),(4,t97323),(5,t97324)])
theorem t59585_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,6,8,7,3] [] [] t59585 = true := by
  dsimp only [t59585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97321_ok,t97322_ok,t97323_ok,t97324_ok]
  decide +kernel
def t59584 : CertTree := (.branch false t97317 [(2,t97318),(4,t97319),(7,t97320)])
theorem t59584_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,6,0,7,3] [] [] t59584 = true := by
  dsimp only [t59584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97317_ok,t97318_ok,t97319_ok,t97320_ok]
  decide +kernel
def t59583 : CertTree := (.conflictDup 3 5 8 10)
theorem t59583_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,6,0,7,3] [] [] t59583 = true := by
  decide +kernel
def t59582 : CertTree := (.conflictDup 2 4 8 10)
theorem t59582_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,6,0,7,3] [] [] t59582 = true := by
  decide +kernel
def t59581 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59581_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,6,0,7,3] [8] [] t59581 = true := by
  decide +kernel
def t59580 : CertTree := (.branch false t97313 [(2,t97314),(4,t97315),(5,t97316)])
theorem t59580_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,6,7,8,3] [] [] t59580 = true := by
  dsimp only [t59580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97313_ok,t97314_ok,t97315_ok,t97316_ok]
  decide +kernel
def t59579 : CertTree := (.branch false t97309 [(2,t97310),(4,t97311),(8,t97312)])
theorem t59579_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,6,7,0,3] [] [] t59579 = true := by
  dsimp only [t59579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97309_ok,t97310_ok,t97311_ok,t97312_ok]
  decide +kernel
def t59578 : CertTree := (.branch false t97305 [(2,t97306),(5,t97307),(8,t97308)])
theorem t59578_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,6,7,0,3] [] [] t59578 = true := by
  dsimp only [t59578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97305_ok,t97306_ok,t97307_ok,t97308_ok]
  decide +kernel
def t59577 : CertTree := (.conflictDup 0 3 6 8)
theorem t59577_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,6,7,0,3] [] [] t59577 = true := by
  decide +kernel
def t59576 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59576_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,6,7,0,3] [8] [] t59576 = true := by
  decide +kernel
def t59575 : CertTree := (.branch false t97301 [(2,t97302),(4,t97303),(7,t97304)])
theorem t59575_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,6,0,8,3] [] [] t59575 = true := by
  dsimp only [t59575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97301_ok,t97302_ok,t97303_ok,t97304_ok]
  decide +kernel
def t59574 : CertTree := (.branch false t97297 [(2,t97298),(4,t97299),(8,t97300)])
theorem t59574_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,6,8,0,3] [] [] t59574 = true := by
  dsimp only [t59574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97297_ok,t97298_ok,t97299_ok,t97300_ok]
  decide +kernel
def t59573 : CertTree := (.branch false t97293 [(2,t97294),(7,t97295),(8,t97296)])
theorem t59573_ok : checkTreeNode 11 72 9 [4,1,0,2,8,7,6,0,0,3] [] [] t59573 = true := by
  dsimp only [t59573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97293_ok,t97294_ok,t97295_ok,t97296_ok]
  decide +kernel
def t59572 : CertTree := (.conflictDup 0 3 5 7)
theorem t59572_ok : checkTreeNode 11 72 9 [4,1,8,2,0,7,6,0,0,3] [] [] t59572 = true := by
  decide +kernel
def t59571 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59571_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,6,0,0,3] [8] [] t59571 = true := by
  decide +kernel
def t59570 : CertTree := (.advance 3 5 t97292)
theorem t59570_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,6,0,8,3] [] [] t59570 = true := by
  dsimp only [t59570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97292_ok]
  decide +kernel
def t59569 : CertTree := (.advance 3 5 t97291)
theorem t59569_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,6,8,0,3] [] [] t59569 = true := by
  dsimp only [t59569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97291_ok]
  decide +kernel
def t59568 : CertTree := (.advance 3 5 t97290)
theorem t59568_ok : checkTreeNode 11 72 9 [4,1,0,2,7,8,6,0,0,3] [] [] t59568 = true := by
  dsimp only [t59568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97290_ok]
  decide +kernel
def t59567 : CertTree := (.conflictDup 1 3 3 5)
theorem t59567_ok : checkTreeNode 11 72 9 [4,1,8,2,7,0,6,0,0,3] [] [] t59567 = true := by
  decide +kernel
def t59566 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t59566_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,6,0,0,3] [8] [] t59566 = true := by
  decide +kernel
def t59565 : CertTree := (.branch false t97286 [(2,t97287),(4,t97288),(6,t97289)])
theorem t59565_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,0,8,7,3] [] [] t59565 = true := by
  dsimp only [t59565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97286_ok,t97287_ok,t97288_ok,t97289_ok]
  decide +kernel
def t59564 : CertTree := (.branch false t97282 [(2,t97283),(4,t97284),(7,t97285)])
theorem t59564_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,8,0,7,3] [] [] t59564 = true := by
  dsimp only [t59564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97282_ok,t97283_ok,t97284_ok,t97285_ok]
  decide +kernel
def t59563 : CertTree := (.conflictDup 3 5 8 10)
theorem t59563_ok : checkTreeNode 11 72 9 [4,1,0,2,8,6,0,0,7,3] [] [] t59563 = true := by
  decide +kernel
def t59562 : CertTree := (.conflictDup 2 4 8 10)
theorem t59562_ok : checkTreeNode 11 72 9 [4,1,8,2,0,6,0,0,7,3] [] [] t59562 = true := by
  decide +kernel
def t59561 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59561_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,0,0,7,3] [8] [] t59561 = true := by
  decide +kernel
def t59560 : CertTree := (.branch false t97278 [(2,t97279),(4,t97280),(6,t97281)])
theorem t59560_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,0,7,8,3] [] [] t59560 = true := by
  dsimp only [t59560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97278_ok,t97279_ok,t97280_ok,t97281_ok]
  decide +kernel
def t59559 : CertTree := (.branch false t97274 [(2,t97275),(4,t97276),(8,t97277)])
theorem t59559_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,8,7,0,3] [] [] t59559 = true := by
  dsimp only [t59559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97274_ok,t97275_ok,t97276_ok,t97277_ok]
  decide +kernel
def t59558 : CertTree := (.branch false t97270 [(2,t97271),(6,t97272),(8,t97273)])
theorem t59558_ok : checkTreeNode 11 72 9 [4,1,0,2,8,6,0,7,0,3] [] [] t59558 = true := by
  dsimp only [t59558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97270_ok,t97271_ok,t97272_ok,t97273_ok]
  decide +kernel
def t59557 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59557_ok : checkTreeNode 11 72 9 [4,1,8,2,0,6,0,7,0,3] [] [] t59557 = true := by
  decide +kernel
def t59556 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59556_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,0,7,0,3] [8] [] t59556 = true := by
  decide +kernel
def t59555 : CertTree := (.branch false t97266 [(2,t97267),(4,t97268),(7,t97269)])
theorem t59555_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,7,0,8,3] [] [] t59555 = true := by
  dsimp only [t59555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97266_ok,t97267_ok,t97268_ok,t97269_ok]
  decide +kernel
def t59554 : CertTree := (.branch false t97262 [(2,t97263),(4,t97264),(8,t97265)])
theorem t59554_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,7,8,0,3] [] [] t59554 = true := by
  dsimp only [t59554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97262_ok,t97263_ok,t97264_ok,t97265_ok]
  decide +kernel
def t59553 : CertTree := (.branch false t97258 [(2,t97259),(7,t97260),(8,t97261)])
theorem t59553_ok : checkTreeNode 11 72 9 [4,1,0,2,8,6,7,0,0,3] [] [] t59553 = true := by
  dsimp only [t59553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97258_ok,t97259_ok,t97260_ok,t97261_ok]
  decide +kernel
def t59552 : CertTree := (.conflictDup 0 3 5 7)
theorem t59552_ok : checkTreeNode 11 72 9 [4,1,8,2,0,6,7,0,0,3] [] [] t59552 = true := by
  decide +kernel
def t59551 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59551_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,7,0,0,3] [8] [] t59551 = true := by
  decide +kernel
def t59550 : CertTree := (.advance 3 5 t97257)
theorem t59550_ok : checkTreeNode 11 72 9 [4,1,0,2,7,6,0,0,8,3] [] [] t59550 = true := by
  dsimp only [t59550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97257_ok]
  decide +kernel
def t59549 : CertTree := (.advance 3 5 t97256)
theorem t59549_ok : checkTreeNode 11 72 9 [4,1,0,2,7,6,0,8,0,3] [] [] t59549 = true := by
  dsimp only [t59549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97256_ok]
  decide +kernel
def t59548 : CertTree := (.advance 3 5 t97255)
theorem t59548_ok : checkTreeNode 11 72 9 [4,1,0,2,7,6,8,0,0,3] [] [] t59548 = true := by
  dsimp only [t59548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97255_ok]
  decide +kernel
def t59547 : CertTree := (.conflictDup 0 3 4 6)
theorem t59547_ok : checkTreeNode 11 72 9 [4,1,8,2,7,6,0,0,0,3] [] [] t59547 = true := by
  decide +kernel
def t59546 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t59546_ok : checkTreeNode 11 72 9 [4,1,0,2,7,6,0,0,0,3] [8] [] t59546 = true := by
  decide +kernel
def t30325 : CertTree := (.branch false t59581 [(2,t59582),(4,t59583),(5,t59584),(7,t59585)])
theorem t30325_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,6,0,7,3] [] [] t30325 = true := by
  dsimp only [t30325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59581_ok,t59582_ok,t59583_ok,t59584_ok,t59585_ok]
  decide +kernel
def t30324 : CertTree := (.branch false t59576 [(2,t59577),(4,t59578),(5,t59579),(8,t59580)])
theorem t30324_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,6,7,0,3] [] [] t30324 = true := by
  dsimp only [t30324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59576_ok,t59577_ok,t59578_ok,t59579_ok,t59580_ok]
  decide +kernel
def t30323 : CertTree := (.branch false t59571 [(2,t59572),(4,t59573),(7,t59574),(8,t59575)])
theorem t30323_ok : checkTreeNode 11 72 8 [4,1,0,2,0,7,6,0,0,3] [] [] t30323 = true := by
  dsimp only [t30323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59571_ok,t59572_ok,t59573_ok,t59574_ok,t59575_ok]
  decide +kernel
def t30322 : CertTree := (.branch false t59566 [(2,t59567),(5,t59568),(7,t59569),(8,t59570)])
theorem t30322_ok : checkTreeNode 11 72 8 [4,1,0,2,7,0,6,0,0,3] [] [] t30322 = true := by
  dsimp only [t30322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59566_ok,t59567_ok,t59568_ok,t59569_ok,t59570_ok]
  decide +kernel
def t30321 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t30321_ok : checkTreeNode 11 72 8 [4,1,7,2,0,0,6,0,0,3] [] [] t30321 = true := by
  decide +kernel
def t30320 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t30320_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,6,0,0,3] [7] [] t30320 = true := by
  decide +kernel
def t30319 : CertTree := (.branch false t59561 [(2,t59562),(4,t59563),(6,t59564),(7,t59565)])
theorem t30319_ok : checkTreeNode 11 72 8 [4,1,0,2,0,6,0,0,7,3] [] [] t30319 = true := by
  dsimp only [t30319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59561_ok,t59562_ok,t59563_ok,t59564_ok,t59565_ok]
  decide +kernel
def t30318 : CertTree := (.branch false t59556 [(2,t59557),(4,t59558),(6,t59559),(8,t59560)])
theorem t30318_ok : checkTreeNode 11 72 8 [4,1,0,2,0,6,0,7,0,3] [] [] t30318 = true := by
  dsimp only [t30318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59556_ok,t59557_ok,t59558_ok,t59559_ok,t59560_ok]
  decide +kernel
def t30317 : CertTree := (.branch false t59551 [(2,t59552),(4,t59553),(7,t59554),(8,t59555)])
theorem t30317_ok : checkTreeNode 11 72 8 [4,1,0,2,0,6,7,0,0,3] [] [] t30317 = true := by
  dsimp only [t30317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59551_ok,t59552_ok,t59553_ok,t59554_ok,t59555_ok]
  decide +kernel
def t30316 : CertTree := (.branch false t59546 [(2,t59547),(6,t59548),(7,t59549),(8,t59550)])
theorem t30316_ok : checkTreeNode 11 72 8 [4,1,0,2,7,6,0,0,0,3] [] [] t30316 = true := by
  dsimp only [t30316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59546_ok,t59547_ok,t59548_ok,t59549_ok,t59550_ok]
  decide +kernel
def t30315 : CertTree := (.dual 9999 [(833,p 0x55544739839ca18a40c51862883142),(6667,p 0x9a239ce)] [])
theorem t30315_ok : checkTreeNode 11 72 8 [4,1,7,2,0,6,0,0,0,3] [] [] t30315 = true := by
  decide +kernel
def t30314 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30314_ok : checkTreeNode 11 72 8 [4,1,0,2,0,6,0,0,0,3] [7] [] t30314 = true := by
  decide +kernel
def t12490 : CertTree := (.branch false t30320 [(2,t30321),(4,t30322),(5,t30323),(7,t30324),(8,t30325)])
theorem t12490_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,6,0,0,3] [] [] t12490 = true := by
  dsimp only [t12490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30320_ok,t30321_ok,t30322_ok,t30323_ok,t30324_ok,t30325_ok]
  decide +kernel
def t12489 : CertTree := (.branch false t30314 [(2,t30315),(4,t30316),(6,t30317),(7,t30318),(8,t30319)])
theorem t12489_ok : checkTreeNode 11 72 7 [4,1,0,2,0,6,0,0,0,3] [] [] t12489 = true := by
  dsimp only [t12489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30314_ok,t30315_ok,t30316_ok,t30317_ok,t30318_ok,t30319_ok]
  decide +kernel
end Pure11L72
