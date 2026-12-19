import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224870 : CertTree := (.conflictDup 4 6 7 10)
theorem t224870_ok : checkTreeNode 11 72 15 [7,8,1,11,13,6,4,14,2,3] [] [] t224870 = true := by
  decide +kernel
def t224869 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224869_ok : checkTreeNode 11 72 15 [7,8,1,11,13,6,4,0,2,3] [14] [] t224869 = true := by
  decide +kernel
def t217937 : CertTree := (.conflictDup 0 2 7 9)
theorem t217937_ok : checkTreeNode 11 72 14 [7,8,1,11,0,6,4,13,2,3] [] [] t217937 = true := by
  decide +kernel
def t217936 : CertTree := (.branch false t224869 [(7,t224870)])
theorem t217936_ok : checkTreeNode 11 72 14 [7,8,1,11,13,6,4,0,2,3] [] [] t217936 = true := by
  dsimp only [t217936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224869_ok,t224870_ok]
  decide +kernel
def t217935 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217935_ok : checkTreeNode 11 72 14 [7,8,1,11,0,6,4,0,2,3] [13] [] t217935 = true := by
  decide +kernel
def t203563 : CertTree := (.conflictDup 4 6 7 10)
theorem t203563_ok : checkTreeNode 11 72 13 [7,8,1,0,11,6,4,12,2,3] [] [] t203563 = true := by
  decide +kernel
def t203562 : CertTree := (.conflictDup 1 4 4 7)
theorem t203562_ok : checkTreeNode 11 72 13 [7,8,1,12,11,6,4,0,2,3] [] [] t203562 = true := by
  decide +kernel
def t203561 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203561_ok : checkTreeNode 11 72 13 [7,8,1,0,11,6,4,0,2,3] [12] [] t203561 = true := by
  decide +kernel
def t203560 : CertTree := (.branch false t217935 [(4,t217936),(7,t217937)])
theorem t203560_ok : checkTreeNode 11 72 13 [7,8,1,11,0,6,4,0,2,3] [] [] t203560 = true := by
  dsimp only [t203560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217935_ok,t217936_ok,t217937_ok]
  decide +kernel
def t203559 : CertTree := (.conflictDup 4 6 7 10)
theorem t203559_ok : checkTreeNode 11 72 13 [6,8,1,0,10,7,4,12,2,3] [] [] t203559 = true := by
  decide +kernel
def t203558 : CertTree := (.conflictDup 1 4 4 7)
theorem t203558_ok : checkTreeNode 11 72 13 [6,8,1,12,10,7,4,0,2,3] [] [] t203558 = true := by
  decide +kernel
def t203557 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203557_ok : checkTreeNode 11 72 13 [6,8,1,0,10,7,4,0,2,3] [12] [] t203557 = true := by
  decide +kernel
def t177611 : CertTree := (.conflictDup 4 6 7 10)
theorem t177611_ok : checkTreeNode 11 72 12 [3,0,1,4,11,8,6,10,7,2] [] [] t177611 = true := by
  decide +kernel
def t177610 : CertTree := (.conflictDup 0 4 7 10)
theorem t177610_ok : checkTreeNode 11 72 12 [3,11,1,4,0,8,6,10,7,2] [] [] t177610 = true := by
  decide +kernel
def t177609 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177609_ok : checkTreeNode 11 72 12 [3,0,1,4,0,8,6,10,7,2] [11] [] t177609 = true := by
  decide +kernel
def t177608 : CertTree := (.conflictDup 4 6 7 9)
theorem t177608_ok : checkTreeNode 11 72 12 [3,0,1,4,11,6,8,10,7,2] [] [] t177608 = true := by
  decide +kernel
def t177607 : CertTree := (.conflictDup 0 4 7 10)
theorem t177607_ok : checkTreeNode 11 72 12 [3,11,1,4,0,6,8,10,7,2] [] [] t177607 = true := by
  decide +kernel
def t177606 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177606_ok : checkTreeNode 11 72 12 [3,0,1,4,0,6,8,10,7,2] [11] [] t177606 = true := by
  decide +kernel
def t177605 : CertTree := (.conflictDup 4 6 7 9)
theorem t177605_ok : checkTreeNode 11 72 12 [3,0,1,4,11,6,7,9,8,2] [] [] t177605 = true := by
  decide +kernel
def t177604 : CertTree := (.conflictDup 0 4 7 10)
theorem t177604_ok : checkTreeNode 11 72 12 [3,11,1,4,0,6,7,9,8,2] [] [] t177604 = true := by
  decide +kernel
def t177603 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177603_ok : checkTreeNode 11 72 12 [3,0,1,4,0,6,7,9,8,2] [11] [] t177603 = true := by
  decide +kernel
def t177602 : CertTree := (.conflictDup 0 3 7 10)
theorem t177602_ok : checkTreeNode 11 72 12 [7,8,1,0,0,6,4,11,2,3] [] [] t177602 = true := by
  decide +kernel
def t177601 : CertTree := (.branch false t203561 [(3,t203562),(7,t203563)])
theorem t177601_ok : checkTreeNode 11 72 12 [7,8,1,0,11,6,4,0,2,3] [] [] t177601 = true := by
  dsimp only [t177601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203561_ok,t203562_ok,t203563_ok]
  decide +kernel
def t177600 : CertTree := (.advance 2 4 t203560)
theorem t177600_ok : checkTreeNode 11 72 12 [7,8,1,11,0,6,4,0,2,3] [] [] t177600 = true := by
  dsimp only [t177600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203560_ok]
  decide +kernel
def t177599 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177599_ok : checkTreeNode 11 72 12 [7,8,1,0,0,6,4,0,2,3] [11] [] t177599 = true := by
  decide +kernel
def t177598 : CertTree := (.conflictDup 0 2 7 10)
theorem t177598_ok : checkTreeNode 11 72 12 [7,9,1,0,6,8,4,11,2,3] [] [] t177598 = true := by
  decide +kernel
def t177597 : CertTree := (.conflictDup 2 4 5 7)
theorem t177597_ok : checkTreeNode 11 72 12 [7,9,1,11,6,8,4,0,2,3] [] [] t177597 = true := by
  decide +kernel
def t177596 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177596_ok : checkTreeNode 11 72 12 [7,9,1,0,6,8,4,0,2,3] [11] [] t177596 = true := by
  decide +kernel
def t177595 : CertTree := (.branch false t203557 [(3,t203558),(7,t203559)])
theorem t177595_ok : checkTreeNode 11 72 12 [6,8,1,0,10,7,4,0,2,3] [] [] t177595 = true := by
  dsimp only [t177595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203557_ok,t203558_ok,t203559_ok]
  decide +kernel
def t143503 : CertTree := (.conflictDup 5 7 7 10)
theorem t143503_ok : checkTreeNode 11 72 11 [3,0,1,4,0,10,7,9,6,2] [] [] t143503 = true := by
  decide +kernel
def t143502 : CertTree := (.conflictDup 2 5 7 9)
theorem t143502_ok : checkTreeNode 11 72 11 [3,0,1,4,10,0,7,9,6,2] [] [] t143502 = true := by
  decide +kernel
def t143501 : CertTree := (.conflictDup 1 4 7 9)
theorem t143501_ok : checkTreeNode 11 72 11 [3,10,1,4,0,0,7,9,6,2] [] [] t143501 = true := by
  decide +kernel
def t143500 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t143500_ok : checkTreeNode 11 72 11 [3,0,1,4,0,0,7,9,6,2] [10] [] t143500 = true := by
  decide +kernel
def t143499 : CertTree := (.conflictDup 5 7 7 9)
theorem t143499_ok : checkTreeNode 11 72 11 [3,0,1,4,0,9,7,10,6,2] [] [] t143499 = true := by
  decide +kernel
def t143498 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143498_ok : checkTreeNode 11 72 11 [3,0,1,4,10,9,7,0,6,2] [] [] t143498 = true := by
  decide +kernel
def t143497 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t143497_ok : checkTreeNode 11 72 11 [3,10,1,4,0,9,7,0,6,2] [] [] t143497 = true := by
  decide +kernel
def t143496 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143496_ok : checkTreeNode 11 72 11 [3,0,1,4,0,9,7,0,6,2] [10] [] t143496 = true := by
  decide +kernel
def t143495 : CertTree := (.conflictDup 5 7 7 10)
theorem t143495_ok : checkTreeNode 11 72 11 [3,0,1,4,0,7,10,9,6,2] [] [] t143495 = true := by
  decide +kernel
def t143494 : CertTree := (.conflictDup 4 6 7 10)
theorem t143494_ok : checkTreeNode 11 72 11 [3,0,1,4,10,7,0,9,6,2] [] [] t143494 = true := by
  decide +kernel
def t143493 : CertTree := (.conflictDup 1 4 7 9)
theorem t143493_ok : checkTreeNode 11 72 11 [3,10,1,4,0,7,0,9,6,2] [] [] t143493 = true := by
  decide +kernel
def t143492 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143492_ok : checkTreeNode 11 72 11 [3,0,1,4,0,7,0,9,6,2] [10] [] t143492 = true := by
  decide +kernel
def t143491 : CertTree := (.conflictDup 5 7 7 9)
theorem t143491_ok : checkTreeNode 11 72 11 [3,0,1,4,0,7,9,10,6,2] [] [] t143491 = true := by
  decide +kernel
def t143490 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143490_ok : checkTreeNode 11 72 11 [3,0,1,4,10,7,9,0,6,2] [] [] t143490 = true := by
  decide +kernel
def t143489 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t143489_ok : checkTreeNode 11 72 11 [3,10,1,4,0,7,9,0,6,2] [] [] t143489 = true := by
  decide +kernel
def t143488 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143488_ok : checkTreeNode 11 72 11 [3,0,1,4,0,7,9,0,6,2] [10] [] t143488 = true := by
  decide +kernel
def t143487 : CertTree := (.branch false t177609 [(1,t177610),(4,t177611)])
theorem t143487_ok : checkTreeNode 11 72 11 [3,0,1,4,0,8,6,10,7,2] [] [] t143487 = true := by
  dsimp only [t143487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177609_ok,t177610_ok,t177611_ok]
  decide +kernel
def t143486 : CertTree := (.conflictDup 3 5 5 7)
theorem t143486_ok : checkTreeNode 11 72 11 [3,0,1,4,10,8,6,0,7,2] [] [] t143486 = true := by
  decide +kernel
def t143485 : CertTree := (.conflictDup 0 3 5 7)
theorem t143485_ok : checkTreeNode 11 72 11 [3,10,1,4,0,8,6,0,7,2] [] [] t143485 = true := by
  decide +kernel
def t143484 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143484_ok : checkTreeNode 11 72 11 [3,0,1,4,0,8,6,0,7,2] [10] [] t143484 = true := by
  decide +kernel
def t143483 : CertTree := (.branch false t177606 [(1,t177607),(4,t177608)])
theorem t143483_ok : checkTreeNode 11 72 11 [3,0,1,4,0,6,8,10,7,2] [] [] t143483 = true := by
  dsimp only [t143483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177606_ok,t177607_ok,t177608_ok]
  decide +kernel
def t143482 : CertTree := (.conflictDup 3 5 5 7)
theorem t143482_ok : checkTreeNode 11 72 11 [3,0,1,4,10,6,8,0,7,2] [] [] t143482 = true := by
  decide +kernel
def t143481 : CertTree := (.conflictDup 0 3 5 7)
theorem t143481_ok : checkTreeNode 11 72 11 [3,10,1,4,0,6,8,0,7,2] [] [] t143481 = true := by
  decide +kernel
def t143480 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143480_ok : checkTreeNode 11 72 11 [3,0,1,4,0,6,8,0,7,2] [10] [] t143480 = true := by
  decide +kernel
def t143479 : CertTree := (.branch false t177603 [(1,t177604),(4,t177605)])
theorem t143479_ok : checkTreeNode 11 72 11 [3,0,1,4,0,6,7,9,8,2] [] [] t143479 = true := by
  dsimp only [t143479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177603_ok,t177604_ok,t177605_ok]
  decide +kernel
def t143478 : CertTree := (.branch false t177599 [(3,t177600),(4,t177601),(7,t177602)])
theorem t143478_ok : checkTreeNode 11 72 11 [7,8,1,0,0,6,4,0,2,3] [] [] t143478 = true := by
  dsimp only [t143478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177599_ok,t177600_ok,t177601_ok,t177602_ok]
  decide +kernel
def t143477 : CertTree := (.branch false t177596 [(3,t177597),(7,t177598)])
theorem t143477_ok : checkTreeNode 11 72 11 [7,9,1,0,6,8,4,0,2,3] [] [] t143477 = true := by
  dsimp only [t143477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177596_ok,t177597_ok,t177598_ok]
  decide +kernel
def t143476 : CertTree := (.conflictDup 0 2 7 10)
theorem t143476_ok : checkTreeNode 11 72 11 [7,8,1,0,6,0,4,10,2,3] [] [] t143476 = true := by
  decide +kernel
def t143475 : CertTree := (.conflictDup 0 3 4 6)
theorem t143475_ok : checkTreeNode 11 72 11 [7,8,1,0,6,10,4,0,2,3] [] [] t143475 = true := by
  decide +kernel
def t143474 : CertTree := (.conflictDup 0 3 3 5)
theorem t143474_ok : checkTreeNode 11 72 11 [7,8,1,10,6,0,4,0,2,3] [] [] t143474 = true := by
  decide +kernel
def t143473 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143473_ok : checkTreeNode 11 72 11 [7,8,1,0,6,0,4,0,2,3] [10] [] t143473 = true := by
  decide +kernel
def t143472 : CertTree := (.conflictDup 0 3 7 10)
theorem t143472_ok : checkTreeNode 11 72 11 [6,8,1,0,0,7,4,10,2,3] [] [] t143472 = true := by
  decide +kernel
def t143471 : CertTree := (.advance 5 7 t177595)
theorem t143471_ok : checkTreeNode 11 72 11 [6,8,1,0,10,7,4,0,2,3] [] [] t143471 = true := by
  dsimp only [t143471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177595_ok]
  decide +kernel
def t143470 : CertTree := (.conflictDup 2 4 5 7)
theorem t143470_ok : checkTreeNode 11 72 11 [6,8,1,10,0,7,4,0,2,3] [] [] t143470 = true := by
  decide +kernel
def t143469 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t143469_ok : checkTreeNode 11 72 11 [6,8,1,0,0,7,4,0,2,3] [10] [] t143469 = true := by
  decide +kernel
def t143468 : CertTree := (.conflictDup 0 3 7 10)
theorem t143468_ok : checkTreeNode 11 72 11 [6,8,1,0,7,0,4,10,2,3] [] [] t143468 = true := by
  decide +kernel
def t143467 : CertTree := (.conflictDup 0 2 5 7)
theorem t143467_ok : checkTreeNode 11 72 11 [6,8,1,0,7,10,4,0,2,3] [] [] t143467 = true := by
  decide +kernel
def t143466 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t143466_ok : checkTreeNode 11 72 11 [6,8,1,10,7,0,4,0,2,3] [] [] t143466 = true := by
  decide +kernel
def t143465 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143465_ok : checkTreeNode 11 72 11 [6,8,1,0,7,0,4,0,2,3] [10] [] t143465 = true := by
  decide +kernel
def t143464 : CertTree := (.conflictDup 0 3 6 8)
theorem t143464_ok : checkTreeNode 11 72 11 [6,7,1,0,9,0,4,10,2,3] [] [] t143464 = true := by
  decide +kernel
def t143463 : CertTree := (.conflictDup 0 3 5 7)
theorem t143463_ok : checkTreeNode 11 72 11 [6,7,1,0,9,10,4,0,2,3] [] [] t143463 = true := by
  decide +kernel
def t143462 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t143462_ok : checkTreeNode 11 72 11 [6,7,1,10,9,0,4,0,2,3] [] [] t143462 = true := by
  decide +kernel
def t143461 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143461_ok : checkTreeNode 11 72 11 [6,7,1,0,9,0,4,0,2,3] [10] [] t143461 = true := by
  decide +kernel
def t104111 : CertTree := (.branch false t143500 [(1,t143501),(4,t143502),(5,t143503)])
theorem t104111_ok : checkTreeNode 11 72 10 [3,0,1,4,0,0,7,9,6,2] [] [] t104111 = true := by
  dsimp only [t104111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143500_ok,t143501_ok,t143502_ok,t143503_ok]
  decide +kernel
def t104110 : CertTree := (.branch false t143496 [(1,t143497),(4,t143498),(7,t143499)])
theorem t104110_ok : checkTreeNode 11 72 10 [3,0,1,4,0,9,7,0,6,2] [] [] t104110 = true := by
  dsimp only [t104110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143496_ok,t143497_ok,t143498_ok,t143499_ok]
  decide +kernel
def t104109 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t104109_ok : checkTreeNode 11 72 10 [3,0,1,4,9,0,7,0,6,2] [] [] t104109 = true := by
  decide +kernel
def t104108 : CertTree := (.dual 5 [(1,p 0xa92838f3452902946),(1,p 0x1a294a),(1,p 0x318c)] [])
theorem t104108_ok : checkTreeNode 11 72 10 [3,9,1,4,0,0,7,0,6,2] [] [] t104108 = true := by
  decide +kernel
def t104107 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104107_ok : checkTreeNode 11 72 10 [3,0,1,4,0,0,7,0,6,2] [9] [] t104107 = true := by
  decide +kernel
def t104106 : CertTree := (.branch false t143492 [(1,t143493),(4,t143494),(6,t143495)])
theorem t104106_ok : checkTreeNode 11 72 10 [3,0,1,4,0,7,0,9,6,2] [] [] t104106 = true := by
  dsimp only [t104106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143492_ok,t143493_ok,t143494_ok,t143495_ok]
  decide +kernel
def t104105 : CertTree := (.branch false t143488 [(1,t143489),(4,t143490),(7,t143491)])
theorem t104105_ok : checkTreeNode 11 72 10 [3,0,1,4,0,7,9,0,6,2] [] [] t104105 = true := by
  dsimp only [t104105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143488_ok,t143489_ok,t143490_ok,t143491_ok]
  decide +kernel
def t104104 : CertTree := (.dual 25 [(1,p 0xaaa41cc1ce5162082),(2,p 0xaaa41cc1ce5122082),(1,p 0xaa239cc1ce5122082)] [])
theorem t104104_ok : checkTreeNode 11 72 10 [3,0,1,4,9,7,0,0,6,2] [] [] t104104 = true := by
  decide +kernel
def t104103 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t104103_ok : checkTreeNode 11 72 10 [3,9,1,4,0,7,0,0,6,2] [] [] t104103 = true := by
  decide +kernel
def t104102 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104102_ok : checkTreeNode 11 72 10 [3,0,1,4,0,7,0,0,6,2] [9] [] t104102 = true := by
  decide +kernel
def t104101 : CertTree := (.branch false t143484 [(1,t143485),(4,t143486),(7,t143487)])
theorem t104101_ok : checkTreeNode 11 72 10 [3,0,1,4,0,8,6,0,7,2] [] [] t104101 = true := by
  dsimp only [t104101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143484_ok,t143485_ok,t143486_ok,t143487_ok]
  decide +kernel
def t104100 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t104100_ok : checkTreeNode 11 72 10 [3,0,1,4,0,7,6,9,8,2] [] [] t104100 = true := by
  decide +kernel
def t104099 : CertTree := (.conflictDup 3 5 5 7)
theorem t104099_ok : checkTreeNode 11 72 10 [3,0,1,4,9,7,6,0,8,2] [] [] t104099 = true := by
  decide +kernel
def t104098 : CertTree := (.conflictDup 1 3 8 10)
theorem t104098_ok : checkTreeNode 11 72 10 [3,9,1,4,0,7,6,0,8,2] [] [] t104098 = true := by
  decide +kernel
def t104097 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104097_ok : checkTreeNode 11 72 10 [3,0,1,4,0,7,6,0,8,2] [9] [] t104097 = true := by
  decide +kernel
def t104096 : CertTree := (.branch false t143480 [(1,t143481),(4,t143482),(7,t143483)])
theorem t104096_ok : checkTreeNode 11 72 10 [3,0,1,4,0,6,8,0,7,2] [] [] t104096 = true := by
  dsimp only [t104096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143480_ok,t143481_ok,t143482_ok,t143483_ok]
  decide +kernel
def t104095 : CertTree := (.advance 8 10 t143479)
theorem t104095_ok : checkTreeNode 11 72 10 [3,0,1,4,0,6,7,9,8,2] [] [] t104095 = true := by
  dsimp only [t104095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143479_ok]
  decide +kernel
def t104094 : CertTree := (.conflictDup 3 5 5 7)
theorem t104094_ok : checkTreeNode 11 72 10 [3,0,1,4,9,6,7,0,8,2] [] [] t104094 = true := by
  decide +kernel
def t104093 : CertTree := (.conflictDup 1 3 8 10)
theorem t104093_ok : checkTreeNode 11 72 10 [3,9,1,4,0,6,7,0,8,2] [] [] t104093 = true := by
  decide +kernel
def t104092 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104092_ok : checkTreeNode 11 72 10 [3,0,1,4,0,6,7,0,8,2] [9] [] t104092 = true := by
  decide +kernel
def t104091 : CertTree := (.advance 5 7 t143478)
theorem t104091_ok : checkTreeNode 11 72 10 [7,8,1,0,0,6,4,0,2,3] [] [] t104091 = true := by
  dsimp only [t104091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143478_ok]
  decide +kernel
def t104090 : CertTree := (.conflictDup 4 6 7 10)
theorem t104090_ok : checkTreeNode 11 72 10 [7,0,1,0,6,8,4,9,2,3] [] [] t104090 = true := by
  decide +kernel
def t104089 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104089_ok : checkTreeNode 11 72 10 [7,0,1,9,6,8,4,0,2,3] [] [] t104089 = true := by
  decide +kernel
def t104088 : CertTree := (.advance 1 3 t143477)
theorem t104088_ok : checkTreeNode 11 72 10 [7,9,1,0,6,8,4,0,2,3] [] [] t104088 = true := by
  dsimp only [t104088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143477_ok]
  decide +kernel
def t104087 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104087_ok : checkTreeNode 11 72 10 [7,0,1,0,6,8,4,0,2,3] [9] [] t104087 = true := by
  decide +kernel
def t104086 : CertTree := (.branch false t143473 [(3,t143474),(5,t143475),(7,t143476)])
theorem t104086_ok : checkTreeNode 11 72 10 [7,8,1,0,6,0,4,0,2,3] [] [] t104086 = true := by
  dsimp only [t104086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143473_ok,t143474_ok,t143475_ok,t143476_ok]
  decide +kernel
def t104085 : CertTree := (.conflictDup 5 7 7 9)
theorem t104085_ok : checkTreeNode 11 72 10 [6,0,1,0,8,7,4,9,2,3] [] [] t104085 = true := by
  decide +kernel
def t104084 : CertTree := (.dual 25 [(1,p 0x2a520e29061a2082),(2,p 0x2a520e2506122082)] [])
theorem t104084_ok : checkTreeNode 11 72 10 [6,0,1,9,8,7,4,0,2,3] [] [] t104084 = true := by
  decide +kernel
def t104083 : CertTree := (.conflictDup 0 2 4 6)
theorem t104083_ok : checkTreeNode 11 72 10 [6,9,1,0,8,7,4,0,2,3] [] [] t104083 = true := by
  decide +kernel
def t104082 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104082_ok : checkTreeNode 11 72 10 [6,0,1,0,8,7,4,0,2,3] [9] [] t104082 = true := by
  decide +kernel
def t104081 : CertTree := (.branch false t143469 [(3,t143470),(4,t143471),(7,t143472)])
theorem t104081_ok : checkTreeNode 11 72 10 [6,8,1,0,0,7,4,0,2,3] [] [] t104081 = true := by
  dsimp only [t104081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143469_ok,t143470_ok,t143471_ok,t143472_ok]
  decide +kernel
def t104080 : CertTree := (.conflictDup 4 6 6 9)
theorem t104080_ok : checkTreeNode 11 72 10 [6,0,1,0,7,8,4,9,2,3] [] [] t104080 = true := by
  decide +kernel
def t104079 : CertTree := (.dual 25 [(1,p 0x2a520e29061a2082),(2,p 0x2a520e2506122082)] [])
theorem t104079_ok : checkTreeNode 11 72 10 [6,0,1,9,7,8,4,0,2,3] [] [] t104079 = true := by
  decide +kernel
def t104078 : CertTree := (.conflictDup 0 2 4 6)
theorem t104078_ok : checkTreeNode 11 72 10 [6,9,1,0,7,8,4,0,2,3] [] [] t104078 = true := by
  decide +kernel
def t104077 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104077_ok : checkTreeNode 11 72 10 [6,0,1,0,7,8,4,0,2,3] [9] [] t104077 = true := by
  decide +kernel
def t104076 : CertTree := (.branch false t143465 [(3,t143466),(5,t143467),(7,t143468)])
theorem t104076_ok : checkTreeNode 11 72 10 [6,8,1,0,7,0,4,0,2,3] [] [] t104076 = true := by
  dsimp only [t104076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143465_ok,t143466_ok,t143467_ok,t143468_ok]
  decide +kernel
def t104075 : CertTree := (.conflictDup 0 3 7 10)
theorem t104075_ok : checkTreeNode 11 72 10 [6,7,1,0,0,0,4,9,2,3] [] [] t104075 = true := by
  decide +kernel
def t104074 : CertTree := (.conflictDup 0 2 5 7)
theorem t104074_ok : checkTreeNode 11 72 10 [6,7,1,0,0,9,4,0,2,3] [] [] t104074 = true := by
  decide +kernel
def t104073 : CertTree := (.branch false t143461 [(3,t143462),(5,t143463),(7,t143464)])
theorem t104073_ok : checkTreeNode 11 72 10 [6,7,1,0,9,0,4,0,2,3] [] [] t104073 = true := by
  dsimp only [t104073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143461_ok,t143462_ok,t143463_ok,t143464_ok]
  decide +kernel
def t104072 : CertTree := (.dual 5 [(1,p 0xa92838f3452902946),(1,p 0x1a294a),(1,p 0x318c)] [])
theorem t104072_ok : checkTreeNode 11 72 10 [6,7,1,9,0,0,4,0,2,3] [] [] t104072 = true := by
  decide +kernel
def t104071 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t104071_ok : checkTreeNode 11 72 10 [6,7,1,0,0,0,4,0,2,3] [9] [] t104071 = true := by
  decide +kernel
def t65071 : CertTree := (.branch false t104107 [(1,t104108),(4,t104109),(5,t104110),(7,t104111)])
theorem t65071_ok : checkTreeNode 11 72 9 [3,0,1,4,0,0,7,0,6,2] [] [] t65071 = true := by
  dsimp only [t65071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104107_ok,t104108_ok,t104109_ok,t104110_ok,t104111_ok]
  decide +kernel
def t65070 : CertTree := (.branch false t104102 [(1,t104103),(4,t104104),(6,t104105),(7,t104106)])
theorem t65070_ok : checkTreeNode 11 72 9 [3,0,1,4,0,7,0,0,6,2] [] [] t65070 = true := by
  dsimp only [t65070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104102_ok,t104103_ok,t104104_ok,t104105_ok,t104106_ok]
  decide +kernel
def t65069 : CertTree := (.dual 10002 [(1111,p 0x89e314818a3122082),(556,p 0x89a294814a3122082)] [])
theorem t65069_ok : checkTreeNode 11 72 9 [3,0,1,4,0,0,6,8,7,2] [] [] t65069 = true := by
  decide +kernel
def t65068 : CertTree := (.advance 8 10 t104101)
theorem t65068_ok : checkTreeNode 11 72 9 [3,0,1,4,0,8,6,0,7,2] [] [] t65068 = true := by
  dsimp only [t65068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104101_ok]
  decide +kernel
def t65067 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t65067_ok : checkTreeNode 11 72 9 [3,0,1,4,8,0,6,0,7,2] [] [] t65067 = true := by
  decide +kernel
def t65066 : CertTree := (.conflictDup 1 3 8 10)
theorem t65066_ok : checkTreeNode 11 72 9 [3,8,1,4,0,0,6,0,7,2] [] [] t65066 = true := by
  decide +kernel
def t65065 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65065_ok : checkTreeNode 11 72 9 [3,0,1,4,0,0,6,0,7,2] [8] [] t65065 = true := by
  decide +kernel
def t65064 : CertTree := (.branch false t104097 [(1,t104098),(4,t104099),(7,t104100)])
theorem t65064_ok : checkTreeNode 11 72 9 [3,0,1,4,0,7,6,0,8,2] [] [] t65064 = true := by
  dsimp only [t65064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104097_ok,t104098_ok,t104099_ok,t104100_ok]
  decide +kernel
def t65063 : CertTree := (.dual 10002 [(1111,p 0x2a525029271e314818a3122082),(556,p 0x2a525029271a294814a3122082)] [])
theorem t65063_ok : checkTreeNode 11 72 9 [3,0,1,4,0,7,6,8,0,2] [] [] t65063 = true := by
  decide +kernel
def t65062 : CertTree := (.conflictDup 2 5 5 7)
theorem t65062_ok : checkTreeNode 11 72 9 [3,0,1,4,8,7,6,0,0,2] [] [] t65062 = true := by
  decide +kernel
def t65061 : CertTree := (.conflictDup 1 4 5 7)
theorem t65061_ok : checkTreeNode 11 72 9 [3,8,1,4,0,7,6,0,0,2] [] [] t65061 = true := by
  decide +kernel
def t65060 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t65060_ok : checkTreeNode 11 72 9 [3,0,1,4,0,7,6,0,0,2] [8] [] t65060 = true := by
  decide +kernel
def t65059 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t65059_ok : checkTreeNode 11 72 9 [3,0,1,4,0,6,0,8,7,2] [] [] t65059 = true := by
  decide +kernel
def t65058 : CertTree := (.advance 8 10 t104096)
theorem t65058_ok : checkTreeNode 11 72 9 [3,0,1,4,0,6,8,0,7,2] [] [] t65058 = true := by
  dsimp only [t65058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104096_ok]
  decide +kernel
def t65057 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t65057_ok : checkTreeNode 11 72 9 [3,0,1,4,8,6,0,0,7,2] [] [] t65057 = true := by
  decide +kernel
def t65056 : CertTree := (.conflictDup 1 3 8 10)
theorem t65056_ok : checkTreeNode 11 72 9 [3,8,1,4,0,6,0,0,7,2] [] [] t65056 = true := by
  decide +kernel
def t65055 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65055_ok : checkTreeNode 11 72 9 [3,0,1,4,0,6,0,0,7,2] [8] [] t65055 = true := by
  decide +kernel
def t65054 : CertTree := (.branch false t104092 [(1,t104093),(4,t104094),(7,t104095)])
theorem t65054_ok : checkTreeNode 11 72 9 [3,0,1,4,0,6,7,0,8,2] [] [] t65054 = true := by
  dsimp only [t65054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104092_ok,t104093_ok,t104094_ok,t104095_ok]
  decide +kernel
def t65053 : CertTree := (.dual 10002 [(1111,p 0x2a525029271e314818a3122082),(556,p 0x2a525029271a294814a3122082)] [])
theorem t65053_ok : checkTreeNode 11 72 9 [3,0,1,4,0,6,7,8,0,2] [] [] t65053 = true := by
  decide +kernel
def t65052 : CertTree := (.conflictDup 2 5 5 7)
theorem t65052_ok : checkTreeNode 11 72 9 [3,0,1,4,8,6,7,0,0,2] [] [] t65052 = true := by
  decide +kernel
def t65051 : CertTree := (.conflictDup 1 4 5 7)
theorem t65051_ok : checkTreeNode 11 72 9 [3,8,1,4,0,6,7,0,0,2] [] [] t65051 = true := by
  decide +kernel
def t65050 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t65050_ok : checkTreeNode 11 72 9 [3,0,1,4,0,6,7,0,0,2] [8] [] t65050 = true := by
  decide +kernel
def t65049 : CertTree := (.conflictDup 5 7 7 9)
theorem t65049_ok : checkTreeNode 11 72 9 [7,0,1,0,0,6,4,8,2,3] [] [] t65049 = true := by
  decide +kernel
def t65048 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t65048_ok : checkTreeNode 11 72 9 [7,0,1,0,8,6,4,0,2,3] [] [] t65048 = true := by
  decide +kernel
def t65047 : CertTree := (.dual 50 [(2,p 0x2a520e29061e39481ca31a2082),(4,p 0x2a520e25061e314818a3122082),(5,p 0x1884)] [])
theorem t65047_ok : checkTreeNode 11 72 9 [7,0,1,8,0,6,4,0,2,3] [] [] t65047 = true := by
  decide +kernel
def t65046 : CertTree := (.advance 1 3 t104091)
theorem t65046_ok : checkTreeNode 11 72 9 [7,8,1,0,0,6,4,0,2,3] [] [] t65046 = true := by
  dsimp only [t65046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104091_ok]
  decide +kernel
def t65045 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65045_ok : checkTreeNode 11 72 9 [7,0,1,0,0,6,4,0,2,3] [8] [] t65045 = true := by
  decide +kernel
def t65044 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65044_ok : checkTreeNode 11 72 9 [7,0,1,0,6,0,4,8,2,3] [] [] t65044 = true := by
  decide +kernel
def t65043 : CertTree := (.branch false t104087 [(1,t104088),(3,t104089),(7,t104090)])
theorem t65043_ok : checkTreeNode 11 72 9 [7,0,1,0,6,8,4,0,2,3] [] [] t65043 = true := by
  dsimp only [t65043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104087_ok,t104088_ok,t104089_ok,t104090_ok]
  decide +kernel
def t65042 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t65042_ok : checkTreeNode 11 72 9 [7,0,1,8,6,0,4,0,2,3] [] [] t65042 = true := by
  decide +kernel
def t65041 : CertTree := (.advance 1 3 t104086)
theorem t65041_ok : checkTreeNode 11 72 9 [7,8,1,0,6,0,4,0,2,3] [] [] t65041 = true := by
  dsimp only [t65041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104086_ok]
  decide +kernel
def t65040 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65040_ok : checkTreeNode 11 72 9 [7,0,1,0,6,0,4,0,2,3] [8] [] t65040 = true := by
  decide +kernel
def t65039 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t65039_ok : checkTreeNode 11 72 9 [6,0,1,0,0,7,4,8,2,3] [] [] t65039 = true := by
  decide +kernel
def t65038 : CertTree := (.branch false t104082 [(1,t104083),(3,t104084),(7,t104085)])
theorem t65038_ok : checkTreeNode 11 72 9 [6,0,1,0,8,7,4,0,2,3] [] [] t65038 = true := by
  dsimp only [t65038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104082_ok,t104083_ok,t104084_ok,t104085_ok]
  decide +kernel
def t65037 : CertTree := (.dual 50 [(2,p 0x2a520e29061e39481ca31a2082),(4,p 0x2a520e25061e314818a3122082),(5,p 0x1884)] [])
theorem t65037_ok : checkTreeNode 11 72 9 [6,0,1,8,0,7,4,0,2,3] [] [] t65037 = true := by
  decide +kernel
def t65036 : CertTree := (.advance 1 3 t104081)
theorem t65036_ok : checkTreeNode 11 72 9 [6,8,1,0,0,7,4,0,2,3] [] [] t65036 = true := by
  dsimp only [t65036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104081_ok]
  decide +kernel
def t65035 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65035_ok : checkTreeNode 11 72 9 [6,0,1,0,0,7,4,0,2,3] [8] [] t65035 = true := by
  decide +kernel
def t65034 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65034_ok : checkTreeNode 11 72 9 [6,0,1,0,7,0,4,8,2,3] [] [] t65034 = true := by
  decide +kernel
def t65033 : CertTree := (.branch false t104077 [(1,t104078),(3,t104079),(7,t104080)])
theorem t65033_ok : checkTreeNode 11 72 9 [6,0,1,0,7,8,4,0,2,3] [] [] t65033 = true := by
  dsimp only [t65033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104077_ok,t104078_ok,t104079_ok,t104080_ok]
  decide +kernel
def t65032 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t65032_ok : checkTreeNode 11 72 9 [6,0,1,8,7,0,4,0,2,3] [] [] t65032 = true := by
  decide +kernel
def t65031 : CertTree := (.advance 1 3 t104076)
theorem t65031_ok : checkTreeNode 11 72 9 [6,8,1,0,7,0,4,0,2,3] [] [] t65031 = true := by
  dsimp only [t65031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104076_ok]
  decide +kernel
def t65030 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65030_ok : checkTreeNode 11 72 9 [6,0,1,0,7,0,4,0,2,3] [8] [] t65030 = true := by
  decide +kernel
def t65029 : CertTree := (.branch false t104071 [(3,t104072),(4,t104073),(5,t104074),(7,t104075)])
theorem t65029_ok : checkTreeNode 11 72 9 [6,7,1,0,0,0,4,0,2,3] [] [] t65029 = true := by
  dsimp only [t65029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104071_ok,t104072_ok,t104073_ok,t104074_ok,t104075_ok]
  decide +kernel
def t34060 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t34060_ok : checkTreeNode 11 72 8 [3,0,1,4,0,0,0,7,6,2] [] [] t34060 = true := by
  decide +kernel
def t34059 : CertTree := (.advance 8 10 t65071)
theorem t34059_ok : checkTreeNode 11 72 8 [3,0,1,4,0,0,7,0,6,2] [] [] t34059 = true := by
  dsimp only [t34059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65071_ok]
  decide +kernel
def t34058 : CertTree := (.advance 8 10 t65070)
theorem t34058_ok : checkTreeNode 11 72 8 [3,0,1,4,0,7,0,0,6,2] [] [] t34058 = true := by
  dsimp only [t34058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65070_ok]
  decide +kernel
def t34057 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t34057_ok : checkTreeNode 11 72 8 [3,0,1,4,7,0,0,0,6,2] [] [] t34057 = true := by
  decide +kernel
def t34056 : CertTree := (.conflictDup 1 3 8 10)
theorem t34056_ok : checkTreeNode 11 72 8 [3,7,1,4,0,0,0,0,6,2] [] [] t34056 = true := by
  decide +kernel
def t34055 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t34055_ok : checkTreeNode 11 72 8 [3,0,1,4,0,0,0,0,6,2] [7] [] t34055 = true := by
  decide +kernel
def t34054 : CertTree := (.branch false t65065 [(1,t65066),(4,t65067),(5,t65068),(7,t65069)])
theorem t34054_ok : checkTreeNode 11 72 8 [3,0,1,4,0,0,6,0,7,2] [] [] t34054 = true := by
  dsimp only [t34054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65065_ok,t65066_ok,t65067_ok,t65068_ok,t65069_ok]
  decide +kernel
def t34053 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t34053_ok : checkTreeNode 11 72 8 [3,0,1,4,0,0,6,7,0,2] [] [] t34053 = true := by
  decide +kernel
def t34052 : CertTree := (.branch false t65060 [(1,t65061),(4,t65062),(7,t65063),(8,t65064)])
theorem t34052_ok : checkTreeNode 11 72 8 [3,0,1,4,0,7,6,0,0,2] [] [] t34052 = true := by
  dsimp only [t34052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65060_ok,t65061_ok,t65062_ok,t65063_ok,t65064_ok]
  decide +kernel
def t34051 : CertTree := (.dual 9999 [(385,p 0xaaa520e44731439881cc3162882),(769,p 0x555290722398a18c4122082),(384,p 0x55525071e398a18c4122082)] [])
theorem t34051_ok : checkTreeNode 11 72 8 [3,0,1,4,7,0,6,0,0,2] [] [] t34051 = true := by
  decide +kernel
def t34050 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t34050_ok : checkTreeNode 11 72 8 [3,7,1,4,0,0,6,0,0,2] [] [] t34050 = true := by
  decide +kernel
def t34049 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t34049_ok : checkTreeNode 11 72 8 [3,0,1,4,0,0,6,0,0,2] [7] [] t34049 = true := by
  decide +kernel
def t34048 : CertTree := (.branch false t65055 [(1,t65056),(4,t65057),(6,t65058),(7,t65059)])
theorem t34048_ok : checkTreeNode 11 72 8 [3,0,1,4,0,6,0,0,7,2] [] [] t34048 = true := by
  dsimp only [t34048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65055_ok,t65056_ok,t65057_ok,t65058_ok,t65059_ok]
  decide +kernel
def t34047 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314818a3122082)] [])
theorem t34047_ok : checkTreeNode 11 72 8 [3,0,1,4,0,6,0,7,0,2] [] [] t34047 = true := by
  decide +kernel
def t34046 : CertTree := (.branch false t65050 [(1,t65051),(4,t65052),(7,t65053),(8,t65054)])
theorem t34046_ok : checkTreeNode 11 72 8 [3,0,1,4,0,6,7,0,0,2] [] [] t34046 = true := by
  dsimp only [t34046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65050_ok,t65051_ok,t65052_ok,t65053_ok,t65054_ok]
  decide +kernel
def t34045 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34045_ok : checkTreeNode 11 72 8 [3,0,1,4,7,6,0,0,0,2] [] [] t34045 = true := by
  decide +kernel
def t34044 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34044_ok : checkTreeNode 11 72 8 [3,7,1,4,0,6,0,0,0,2] [] [] t34044 = true := by
  decide +kernel
def t34043 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t34043_ok : checkTreeNode 11 72 8 [3,0,1,4,0,6,0,0,0,2] [7] [] t34043 = true := by
  decide +kernel
def t34042 : CertTree := (.dual 30 [(1,p 0x89e31062cb),(2,p 0x79a2906249),(2,p 0x1a29081c7),(1,p 0x162108145),(9,p 0x3)] [])
theorem t34042_ok : checkTreeNode 11 72 8 [0,0,1,0,0,6,4,7,2,3] [] [] t34042 = true := by
  decide +kernel
def t34041 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34041_ok : checkTreeNode 11 72 8 [0,0,1,0,7,6,4,0,2,3] [] [] t34041 = true := by
  decide +kernel
def t34040 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729029462c9),(666,p 0x54a41c420c3c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t34040_ok : checkTreeNode 11 72 8 [0,0,1,7,0,6,4,0,2,3] [] [] t34040 = true := by
  decide +kernel
def t34039 : CertTree := (.dual 10004 [(385,p 0x54a41c520c54f1c830c4109),(769,p 0x54a41c420c3cd1483084109),(5384,p 0x3)] [])
theorem t34039_ok : checkTreeNode 11 72 8 [0,7,1,0,0,6,4,0,2,3] [] [] t34039 = true := by
  decide +kernel
def t34038 : CertTree := (.branch false t65045 [(1,t65046),(3,t65047),(4,t65048),(7,t65049)])
theorem t34038_ok : checkTreeNode 11 72 8 [7,0,1,0,0,6,4,0,2,3] [] [] t34038 = true := by
  dsimp only [t34038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65045_ok,t65046_ok,t65047_ok,t65048_ok,t65049_ok]
  decide +kernel
def t34037 : CertTree := (.dual 30 [(1,p 0xa94838a41889e31062cb),(2,p 0xa94838841879a2906249),(2,p 0x29081a29081c7),(1,p 0x162108145),(9,p 0x3)] [])
theorem t34037_ok : checkTreeNode 11 72 8 [0,0,1,0,0,6,4,0,2,3] [7] [] t34037 = true := by
  decide +kernel
def t34036 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34036_ok : checkTreeNode 11 72 8 [0,0,1,0,6,0,4,7,2,3] [] [] t34036 = true := by
  decide +kernel
def t34035 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34035_ok : checkTreeNode 11 72 8 [0,0,1,0,6,7,4,0,2,3] [] [] t34035 = true := by
  decide +kernel
def t34034 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731031862cb),(2,p 0x2a520e4473143188249),(2,p 0x29081e318a1c7),(1,p 0x318c145),(9,p 0x3)] [])
theorem t34034_ok : checkTreeNode 11 72 8 [0,0,1,7,6,0,4,0,2,3] [] [] t34034 = true := by
  decide +kernel
def t34033 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34033_ok : checkTreeNode 11 72 8 [0,7,1,0,6,0,4,0,2,3] [] [] t34033 = true := by
  decide +kernel
def t34032 : CertTree := (.branch false t65040 [(1,t65041),(3,t65042),(5,t65043),(7,t65044)])
theorem t34032_ok : checkTreeNode 11 72 8 [7,0,1,0,6,0,4,0,2,3] [] [] t34032 = true := by
  dsimp only [t34032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65040_ok,t65041_ok,t65042_ok,t65043_ok,t65044_ok]
  decide +kernel
def t34031 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34031_ok : checkTreeNode 11 72 8 [0,0,1,0,6,0,4,0,2,3] [7] [] t34031 = true := by
  decide +kernel
def t34030 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t34030_ok : checkTreeNode 11 72 8 [6,0,1,0,0,0,4,7,2,3] [] [] t34030 = true := by
  decide +kernel
def t34029 : CertTree := (.branch false t65035 [(1,t65036),(3,t65037),(4,t65038),(7,t65039)])
theorem t34029_ok : checkTreeNode 11 72 8 [6,0,1,0,0,7,4,0,2,3] [] [] t34029 = true := by
  dsimp only [t34029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65035_ok,t65036_ok,t65037_ok,t65038_ok,t65039_ok]
  decide +kernel
def t34028 : CertTree := (.branch false t65030 [(1,t65031),(3,t65032),(5,t65033),(7,t65034)])
theorem t34028_ok : checkTreeNode 11 72 8 [6,0,1,0,7,0,4,0,2,3] [] [] t34028 = true := by
  dsimp only [t34028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65030_ok,t65031_ok,t65032_ok,t65033_ok,t65034_ok]
  decide +kernel
def t34027 : CertTree := (.dual 9997 [(116,p 0x54a41ca9e39481ca3162882),(349,p 0x54a41ca9e39481ca3162082),(116,p 0x54a41c99e39481ca3162082),(814,p 0x54a41c79e294814a3122082),(465,p 0x63181884)] [])
theorem t34027_ok : checkTreeNode 11 72 8 [6,0,1,7,0,0,4,0,2,3] [] [] t34027 = true := by
  decide +kernel
def t34026 : CertTree := (.advance 1 3 t65029)
theorem t34026_ok : checkTreeNode 11 72 8 [6,7,1,0,0,0,4,0,2,3] [] [] t34026 = true := by
  dsimp only [t34026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65029_ok]
  decide +kernel
def t34025 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34025_ok : checkTreeNode 11 72 8 [6,0,1,0,0,0,4,0,2,3] [7] [] t34025 = true := by
  decide +kernel
def t15086 : CertTree := (.branch false t34055 [(1,t34056),(4,t34057),(5,t34058),(6,t34059),(7,t34060)])
theorem t15086_ok : checkTreeNode 11 72 7 [3,0,1,4,0,0,0,0,6,2] [] [] t15086 = true := by
  dsimp only [t15086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34055_ok,t34056_ok,t34057_ok,t34058_ok,t34059_ok,t34060_ok]
  decide +kernel
def t15085 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t15085_ok : checkTreeNode 11 72 7 [3,0,1,4,0,0,0,6,0,2] [] [] t15085 = true := by
  decide +kernel
def t15084 : CertTree := (.branch false t34049 [(1,t34050),(4,t34051),(5,t34052),(7,t34053),(8,t34054)])
theorem t15084_ok : checkTreeNode 11 72 7 [3,0,1,4,0,0,6,0,0,2] [] [] t15084 = true := by
  dsimp only [t15084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34049_ok,t34050_ok,t34051_ok,t34052_ok,t34053_ok,t34054_ok]
  decide +kernel
def t15083 : CertTree := (.branch false t34043 [(1,t34044),(4,t34045),(6,t34046),(7,t34047),(8,t34048)])
theorem t15083_ok : checkTreeNode 11 72 7 [3,0,1,4,0,6,0,0,0,2] [] [] t15083 = true := by
  dsimp only [t15083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34043_ok,t34044_ok,t34045_ok,t34046_ok,t34047_ok,t34048_ok]
  decide +kernel
def t15082 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t15082_ok : checkTreeNode 11 72 7 [3,0,1,4,6,0,0,0,0,2] [] [] t15082 = true := by
  decide +kernel
def t15081 : CertTree := (.dual 10001 [(1429,p 0x55544f1cc50a520528c2944),(2142,p 0x2a89e318c),(2143,p 0x89e318c)] [])
theorem t15081_ok : checkTreeNode 11 72 7 [3,6,1,4,0,0,0,0,0,2] [] [] t15081 = true := by
  decide +kernel
def t15080 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t15080_ok : checkTreeNode 11 72 7 [3,0,1,4,0,0,0,0,0,2] [6] [] t15080 = true := by
  decide +kernel
def t15079 : CertTree := (.dual 30 [(1,p 0x2a89e31062cb),(2,p 0x2279a2906249),(2,p 0x79a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t15079_ok : checkTreeNode 11 72 7 [0,0,1,0,0,0,4,6,2,3] [] [] t15079 = true := by
  decide +kernel
def t15078 : CertTree := (.branch false t34037 [(0,t34038),(1,t34039),(3,t34040),(4,t34041),(7,t34042)])
theorem t15078_ok : checkTreeNode 11 72 7 [0,0,1,0,0,6,4,0,2,3] [] [] t15078 = true := by
  dsimp only [t15078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34037_ok,t34038_ok,t34039_ok,t34040_ok,t34041_ok,t34042_ok]
  decide +kernel
def t15077 : CertTree := (.branch false t34031 [(0,t34032),(1,t34033),(3,t34034),(5,t34035),(7,t34036)])
theorem t15077_ok : checkTreeNode 11 72 7 [0,0,1,0,6,0,4,0,2,3] [] [] t15077 = true := by
  dsimp only [t15077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34031_ok,t34032_ok,t34033_ok,t34034_ok,t34035_ok,t34036_ok]
  decide +kernel
def t15076 : CertTree := (.dual 9999 [(667,p 0xa9483933c729029462c9),(666,p 0xa9483913c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t15076_ok : checkTreeNode 11 72 7 [0,0,1,6,0,0,4,0,2,3] [] [] t15076 = true := by
  decide +kernel
def t15075 : CertTree := (.dual 10002 [(1667,p 0xa94838f3cb1483084109),(1666,p 0x68a5283),(1667,p 0xc6303)] [])
theorem t15075_ok : checkTreeNode 11 72 7 [0,6,1,0,0,0,4,0,2,3] [] [] t15075 = true := by
  decide +kernel
def t15074 : CertTree := (.branch false t34025 [(1,t34026),(3,t34027),(4,t34028),(5,t34029),(7,t34030)])
theorem t15074_ok : checkTreeNode 11 72 7 [6,0,1,0,0,0,4,0,2,3] [] [] t15074 = true := by
  dsimp only [t15074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34025_ok,t34026_ok,t34027_ok,t34028_ok,t34029_ok,t34030_ok]
  decide +kernel
def t15073 : CertTree := (.dual 30 [(1,p 0x1529072a89e31062cb),(2,p 0x1529072279a2906249),(2,p 0xa42079a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t15073_ok : checkTreeNode 11 72 7 [0,0,1,0,0,0,4,0,2,3] [6] [] t15073 = true := by
  decide +kernel
def t5136 : CertTree := (.branch false t15080 [(1,t15081),(4,t15082),(5,t15083),(6,t15084),(7,t15085),(8,t15086)])
theorem t5136_ok : checkTreeNode 11 72 6 [3,0,1,4,0,0,0,0,0,2] [] [] t5136 = true := by
  dsimp only [t5136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15080_ok,t15081_ok,t15082_ok,t15083_ok,t15084_ok,t15085_ok,t15086_ok]
  decide +kernel
def t5135 : CertTree := (.branch false t15073 [(0,t15074),(1,t15075),(3,t15076),(4,t15077),(5,t15078),(7,t15079)])
theorem t5135_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,4,0,2,3] [] [] t5135 = true := by
  dsimp only [t5135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15073_ok,t15074_ok,t15075_ok,t15076_ok,t15077_ok,t15078_ok,t15079_ok]
  decide +kernel
def t1362 : CertTree := (.advance 2 4 t5136)
theorem t1362_ok : checkTreeNode 11 72 5 [3,0,1,4,0,0,0,0,0,2] [] [] t1362 = true := by
  dsimp only [t1362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5136_ok]
  decide +kernel
def t1361 : CertTree := (.dual 2 [(1,p 0xaa279a5922106),(1,p 0x2279a294a)] [])
theorem t1361_ok : checkTreeNode 11 72 5 [3,4,1,0,0,0,0,0,0,2] [] [] t1361 = true := by
  decide +kernel
def t1360 : CertTree := (.dual 30 [(1,p 0x55555544f1883162882),(2,p 0x5555513cd1483122082),(2,p 0x1554f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t1360_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,0,0,0,2] [4] [] t1360 = true := by
  decide +kernel
def t1359 : CertTree := (.dual 10002 [(417,p 0xaa669a3106249),(625,p 0xaa269629061c7),(833,p 0x99a69629061c7),(417,p 0x89a69221061c7),(833,p 0x68a5283),(1250,p 0xc6303)] [])
theorem t1359_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,0,4,2,3] [] [] t1359 = true := by
  decide +kernel
def t1358 : CertTree := (.advance 8 10 t5135)
theorem t1358_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,4,0,2,3] [] [] t1358 = true := by
  dsimp only [t1358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5135_ok]
  decide +kernel
end Pure11L72
