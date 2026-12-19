import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t196517 : CertTree := (.conflictDup 3 5 8 11)
theorem t196517_ok : checkTreeNode 12 85 14 [1,10,5,12,9,0,4,3,13,6,2] [] [] t196517 = true := by
  decide +kernel
def t196516 : CertTree := (.conflictDup 2 4 5 7)
theorem t196516_ok : checkTreeNode 12 85 14 [1,10,5,12,9,13,4,3,0,6,2] [] [] t196516 = true := by
  decide +kernel
def t196515 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196515_ok : checkTreeNode 12 85 14 [1,10,5,12,9,0,4,3,0,6,2] [13] [] t196515 = true := by
  decide +kernel
def t196514 : CertTree := (.conflictDup 3 5 8 11)
theorem t196514_ok : checkTreeNode 12 85 14 [1,10,5,9,12,0,4,3,13,6,2] [] [] t196514 = true := by
  decide +kernel
def t196513 : CertTree := (.conflictDup 0 4 4 6)
theorem t196513_ok : checkTreeNode 12 85 14 [1,10,5,9,12,13,4,3,0,6,2] [] [] t196513 = true := by
  decide +kernel
def t196512 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196512_ok : checkTreeNode 12 85 14 [1,10,5,9,12,0,4,3,0,6,2] [13] [] t196512 = true := by
  decide +kernel
def t196511 : CertTree := (.conflictDup 5 8 8 10)
theorem t196511_ok : checkTreeNode 12 85 14 [1,9,5,0,11,12,4,3,13,6,2] [] [] t196511 = true := by
  decide +kernel
def t196510 : CertTree := (.conflictDup 1 4 4 7)
theorem t196510_ok : checkTreeNode 12 85 14 [1,9,5,13,11,12,4,3,0,6,2] [] [] t196510 = true := by
  decide +kernel
def t196509 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196509_ok : checkTreeNode 12 85 14 [1,9,5,0,11,12,4,3,0,6,2] [13] [] t196509 = true := by
  decide +kernel
def t196508 : CertTree := (.conflictDup 2 5 6 11)
theorem t196508_ok : checkTreeNode 12 85 14 [1,9,5,12,11,0,4,3,13,6,2] [] [] t196508 = true := by
  decide +kernel
def t196507 : CertTree := (.conflictDup 2 4 5 7)
theorem t196507_ok : checkTreeNode 12 85 14 [1,9,5,12,11,13,4,3,0,6,2] [] [] t196507 = true := by
  decide +kernel
def t196506 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196506_ok : checkTreeNode 12 85 14 [1,9,5,12,11,0,4,3,0,6,2] [13] [] t196506 = true := by
  decide +kernel
def t196505 : CertTree := (.conflictDup 2 4 7 9)
theorem t196505_ok : checkTreeNode 12 85 14 [1,9,5,11,12,0,4,3,13,6,2] [] [] t196505 = true := by
  decide +kernel
def t196504 : CertTree := (.conflictDup 1 4 4 6)
theorem t196504_ok : checkTreeNode 12 85 14 [1,9,5,11,12,13,4,3,0,6,2] [] [] t196504 = true := by
  decide +kernel
def t196503 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196503_ok : checkTreeNode 12 85 14 [1,9,5,11,12,0,4,3,0,6,2] [13] [] t196503 = true := by
  decide +kernel
def t176388 : CertTree := (.conflictDup 1 3 7 9)
theorem t176388_ok : checkTreeNode 12 85 13 [1,10,5,0,9,0,4,3,12,6,2] [] [] t176388 = true := by
  decide +kernel
def t176387 : CertTree := (.conflictDup 0 3 5 7)
theorem t176387_ok : checkTreeNode 12 85 13 [1,10,5,0,9,12,4,3,0,6,2] [] [] t176387 = true := by
  decide +kernel
def t176386 : CertTree := (.branch false t196515 [(5,t196516),(8,t196517)])
theorem t176386_ok : checkTreeNode 12 85 13 [1,10,5,12,9,0,4,3,0,6,2] [] [] t176386 = true := by
  dsimp only [t176386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196515_ok,t196516_ok,t196517_ok]
  decide +kernel
def t176385 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176385_ok : checkTreeNode 12 85 13 [1,10,5,0,9,0,4,3,0,6,2] [12] [] t176385 = true := by
  decide +kernel
def t176384 : CertTree := (.conflictDup 1 3 7 9)
theorem t176384_ok : checkTreeNode 12 85 13 [1,10,5,9,0,0,4,3,12,6,2] [] [] t176384 = true := by
  decide +kernel
def t176383 : CertTree := (.conflictDup 0 3 5 7)
theorem t176383_ok : checkTreeNode 12 85 13 [1,10,5,9,0,12,4,3,0,6,2] [] [] t176383 = true := by
  decide +kernel
def t176382 : CertTree := (.branch false t196512 [(5,t196513),(8,t196514)])
theorem t176382_ok : checkTreeNode 12 85 13 [1,10,5,9,12,0,4,3,0,6,2] [] [] t176382 = true := by
  dsimp only [t176382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196512_ok,t196513_ok,t196514_ok]
  decide +kernel
def t176381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176381_ok : checkTreeNode 12 85 13 [1,10,5,9,0,0,4,3,0,6,2] [12] [] t176381 = true := by
  decide +kernel
def t176380 : CertTree := (.conflictDup 0 3 7 9)
theorem t176380_ok : checkTreeNode 12 85 13 [1,9,5,0,11,0,4,3,12,6,2] [] [] t176380 = true := by
  decide +kernel
def t176379 : CertTree := (.branch false t196509 [(3,t196510),(8,t196511)])
theorem t176379_ok : checkTreeNode 12 85 13 [1,9,5,0,11,12,4,3,0,6,2] [] [] t176379 = true := by
  dsimp only [t176379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196509_ok,t196510_ok,t196511_ok]
  decide +kernel
def t176378 : CertTree := (.branch false t196506 [(5,t196507),(8,t196508)])
theorem t176378_ok : checkTreeNode 12 85 13 [1,9,5,12,11,0,4,3,0,6,2] [] [] t176378 = true := by
  dsimp only [t176378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196506_ok,t196507_ok,t196508_ok]
  decide +kernel
def t176377 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176377_ok : checkTreeNode 12 85 13 [1,9,5,0,11,0,4,3,0,6,2] [12] [] t176377 = true := by
  decide +kernel
def t176376 : CertTree := (.conflictDup 0 3 7 9)
theorem t176376_ok : checkTreeNode 12 85 13 [1,9,5,11,0,0,4,3,12,6,2] [] [] t176376 = true := by
  decide +kernel
def t176375 : CertTree := (.conflictDup 2 4 5 7)
theorem t176375_ok : checkTreeNode 12 85 13 [1,9,5,11,0,12,4,3,0,6,2] [] [] t176375 = true := by
  decide +kernel
def t176374 : CertTree := (.branch false t196503 [(5,t196504),(8,t196505)])
theorem t176374_ok : checkTreeNode 12 85 13 [1,9,5,11,12,0,4,3,0,6,2] [] [] t176374 = true := by
  dsimp only [t176374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196503_ok,t196504_ok,t196505_ok]
  decide +kernel
def t176373 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176373_ok : checkTreeNode 12 85 13 [1,9,5,11,0,0,4,3,0,6,2] [12] [] t176373 = true := by
  decide +kernel
def t142968 : CertTree := (.branch false t176385 [(3,t176386),(5,t176387),(8,t176388)])
theorem t142968_ok : checkTreeNode 12 85 12 [1,10,5,0,9,0,4,3,0,6,2] [] [] t142968 = true := by
  dsimp only [t142968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176385_ok,t176386_ok,t176387_ok,t176388_ok]
  decide +kernel
def t142967 : CertTree := (.branch false t176381 [(4,t176382),(5,t176383),(8,t176384)])
theorem t142967_ok : checkTreeNode 12 85 12 [1,10,5,9,0,0,4,3,0,6,2] [] [] t142967 = true := by
  dsimp only [t142967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176381_ok,t176382_ok,t176383_ok,t176384_ok]
  decide +kernel
def t142966 : CertTree := (.conflictDup 1 3 7 9)
theorem t142966_ok : checkTreeNode 12 85 12 [1,9,5,0,0,0,4,3,11,6,2] [] [] t142966 = true := by
  decide +kernel
def t142965 : CertTree := (.conflictDup 0 3 5 7)
theorem t142965_ok : checkTreeNode 12 85 12 [1,9,5,0,0,11,4,3,0,6,2] [] [] t142965 = true := by
  decide +kernel
def t142964 : CertTree := (.branch false t176377 [(3,t176378),(5,t176379),(8,t176380)])
theorem t142964_ok : checkTreeNode 12 85 12 [1,9,5,0,11,0,4,3,0,6,2] [] [] t142964 = true := by
  dsimp only [t142964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176377_ok,t176378_ok,t176379_ok,t176380_ok]
  decide +kernel
def t142963 : CertTree := (.branch false t176373 [(4,t176374),(5,t176375),(8,t176376)])
theorem t142963_ok : checkTreeNode 12 85 12 [1,9,5,11,0,0,4,3,0,6,2] [] [] t142963 = true := by
  dsimp only [t142963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176373_ok,t176374_ok,t176375_ok,t176376_ok]
  decide +kernel
def t142962 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t142962_ok : checkTreeNode 12 85 12 [1,9,5,0,0,0,4,3,0,6,2] [11] [] t142962 = true := by
  decide +kernel
def t103818 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103818_ok : checkTreeNode 12 85 11 [1,0,5,0,9,0,4,3,10,6,2] [] [] t103818 = true := by
  decide +kernel
def t103817 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t103817_ok : checkTreeNode 12 85 11 [1,0,5,0,9,10,4,3,0,6,2] [] [] t103817 = true := by
  decide +kernel
def t103816 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t103816_ok : checkTreeNode 12 85 11 [1,0,5,10,9,0,4,3,0,6,2] [] [] t103816 = true := by
  decide +kernel
def t103815 : CertTree := (.advance 0 2 t142968)
theorem t103815_ok : checkTreeNode 12 85 11 [1,10,5,0,9,0,4,3,0,6,2] [] [] t103815 = true := by
  dsimp only [t103815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142968_ok]
  decide +kernel
def t103814 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103814_ok : checkTreeNode 12 85 11 [1,0,5,0,9,0,4,3,0,6,2] [10] [] t103814 = true := by
  decide +kernel
def t103813 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103813_ok : checkTreeNode 12 85 11 [1,0,5,9,0,0,4,3,10,6,2] [] [] t103813 = true := by
  decide +kernel
def t103812 : CertTree := (.conflictDup 2 4 5 7)
theorem t103812_ok : checkTreeNode 12 85 11 [1,0,5,9,0,10,4,3,0,6,2] [] [] t103812 = true := by
  decide +kernel
def t103811 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t103811_ok : checkTreeNode 12 85 11 [1,0,5,9,10,0,4,3,0,6,2] [] [] t103811 = true := by
  decide +kernel
def t103810 : CertTree := (.advance 0 2 t142967)
theorem t103810_ok : checkTreeNode 12 85 11 [1,10,5,9,0,0,4,3,0,6,2] [] [] t103810 = true := by
  dsimp only [t103810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142967_ok]
  decide +kernel
def t103809 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103809_ok : checkTreeNode 12 85 11 [1,0,5,9,0,0,4,3,0,6,2] [10] [] t103809 = true := by
  decide +kernel
def t103808 : CertTree := (.branch false t142962 [(3,t142963),(4,t142964),(5,t142965),(8,t142966)])
theorem t103808_ok : checkTreeNode 12 85 11 [1,9,5,0,0,0,4,3,0,6,2] [] [] t103808 = true := by
  dsimp only [t103808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142962_ok,t142963_ok,t142964_ok,t142965_ok,t142966_ok]
  decide +kernel
def t65912 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t65912_ok : checkTreeNode 12 85 10 [1,0,5,0,0,0,4,3,9,6,2] [] [] t65912 = true := by
  decide +kernel
def t65911 : CertTree := (.dual 9998 [(238,p 0xb96940b49c5a4c4511c83162882),(714,p 0xb96940b49c4a4c44d1483122082),(1905,p 0xb10840a1082)] [])
theorem t65911_ok : checkTreeNode 12 85 10 [1,0,5,0,0,9,4,3,0,6,2] [] [] t65911 = true := by
  decide +kernel
def t65910 : CertTree := (.branch false t103814 [(1,t103815),(3,t103816),(5,t103817),(8,t103818)])
theorem t65910_ok : checkTreeNode 12 85 10 [1,0,5,0,9,0,4,3,0,6,2] [] [] t65910 = true := by
  dsimp only [t65910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103814_ok,t103815_ok,t103816_ok,t103817_ok,t103818_ok]
  decide +kernel
def t65909 : CertTree := (.branch false t103809 [(1,t103810),(4,t103811),(5,t103812),(8,t103813)])
theorem t65909_ok : checkTreeNode 12 85 10 [1,0,5,9,0,0,4,3,0,6,2] [] [] t65909 = true := by
  dsimp only [t65909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103809_ok,t103810_ok,t103811_ok,t103812_ok,t103813_ok]
  decide +kernel
def t65908 : CertTree := (.advance 0 2 t103808)
theorem t65908_ok : checkTreeNode 12 85 10 [1,9,5,0,0,0,4,3,0,6,2] [] [] t65908 = true := by
  dsimp only [t65908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103808_ok]
  decide +kernel
def t65907 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t65907_ok : checkTreeNode 12 85 10 [1,0,5,0,0,0,4,3,0,6,2] [9] [] t65907 = true := by
  decide +kernel
def t35392 : CertTree := (.branch false t65907 [(1,t65908),(3,t65909),(4,t65910),(5,t65911),(8,t65912)])
theorem t35392_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,4,3,0,6,2] [] [] t35392 = true := by
  dsimp only [t35392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65907_ok,t65908_ok,t65909_ok,t65910_ok,t65911_ok,t65912_ok]
  decide +kernel
def t35391 : CertTree := (.dual 40 [(3,p 0xb96940b49c990628f1883162882),(1,p 0xb96940b49c990628d1483122082),(2,p 0x18c60a1082),(3,p 0xa1082)] [])
theorem t35391_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,4,3,0,8,2] [] [] t35391 = true := by
  decide +kernel
def t35390 : CertTree := (.dual 9998 [(526,p 0x172d4916a40b51c990628f1883162882),(181,p 0x172d4916a40b51c990628b1483162882),(115,p 0x172d4916a40b51c990628b1483122082),(181,p 0x172d4916a40b51c890628b1483122082),(148,p 0x2d4a10630910830e1882),(148,p 0xb528418c10840e1882),(543,p 0xb528318c10840a1082),(148,p 0x5a9418c60a1082)] [])
theorem t35390_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,4,3,8,0,2] [] [] t35390 = true := by
  decide +kernel
def t35389 : CertTree := (.dual 10007 [(541,p 0x175cb4a05a4e2d2616929120831a3082),(945,p 0xba64a5010840e1882),(406,p 0x5a9410840a1082)] [])
theorem t35389_ok : checkTreeNode 12 85 9 [1,0,5,0,6,8,4,3,0,0,2] [] [] t35389 = true := by
  decide +kernel
def t35388 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398818c3162882)] [])
theorem t35388_ok : checkTreeNode 12 85 9 [1,0,5,8,6,0,4,3,0,0,2] [] [] t35388 = true := by
  decide +kernel
def t35387 : CertTree := (.dual 9997 [(238,p 0x175cb4a05a4e4c831478c41852082902),(714,p 0x175cb4a05a4e4c831478a41852082902),(238,p 0xba64a504473142108),(1905,p 0x5294)] [])
theorem t35387_ok : checkTreeNode 12 85 9 [1,8,5,0,6,0,4,3,0,0,2] [] [] t35387 = true := by
  decide +kernel
def t35386 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t35386_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,4,3,0,0,2] [8] [] t35386 = true := by
  decide +kernel
def t17925 : CertTree := (.advance 9 11 t35392)
theorem t17925_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,4,3,0,6,2] [] [] t17925 = true := by
  dsimp only [t17925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35392_ok]
  decide +kernel
def t17924 : CertTree := (.branch false t35386 [(1,t35387),(3,t35388),(5,t35389),(8,t35390),(9,t35391)])
theorem t17924_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,4,3,0,0,2] [] [] t17924 = true := by
  dsimp only [t17924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35386_ok,t35387_ok,t35388_ok,t35389_ok,t35390_ok,t35391_ok]
  decide +kernel
def t8403 : CertTree := (.advance 6 8 t17925)
theorem t8403_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,3,0,6,2] [] [] t8403 = true := by
  dsimp only [t8403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17925_ok]
  decide +kernel
def t8402 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t8402_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,3,6,0,2] [] [] t8402 = true := by
  decide +kernel
def t8401 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t8401_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,4,3,0,0,2] [] [] t8401 = true := by
  decide +kernel
def t8400 : CertTree := (.advance 6 8 t17924)
theorem t8400_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,4,3,0,0,2] [] [] t8400 = true := by
  dsimp only [t8400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17924_ok]
  decide +kernel
def t8399 : CertTree := (.dual 9998 [(735,p 0x2eb96940b49c9a2394818a3162882),(441,p 0x175ca4a04a4e44d14a4122082),(148,p 0x16a50f14a50a1082),(441,p 0x16a50d14a50a1082),(147,p 0x5a9418c60a1082)] [])
theorem t8399_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,4,3,0,0,2] [] [] t8399 = true := by
  decide +kernel
def t8398 : CertTree := (.conflictDup 0 2 6 8)
theorem t8398_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,4,3,0,0,2] [] [] t8398 = true := by
  decide +kernel
def t8397 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f1883162882),(1,p 0x5d72d281293913cd1483122082),(2,p 0x2eb9694113cd1083122082),(3,p 0x2e5a523cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t8397_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,3,0,0,2] [6] [] t8397 = true := by
  decide +kernel
def t3174 : CertTree := (.conflictDup 0 2 9 11)
theorem t3174_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,0,3,0,4,2] [] [] t3174 = true := by
  decide +kernel
def t3173 : CertTree := (.dual 48 [(2,p 0x5cb4a0ba689e6962882),(1,p 0x5cb4a09a279a5922082),(2,p 0x5cb4a08a279a4922082),(3,p 0xb4a489e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t3173_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,3,0,4,2] [5] [] t3173 = true := by
  decide +kernel
def t3164 : CertTree := (.conflictDup 6 8 9 11)
theorem t3164_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,3,0,5,2] [] [] t3164 = true := by
  decide +kernel
def t3163 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t3163_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,3,5,0,2] [] [] t3163 = true := by
  decide +kernel
def t3162 : CertTree := (.dual 9998 [(375,p 0x5d72d2816938b4989a279a3082),(312,p 0x5d72d2816938b49889e6922082),(250,p 0x5cb4a469638e1882),(438,p 0x5c94a459238e1882),(187,p 0x1725291238e1882),(438,p 0x5a9410840a1082)] [])
theorem t3162_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,4,3,0,0,2] [] [] t3162 = true := by
  decide +kernel
def t3161 : CertTree := (.dual 10000 [(310,p 0x5d72d2816939324c5226962882),(266,p 0x5d72d2816939324c5225962882),(311,p 0x5d72d2816939320c51e5962882),(55,p 0x5d72d2814939120c51658e1882),(11,p 0x2ea92941120c51638e1882),(78,p 0x2e4a5234631438e1882),(1164,p 0xb52838a1082)] [])
theorem t3161_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,4,3,0,0,2] [] [] t3161 = true := by
  decide +kernel
def t3160 : CertTree := (.dual 10 [(1,p 0x5d72d281693934472905962882),(1,p 0x16a50631838a1082)] [])
theorem t3160_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,4,3,0,0,2] [] [] t3160 = true := by
  decide +kernel
def t3159 : CertTree := (.branch false t8397 [(1,t8398),(3,t8399),(4,t8400),(5,t8401),(8,t8402),(9,t8403)])
theorem t3159_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,4,3,0,0,2] [] [] t3159 = true := by
  dsimp only [t3159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8397_ok,t8398_ok,t8399_ok,t8400_ok,t8401_ok,t8402_ok,t8403_ok]
  decide +kernel
end Pure12L85
