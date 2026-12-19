import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t115920 : CertTree := (.dual 9999 [(714,p 0x2e520e44731458a41852082902),(2143,p 0x890838f18c5122106)] [])
theorem t115920_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,3,0,10,5,2] [] [] t115920 = true := by
  decide +kernel
def t115919 : CertTree := (.conflictDup 0 3 6 8)
theorem t115919_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,3,10,0,5,2] [] [] t115919 = true := by
  decide +kernel
def t115918 : CertTree := (.conflictDup 0 3 5 7)
theorem t115918_ok : checkTreeNode 12 85 11 [4,8,1,0,6,10,3,0,0,5,2] [] [] t115918 = true := by
  decide +kernel
def t115917 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t115917_ok : checkTreeNode 12 85 11 [4,8,1,10,6,0,3,0,0,5,2] [] [] t115917 = true := by
  decide +kernel
def t115916 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t115916_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,3,0,0,5,2] [10] [] t115916 = true := by
  decide +kernel
def t76758 : CertTree := (.branch false t115916 [(3,t115917),(5,t115918),(7,t115919),(8,t115920)])
theorem t76758_ok : checkTreeNode 12 85 10 [4,8,1,0,6,0,3,0,0,5,2] [] [] t76758 = true := by
  dsimp only [t76758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115916_ok,t115917_ok,t115918_ok,t115919_ok,t115920_ok]
  decide +kernel
def t41508 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41508_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,3,0,8,5,2] [] [] t41508 = true := by
  decide +kernel
def t41507 : CertTree := (.dual 9 [(1,p 0xb96940b49c890628d1883162082),(1,p 0x63181884)] [])
theorem t41507_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,3,8,0,5,2] [] [] t41507 = true := by
  decide +kernel
def t41506 : CertTree := (.dual 10004 [(103,p 0xbae5a0e2d0610828f1c831a3082),(412,p 0xbae5a0e2d0610828f1c831a2882),(104,p 0xbae5a0e250610828f1c831a2882),(927,p 0x2e890838910830e1882),(310,p 0x84201884)] [])
theorem t41506_ok : checkTreeNode 12 85 9 [4,0,1,0,6,8,3,0,0,5,2] [] [] t41506 = true := by
  decide +kernel
def t41505 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41505_ok : checkTreeNode 12 85 9 [4,0,1,8,6,0,3,0,0,5,2] [] [] t41505 = true := by
  decide +kernel
def t41504 : CertTree := (.advance 1 3 t76758)
theorem t41504_ok : checkTreeNode 12 85 9 [4,8,1,0,6,0,3,0,0,5,2] [] [] t41504 = true := by
  dsimp only [t41504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76758_ok]
  decide +kernel
def t41503 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41503_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,3,0,0,5,2] [8] [] t41503 = true := by
  decide +kernel
def t20512 : CertTree := (.branch false t41503 [(1,t41504),(3,t41505),(5,t41506),(7,t41507),(8,t41508)])
theorem t20512_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,3,0,0,5,2] [] [] t20512 = true := by
  dsimp only [t20512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41503_ok,t41504_ok,t41505_ok,t41506_ok,t41507_ok,t41508_ok]
  decide +kernel
def t20511 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20511_ok : checkTreeNode 12 85 8 [4,0,1,0,5,0,3,0,7,6,2] [] [] t20511 = true := by
  decide +kernel
def t20510 : CertTree := (.dual 10000 [(217,p 0xb96940b49c990628f1883162882),(761,p 0xb96940b49c990628d1883162882),(218,p 0x12948f18c50e1882),(326,p 0x18c60e1882)] [])
theorem t20510_ok : checkTreeNode 12 85 8 [4,0,1,0,5,0,3,7,0,6,2] [] [] t20510 = true := by
  decide +kernel
def t20509 : CertTree := (.dual 10000 [(588,p 0xbae5a0e2d0610828f1c831a2882),(294,p 0x5d1210710830910830e1882),(294,p 0x2e890838910830e1882),(295,p 0x2a890838910830e1882),(294,p 0xa90840910830e1882)] [])
theorem t20509_ok : checkTreeNode 12 85 8 [4,0,1,0,5,7,3,0,0,6,2] [] [] t20509 = true := by
  decide +kernel
def t20508 : CertTree := (.conflictDup 2 4 9 11)
theorem t20508_ok : checkTreeNode 12 85 8 [4,0,1,7,5,0,3,0,0,6,2] [] [] t20508 = true := by
  decide +kernel
def t20507 : CertTree := (.conflictDup 1 3 9 11)
theorem t20507_ok : checkTreeNode 12 85 8 [4,7,1,0,5,0,3,0,0,6,2] [] [] t20507 = true := by
  decide +kernel
def t20506 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20506_ok : checkTreeNode 12 85 8 [4,0,1,0,5,0,3,0,0,6,2] [7] [] t20506 = true := by
  decide +kernel
def t9518 : CertTree := (.dual 10001 [(714,p 0xb9683913cd1883122082),(715,p 0xa90838f3cb14830e1882),(714,p 0x10840f34910830e1882)] [])
theorem t9518_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,3,0,6,5,2] [] [] t9518 = true := by
  decide +kernel
def t9517 : CertTree := (.dual 10002 [(417,p 0x172d2816939144d1883162882),(833,p 0x172d2812939144b1483122082),(417,p 0x12949134910830e1882)] [])
theorem t9517_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,3,6,0,5,2] [] [] t9517 = true := by
  decide +kernel
def t9516 : CertTree := (.dual 16 [(1,p 0x175cb41c520c44f1c83162882),(1,p 0xba2420e34910830e1882),(1,p 0xaa2420e34910830e1882)] [])
theorem t9516_ok : checkTreeNode 12 85 7 [4,0,1,0,0,6,3,0,0,5,2] [] [] t9516 = true := by
  decide +kernel
def t9515 : CertTree := (.advance 9 11 t20512)
theorem t9515_ok : checkTreeNode 12 85 7 [4,0,1,0,6,0,3,0,0,5,2] [] [] t9515 = true := by
  dsimp only [t9515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20512_ok]
  decide +kernel
def t9514 : CertTree := (.conflictDup 2 4 9 11)
theorem t9514_ok : checkTreeNode 12 85 7 [4,0,1,6,0,0,3,0,0,5,2] [] [] t9514 = true := by
  decide +kernel
def t9513 : CertTree := (.conflictDup 1 3 9 11)
theorem t9513_ok : checkTreeNode 12 85 7 [4,6,1,0,0,0,3,0,0,5,2] [] [] t9513 = true := by
  decide +kernel
def t9512 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t9512_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,3,0,0,5,2] [6] [] t9512 = true := by
  decide +kernel
def t9511 : CertTree := (.branch false t20506 [(1,t20507),(3,t20508),(5,t20509),(7,t20510),(8,t20511)])
theorem t9511_ok : checkTreeNode 12 85 7 [4,0,1,0,5,0,3,0,0,6,2] [] [] t9511 = true := by
  dsimp only [t9511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20506_ok,t20507_ok,t20508_ok,t20509_ok,t20510_ok,t20511_ok]
  decide +kernel
def t9510 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9510_ok : checkTreeNode 12 85 7 [4,0,1,0,5,0,3,0,6,0,2] [] [] t9510 = true := by
  decide +kernel
def t9509 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9509_ok : checkTreeNode 12 85 7 [4,0,1,0,5,0,3,6,0,0,2] [] [] t9509 = true := by
  decide +kernel
def t9508 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9508_ok : checkTreeNode 12 85 7 [4,0,1,0,5,6,3,0,0,0,2] [] [] t9508 = true := by
  decide +kernel
def t9507 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t9507_ok : checkTreeNode 12 85 7 [4,0,1,6,5,0,3,0,0,0,2] [] [] t9507 = true := by
  decide +kernel
def t9506 : CertTree := (.dual 9999 [(185,p 0x2ebae5a0e4c831478c41852082902),(926,p 0x2eba64a0e44731458a41852082102),(370,p 0xbae992838f1cc5162906),(186,p 0x174d121071e318a),(1481,p 0x174c8420318c)] [])
theorem t9506_ok : checkTreeNode 12 85 7 [4,6,1,0,5,0,3,0,0,0,2] [] [] t9506 = true := by
  decide +kernel
def t9505 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9505_ok : checkTreeNode 12 85 7 [4,0,1,0,5,0,3,0,0,0,2] [6] [] t9505 = true := by
  decide +kernel
def t9504 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t9504_ok : checkTreeNode 12 85 7 [4,0,1,0,0,3,0,0,6,5,2] [] [] t9504 = true := by
  decide +kernel
def t9503 : CertTree := (.dual 10001 [(1111,p 0x172d282641cc44d1883122082),(556,p 0x1725282241cc34910830e1882),(555,p 0x1884)] [])
theorem t9503_ok : checkTreeNode 12 85 7 [4,0,1,0,0,3,0,6,0,5,2] [] [] t9503 = true := by
  decide +kernel
def t9502 : CertTree := (.dual 16 [(1,p 0x175cb41c520c44f1c83162882),(1,p 0xba2420e34910830e1882),(1,p 0xaa2420e34910830e1882)] [])
theorem t9502_ok : checkTreeNode 12 85 7 [4,0,1,0,0,3,6,0,0,5,2] [] [] t9502 = true := by
  decide +kernel
def t9501 : CertTree := (.dual 10000 [(432,p 0x175d72ce612728f1c831a3082),(494,p 0x175d120e60e728d1883121882),(185,p 0xba678e730910830e1882),(62,p 0xaa278e730910830e1882),(555,p 0x4d11ce70e1882)] [])
theorem t9501_ok : checkTreeNode 12 85 7 [4,0,1,0,6,3,0,0,0,5,2] [] [] t9501 = true := by
  decide +kernel
def t9500 : CertTree := (.conflictDup 2 4 9 11)
theorem t9500_ok : checkTreeNode 12 85 7 [4,0,1,6,0,3,0,0,0,5,2] [] [] t9500 = true := by
  decide +kernel
def t9499 : CertTree := (.conflictDup 1 3 9 11)
theorem t9499_ok : checkTreeNode 12 85 7 [4,6,1,0,0,3,0,0,0,5,2] [] [] t9499 = true := by
  decide +kernel
def t9498 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t9498_ok : checkTreeNode 12 85 7 [4,0,1,0,0,3,0,0,0,5,2] [6] [] t9498 = true := by
  decide +kernel
def t3782 : CertTree := (.branch false t9512 [(1,t9513),(3,t9514),(4,t9515),(5,t9516),(7,t9517),(8,t9518)])
theorem t3782_ok : checkTreeNode 12 85 6 [4,0,1,0,0,0,3,0,0,5,2] [] [] t3782 = true := by
  dsimp only [t3782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9512_ok,t9513_ok,t9514_ok,t9515_ok,t9516_ok,t9517_ok,t9518_ok]
  decide +kernel
def t3781 : CertTree := (.dual 10000 [(476,p 0x5cb524b96839344f1c83162882),(476,p 0x5cb524a92838f3cb1483121882),(715,p 0x5cb524990838f34910830e1882),(238,p 0x172d4910840f34910830e1882)] [])
theorem t3781_ok : checkTreeNode 12 85 6 [4,0,1,0,0,0,3,0,5,0,2] [] [] t3781 = true := by
  decide +kernel
def t3780 : CertTree := (.dual 10000 [(638,p 0x5d72d2816939344f1883162882),(107,p 0x5d72d2816939344b1483162882),(106,p 0x5d72d2816939144b1483162882),(106,p 0x5d72d2816939144b1483122082),(320,p 0xb9294912c910830e1882),(319,p 0xb92948f14a50e1882)] [])
theorem t3780_ok : checkTreeNode 12 85 6 [4,0,1,0,0,0,3,5,0,0,2] [] [] t3780 = true := by
  decide +kernel
def t3779 : CertTree := (.dual 10000 [(588,p 0x5d75cb41c5a0c44f1c831a2882),(588,p 0x2eba2420e34910830e1882),(589,p 0x2eaa2420e34910830e1882)] [])
theorem t3779_ok : checkTreeNode 12 85 6 [4,0,1,0,0,5,3,0,0,0,2] [] [] t3779 = true := by
  decide +kernel
def t3778 : CertTree := (.branch false t9505 [(1,t9506),(3,t9507),(5,t9508),(7,t9509),(8,t9510),(9,t9511)])
theorem t3778_ok : checkTreeNode 12 85 6 [4,0,1,0,5,0,3,0,0,0,2] [] [] t3778 = true := by
  dsimp only [t3778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9505_ok,t9506_ok,t9507_ok,t9508_ok,t9509_ok,t9510_ok,t9511_ok]
  decide +kernel
def t3777 : CertTree := (.dual 10003 [(435,p 0x5d75cb41c99e39481ca3162882),(435,p 0x5d75c941c89e314814a3122082),(652,p 0x5d74c841c89a294814a3122082),(435,p 0xb528318c)] [])
theorem t3777_ok : checkTreeNode 12 85 6 [4,0,1,5,0,0,3,0,0,0,2] [] [] t3777 = true := by
  decide +kernel
def t3776 : CertTree := (.dual 10002 [(1667,p 0x5d74c941c89e58a41842082102),(1666,p 0x5d321081a294a)] [])
theorem t3776_ok : checkTreeNode 12 85 6 [4,5,1,0,0,0,3,0,0,0,2] [] [] t3776 = true := by
  decide +kernel
def t3775 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t3775_ok : checkTreeNode 12 85 6 [4,0,1,0,0,0,3,0,0,0,2] [5] [] t3775 = true := by
  decide +kernel
def t3774 : CertTree := (.branch false t9498 [(1,t9499),(3,t9500),(4,t9501),(6,t9502),(7,t9503),(8,t9504)])
theorem t3774_ok : checkTreeNode 12 85 6 [4,0,1,0,0,3,0,0,0,5,2] [] [] t3774 = true := by
  dsimp only [t3774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9498_ok,t9499_ok,t9500_ok,t9501_ok,t9502_ok,t9503_ok,t9504_ok]
  decide +kernel
def t3773 : CertTree := (.dual 10006 [(26,p 0x5cb524bae59cc5cf1c831e3082),(25,p 0x5cb524bae59cc4cf1c831e3082),(26,p 0x5cb524bae59cc4cf1c831a3082),(969,p 0x5cb524ba649cc3cd1883122082),(281,p 0x5cb52499e39cc3c910830e1882),(280,p 0x5cb52489e39cc34910830e1882),(281,p 0x5cb52489e39cc18a50e1882)] [])
theorem t3773_ok : checkTreeNode 12 85 6 [4,0,1,0,0,3,0,0,5,0,2] [] [] t3773 = true := by
  decide +kernel
def t3772 : CertTree := (.dual 10002 [(172,p 0x5d72d282649cc44d1883122082),(690,p 0x5d72d282641cc44d1883122082),(345,p 0x5d72d282241cc3cb1483122082),(517,p 0x5d525282241cc34910830e1882),(173,p 0x2e4a5218a50e1882)] [])
theorem t3772_ok : checkTreeNode 12 85 6 [4,0,1,0,0,3,0,5,0,0,2] [] [] t3772 = true := by
  decide +kernel
def t3771 : CertTree := (.dual 10000 [(588,p 0x5d75cb41c5a0c44f1c831a2882),(588,p 0x2eba2420e34910830e1882),(589,p 0x2eaa2420e34910830e1882)] [])
theorem t3771_ok : checkTreeNode 12 85 6 [4,0,1,0,0,3,5,0,0,0,2] [] [] t3771 = true := by
  decide +kernel
def t3770 : CertTree := (.dual 9998 [(317,p 0x5d75d72ce612728f1c831a3082),(794,p 0x5d75d120e60e728d1883121882),(159,p 0x5d744f1ce60e1882),(476,p 0x5d344f1ce60e1882),(159,p 0x174c84201884)] [])
theorem t3770_ok : checkTreeNode 12 85 6 [4,0,1,0,5,3,0,0,0,0,2] [] [] t3770 = true := by
  decide +kernel
def t3769 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t3769_ok : checkTreeNode 12 85 6 [4,0,1,5,0,3,0,0,0,0,2] [] [] t3769 = true := by
  decide +kernel
def t3768 : CertTree := (.dual 10002 [(1053,p 0x5d75d320e61e68a41842082102),(131,p 0x175534473986922106),(132,p 0x174d34473986922106),(263,p 0x174d33c73986922106),(789,p 0x174d13c73986922106),(395,p 0x174d13c7398314a),(132,p 0x154c8420314a)] [])
theorem t3768_ok : checkTreeNode 12 85 6 [4,5,1,0,0,3,0,0,0,0,2] [] [] t3768 = true := by
  decide +kernel
def t3767 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t3767_ok : checkTreeNode 12 85 6 [4,0,1,0,0,3,0,0,0,0,2] [5] [] t3767 = true := by
  decide +kernel
def t1204 : CertTree := (.dual 10000 [(117,p 0x5d72d072689e39062cb),(430,p 0x5d72d072689e31062cb),(117,p 0x5d72d072289e31062cb),(78,p 0x5d72d07227962906249),(860,p 0x5d121071e69221061c7),(195,p 0x4d121071e59221061c7),(3203,p 0x3)] [])
theorem t1204_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,3,0,0,4,2] [] [] t1204 = true := by
  decide +kernel
def t1203 : CertTree := (.dual 10002 [(244,p 0xb96a4972d072689e31062cb),(61,p 0xb96a49725072279a29062cb),(549,p 0xb96a49725072279a2906249),(61,p 0xb96a49725071e7962906249),(183,p 0xb96a49725071e7962906247),(61,p 0xb96a49325071e7962906247),(670,p 0x2e5a9225081e79221061c7)] [])
theorem t1203_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,3,0,4,0,2] [] [] t1203 = true := by
  decide +kernel
def t1202 : CertTree := (.dual 10000 [(444,p 0xbae5a5025272289a31062c9),(889,p 0xbae5a502527228962906249),(111,p 0x5d72d28226962906249),(223,p 0x2d4a1a294a1c7),(444,p 0x2d4a0c6303)] [])
theorem t1202_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,3,4,0,0,2] [] [] t1202 = true := by
  decide +kernel
def t1201 : CertTree := (.dual 10001 [(265,p 0xbaeb96838b41899e39063cf),(66,p 0xbaeb96838b41899e39062c9),(265,p 0xbaeb96838b41889e39062c9),(132,p 0xbae99083884187922106249),(332,p 0xbae89083884187922106249),(132,p 0xbae890838841879221061c7),(596,p 0x2e4a521c3)] [])
theorem t1201_ok : checkTreeNode 12 85 5 [0,0,1,0,0,4,3,0,0,0,2] [] [] t1201 = true := by
  decide +kernel
def t1200 : CertTree := (.dual 10000 [(833,p 0xbaeb96839120c51a31062cb),(834,p 0xbae890838f1cc51221061c7)] [])
theorem t1200_ok : checkTreeNode 12 85 5 [0,0,1,0,4,0,3,0,0,0,2] [] [] t1200 = true := by
  decide +kernel
def t1199 : CertTree := (.dual 48 [(2,p 0xbaeb96839344729031462cb),(1,p 0xbaeb9283913c62902946249),(2,p 0x5d75c841c89e3148249),(3,p 0x5d744841c79a29481c7),(1,p 0x5a9421081a294a145),(15,p 0x3)] [])
theorem t1199_ok : checkTreeNode 12 85 5 [0,0,1,4,0,0,3,0,0,0,2] [] [] t1199 = true := by
  decide +kernel
def t1198 : CertTree := (.dual 10003 [(1429,p 0xbaea9283913cb14830a4109),(1428,p 0x174c842078a5287)] [])
theorem t1198_ok : checkTreeNode 12 85 5 [0,4,1,0,0,0,3,0,0,0,2] [] [] t1198 = true := by
  decide +kernel
def t1197 : CertTree := (.branch false t3775 [(1,t3776),(3,t3777),(4,t3778),(5,t3779),(7,t3780),(8,t3781),(9,t3782)])
theorem t1197_ok : checkTreeNode 12 85 5 [4,0,1,0,0,0,3,0,0,0,2] [] [] t1197 = true := by
  dsimp only [t1197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3775_ok,t3776_ok,t3777_ok,t3778_ok,t3779_ok,t3780_ok,t3781_ok,t3782_ok]
  decide +kernel
def t1196 : CertTree := (.dual 48 [(2,p 0x175d72d072689e31062cb),(1,p 0x175d725072279a2906249),(2,p 0x175d721072279a2106249),(3,p 0x5d744841c79a29081c7),(1,p 0x16a5084206962108145),(15,p 0x3)] [])
theorem t1196_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,3,0,0,0,2] [4] [] t1196 = true := by
  decide +kernel
def t1195 : CertTree := (.dual 10 [(1,p 0x5d744839879a3106249),(1,p 0x5d344839879221061c7)] [])
theorem t1195_ok : checkTreeNode 12 85 5 [0,0,1,0,0,3,0,0,0,4,2] [] [] t1195 = true := by
  decide +kernel
def t1194 : CertTree := (.dual 10002 [(244,p 0xb96a4975c939889e31062cb),(61,p 0xb96a4974c839879a29062cb),(549,p 0xb96a4974c839879a2906249),(61,p 0xb96a4974c73987962906249),(183,p 0xb96a4974c73987962906247),(61,p 0xb96a4934c73987962906247),(670,p 0xb96a4933c739879221061c7)] [])
theorem t1194_ok : checkTreeNode 12 85 5 [0,0,1,0,0,3,0,0,4,0,2] [] [] t1194 = true := by
  decide +kernel
def t1193 : CertTree := (.dual 10000 [(444,p 0xbae5a504c839889a31062c9),(889,p 0xbae5a504c83988962906249),(111,p 0xbae5a504483986962906249),(223,p 0x16a50739c294a1c7),(444,p 0x16a503)] [])
theorem t1193_ok : checkTreeNode 12 85 5 [0,0,1,0,0,3,0,4,0,0,2] [] [] t1193 = true := by
  decide +kernel
def t1192 : CertTree := (.dual 10001 [(265,p 0xbaeb96838b41899e39063cf),(66,p 0xbaeb96838b41899e39062c9),(265,p 0xbaeb96838b41889e39062c9),(132,p 0xbae99083884187922106249),(332,p 0xbae89083884187922106249),(132,p 0xbae890838841879221061c7),(596,p 0x2e4a521c3)] [])
theorem t1192_ok : checkTreeNode 12 85 5 [0,0,1,0,0,3,4,0,0,0,2] [] [] t1192 = true := by
  decide +kernel
def t1191 : CertTree := (.dual 10001 [(444,p 0xbaebae51cc24e51e390634d),(223,p 0xbaeba241cc20e51a31062c9),(222,p 0xbaeba241cc1ce51a31062c7),(667,p 0xbae89e39cc1c7)] [])
theorem t1191_ok : checkTreeNode 12 85 5 [0,0,1,0,4,3,0,0,0,0,2] [] [] t1191 = true := by
  decide +kernel
def t1190 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44729031462cb),(1,p 0xbaeba641cc3c62902946249),(2,p 0x5d75d120e61e3148249),(3,p 0x5d74511ce61a29481c7),(1,p 0x5a9444739c294a145),(15,p 0x3)] [])
theorem t1190_ok : checkTreeNode 12 85 5 [0,0,1,4,0,3,0,0,0,0,2] [] [] t1190 = true := by
  decide +kernel
def t1189 : CertTree := (.dual 10002 [(357,p 0xbaeba641cc3cd14830a4109),(357,p 0xbaeba641cc3cd1483084109),(357,p 0xbae9a641cc3cb1483084109),(358,p 0xbae9a641cc3c91083084109),(1071,p 0x5d344739c6884207),(357,p 0x174d11ce70a5287)] [])
theorem t1189_ok : checkTreeNode 12 85 5 [0,4,1,0,0,3,0,0,0,0,2] [] [] t1189 = true := by
  decide +kernel
def t1188 : CertTree := (.branch false t3767 [(1,t3768),(3,t3769),(4,t3770),(6,t3771),(7,t3772),(8,t3773),(9,t3774)])
theorem t1188_ok : checkTreeNode 12 85 5 [4,0,1,0,0,3,0,0,0,0,2] [] [] t1188 = true := by
  dsimp only [t1188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3767_ok,t3768_ok,t3769_ok,t3770_ok,t3771_ok,t3772_ok,t3773_ok,t3774_ok]
  decide +kernel
def t1187 : CertTree := (.dual 48 [(2,p 0x175d75c939889e31062cb),(1,p 0x175d74c839879a2906249),(2,p 0x175d744839879a2106249),(3,p 0x5d74511ce61a29081c7),(1,p 0x16a5111ce7162108145),(15,p 0x3)] [])
theorem t1187_ok : checkTreeNode 12 85 5 [0,0,1,0,0,3,0,0,0,0,2] [4] [] t1187 = true := by
  decide +kernel
def t278 : CertTree := (.dual 10000 [(526,p 0x2eb96a4975533c72905922082),(790,p 0x2eb96a4974cf3c72905922082),(131,p 0x2eb96a49544f3462904922082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t278_ok : checkTreeNode 12 85 4 [2,0,0,1,0,0,0,0,3,0,0] [] [] t278 = true := by
  decide +kernel
def t277 : CertTree := (.dual 25 [(1,p 0x2ebae5a505d544829069a2882),(2,p 0x2ebae5a504d13c62905922082),(2,p 0x17294a0a1082)] [])
theorem t277_ok : checkTreeNode 12 85 4 [2,0,0,1,0,0,0,3,0,0,0] [] [] t277 = true := by
  decide +kernel
def t276 : CertTree := (.dual 10003 [(952,p 0x2ebaeb9483913c72905922082),(477,p 0x2ebae99283913c72905922082),(1428,p 0x5ca5281084)] [])
theorem t276_ok : checkTreeNode 12 85 4 [2,0,0,1,0,0,3,0,0,0,0] [] [] t276 = true := by
  decide +kernel
def t275 : CertTree := (.dual 10003 [(1429,p 0x2ebaeba641cc3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t275_ok : checkTreeNode 12 85 4 [2,0,0,1,0,3,0,0,0,0,0] [] [] t275 = true := by
  decide +kernel
def t274 : CertTree := (.dual 10002 [(531,p 0x2ebaebae99062873106962882),(439,p 0x2ebaeba688e62873106962882),(151,p 0x2ebaea9e68c628631048a1082),(19,p 0xbaeba679a318a18c40a1082),(15,p 0xbaeaa679a318a18c40a1082),(19,p 0xbaeaa279a318a18c40a1082),(351,p 0x175d544f18c60a1082),(195,p 0x2e5a9444f18c60a1082),(20,p 0xb96a50f18c60a1082),(317,p 0x2e5a941ce70a1082),(34,p 0x172d4a0a1082)] [])
theorem t274_ok : checkTreeNode 12 85 4 [2,0,0,1,3,0,0,0,0,0,0] [] [] t274 = true := by
  decide +kernel
def t273 : CertTree := (.dual 48 [(2,p 0x2ebaebae9a2394818a3162882),(1,p 0x2ebaeba689e314814a3122082),(2,p 0x175d75d144f18a4122082),(3,p 0x175d74513cd14a40e1882),(1,p 0xb96a5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t273_ok : checkTreeNode 12 85 4 [2,0,3,1,0,0,0,0,0,0,0] [] [] t273 = true := by
  decide +kernel
def t271 : CertTree := (.dual 48 [(2,p 0x5d75d75d34472906962882),(1,p 0x5d75d74d13c62905922082),(2,p 0x5d75d74513c62904922082),(3,p 0x5d75d144f34529038e1882),(1,p 0xb96a5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t271_ok : checkTreeNode 12 85 4 [2,0,0,1,0,0,0,0,0,0,0] [3] [] t271 = true := by
  decide +kernel
def t269 : CertTree := (.dual 10002 [(244,p 0x172d492eba689e31062cb),(61,p 0x172d492e9a279a29062cb),(549,p 0x172d492e9a279a2906249),(61,p 0x172d492e99e7962906249),(183,p 0x172d492e99e7962906247),(61,p 0x172d492699e7962906247),(670,p 0x172d492679e79221061c7)] [])
theorem t269_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,0,0,3,0,2] [] [] t269 = true := by
  decide +kernel
def t268 : CertTree := (.dual 10000 [(444,p 0x175cb4a09a289a31062c9),(889,p 0x175cb4a09a28962906249),(111,p 0x175cb4a08a26962906249),(223,p 0xb52879a294a1c7),(444,p 0x2d4a0c6303)] [])
theorem t268_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,0,3,0,0,2] [] [] t268 = true := by
  decide +kernel
def t267 : CertTree := (.branch false t1196 [(0,t1197),(1,t1198),(3,t1199),(4,t1200),(5,t1201),(7,t1202),(8,t1203),(9,t1204)])
theorem t267_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,3,0,0,0,2] [] [] t267 = true := by
  dsimp only [t267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1196_ok,t1197_ok,t1198_ok,t1199_ok,t1200_ok,t1201_ok,t1202_ok,t1203_ok,t1204_ok]
  decide +kernel
def t266 : CertTree := (.branch false t1187 [(0,t1188),(1,t1189),(3,t1190),(4,t1191),(6,t1192),(7,t1193),(8,t1194),(9,t1195)])
theorem t266_ok : checkTreeNode 12 85 4 [0,0,1,0,0,3,0,0,0,0,2] [] [] t266 = true := by
  dsimp only [t266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1187_ok,t1188_ok,t1189_ok,t1190_ok,t1191_ok,t1192_ok,t1193_ok,t1194_ok,t1195_ok]
  decide +kernel
end Pure12L85
