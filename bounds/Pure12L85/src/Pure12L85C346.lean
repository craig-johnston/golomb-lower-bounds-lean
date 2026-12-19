import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t195875 : CertTree := (.conflictDup 3 5 8 11)
theorem t195875_ok : checkTreeNode 12 85 14 [1,10,5,12,9,0,3,4,13,6,2] [] [] t195875 = true := by
  decide +kernel
def t195874 : CertTree := (.conflictDup 0 3 5 7)
theorem t195874_ok : checkTreeNode 12 85 14 [1,10,5,12,9,13,3,4,0,6,2] [] [] t195874 = true := by
  decide +kernel
def t195873 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195873_ok : checkTreeNode 12 85 14 [1,10,5,12,9,0,3,4,0,6,2] [13] [] t195873 = true := by
  decide +kernel
def t195872 : CertTree := (.conflictDup 3 5 8 11)
theorem t195872_ok : checkTreeNode 12 85 14 [1,10,5,9,12,0,3,4,13,6,2] [] [] t195872 = true := by
  decide +kernel
def t195871 : CertTree := (.conflictDup 0 3 5 7)
theorem t195871_ok : checkTreeNode 12 85 14 [1,10,5,9,12,13,3,4,0,6,2] [] [] t195871 = true := by
  decide +kernel
def t195870 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195870_ok : checkTreeNode 12 85 14 [1,10,5,9,12,0,3,4,0,6,2] [13] [] t195870 = true := by
  decide +kernel
def t195869 : CertTree := (.conflictDup 3 5 7 10)
theorem t195869_ok : checkTreeNode 12 85 14 [1,9,5,12,11,0,3,4,13,6,2] [] [] t195869 = true := by
  decide +kernel
def t195868 : CertTree := (.conflictDup 0 4 4 7)
theorem t195868_ok : checkTreeNode 12 85 14 [1,9,5,12,11,13,3,4,0,6,2] [] [] t195868 = true := by
  decide +kernel
def t195867 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195867_ok : checkTreeNode 12 85 14 [1,9,5,12,11,0,3,4,0,6,2] [13] [] t195867 = true := by
  decide +kernel
def t175412 : CertTree := (.conflictDup 0 3 7 9)
theorem t175412_ok : checkTreeNode 12 85 13 [1,10,5,0,9,0,3,4,12,6,2] [] [] t175412 = true := by
  decide +kernel
def t175411 : CertTree := (.conflictDup 1 3 5 7)
theorem t175411_ok : checkTreeNode 12 85 13 [1,10,5,0,9,12,3,4,0,6,2] [] [] t175411 = true := by
  decide +kernel
def t175410 : CertTree := (.branch false t195873 [(5,t195874),(8,t195875)])
theorem t175410_ok : checkTreeNode 12 85 13 [1,10,5,12,9,0,3,4,0,6,2] [] [] t175410 = true := by
  dsimp only [t175410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195873_ok,t195874_ok,t195875_ok]
  decide +kernel
def t175409 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175409_ok : checkTreeNode 12 85 13 [1,10,5,0,9,0,3,4,0,6,2] [12] [] t175409 = true := by
  decide +kernel
def t175408 : CertTree := (.conflictDup 1 4 7 11)
theorem t175408_ok : checkTreeNode 12 85 13 [1,10,5,9,0,0,3,4,12,6,2] [] [] t175408 = true := by
  decide +kernel
def t175407 : CertTree := (.conflictDup 1 3 5 7)
theorem t175407_ok : checkTreeNode 12 85 13 [1,10,5,9,0,12,3,4,0,6,2] [] [] t175407 = true := by
  decide +kernel
def t175406 : CertTree := (.branch false t195870 [(5,t195871),(8,t195872)])
theorem t175406_ok : checkTreeNode 12 85 13 [1,10,5,9,12,0,3,4,0,6,2] [] [] t175406 = true := by
  dsimp only [t175406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195870_ok,t195871_ok,t195872_ok]
  decide +kernel
def t175405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175405_ok : checkTreeNode 12 85 13 [1,10,5,9,0,0,3,4,0,6,2] [12] [] t175405 = true := by
  decide +kernel
def t175404 : CertTree := (.dual 10002 [(1667,p 0x3c731458a41842082102),(3333,p 0x318c)] [])
theorem t175404_ok : checkTreeNode 12 85 13 [1,9,5,0,11,0,3,4,12,6,2] [] [] t175404 = true := by
  decide +kernel
def t175403 : CertTree := (.conflictDup 0 3 5 7)
theorem t175403_ok : checkTreeNode 12 85 13 [1,9,5,0,11,12,3,4,0,6,2] [] [] t175403 = true := by
  decide +kernel
def t175402 : CertTree := (.branch false t195867 [(5,t195868),(8,t195869)])
theorem t175402_ok : checkTreeNode 12 85 13 [1,9,5,12,11,0,3,4,0,6,2] [] [] t175402 = true := by
  dsimp only [t175402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195867_ok,t195868_ok,t195869_ok]
  decide +kernel
def t175401 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175401_ok : checkTreeNode 12 85 13 [1,9,5,0,11,0,3,4,0,6,2] [12] [] t175401 = true := by
  decide +kernel
def t141667 : CertTree := (.branch false t175409 [(3,t175410),(5,t175411),(8,t175412)])
theorem t141667_ok : checkTreeNode 12 85 12 [1,10,5,0,9,0,3,4,0,6,2] [] [] t141667 = true := by
  dsimp only [t141667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175409_ok,t175410_ok,t175411_ok,t175412_ok]
  decide +kernel
def t141666 : CertTree := (.branch false t175405 [(4,t175406),(5,t175407),(8,t175408)])
theorem t141666_ok : checkTreeNode 12 85 12 [1,10,5,9,0,0,3,4,0,6,2] [] [] t141666 = true := by
  dsimp only [t141666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175405_ok,t175406_ok,t175407_ok,t175408_ok]
  decide +kernel
def t141665 : CertTree := (.conflictDup 0 3 7 9)
theorem t141665_ok : checkTreeNode 12 85 12 [1,9,5,0,0,0,3,4,11,6,2] [] [] t141665 = true := by
  decide +kernel
def t141664 : CertTree := (.conflictDup 1 3 5 7)
theorem t141664_ok : checkTreeNode 12 85 12 [1,9,5,0,0,11,3,4,0,6,2] [] [] t141664 = true := by
  decide +kernel
def t141663 : CertTree := (.branch false t175401 [(3,t175402),(5,t175403),(8,t175404)])
theorem t141663_ok : checkTreeNode 12 85 12 [1,9,5,0,11,0,3,4,0,6,2] [] [] t141663 = true := by
  dsimp only [t141663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175401_ok,t175402_ok,t175403_ok,t175404_ok]
  decide +kernel
def t141662 : CertTree := (.dual 9998 [(833,p 0x172d281693914452902946),(2500,p 0x25291e294a)] [])
theorem t141662_ok : checkTreeNode 12 85 12 [1,9,5,11,0,0,3,4,0,6,2] [] [] t141662 = true := by
  decide +kernel
def t141661 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t141661_ok : checkTreeNode 12 85 12 [1,9,5,0,0,0,3,4,0,6,2] [11] [] t141661 = true := by
  decide +kernel
def t102741 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102741_ok : checkTreeNode 12 85 11 [1,0,5,0,9,0,3,4,10,6,2] [] [] t102741 = true := by
  decide +kernel
def t102740 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t102740_ok : checkTreeNode 12 85 11 [1,0,5,0,9,10,3,4,0,6,2] [] [] t102740 = true := by
  decide +kernel
def t102739 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t102739_ok : checkTreeNode 12 85 11 [1,0,5,10,9,0,3,4,0,6,2] [] [] t102739 = true := by
  decide +kernel
def t102738 : CertTree := (.advance 0 2 t141667)
theorem t102738_ok : checkTreeNode 12 85 11 [1,10,5,0,9,0,3,4,0,6,2] [] [] t102738 = true := by
  dsimp only [t102738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141667_ok]
  decide +kernel
def t102737 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102737_ok : checkTreeNode 12 85 11 [1,0,5,0,9,0,3,4,0,6,2] [10] [] t102737 = true := by
  decide +kernel
def t102736 : CertTree := (.conflictDup 2 4 7 9)
theorem t102736_ok : checkTreeNode 12 85 11 [1,0,5,9,0,0,3,4,10,6,2] [] [] t102736 = true := by
  decide +kernel
def t102735 : CertTree := (.dual 10003 [(366,p 0x5cb4a05a4e2d2622414820a3162882),(366,p 0x5cb4a05a4e2d262239481ca3122082),(1219,p 0x4a5214a50e1882)] [])
theorem t102735_ok : checkTreeNode 12 85 11 [1,0,5,9,0,10,3,4,0,6,2] [] [] t102735 = true := by
  decide +kernel
def t102734 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t102734_ok : checkTreeNode 12 85 11 [1,0,5,9,10,0,3,4,0,6,2] [] [] t102734 = true := by
  decide +kernel
def t102733 : CertTree := (.advance 0 2 t141666)
theorem t102733_ok : checkTreeNode 12 85 11 [1,10,5,9,0,0,3,4,0,6,2] [] [] t102733 = true := by
  dsimp only [t102733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141666_ok]
  decide +kernel
def t102732 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t102732_ok : checkTreeNode 12 85 11 [1,0,5,9,0,0,3,4,0,6,2] [10] [] t102732 = true := by
  decide +kernel
def t102731 : CertTree := (.branch false t141661 [(3,t141662),(4,t141663),(5,t141664),(8,t141665)])
theorem t102731_ok : checkTreeNode 12 85 11 [1,9,5,0,0,0,3,4,0,6,2] [] [] t102731 = true := by
  dsimp only [t102731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141661_ok,t141662_ok,t141663_ok,t141664_ok,t141665_ok]
  decide +kernel
def t64760 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t64760_ok : checkTreeNode 12 85 10 [1,0,5,0,0,0,3,4,9,6,2] [] [] t64760 = true := by
  decide +kernel
def t64759 : CertTree := (.dual 9998 [(238,p 0xb96940b49c5a4c4511c83162882),(714,p 0xb96940b49c4a4c44d1483122082),(1905,p 0xb10840a1082)] [])
theorem t64759_ok : checkTreeNode 12 85 10 [1,0,5,0,0,9,3,4,0,6,2] [] [] t64759 = true := by
  decide +kernel
def t64758 : CertTree := (.branch false t102737 [(1,t102738),(3,t102739),(5,t102740),(8,t102741)])
theorem t64758_ok : checkTreeNode 12 85 10 [1,0,5,0,9,0,3,4,0,6,2] [] [] t64758 = true := by
  dsimp only [t64758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102737_ok,t102738_ok,t102739_ok,t102740_ok,t102741_ok]
  decide +kernel
def t64757 : CertTree := (.branch false t102732 [(1,t102733),(4,t102734),(5,t102735),(8,t102736)])
theorem t64757_ok : checkTreeNode 12 85 10 [1,0,5,9,0,0,3,4,0,6,2] [] [] t64757 = true := by
  dsimp only [t64757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102732_ok,t102733_ok,t102734_ok,t102735_ok,t102736_ok]
  decide +kernel
def t64756 : CertTree := (.advance 0 2 t102731)
theorem t64756_ok : checkTreeNode 12 85 10 [1,9,5,0,0,0,3,4,0,6,2] [] [] t64756 = true := by
  dsimp only [t64756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102731_ok]
  decide +kernel
def t64755 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t64755_ok : checkTreeNode 12 85 10 [1,0,5,0,0,0,3,4,0,6,2] [9] [] t64755 = true := by
  decide +kernel
def t64754 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64754_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,3,4,9,8,2] [] [] t64754 = true := by
  decide +kernel
def t64753 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t64753_ok : checkTreeNode 12 85 10 [1,0,5,0,6,9,3,4,0,8,2] [] [] t64753 = true := by
  decide +kernel
def t64752 : CertTree := (.dual 10000 [(893,p 0x5cb4a05a4e44831439881cc3162882),(178,p 0x2e5a502d2722398a18c4162882),(358,p 0x25290e1882)] [])
theorem t64752_ok : checkTreeNode 12 85 10 [1,0,5,9,6,0,3,4,0,8,2] [] [] t64752 = true := by
  decide +kernel
def t64751 : CertTree := (.conflictDup 0 2 9 11)
theorem t64751_ok : checkTreeNode 12 85 10 [1,9,5,0,6,0,3,4,0,8,2] [] [] t64751 = true := by
  decide +kernel
def t64750 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64750_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,3,4,0,8,2] [9] [] t64750 = true := by
  decide +kernel
def t34664 : CertTree := (.branch false t64755 [(1,t64756),(3,t64757),(4,t64758),(5,t64759),(8,t64760)])
theorem t34664_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,4,0,6,2] [] [] t34664 = true := by
  dsimp only [t34664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64755_ok,t64756_ok,t64757_ok,t64758_ok,t64759_ok,t64760_ok]
  decide +kernel
def t34663 : CertTree := (.branch false t64750 [(1,t64751),(3,t64752),(5,t64753),(8,t64754)])
theorem t34663_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,3,4,0,8,2] [] [] t34663 = true := by
  dsimp only [t34663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64750_ok,t64751_ok,t64752_ok,t64753_ok,t64754_ok]
  decide +kernel
def t34662 : CertTree := (.dual 9998 [(526,p 0x172d4916a40b51c990628f1883162882),(181,p 0x172d4916a40b51c990628b1483162882),(115,p 0x172d4916a40b51c990628b1483122082),(181,p 0x172d4916a40b51c890628b1483122082),(148,p 0x2d4a10630910830e1882),(148,p 0xb528418c10840e1882),(543,p 0xb528318c10840a1082),(148,p 0x5a9418c60a1082)] [])
theorem t34662_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,3,4,8,0,2] [] [] t34662 = true := by
  decide +kernel
def t34661 : CertTree := (.dual 9998 [(526,p 0xbae5a502d2712930f1883162882),(181,p 0xbae5a502d2712930b1483162882),(115,p 0xbae5a502d2712930b1483122082),(181,p 0x5d72d2816938b1483122082),(148,p 0xb92948910830e1882),(148,p 0x5a9410840e1882),(543,p 0x5a9410840a1082),(148,p 0x2d4a0a1082)] [])
theorem t34661_ok : checkTreeNode 12 85 9 [1,0,5,0,6,8,3,4,0,0,2] [] [] t34661 = true := by
  decide +kernel
def t34660 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398818c3162882)] [])
theorem t34660_ok : checkTreeNode 12 85 9 [1,0,5,8,6,0,3,4,0,0,2] [] [] t34660 = true := by
  decide +kernel
def t34659 : CertTree := (.dual 9997 [(238,p 0x175cb4a05a4e4c831478c41852082902),(714,p 0x175cb4a05a4e4c831478a41852082902),(238,p 0xba64a504473142108),(1905,p 0x5294)] [])
theorem t34659_ok : checkTreeNode 12 85 9 [1,8,5,0,6,0,3,4,0,0,2] [] [] t34659 = true := by
  decide +kernel
def t34658 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t34658_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,3,4,0,0,2] [8] [] t34658 = true := by
  decide +kernel
def t17521 : CertTree := (.advance 9 11 t34664)
theorem t17521_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,4,0,6,2] [] [] t17521 = true := by
  dsimp only [t17521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34664_ok]
  decide +kernel
def t17520 : CertTree := (.branch false t34658 [(1,t34659),(3,t34660),(5,t34661),(8,t34662),(9,t34663)])
theorem t17520_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,3,4,0,0,2] [] [] t17520 = true := by
  dsimp only [t17520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34658_ok,t34659_ok,t34660_ok,t34661_ok,t34662_ok,t34663_ok]
  decide +kernel
def t8194 : CertTree := (.advance 6 8 t17521)
theorem t8194_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,4,0,6,2] [] [] t8194 = true := by
  dsimp only [t8194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17521_ok]
  decide +kernel
def t8193 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t8193_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,4,6,0,2] [] [] t8193 = true := by
  decide +kernel
def t8192 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t8192_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,3,4,0,0,2] [] [] t8192 = true := by
  decide +kernel
def t8191 : CertTree := (.advance 6 8 t17520)
theorem t8191_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,3,4,0,0,2] [] [] t8191 = true := by
  dsimp only [t8191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17520_ok]
  decide +kernel
def t8190 : CertTree := (.dual 10002 [(676,p 0x2eb96940b49c9a2394818a3162882),(135,p 0x2eb96940b49c9a2394818a3122082),(270,p 0x2eb92940949c896294814a3122082),(541,p 0xb92948f14a50e1882)] [])
theorem t8190_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,3,4,0,0,2] [] [] t8190 = true := by
  decide +kernel
def t8189 : CertTree := (.conflictDup 0 2 6 8)
theorem t8189_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,3,4,0,0,2] [] [] t8189 = true := by
  decide +kernel
def t8188 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f1883162882),(1,p 0x5d72d281293913cd1483122082),(2,p 0x2eb9694113cd1083122082),(3,p 0x2e5a523cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t8188_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,4,0,0,2] [6] [] t8188 = true := by
  decide +kernel
def t3108 : CertTree := (.dual 48 [(2,p 0xb96a4972d072689e6962882),(1,p 0xb96a49725072279a5922082),(2,p 0xb96a49721072279a4922082),(3,p 0xb96a49121071e69638e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t3108_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,0,4,0,2] [5] [] t3108 = true := by
  decide +kernel
def t3107 : CertTree := (.conflictDup 6 8 9 11)
theorem t3107_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,4,0,5,2] [] [] t3107 = true := by
  decide +kernel
def t3106 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t3106_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,4,5,0,2] [] [] t3106 = true := by
  decide +kernel
def t3105 : CertTree := (.dual 9998 [(375,p 0x5d72d2816938b4989a279a3082),(312,p 0x5d72d2816938b49889e6922082),(250,p 0x5cb4a469638e1882),(438,p 0x5c94a459238e1882),(187,p 0x1725291238e1882),(438,p 0x5a9410840a1082)] [])
theorem t3105_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,3,4,0,0,2] [] [] t3105 = true := by
  decide +kernel
def t3104 : CertTree := (.dual 10000 [(310,p 0x5d72d2816939324c5226962882),(266,p 0x5d72d2816939324c5225962882),(311,p 0x5d72d2816939320c51e5962882),(55,p 0x5d72d2814939120c51658e1882),(11,p 0x2ea92941120c51638e1882),(78,p 0x2e4a5234631438e1882),(1164,p 0xb52838a1082)] [])
theorem t3104_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,3,4,0,0,2] [] [] t3104 = true := by
  decide +kernel
def t3103 : CertTree := (.dual 10 [(1,p 0x5d72d281693934472905962882),(1,p 0x16a50631838a1082)] [])
theorem t3103_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,3,4,0,0,2] [] [] t3103 = true := by
  decide +kernel
def t3102 : CertTree := (.branch false t8188 [(1,t8189),(3,t8190),(4,t8191),(5,t8192),(8,t8193),(9,t8194)])
theorem t3102_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,3,4,0,0,2] [] [] t3102 = true := by
  dsimp only [t3102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8188_ok,t8189_ok,t8190_ok,t8191_ok,t8192_ok,t8193_ok,t8194_ok]
  decide +kernel
end Pure12L85
