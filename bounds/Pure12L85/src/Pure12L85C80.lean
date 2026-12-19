import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208744 : CertTree := (.conflictDup 5 7 8 10)
theorem t208744_ok : checkTreeNode 12 85 16 [1,8,3,0,6,13,4,10,15,2,5] [] [] t208744 = true := by
  decide +kernel
def t208743 : CertTree := (.conflictDup 0 4 5 8)
theorem t208743_ok : checkTreeNode 12 85 16 [1,8,3,15,6,13,4,10,0,2,5] [] [] t208743 = true := by
  decide +kernel
def t208742 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208742_ok : checkTreeNode 12 85 16 [1,8,3,0,6,13,4,10,0,2,5] [15] [] t208742 = true := by
  decide +kernel
def t208741 : CertTree := (.conflictDup 5 7 8 10)
theorem t208741_ok : checkTreeNode 12 85 16 [1,8,3,0,10,4,13,6,15,2,5] [] [] t208741 = true := by
  decide +kernel
def t208740 : CertTree := (.conflictDup 0 4 4 7)
theorem t208740_ok : checkTreeNode 12 85 16 [1,8,3,15,10,4,13,6,0,2,5] [] [] t208740 = true := by
  decide +kernel
def t208739 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208739_ok : checkTreeNode 12 85 16 [1,8,3,0,10,4,13,6,0,2,5] [15] [] t208739 = true := by
  decide +kernel
def t203232 : CertTree := (.branch false t208742 [(3,t208743),(8,t208744)])
theorem t203232_ok : checkTreeNode 12 85 15 [1,8,3,0,6,13,4,10,0,2,5] [] [] t203232 = true := by
  dsimp only [t203232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208742_ok,t208743_ok,t208744_ok]
  decide +kernel
def t203231 : CertTree := (.branch false t208739 [(3,t208740),(8,t208741)])
theorem t203231_ok : checkTreeNode 12 85 15 [1,8,3,0,10,4,13,6,0,2,5] [] [] t203231 = true := by
  dsimp only [t203231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208739_ok,t208740_ok,t208741_ok]
  decide +kernel
def t190464 : CertTree := (.dual 10002 [(1667,p 0x3c731458a41842082102),(3333,p 0x318c)] [])
theorem t190464_ok : checkTreeNode 12 85 14 [1,8,3,0,6,0,4,10,13,2,5] [] [] t190464 = true := by
  decide +kernel
def t190463 : CertTree := (.advance 6 8 t203232)
theorem t190463_ok : checkTreeNode 12 85 14 [1,8,3,0,6,13,4,10,0,2,5] [] [] t190463 = true := by
  dsimp only [t190463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203232_ok]
  decide +kernel
def t190462 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t190462_ok : checkTreeNode 12 85 14 [1,8,3,13,6,0,4,10,0,2,5] [] [] t190462 = true := by
  decide +kernel
def t190461 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190461_ok : checkTreeNode 12 85 14 [1,8,3,0,6,0,4,10,0,2,5] [13] [] t190461 = true := by
  decide +kernel
def t190460 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t190460_ok : checkTreeNode 12 85 14 [1,8,3,0,10,4,0,6,13,2,5] [] [] t190460 = true := by
  decide +kernel
def t190459 : CertTree := (.advance 4 6 t203231)
theorem t190459_ok : checkTreeNode 12 85 14 [1,8,3,0,10,4,13,6,0,2,5] [] [] t190459 = true := by
  dsimp only [t190459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203231_ok]
  decide +kernel
def t190458 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t190458_ok : checkTreeNode 12 85 14 [1,8,3,13,10,4,0,6,0,2,5] [] [] t190458 = true := by
  decide +kernel
def t190457 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190457_ok : checkTreeNode 12 85 14 [1,8,3,0,10,4,0,6,0,2,5] [13] [] t190457 = true := by
  decide +kernel
def t165155 : CertTree := (.branch false t190461 [(3,t190462),(5,t190463),(8,t190464)])
theorem t165155_ok : checkTreeNode 12 85 13 [1,8,3,0,6,0,4,10,0,2,5] [] [] t165155 = true := by
  dsimp only [t165155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190461_ok,t190462_ok,t190463_ok,t190464_ok]
  decide +kernel
def t165154 : CertTree := (.branch false t190457 [(3,t190458),(6,t190459),(8,t190460)])
theorem t165154_ok : checkTreeNode 12 85 13 [1,8,3,0,10,4,0,6,0,2,5] [] [] t165154 = true := by
  dsimp only [t165154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190457_ok,t190458_ok,t190459_ok,t190460_ok]
  decide +kernel
def t128340 : CertTree := (.advance 0 3 t165155)
theorem t128340_ok : checkTreeNode 12 85 12 [1,8,3,0,6,0,4,10,0,2,5] [] [] t128340 = true := by
  dsimp only [t128340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165155_ok]
  decide +kernel
def t128339 : CertTree := (.advance 0 3 t165154)
theorem t128339_ok : checkTreeNode 12 85 12 [1,8,3,0,10,4,0,6,0,2,5] [] [] t128339 = true := by
  dsimp only [t128339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165154_ok]
  decide +kernel
def t90913 : CertTree := (.conflictDup 0 3 8 10)
theorem t90913_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,4,0,10,2,5] [] [] t90913 = true := by
  decide +kernel
def t90912 : CertTree := (.advance 1 3 t128340)
theorem t90912_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,4,10,0,2,5] [] [] t90912 = true := by
  dsimp only [t90912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128340_ok]
  decide +kernel
def t90911 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t90911_ok : checkTreeNode 12 85 11 [1,8,3,0,6,10,4,0,0,2,5] [] [] t90911 = true := by
  decide +kernel
def t90910 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t90910_ok : checkTreeNode 12 85 11 [1,8,3,10,6,0,4,0,0,2,5] [] [] t90910 = true := by
  decide +kernel
def t90909 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t90909_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,4,0,0,2,5] [10] [] t90909 = true := by
  decide +kernel
def t90908 : CertTree := (.conflictDup 0 3 8 10)
theorem t90908_ok : checkTreeNode 12 85 11 [1,8,3,0,0,4,0,6,10,2,5] [] [] t90908 = true := by
  decide +kernel
def t90907 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t90907_ok : checkTreeNode 12 85 11 [1,8,3,0,0,4,10,6,0,2,5] [] [] t90907 = true := by
  decide +kernel
def t90906 : CertTree := (.advance 1 3 t128339)
theorem t90906_ok : checkTreeNode 12 85 11 [1,8,3,0,10,4,0,6,0,2,5] [] [] t90906 = true := by
  dsimp only [t90906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128339_ok]
  decide +kernel
def t90905 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t90905_ok : checkTreeNode 12 85 11 [1,8,3,10,0,4,0,6,0,2,5] [] [] t90905 = true := by
  decide +kernel
def t90904 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t90904_ok : checkTreeNode 12 85 11 [1,8,3,0,0,4,0,6,0,2,5] [10] [] t90904 = true := by
  decide +kernel
def t54608 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54608_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,4,8,9,2,5] [] [] t54608 = true := by
  decide +kernel
def t54607 : CertTree := (.dual 10002 [(417,p 0x2e5a502d2716930f1c83162882),(1666,p 0x16948b10830e1882)] [])
theorem t54607_ok : checkTreeNode 12 85 10 [1,0,3,0,6,9,4,8,0,2,5] [] [] t54607 = true := by
  decide +kernel
def t54606 : CertTree := (.conflictDup 2 4 6 8)
theorem t54606_ok : checkTreeNode 12 85 10 [1,0,3,9,6,0,4,8,0,2,5] [] [] t54606 = true := by
  decide +kernel
def t54605 : CertTree := (.conflictDup 1 3 6 8)
theorem t54605_ok : checkTreeNode 12 85 10 [1,9,3,0,6,0,4,8,0,2,5] [] [] t54605 = true := by
  decide +kernel
def t54604 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54604_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,4,8,0,2,5] [9] [] t54604 = true := by
  decide +kernel
def t54603 : CertTree := (.branch false t90909 [(3,t90910),(5,t90911),(7,t90912),(8,t90913)])
theorem t54603_ok : checkTreeNode 12 85 10 [1,8,3,0,6,0,4,0,0,2,5] [] [] t54603 = true := by
  dsimp only [t54603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90909_ok,t90910_ok,t90911_ok,t90912_ok,t90913_ok]
  decide +kernel
def t54602 : CertTree := (.dual 5 [(1,p 0x1120e60e728d14830e1882)] [])
theorem t54602_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,0,6,9,2,5] [] [] t54602 = true := by
  decide +kernel
def t54601 : CertTree := (.dual 9999 [(567,p 0x5cb4a05a4e2d261492911c831a3082),(412,p 0xb94940910830e1882),(670,p 0x10840e1882)] [])
theorem t54601_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,9,6,0,2,5] [] [] t54601 = true := by
  decide +kernel
def t54600 : CertTree := (.conflictDup 2 4 4 6)
theorem t54600_ok : checkTreeNode 12 85 10 [1,0,3,9,8,4,0,6,0,2,5] [] [] t54600 = true := by
  decide +kernel
def t54599 : CertTree := (.conflictDup 1 3 4 6)
theorem t54599_ok : checkTreeNode 12 85 10 [1,9,3,0,8,4,0,6,0,2,5] [] [] t54599 = true := by
  decide +kernel
def t54598 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54598_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,0,6,0,2,5] [9] [] t54598 = true := by
  decide +kernel
def t54597 : CertTree := (.branch false t90904 [(3,t90905),(4,t90906),(6,t90907),(8,t90908)])
theorem t54597_ok : checkTreeNode 12 85 10 [1,8,3,0,0,4,0,6,0,2,5] [] [] t54597 = true := by
  dsimp only [t54597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90904_ok,t90905_ok,t90906_ok,t90907_ok,t90908_ok]
  decide +kernel
def t54596 : CertTree := (.dual 5 [(1,p 0x1120e60e728d14830e1882)] [])
theorem t54596_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,0,8,9,2,5] [] [] t54596 = true := by
  decide +kernel
def t54595 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t54595_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,9,8,0,2,5] [] [] t54595 = true := by
  decide +kernel
def t54594 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54594_ok : checkTreeNode 12 85 10 [1,0,3,9,6,4,0,8,0,2,5] [] [] t54594 = true := by
  decide +kernel
def t54593 : CertTree := (.conflictDup 0 2 4 6)
theorem t54593_ok : checkTreeNode 12 85 10 [1,9,3,0,6,4,0,8,0,2,5] [] [] t54593 = true := by
  decide +kernel
def t54592 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54592_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,0,8,0,2,5] [9] [] t54592 = true := by
  decide +kernel
def t29123 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t29123_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,4,0,8,2,5] [] [] t29123 = true := by
  decide +kernel
def t29122 : CertTree := (.branch false t54604 [(1,t54605),(3,t54606),(5,t54607),(8,t54608)])
theorem t29122_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,4,8,0,2,5] [] [] t29122 = true := by
  dsimp only [t29122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54604_ok,t54605_ok,t54606_ok,t54607_ok,t54608_ok]
  decide +kernel
def t29121 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482911c831a3082),(909,p 0x2e890838b10830e1882),(454,p 0xaa2420e10840e1882)] [])
theorem t29121_ok : checkTreeNode 12 85 9 [1,0,3,0,6,8,4,0,0,2,5] [] [] t29121 = true := by
  decide +kernel
def t29120 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t29120_ok : checkTreeNode 12 85 9 [1,0,3,8,6,0,4,0,0,2,5] [] [] t29120 = true := by
  decide +kernel
def t29119 : CertTree := (.advance 0 2 t54603)
theorem t29119_ok : checkTreeNode 12 85 9 [1,8,3,0,6,0,4,0,0,2,5] [] [] t29119 = true := by
  dsimp only [t29119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54603_ok]
  decide +kernel
def t29118 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29118_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,4,0,0,2,5] [8] [] t29118 = true := by
  decide +kernel
def t29117 : CertTree := (.dual 10002 [(311,p 0x2e49cc44f1883162882),(75,p 0x2a41cc3cd1483122082),(634,p 0x2641cc3cd1483122082),(112,p 0x2639cc3cb1483122082),(74,p 0x2639cc3cb14830e1882),(249,p 0x1e39cc3c910830e1882),(75,p 0x1e39cc34910830e1882),(174,p 0x1e39cc18a50e1882),(75,p 0x39ce18a50e1882)] [])
theorem t29117_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,0,6,8,2,5] [] [] t29117 = true := by
  decide +kernel
def t29116 : CertTree := (.dual 10001 [(263,p 0xb96940b49c5a4c4511c831a3082),(395,p 0xb96940b49c524c44f1883122082),(1250,p 0x525234910830e1882)] [])
theorem t29116_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,8,6,0,2,5] [] [] t29116 = true := by
  decide +kernel
def t29115 : CertTree := (.branch false t54598 [(1,t54599),(3,t54600),(6,t54601),(8,t54602)])
theorem t29115_ok : checkTreeNode 12 85 9 [1,0,3,0,8,4,0,6,0,2,5] [] [] t29115 = true := by
  dsimp only [t29115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54598_ok,t54599_ok,t54600_ok,t54601_ok,t54602_ok]
  decide +kernel
def t29114 : CertTree := (.dual 10003 [(469,p 0xb96941320e61e314818a3122082),(625,p 0xb96941320e61e314814a3122082),(469,p 0xb94941120e61e314814a3122082),(156,p 0x2239cc14a50e1882)] [])
theorem t29114_ok : checkTreeNode 12 85 9 [1,0,3,8,0,4,0,6,0,2,5] [] [] t29114 = true := by
  decide +kernel
def t29113 : CertTree := (.advance 0 2 t54597)
theorem t29113_ok : checkTreeNode 12 85 9 [1,8,3,0,0,4,0,6,0,2,5] [] [] t29113 = true := by
  dsimp only [t29113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54597_ok]
  decide +kernel
def t29112 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29112_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,0,6,0,2,5] [8] [] t29112 = true := by
  decide +kernel
def t29111 : CertTree := (.conflictDup 5 7 8 10)
theorem t29111_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,6,0,8,2,5] [] [] t29111 = true := by
  decide +kernel
def t29110 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t29110_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,6,8,0,2,5] [] [] t29110 = true := by
  decide +kernel
def t29109 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482911c831a3082),(909,p 0x2e890838b10830e1882),(454,p 0xaa2420e10840e1882)] [])
theorem t29109_ok : checkTreeNode 12 85 9 [1,0,3,0,8,4,6,0,0,2,5] [] [] t29109 = true := by
  decide +kernel
def t29108 : CertTree := (.dual 9999 [(411,p 0xbae5a0e2d062239481ca3162882),(753,p 0xbaa420e21061e314814a3122082),(206,p 0xba2420e14a50e1882),(137,p 0xaa2420e14a50e1882),(205,p 0x2a421014a50e1882)] [])
theorem t29108_ok : checkTreeNode 12 85 9 [1,0,3,8,0,4,6,0,0,2,5] [] [] t29108 = true := by
  decide +kernel
def t29107 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t29107_ok : checkTreeNode 12 85 9 [1,8,3,0,0,4,6,0,0,2,5] [] [] t29107 = true := by
  decide +kernel
def t29106 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t29106_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,6,0,0,2,5] [8] [] t29106 = true := by
  decide +kernel
def t29105 : CertTree := (.conflictDup 4 6 8 10)
theorem t29105_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,0,8,2,5] [] [] t29105 = true := by
  decide +kernel
def t29104 : CertTree := (.branch false t54592 [(1,t54593),(3,t54594),(6,t54595),(8,t54596)])
theorem t29104_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,8,0,2,5] [] [] t29104 = true := by
  dsimp only [t29104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54592_ok,t54593_ok,t54594_ok,t54595_ok,t54596_ok]
  decide +kernel
def t29103 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482911c831a3082),(909,p 0x2e890838b10830e1882),(454,p 0xaa2420e10840e1882)] [])
theorem t29103_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,8,0,0,2,5] [] [] t29103 = true := by
  decide +kernel
def t29102 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29102_ok : checkTreeNode 12 85 9 [1,0,3,8,6,4,0,0,0,2,5] [] [] t29102 = true := by
  decide +kernel
def t29101 : CertTree := (.dual 10000 [(769,p 0x5d544739858841842082102),(1539,p 0x5513c73982108),(1538,p 0x1544739c2108),(3077,p 0x44739c2108)] [])
theorem t29101_ok : checkTreeNode 12 85 9 [1,8,3,0,6,4,0,0,0,2,5] [] [] t29101 = true := by
  decide +kernel
def t29100 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29100_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,0,0,2,5] [8] [] t29100 = true := by
  decide +kernel
def t14823 : CertTree := (.branch false t29118 [(1,t29119),(3,t29120),(5,t29121),(7,t29122),(8,t29123)])
theorem t14823_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,4,0,0,2,5] [] [] t14823 = true := by
  dsimp only [t14823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29118_ok,t29119_ok,t29120_ok,t29121_ok,t29122_ok,t29123_ok]
  decide +kernel
def t14822 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t14822_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,0,7,2,6] [] [] t14822 = true := by
  decide +kernel
def t14821 : CertTree := (.dual 10001 [(811,p 0xb96940b49c990628f1883162882),(270,p 0xb96940949c890628b14830e1882),(135,p 0xd18c50a1082),(1081,p 0xa1082)] [])
theorem t14821_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,7,0,2,6] [] [] t14821 = true := by
  decide +kernel
def t14820 : CertTree := (.dual 10000 [(117,p 0xbae5a0e250610828f1c83162882),(430,p 0xbae5a0e250610828f1883162882),(117,p 0xbae5a0e210610828f1883162882),(78,p 0x5d72d0710830b1483122082),(860,p 0x2e890838910830e1882),(195,p 0x26890838910830e1882)] [])
theorem t14820_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,4,0,0,2,6] [] [] t14820 = true := by
  decide +kernel
def t14819 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t14819_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,4,0,0,2,6] [] [] t14819 = true := by
  decide +kernel
def t14818 : CertTree := (.conflictDup 0 2 9 11)
theorem t14818_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,4,0,0,2,6] [] [] t14818 = true := by
  decide +kernel
def t14817 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14817_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,0,0,2,6] [7] [] t14817 = true := by
  decide +kernel
def t14816 : CertTree := (.branch false t29112 [(1,t29113),(3,t29114),(4,t29115),(6,t29116),(8,t29117)])
theorem t14816_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,6,0,2,5] [] [] t14816 = true := by
  dsimp only [t14816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29112_ok,t29113_ok,t29114_ok,t29115_ok,t29116_ok,t29117_ok]
  decide +kernel
def t14815 : CertTree := (.branch false t29106 [(1,t29107),(3,t29108),(4,t29109),(7,t29110),(8,t29111)])
theorem t14815_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,6,0,0,2,5] [] [] t14815 = true := by
  dsimp only [t14815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29106_ok,t29107_ok,t29108_ok,t29109_ok,t29110_ok,t29111_ok]
  decide +kernel
def t14814 : CertTree := (.branch false t29100 [(1,t29101),(3,t29102),(6,t29103),(7,t29104),(8,t29105)])
theorem t14814_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,0,0,0,2,5] [] [] t14814 = true := by
  dsimp only [t14814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29100_ok,t29101_ok,t29102_ok,t29103_ok,t29104_ok,t29105_ok]
  decide +kernel
def t14813 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14813_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,5,7,2,6] [] [] t14813 = true := by
  decide +kernel
def t14812 : CertTree := (.dual 10002 [(268,p 0xb96940b49c5a4c4d120831a3082),(357,p 0xb96940b49c524c44d1883122082),(1295,p 0x264a5034910830e1882)] [])
theorem t14812_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,7,5,0,2,6] [] [] t14812 = true := by
  decide +kernel
def t14811 : CertTree := (.dual 9998 [(769,p 0xb96941320e610728d1883122082),(769,p 0xb96941120e610728d14830e1882),(1154,p 0xa1082)] [])
theorem t14811_ok : checkTreeNode 12 85 8 [1,0,3,0,7,4,0,5,0,2,6] [] [] t14811 = true := by
  decide +kernel
def t14810 : CertTree := (.dual 10002 [(294,p 0xb9694172ce622414820a31a3082),(294,p 0xb96941320e61e314814a3122082),(883,p 0x5ca4a0890730d18a4122082)] [])
theorem t14810_ok : checkTreeNode 12 85 8 [1,0,3,7,0,4,0,5,0,2,6] [] [] t14810 = true := by
  decide +kernel
def t14809 : CertTree := (.conflictDup 0 2 9 11)
theorem t14809_ok : checkTreeNode 12 85 8 [1,7,3,0,0,4,0,5,0,2,6] [] [] t14809 = true := by
  decide +kernel
def t14808 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14808_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,5,0,2,6] [7] [] t14808 = true := by
  decide +kernel
def t6926 : CertTree := (.dual 10002 [(268,p 0xb96839544f1c83162882),(357,p 0xb9683913cd1483122082),(357,p 0xa90838f3cb14830e1882),(714,p 0x890838f34b10830e1882),(358,p 0x890838f34910830e1882)] [])
theorem t6926_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,0,6,2,5] [] [] t6926 = true := by
  decide +kernel
def t6925 : CertTree := (.dual 10002 [(556,p 0x172d2816939344f1883162882),(555,p 0x172d2814939144b1483122082),(556,p 0x3cb10840e1882)] [])
theorem t6925_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,6,0,2,5] [] [] t6925 = true := by
  decide +kernel
def t6924 : CertTree := (.dual 10000 [(588,p 0x175cb41c520c44f1c83162882),(98,p 0x1744841c420c3cb1483122082),(294,p 0x1744841c420c3c910830e1882),(98,p 0xba2420e3c910830e1882),(491,p 0xba2420e34910830e1882),(294,p 0xaa2420e2c910830e1882)] [])
theorem t6924_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,4,0,0,2,5] [] [] t6924 = true := by
  decide +kernel
def t6923 : CertTree := (.advance 9 11 t14823)
theorem t6923_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,4,0,0,2,5] [] [] t6923 = true := by
  dsimp only [t6923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14823_ok]
  decide +kernel
def t6922 : CertTree := (.dual 50 [(1,p 0x175cb41caa239481ca3162882),(2,p 0x175cb41c9a239481ca3162882),(1,p 0x175cb41c99e39481ca3162882),(3,p 0x2e890838f14a5122082)] [])
theorem t6922_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,4,0,0,2,5] [] [] t6922 = true := by
  decide +kernel
def t6921 : CertTree := (.conflictDup 0 2 9 11)
theorem t6921_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,4,0,0,2,5] [] [] t6921 = true := by
  decide +kernel
def t6920 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t6920_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,0,0,2,5] [6] [] t6920 = true := by
  decide +kernel
def t6919 : CertTree := (.branch false t14817 [(1,t14818),(3,t14819),(5,t14820),(7,t14821),(8,t14822)])
theorem t6919_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,4,0,0,2,6] [] [] t6919 = true := by
  dsimp only [t6919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14817_ok,t14818_ok,t14819_ok,t14820_ok,t14821_ok,t14822_ok]
  decide +kernel
def t6918 : CertTree := (.dual 10000 [(117,p 0x5cb5a85ad25cb41c990628f1c83162882),(430,p 0x5cb5a85ad25cb41c990628f1883162882),(117,p 0x5cb5a85ad25cb41c890628f1883162882),(78,p 0x5cb5a85ad25cb41c88e628b1483122082),(860,p 0x5cb5a85ad244841c78c628910830e1882),(195,p 0xb96b51121070e630910830e1882),(3203,p 0x5ad6)] [])
theorem t6918_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,4,0,6,2,0] [] [] t6918 = true := by
  decide +kernel
def t6917 : CertTree := (.dual 9998 [(526,p 0x5cb5a8b96940b49c990628f1883162882),(181,p 0x5cb5a8b96940b49c990628b1483162882),(115,p 0x5cb5a8b96940b49c990628b1483122082),(181,p 0x5cb5a8b96940b49c890628b1483122082),(148,p 0x2e5ad4252910630910830e1882),(148,p 0x5cb5a8418c10840e1882),(543,p 0x5cb5a8318c10840a1082),(148,p 0x2e5ad418c60a1082)] [])
theorem t6917_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,4,6,0,2,0] [] [] t6917 = true := by
  decide +kernel
def t6916 : CertTree := (.dual 10000 [(106,p 0x5cb5a8bae5a0e2d0616829120831e3882),(639,p 0x5cb5a8bae5a0e210610828f1483162882),(851,p 0x5cb5a8ba2420e14840e1882),(106,p 0x2e5ad425290a1082),(3298,p 0x5ad6)] [])
theorem t6916_ok : checkTreeNode 12 85 7 [1,0,3,0,5,6,4,0,0,2,0] [] [] t6916 = true := by
  decide +kernel
def t6915 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4c8314398818c3162882),(1,p 0x2e5ad45d7250722398a18c4122082),(2,p 0x2e5ad45d7210722398a18c4122082),(3,p 0x172d6a2e890838f18c50e1882),(1,p 0x5cb5a8421018c60a1082),(15,p 0x5ad6)] [])
theorem t6915_ok : checkTreeNode 12 85 7 [1,0,3,6,5,0,4,0,0,2,0] [] [] t6915 = true := by
  decide +kernel
def t6914 : CertTree := (.dual 10000 [(106,p 0x5cb5a8bae5a0e5cb31489041872083902),(639,p 0x5cb5a8bae5a0e44831478a41852082902),(851,p 0x5cb5a8ba2420e3c63142908),(106,p 0x5cb5a84a52),(3298,p 0x5ad6)] [])
theorem t6914_ok : checkTreeNode 12 85 7 [1,6,3,0,5,0,4,0,0,2,0] [] [] t6914 = true := by
  decide +kernel
def t6913 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f1883162882),(1,p 0xb96b5175c941c88e628d1483122082),(2,p 0xb96b5175c841c88e628d1083122082),(3,p 0x2e5ad45d121071e318a14840e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t6913_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,4,0,0,2,0] [6] [] t6913 = true := by
  decide +kernel
def t6912 : CertTree := (.dual 10003 [(313,p 0xbae59cc4cf1c83162882),(312,p 0xbaa49cc3cd1883122082),(938,p 0x99e39cc34b10830e1882),(468,p 0x99e39cc34910830e1882)] [])
theorem t6912_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,0,6,2,5] [] [] t6912 = true := by
  decide +kernel
def t6911 : CertTree := (.advance 9 11 t14816)
theorem t6911_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,6,0,2,5] [] [] t6911 = true := by
  dsimp only [t6911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14816_ok]
  decide +kernel
def t6910 : CertTree := (.advance 9 11 t14815)
theorem t6910_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,6,0,0,2,5] [] [] t6910 = true := by
  dsimp only [t6910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14815_ok]
  decide +kernel
def t6909 : CertTree := (.advance 9 11 t14814)
theorem t6909_ok : checkTreeNode 12 85 7 [1,0,3,0,6,4,0,0,0,2,5] [] [] t6909 = true := by
  dsimp only [t6909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14814_ok]
  decide +kernel
def t6908 : CertTree := (.dual 10002 [(833,p 0x175d324e61e394818a3122082),(834,p 0xba6890730d18a4122082)] [])
theorem t6908_ok : checkTreeNode 12 85 7 [1,0,3,6,0,4,0,0,0,2,5] [] [] t6908 = true := by
  decide +kernel
def t6907 : CertTree := (.conflictDup 0 2 9 11)
theorem t6907_ok : checkTreeNode 12 85 7 [1,6,3,0,0,4,0,0,0,2,5] [] [] t6907 = true := by
  decide +kernel
def t6906 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t6906_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,0,0,2,5] [6] [] t6906 = true := by
  decide +kernel
def t6905 : CertTree := (.branch false t14808 [(1,t14809),(3,t14810),(4,t14811),(6,t14812),(8,t14813)])
theorem t6905_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,5,0,2,6] [] [] t6905 = true := by
  dsimp only [t6905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14808_ok,t14809_ok,t14810_ok,t14811_ok,t14812_ok,t14813_ok]
  decide +kernel
def t6904 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f1883162882),(1,p 0x5cb5a85ad22d682641cc3cd1483122082),(2,p 0x5cb5a85ad22d682241cc3cd1083122082),(3,p 0xb96b50b5a488e730d14840e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t6904_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,5,6,2,0] [] [] t6904 = true := by
  decide +kernel
def t6903 : CertTree := (.dual 9998 [(526,p 0x5cb5a8b96940b49c4a4c44f1883162882),(181,p 0x5cb5a8b96940b49c4a4c44b1483162882),(115,p 0x5cb5a8b96940b49c4a4c44b1483122082),(181,p 0x2e5ad45cb4a05a4e44b1483122082),(148,p 0x5cb5a84a522c910830e1882),(148,p 0xb96b50b10840e1882),(543,p 0xb96b50b10840a1082),(148,p 0x2e5ad414a50a1082)] [])
theorem t6903_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,6,5,0,2,0] [] [] t6903 = true := by
  decide +kernel
def t6902 : CertTree := (.dual 10002 [(319,p 0x5cb5a8b96941528e610728d1883162882),(426,p 0x5cb5a8b96941320e610728d1883162882),(319,p 0x5cb5a8b96941320e610728d1883122082),(532,p 0x5cb5a8a9294111ce60e1882)] [])
theorem t6902_ok : checkTreeNode 12 85 7 [1,0,3,0,6,4,0,5,0,2,0] [] [] t6902 = true := by
  decide +kernel
def t6901 : CertTree := (.dual 10000 [(60,p 0x5cb5a8b96941320e61e39481ca3162882),(181,p 0x5cb5a8b96941320e61e39481ca3122082),(964,p 0x5cb5a8b96941320e61e314814a3122082),(60,p 0x5cb5a8b94941320e61e314814a3122082),(181,p 0x5cb5a8b92941120e61e314814a3122082),(120,p 0xb96b50b4a488e730d14a4122082),(121,p 0x2e5ad425292239cc14a50e1882)] [])
theorem t6901_ok : checkTreeNode 12 85 7 [1,0,3,6,0,4,0,5,0,2,0] [] [] t6901 = true := by
  decide +kernel
def t6900 : CertTree := (.dual 10000 [(196,p 0x5cb5a8b96941520e61e78c41862083102),(588,p 0x5cb5a8b96941120e61e68841842082102),(196,p 0x5cb5a8b94941120e61a48841842082102),(785,p 0x172d6a1494911ce61a2108),(392,p 0x5cb5a852521ce71a2108),(784,p 0x5cb5a852521ce7162108),(1177,p 0x2e5ad41ce7162108)] [])
theorem t6900_ok : checkTreeNode 12 85 7 [1,6,3,0,0,4,0,5,0,2,0] [] [] t6900 = true := by
  decide +kernel
def t6899 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f1883162882),(1,p 0xb96b5172d282641cc3cd1483122082),(2,p 0xb96b5172d282241cc3cd1083122082),(3,p 0xb96b50b4a488e730d14840e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t6899_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,5,0,2,0] [6] [] t6899 = true := by
  decide +kernel
def t2603 : CertTree := (.branch false t6920 [(1,t6921),(3,t6922),(4,t6923),(5,t6924),(7,t6925),(8,t6926)])
theorem t2603_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,4,0,0,2,5] [] [] t2603 = true := by
  dsimp only [t2603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6920_ok,t6921_ok,t6922_ok,t6923_ok,t6924_ok,t6925_ok,t6926_ok]
  decide +kernel
def t2602 : CertTree := (.dual 10000 [(68,p 0xb96b50b5a4b96839754f1c83162882),(274,p 0xb96b50b5a4b9683953cf1c83162882),(754,p 0xb96b50b5a4b94838f3cb1483122082),(685,p 0x2e5ad42d6910840f2c910830e1882),(1575,p 0x172d6a1a294a)] [])
theorem t2602_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,4,0,5,2,0] [] [] t2602 = true := by
  decide +kernel
def t2601 : CertTree := (.dual 9998 [(526,p 0xb96b5172d2816939344f1883162882),(181,p 0xb96b5172d2816939344b1483162882),(115,p 0xb96b5172d2816939344b1483122082),(181,p 0xb96b5172d2816939144b1483122082),(148,p 0x172d6a1294912c910830e1882),(148,p 0x2e5ad444b10840e1882),(543,p 0x2e5ad434b10840a1082),(148,p 0xb96b50d14a50a1082)] [])
theorem t2601_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,4,5,0,2,0] [] [] t2601 = true := by
  decide +kernel
def t2600 : CertTree := (.dual 10000 [(625,p 0xb96b5175cb41c5a0c44f1c83162882),(312,p 0xb96b51544841c420c34910830e1882),(938,p 0x172d6a2a421034910830e1882)] [])
theorem t2600_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,4,0,0,2,0] [] [] t2600 = true := by
  decide +kernel
def t2599 : CertTree := (.branch false t6913 [(1,t6914),(3,t6915),(5,t6916),(7,t6917),(8,t6918),(10,t6919)])
theorem t2599_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,4,0,0,2,0] [] [] t2599 = true := by
  dsimp only [t2599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6913_ok,t6914_ok,t6915_ok,t6916_ok,t6917_ok,t6918_ok,t6919_ok]
  decide +kernel
def t2598 : CertTree := (.dual 10001 [(60,p 0xb96b5175c941c89e39481ca3162882),(181,p 0xb96b5175c941c89e39481ca3122082),(964,p 0xb96b5175c941c89e314814a3122082),(60,p 0xb96b51754941c89e314814a3122082),(181,p 0xb96b5174c841c89e314814a3122082),(120,p 0x5cb5a8ba2420e3cd14a4122082),(121,p 0x172d6a26890838f14a50e1882)] [])
theorem t2598_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,4,0,0,2,0] [] [] t2598 = true := by
  decide +kernel
def t2597 : CertTree := (.dual 10000 [(806,p 0xb96b5175c941c89e68a41842082102),(162,p 0xb96b51754841c79a58841842082102),(80,p 0x2e5ad45d521071e6962106),(162,p 0x2e5ad45d121071e6962106),(484,p 0xb96b51744841c79a2908),(241,p 0xb96b51744841c79a2108),(162,p 0x2e5ad45c84207962108),(1451,p 0xb96b5084206962108)] [])
theorem t2597_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,4,0,0,2,0] [] [] t2597 = true := by
  decide +kernel
def t2596 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f1883162882),(1,p 0x172d6a2eb9283913cd1483122082),(2,p 0x172d6a2eb9083913cd1083122082),(3,p 0x5cb5a8ba2420e3cd14840e1882),(1,p 0x5cb5a8421034b10840a1082),(15,p 0x5ad6)] [])
theorem t2596_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,4,0,0,2,0] [5] [] t2596 = true := by
  decide +kernel
def t2595 : CertTree := (.branch false t6906 [(1,t6907),(3,t6908),(4,t6909),(6,t6910),(7,t6911),(8,t6912)])
theorem t2595_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,0,0,0,2,5] [] [] t2595 = true := by
  dsimp only [t2595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6906_ok,t6907_ok,t6908_ok,t6909_ok,t6910_ok,t6911_ok,t6912_ok]
  decide +kernel
def t2594 : CertTree := (.dual 9998 [(52,p 0xb96b50b5a4bae59cc5cf1c831a3082),(156,p 0xb96b50b5a4bae59cc4cf1c831a3082),(625,p 0xb96b50b5a4ba641cc3cd1883122082),(313,p 0xb96b50b5a4ba241cc3c910830e1882),(729,p 0xb96b50b5a489e39cc34910830e1882)] [])
theorem t2594_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,0,0,5,2,0] [] [] t2594 = true := by
  decide +kernel
def t2593 : CertTree := (.branch false t6899 [(1,t6900),(3,t6901),(4,t6902),(6,t6903),(8,t6904),(10,t6905)])
theorem t2593_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,0,5,0,2,0] [] [] t2593 = true := by
  dsimp only [t2593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6899_ok,t6900_ok,t6901_ok,t6902_ok,t6903_ok,t6904_ok,t6905_ok]
  decide +kernel
def t2592 : CertTree := (.dual 10000 [(625,p 0xb96b5175cb41c5a0c44f1c83162882),(312,p 0xb96b51544841c420c34910830e1882),(938,p 0x172d6a2a421034910830e1882)] [])
theorem t2592_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,5,0,0,2,0] [] [] t2592 = true := by
  decide +kernel
def t2591 : CertTree := (.dual 9999 [(387,p 0xb96b5175d728e614728f1c831a3082),(458,p 0xb96b5175d120e610728d1883122082),(176,p 0xb96b5175511ce60e728b14830e1882),(71,p 0x5cb5a8aa278e730b10830e1882),(598,p 0x2e5ad45511ce70e1882)] [])
theorem t2591_ok : checkTreeNode 12 85 6 [1,0,3,0,5,4,0,0,0,2,0] [] [] t2591 = true := by
  decide +kernel
def t2590 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t2590_ok : checkTreeNode 12 85 6 [1,0,3,5,0,4,0,0,0,2,0] [] [] t2590 = true := by
  decide +kernel
def t2589 : CertTree := (.dual 10000 [(806,p 0xb96b5175d320e61e68a41842082102),(162,p 0xb96b5175511ce61a58841842082102),(80,p 0x2e5ad45d54473986962106),(162,p 0x2e5ad45d14473986962106),(484,p 0xb96b5174511ce61a2908),(241,p 0xb96b5174511ce61a2108),(162,p 0xb96b51744f1ce6162108),(1451,p 0xb96b5111ce7162108)] [])
theorem t2589_ok : checkTreeNode 12 85 6 [1,5,3,0,0,4,0,0,0,2,0] [] [] t2589 = true := by
  decide +kernel
def t2588 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f1883162882),(1,p 0x172d6a2eba641cc3cd1483122082),(2,p 0x172d6a2eba241cc3cd1083122082),(3,p 0x5cb5a8ba288e730d14840e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2588_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,0,0,0,2,0] [5] [] t2588 = true := by
  decide +kernel
def t798 : CertTree := (.branch false t2596 [(1,t2597),(3,t2598),(4,t2599),(5,t2600),(7,t2601),(8,t2602),(10,t2603)])
theorem t798_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,4,0,0,2,0] [] [] t798 = true := by
  dsimp only [t798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2596_ok,t2597_ok,t2598_ok,t2599_ok,t2600_ok,t2601_ok,t2602_ok,t2603_ok]
  decide +kernel
def t797 : CertTree := (.branch false t2588 [(1,t2589),(3,t2590),(4,t2591),(6,t2592),(7,t2593),(8,t2594),(10,t2595)])
theorem t797_ok : checkTreeNode 12 85 5 [1,0,3,0,0,4,0,0,0,2,0] [] [] t797 = true := by
  dsimp only [t797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2588_ok,t2589_ok,t2590_ok,t2591_ok,t2592_ok,t2593_ok,t2594_ok,t2595_ok]
  decide +kernel
end Pure12L85
