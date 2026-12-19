import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t11594 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t11594_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,3,7,6,5,4] [] [] t11594 = true := by
  decide +kernel
def t11593 : CertTree := (.dual 80 [(5,p 0x5cb41c520c44f1c83162882),(2,p 0x54941c420c34910830e1882),(8,p 0x421034910830e1882)] [])
theorem t11593_ok : checkTreeNode 12 85 8 [1,0,2,0,0,7,3,0,6,5,4] [] [] t11593 = true := by
  decide +kernel
def t11592 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11592_ok : checkTreeNode 12 85 8 [1,0,2,0,7,0,3,0,6,5,4] [] [] t11592 = true := by
  decide +kernel
def t11591 : CertTree := (.conflictDup 2 4 9 11)
theorem t11591_ok : checkTreeNode 12 85 8 [1,0,2,7,0,0,3,0,6,5,4] [] [] t11591 = true := by
  decide +kernel
def t11590 : CertTree := (.conflictDup 1 3 9 11)
theorem t11590_ok : checkTreeNode 12 85 8 [1,7,2,0,0,0,3,0,6,5,4] [] [] t11590 = true := by
  decide +kernel
def t11589 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t11589_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,3,0,6,5,4] [7] [] t11589 = true := by
  decide +kernel
def t11588 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11588_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,3,0,7,5,4] [] [] t11588 = true := by
  decide +kernel
def t11587 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(139,p 0xb96940b49c890628b1483122082),(417,p 0x4a521cc60e1882),(208,p 0xe1882)] [])
theorem t11587_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,3,7,0,5,4] [] [] t11587 = true := by
  decide +kernel
def t11586 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t11586_ok : checkTreeNode 12 85 8 [1,0,2,0,6,7,3,0,0,5,4] [] [] t11586 = true := by
  decide +kernel
def t11585 : CertTree := (.conflictDup 2 4 9 11)
theorem t11585_ok : checkTreeNode 12 85 8 [1,0,2,7,6,0,3,0,0,5,4] [] [] t11585 = true := by
  decide +kernel
def t11584 : CertTree := (.conflictDup 1 3 9 11)
theorem t11584_ok : checkTreeNode 12 85 8 [1,7,2,0,6,0,3,0,0,5,4] [] [] t11584 = true := by
  decide +kernel
def t11583 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11583_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,3,0,0,5,4] [7] [] t11583 = true := by
  decide +kernel
def t11582 : CertTree := (.conflictDup 6 8 9 11)
theorem t11582_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,3,7,5,6,4] [] [] t11582 = true := by
  decide +kernel
def t11581 : CertTree := (.conflictDup 5 7 9 11)
theorem t11581_ok : checkTreeNode 12 85 8 [1,0,2,0,0,7,3,0,5,6,4] [] [] t11581 = true := by
  decide +kernel
def t11580 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11580_ok : checkTreeNode 12 85 8 [1,0,2,0,7,0,3,0,5,6,4] [] [] t11580 = true := by
  decide +kernel
def t11579 : CertTree := (.dual 10001 [(60,p 0x5c941c89e39481ca3162882),(181,p 0x5c941c89e39481ca3122082),(964,p 0x5c941c89e314814a3122082),(60,p 0x54941c89e314814a3122082),(181,p 0x4c841c89e314814a3122082),(120,p 0x22420e3cd14a4122082),(121,p 0x890838f14a50e1882)] [])
theorem t11579_ok : checkTreeNode 12 85 8 [1,0,2,7,0,0,3,0,5,6,4] [] [] t11579 = true := by
  decide +kernel
def t11578 : CertTree := (.conflictDup 0 3 9 11)
theorem t11578_ok : checkTreeNode 12 85 8 [1,7,2,0,0,0,3,0,5,6,4] [] [] t11578 = true := by
  decide +kernel
def t11577 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t11577_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,3,0,5,6,4] [7] [] t11577 = true := by
  decide +kernel
def t11576 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11576_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,3,0,7,6,4] [] [] t11576 = true := by
  decide +kernel
def t11575 : CertTree := (.conflictDup 6 8 9 11)
theorem t11575_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,3,7,0,6,4] [] [] t11575 = true := by
  decide +kernel
def t11574 : CertTree := (.conflictDup 5 7 9 11)
theorem t11574_ok : checkTreeNode 12 85 8 [1,0,2,0,5,7,3,0,0,6,4] [] [] t11574 = true := by
  decide +kernel
def t11573 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t11573_ok : checkTreeNode 12 85 8 [1,0,2,7,5,0,3,0,0,6,4] [] [] t11573 = true := by
  decide +kernel
def t11572 : CertTree := (.conflictDup 0 3 9 11)
theorem t11572_ok : checkTreeNode 12 85 8 [1,7,2,0,5,0,3,0,0,6,4] [] [] t11572 = true := by
  decide +kernel
def t11571 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11571_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,3,0,0,6,4] [7] [] t11571 = true := by
  decide +kernel
def t11570 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t11570_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,3,0,7,4,5] [] [] t11570 = true := by
  decide +kernel
def t11569 : CertTree := (.dual 10000 [(357,p 0xb96940b49c990628f1883162882),(536,p 0xb96940b49c890628d1883162882),(178,p 0xb94940949c890628b14830e1882),(536,p 0x12948d18c50e1882)] [])
theorem t11569_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,3,7,0,4,5] [] [] t11569 = true := by
  decide +kernel
def t11568 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t11568_ok : checkTreeNode 12 85 8 [1,0,2,0,6,7,3,0,0,4,5] [] [] t11568 = true := by
  decide +kernel
def t11567 : CertTree := (.conflictDup 2 4 9 11)
theorem t11567_ok : checkTreeNode 12 85 8 [1,0,2,7,6,0,3,0,0,4,5] [] [] t11567 = true := by
  decide +kernel
def t11566 : CertTree := (.conflictDup 1 3 9 11)
theorem t11566_ok : checkTreeNode 12 85 8 [1,7,2,0,6,0,3,0,0,4,5] [] [] t11566 = true := by
  decide +kernel
def t11565 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11565_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,3,0,0,4,5] [7] [] t11565 = true := by
  decide +kernel
def t4694 : CertTree := (.branch false t11589 [(1,t11590),(3,t11591),(4,t11592),(5,t11593),(7,t11594)])
theorem t4694_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,0,6,5,4] [] [] t4694 = true := by
  dsimp only [t4694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11589_ok,t11590_ok,t11591_ok,t11592_ok,t11593_ok,t11594_ok]
  decide +kernel
def t4693 : CertTree := (.conflictDup 6 8 9 11)
theorem t4693_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,6,0,5,4] [] [] t4693 = true := by
  decide +kernel
def t4692 : CertTree := (.conflictDup 5 7 9 11)
theorem t4692_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,3,0,0,5,4] [] [] t4692 = true := by
  decide +kernel
def t4691 : CertTree := (.branch false t11583 [(1,t11584),(3,t11585),(5,t11586),(7,t11587),(8,t11588)])
theorem t4691_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,3,0,0,5,4] [] [] t4691 = true := by
  dsimp only [t4691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11583_ok,t11584_ok,t11585_ok,t11586_ok,t11587_ok,t11588_ok]
  decide +kernel
def t4690 : CertTree := (.dual 10001 [(60,p 0x175c941c89e39481ca3162882),(181,p 0x175c941c89e39481ca3122082),(964,p 0x175c941c89e314814a3122082),(60,p 0x1754941c89e314814a3122082),(181,p 0x174c841c89e314814a3122082),(120,p 0xba2420e3cd14a4122082),(121,p 0x26890838f14a50e1882)] [])
theorem t4690_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,3,0,0,5,4] [] [] t4690 = true := by
  decide +kernel
def t4689 : CertTree := (.conflictDup 0 3 9 11)
theorem t4689_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,3,0,0,5,4] [] [] t4689 = true := by
  decide +kernel
def t4688 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t4688_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,0,0,5,4] [6] [] t4688 = true := by
  decide +kernel
def t4687 : CertTree := (.branch false t11577 [(1,t11578),(3,t11579),(4,t11580),(5,t11581),(7,t11582)])
theorem t4687_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,0,5,6,4] [] [] t4687 = true := by
  dsimp only [t4687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11577_ok,t11578_ok,t11579_ok,t11580_ok,t11581_ok,t11582_ok]
  decide +kernel
def t4686 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t4686_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,6,5,0,4] [] [] t4686 = true := by
  decide +kernel
def t4685 : CertTree := (.dual 10004 [(556,p 0x2e5a925cb41c520c44f1c83162882),(277,p 0x2e5a924c941c420c3cb1083122082),(371,p 0x2e5a924c941c420c3c910830e1882),(92,p 0x5cb524421034910830e1882),(417,p 0x2e5a9234910830e1882),(93,p 0x2e5a922c910830e1882)] [])
theorem t4685_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,3,0,5,0,4] [] [] t4685 = true := by
  decide +kernel
def t4684 : CertTree := (.dual 9998 [(263,p 0x2e5a925cb41c990628f1c83162882),(263,p 0x2e5a9254941c78e628b1483122082),(263,p 0x2e5a9254941c78e628b14830e1882),(527,p 0x2e5a924c941c78e628b14830e1882),(526,p 0x2e5a924c841c78e628b10830e1882),(263,p 0x2e5a924c841c78c628910830e1882)] [])
theorem t4684_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,3,0,5,0,4] [] [] t4684 = true := by
  decide +kernel
def t4683 : CertTree := (.dual 10001 [(60,p 0x2e5a925c941c89e39481ca3162882),(181,p 0x2e5a925c941c89e39481ca3122082),(964,p 0x2e5a925c941c89e314814a3122082),(60,p 0x2e5a9254941c89e314814a3122082),(181,p 0x2e5a924c841c89e314814a3122082),(120,p 0x172d4922420e3cd14a4122082),(121,p 0xb528890838f14a50e1882)] [])
theorem t4683_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,3,0,5,0,4] [] [] t4683 = true := by
  decide +kernel
def t4682 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79e58841842082102),(1666,p 0x5a9444841c7962108)] [])
theorem t4682_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,3,0,5,0,4] [] [] t4682 = true := by
  decide +kernel
def t4681 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t4681_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,0,5,0,4] [6] [] t4681 = true := by
  decide +kernel
def t4680 : CertTree := (.branch false t11571 [(1,t11572),(3,t11573),(5,t11574),(7,t11575),(8,t11576)])
theorem t4680_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,3,0,0,6,4] [] [] t4680 = true := by
  dsimp only [t4680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11571_ok,t11572_ok,t11573_ok,t11574_ok,t11575_ok,t11576_ok]
  decide +kernel
def t4679 : CertTree := (.dual 10000 [(234,p 0x2e5a925cb41c992628d1883162882),(235,p 0x2e5a925cb41c890628b1483162882),(156,p 0x2e5a924c941c78e628b14830e1882),(1250,p 0x2e5a924c841c78e628b14830e1882),(156,p 0xb96a49321071e398a10840e1882)] [])
theorem t4679_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,3,0,6,0,4] [] [] t4679 = true := by
  decide +kernel
def t4678 : CertTree := (.dual 10001 [(851,p 0x2eb96940b49c990628f1883162882),(106,p 0x2eb96940a49c890628b1483122082),(54,p 0xb9294911cc50e1882),(585,p 0x2e4a5218c60e1882)] [])
theorem t4678_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,3,6,0,0,4] [] [] t4678 = true := by
  decide +kernel
def t4677 : CertTree := (.dual 10000 [(588,p 0x2ebae5a0e2d0610828f1c831a2882),(588,p 0xbae890838910830e1882),(589,p 0xbaa890838910830e1882)] [])
theorem t4677_ok : checkTreeNode 12 85 7 [1,0,2,0,5,6,3,0,0,0,4] [] [] t4677 = true := by
  decide +kernel
def t4676 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t4676_ok : checkTreeNode 12 85 7 [1,0,2,6,5,0,3,0,0,0,4] [] [] t4676 = true := by
  decide +kernel
def t4675 : CertTree := (.dual 10002 [(1667,p 0x2eba64a0e44731458a41842082102),(555,p 0x5d344841c398c),(556,p 0x174c8420318c),(555,p 0x2e4a52)] [])
theorem t4675_ok : checkTreeNode 12 85 7 [1,6,2,0,5,0,3,0,0,0,4] [] [] t4675 = true := by
  decide +kernel
def t4674 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t4674_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,3,0,0,0,4] [6] [] t4674 = true := by
  decide +kernel
def t4673 : CertTree := (.dual 10000 [(476,p 0xb96839344f1c83162882),(476,p 0xa92838f3cb1483121882),(715,p 0x990838f34910830e1882),(238,p 0x10840f34910830e1882)] [])
theorem t4673_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,0,6,4,5] [] [] t4673 = true := by
  decide +kernel
def t4672 : CertTree := (.conflictDup 6 8 9 11)
theorem t4672_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,6,0,4,5] [] [] t4672 = true := by
  decide +kernel
def t4671 : CertTree := (.conflictDup 5 7 9 11)
theorem t4671_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,3,0,0,4,5] [] [] t4671 = true := by
  decide +kernel
def t4670 : CertTree := (.branch false t11565 [(1,t11566),(3,t11567),(5,t11568),(7,t11569),(8,t11570)])
theorem t4670_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,3,0,0,4,5] [] [] t4670 = true := by
  dsimp only [t4670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11565_ok,t11566_ok,t11567_ok,t11568_ok,t11569_ok,t11570_ok]
  decide +kernel
def t4669 : CertTree := (.dual 10001 [(60,p 0x175c941c89e39481ca3162882),(181,p 0x175c941c89e39481ca3122082),(964,p 0x175c941c89e314814a3122082),(60,p 0x1754941c89e314814a3122082),(181,p 0x174c841c89e314814a3122082),(120,p 0xba2420e3cd14a4122082),(121,p 0x26890838f14a50e1882)] [])
theorem t4669_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,3,0,0,4,5] [] [] t4669 = true := by
  decide +kernel
def t4668 : CertTree := (.conflictDup 0 3 9 11)
theorem t4668_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,3,0,0,4,5] [] [] t4668 = true := by
  decide +kernel
def t4667 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t4667_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,3,0,0,4,5] [6] [] t4667 = true := by
  decide +kernel
def t1621 : CertTree := (.branch false t4688 [(1,t4689),(3,t4690),(4,t4691),(5,t4692),(7,t4693),(8,t4694)])
theorem t1621_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,3,0,0,5,4] [] [] t1621 = true := by
  dsimp only [t1621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4688_ok,t4689_ok,t4690_ok,t4691_ok,t4692_ok,t4693_ok,t4694_ok]
  decide +kernel
def t1620 : CertTree := (.branch false t4681 [(1,t4682),(3,t4683),(4,t4684),(5,t4685),(7,t4686),(9,t4687)])
theorem t1620_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,3,0,5,0,4] [] [] t1620 = true := by
  dsimp only [t1620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4681_ok,t4682_ok,t4683_ok,t4684_ok,t4685_ok,t4686_ok,t4687_ok]
  decide +kernel
def t1619 : CertTree := (.dual 10002 [(667,p 0x5d72d2816939344f1883162882),(333,p 0x5d72d2814939344b1483122082),(333,p 0xb9294912c910830e1882),(334,p 0x5a9414a50e1882)] [])
theorem t1619_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,3,5,0,0,4] [] [] t1619 = true := by
  decide +kernel
def t1618 : CertTree := (.dual 10000 [(625,p 0x5d75cb41c520c44f1c83162882),(313,p 0x5d744841c420c3c910830e1882),(312,p 0x2eba2420e34910830e1882),(312,p 0x2eaa2420e34910830e1882),(313,p 0xbaa42102c910830e1882)] [])
theorem t1618_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,3,0,0,0,4] [] [] t1618 = true := by
  decide +kernel
def t1617 : CertTree := (.branch false t4674 [(1,t4675),(3,t4676),(5,t4677),(7,t4678),(8,t4679),(9,t4680)])
theorem t1617_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,3,0,0,0,4] [] [] t1617 = true := by
  dsimp only [t1617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4674_ok,t4675_ok,t4676_ok,t4677_ok,t4678_ok,t4679_ok,t4680_ok]
  decide +kernel
def t1616 : CertTree := (.dual 10001 [(60,p 0x5d75c941c89e39481ca3162882),(181,p 0x5d75c941c89e39481ca3122082),(964,p 0x5d75c941c89e314814a3122082),(60,p 0x5d754941c89e314814a3122082),(181,p 0x5d74c841c89e314814a3122082),(120,p 0x2eba2420e3cd14a4122082),(121,p 0xba6890838f14a50e1882)] [])
theorem t1616_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,3,0,0,0,4] [] [] t1616 = true := by
  decide +kernel
def t1615 : CertTree := (.dual 10003 [(1429,p 0x5d754941c89e58a41852082102),(1428,p 0x5d321081e294a)] [])
theorem t1615_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,3,0,0,0,4] [] [] t1615 = true := by
  decide +kernel
def t1614 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t1614_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,3,0,0,0,4] [5] [] t1614 = true := by
  decide +kernel
def t1613 : CertTree := (.branch false t4667 [(1,t4668),(3,t4669),(4,t4670),(5,t4671),(7,t4672),(8,t4673)])
theorem t1613_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,3,0,0,4,5] [] [] t1613 = true := by
  dsimp only [t1613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4667_ok,t4668_ok,t4669_ok,t4670_ok,t4671_ok,t4672_ok,t4673_ok]
  decide +kernel
def t1612 : CertTree := (.dual 10002 [(39,p 0xb96b50b5a4b96839344f1c83162882),(581,p 0xb96b50b5a4b96839344f1883162882),(39,p 0xb96b50b5a4b94839144f1883162882),(194,p 0xb96b50b5a4a9283913cb1483122082),(775,p 0xb96b50b5a4890838f34910830e1882),(116,p 0x172d6a10840d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t1612_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,3,0,5,4,0] [] [] t1612 = true := by
  decide +kernel
def t1611 : CertTree := (.dual 10002 [(39,p 0xb96b5172d2816939344f1c83162882),(581,p 0xb96b5172d2816939344f1883162882),(39,p 0xb96b5172d2814939144f1883162882),(194,p 0xb96b51729281293913cb1483122082),(775,p 0x172d6a16948f34910830e1882),(116,p 0xb96b50d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t1611_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,3,5,0,4,0] [] [] t1611 = true := by
  decide +kernel
def t1610 : CertTree := (.dual 10002 [(39,p 0xb96b5175cb41c4a0c44f1c83162882),(581,p 0xb96b5175cb41c4a0c44f1883162882),(39,p 0xb96b5175ca41c420c44f1883162882),(194,p 0xb96b51754941c420c3cb1483122082),(775,p 0x5cb5a8ba2420e34910830e1882),(116,p 0x5cb5a8421014a50e1882),(78,p 0xb5ac294a)] [])
theorem t1610_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,3,0,0,4,0] [] [] t1610 = true := by
  decide +kernel
def t1609 : CertTree := (.dual 10002 [(39,p 0xb96b5175cb41c990628f1c83162882),(581,p 0xb96b5175cb41c990628f1883162882),(39,p 0xb96b5175ca41c890628f1883162882),(194,p 0xb96b51754941c88e628b1483122082),(775,p 0xb96b51744841c78c628910830e1882),(116,p 0x5cb5a8421018c60e1882),(78,p 0x5ad6)] [])
theorem t1609_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,3,0,0,4,0] [] [] t1609 = true := by
  decide +kernel
def t1608 : CertTree := (.dual 10002 [(39,p 0xb96b5175cb41c9a239481ca3162882),(581,p 0xb96b5175cb41c9a2394818a3162882),(39,p 0xb96b5175ca41c8a2394818a3162882),(194,p 0xb96b51754941c89e294814a3122082),(775,p 0x172d6a2e890838f18a50e1882),(116,p 0x172d6a10840d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t1608_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,3,0,0,4,0] [] [] t1608 = true := by
  decide +kernel
def t1607 : CertTree := (.dual 10002 [(39,p 0xb96b5175cb41c9a278e41852082902),(581,p 0xb96b5175cb41c9a278c41852082902),(39,p 0xb96b5175ca41c8a278c41852082902),(194,p 0xb96b51754941c89e58a41842082102),(775,p 0x2e5ad45d121071e6922106),(116,p 0x2e5ad421081a294a),(78,p 0xb5ac294a)] [])
theorem t1607_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,3,0,0,4,0] [] [] t1607 = true := by
  decide +kernel
def t1606 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f1883162882),(1,p 0x172d6a2eb9283913cd1483122082),(2,p 0x172d6a2eb9083913cd1083122082),(3,p 0x5cb5a8ba2420e3cd14840e1882),(1,p 0x5cb5a8421034b10840a1082),(15,p 0x5ad6)] [])
theorem t1606_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,3,0,0,4,0] [5] [] t1606 = true := by
  decide +kernel
def t407 : CertTree := (.branch false t1614 [(1,t1615),(3,t1616),(4,t1617),(5,t1618),(7,t1619),(8,t1620),(9,t1621)])
theorem t407_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,3,0,0,0,4] [] [] t407 = true := by
  dsimp only [t407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1614_ok,t1615_ok,t1616_ok,t1617_ok,t1618_ok,t1619_ok,t1620_ok,t1621_ok]
  decide +kernel
def t406 : CertTree := (.branch false t1606 [(1,t1607),(3,t1608),(4,t1609),(5,t1610),(7,t1611),(8,t1612),(10,t1613)])
theorem t406_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,3,0,0,4,0] [] [] t406 = true := by
  dsimp only [t406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1606_ok,t1607_ok,t1608_ok,t1609_ok,t1610_ok,t1611_ok,t1612_ok,t1613_ok]
  decide +kernel
def t405 : CertTree := (.dual 10003 [(481,p 0x175cb524b96839344f1c83162882),(192,p 0x175cb524a94838f3cb1483122082),(289,p 0x175cb524990838f3cb14830e1882),(865,p 0x175cb524990838f34910830e1882),(96,p 0x5d72d4910840f2c910830e1882)] [])
theorem t405_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,3,0,4,0,0] [] [] t405 = true := by
  decide +kernel
def t404 : CertTree := (.dual 9998 [(526,p 0x175d72d2816939344f1883162882),(181,p 0x175d72d2816939344b1483162882),(115,p 0x175d72d2816939344b1483122082),(181,p 0x175d72d2816939144b1483122082),(148,p 0x2eb9294912c910830e1882),(148,p 0x2e5a9444b10840e1882),(543,p 0x2e5a9434b10840a1082),(148,p 0xb96a50d14a50a1082)] [])
theorem t404_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,3,4,0,0,0] [] [] t404 = true := by
  decide +kernel
def t403 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t403_ok : checkTreeNode 12 85 5 [1,0,2,0,0,4,3,0,0,0,0] [] [] t403 = true := by
  decide +kernel
def t402 : CertTree := (.dual 10000 [(139,p 0x175d75cb41c990628f1883162882),(139,p 0x175d75cb41c890628f1883162882),(416,p 0x175d75cb41c890628d1883162882),(695,p 0x175d74c841c78e628b14830e1882),(417,p 0x2ebaa890838f18c50e1882),(416,p 0x2e5294)] [])
theorem t402_ok : checkTreeNode 12 85 5 [1,0,2,0,4,0,3,0,0,0,0] [] [] t402 = true := by
  decide +kernel
def t401 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c89e394814a3122082),(477,p 0x175d74c941c89e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t401_ok : checkTreeNode 12 85 5 [1,0,2,4,0,0,3,0,0,0,0] [] [] t401 = true := by
  decide +kernel
def t400 : CertTree := (.dual 40 [(2,p 0x175d75c941c89e68a41852082902),(1,p 0x175d75c941c89e68a41842082102),(3,p 0x175d74c841c89e58841842082102),(1,p 0x5d74d321071e314a),(4,p 0x175d321081a294a)] [])
theorem t400_ok : checkTreeNode 12 85 5 [1,4,2,0,0,0,3,0,0,0,0] [] [] t400 = true := by
  decide +kernel
def t399 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839344f1883162882),(1,p 0x2ebaeb9283913cd1483122082),(2,p 0x2ebaeb9083913cd1083122082),(3,p 0xbaeba2420e3cd14840e1882),(1,p 0x5cb528421034b10840a1082),(15,p 0x5ad6)] [])
theorem t399_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,3,0,0,0,0] [4] [] t399 = true := by
  decide +kernel
def t75 : CertTree := (.branch false t399 [(1,t400),(3,t401),(4,t402),(5,t403),(7,t404),(8,t405),(9,t406),(10,t407)])
theorem t75_ok : checkTreeNode 12 85 4 [1,0,2,0,0,0,3,0,0,0,0] [] [] t75 = true := by
  dsimp only [t75, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t399_ok,t400_ok,t401_ok,t402_ok,t403_ok,t404_ok,t405_ok,t406_ok,t407_ok]
  decide +kernel
end Pure12L85
