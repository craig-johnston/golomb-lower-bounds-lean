import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t24374 : CertTree := (.conflictDup 4 6 8 10)
theorem t24374_ok : checkTreeNode 12 85 9 [1,0,2,0,7,6,0,3,8,5,4] [] [] t24374 = true := by
  decide +kernel
def t24373 : CertTree := (.dual 10002 [(196,p 0x2e5a502d2712930f1883162882),(980,p 0x172d2812938d1483122082),(197,p 0xb96940b1483121882),(392,p 0xe1882)] [])
theorem t24373_ok : checkTreeNode 12 85 9 [1,0,2,0,7,6,8,3,0,5,4] [] [] t24373 = true := by
  decide +kernel
def t24372 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t24372_ok : checkTreeNode 12 85 9 [1,0,2,8,7,6,0,3,0,5,4] [] [] t24372 = true := by
  decide +kernel
def t24371 : CertTree := (.conflictDup 0 2 9 11)
theorem t24371_ok : checkTreeNode 12 85 9 [1,8,2,0,7,6,0,3,0,5,4] [] [] t24371 = true := by
  decide +kernel
def t24370 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24370_ok : checkTreeNode 12 85 9 [1,0,2,0,7,6,0,3,0,5,4] [8] [] t24370 = true := by
  decide +kernel
def t24369 : CertTree := (.conflictDup 4 6 8 10)
theorem t24369_ok : checkTreeNode 12 85 9 [1,0,2,0,6,7,0,3,8,5,4] [] [] t24369 = true := by
  decide +kernel
def t24368 : CertTree := (.dual 10002 [(196,p 0x2e5a502d2712930f1883162882),(980,p 0x172d2812938d1483122082),(197,p 0xb96940b1483121882),(392,p 0xe1882)] [])
theorem t24368_ok : checkTreeNode 12 85 9 [1,0,2,0,6,7,8,3,0,5,4] [] [] t24368 = true := by
  decide +kernel
def t24367 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t24367_ok : checkTreeNode 12 85 9 [1,0,2,8,6,7,0,3,0,5,4] [] [] t24367 = true := by
  decide +kernel
def t24366 : CertTree := (.conflictDup 0 2 9 11)
theorem t24366_ok : checkTreeNode 12 85 9 [1,8,2,0,6,7,0,3,0,5,4] [] [] t24366 = true := by
  decide +kernel
def t24365 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24365_ok : checkTreeNode 12 85 9 [1,0,2,0,6,7,0,3,0,5,4] [8] [] t24365 = true := by
  decide +kernel
def t11618 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11618_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,3,7,5,4] [] [] t11618 = true := by
  decide +kernel
def t11617 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11617_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,7,3,0,5,4] [] [] t11617 = true := by
  decide +kernel
def t11616 : CertTree := (.branch false t24370 [(1,t24371),(3,t24372),(6,t24373),(8,t24374)])
theorem t11616_ok : checkTreeNode 12 85 8 [1,0,2,0,7,6,0,3,0,5,4] [] [] t11616 = true := by
  dsimp only [t11616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24370_ok,t24371_ok,t24372_ok,t24373_ok,t24374_ok]
  decide +kernel
def t11615 : CertTree := (.conflictDup 2 4 9 11)
theorem t11615_ok : checkTreeNode 12 85 8 [1,0,2,7,0,6,0,3,0,5,4] [] [] t11615 = true := by
  decide +kernel
def t11614 : CertTree := (.conflictDup 1 3 9 11)
theorem t11614_ok : checkTreeNode 12 85 8 [1,7,2,0,0,6,0,3,0,5,4] [] [] t11614 = true := by
  decide +kernel
def t11613 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11613_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,3,0,5,4] [7] [] t11613 = true := by
  decide +kernel
def t11612 : CertTree := (.dual 10003 [(357,p 0x2e990628d1483122082),(1072,p 0x2688e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t11612_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,0,3,7,5,4] [] [] t11612 = true := by
  decide +kernel
def t11611 : CertTree := (.dual 10000 [(357,p 0xb96940b49c990628f1883162882),(536,p 0xb96940b49c890628d1883162882),(178,p 0xb94940949c890628b14830e1882),(536,p 0x12948d18c50e1882)] [])
theorem t11611_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,7,3,0,5,4] [] [] t11611 = true := by
  decide +kernel
def t11610 : CertTree := (.branch false t24365 [(1,t24366),(3,t24367),(6,t24368),(8,t24369)])
theorem t11610_ok : checkTreeNode 12 85 8 [1,0,2,0,6,7,0,3,0,5,4] [] [] t11610 = true := by
  dsimp only [t11610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24365_ok,t24366_ok,t24367_ok,t24368_ok,t24369_ok]
  decide +kernel
def t11609 : CertTree := (.conflictDup 2 4 9 11)
theorem t11609_ok : checkTreeNode 12 85 8 [1,0,2,7,6,0,0,3,0,5,4] [] [] t11609 = true := by
  decide +kernel
def t11608 : CertTree := (.conflictDup 1 3 9 11)
theorem t11608_ok : checkTreeNode 12 85 8 [1,7,2,0,6,0,0,3,0,5,4] [] [] t11608 = true := by
  decide +kernel
def t11607 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11607_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,0,3,0,5,4] [7] [] t11607 = true := by
  decide +kernel
def t11606 : CertTree := (.conflictDup 7 9 9 11)
theorem t11606_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,3,7,6,4] [] [] t11606 = true := by
  decide +kernel
def t11605 : CertTree := (.conflictDup 6 8 9 11)
theorem t11605_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,7,3,0,6,4] [] [] t11605 = true := by
  decide +kernel
def t11604 : CertTree := (.dual 10001 [(1190,p 0xb96941320e610728d1883122082),(239,p 0xb94941120e60e728910830e1882),(476,p 0x4a521ce70e1882)] [])
theorem t11604_ok : checkTreeNode 12 85 8 [1,0,2,0,7,5,0,3,0,6,4] [] [] t11604 = true := by
  decide +kernel
def t11603 : CertTree := (.dual 9999 [(71,p 0xb9694172ce622414820a3223882),(61,p 0xb96941320e62241481ca31a3082),(1167,p 0xb96941320e61e314814a3122082),(61,p 0xb96941120e61e314814a3122082),(183,p 0x25292241cc18a5122082)] [])
theorem t11603_ok : checkTreeNode 12 85 8 [1,0,2,7,0,5,0,3,0,6,4] [] [] t11603 = true := by
  decide +kernel
def t11602 : CertTree := (.conflictDup 0 3 9 11)
theorem t11602_ok : checkTreeNode 12 85 8 [1,7,2,0,0,5,0,3,0,6,4] [] [] t11602 = true := by
  decide +kernel
def t11601 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11601_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,3,0,6,4] [7] [] t11601 = true := by
  decide +kernel
def t11600 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11600_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,3,7,4,5] [] [] t11600 = true := by
  decide +kernel
def t11599 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11599_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,7,3,0,4,5] [] [] t11599 = true := by
  decide +kernel
def t11598 : CertTree := (.dual 10001 [(1190,p 0xb96941320e610728d1883122082),(239,p 0xb94941120e60e728910830e1882),(476,p 0x4a521ce70e1882)] [])
theorem t11598_ok : checkTreeNode 12 85 8 [1,0,2,0,7,6,0,3,0,4,5] [] [] t11598 = true := by
  decide +kernel
def t11597 : CertTree := (.conflictDup 2 4 9 11)
theorem t11597_ok : checkTreeNode 12 85 8 [1,0,2,7,0,6,0,3,0,4,5] [] [] t11597 = true := by
  decide +kernel
def t11596 : CertTree := (.conflictDup 1 3 9 11)
theorem t11596_ok : checkTreeNode 12 85 8 [1,7,2,0,0,6,0,3,0,4,5] [] [] t11596 = true := by
  decide +kernel
def t11595 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11595_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,3,0,4,5] [7] [] t11595 = true := by
  decide +kernel
def t4715 : CertTree := (.conflictDup 7 9 9 11)
theorem t4715_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,3,6,5,4] [] [] t4715 = true := by
  decide +kernel
def t4714 : CertTree := (.conflictDup 6 8 9 11)
theorem t4714_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,6,3,0,5,4] [] [] t4714 = true := by
  decide +kernel
def t4713 : CertTree := (.branch false t11613 [(1,t11614),(3,t11615),(4,t11616),(6,t11617),(8,t11618)])
theorem t4713_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,0,3,0,5,4] [] [] t4713 = true := by
  dsimp only [t4713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11613_ok,t11614_ok,t11615_ok,t11616_ok,t11617_ok,t11618_ok]
  decide +kernel
def t4712 : CertTree := (.branch false t11607 [(1,t11608),(3,t11609),(5,t11610),(6,t11611),(8,t11612)])
theorem t4712_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,0,3,0,5,4] [] [] t4712 = true := by
  dsimp only [t4712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11607_ok,t11608_ok,t11609_ok,t11610_ok,t11611_ok,t11612_ok]
  decide +kernel
def t4711 : CertTree := (.dual 10002 [(909,p 0x172d282a8a2314818a3122082),(455,p 0x172d282289e294814a3122082),(454,p 0x3cd14a50e1882)] [])
theorem t4711_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,0,3,0,5,4] [] [] t4711 = true := by
  decide +kernel
def t4710 : CertTree := (.conflictDup 0 3 9 11)
theorem t4710_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,0,3,0,5,4] [] [] t4710 = true := by
  decide +kernel
def t4709 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4709_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,3,0,5,4] [6] [] t4709 = true := by
  decide +kernel
def t4708 : CertTree := (.branch false t11601 [(1,t11602),(3,t11603),(4,t11604),(6,t11605),(8,t11606)])
theorem t4708_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,3,0,6,4] [] [] t4708 = true := by
  dsimp only [t4708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11601_ok,t11602_ok,t11603_ok,t11604_ok,t11605_ok,t11606_ok]
  decide +kernel
def t4707 : CertTree := (.dual 10006 [(26,p 0x2e5a922d482e59cc5cf1c831e3082),(25,p 0x2e5a922d482e59cc4cf1c831e3082),(26,p 0x2e5a922d482e59cc4cf1c831a3082),(969,p 0x2e5a922d482649cc3cd1883122082),(281,p 0x172d491e39cc3c910830e1882),(280,p 0x172d491e39cc34910830e1882),(281,p 0x172d491e39cc18a50e1882)] [])
theorem t4707_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,3,6,0,4] [] [] t4707 = true := by
  decide +kernel
def t4706 : CertTree := (.dual 10000 [(638,p 0x2eb96940b49c4a4c44f1883162882),(107,p 0x2eb96940b49c4a4c44b1483162882),(106,p 0x175cb4a05a4e44b1483162882),(106,p 0x175cb4a05a4e44b1483122082),(320,p 0x2e4a522c910830e1882),(319,p 0x2e4a5214a50e1882)] [])
theorem t4706_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,6,3,0,0,4] [] [] t4706 = true := by
  decide +kernel
def t4705 : CertTree := (.dual 16 [(2,p 0x2eb96941324e610728d1883122082),(1,p 0x2d4a0e1882)] [])
theorem t4705_ok : checkTreeNode 12 85 7 [1,0,2,0,6,5,0,3,0,0,4] [] [] t4705 = true := by
  decide +kernel
def t4704 : CertTree := (.dual 8 [(1,p 0x2eb96941324e622314818a3122082),(2,p 0xa5281084)] [])
theorem t4704_ok : checkTreeNode 12 85 7 [1,0,2,6,0,5,0,3,0,0,4] [] [] t4704 = true := by
  decide +kernel
def t4703 : CertTree := (.dual 8 [(1,p 0x2eb96941324e62268c41842082102),(2,p 0x5294)] [])
theorem t4703_ok : checkTreeNode 12 85 7 [1,6,2,0,0,5,0,3,0,0,4] [] [] t4703 = true := by
  decide +kernel
def t4702 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t4702_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,3,0,0,4] [6] [] t4702 = true := by
  decide +kernel
def t4701 : CertTree := (.conflictDup 7 9 9 11)
theorem t4701_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,3,6,4,5] [] [] t4701 = true := by
  decide +kernel
def t4700 : CertTree := (.conflictDup 6 8 9 11)
theorem t4700_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,6,3,0,4,5] [] [] t4700 = true := by
  decide +kernel
def t4699 : CertTree := (.branch false t11595 [(1,t11596),(3,t11597),(4,t11598),(6,t11599),(8,t11600)])
theorem t4699_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,0,3,0,4,5] [] [] t4699 = true := by
  dsimp only [t4699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11595_ok,t11596_ok,t11597_ok,t11598_ok,t11599_ok,t11600_ok]
  decide +kernel
def t4698 : CertTree := (.dual 10002 [(385,p 0x172d282a890628d1883162882),(769,p 0x172d2826890628d1483122082),(128,p 0x172d2826890628b1483122082),(128,p 0x2a4a5044d18c50e1882),(128,p 0x4a5244d18c50e1882),(129,p 0x4a523cd18c50e1882)] [])
theorem t4698_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,0,3,0,4,5] [] [] t4698 = true := by
  decide +kernel
def t4697 : CertTree := (.dual 9997 [(588,p 0x172d282e9a2414818a3162882),(588,p 0x172d282689a314814a3122082),(589,p 0x18c60a1082)] [])
theorem t4697_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,0,3,0,4,5] [] [] t4697 = true := by
  decide +kernel
def t4696 : CertTree := (.conflictDup 0 3 9 11)
theorem t4696_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,0,3,0,4,5] [] [] t4696 = true := by
  decide +kernel
def t4695 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4695_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,3,0,4,5] [6] [] t4695 = true := by
  decide +kernel
def t1645 : CertTree := (.dual 10001 [(59,p 0x175d344f1c83162882),(353,p 0x175d33cf1883162882),(117,p 0x175533cf1883122082),(59,p 0x174cf3cd1883122082),(530,p 0x154cf3cb14830e1882),(882,p 0x133cf34910830e1882)] [])
theorem t1645_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,0,3,5,4] [] [] t1645 = true := by
  decide +kernel
def t1644 : CertTree := (.dual 9998 [(31,p 0x5cb5245a905d75d118831a3082),(32,p 0x5cb5245a905d34cf1883162882),(126,p 0x5cb5245a905d34cd1483122082),(31,p 0x5cb5245a905d344d1483122082),(1069,p 0x5cb5245a904d13cd1483122082),(63,p 0x172d4916a41344d18840e1882),(157,p 0x172d4916a41334d14840e1882),(63,p 0x172d4916a41334d14840a1082),(535,p 0xd14a50a1082)] [])
theorem t1644_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,5,3,0,4] [] [] t1644 = true := by
  decide +kernel
def t1643 : CertTree := (.dual 10003 [(385,p 0x5cb524b96839544f1c83162882),(384,p 0x5cb524a92838f3cb1483122082),(385,p 0x5cb524992838f3cb14830e1882),(384,p 0x5cb524990838f34910830e1882),(385,p 0x172d4912840f34910830e1882)] [])
theorem t1643_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,5,0,3,0,4] [] [] t1643 = true := by
  decide +kernel
def t1642 : CertTree := (.dual 10003 [(385,p 0x5cb524bae59cc4cf1c831a3082),(384,p 0x5cb524ba641cc3cd1483122082),(962,p 0x5cb52499e39cc34910830e1882)] [])
theorem t1642_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,0,0,3,0,4] [] [] t1642 = true := by
  decide +kernel
def t1641 : CertTree := (.dual 20 [(1,p 0x5cb524baa990628d1883162882),(1,p 0x5cb524aa678e628b14830e1882),(1,p 0x5cb5249a278e628b10830e1882),(1,p 0x5cb52499e78c628b10830e1882)] [])
theorem t1641_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,0,0,3,0,4] [] [] t1641 = true := by
  decide +kernel
def t1640 : CertTree := (.dual 10001 [(60,p 0x5cb524ba689e39481ca3162882),(181,p 0x5cb524ba689e39481ca3122082),(964,p 0x5cb524ba689e314814a3122082),(60,p 0x5cb524aa689e314814a3122082),(181,p 0x5cb5249a289e314814a3122082),(120,p 0x2e5a924513cd14a4122082),(121,p 0x16a51144f14a50e1882)] [])
theorem t1640_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,0,0,3,0,4] [] [] t1640 = true := by
  decide +kernel
def t1639 : CertTree := (.dual 8 [(1,p 0x5cb524ba689e68a41842082102),(1,p 0xb52889e6962108),(1,p 0x79a294a)] [])
theorem t1639_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,0,0,3,0,4] [] [] t1639 = true := by
  decide +kernel
def t1638 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f1883162882),(1,p 0xb96a4974d13cd1483122082),(2,p 0xb96a4974513cd1083122082),(3,p 0x2e5a924513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t1638_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,0,3,0,4] [5] [] t1638 = true := by
  decide +kernel
def t1637 : CertTree := (.branch false t4709 [(1,t4710),(3,t4711),(4,t4712),(5,t4713),(6,t4714),(8,t4715)])
theorem t1637_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,3,0,5,4] [] [] t1637 = true := by
  dsimp only [t1637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4709_ok,t4710_ok,t4711_ok,t4712_ok,t4713_ok,t4714_ok,t4715_ok]
  decide +kernel
def t1636 : CertTree := (.dual 9998 [(31,p 0x5cb5245a905d75d118831a3082),(32,p 0x5cb5245a905d34cf1883162882),(126,p 0x5cb5245a905d34cd1483122082),(31,p 0x5cb5245a905d344d1483122082),(1069,p 0x5cb5245a904d13cd1483122082),(63,p 0x172d4916a41344d18840e1882),(157,p 0x172d4916a41334d14840e1882),(63,p 0x172d4916a41334d14840a1082),(535,p 0xd14a50a1082)] [])
theorem t1636_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,3,5,0,4] [] [] t1636 = true := by
  decide +kernel
def t1635 : CertTree := (.dual 10002 [(667,p 0x5d72d2816939344f1883162882),(333,p 0x5d72d2814939344b1483122082),(333,p 0xb9294912c910830e1882),(334,p 0x5a9414a50e1882)] [])
theorem t1635_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,5,3,0,0,4] [] [] t1635 = true := by
  decide +kernel
def t1634 : CertTree := (.branch false t4702 [(1,t4703),(3,t4704),(4,t4705),(6,t4706),(8,t4707),(9,t4708)])
theorem t1634_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,0,3,0,0,4] [] [] t1634 = true := by
  dsimp only [t1634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4702_ok,t4703_ok,t4704_ok,t4705_ok,t4706_ok,t4707_ok,t4708_ok]
  decide +kernel
def t1633 : CertTree := (.dual 20 [(2,p 0x5d72d282a990628d1883162882),(1,p 0xba64a5044d18c50e1882)] [])
theorem t1633_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,0,3,0,0,4] [] [] t1633 = true := by
  decide +kernel
def t1632 : CertTree := (.dual 10000 [(606,p 0x5d72d282e9a2414818a3162882),(303,p 0x5d72d282689a314814a3122082),(303,p 0x2eb96941144d18a4122082),(303,p 0x5a9418c60a1082),(455,p 0xb5281084)] [])
theorem t1632_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,0,3,0,0,4] [] [] t1632 = true := by
  decide +kernel
def t1631 : CertTree := (.dual 9998 [(444,p 0x5d72d28268a268c41852082102),(889,p 0x5d72d28268a258a41842082102),(111,p 0x5d72d282289a58a41842082102),(223,p 0xb52879a294a),(444,p 0xb528318c)] [])
theorem t1631_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,0,3,0,0,4] [] [] t1631 = true := by
  decide +kernel
def t1630 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f1883162882),(1,p 0xbae5a504d13cd1483122082),(2,p 0xbae5a504513cd1083122082),(3,p 0xb9694913cd14840e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t1630_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,3,0,0,4] [5] [] t1630 = true := by
  decide +kernel
def t1629 : CertTree := (.branch false t4695 [(1,t4696),(3,t4697),(4,t4698),(5,t4699),(6,t4700),(8,t4701)])
theorem t1629_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,3,0,4,5] [] [] t1629 = true := by
  dsimp only [t1629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4695_ok,t4696_ok,t4697_ok,t4698_ok,t4699_ok,t4700_ok,t4701_ok]
  decide +kernel
def t1628 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f1883162882),(1,p 0xb96b50b5a45ad04d13cd1483122082),(2,p 0xb96b50b5a45ad04513cd1083122082),(3,p 0x172d6a16b4913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t1628_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,3,5,4,0] [] [] t1628 = true := by
  decide +kernel
def t1627 : CertTree := (.dual 9999 [(165,p 0xb96b5172d281693954511883162882),(331,p 0xb96b5172d2816939144f1483162882),(578,p 0xb96b5172d2816939144d1483122082),(83,p 0x2e5ad43cb10840e1082),(579,p 0x2e5ad434b10840a1082),(578,p 0x2e5ad418c60a1082)] [])
theorem t1627_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,5,3,0,4,0] [] [] t1627 = true := by
  decide +kernel
def t1626 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d282641cc44d1483122082),(104,p 0xb96b5172d282641cc44b1483122082),(208,p 0xb96b5172d282241cc3cb1483122082),(105,p 0x172d6a10738b10840e1882),(208,p 0x2e5ad414a50e1882)] [])
theorem t1626_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,0,3,0,4,0] [] [] t1626 = true := by
  decide +kernel
def t1625 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d2826890628d1483122082),(104,p 0xb96b5172d2826890628b1483122082),(208,p 0xb96b5172d282288e628b1483122082),(105,p 0x172d6a22318c10840e1882),(208,p 0x2e5ad418c60e1882)] [])
theorem t1625_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,0,3,0,4,0] [] [] t1625 = true := by
  decide +kernel
def t1624 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d28268a2314814a3122082),(104,p 0xb96b5172d28268a2294814a3122082),(208,p 0xb96b5172d282289e294814a3122082),(105,p 0x2e5ad444d14a50e1882),(208,p 0xb96b50d14a50e1882)] [])
theorem t1624_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,0,3,0,4,0] [] [] t1624 = true := by
  decide +kernel
def t1623 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d28268a268a41842082102),(104,p 0xb96b5172d28268a258a41842082102),(208,p 0xb96b5172d282289e58a41842082102),(105,p 0x172d6a226962108),(208,p 0x172d6a1a294a)] [])
theorem t1623_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,0,3,0,4,0] [] [] t1623 = true := by
  decide +kernel
def t1622 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f1883162882),(1,p 0x172d6a2e5a504d13cd1483122082),(2,p 0x172d6a2e5a504513cd1083122082),(3,p 0x172d6a1694913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t1622_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,3,0,4,0] [5] [] t1622 = true := by
  decide +kernel
def t425 : CertTree := (.branch false t1638 [(1,t1639),(3,t1640),(4,t1641),(5,t1642),(6,t1643),(7,t1644),(9,t1645)])
theorem t425_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,0,3,0,4] [] [] t425 = true := by
  dsimp only [t425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1638_ok,t1639_ok,t1640_ok,t1641_ok,t1642_ok,t1643_ok,t1644_ok,t1645_ok]
  decide +kernel
def t424 : CertTree := (.dual 10001 [(59,p 0x172d6a16b4975d344f1c83162882),(353,p 0x172d6a16b4975d33cf1883162882),(117,p 0x172d6a16b4975533cf1883122082),(59,p 0x172d6a16b4974cf3cd1883122082),(530,p 0x172d6a16b4954cf3cb14830e1882),(882,p 0x172d6a16b4933cf34910830e1882)] [])
theorem t424_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,0,3,4,0] [] [] t424 = true := by
  decide +kernel
def t423 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d344d1483122082),(1072,p 0x175cb5245a904d13cd1483122082),(357,p 0xb94a50d18a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t423_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,4,3,0,0] [] [] t423 = true := by
  decide +kernel
def t422 : CertTree := (.dual 10003 [(481,p 0x175cb524b96839344f1c83162882),(192,p 0x175cb524a94838f3cb1483122082),(289,p 0x175cb524990838f3cb14830e1882),(865,p 0x175cb524990838f34910830e1882),(96,p 0x5d72d4910840f2c910830e1882)] [])
theorem t422_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,4,0,3,0,0] [] [] t422 = true := by
  decide +kernel
def t421 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t421_ok : checkTreeNode 12 85 5 [1,0,2,0,0,4,0,0,3,0,0] [] [] t421 = true := by
  decide +kernel
def t420 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t420_ok : checkTreeNode 12 85 5 [1,0,2,0,4,0,0,0,3,0,0] [] [] t420 = true := by
  decide +kernel
def t419 : CertTree := (.dual 10000 [(526,p 0x175cb524baa99e394814a3122082),(790,p 0x175cb524ba679e394814a3122082),(131,p 0xbae5a925513cd18a4122082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t419_ok : checkTreeNode 12 85 5 [1,0,2,4,0,0,0,0,3,0,0] [] [] t419 = true := by
  decide +kernel
def t418 : CertTree := (.dual 40 [(2,p 0x175cb524ba689e68a41852082902),(1,p 0x175cb524ba689e68a41842082102),(3,p 0x175cb5249a289e58841842082102),(1,p 0x172d4a2689e314a),(4,p 0x172d4a2279a294a)] [])
theorem t418_ok : checkTreeNode 12 85 5 [1,4,2,0,0,0,0,0,3,0,0] [] [] t418 = true := by
  decide +kernel
def t417 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d344f1883162882),(1,p 0x2eb96a4974d13cd1483122082),(2,p 0x2eb96a4974513cd1083122082),(3,p 0xbae5a924513cd14840e1882),(1,p 0x2e5a9444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t417_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,0,3,0,0] [4] [] t417 = true := by
  decide +kernel
def t416 : CertTree := (.branch false t1630 [(1,t1631),(3,t1632),(4,t1633),(5,t1634),(6,t1635),(8,t1636),(9,t1637)])
theorem t416_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,3,0,0,4] [] [] t416 = true := by
  dsimp only [t416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1630_ok,t1631_ok,t1632_ok,t1633_ok,t1634_ok,t1635_ok,t1636_ok,t1637_ok]
  decide +kernel
def t415 : CertTree := (.branch false t1622 [(1,t1623),(3,t1624),(4,t1625),(5,t1626),(6,t1627),(8,t1628),(10,t1629)])
theorem t415_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,3,0,4,0] [] [] t415 = true := by
  dsimp only [t415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1622_ok,t1623_ok,t1624_ok,t1625_ok,t1626_ok,t1627_ok,t1628_ok,t1629_ok]
  decide +kernel
def t414 : CertTree := (.dual 10003 [(435,p 0x175cb5245a905d344d1883162882),(435,p 0x175cb5245a904d144d1883162082),(869,p 0xbae529244f34910830e1882),(1304,p 0x2e5294)] [])
theorem t414_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,3,4,0,0] [] [] t414 = true := by
  decide +kernel
def t413 : CertTree := (.dual 10003 [(435,p 0x175d72d2816939344d1883162882),(435,p 0x175d72d2812939144d1883162082),(869,p 0xbaea92940f34910830e1882),(1304,p 0x2e5294)] [])
theorem t413_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,4,3,0,0,0] [] [] t413 = true := by
  decide +kernel
def t412 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t412_ok : checkTreeNode 12 85 5 [1,0,2,0,0,4,0,3,0,0,0] [] [] t412 = true := by
  decide +kernel
def t411 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t411_ok : checkTreeNode 12 85 5 [1,0,2,0,4,0,0,3,0,0,0] [] [] t411 = true := by
  decide +kernel
def t410 : CertTree := (.dual 25 [(1,p 0x175d72d282eaa2414818a31a2882),(2,p 0x175d72d282689e314814a3122082),(2,p 0x17294a0a1082)] [])
theorem t410_ok : checkTreeNode 12 85 5 [1,0,2,4,0,0,0,3,0,0,0] [] [] t410 = true := by
  decide +kernel
def t409 : CertTree := (.dual 40 [(2,p 0x175d72d282689e68a41852082902),(1,p 0x175d72d282689e68a41842082102),(3,p 0x175d725282289e58841842082102),(1,p 0x5d74c94a089e314a),(4,p 0x175c94a479a294a)] [])
theorem t409_ok : checkTreeNode 12 85 5 [1,4,2,0,0,0,0,3,0,0,0] [] [] t409 = true := by
  decide +kernel
def t408 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d344f1883162882),(1,p 0x2ebae5a504d13cd1483122082),(2,p 0x2ebae5a504513cd1083122082),(3,p 0x2eb9694913cd14840e1882),(1,p 0xb96a50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t408_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,3,0,0,0] [4] [] t408 = true := by
  decide +kernel
def t83 : CertTree := (.dual 10002 [(531,p 0x2ebaebae99062873106962882),(439,p 0x2ebaeba688e62873106962882),(151,p 0x2ebaea9e68c628631048a1082),(19,p 0xbaeba679a318a18c40a1082),(15,p 0xbaeaa679a318a18c40a1082),(19,p 0xbaeaa279a318a18c40a1082),(351,p 0x175d544f18c60a1082),(195,p 0x2e5a9444f18c60a1082),(20,p 0xb96a50f18c60a1082),(317,p 0x2e5a941ce70a1082),(34,p 0x172d4a0a1082)] [])
theorem t83_ok : checkTreeNode 12 85 4 [1,0,0,2,3,0,0,0,0,0,0] [] [] t83 = true := by
  decide +kernel
def t82 : CertTree := (.dual 10001 [(60,p 0x2ebaeba689e39481ca3162882),(181,p 0x2ebaeba689e39481ca3122082),(964,p 0x2ebaeba689e314814a3122082),(60,p 0x2ebaeaa689e314814a3122082),(181,p 0x2ebae9a289e314814a3122082),(120,p 0x175d74513cd14a4122082),(121,p 0x5d74d144f14a50e1882)] [])
theorem t82_ok : checkTreeNode 12 85 4 [1,0,3,2,0,0,0,0,0,0,0] [] [] t82 = true := by
  decide +kernel
def t80 : CertTree := (.dual 48 [(2,p 0x5d75d75d34472906962882),(1,p 0x5d75d74d13c62905922082),(2,p 0x5d75d74513c62904922082),(3,p 0x5d75d144f34529038e1882),(1,p 0xb96a5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t80_ok : checkTreeNode 12 85 4 [1,0,0,2,0,0,0,0,0,0,0] [3] [] t80 = true := by
  decide +kernel
def t77 : CertTree := (.branch false t417 [(1,t418),(3,t419),(4,t420),(5,t421),(6,t422),(7,t423),(9,t424),(10,t425)])
theorem t77_ok : checkTreeNode 12 85 4 [1,0,2,0,0,0,0,0,3,0,0] [] [] t77 = true := by
  dsimp only [t77, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t417_ok,t418_ok,t419_ok,t420_ok,t421_ok,t422_ok,t423_ok,t424_ok,t425_ok]
  decide +kernel
def t76 : CertTree := (.branch false t408 [(1,t409),(3,t410),(4,t411),(5,t412),(6,t413),(8,t414),(9,t415),(10,t416)])
theorem t76_ok : checkTreeNode 12 85 4 [1,0,2,0,0,0,0,3,0,0,0] [] [] t76 = true := by
  dsimp only [t76, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t408_ok,t409_ok,t410_ok,t411_ok,t412_ok,t413_ok,t414_ok,t415_ok,t416_ok]
  decide +kernel
end Pure12L85
