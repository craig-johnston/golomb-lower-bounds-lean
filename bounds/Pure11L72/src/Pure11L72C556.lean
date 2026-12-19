import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199107 : CertTree := (.conflictDup 3 6 7 9)
theorem t199107_ok : checkTreeNode 11 72 13 [3,1,0,8,2,9,5,12,7,6] [] [] t199107 = true := by
  decide +kernel
def t199106 : CertTree := (.conflictDup 1 3 8 10)
theorem t199106_ok : checkTreeNode 11 72 13 [3,1,12,8,2,9,5,0,7,6] [] [] t199106 = true := by
  decide +kernel
def t199105 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199105_ok : checkTreeNode 11 72 13 [3,1,0,8,2,9,5,0,7,6] [12] [] t199105 = true := by
  decide +kernel
def t199104 : CertTree := (.conflictDup 4 7 7 9)
theorem t199104_ok : checkTreeNode 11 72 13 [3,1,7,0,2,12,5,9,10,6] [] [] t199104 = true := by
  decide +kernel
def t199103 : CertTree := (.conflictDup 0 5 7 10)
theorem t199103_ok : checkTreeNode 11 72 13 [3,1,7,12,2,0,5,9,10,6] [] [] t199103 = true := by
  decide +kernel
def t199102 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199102_ok : checkTreeNode 11 72 13 [3,1,7,0,2,0,5,9,10,6] [12] [] t199102 = true := by
  decide +kernel
def t171803 : CertTree := (.conflictDup 4 6 8 10)
theorem t171803_ok : checkTreeNode 11 72 12 [3,1,0,8,2,11,5,9,7,6] [] [] t171803 = true := by
  decide +kernel
def t171802 : CertTree := (.conflictDup 1 5 7 10)
theorem t171802_ok : checkTreeNode 11 72 12 [3,1,11,8,2,0,5,9,7,6] [] [] t171802 = true := by
  decide +kernel
def t171801 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171801_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,5,9,7,6] [11] [] t171801 = true := by
  decide +kernel
def t171800 : CertTree := (.branch false t199105 [(2,t199106),(7,t199107)])
theorem t171800_ok : checkTreeNode 11 72 12 [3,1,0,8,2,9,5,0,7,6] [] [] t171800 = true := by
  dsimp only [t171800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199105_ok,t199106_ok,t199107_ok]
  decide +kernel
def t171799 : CertTree := (.conflictDup 4 6 8 10)
theorem t171799_ok : checkTreeNode 11 72 12 [3,1,8,0,2,11,5,10,7,6] [] [] t171799 = true := by
  decide +kernel
def t171798 : CertTree := (.conflictDup 3 5 8 10)
theorem t171798_ok : checkTreeNode 11 72 12 [3,1,8,11,2,0,5,10,7,6] [] [] t171798 = true := by
  decide +kernel
def t171797 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t171797_ok : checkTreeNode 11 72 12 [3,1,8,0,2,0,5,10,7,6] [11] [] t171797 = true := by
  decide +kernel
def t171796 : CertTree := (.conflictDup 0 3 4 6)
theorem t171796_ok : checkTreeNode 11 72 12 [3,1,9,0,2,11,5,7,8,6] [] [] t171796 = true := by
  decide +kernel
def t171795 : CertTree := (.conflictDup 1 4 7 10)
theorem t171795_ok : checkTreeNode 11 72 12 [3,1,9,11,2,0,5,7,8,6] [] [] t171795 = true := by
  decide +kernel
def t171794 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t171794_ok : checkTreeNode 11 72 12 [3,1,9,0,2,0,5,7,8,6] [11] [] t171794 = true := by
  decide +kernel
def t171793 : CertTree := (.branch false t199102 [(3,t199103),(5,t199104)])
theorem t171793_ok : checkTreeNode 11 72 12 [3,1,7,0,2,0,5,9,10,6] [] [] t171793 = true := by
  dsimp only [t171793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199102_ok,t199103_ok,t199104_ok]
  decide +kernel
def t171792 : CertTree := (.conflictDup 4 6 8 10)
theorem t171792_ok : checkTreeNode 11 72 12 [3,1,8,0,2,11,5,10,6,7] [] [] t171792 = true := by
  decide +kernel
def t171791 : CertTree := (.conflictDup 3 5 8 10)
theorem t171791_ok : checkTreeNode 11 72 12 [3,1,8,11,2,0,5,10,6,7] [] [] t171791 = true := by
  decide +kernel
def t171790 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t171790_ok : checkTreeNode 11 72 12 [3,1,8,0,2,0,5,10,6,7] [11] [] t171790 = true := by
  decide +kernel
def t136388 : CertTree := (.branch false t171801 [(2,t171802),(5,t171803)])
theorem t136388_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,5,9,7,6] [] [] t136388 = true := by
  dsimp only [t136388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171801_ok,t171802_ok,t171803_ok]
  decide +kernel
def t136387 : CertTree := (.advance 4 6 t171800)
theorem t136387_ok : checkTreeNode 11 72 11 [3,1,0,8,2,9,5,0,7,6] [] [] t136387 = true := by
  dsimp only [t136387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171800_ok]
  decide +kernel
def t136386 : CertTree := (.branch false t171797 [(3,t171798),(5,t171799)])
theorem t136386_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,5,10,7,6] [] [] t136386 = true := by
  dsimp only [t136386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171797_ok,t171798_ok,t171799_ok]
  decide +kernel
def t136385 : CertTree := (.conflictDup 0 3 4 6)
theorem t136385_ok : checkTreeNode 11 72 11 [3,1,8,0,2,10,5,0,7,6] [] [] t136385 = true := by
  decide +kernel
def t136384 : CertTree := (.conflictDup 0 3 3 5)
theorem t136384_ok : checkTreeNode 11 72 11 [3,1,8,10,2,0,5,0,7,6] [] [] t136384 = true := by
  decide +kernel
def t136383 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136383_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,5,0,7,6] [10] [] t136383 = true := by
  decide +kernel
def t136382 : CertTree := (.conflictDup 3 6 7 10)
theorem t136382_ok : checkTreeNode 11 72 11 [3,1,0,9,2,10,5,7,8,6] [] [] t136382 = true := by
  decide +kernel
def t136381 : CertTree := (.conflictDup 0 3 8 10)
theorem t136381_ok : checkTreeNode 11 72 11 [3,1,10,9,2,0,5,7,8,6] [] [] t136381 = true := by
  decide +kernel
def t136380 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t136380_ok : checkTreeNode 11 72 11 [3,1,0,9,2,0,5,7,8,6] [10] [] t136380 = true := by
  decide +kernel
def t136379 : CertTree := (.branch false t171794 [(3,t171795),(5,t171796)])
theorem t136379_ok : checkTreeNode 11 72 11 [3,1,9,0,2,0,5,7,8,6] [] [] t136379 = true := by
  dsimp only [t136379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171794_ok,t171795_ok,t171796_ok]
  decide +kernel
def t136378 : CertTree := (.conflictDup 6 8 8 10)
theorem t136378_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,5,10,9,6] [] [] t136378 = true := by
  decide +kernel
def t136377 : CertTree := (.conflictDup 5 7 8 10)
theorem t136377_ok : checkTreeNode 11 72 11 [3,1,7,0,2,10,5,0,9,6] [] [] t136377 = true := by
  decide +kernel
def t136376 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t136376_ok : checkTreeNode 11 72 11 [3,1,7,10,2,0,5,0,9,6] [] [] t136376 = true := by
  decide +kernel
def t136375 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136375_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,5,0,9,6] [10] [] t136375 = true := by
  decide +kernel
def t136374 : CertTree := (.advance 0 3 t171793)
theorem t136374_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,5,9,10,6] [] [] t136374 = true := by
  dsimp only [t136374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171793_ok]
  decide +kernel
def t136373 : CertTree := (.dual 9999 [(833,p 0xa94940a49c68c41852082902),(1667,p 0xa4a42108),(1667,p 0x4a52)] [])
theorem t136373_ok : checkTreeNode 11 72 11 [3,1,7,0,2,10,5,9,0,6] [] [] t136373 = true := by
  decide +kernel
def t136372 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136372_ok : checkTreeNode 11 72 11 [3,1,7,10,2,0,5,9,0,6] [] [] t136372 = true := by
  decide +kernel
def t136371 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136371_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,5,9,0,6] [10] [] t136371 = true := by
  decide +kernel
def t136370 : CertTree := (.branch false t171790 [(3,t171791),(5,t171792)])
theorem t136370_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,5,10,6,7] [] [] t136370 = true := by
  dsimp only [t136370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171790_ok,t171791_ok,t171792_ok]
  decide +kernel
def t136369 : CertTree := (.conflictDup 0 3 4 6)
theorem t136369_ok : checkTreeNode 11 72 11 [3,1,8,0,2,10,5,0,6,7] [] [] t136369 = true := by
  decide +kernel
def t136368 : CertTree := (.conflictDup 0 3 3 5)
theorem t136368_ok : checkTreeNode 11 72 11 [3,1,8,10,2,0,5,0,6,7] [] [] t136368 = true := by
  decide +kernel
def t136367 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136367_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,5,0,6,7] [10] [] t136367 = true := by
  decide +kernel
def t97531 : CertTree := (.advance 3 5 t136388)
theorem t97531_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,5,9,7,6] [] [] t97531 = true := by
  dsimp only [t97531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136388_ok]
  decide +kernel
def t97530 : CertTree := (.advance 3 5 t136387)
theorem t97530_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,5,0,7,6] [] [] t97530 = true := by
  dsimp only [t97530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136387_ok]
  decide +kernel
def t97529 : CertTree := (.conflictDup 0 3 8 10)
theorem t97529_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,5,0,7,6] [] [] t97529 = true := by
  decide +kernel
def t97528 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97528_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,5,0,7,6] [9] [] t97528 = true := by
  decide +kernel
def t97527 : CertTree := (.branch false t136383 [(3,t136384),(5,t136385),(7,t136386)])
theorem t97527_ok : checkTreeNode 11 72 10 [3,1,8,0,2,0,5,0,7,6] [] [] t97527 = true := by
  dsimp only [t97527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136383_ok,t136384_ok,t136385_ok,t136386_ok]
  decide +kernel
def t97526 : CertTree := (.conflictDup 5 7 8 10)
theorem t97526_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,5,7,8,6] [] [] t97526 = true := by
  decide +kernel
def t97525 : CertTree := (.branch false t136380 [(2,t136381),(5,t136382)])
theorem t97525_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,5,7,8,6] [] [] t97525 = true := by
  dsimp only [t97525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136380_ok,t136381_ok,t136382_ok]
  decide +kernel
def t97524 : CertTree := (.advance 1 3 t136379)
theorem t97524_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,5,7,8,6] [] [] t97524 = true := by
  dsimp only [t97524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136379_ok]
  decide +kernel
def t97523 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97523_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,5,7,8,6] [9] [] t97523 = true := by
  decide +kernel
def t97522 : CertTree := (.branch false t136375 [(3,t136376),(5,t136377),(7,t136378)])
theorem t97522_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,5,0,9,6] [] [] t97522 = true := by
  dsimp only [t97522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136375_ok,t136376_ok,t136377_ok,t136378_ok]
  decide +kernel
def t97521 : CertTree := (.branch false t136371 [(3,t136372),(5,t136373),(8,t136374)])
theorem t97521_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,5,9,0,6] [] [] t97521 = true := by
  dsimp only [t97521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136371_ok,t136372_ok,t136373_ok,t136374_ok]
  decide +kernel
def t97520 : CertTree := (.conflictDup 0 3 4 6)
theorem t97520_ok : checkTreeNode 11 72 10 [3,1,7,0,2,9,5,0,0,6] [] [] t97520 = true := by
  decide +kernel
def t97519 : CertTree := (.conflictDup 0 3 3 5)
theorem t97519_ok : checkTreeNode 11 72 10 [3,1,7,9,2,0,5,0,0,6] [] [] t97519 = true := by
  decide +kernel
def t97518 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97518_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,5,0,0,6] [9] [] t97518 = true := by
  decide +kernel
def t97517 : CertTree := (.branch false t136367 [(3,t136368),(5,t136369),(7,t136370)])
theorem t97517_ok : checkTreeNode 11 72 10 [3,1,8,0,2,0,5,0,6,7] [] [] t97517 = true := by
  dsimp only [t97517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136367_ok,t136368_ok,t136369_ok,t136370_ok]
  decide +kernel
def t97516 : CertTree := (.conflictDup 5 7 7 9)
theorem t97516_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,5,6,8,7] [] [] t97516 = true := by
  decide +kernel
def t97515 : CertTree := (.conflictDup 3 5 6 8)
theorem t97515_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,5,6,8,7] [] [] t97515 = true := by
  decide +kernel
def t97514 : CertTree := (.dual 10004 [(870,p 0x44831468a41852082902),(652,p 0x3c73142908),(435,p 0x3c63142908)] [])
theorem t97514_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,5,6,8,7] [] [] t97514 = true := by
  decide +kernel
def t97513 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97513_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,5,6,8,7] [9] [] t97513 = true := by
  decide +kernel
def t59758 : CertTree := (.conflictDup 6 8 8 10)
theorem t59758_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,5,8,7,6] [] [] t59758 = true := by
  decide +kernel
def t59757 : CertTree := (.conflictDup 5 7 8 10)
theorem t59757_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,5,0,7,6] [] [] t59757 = true := by
  decide +kernel
def t59756 : CertTree := (.branch false t97528 [(2,t97529),(5,t97530),(7,t97531)])
theorem t59756_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,5,0,7,6] [] [] t59756 = true := by
  dsimp only [t59756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97528_ok,t97529_ok,t97530_ok,t97531_ok]
  decide +kernel
def t59755 : CertTree := (.advance 1 3 t97527)
theorem t59755_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,5,0,7,6] [] [] t59755 = true := by
  dsimp only [t59755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97527_ok]
  decide +kernel
def t59754 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59754_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,5,0,7,6] [8] [] t59754 = true := by
  decide +kernel
def t59753 : CertTree := (.branch false t97523 [(2,t97524),(3,t97525),(5,t97526)])
theorem t59753_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,5,7,8,6] [] [] t59753 = true := by
  dsimp only [t59753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97523_ok,t97524_ok,t97525_ok,t97526_ok]
  decide +kernel
def t59752 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t59752_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,5,7,0,6] [] [] t59752 = true := by
  decide +kernel
def t59751 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t59751_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,5,7,0,6] [] [] t59751 = true := by
  decide +kernel
def t59750 : CertTree := (.conflictDup 0 3 6 8)
theorem t59750_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,5,7,0,6] [] [] t59750 = true := by
  decide +kernel
def t59749 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59749_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,5,7,0,6] [8] [] t59749 = true := by
  decide +kernel
def t59748 : CertTree := (.conflictDup 4 7 8 10)
theorem t59748_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,5,0,8,6] [] [] t59748 = true := by
  decide +kernel
def t59747 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29261492913c718830c2),(2,p 0xa92940b1c318818c2)] [])
theorem t59747_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,5,8,0,6] [] [] t59747 = true := by
  decide +kernel
def t59746 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718830c2),(2,p 0xaa6420e1c318818c2)] [])
theorem t59746_ok : checkTreeNode 11 72 9 [3,1,0,8,2,7,5,0,0,6] [] [] t59746 = true := by
  decide +kernel
def t59745 : CertTree := (.conflictDup 0 3 5 7)
theorem t59745_ok : checkTreeNode 11 72 9 [3,1,8,0,2,7,5,0,0,6] [] [] t59745 = true := by
  decide +kernel
def t59744 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t59744_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,5,0,0,6] [8] [] t59744 = true := by
  decide +kernel
def t59743 : CertTree := (.branch false t97518 [(3,t97519),(5,t97520),(7,t97521),(8,t97522)])
theorem t59743_ok : checkTreeNode 11 72 9 [3,1,7,0,2,0,5,0,0,6] [] [] t59743 = true := by
  dsimp only [t59743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97518_ok,t97519_ok,t97520_ok,t97521_ok,t97522_ok]
  decide +kernel
def t59742 : CertTree := (.conflictDup 6 8 8 10)
theorem t59742_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,5,8,6,7] [] [] t59742 = true := by
  decide +kernel
def t59741 : CertTree := (.conflictDup 5 7 8 10)
theorem t59741_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,5,0,6,7] [] [] t59741 = true := by
  decide +kernel
def t59740 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t59740_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,5,0,6,7] [] [] t59740 = true := by
  decide +kernel
def t59739 : CertTree := (.advance 1 3 t97517)
theorem t59739_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,5,0,6,7] [] [] t59739 = true := by
  dsimp only [t59739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97517_ok]
  decide +kernel
def t59738 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59738_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,5,0,6,7] [8] [] t59738 = true := by
  decide +kernel
def t59737 : CertTree := (.branch false t97513 [(2,t97514),(3,t97515),(5,t97516)])
theorem t59737_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,5,6,8,7] [] [] t59737 = true := by
  dsimp only [t59737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97513_ok,t97514_ok,t97515_ok,t97516_ok]
  decide +kernel
def t59736 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29261492913c718830c2),(2,p 0xa92940b1c318818c2)] [])
theorem t59736_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,5,6,0,7] [] [] t59736 = true := by
  decide +kernel
def t59735 : CertTree := (.dual 10000 [(889,p 0x54a4a0524e4c831441882c518828c2),(222,p 0x54a4a0524e44631431882c518828c2),(2445,p 0x4a52)] [])
theorem t59735_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,5,6,0,7] [] [] t59735 = true := by
  decide +kernel
def t59734 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(2,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t59734_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,5,6,0,7] [] [] t59734 = true := by
  decide +kernel
def t59733 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59733_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,5,6,0,7] [8] [] t59733 = true := by
  decide +kernel
def t30405 : CertTree := (.branch false t59754 [(2,t59755),(3,t59756),(5,t59757),(7,t59758)])
theorem t30405_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,0,7,6] [] [] t30405 = true := by
  dsimp only [t30405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59754_ok,t59755_ok,t59756_ok,t59757_ok,t59758_ok]
  decide +kernel
def t30404 : CertTree := (.branch false t59749 [(2,t59750),(3,t59751),(5,t59752),(8,t59753)])
theorem t30404_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,7,0,6] [] [] t30404 = true := by
  dsimp only [t30404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59749_ok,t59750_ok,t59751_ok,t59752_ok,t59753_ok]
  decide +kernel
def t30403 : CertTree := (.branch false t59744 [(2,t59745),(3,t59746),(7,t59747),(8,t59748)])
theorem t30403_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,5,0,0,6] [] [] t30403 = true := by
  dsimp only [t30403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59744_ok,t59745_ok,t59746_ok,t59747_ok,t59748_ok]
  decide +kernel
def t30402 : CertTree := (.dual 9999 [(370,p 0xaaa520e4c931441882c518828c2),(741,p 0xaaa520e44831439882c518828c2)] [])
theorem t30402_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,5,0,0,6] [] [] t30402 = true := by
  decide +kernel
def t30401 : CertTree := (.advance 1 3 t59743)
theorem t30401_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,5,0,0,6] [] [] t30401 = true := by
  dsimp only [t30401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59743_ok]
  decide +kernel
def t30400 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30400_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,0,0,6] [7] [] t30400 = true := by
  decide +kernel
def t30399 : CertTree := (.branch false t59738 [(2,t59739),(3,t59740),(5,t59741),(7,t59742)])
theorem t30399_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,0,6,7] [] [] t30399 = true := by
  dsimp only [t30399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59738_ok,t59739_ok,t59740_ok,t59741_ok,t59742_ok]
  decide +kernel
def t30398 : CertTree := (.dual 10000 [(667,p 0x15294914a40a51c992628f2c518828c2),(333,p 0x15294914a40a51c890628b2c518828c2),(333,p 0xa94a48a52078e628b1c318818c2)] [])
theorem t30398_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,7,6,0] [] [] t30398 = true := by
  decide +kernel
def t30397 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30397_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,5,0,6,0] [] [] t30397 = true := by
  decide +kernel
def t30396 : CertTree := (.dual 10003 [(526,p 0x1529492a520e548314398834518828c2),(527,p 0x1529492a520e44831439882c518828c2),(526,p 0xa5284210)] [])
theorem t30396_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,5,0,6,0] [] [] t30396 = true := by
  decide +kernel
def t30395 : CertTree := (.dual 10001 [(769,p 0x1529492a4a0e3c731468a41852082902),(1539,p 0x152949264a0e3c73142908),(4615,p 0x5294)] [])
theorem t30395_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,5,0,6,0] [] [] t30395 = true := by
  decide +kernel
def t30394 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t30394_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,0,6,0] [7] [] t30394 = true := by
  decide +kernel
def t30393 : CertTree := (.branch false t59733 [(2,t59734),(3,t59735),(5,t59736),(8,t59737)])
theorem t30393_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,6,0,7] [] [] t30393 = true := by
  dsimp only [t30393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59733_ok,t59734_ok,t59735_ok,t59736_ok,t59737_ok]
  decide +kernel
def t30392 : CertTree := (.dual 10000 [(667,p 0x15294914a40a51c992628f2c518828c2),(333,p 0x15294914a40a51c890628b2c518828c2),(333,p 0xa94a48a52078e628b1c318818c2)] [])
theorem t30392_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,6,7,0] [] [] t30392 = true := by
  decide +kernel
def t30391 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t30391_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,5,6,0,0] [] [] t30391 = true := by
  decide +kernel
def t30390 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t30390_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,5,6,0,0] [] [] t30390 = true := by
  decide +kernel
def t30389 : CertTree := (.conflictDup 0 3 6 8)
theorem t30389_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,5,6,0,0] [] [] t30389 = true := by
  decide +kernel
def t30388 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t30388_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,5,6,0,0] [7] [] t30388 = true := by
  decide +kernel
def t12588 : CertTree := (.branch false t30400 [(2,t30401),(3,t30402),(5,t30403),(7,t30404),(8,t30405)])
theorem t12588_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,5,0,0,6] [] [] t12588 = true := by
  dsimp only [t12588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30400_ok,t30401_ok,t30402_ok,t30403_ok,t30404_ok,t30405_ok]
  decide +kernel
def t12587 : CertTree := (.branch false t30394 [(2,t30395),(3,t30396),(5,t30397),(7,t30398),(9,t30399)])
theorem t12587_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,5,0,6,0] [] [] t12587 = true := by
  dsimp only [t12587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30394_ok,t30395_ok,t30396_ok,t30397_ok,t30398_ok,t30399_ok]
  decide +kernel
def t12586 : CertTree := (.branch false t30388 [(2,t30389),(3,t30390),(5,t30391),(8,t30392),(9,t30393)])
theorem t12586_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,5,6,0,0] [] [] t12586 = true := by
  dsimp only [t12586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30388_ok,t30389_ok,t30390_ok,t30391_ok,t30392_ok,t30393_ok]
  decide +kernel
def t12585 : CertTree := (.dual 10002 [(244,p 0x2aaaa520e29061482913c718838c2),(488,p 0x2aaaa520e250612828f2c418820c2),(975,p 0xaaa890838b1c318818c2),(1708,p 0x2a4a52)] [])
theorem t12585_ok : checkTreeNode 11 72 7 [3,1,0,0,2,6,5,0,0,0] [] [] t12585 = true := by
  decide +kernel
def t12584 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12584_ok : checkTreeNode 11 72 7 [3,1,0,6,2,0,5,0,0,0] [] [] t12584 = true := by
  decide +kernel
def t12583 : CertTree := (.dual 10000 [(1111,p 0x2aaaa4a0e44831468a41852082902),(1111,p 0x55321081a318a),(1111,p 0xaa64210),(1111,p 0x2a4a52),(3334,p 0x5294)] [])
theorem t12583_ok : checkTreeNode 11 72 7 [3,1,6,0,2,0,5,0,0,0] [] [] t12583 = true := by
  decide +kernel
def t12582 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t12582_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,5,0,0,0] [6] [] t12582 = true := by
  decide +kernel
def t3951 : CertTree := (.branch false t12582 [(2,t12583),(3,t12584),(5,t12585),(7,t12586),(8,t12587),(9,t12588)])
theorem t3951_ok : checkTreeNode 11 72 6 [3,1,0,0,2,0,5,0,0,0] [] [] t3951 = true := by
  dsimp only [t3951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12582_ok,t12583_ok,t12584_ok,t12585_ok,t12586_ok,t12587_ok,t12588_ok]
  decide +kernel
end Pure11L72
