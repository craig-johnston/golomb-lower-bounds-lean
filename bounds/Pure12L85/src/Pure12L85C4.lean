import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t24364 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t24364_ok : checkTreeNode 12 85 9 [1,0,2,0,7,3,0,6,8,5,4] [] [] t24364 = true := by
  decide +kernel
def t24363 : CertTree := (.dual 4 [(1,p 0xb92940b14830e1882)] [])
theorem t24363_ok : checkTreeNode 12 85 9 [1,0,2,0,7,3,8,6,0,5,4] [] [] t24363 = true := by
  decide +kernel
def t24362 : CertTree := (.conflictDup 2 4 4 6)
theorem t24362_ok : checkTreeNode 12 85 9 [1,0,2,8,7,3,0,6,0,5,4] [] [] t24362 = true := by
  decide +kernel
def t24361 : CertTree := (.conflictDup 0 2 9 11)
theorem t24361_ok : checkTreeNode 12 85 9 [1,8,2,0,7,3,0,6,0,5,4] [] [] t24361 = true := by
  decide +kernel
def t24360 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24360_ok : checkTreeNode 12 85 9 [1,0,2,0,7,3,0,6,0,5,4] [8] [] t24360 = true := by
  decide +kernel
def t11564 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11564_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,0,6,7,5,4] [] [] t11564 = true := by
  decide +kernel
def t11563 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11563_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,7,6,0,5,4] [] [] t11563 = true := by
  decide +kernel
def t11562 : CertTree := (.branch false t24360 [(1,t24361),(3,t24362),(6,t24363),(8,t24364)])
theorem t11562_ok : checkTreeNode 12 85 8 [1,0,2,0,7,3,0,6,0,5,4] [] [] t11562 = true := by
  dsimp only [t11562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24360_ok,t24361_ok,t24362_ok,t24363_ok,t24364_ok]
  decide +kernel
def t11561 : CertTree := (.conflictDup 2 4 9 11)
theorem t11561_ok : checkTreeNode 12 85 8 [1,0,2,7,0,3,0,6,0,5,4] [] [] t11561 = true := by
  decide +kernel
def t11560 : CertTree := (.conflictDup 1 3 9 11)
theorem t11560_ok : checkTreeNode 12 85 8 [1,7,2,0,0,3,0,6,0,5,4] [] [] t11560 = true := by
  decide +kernel
def t11559 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11559_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,0,6,0,5,4] [7] [] t11559 = true := by
  decide +kernel
def t11558 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11558_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,0,5,7,6,4] [] [] t11558 = true := by
  decide +kernel
def t11557 : CertTree := (.conflictDup 5 7 9 11)
theorem t11557_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,7,5,0,6,4] [] [] t11557 = true := by
  decide +kernel
def t11556 : CertTree := (.conflictDup 4 6 9 11)
theorem t11556_ok : checkTreeNode 12 85 8 [1,0,2,0,7,3,0,5,0,6,4] [] [] t11556 = true := by
  decide +kernel
def t11555 : CertTree := (.dual 10003 [(455,p 0xb96941324e61e394818a3122082),(909,p 0xb96941120e61e314818a3122082),(909,p 0x12948f1ce60a1082)] [])
theorem t11555_ok : checkTreeNode 12 85 8 [1,0,2,7,0,3,0,5,0,6,4] [] [] t11555 = true := by
  decide +kernel
def t11554 : CertTree := (.conflictDup 0 3 9 11)
theorem t11554_ok : checkTreeNode 12 85 8 [1,7,2,0,0,3,0,5,0,6,4] [] [] t11554 = true := by
  decide +kernel
def t11553 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11553_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,0,5,0,6,4] [7] [] t11553 = true := by
  decide +kernel
def t11552 : CertTree := (.dual 8 [(1,p 0x5d120e60e728d14830e1882),(1,p 0x4cf1ce60e728b10830e1882)] [])
theorem t11552_ok : checkTreeNode 12 85 8 [1,0,2,0,5,3,0,0,7,6,4] [] [] t11552 = true := by
  decide +kernel
def t11551 : CertTree := (.dual 10001 [(1190,p 0xb96941320e610728d1883122082),(239,p 0xb94941120e60e728910830e1882),(476,p 0x4a521ce70e1882)] [])
theorem t11551_ok : checkTreeNode 12 85 8 [1,0,2,0,5,3,0,7,0,6,4] [] [] t11551 = true := by
  decide +kernel
def t11550 : CertTree := (.conflictDup 5 7 9 11)
theorem t11550_ok : checkTreeNode 12 85 8 [1,0,2,0,5,3,7,0,0,6,4] [] [] t11550 = true := by
  decide +kernel
def t11549 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t11549_ok : checkTreeNode 12 85 8 [1,0,2,7,5,3,0,0,0,6,4] [] [] t11549 = true := by
  decide +kernel
def t11548 : CertTree := (.conflictDup 0 3 9 11)
theorem t11548_ok : checkTreeNode 12 85 8 [1,7,2,0,5,3,0,0,0,6,4] [] [] t11548 = true := by
  decide +kernel
def t11547 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t11547_ok : checkTreeNode 12 85 8 [1,0,2,0,5,3,0,0,0,6,4] [7] [] t11547 = true := by
  decide +kernel
def t11546 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11546_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,0,6,7,4,5] [] [] t11546 = true := by
  decide +kernel
def t11545 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11545_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,7,6,0,4,5] [] [] t11545 = true := by
  decide +kernel
def t11544 : CertTree := (.dual 10001 [(1190,p 0xb96941320e610728d1883122082),(239,p 0xb94941120e60e728910830e1882),(476,p 0x4a521ce70e1882)] [])
theorem t11544_ok : checkTreeNode 12 85 8 [1,0,2,0,7,3,0,6,0,4,5] [] [] t11544 = true := by
  decide +kernel
def t11543 : CertTree := (.conflictDup 2 4 9 11)
theorem t11543_ok : checkTreeNode 12 85 8 [1,0,2,7,0,3,0,6,0,4,5] [] [] t11543 = true := by
  decide +kernel
def t11542 : CertTree := (.conflictDup 1 3 9 11)
theorem t11542_ok : checkTreeNode 12 85 8 [1,7,2,0,0,3,0,6,0,4,5] [] [] t11542 = true := by
  decide +kernel
def t11541 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11541_ok : checkTreeNode 12 85 8 [1,0,2,0,0,3,0,6,0,4,5] [7] [] t11541 = true := by
  decide +kernel
def t4666 : CertTree := (.dual 10000 [(357,p 0xbae59cc4cf1c831a3082),(179,p 0xbaa49cc3cd1883122082),(178,p 0xba641cc3cd1883122082),(1072,p 0x99e39cc34910830e1882)] [])
theorem t4666_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,0,6,5,4] [] [] t4666 = true := by
  decide +kernel
def t4665 : CertTree := (.branch false t11559 [(1,t11560),(3,t11561),(4,t11562),(6,t11563),(8,t11564)])
theorem t4665_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,6,0,5,4] [] [] t4665 = true := by
  dsimp only [t4665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11559_ok,t11560_ok,t11561_ok,t11562_ok,t11563_ok,t11564_ok]
  decide +kernel
def t4664 : CertTree := (.conflictDup 5 7 9 11)
theorem t4664_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,6,0,0,5,4] [] [] t4664 = true := by
  decide +kernel
def t4663 : CertTree := (.conflictDup 4 6 9 11)
theorem t4663_ok : checkTreeNode 12 85 7 [1,0,2,0,6,3,0,0,0,5,4] [] [] t4663 = true := by
  decide +kernel
def t4662 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t4662_ok : checkTreeNode 12 85 7 [1,0,2,6,0,3,0,0,0,5,4] [] [] t4662 = true := by
  decide +kernel
def t4661 : CertTree := (.conflictDup 0 3 9 11)
theorem t4661_ok : checkTreeNode 12 85 7 [1,6,2,0,0,3,0,0,0,5,4] [] [] t4661 = true := by
  decide +kernel
def t4660 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t4660_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,0,0,5,4] [6] [] t4660 = true := by
  decide +kernel
def t4659 : CertTree := (.branch false t11553 [(1,t11554),(3,t11555),(4,t11556),(6,t11557),(8,t11558)])
theorem t4659_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,5,0,6,4] [] [] t4659 = true := by
  dsimp only [t4659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11553_ok,t11554_ok,t11555_ok,t11556_ok,t11557_ok,t11558_ok]
  decide +kernel
def t4658 : CertTree := (.dual 10006 [(26,p 0x2e5a922d482e59cc5cf1c831e3082),(25,p 0x2e5a922d482e59cc4cf1c831e3082),(26,p 0x2e5a922d482e59cc4cf1c831a3082),(969,p 0x2e5a922d482649cc3cd1883122082),(281,p 0x172d491e39cc3c910830e1882),(280,p 0x172d491e39cc34910830e1882),(281,p 0x172d491e39cc18a50e1882)] [])
theorem t4658_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,5,6,0,4] [] [] t4658 = true := by
  decide +kernel
def t4657 : CertTree := (.dual 10000 [(588,p 0x2eb96940b49c5a4c44f1c831a2882),(588,p 0x2e5a5234910830e1882),(589,p 0x2e525234910830e1882)] [])
theorem t4657_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,6,5,0,0,4] [] [] t4657 = true := by
  decide +kernel
def t4656 : CertTree := (.dual 16 [(2,p 0x2eb96941324e610728d1883122082),(1,p 0x2d4a0e1882)] [])
theorem t4656_ok : checkTreeNode 12 85 7 [1,0,2,0,6,3,0,5,0,0,4] [] [] t4656 = true := by
  decide +kernel
def t4655 : CertTree := (.dual 8 [(1,p 0x2eb96941324e622314818a3122082),(2,p 0xa5281084)] [])
theorem t4655_ok : checkTreeNode 12 85 7 [1,0,2,6,0,3,0,5,0,0,4] [] [] t4655 = true := by
  decide +kernel
def t4654 : CertTree := (.dual 9999 [(357,p 0x2eb96941324e62268c41862083102),(714,p 0x2eb92941120e61a48841842082102),(715,p 0xbaa4a503c73986922106),(714,p 0x2e992940f1ce61a2108),(714,p 0xb92948f1ce61a2108)] [])
theorem t4654_ok : checkTreeNode 12 85 7 [1,6,2,0,0,3,0,5,0,0,4] [] [] t4654 = true := by
  decide +kernel
def t4653 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t4653_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,5,0,0,4] [6] [] t4653 = true := by
  decide +kernel
def t4652 : CertTree := (.branch false t11547 [(1,t11548),(3,t11549),(6,t11550),(7,t11551),(8,t11552)])
theorem t4652_ok : checkTreeNode 12 85 7 [1,0,2,0,5,3,0,0,0,6,4] [] [] t4652 = true := by
  dsimp only [t4652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11547_ok,t11548_ok,t11549_ok,t11550_ok,t11551_ok,t11552_ok]
  decide +kernel
def t4651 : CertTree := (.dual 10003 [(313,p 0x2e5a925d728e612728f1c831a3082),(312,p 0x2e5a925d320e610728d1883122082),(625,p 0x2e5a925511ce60e728d14830e1882),(312,p 0x2e5a924cf1ce60e1882),(313,p 0xb94a4911ce70e1882)] [])
theorem t4651_ok : checkTreeNode 12 85 7 [1,0,2,0,5,3,0,0,6,0,4] [] [] t4651 = true := by
  decide +kernel
def t4650 : CertTree := (.dual 8 [(1,p 0x2eb96941324e610728d1883122082),(2,p 0xa5281084)] [])
theorem t4650_ok : checkTreeNode 12 85 7 [1,0,2,0,5,3,0,6,0,0,4] [] [] t4650 = true := by
  decide +kernel
def t4649 : CertTree := (.dual 10002 [(336,p 0x2ebae5a0e290614828f1c831a3082),(201,p 0x2ebae520e250612828f18831a3082),(537,p 0xbaea90838d14830e1882),(604,p 0x5d321080e1082),(335,p 0x5d321080a1082),(672,p 0x5294)] [])
theorem t4649_ok : checkTreeNode 12 85 7 [1,0,2,0,5,3,6,0,0,0,4] [] [] t4649 = true := by
  decide +kernel
def t4648 : CertTree := (.conflictDup 2 4 4 6)
theorem t4648_ok : checkTreeNode 12 85 7 [1,0,2,6,5,3,0,0,0,0,4] [] [] t4648 = true := by
  decide +kernel
def t4647 : CertTree := (.conflictDup 1 3 4 6)
theorem t4647_ok : checkTreeNode 12 85 7 [1,6,2,0,5,3,0,0,0,0,4] [] [] t4647 = true := by
  decide +kernel
def t4646 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t4646_ok : checkTreeNode 12 85 7 [1,0,2,0,5,3,0,0,0,0,4] [6] [] t4646 = true := by
  decide +kernel
def t4645 : CertTree := (.dual 10006 [(26,p 0xbae59cc5cf1c831e3082),(25,p 0xbae59cc4cf1c831e3082),(26,p 0xbae59cc4cf1c831a3082),(969,p 0xba649cc3cd1883122082),(281,p 0x99e39cc3c910830e1882),(280,p 0x89e39cc34910830e1882),(281,p 0x89e39cc18a50e1882)] [])
theorem t4645_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,0,6,4,5] [] [] t4645 = true := by
  decide +kernel
def t4644 : CertTree := (.branch false t11541 [(1,t11542),(3,t11543),(4,t11544),(6,t11545),(8,t11546)])
theorem t4644_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,6,0,4,5] [] [] t4644 = true := by
  dsimp only [t4644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11541_ok,t11542_ok,t11543_ok,t11544_ok,t11545_ok,t11546_ok]
  decide +kernel
def t4643 : CertTree := (.conflictDup 5 7 9 11)
theorem t4643_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,6,0,0,4,5] [] [] t4643 = true := by
  decide +kernel
def t4642 : CertTree := (.conflictDup 4 6 9 11)
theorem t4642_ok : checkTreeNode 12 85 7 [1,0,2,0,6,3,0,0,0,4,5] [] [] t4642 = true := by
  decide +kernel
def t4641 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t4641_ok : checkTreeNode 12 85 7 [1,0,2,6,0,3,0,0,0,4,5] [] [] t4641 = true := by
  decide +kernel
def t4640 : CertTree := (.conflictDup 0 3 9 11)
theorem t4640_ok : checkTreeNode 12 85 7 [1,6,2,0,0,3,0,0,0,4,5] [] [] t4640 = true := by
  decide +kernel
def t4639 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t4639_ok : checkTreeNode 12 85 7 [1,0,2,0,0,3,0,0,0,4,5] [6] [] t4639 = true := by
  decide +kernel
def t1605 : CertTree := (.branch false t4660 [(1,t4661),(3,t4662),(4,t4663),(6,t4664),(7,t4665),(8,t4666)])
theorem t1605_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,0,0,0,5,4] [] [] t1605 = true := by
  dsimp only [t1605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4660_ok,t4661_ok,t4662_ok,t4663_ok,t4664_ok,t4665_ok,t4666_ok]
  decide +kernel
def t1604 : CertTree := (.dual 10003 [(385,p 0x5cb524bae59cc4cf1c831a3082),(384,p 0x5cb524ba641cc3cd1483122082),(962,p 0x5cb52499e39cc34910830e1882)] [])
theorem t1604_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,0,0,5,0,4] [] [] t1604 = true := by
  decide +kernel
def t1603 : CertTree := (.branch false t4653 [(1,t4654),(3,t4655),(4,t4656),(6,t4657),(8,t4658),(9,t4659)])
theorem t1603_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,0,5,0,0,4] [] [] t1603 = true := by
  dsimp only [t1603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4653_ok,t4654_ok,t4655_ok,t4656_ok,t4657_ok,t4658_ok,t4659_ok]
  decide +kernel
def t1602 : CertTree := (.dual 10006 [(556,p 0x5d75cb41c5a0c44f1c831a3082),(833,p 0x5d744841c420c34910830e1882),(278,p 0xbae421034910830e1882)] [])
theorem t1602_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,5,0,0,0,4] [] [] t1602 = true := by
  decide +kernel
def t1601 : CertTree := (.branch false t4646 [(1,t4647),(3,t4648),(6,t4649),(7,t4650),(8,t4651),(9,t4652)])
theorem t1601_ok : checkTreeNode 12 85 6 [1,0,2,0,5,3,0,0,0,0,4] [] [] t1601 = true := by
  dsimp only [t1601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4646_ok,t4647_ok,t4648_ok,t4649_ok,t4650_ok,t4651_ok,t4652_ok]
  decide +kernel
def t1600 : CertTree := (.dual 10001 [(60,p 0x5d75d320e61e39481ca3162882),(181,p 0x5d75d320e61e39481ca3122082),(964,p 0x5d75d320e61e314814a3122082),(60,p 0x5d755320e61e314814a3122082),(181,p 0x5d74d120e61e314814a3122082),(120,p 0x2eba288e730d14a4122082),(121,p 0xba68a239cc14a50e1882)] [])
theorem t1600_ok : checkTreeNode 12 85 6 [1,0,2,5,0,3,0,0,0,0,4] [] [] t1600 = true := by
  decide +kernel
def t1599 : CertTree := (.dual 2 [(1,p 0x174d13c73986922106),(1,p 0x264210)] [])
theorem t1599_ok : checkTreeNode 12 85 6 [1,5,2,0,0,3,0,0,0,0,4] [] [] t1599 = true := by
  decide +kernel
def t1598 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t1598_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,0,0,0,0,4] [5] [] t1598 = true := by
  decide +kernel
def t1597 : CertTree := (.branch false t4639 [(1,t4640),(3,t4641),(4,t4642),(6,t4643),(7,t4644),(8,t4645)])
theorem t1597_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,0,0,0,4,5] [] [] t1597 = true := by
  dsimp only [t1597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4639_ok,t4640_ok,t4641_ok,t4642_ok,t4643_ok,t4644_ok,t4645_ok]
  decide +kernel
def t1596 : CertTree := (.dual 10000 [(172,p 0xb96b50b5a4bae51cc44f1c831a3082),(690,p 0xb96b50b5a4ba641cc44d1883122082),(517,p 0xb96b50b5a49a239cc34910830e1882),(173,p 0xb96b50b5a48a239cc34910830e1882),(172,p 0x5cb5a88a239cc34910830e1882),(173,p 0x5cb5a889e39cc34910830e1882)] [])
theorem t1596_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,0,0,5,4,0] [] [] t1596 = true := by
  decide +kernel
def t1595 : CertTree := (.dual 10000 [(172,p 0xb96b5172d282e51cc44f1c831a3082),(690,p 0xb96b5172d282641cc44d1883122082),(517,p 0xb96b51725282239cc34910830e1882),(173,p 0x2e5ad42d292239cc34910830e1882),(172,p 0x2e5ad429292239cc34910830e1882),(173,p 0x2e5ad429291e39cc34910830e1882)] [])
theorem t1595_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,0,5,0,4,0] [] [] t1595 = true := by
  decide +kernel
def t1594 : CertTree := (.dual 10000 [(172,p 0xb96b5175cb41c520c44f1c831a3082),(690,p 0xb96b5175c941c420c44d1883122082),(517,p 0x5cb5a8ba6420e34910830e1882),(173,p 0x5cb5a8ba2420e34910830e1882),(172,p 0x5cb5a8aa2420e34910830e1882),(173,p 0x172d6a2a421034910830e1882)] [])
theorem t1594_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,5,0,0,4,0] [] [] t1594 = true := by
  decide +kernel
def t1593 : CertTree := (.dual 10000 [(172,p 0xb96b5175d728e610728f1c831a3082),(690,p 0xb96b5175d320e610728d1883122082),(517,p 0x5cb5a8ba688e730910830e1882),(173,p 0x5cb5a8ba288e730910830e1882),(172,p 0x5cb5a8aa288e730910830e1882),(173,p 0x5cb5a8aa278e730910830e1882)] [])
theorem t1593_ok : checkTreeNode 12 85 6 [1,0,2,0,5,3,0,0,0,4,0] [] [] t1593 = true := by
  decide +kernel
def t1592 : CertTree := (.dual 10000 [(172,p 0xb96b5175d728e62239481ca31a3082),(690,p 0xb96b5175d320e622314818a3122082),(517,p 0x172d6a2e9a239cc18a50e1882),(173,p 0x172d6a2e8a239cc18a50e1882),(172,p 0x172d6a2a8a239cc18a50e1882),(173,p 0x172d6a2a89e39cc18a50e1882)] [])
theorem t1592_ok : checkTreeNode 12 85 6 [1,0,2,5,0,3,0,0,0,4,0] [] [] t1592 = true := by
  decide +kernel
def t1591 : CertTree := (.dual 9999 [(172,p 0xb96b5175d728e62278e41862083102),(690,p 0xb96b5175d320e62268c41842082102),(517,p 0x2e5ad45d34473986922106),(173,p 0x2e5ad45d14473986922106),(172,p 0x2e5ad45514473986922106),(173,p 0x2e5ad45513c73986922106)] [])
theorem t1591_ok : checkTreeNode 12 85 6 [1,5,2,0,0,3,0,0,0,4,0] [] [] t1591 = true := by
  decide +kernel
def t1590 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f1883162882),(1,p 0x172d6a2eba641cc3cd1483122082),(2,p 0x172d6a2eba241cc3cd1083122082),(3,p 0x5cb5a8ba288e730d14840e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t1590_ok : checkTreeNode 12 85 6 [1,0,2,0,0,3,0,0,0,4,0] [5] [] t1590 = true := by
  decide +kernel
def t398 : CertTree := (.branch false t1598 [(1,t1599),(3,t1600),(4,t1601),(6,t1602),(7,t1603),(8,t1604),(9,t1605)])
theorem t398_ok : checkTreeNode 12 85 5 [1,0,2,0,0,3,0,0,0,0,4] [] [] t398 = true := by
  dsimp only [t398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1598_ok,t1599_ok,t1600_ok,t1601_ok,t1602_ok,t1603_ok,t1604_ok,t1605_ok]
  decide +kernel
def t397 : CertTree := (.branch false t1590 [(1,t1591),(3,t1592),(4,t1593),(6,t1594),(7,t1595),(8,t1596),(10,t1597)])
theorem t397_ok : checkTreeNode 12 85 5 [1,0,2,0,0,3,0,0,0,4,0] [] [] t397 = true := by
  dsimp only [t397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1590_ok,t1591_ok,t1592_ok,t1593_ok,t1594_ok,t1595_ok,t1596_ok,t1597_ok]
  decide +kernel
def t396 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t396_ok : checkTreeNode 12 85 5 [1,0,2,0,0,3,0,0,4,0,0] [] [] t396 = true := by
  decide +kernel
def t395 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t395_ok : checkTreeNode 12 85 5 [1,0,2,0,0,3,0,4,0,0,0] [] [] t395 = true := by
  decide +kernel
def t394 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t394_ok : checkTreeNode 12 85 5 [1,0,2,0,0,3,4,0,0,0,0] [] [] t394 = true := by
  decide +kernel
def t393 : CertTree := (.dual 10000 [(550,p 0x175d75d728e612728f1c831a3082),(207,p 0x175d75d320e610728d1883162882),(137,p 0x2ebae99e39cc10840e1882),(92,p 0xbaeaa639ce10840e1882),(253,p 0x5d75531ce70e1882),(137,p 0x5d75511ce70e1882),(92,p 0x5d74d11ce70e1882)] [])
theorem t393_ok : checkTreeNode 12 85 5 [1,0,2,0,4,3,0,0,0,0,0] [] [] t393 = true := by
  decide +kernel
def t392 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e61e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t392_ok : checkTreeNode 12 85 5 [1,0,2,4,0,3,0,0,0,0,0] [] [] t392 = true := by
  decide +kernel
def t391 : CertTree := (.dual 40 [(2,p 0x175d75d320e61e68a41852082902),(1,p 0x175d75d320e61e68a41842082102),(3,p 0x175d74d120e61e58841842082102),(1,p 0x5d74d3447398314a),(4,p 0x175d344739c294a)] [])
theorem t391_ok : checkTreeNode 12 85 5 [1,4,2,0,0,3,0,0,0,0,0] [] [] t391 = true := by
  decide +kernel
def t390 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f1883162882),(1,p 0x2ebaeba641cc3cd1483122082),(2,p 0x2ebaeba241cc3cd1083122082),(3,p 0xbaeba288e730d14840e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t390_ok : checkTreeNode 12 85 5 [1,0,2,0,0,3,0,0,0,0,0] [4] [] t390 = true := by
  decide +kernel
def t74 : CertTree := (.branch false t390 [(1,t391),(3,t392),(4,t393),(6,t394),(7,t395),(8,t396),(9,t397),(10,t398)])
theorem t74_ok : checkTreeNode 12 85 4 [1,0,2,0,0,3,0,0,0,0,0] [] [] t74 = true := by
  dsimp only [t74, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t390_ok,t391_ok,t392_ok,t393_ok,t394_ok,t395_ok,t396_ok,t397_ok,t398_ok]
  decide +kernel
end Pure12L85
