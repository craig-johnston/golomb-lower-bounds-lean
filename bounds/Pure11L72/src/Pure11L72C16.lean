import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t217828 : CertTree := (.conflictDup 0 4 6 10)
theorem t217828_ok : checkTreeNode 11 72 14 [5,9,1,11,0,2,6,13,3,4] [] [] t217828 = true := by
  decide +kernel
def t217827 : CertTree := (.conflictDup 1 4 4 7)
theorem t217827_ok : checkTreeNode 11 72 14 [5,9,1,11,13,2,6,0,3,4] [] [] t217827 = true := by
  decide +kernel
def t217826 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217826_ok : checkTreeNode 11 72 14 [5,9,1,11,0,2,6,0,3,4] [13] [] t217826 = true := by
  decide +kernel
def t203444 : CertTree := (.conflictDup 4 7 7 10)
theorem t203444_ok : checkTreeNode 11 72 13 [5,9,1,0,11,2,6,12,3,4] [] [] t203444 = true := by
  decide +kernel
def t203443 : CertTree := (.conflictDup 2 4 4 6)
theorem t203443_ok : checkTreeNode 11 72 13 [5,9,1,12,11,2,6,0,3,4] [] [] t203443 = true := by
  decide +kernel
def t203442 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203442_ok : checkTreeNode 11 72 13 [5,9,1,0,11,2,6,0,3,4] [12] [] t203442 = true := by
  decide +kernel
def t203441 : CertTree := (.branch false t217826 [(4,t217827),(7,t217828)])
theorem t203441_ok : checkTreeNode 11 72 13 [5,9,1,11,0,2,6,0,3,4] [] [] t203441 = true := by
  dsimp only [t203441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217826_ok,t217827_ok,t217828_ok]
  decide +kernel
def t203440 : CertTree := (.conflictDup 4 7 7 10)
theorem t203440_ok : checkTreeNode 11 72 13 [5,9,1,0,6,2,11,12,3,4] [] [] t203440 = true := by
  decide +kernel
def t203439 : CertTree := (.conflictDup 2 4 5 7)
theorem t203439_ok : checkTreeNode 11 72 13 [5,9,1,12,6,2,11,0,3,4] [] [] t203439 = true := by
  decide +kernel
def t203438 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203438_ok : checkTreeNode 11 72 13 [5,9,1,0,6,2,11,0,3,4] [12] [] t203438 = true := by
  decide +kernel
def t177388 : CertTree := (.conflictDup 5 7 7 10)
theorem t177388_ok : checkTreeNode 11 72 12 [5,0,1,0,8,2,11,6,3,4] [] [] t177388 = true := by
  decide +kernel
def t177387 : CertTree := (.dual 10003 [(1429,p 0x2649cc1ce5121882),(1428,p 0x1884)] [])
theorem t177387_ok : checkTreeNode 11 72 12 [5,0,1,11,8,2,0,6,3,4] [] [] t177387 = true := by
  decide +kernel
def t177386 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t177386_ok : checkTreeNode 11 72 12 [5,11,1,0,8,2,0,6,3,4] [] [] t177386 = true := by
  decide +kernel
def t177385 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177385_ok : checkTreeNode 11 72 12 [5,0,1,0,8,2,0,6,3,4] [11] [] t177385 = true := by
  decide +kernel
def t177384 : CertTree := (.conflictDup 0 2 7 9)
theorem t177384_ok : checkTreeNode 11 72 12 [5,9,1,0,0,2,6,11,3,4] [] [] t177384 = true := by
  decide +kernel
def t177383 : CertTree := (.branch false t203442 [(3,t203443),(7,t203444)])
theorem t177383_ok : checkTreeNode 11 72 12 [5,9,1,0,11,2,6,0,3,4] [] [] t177383 = true := by
  dsimp only [t177383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203442_ok,t203443_ok,t203444_ok]
  decide +kernel
def t177382 : CertTree := (.advance 2 4 t203441)
theorem t177382_ok : checkTreeNode 11 72 12 [5,9,1,11,0,2,6,0,3,4] [] [] t177382 = true := by
  dsimp only [t177382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203441_ok]
  decide +kernel
def t177381 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177381_ok : checkTreeNode 11 72 12 [5,9,1,0,0,2,6,0,3,4] [11] [] t177381 = true := by
  decide +kernel
def t177380 : CertTree := (.conflictDup 0 2 7 9)
theorem t177380_ok : checkTreeNode 11 72 12 [5,9,1,0,6,2,0,11,3,4] [] [] t177380 = true := by
  decide +kernel
def t177379 : CertTree := (.branch false t203438 [(3,t203439),(7,t203440)])
theorem t177379_ok : checkTreeNode 11 72 12 [5,9,1,0,6,2,11,0,3,4] [] [] t177379 = true := by
  dsimp only [t177379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203438_ok,t203439_ok,t203440_ok]
  decide +kernel
def t177378 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t177378_ok : checkTreeNode 11 72 12 [5,9,1,11,6,2,0,0,3,4] [] [] t177378 = true := by
  decide +kernel
def t177377 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177377_ok : checkTreeNode 11 72 12 [5,9,1,0,6,2,0,0,3,4] [11] [] t177377 = true := by
  decide +kernel
def t143065 : CertTree := (.branch false t177385 [(1,t177386),(3,t177387),(6,t177388)])
theorem t143065_ok : checkTreeNode 11 72 11 [5,0,1,0,8,2,0,6,3,4] [] [] t143065 = true := by
  dsimp only [t143065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177385_ok,t177386_ok,t177387_ok,t177388_ok]
  decide +kernel
def t143064 : CertTree := (.branch false t177381 [(3,t177382),(4,t177383),(7,t177384)])
theorem t143064_ok : checkTreeNode 11 72 11 [5,9,1,0,0,2,6,0,3,4] [] [] t143064 = true := by
  dsimp only [t143064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177381_ok,t177382_ok,t177383_ok,t177384_ok]
  decide +kernel
def t143063 : CertTree := (.conflictDup 5 7 7 9)
theorem t143063_ok : checkTreeNode 11 72 11 [5,0,1,0,6,2,10,9,3,4] [] [] t143063 = true := by
  decide +kernel
def t143062 : CertTree := (.conflictDup 3 5 7 10)
theorem t143062_ok : checkTreeNode 11 72 11 [5,0,1,10,6,2,0,9,3,4] [] [] t143062 = true := by
  decide +kernel
def t143061 : CertTree := (.conflictDup 0 3 7 10)
theorem t143061_ok : checkTreeNode 11 72 11 [5,10,1,0,6,2,0,9,3,4] [] [] t143061 = true := by
  decide +kernel
def t143060 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143060_ok : checkTreeNode 11 72 11 [5,0,1,0,6,2,0,9,3,4] [10] [] t143060 = true := by
  decide +kernel
def t143059 : CertTree := (.branch false t177377 [(3,t177378),(6,t177379),(7,t177380)])
theorem t143059_ok : checkTreeNode 11 72 11 [5,9,1,0,6,2,0,0,3,4] [] [] t143059 = true := by
  dsimp only [t143059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177377_ok,t177378_ok,t177379_ok,t177380_ok]
  decide +kernel
def t103685 : CertTree := (.dual 16 [(3,p 0x111cc5162906),(1,p 0x18c6162906)] [])
theorem t103685_ok : checkTreeNode 11 72 10 [5,7,1,0,3,0,2,9,6,4] [] [] t103685 = true := by
  decide +kernel
def t103684 : CertTree := (.conflictDup 0 2 4 6)
theorem t103684_ok : checkTreeNode 11 72 10 [5,7,1,0,3,9,2,0,6,4] [] [] t103684 = true := by
  decide +kernel
def t103683 : CertTree := (.conflictDup 2 4 8 10)
theorem t103683_ok : checkTreeNode 11 72 10 [5,7,1,9,3,0,2,0,6,4] [] [] t103683 = true := by
  decide +kernel
def t103682 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t103682_ok : checkTreeNode 11 72 10 [5,7,1,0,3,0,2,0,6,4] [9] [] t103682 = true := by
  decide +kernel
def t103681 : CertTree := (.conflictDup 0 3 6 8)
theorem t103681_ok : checkTreeNode 11 72 10 [4,6,1,0,3,0,2,9,8,5] [] [] t103681 = true := by
  decide +kernel
def t103680 : CertTree := (.conflictDup 0 3 5 7)
theorem t103680_ok : checkTreeNode 11 72 10 [4,6,1,0,3,9,2,0,8,5] [] [] t103680 = true := by
  decide +kernel
def t103679 : CertTree := (.conflictDup 2 5 8 10)
theorem t103679_ok : checkTreeNode 11 72 10 [4,6,1,9,3,0,2,0,8,5] [] [] t103679 = true := by
  decide +kernel
def t103678 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t103678_ok : checkTreeNode 11 72 10 [4,6,1,0,3,0,2,0,8,5] [9] [] t103678 = true := by
  decide +kernel
def t103631 : CertTree := (.advance 4 6 t143065)
theorem t103631_ok : checkTreeNode 11 72 10 [5,0,1,0,8,2,0,6,3,4] [] [] t103631 = true := by
  dsimp only [t103631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143065_ok]
  decide +kernel
def t103630 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t103630_ok : checkTreeNode 11 72 10 [5,0,1,0,0,2,6,9,3,4] [] [] t103630 = true := by
  decide +kernel
def t103629 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x84201884)] [])
theorem t103629_ok : checkTreeNode 11 72 10 [5,0,1,0,9,2,6,0,3,4] [] [] t103629 = true := by
  decide +kernel
def t103628 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0x1884)] [])
theorem t103628_ok : checkTreeNode 11 72 10 [5,0,1,9,0,2,6,0,3,4] [] [] t103628 = true := by
  decide +kernel
def t103627 : CertTree := (.advance 1 3 t143064)
theorem t103627_ok : checkTreeNode 11 72 10 [5,9,1,0,0,2,6,0,3,4] [] [] t103627 = true := by
  dsimp only [t103627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143064_ok]
  decide +kernel
def t103626 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t103626_ok : checkTreeNode 11 72 10 [5,0,1,0,0,2,6,0,3,4] [9] [] t103626 = true := by
  decide +kernel
def t103625 : CertTree := (.branch false t143060 [(1,t143061),(3,t143062),(6,t143063)])
theorem t103625_ok : checkTreeNode 11 72 10 [5,0,1,0,6,2,0,9,3,4] [] [] t103625 = true := by
  dsimp only [t103625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143060_ok,t143061_ok,t143062_ok,t143063_ok]
  decide +kernel
def t103624 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x84201884)] [])
theorem t103624_ok : checkTreeNode 11 72 10 [5,0,1,0,6,2,9,0,3,4] [] [] t103624 = true := by
  decide +kernel
def t103623 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t103623_ok : checkTreeNode 11 72 10 [5,0,1,9,6,2,0,0,3,4] [] [] t103623 = true := by
  decide +kernel
def t103622 : CertTree := (.advance 1 3 t143059)
theorem t103622_ok : checkTreeNode 11 72 10 [5,9,1,0,6,2,0,0,3,4] [] [] t103622 = true := by
  dsimp only [t103622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143059_ok]
  decide +kernel
def t103621 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103621_ok : checkTreeNode 11 72 10 [5,0,1,0,6,2,0,0,3,4] [9] [] t103621 = true := by
  decide +kernel
def t64616 : CertTree := (.branch false t103682 [(3,t103683),(5,t103684),(7,t103685)])
theorem t64616_ok : checkTreeNode 11 72 9 [5,7,1,0,3,0,2,0,6,4] [] [] t64616 = true := by
  dsimp only [t64616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103682_ok,t103683_ok,t103684_ok,t103685_ok]
  decide +kernel
def t64615 : CertTree := (.conflictDup 0 3 8 10)
theorem t64615_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,2,0,8,4] [] [] t64615 = true := by
  decide +kernel
def t64614 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t64614_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,2,8,0,4] [] [] t64614 = true := by
  decide +kernel
def t64613 : CertTree := (.conflictDup 0 2 4 6)
theorem t64613_ok : checkTreeNode 11 72 9 [5,6,1,0,3,8,2,0,0,4] [] [] t64613 = true := by
  decide +kernel
def t64612 : CertTree := (.conflictDup 0 2 3 5)
theorem t64612_ok : checkTreeNode 11 72 9 [5,6,1,8,3,0,2,0,0,4] [] [] t64612 = true := by
  decide +kernel
def t64611 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64611_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,2,0,0,4] [8] [] t64611 = true := by
  decide +kernel
def t64610 : CertTree := (.branch false t103678 [(3,t103679),(5,t103680),(7,t103681)])
theorem t64610_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,2,0,8,5] [] [] t64610 = true := by
  dsimp only [t64610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103678_ok,t103679_ok,t103680_ok,t103681_ok]
  decide +kernel
def t64609 : CertTree := (.conflictDup 0 2 6 8)
theorem t64609_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,2,8,0,5] [] [] t64609 = true := by
  decide +kernel
def t64608 : CertTree := (.conflictDup 0 2 5 7)
theorem t64608_ok : checkTreeNode 11 72 9 [4,6,1,0,3,8,2,0,0,5] [] [] t64608 = true := by
  decide +kernel
def t64607 : CertTree := (.conflictDup 0 3 3 5)
theorem t64607_ok : checkTreeNode 11 72 9 [4,6,1,8,3,0,2,0,0,5] [] [] t64607 = true := by
  decide +kernel
def t64606 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64606_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,2,0,0,5] [8] [] t64606 = true := by
  decide +kernel
def t64521 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64521_ok : checkTreeNode 11 72 9 [5,0,1,0,0,2,8,6,3,4] [] [] t64521 = true := by
  decide +kernel
def t64520 : CertTree := (.advance 7 9 t103631)
theorem t64520_ok : checkTreeNode 11 72 9 [5,0,1,0,8,2,0,6,3,4] [] [] t64520 = true := by
  dsimp only [t64520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103631_ok]
  decide +kernel
def t64519 : CertTree := (.conflictDup 2 4 7 9)
theorem t64519_ok : checkTreeNode 11 72 9 [5,0,1,8,0,2,0,6,3,4] [] [] t64519 = true := by
  decide +kernel
def t64518 : CertTree := (.conflictDup 0 2 7 10)
theorem t64518_ok : checkTreeNode 11 72 9 [5,8,1,0,0,2,0,6,3,4] [] [] t64518 = true := by
  decide +kernel
def t64517 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64517_ok : checkTreeNode 11 72 9 [5,0,1,0,0,2,0,6,3,4] [8] [] t64517 = true := by
  decide +kernel
def t64516 : CertTree := (.branch false t103626 [(1,t103627),(3,t103628),(4,t103629),(7,t103630)])
theorem t64516_ok : checkTreeNode 11 72 9 [5,0,1,0,0,2,6,0,3,4] [] [] t64516 = true := by
  dsimp only [t64516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103626_ok,t103627_ok,t103628_ok,t103629_ok,t103630_ok]
  decide +kernel
def t64515 : CertTree := (.branch false t103621 [(1,t103622),(3,t103623),(6,t103624),(7,t103625)])
theorem t64515_ok : checkTreeNode 11 72 9 [5,0,1,0,6,2,0,0,3,4] [] [] t64515 = true := by
  dsimp only [t64515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103621_ok,t103622_ok,t103623_ok,t103624_ok,t103625_ok]
  decide +kernel
def t33666 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33666_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,2,7,6,4] [] [] t33666 = true := by
  decide +kernel
def t33665 : CertTree := (.conflictDup 4 6 8 10)
theorem t33665_ok : checkTreeNode 11 72 8 [5,0,1,0,3,7,2,0,6,4] [] [] t33665 = true := by
  decide +kernel
def t33664 : CertTree := (.conflictDup 3 5 8 10)
theorem t33664_ok : checkTreeNode 11 72 8 [5,0,1,7,3,0,2,0,6,4] [] [] t33664 = true := by
  decide +kernel
def t33663 : CertTree := (.advance 1 3 t64616)
theorem t33663_ok : checkTreeNode 11 72 8 [5,7,1,0,3,0,2,0,6,4] [] [] t33663 = true := by
  dsimp only [t33663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64616_ok]
  decide +kernel
def t33662 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33662_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,2,0,6,4] [7] [] t33662 = true := by
  decide +kernel
def t33661 : CertTree := (.branch false t64611 [(3,t64612),(5,t64613),(7,t64614),(8,t64615)])
theorem t33661_ok : checkTreeNode 11 72 8 [5,6,1,0,3,0,2,0,0,4] [] [] t33661 = true := by
  dsimp only [t33661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64611_ok,t64612_ok,t64613_ok,t64614_ok,t64615_ok]
  decide +kernel
def t33660 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33660_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,2,7,6,5] [] [] t33660 = true := by
  decide +kernel
def t33659 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t33659_ok : checkTreeNode 11 72 8 [4,0,1,0,3,7,2,0,6,5] [] [] t33659 = true := by
  decide +kernel
def t33658 : CertTree := (.conflictDup 2 5 8 10)
theorem t33658_ok : checkTreeNode 11 72 8 [4,0,1,7,3,0,2,0,6,5] [] [] t33658 = true := by
  decide +kernel
def t33657 : CertTree := (.conflictDup 0 2 8 10)
theorem t33657_ok : checkTreeNode 11 72 8 [4,7,1,0,3,0,2,0,6,5] [] [] t33657 = true := by
  decide +kernel
def t33656 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33656_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,2,0,6,5] [7] [] t33656 = true := by
  decide +kernel
def t33655 : CertTree := (.branch false t64606 [(3,t64607),(5,t64608),(7,t64609),(8,t64610)])
theorem t33655_ok : checkTreeNode 11 72 8 [4,6,1,0,3,0,2,0,0,5] [] [] t33655 = true := by
  dsimp only [t33655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64606_ok,t64607_ok,t64608_ok,t64609_ok,t64610_ok]
  decide +kernel
def t33557 : CertTree := (.branch false t64517 [(1,t64518),(3,t64519),(4,t64520),(6,t64521)])
theorem t33557_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,0,6,3,4] [] [] t33557 = true := by
  dsimp only [t33557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64517_ok,t64518_ok,t64519_ok,t64520_ok,t64521_ok]
  decide +kernel
def t33556 : CertTree := (.advance 5 7 t64516)
theorem t33556_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,6,0,3,4] [] [] t33556 = true := by
  dsimp only [t33556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64516_ok]
  decide +kernel
def t33555 : CertTree := (.advance 4 6 t64515)
theorem t33555_ok : checkTreeNode 11 72 8 [5,0,1,0,6,2,0,0,3,4] [] [] t33555 = true := by
  dsimp only [t33555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64515_ok]
  decide +kernel
def t33554 : CertTree := (.conflictDup 5 7 7 9)
theorem t33554_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,7,6,3,5] [] [] t33554 = true := by
  decide +kernel
def t33553 : CertTree := (.conflictDup 4 6 7 9)
theorem t33553_ok : checkTreeNode 11 72 8 [4,0,1,0,7,2,0,6,3,5] [] [] t33553 = true := by
  decide +kernel
def t33552 : CertTree := (.conflictDup 2 4 8 10)
theorem t33552_ok : checkTreeNode 11 72 8 [4,0,1,7,0,2,0,6,3,5] [] [] t33552 = true := by
  decide +kernel
def t33551 : CertTree := (.conflictDup 1 3 8 10)
theorem t33551_ok : checkTreeNode 11 72 8 [4,7,1,0,0,2,0,6,3,5] [] [] t33551 = true := by
  decide +kernel
def t33550 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33550_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,0,6,3,5] [7] [] t33550 = true := by
  decide +kernel
def t14751 : CertTree := (.branch false t33662 [(1,t33663),(3,t33664),(5,t33665),(7,t33666)])
theorem t14751_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,2,0,6,4] [] [] t14751 = true := by
  dsimp only [t14751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33662_ok,t33663_ok,t33664_ok,t33665_ok,t33666_ok]
  decide +kernel
def t14750 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14750_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,2,6,0,4] [] [] t14750 = true := by
  decide +kernel
def t14749 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14749_ok : checkTreeNode 11 72 7 [5,0,1,0,3,6,2,0,0,4] [] [] t14749 = true := by
  decide +kernel
def t14748 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14748_ok : checkTreeNode 11 72 7 [5,0,1,6,3,0,2,0,0,4] [] [] t14748 = true := by
  decide +kernel
def t14747 : CertTree := (.advance 1 3 t33661)
theorem t14747_ok : checkTreeNode 11 72 7 [5,6,1,0,3,0,2,0,0,4] [] [] t14747 = true := by
  dsimp only [t14747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33661_ok]
  decide +kernel
def t14746 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14746_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,2,0,0,4] [6] [] t14746 = true := by
  decide +kernel
def t14745 : CertTree := (.branch false t33656 [(1,t33657),(3,t33658),(5,t33659),(7,t33660)])
theorem t14745_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,2,0,6,5] [] [] t14745 = true := by
  dsimp only [t14745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33656_ok,t33657_ok,t33658_ok,t33659_ok,t33660_ok]
  decide +kernel
def t14744 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14744_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,2,6,0,5] [] [] t14744 = true := by
  decide +kernel
def t14743 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14743_ok : checkTreeNode 11 72 7 [4,0,1,0,3,6,2,0,0,5] [] [] t14743 = true := by
  decide +kernel
def t14742 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14742_ok : checkTreeNode 11 72 7 [4,0,1,6,3,0,2,0,0,5] [] [] t14742 = true := by
  decide +kernel
def t14741 : CertTree := (.advance 1 3 t33655)
theorem t14741_ok : checkTreeNode 11 72 7 [4,6,1,0,3,0,2,0,0,5] [] [] t14741 = true := by
  dsimp only [t14741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33655_ok]
  decide +kernel
def t14740 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14740_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,2,0,0,5] [6] [] t14740 = true := by
  decide +kernel
def t14646 : CertTree := (.advance 8 10 t33557)
theorem t14646_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,0,6,3,4] [] [] t14646 = true := by
  dsimp only [t14646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33557_ok]
  decide +kernel
def t14645 : CertTree := (.advance 8 10 t33556)
theorem t14645_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,6,0,3,4] [] [] t14645 = true := by
  dsimp only [t14645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33556_ok]
  decide +kernel
def t14644 : CertTree := (.advance 8 10 t33555)
theorem t14644_ok : checkTreeNode 11 72 7 [5,0,1,0,6,2,0,0,3,4] [] [] t14644 = true := by
  dsimp only [t14644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33555_ok]
  decide +kernel
def t14643 : CertTree := (.conflictDup 2 4 8 10)
theorem t14643_ok : checkTreeNode 11 72 7 [5,0,1,6,0,2,0,0,3,4] [] [] t14643 = true := by
  decide +kernel
def t14642 : CertTree := (.conflictDup 1 3 8 10)
theorem t14642_ok : checkTreeNode 11 72 7 [5,6,1,0,0,2,0,0,3,4] [] [] t14642 = true := by
  decide +kernel
def t14641 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14641_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,0,0,3,4] [6] [] t14641 = true := by
  decide +kernel
def t14640 : CertTree := (.branch false t33550 [(1,t33551),(3,t33552),(4,t33553),(6,t33554)])
theorem t14640_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,0,6,3,5] [] [] t14640 = true := by
  dsimp only [t14640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33550_ok,t33551_ok,t33552_ok,t33553_ok,t33554_ok]
  decide +kernel
def t14639 : CertTree := (.conflictDup 5 7 8 10)
theorem t14639_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,6,0,3,5] [] [] t14639 = true := by
  decide +kernel
def t14638 : CertTree := (.conflictDup 4 6 8 10)
theorem t14638_ok : checkTreeNode 11 72 7 [4,0,1,0,6,2,0,0,3,5] [] [] t14638 = true := by
  decide +kernel
def t14637 : CertTree := (.dual 10002 [(1333,p 0x55324e61e314818a3122082),(334,p 0x99e39cc18a5122082)] [])
theorem t14637_ok : checkTreeNode 11 72 7 [4,0,1,6,0,2,0,0,3,5] [] [] t14637 = true := by
  decide +kernel
def t14636 : CertTree := (.dual 10000 [(2857,p 0x2a78e730d24420c2104),(1429,p 0x44f1ce61a2108),(1428,p 0x739c294a)] [])
theorem t14636_ok : checkTreeNode 11 72 7 [4,6,1,0,0,2,0,0,3,5] [] [] t14636 = true := by
  decide +kernel
def t14635 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14635_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,0,0,3,5] [6] [] t14635 = true := by
  decide +kernel
def t4935 : CertTree := (.dual 9998 [(476,p 0xa94839528c51e390634b),(476,p 0xa94838f1cc51629062c7),(238,p 0xa94838f1cc51629061c7),(953,p 0x1c3)] [])
theorem t4935_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,2,0,5,4] [] [] t4935 = true := by
  decide +kernel
def t4934 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a29062c7),(295,p 0x15292814939120c51629061c7),(294,p 0x54a4a02908145),(1176,p 0x143)] [])
theorem t4934_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,2,5,0,4] [] [] t4934 = true := by
  decide +kernel
def t4933 : CertTree := (.dual 10006 [(313,p 0x1554a41c520c29051e39062cb),(312,p 0x1554a41c520c21051e31062cb),(313,p 0x1554a41c520c21051e31062c7),(937,p 0x5252143),(5000,p 0x3)] [])
theorem t4933_ok : checkTreeNode 11 72 6 [0,0,1,0,3,5,2,0,0,4] [] [] t4933 = true := by
  decide +kernel
def t4932 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731031862cb),(2,p 0xaaa520e4473143188249),(2,p 0x1529081e318a1c7),(1,p 0xa4a4318c145),(9,p 0x3)] [])
theorem t4932_ok : checkTreeNode 11 72 6 [0,0,1,5,3,0,2,0,0,4] [] [] t4932 = true := by
  decide +kernel
def t4931 : CertTree := (.dual 10002 [(345,p 0x1554a41ca94628f1c830e410b),(517,p 0x1554a41c890628b14830a4107),(345,p 0x1554941c78e628b14830a4107),(1724,p 0x129483),(3966,p 0x3)] [])
theorem t4931_ok : checkTreeNode 11 72 6 [0,5,1,0,3,0,2,0,0,4] [] [] t4931 = true := by
  decide +kernel
def t4930 : CertTree := (.branch false t14746 [(1,t14747),(3,t14748),(5,t14749),(7,t14750),(8,t14751)])
theorem t4930_ok : checkTreeNode 11 72 6 [5,0,1,0,3,0,2,0,0,4] [] [] t4930 = true := by
  dsimp only [t4930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14746_ok,t14747_ok,t14748_ok,t14749_ok,t14750_ok,t14751_ok]
  decide +kernel
def t4929 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t4929_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,2,0,0,4] [5] [] t4929 = true := by
  decide +kernel
def t4928 : CertTree := (.branch false t14740 [(1,t14741),(3,t14742),(5,t14743),(7,t14744),(8,t14745)])
theorem t4928_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,2,0,0,5] [] [] t4928 = true := by
  dsimp only [t4928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14740_ok,t14741_ok,t14742_ok,t14743_ok,t14744_ok,t14745_ok]
  decide +kernel
def t4927 : CertTree := (.dual 20 [(1,p 0x2a529254a41c992628f1c83162882),(2,p 0x2a529254941c78e628b14830e1882),(2,p 0xa5281884)] [])
theorem t4927_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,2,0,5,0] [] [] t4927 = true := by
  decide +kernel
def t4926 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4926_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,2,5,0,0] [] [] t4926 = true := by
  decide +kernel
def t4925 : CertTree := (.dual 10005 [(556,p 0x2aaaa520e290610828f1c831a2082),(1111,p 0x1555321071083091083121882),(4444,p 0x5294)] [])
theorem t4925_ok : checkTreeNode 11 72 6 [4,0,1,0,3,5,2,0,0,0] [] [] t4925 = true := by
  decide +kernel
def t4924 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398818c3162882),(2,p 0x15555290722398a18c4122082),(2,p 0x2aa94840f18c50e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t4924_ok : checkTreeNode 11 72 6 [4,0,1,5,3,0,2,0,0,0] [] [] t4924 = true := by
  decide +kernel
def t4923 : CertTree := (.dual 10000 [(1111,p 0x2aaaa520e44831468a41852082902),(1111,p 0x55321081a318a),(2222,p 0x2a4a52),(2223,p 0x5294)] [])
theorem t4923_ok : checkTreeNode 11 72 6 [4,5,1,0,3,0,2,0,0,0] [] [] t4923 = true := by
  decide +kernel
def t4922 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t4922_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,2,0,0,0] [5] [] t4922 = true := by
  decide +kernel
def t4871 : CertTree := (.dual 20 [(1,p 0x54a39899a3106249),(1,p 0x54a39879a3106249),(2,p 0x69221061c7)] [])
theorem t4871_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,0,5,3,4] [] [] t4871 = true := by
  decide +kernel
def t4870 : CertTree := (.conflictDup 5 7 8 10)
theorem t4870_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,5,0,3,4] [] [] t4870 = true := by
  decide +kernel
def t4869 : CertTree := (.conflictDup 4 6 8 10)
theorem t4869_ok : checkTreeNode 11 72 6 [0,0,1,0,5,2,0,0,3,4] [] [] t4869 = true := by
  decide +kernel
def t4868 : CertTree := (.dual 9999 [(833,p 0xaaa49cc3c629031462c9),(417,p 0xaa641cc3462903146249),(208,p 0xaa239cc3452902946249),(209,p 0x39ce1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t4868_ok : checkTreeNode 11 72 6 [0,0,1,5,0,2,0,0,3,4] [] [] t4868 = true := by
  decide +kernel
def t4867 : CertTree := (.dual 10004 [(455,p 0xaaa51cc3cf18830c4109),(1590,p 0xa9e39cc3491083084107),(76,p 0x89e39cc3491083084107),(1061,p 0x44f1ce60c5287)] [])
theorem t4867_ok : checkTreeNode 11 72 6 [0,5,1,0,0,2,0,0,3,4] [] [] t4867 = true := by
  decide +kernel
def t4866 : CertTree := (.branch false t14641 [(1,t14642),(3,t14643),(4,t14644),(6,t14645),(7,t14646)])
theorem t4866_ok : checkTreeNode 11 72 6 [5,0,1,0,0,2,0,0,3,4] [] [] t4866 = true := by
  dsimp only [t4866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14641_ok,t14642_ok,t14643_ok,t14644_ok,t14645_ok,t14646_ok]
  decide +kernel
def t4865 : CertTree := (.dual 30 [(1,p 0x1554a39889e31062cb),(2,p 0x1554839879a2906249),(2,p 0x54f1ce61a29081c7),(1,p 0x1ce7162108145),(9,p 0x3)] [])
theorem t4865_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,0,0,3,4] [5] [] t4865 = true := by
  decide +kernel
def t4864 : CertTree := (.branch false t14635 [(1,t14636),(3,t14637),(4,t14638),(6,t14639),(7,t14640)])
theorem t4864_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,0,3,5] [] [] t4864 = true := by
  dsimp only [t4864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14635_ok,t14636_ok,t14637_ok,t14638_ok,t14639_ok,t14640_ok]
  decide +kernel
def t4863 : CertTree := (.dual 10001 [(500,p 0x2a529229482a51cc4cd1883122082),(500,p 0x2a529229482a49cc3cd1883122082),(167,p 0x2a529229482239cc34910830e1882),(833,p 0x54a524529034910830e1882)] [])
theorem t4863_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,5,3,0] [] [] t4863 = true := by
  decide +kernel
def t4862 : CertTree := (.dual 10001 [(385,p 0x2a529254a41c520c4cf1c831a2082),(384,p 0x2a529254a41c520c3cd1883122082),(1154,p 0x54a5244a1034910830e1882)] [])
theorem t4862_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,5,0,3,0] [] [] t4862 = true := by
  decide +kernel
def t4861 : CertTree := (.dual 10000 [(714,p 0x2a529255528e614728f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t4861_ok : checkTreeNode 11 72 6 [4,0,1,0,5,2,0,0,3,0] [] [] t4861 = true := by
  decide +kernel
def t4860 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t4860_ok : checkTreeNode 11 72 6 [4,0,1,5,0,2,0,0,3,0] [] [] t4860 = true := by
  decide +kernel
def t4859 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t4859_ok : checkTreeNode 11 72 6 [4,5,1,0,0,2,0,0,3,0] [] [] t4859 = true := by
  decide +kernel
def t4858 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t4858_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,0,3,0] [5] [] t4858 = true := by
  decide +kernel
def t1271 : CertTree := (.branch false t4929 [(0,t4930),(1,t4931),(3,t4932),(5,t4933),(7,t4934),(8,t4935)])
theorem t1271_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,2,0,0,4] [] [] t1271 = true := by
  dsimp only [t1271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4929_ok,t4930_ok,t4931_ok,t4932_ok,t4933_ok,t4934_ok,t4935_ok]
  decide +kernel
def t1270 : CertTree := (.dual 9998 [(588,p 0x54a524a94839524c51e39062cb),(588,p 0x54a524a94838f1cc5162906247),(1177,p 0x52941c3),(3529,p 0x14a503)] [])
theorem t1270_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,2,0,4,0] [] [] t1270 = true := by
  decide +kernel
def t1269 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e31062cb),(2,p 0x55529281493911cc51a2906249),(2,p 0xaaa52503c631429081c7),(1,p 0xa9494863182108145),(9,p 0x14a503)] [])
theorem t1269_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,2,4,0,0] [] [] t1269 = true := by
  decide +kernel
def t1268 : CertTree := (.dual 30 [(1,p 0x55554a41c520c21051e31062cb),(2,p 0x2aaaa520e21061a2906249),(2,p 0x1554a42029081c7),(1,p 0x54a4a42108145),(9,p 0x14a503)] [])
theorem t1268_ok : checkTreeNode 11 72 5 [0,0,1,0,3,4,2,0,0,0] [] [] t1268 = true := by
  decide +kernel
def t1267 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628731031862cb),(2,p 0x2aaaa520e4473143188249),(2,p 0x55529081e318a1c7),(1,p 0x54a4a4318c145),(9,p 0x14a503)] [])
theorem t1267_ok : checkTreeNode 11 72 5 [0,0,1,4,3,0,2,0,0,0] [] [] t1267 = true := by
  decide +kernel
def t1266 : CertTree := (.dual 10001 [(667,p 0x55554a41c890628d14830a410b),(666,p 0x55554941c78e628b14830a4107),(1334,p 0x1554842068c6287),(666,p 0x14a503)] [])
theorem t1266_ok : checkTreeNode 11 72 5 [0,4,1,0,3,0,2,0,0,0] [] [] t1266 = true := by
  decide +kernel
def t1265 : CertTree := (.branch false t4922 [(1,t4923),(3,t4924),(5,t4925),(7,t4926),(8,t4927),(9,t4928)])
theorem t1265_ok : checkTreeNode 11 72 5 [4,0,1,0,3,0,2,0,0,0] [] [] t1265 = true := by
  dsimp only [t1265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4922_ok,t4923_ok,t4924_ok,t4925_ok,t4926_ok,t4927_ok,t4928_ok]
  decide +kernel
def t1264 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e31062cb),(2,p 0xaaaa9483911cc51a2906249),(2,p 0xaaa52103c631429081c7),(1,p 0xa9494863182108145),(9,p 0x14a503)] [])
theorem t1264_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,2,0,0,0] [4] [] t1264 = true := by
  decide +kernel
def t1247 : CertTree := (.branch false t4865 [(0,t4866),(1,t4867),(3,t4868),(4,t4869),(6,t4870),(7,t4871)])
theorem t1247_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,0,3,4] [] [] t1247 = true := by
  dsimp only [t1247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4865_ok,t4866_ok,t4867_ok,t4868_ok,t4869_ok,t4870_ok,t4871_ok]
  decide +kernel
def t1246 : CertTree := (.dual 10001 [(667,p 0x54a524529054a39899a3106249),(222,p 0x54a52452904c939869a3106249),(111,p 0x54a524529044839869a3106249),(222,p 0x54a524529044839869221061c7),(778,p 0xa94a48a52069221061c7),(2667,p 0x14a503)] [])
theorem t1246_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,4,3,0] [] [] t1246 = true := by
  decide +kernel
def t1245 : CertTree := (.dual 10005 [(556,p 0x54a524a94838a41889e3906349),(1111,p 0x54a52499083884187922106247),(4444,p 0x14a503)] [])
theorem t1245_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,4,0,3,0] [] [] t1245 = true := by
  decide +kernel
def t1244 : CertTree := (.dual 10000 [(714,p 0x54a524aaa51cc28e51e390634d),(715,p 0x54a5244a101c7),(3571,p 0x14a503)] [])
theorem t1244_ok : checkTreeNode 11 72 5 [0,0,1,0,4,2,0,0,3,0] [] [] t1244 = true := by
  decide +kernel
def t1243 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729031462cb),(2,p 0x54a524aaa41cc3c62902946249),(2,p 0x2a529254f1ce61a29481c7),(1,p 0xa94a48739c294a145),(9,p 0x14a503)] [])
theorem t1243_ok : checkTreeNode 11 72 5 [0,0,1,4,0,2,0,0,3,0] [] [] t1243 = true := by
  decide +kernel
def t1242 : CertTree := (.dual 16 [(1,p 0x54a524aa649cc3cd18830c4109),(1,p 0x54a524aa241cc3c91083084107),(1,p 0x54a524a9e39cc3491083084107),(1,p 0x2a529244f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t1242_ok : checkTreeNode 11 72 5 [0,4,1,0,0,2,0,0,3,0] [] [] t1242 = true := by
  decide +kernel
def t1241 : CertTree := (.branch false t4858 [(1,t4859),(3,t4860),(4,t4861),(6,t4862),(7,t4863),(9,t4864)])
theorem t1241_ok : checkTreeNode 11 72 5 [4,0,1,0,0,2,0,0,3,0] [] [] t1241 = true := by
  dsimp only [t1241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4858_ok,t4859_ok,t4860_ok,t4861_ok,t4862_ok,t4863_ok,t4864_ok]
  decide +kernel
def t1240 : CertTree := (.dual 30 [(1,p 0xa94a49554a39889e31062cb),(2,p 0xa94a49554839879a2906249),(2,p 0x2a529254f1ce61a29081c7),(1,p 0x2a52921ce7162108145),(9,p 0x14a503)] [])
theorem t1240_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,0,3,0] [4] [] t1240 = true := by
  decide +kernel
def t227 : CertTree := (.dual 10003 [(196,p 0xaaa525029272a99a2906249),(1177,p 0xaaa525029272279a2906249),(196,p 0xaaa525029272279221061c7),(3529,p 0x14a503)] [])
theorem t227_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,2,3,0,0] [] [] t227 = true := by
  decide +kernel
def t226 : CertTree := (.dual 10005 [(556,p 0xaaaa94838a41889e3906349),(1111,p 0xaaa99083884187922106247),(4444,p 0x14a503)] [])
theorem t226_ok : checkTreeNode 11 72 4 [0,0,1,0,0,3,2,0,0,0] [] [] t226 = true := by
  decide +kernel
def t225 : CertTree := (.branch false t1264 [(0,t1265),(1,t1266),(3,t1267),(5,t1268),(7,t1269),(8,t1270),(9,t1271)])
theorem t225_ok : checkTreeNode 11 72 4 [0,0,1,0,3,0,2,0,0,0] [] [] t225 = true := by
  dsimp only [t225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1264_ok,t1265_ok,t1266_ok,t1267_ok,t1268_ok,t1269_ok,t1270_ok,t1271_ok]
  decide +kernel
def t224 : CertTree := (.dual 10003 [(53,p 0xaaaa9483933c7290394634d),(263,p 0xaaaa9483913c62903146249),(947,p 0xaaaa9483913c62902946249),(53,p 0xaaaa9283913c62902946249),(263,p 0x2aa94840f3462902946249),(158,p 0x1529291a294a145),(316,p 0x1525290c6303),(2947,p 0x14a503)] [])
theorem t224_ok : checkTreeNode 11 72 4 [0,0,1,3,0,0,2,0,0,0] [] [] t224 = true := by
  decide +kernel
def t223 : CertTree := (.dual 16 [(2,p 0xaaaa9483913cb14830a4107),(1,p 0xaaa890838f3c91083084107),(1,p 0x1529291e5884207),(4,p 0x14a503)] [])
theorem t223_ok : checkTreeNode 11 72 4 [0,3,1,0,0,0,2,0,0,0] [] [] t223 = true := by
  decide +kernel
def t221 : CertTree := (.dual 30 [(1,p 0x1555529072a89e31062cb),(2,p 0x1555529072279a2906249),(2,p 0x1554a42079a29081c7),(1,p 0x54a4a46962108145),(9,p 0x14a503)] [])
theorem t221_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,2,0,0,0] [3] [] t221 = true := by
  decide +kernel
def t219 : CertTree := (.branch false t1240 [(0,t1241),(1,t1242),(3,t1243),(4,t1244),(6,t1245),(7,t1246),(9,t1247)])
theorem t219_ok : checkTreeNode 11 72 4 [0,0,1,0,0,2,0,0,3,0] [] [] t219 = true := by
  dsimp only [t219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1240_ok,t1241_ok,t1242_ok,t1243_ok,t1244_ok,t1245_ok,t1246_ok,t1247_ok]
  decide +kernel
end Pure11L72
