import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t217831 : CertTree := (.conflictDup 0 4 6 10)
theorem t217831_ok : checkTreeNode 11 72 14 [5,9,1,11,0,2,6,13,4,3] [] [] t217831 = true := by
  decide +kernel
def t217830 : CertTree := (.conflictDup 1 4 4 7)
theorem t217830_ok : checkTreeNode 11 72 14 [5,9,1,11,13,2,6,0,4,3] [] [] t217830 = true := by
  decide +kernel
def t217829 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217829_ok : checkTreeNode 11 72 14 [5,9,1,11,0,2,6,0,4,3] [13] [] t217829 = true := by
  decide +kernel
def t203451 : CertTree := (.conflictDup 4 7 7 10)
theorem t203451_ok : checkTreeNode 11 72 13 [5,9,1,0,11,2,6,12,4,3] [] [] t203451 = true := by
  decide +kernel
def t203450 : CertTree := (.conflictDup 2 4 4 6)
theorem t203450_ok : checkTreeNode 11 72 13 [5,9,1,12,11,2,6,0,4,3] [] [] t203450 = true := by
  decide +kernel
def t203449 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203449_ok : checkTreeNode 11 72 13 [5,9,1,0,11,2,6,0,4,3] [12] [] t203449 = true := by
  decide +kernel
def t203448 : CertTree := (.branch false t217829 [(4,t217830),(7,t217831)])
theorem t203448_ok : checkTreeNode 11 72 13 [5,9,1,11,0,2,6,0,4,3] [] [] t203448 = true := by
  dsimp only [t203448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217829_ok,t217830_ok,t217831_ok]
  decide +kernel
def t203447 : CertTree := (.conflictDup 4 7 7 10)
theorem t203447_ok : checkTreeNode 11 72 13 [5,9,1,0,6,2,11,12,4,3] [] [] t203447 = true := by
  decide +kernel
def t203446 : CertTree := (.conflictDup 2 4 5 7)
theorem t203446_ok : checkTreeNode 11 72 13 [5,9,1,12,6,2,11,0,4,3] [] [] t203446 = true := by
  decide +kernel
def t203445 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203445_ok : checkTreeNode 11 72 13 [5,9,1,0,6,2,11,0,4,3] [12] [] t203445 = true := by
  decide +kernel
def t177404 : CertTree := (.conflictDup 6 8 8 10)
theorem t177404_ok : checkTreeNode 11 72 12 [3,6,1,0,4,0,2,11,8,5] [] [] t177404 = true := by
  decide +kernel
def t177403 : CertTree := (.conflictDup 5 7 8 10)
theorem t177403_ok : checkTreeNode 11 72 12 [3,6,1,0,4,11,2,0,8,5] [] [] t177403 = true := by
  decide +kernel
def t177402 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t177402_ok : checkTreeNode 11 72 12 [3,6,1,11,4,0,2,0,8,5] [] [] t177402 = true := by
  decide +kernel
def t177401 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t177401_ok : checkTreeNode 11 72 12 [3,6,1,0,4,0,2,0,8,5] [11] [] t177401 = true := by
  decide +kernel
def t177400 : CertTree := (.conflictDup 0 3 7 9)
theorem t177400_ok : checkTreeNode 11 72 12 [5,9,1,0,0,2,6,11,4,3] [] [] t177400 = true := by
  decide +kernel
def t177399 : CertTree := (.branch false t203449 [(3,t203450),(7,t203451)])
theorem t177399_ok : checkTreeNode 11 72 12 [5,9,1,0,11,2,6,0,4,3] [] [] t177399 = true := by
  dsimp only [t177399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203449_ok,t203450_ok,t203451_ok]
  decide +kernel
def t177398 : CertTree := (.advance 2 4 t203448)
theorem t177398_ok : checkTreeNode 11 72 12 [5,9,1,11,0,2,6,0,4,3] [] [] t177398 = true := by
  dsimp only [t177398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203448_ok]
  decide +kernel
def t177397 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177397_ok : checkTreeNode 11 72 12 [5,9,1,0,0,2,6,0,4,3] [11] [] t177397 = true := by
  decide +kernel
def t177396 : CertTree := (.conflictDup 0 3 7 9)
theorem t177396_ok : checkTreeNode 11 72 12 [5,9,1,0,6,2,0,11,4,3] [] [] t177396 = true := by
  decide +kernel
def t177395 : CertTree := (.branch false t203445 [(3,t203446),(7,t203447)])
theorem t177395_ok : checkTreeNode 11 72 12 [5,9,1,0,6,2,11,0,4,3] [] [] t177395 = true := by
  dsimp only [t177395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203445_ok,t203446_ok,t203447_ok]
  decide +kernel
def t177394 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t177394_ok : checkTreeNode 11 72 12 [5,9,1,11,6,2,0,0,4,3] [] [] t177394 = true := by
  decide +kernel
def t177393 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177393_ok : checkTreeNode 11 72 12 [5,9,1,0,6,2,0,0,4,3] [11] [] t177393 = true := by
  decide +kernel
def t177392 : CertTree := (.dual 10003 [(196,p 0x2668a41842082102),(1177,p 0x1e68a41842082102),(196,p 0x7922106)] [])
theorem t177392_ok : checkTreeNode 11 72 12 [5,8,1,0,0,2,4,11,7,3] [] [] t177392 = true := by
  decide +kernel
def t177391 : CertTree := (.conflictDup 0 2 4 6)
theorem t177391_ok : checkTreeNode 11 72 12 [5,8,1,0,11,2,4,0,7,3] [] [] t177391 = true := by
  decide +kernel
def t177390 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t177390_ok : checkTreeNode 11 72 12 [5,8,1,11,0,2,4,0,7,3] [] [] t177390 = true := by
  decide +kernel
def t177389 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177389_ok : checkTreeNode 11 72 12 [5,8,1,0,0,2,4,0,7,3] [11] [] t177389 = true := by
  decide +kernel
def t143089 : CertTree := (.branch false t177401 [(3,t177402),(5,t177403),(7,t177404)])
theorem t143089_ok : checkTreeNode 11 72 11 [3,6,1,0,4,0,2,0,8,5] [] [] t143089 = true := by
  dsimp only [t143089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177401_ok,t177402_ok,t177403_ok,t177404_ok]
  decide +kernel
def t143088 : CertTree := (.branch false t177397 [(3,t177398),(4,t177399),(7,t177400)])
theorem t143088_ok : checkTreeNode 11 72 11 [5,9,1,0,0,2,6,0,4,3] [] [] t143088 = true := by
  dsimp only [t143088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177397_ok,t177398_ok,t177399_ok,t177400_ok]
  decide +kernel
def t143087 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t143087_ok : checkTreeNode 11 72 11 [5,0,1,0,6,2,10,9,4,3] [] [] t143087 = true := by
  decide +kernel
def t143086 : CertTree := (.conflictDup 3 5 7 10)
theorem t143086_ok : checkTreeNode 11 72 11 [5,0,1,10,6,2,0,9,4,3] [] [] t143086 = true := by
  decide +kernel
def t143085 : CertTree := (.conflictDup 0 3 7 10)
theorem t143085_ok : checkTreeNode 11 72 11 [5,10,1,0,6,2,0,9,4,3] [] [] t143085 = true := by
  decide +kernel
def t143084 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143084_ok : checkTreeNode 11 72 11 [5,0,1,0,6,2,0,9,4,3] [10] [] t143084 = true := by
  decide +kernel
def t143083 : CertTree := (.branch false t177393 [(3,t177394),(6,t177395),(7,t177396)])
theorem t143083_ok : checkTreeNode 11 72 11 [5,9,1,0,6,2,0,0,4,3] [] [] t143083 = true := by
  dsimp only [t143083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177393_ok,t177394_ok,t177395_ok,t177396_ok]
  decide +kernel
def t143082 : CertTree := (.branch false t177389 [(3,t177390),(4,t177391),(7,t177392)])
theorem t143082_ok : checkTreeNode 11 72 11 [5,8,1,0,0,2,4,0,7,3] [] [] t143082 = true := by
  dsimp only [t143082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177389_ok,t177390_ok,t177391_ok,t177392_ok]
  decide +kernel
def t103667 : CertTree := (.advance 0 3 t143089)
theorem t103667_ok : checkTreeNode 11 72 10 [3,6,1,0,4,0,2,0,8,5] [] [] t103667 = true := by
  dsimp only [t103667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143089_ok]
  decide +kernel
def t103666 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t103666_ok : checkTreeNode 11 72 10 [5,0,1,0,0,2,6,9,4,3] [] [] t103666 = true := by
  decide +kernel
def t103665 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t103665_ok : checkTreeNode 11 72 10 [5,0,1,0,9,2,6,0,4,3] [] [] t103665 = true := by
  decide +kernel
def t103664 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0x1884)] [])
theorem t103664_ok : checkTreeNode 11 72 10 [5,0,1,9,0,2,6,0,4,3] [] [] t103664 = true := by
  decide +kernel
def t103663 : CertTree := (.advance 1 3 t143088)
theorem t103663_ok : checkTreeNode 11 72 10 [5,9,1,0,0,2,6,0,4,3] [] [] t103663 = true := by
  dsimp only [t103663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143088_ok]
  decide +kernel
def t103662 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t103662_ok : checkTreeNode 11 72 10 [5,0,1,0,0,2,6,0,4,3] [9] [] t103662 = true := by
  decide +kernel
def t103661 : CertTree := (.branch false t143084 [(1,t143085),(3,t143086),(6,t143087)])
theorem t103661_ok : checkTreeNode 11 72 10 [5,0,1,0,6,2,0,9,4,3] [] [] t103661 = true := by
  dsimp only [t103661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143084_ok,t143085_ok,t143086_ok,t143087_ok]
  decide +kernel
def t103660 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t103660_ok : checkTreeNode 11 72 10 [5,0,1,0,6,2,9,0,4,3] [] [] t103660 = true := by
  decide +kernel
def t103659 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t103659_ok : checkTreeNode 11 72 10 [5,0,1,9,6,2,0,0,4,3] [] [] t103659 = true := by
  decide +kernel
def t103658 : CertTree := (.advance 1 3 t143083)
theorem t103658_ok : checkTreeNode 11 72 10 [5,9,1,0,6,2,0,0,4,3] [] [] t103658 = true := by
  dsimp only [t103658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143083_ok]
  decide +kernel
def t103657 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103657_ok : checkTreeNode 11 72 10 [5,0,1,0,6,2,0,0,4,3] [9] [] t103657 = true := by
  decide +kernel
def t103656 : CertTree := (.conflictDup 5 7 7 9)
theorem t103656_ok : checkTreeNode 11 72 10 [5,0,1,0,6,2,9,4,7,3] [] [] t103656 = true := by
  decide +kernel
def t103655 : CertTree := (.conflictDup 2 4 8 10)
theorem t103655_ok : checkTreeNode 11 72 10 [5,0,1,9,6,2,0,4,7,3] [] [] t103655 = true := by
  decide +kernel
def t103654 : CertTree := (.conflictDup 1 3 8 10)
theorem t103654_ok : checkTreeNode 11 72 10 [5,9,1,0,6,2,0,4,7,3] [] [] t103654 = true := by
  decide +kernel
def t103653 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103653_ok : checkTreeNode 11 72 10 [5,0,1,0,6,2,0,4,7,3] [9] [] t103653 = true := by
  decide +kernel
def t103652 : CertTree := (.conflictDup 0 3 8 10)
theorem t103652_ok : checkTreeNode 11 72 10 [5,6,1,0,8,2,0,4,9,3] [] [] t103652 = true := by
  decide +kernel
def t103651 : CertTree := (.conflictDup 0 2 5 7)
theorem t103651_ok : checkTreeNode 11 72 10 [5,6,1,0,8,2,9,4,0,3] [] [] t103651 = true := by
  decide +kernel
def t103650 : CertTree := (.conflictDup 2 4 4 6)
theorem t103650_ok : checkTreeNode 11 72 10 [5,6,1,9,8,2,0,4,0,3] [] [] t103650 = true := by
  decide +kernel
def t103649 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t103649_ok : checkTreeNode 11 72 10 [5,6,1,0,8,2,0,4,0,3] [9] [] t103649 = true := by
  decide +kernel
def t103648 : CertTree := (.advance 8 10 t143082)
theorem t103648_ok : checkTreeNode 11 72 10 [5,8,1,0,0,2,4,0,7,3] [] [] t103648 = true := by
  dsimp only [t103648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143082_ok]
  decide +kernel
def t64577 : CertTree := (.advance 0 2 t103667)
theorem t64577_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,2,0,8,5] [] [] t64577 = true := by
  dsimp only [t64577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103667_ok]
  decide +kernel
def t64576 : CertTree := (.conflictDup 0 3 6 8)
theorem t64576_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,2,8,0,5] [] [] t64576 = true := by
  decide +kernel
def t64575 : CertTree := (.conflictDup 0 3 5 7)
theorem t64575_ok : checkTreeNode 11 72 9 [3,6,1,0,4,8,2,0,0,5] [] [] t64575 = true := by
  decide +kernel
def t64574 : CertTree := (.conflictDup 0 2 2 4)
theorem t64574_ok : checkTreeNode 11 72 9 [3,6,1,8,4,0,2,0,0,5] [] [] t64574 = true := by
  decide +kernel
def t64573 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64573_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,2,0,0,5] [8] [] t64573 = true := by
  decide +kernel
def t64572 : CertTree := (.conflictDup 5 7 7 9)
theorem t64572_ok : checkTreeNode 11 72 9 [5,0,1,0,0,2,8,6,4,3] [] [] t64572 = true := by
  decide +kernel
def t64571 : CertTree := (.conflictDup 4 6 7 9)
theorem t64571_ok : checkTreeNode 11 72 9 [5,0,1,0,8,2,0,6,4,3] [] [] t64571 = true := by
  decide +kernel
def t64570 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t64570_ok : checkTreeNode 11 72 9 [5,0,1,8,0,2,0,6,4,3] [] [] t64570 = true := by
  decide +kernel
def t64569 : CertTree := (.conflictDup 0 2 7 10)
theorem t64569_ok : checkTreeNode 11 72 9 [5,8,1,0,0,2,0,6,4,3] [] [] t64569 = true := by
  decide +kernel
def t64568 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64568_ok : checkTreeNode 11 72 9 [5,0,1,0,0,2,0,6,4,3] [8] [] t64568 = true := by
  decide +kernel
def t64567 : CertTree := (.branch false t103662 [(1,t103663),(3,t103664),(4,t103665),(7,t103666)])
theorem t64567_ok : checkTreeNode 11 72 9 [5,0,1,0,0,2,6,0,4,3] [] [] t64567 = true := by
  dsimp only [t64567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103662_ok,t103663_ok,t103664_ok,t103665_ok,t103666_ok]
  decide +kernel
def t64566 : CertTree := (.branch false t103657 [(1,t103658),(3,t103659),(6,t103660),(7,t103661)])
theorem t64566_ok : checkTreeNode 11 72 9 [5,0,1,0,6,2,0,0,4,3] [] [] t64566 = true := by
  dsimp only [t64566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103657_ok,t103658_ok,t103659_ok,t103660_ok,t103661_ok]
  decide +kernel
def t64565 : CertTree := (.branch false t103653 [(1,t103654),(3,t103655),(6,t103656)])
theorem t64565_ok : checkTreeNode 11 72 9 [5,0,1,0,6,2,0,4,7,3] [] [] t64565 = true := by
  dsimp only [t64565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103653_ok,t103654_ok,t103655_ok,t103656_ok]
  decide +kernel
def t64564 : CertTree := (.conflictDup 0 2 8 10)
theorem t64564_ok : checkTreeNode 11 72 9 [5,6,1,0,0,2,0,4,8,3] [] [] t64564 = true := by
  decide +kernel
def t64563 : CertTree := (.conflictDup 0 3 6 8)
theorem t64563_ok : checkTreeNode 11 72 9 [5,6,1,0,0,2,8,4,0,3] [] [] t64563 = true := by
  decide +kernel
def t64562 : CertTree := (.branch false t103649 [(3,t103650),(6,t103651),(8,t103652)])
theorem t64562_ok : checkTreeNode 11 72 9 [5,6,1,0,8,2,0,4,0,3] [] [] t64562 = true := by
  dsimp only [t64562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103649_ok,t103650_ok,t103651_ok,t103652_ok]
  decide +kernel
def t64561 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t64561_ok : checkTreeNode 11 72 9 [5,6,1,8,0,2,0,4,0,3] [] [] t64561 = true := by
  decide +kernel
def t64560 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64560_ok : checkTreeNode 11 72 9 [5,6,1,0,0,2,0,4,0,3] [8] [] t64560 = true := by
  decide +kernel
def t64559 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64559_ok : checkTreeNode 11 72 9 [5,0,1,0,0,2,4,8,7,3] [] [] t64559 = true := by
  decide +kernel
def t64558 : CertTree := (.conflictDup 4 6 8 10)
theorem t64558_ok : checkTreeNode 11 72 9 [5,0,1,0,8,2,4,0,7,3] [] [] t64558 = true := by
  decide +kernel
def t64557 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t64557_ok : checkTreeNode 11 72 9 [5,0,1,8,0,2,4,0,7,3] [] [] t64557 = true := by
  decide +kernel
def t64556 : CertTree := (.advance 1 3 t103648)
theorem t64556_ok : checkTreeNode 11 72 9 [5,8,1,0,0,2,4,0,7,3] [] [] t64556 = true := by
  dsimp only [t64556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103648_ok]
  decide +kernel
def t64555 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64555_ok : checkTreeNode 11 72 9 [5,0,1,0,0,2,4,0,7,3] [8] [] t64555 = true := by
  decide +kernel
def t64554 : CertTree := (.conflictDup 0 3 8 10)
theorem t64554_ok : checkTreeNode 11 72 9 [6,4,1,0,0,2,0,7,8,3] [] [] t64554 = true := by
  decide +kernel
def t64553 : CertTree := (.conflictDup 0 2 5 7)
theorem t64553_ok : checkTreeNode 11 72 9 [6,4,1,0,0,2,8,7,0,3] [] [] t64553 = true := by
  decide +kernel
def t64552 : CertTree := (.conflictDup 0 2 4 6)
theorem t64552_ok : checkTreeNode 11 72 9 [6,4,1,0,8,2,0,7,0,3] [] [] t64552 = true := by
  decide +kernel
def t64551 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t64551_ok : checkTreeNode 11 72 9 [6,4,1,8,0,2,0,7,0,3] [] [] t64551 = true := by
  decide +kernel
def t64550 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64550_ok : checkTreeNode 11 72 9 [6,4,1,0,0,2,0,7,0,3] [8] [] t64550 = true := by
  decide +kernel
def t33620 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33620_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,2,7,6,5] [] [] t33620 = true := by
  decide +kernel
def t33619 : CertTree := (.conflictDup 4 6 8 10)
theorem t33619_ok : checkTreeNode 11 72 8 [3,0,1,0,4,7,2,0,6,5] [] [] t33619 = true := by
  decide +kernel
def t33618 : CertTree := (.conflictDup 3 5 8 10)
theorem t33618_ok : checkTreeNode 11 72 8 [3,0,1,7,4,0,2,0,6,5] [] [] t33618 = true := by
  decide +kernel
def t33617 : CertTree := (.conflictDup 0 3 8 10)
theorem t33617_ok : checkTreeNode 11 72 8 [3,7,1,0,4,0,2,0,6,5] [] [] t33617 = true := by
  decide +kernel
def t33616 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33616_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,2,0,6,5] [7] [] t33616 = true := by
  decide +kernel
def t33615 : CertTree := (.branch false t64573 [(3,t64574),(5,t64575),(7,t64576),(8,t64577)])
theorem t33615_ok : checkTreeNode 11 72 8 [3,6,1,0,4,0,2,0,0,5] [] [] t33615 = true := by
  dsimp only [t33615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64573_ok,t64574_ok,t64575_ok,t64576_ok,t64577_ok]
  decide +kernel
def t33614 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33614_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,2,7,5,6] [] [] t33614 = true := by
  decide +kernel
def t33613 : CertTree := (.conflictDup 4 6 8 10)
theorem t33613_ok : checkTreeNode 11 72 8 [3,0,1,0,4,7,2,0,5,6] [] [] t33613 = true := by
  decide +kernel
def t33612 : CertTree := (.conflictDup 3 5 8 10)
theorem t33612_ok : checkTreeNode 11 72 8 [3,0,1,7,4,0,2,0,5,6] [] [] t33612 = true := by
  decide +kernel
def t33611 : CertTree := (.conflictDup 0 3 8 10)
theorem t33611_ok : checkTreeNode 11 72 8 [3,7,1,0,4,0,2,0,5,6] [] [] t33611 = true := by
  decide +kernel
def t33610 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33610_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,2,0,5,6] [7] [] t33610 = true := by
  decide +kernel
def t33609 : CertTree := (.branch false t64568 [(1,t64569),(3,t64570),(4,t64571),(6,t64572)])
theorem t33609_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,0,6,4,3] [] [] t33609 = true := by
  dsimp only [t33609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64568_ok,t64569_ok,t64570_ok,t64571_ok,t64572_ok]
  decide +kernel
def t33608 : CertTree := (.advance 5 7 t64567)
theorem t33608_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,6,0,4,3] [] [] t33608 = true := by
  dsimp only [t33608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64567_ok]
  decide +kernel
def t33607 : CertTree := (.advance 4 6 t64566)
theorem t33607_ok : checkTreeNode 11 72 8 [5,0,1,0,6,2,0,0,4,3] [] [] t33607 = true := by
  dsimp only [t33607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64566_ok]
  decide +kernel
def t33606 : CertTree := (.conflictDup 5 7 8 10)
theorem t33606_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,7,4,6,3] [] [] t33606 = true := by
  decide +kernel
def t33605 : CertTree := (.conflictDup 4 6 8 10)
theorem t33605_ok : checkTreeNode 11 72 8 [5,0,1,0,7,2,0,4,6,3] [] [] t33605 = true := by
  decide +kernel
def t33604 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33604_ok : checkTreeNode 11 72 8 [5,0,1,7,0,2,0,4,6,3] [] [] t33604 = true := by
  decide +kernel
def t33603 : CertTree := (.conflictDup 0 3 7 10)
theorem t33603_ok : checkTreeNode 11 72 8 [5,7,1,0,0,2,0,4,6,3] [] [] t33603 = true := by
  decide +kernel
def t33602 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33602_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,0,4,6,3] [7] [] t33602 = true := by
  decide +kernel
def t33601 : CertTree := (.advance 4 6 t64565)
theorem t33601_ok : checkTreeNode 11 72 8 [5,0,1,0,6,2,0,4,7,3] [] [] t33601 = true := by
  dsimp only [t33601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64565_ok]
  decide +kernel
def t33600 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33600_ok : checkTreeNode 11 72 8 [5,0,1,0,6,2,7,4,0,3] [] [] t33600 = true := by
  decide +kernel
def t33599 : CertTree := (.conflictDup 2 4 4 6)
theorem t33599_ok : checkTreeNode 11 72 8 [5,0,1,7,6,2,0,4,0,3] [] [] t33599 = true := by
  decide +kernel
def t33598 : CertTree := (.conflictDup 1 3 4 6)
theorem t33598_ok : checkTreeNode 11 72 8 [5,7,1,0,6,2,0,4,0,3] [] [] t33598 = true := by
  decide +kernel
def t33597 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33597_ok : checkTreeNode 11 72 8 [5,0,1,0,6,2,0,4,0,3] [7] [] t33597 = true := by
  decide +kernel
def t33596 : CertTree := (.branch false t64560 [(3,t64561),(4,t64562),(6,t64563),(8,t64564)])
theorem t33596_ok : checkTreeNode 11 72 8 [5,6,1,0,0,2,0,4,0,3] [] [] t33596 = true := by
  dsimp only [t33596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64560_ok,t64561_ok,t64562_ok,t64563_ok,t64564_ok]
  decide +kernel
def t33595 : CertTree := (.branch false t64555 [(1,t64556),(3,t64557),(4,t64558),(7,t64559)])
theorem t33595_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,4,0,7,3] [] [] t33595 = true := by
  dsimp only [t33595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64555_ok,t64556_ok,t64557_ok,t64558_ok,t64559_ok]
  decide +kernel
def t33594 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c44f1c831a2082),(1111,p 0x2a4a503c91083121882)] [])
theorem t33594_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,4,7,0,3] [] [] t33594 = true := by
  decide +kernel
def t33593 : CertTree := (.dual 10005 [(556,p 0xaaa520e290610828f1c831a2082),(1111,p 0x55321071083091083121882)] [])
theorem t33593_ok : checkTreeNode 11 72 8 [5,0,1,0,7,2,4,0,0,3] [] [] t33593 = true := by
  decide +kernel
def t33592 : CertTree := (.dual 10001 [(159,p 0xaaa520e29061e39481ca31e3882),(952,p 0xaaa520e29061e394818a3122082),(1111,p 0x25290a1082)] [])
theorem t33592_ok : checkTreeNode 11 72 8 [5,0,1,7,0,2,4,0,0,3] [] [] t33592 = true := by
  decide +kernel
def t33591 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t33591_ok : checkTreeNode 11 72 8 [5,7,1,0,0,2,4,0,0,3] [] [] t33591 = true := by
  decide +kernel
def t33590 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t33590_ok : checkTreeNode 11 72 8 [5,0,1,0,0,2,4,0,0,3] [7] [] t33590 = true := by
  decide +kernel
def t33589 : CertTree := (.conflictDup 0 2 8 10)
theorem t33589_ok : checkTreeNode 11 72 8 [6,4,1,0,0,2,0,0,7,3] [] [] t33589 = true := by
  decide +kernel
def t33588 : CertTree := (.branch false t64550 [(3,t64551),(4,t64552),(6,t64553),(8,t64554)])
theorem t33588_ok : checkTreeNode 11 72 8 [6,4,1,0,0,2,0,7,0,3] [] [] t33588 = true := by
  dsimp only [t33588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64550_ok,t64551_ok,t64552_ok,t64553_ok,t64554_ok]
  decide +kernel
def t33587 : CertTree := (.dual 10002 [(182,p 0xaaa520e29062278e41862082902),(909,p 0x553210710830d24420c2104),(1636,p 0x2a890838d24420c2104),(1273,p 0x548420314a)] [])
theorem t33587_ok : checkTreeNode 11 72 8 [6,4,1,0,0,2,7,0,0,3] [] [] t33587 = true := by
  decide +kernel
def t33586 : CertTree := (.dual 10004 [(556,p 0xaaa890730739468c41862082902),(3333,p 0x5513c73982108),(555,p 0x1544739c2108),(3334,p 0x4210)] [])
theorem t33586_ok : checkTreeNode 11 72 8 [6,4,1,0,7,2,0,0,0,3] [] [] t33586 = true := by
  decide +kernel
def t33585 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t33585_ok : checkTreeNode 11 72 8 [6,4,1,7,0,2,0,0,0,3] [] [] t33585 = true := by
  decide +kernel
def t33584 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t33584_ok : checkTreeNode 11 72 8 [6,4,1,0,0,2,0,0,0,3] [7] [] t33584 = true := by
  decide +kernel
def t14703 : CertTree := (.branch false t33616 [(1,t33617),(3,t33618),(5,t33619),(7,t33620)])
theorem t14703_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,2,0,6,5] [] [] t14703 = true := by
  dsimp only [t14703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33616_ok,t33617_ok,t33618_ok,t33619_ok,t33620_ok]
  decide +kernel
def t14702 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14702_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,2,6,0,5] [] [] t14702 = true := by
  decide +kernel
def t14701 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14701_ok : checkTreeNode 11 72 7 [3,0,1,0,4,6,2,0,0,5] [] [] t14701 = true := by
  decide +kernel
def t14700 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14700_ok : checkTreeNode 11 72 7 [3,0,1,6,4,0,2,0,0,5] [] [] t14700 = true := by
  decide +kernel
def t14699 : CertTree := (.advance 1 3 t33615)
theorem t14699_ok : checkTreeNode 11 72 7 [3,6,1,0,4,0,2,0,0,5] [] [] t14699 = true := by
  dsimp only [t14699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33615_ok]
  decide +kernel
def t14698 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14698_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,2,0,0,5] [6] [] t14698 = true := by
  decide +kernel
def t14697 : CertTree := (.branch false t33610 [(1,t33611),(3,t33612),(5,t33613),(7,t33614)])
theorem t14697_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,2,0,5,6] [] [] t14697 = true := by
  dsimp only [t14697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33610_ok,t33611_ok,t33612_ok,t33613_ok,t33614_ok]
  decide +kernel
def t14696 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14696_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,2,6,5,0] [] [] t14696 = true := by
  decide +kernel
def t14695 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14695_ok : checkTreeNode 11 72 7 [3,0,1,0,4,6,2,0,5,0] [] [] t14695 = true := by
  decide +kernel
def t14694 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t14694_ok : checkTreeNode 11 72 7 [3,0,1,6,4,0,2,0,5,0] [] [] t14694 = true := by
  decide +kernel
def t14693 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931468c41852082902),(6,p 0x5294)] [])
theorem t14693_ok : checkTreeNode 11 72 7 [3,6,1,0,4,0,2,0,5,0] [] [] t14693 = true := by
  decide +kernel
def t14692 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14692_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,2,0,5,0] [6] [] t14692 = true := by
  decide +kernel
def t14691 : CertTree := (.advance 8 10 t33609)
theorem t14691_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,0,6,4,3] [] [] t14691 = true := by
  dsimp only [t14691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33609_ok]
  decide +kernel
def t14690 : CertTree := (.advance 8 10 t33608)
theorem t14690_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,6,0,4,3] [] [] t14690 = true := by
  dsimp only [t14690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33608_ok]
  decide +kernel
def t14689 : CertTree := (.advance 8 10 t33607)
theorem t14689_ok : checkTreeNode 11 72 7 [5,0,1,0,6,2,0,0,4,3] [] [] t14689 = true := by
  dsimp only [t14689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33607_ok]
  decide +kernel
def t14688 : CertTree := (.conflictDup 2 4 8 10)
theorem t14688_ok : checkTreeNode 11 72 7 [5,0,1,6,0,2,0,0,4,3] [] [] t14688 = true := by
  decide +kernel
def t14687 : CertTree := (.conflictDup 1 3 8 10)
theorem t14687_ok : checkTreeNode 11 72 7 [5,6,1,0,0,2,0,0,4,3] [] [] t14687 = true := by
  decide +kernel
def t14686 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14686_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,0,0,4,3] [6] [] t14686 = true := by
  decide +kernel
def t14685 : CertTree := (.branch false t33602 [(1,t33603),(3,t33604),(4,t33605),(6,t33606)])
theorem t14685_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,0,4,6,3] [] [] t14685 = true := by
  dsimp only [t14685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33602_ok,t33603_ok,t33604_ok,t33605_ok,t33606_ok]
  decide +kernel
def t14684 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14684_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,6,4,0,3] [] [] t14684 = true := by
  decide +kernel
def t14683 : CertTree := (.branch false t33597 [(1,t33598),(3,t33599),(6,t33600),(8,t33601)])
theorem t14683_ok : checkTreeNode 11 72 7 [5,0,1,0,6,2,0,4,0,3] [] [] t14683 = true := by
  dsimp only [t14683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33597_ok,t33598_ok,t33599_ok,t33600_ok,t33601_ok]
  decide +kernel
def t14682 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14682_ok : checkTreeNode 11 72 7 [5,0,1,6,0,2,0,4,0,3] [] [] t14682 = true := by
  decide +kernel
def t14681 : CertTree := (.advance 1 3 t33596)
theorem t14681_ok : checkTreeNode 11 72 7 [5,6,1,0,0,2,0,4,0,3] [] [] t14681 = true := by
  dsimp only [t14681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33596_ok]
  decide +kernel
def t14680 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14680_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,0,4,0,3] [6] [] t14680 = true := by
  decide +kernel
def t14679 : CertTree := (.branch false t33590 [(1,t33591),(3,t33592),(4,t33593),(7,t33594),(8,t33595)])
theorem t14679_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,4,0,0,3] [] [] t14679 = true := by
  dsimp only [t14679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33590_ok,t33591_ok,t33592_ok,t33593_ok,t33594_ok,t33595_ok]
  decide +kernel
def t14678 : CertTree := (.dual 25 [(1,p 0xaaa51cc44f18830c4109),(4,p 0xa9e39cc3491083084107),(2,p 0x113c73986884207),(1,p 0x44f1ce60c5287)] [])
theorem t14678_ok : checkTreeNode 11 72 7 [0,4,1,0,0,2,0,0,6,3] [] [] t14678 = true := by
  decide +kernel
def t14677 : CertTree := (.dual 4999 [(403,p 0x1529282a51cc44d18830c4109),(323,p 0x1529281e39cc3491083084107),(161,p 0xa92940f1ce60c5287)] [])
theorem t14677_ok : checkTreeNode 11 72 7 [0,4,1,0,0,2,0,6,0,3] [] [] t14677 = true := by
  decide +kernel
def t14676 : CertTree := (.dual 9999 [(204,p 0x1554a41c520c44f18830c4109),(612,p 0x1554841c420c3c91083084107),(408,p 0x154c841c420c3c91083084107),(613,p 0xaa6420e3c91083084107),(714,p 0x2a42103491083084107),(714,p 0x5484206884207)] [])
theorem t14676_ok : checkTreeNode 11 72 7 [0,4,1,0,0,2,6,0,0,3] [] [] t14676 = true := by
  decide +kernel
def t14675 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t14675_ok : checkTreeNode 11 72 7 [0,4,1,0,6,2,0,0,0,3] [] [] t14675 = true := by
  decide +kernel
def t14674 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t14674_ok : checkTreeNode 11 72 7 [0,4,1,6,0,2,0,0,0,3] [] [] t14674 = true := by
  decide +kernel
def t14673 : CertTree := (.branch false t33584 [(3,t33585),(4,t33586),(6,t33587),(7,t33588),(8,t33589)])
theorem t14673_ok : checkTreeNode 11 72 7 [6,4,1,0,0,2,0,0,0,3] [] [] t14673 = true := by
  dsimp only [t14673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33584_ok,t33585_ok,t33586_ok,t33587_ok,t33588_ok,t33589_ok]
  decide +kernel
def t14672 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f18830a410b),(2,p 0x2aaaa41cc3cd1483084109),(2,p 0x5553c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t14672_ok : checkTreeNode 11 72 7 [0,4,1,0,0,2,0,0,0,3] [6] [] t14672 = true := by
  decide +kernel
def t4907 : CertTree := (.branch false t14698 [(1,t14699),(3,t14700),(5,t14701),(7,t14702),(8,t14703)])
theorem t4907_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,2,0,0,5] [] [] t4907 = true := by
  dsimp only [t4907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14698_ok,t14699_ok,t14700_ok,t14701_ok,t14702_ok,t14703_ok]
  decide +kernel
def t4906 : CertTree := (.branch false t14692 [(1,t14693),(3,t14694),(5,t14695),(7,t14696),(9,t14697)])
theorem t4906_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,2,0,5,0] [] [] t4906 = true := by
  dsimp only [t4906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14692_ok,t14693_ok,t14694_ok,t14695_ok,t14696_ok,t14697_ok]
  decide +kernel
def t4905 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4905_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,2,5,0,0] [] [] t4905 = true := by
  decide +kernel
def t4904 : CertTree := (.dual 10000 [(714,p 0x2aaaa520e290614828f1c831a3082),(715,p 0x55525080e1882),(3571,p 0x5294)] [])
theorem t4904_ok : checkTreeNode 11 72 6 [3,0,1,0,4,5,2,0,0,0] [] [] t4904 = true := by
  decide +kernel
def t4903 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398818c3162882),(2,p 0x15555290722398a18c4122082),(2,p 0x2aa94840f18c50e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t4903_ok : checkTreeNode 11 72 6 [3,0,1,5,4,0,2,0,0,0] [] [] t4903 = true := by
  decide +kernel
def t4902 : CertTree := (.dual 10000 [(769,p 0x2aaaa4a0e44731458a41852082102),(769,p 0x2aaa64a0e3c731458841842082102),(770,p 0xaaa89083873182108),(769,p 0x154c8420398c),(769,p 0x2a4a52),(3077,p 0x5294)] [])
theorem t4902_ok : checkTreeNode 11 72 6 [3,5,1,0,4,0,2,0,0,0] [] [] t4902 = true := by
  decide +kernel
def t4901 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t4901_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,2,0,0,0] [5] [] t4901 = true := by
  decide +kernel
def t4900 : CertTree := (.dual 10000 [(833,p 0x54a39889a3106249),(834,p 0x3c739869221061c7),(833,p 0x69221061c3)] [])
theorem t4900_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,0,5,4,3] [] [] t4900 = true := by
  decide +kernel
def t4899 : CertTree := (.conflictDup 5 7 8 10)
theorem t4899_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,5,0,4,3] [] [] t4899 = true := by
  decide +kernel
def t4898 : CertTree := (.conflictDup 4 6 8 10)
theorem t4898_ok : checkTreeNode 11 72 6 [0,0,1,0,5,2,0,0,4,3] [] [] t4898 = true := by
  decide +kernel
def t4897 : CertTree := (.dual 9999 [(833,p 0xaaa49cc3c629031462c9),(417,p 0xaa641cc3462903146249),(208,p 0xaa239cc3452902946249),(209,p 0x39ce1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t4897_ok : checkTreeNode 11 72 6 [0,0,1,5,0,2,0,0,4,3] [] [] t4897 = true := by
  decide +kernel
def t4896 : CertTree := (.dual 10004 [(455,p 0xaaa51cc3cf18830c4109),(1590,p 0xa9e39cc3491083084107),(76,p 0x89e39cc3491083084107),(1061,p 0x44f1ce60c5287)] [])
theorem t4896_ok : checkTreeNode 11 72 6 [0,5,1,0,0,2,0,0,4,3] [] [] t4896 = true := by
  decide +kernel
def t4895 : CertTree := (.branch false t14686 [(1,t14687),(3,t14688),(4,t14689),(6,t14690),(7,t14691)])
theorem t4895_ok : checkTreeNode 11 72 6 [5,0,1,0,0,2,0,0,4,3] [] [] t4895 = true := by
  dsimp only [t4895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14686_ok,t14687_ok,t14688_ok,t14689_ok,t14690_ok,t14691_ok]
  decide +kernel
def t4894 : CertTree := (.dual 30 [(1,p 0x1554a39889e31062cb),(2,p 0x1554839879a2906249),(2,p 0x54f1ce61a29081c7),(1,p 0x1ce7162108145),(9,p 0x3)] [])
theorem t4894_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,0,0,4,3] [5] [] t4894 = true := by
  decide +kernel
def t4893 : CertTree := (.dual 10000 [(833,p 0x54a39889a3106249),(834,p 0x3c739869221061c7),(833,p 0x69221061c3)] [])
theorem t4893_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,0,4,5,3] [] [] t4893 = true := by
  decide +kernel
def t4892 : CertTree := (.dual 10001 [(263,p 0x15292814938a49889e31062cb),(790,p 0xa94940a49c79a2906249),(789,p 0x1529281a29081c7)] [])
theorem t4892_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,5,4,0,3] [] [] t4892 = true := by
  decide +kernel
def t4891 : CertTree := (.dual 20 [(2,p 0x1529282a51cc20e51a3106349),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t4891_ok : checkTreeNode 11 72 6 [0,0,1,0,5,2,0,4,0,3] [] [] t4891 = true := by
  decide +kernel
def t4890 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t4890_ok : checkTreeNode 11 72 6 [0,0,1,5,0,2,0,4,0,3] [] [] t4890 = true := by
  decide +kernel
def t4889 : CertTree := (.dual 10004 [(758,p 0x1529282a51cc44d18830c4109),(606,p 0x1529282241cc3491083084107),(303,p 0x1529281a4884187),(303,p 0x25290c5283),(3939,p 0x3)] [])
theorem t4889_ok : checkTreeNode 11 72 6 [0,5,1,0,0,2,0,4,0,3] [] [] t4889 = true := by
  decide +kernel
def t4888 : CertTree := (.branch false t14680 [(1,t14681),(3,t14682),(4,t14683),(6,t14684),(8,t14685)])
theorem t4888_ok : checkTreeNode 11 72 6 [5,0,1,0,0,2,0,4,0,3] [] [] t4888 = true := by
  dsimp only [t4888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14680_ok,t14681_ok,t14682_ok,t14683_ok,t14684_ok,t14685_ok]
  decide +kernel
def t4887 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e31062cb),(2,p 0x2a525054839879a2906249),(2,p 0xa94940f1ce61a29081c7),(1,p 0x52521ce7162108145),(9,p 0x3)] [])
theorem t4887_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,0,4,0,3] [5] [] t4887 = true := by
  decide +kernel
def t4886 : CertTree := (.dual 10005 [(556,p 0xa94838a41889e3906349),(1111,p 0x99083884187922106247),(4444,p 0x3)] [])
theorem t4886_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,4,0,5,3] [] [] t4886 = true := by
  decide +kernel
def t4885 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e31062cb),(2,p 0xa94940a49c79a2906249),(2,p 0x1529281a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t4885_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,4,5,0,3] [] [] t4885 = true := by
  decide +kernel
def t4884 : CertTree := (.dual 10006 [(313,p 0x1554a41c520c29051e39062cb),(312,p 0x1554a41c520c21051e31062cb),(313,p 0x1554a41c520c21051e31062c7),(937,p 0x5252143),(5000,p 0x3)] [])
theorem t4884_ok : checkTreeNode 11 72 6 [0,0,1,0,5,2,4,0,0,3] [] [] t4884 = true := by
  decide +kernel
def t4883 : CertTree := (.conflictDup 2 4 5 7)
theorem t4883_ok : checkTreeNode 11 72 6 [0,0,1,5,0,2,4,0,0,3] [] [] t4883 = true := by
  decide +kernel
def t4882 : CertTree := (.conflictDup 1 3 5 7)
theorem t4882_ok : checkTreeNode 11 72 6 [0,5,1,0,0,2,4,0,0,3] [] [] t4882 = true := by
  decide +kernel
def t4881 : CertTree := (.advance 5 7 t14679)
theorem t4881_ok : checkTreeNode 11 72 6 [5,0,1,0,0,2,4,0,0,3] [] [] t4881 = true := by
  dsimp only [t4881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14679_ok]
  decide +kernel
def t4880 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e31062cb),(2,p 0x2aa94838841879a2906249),(2,p 0x1529081a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t4880_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,4,0,0,3] [5] [] t4880 = true := by
  decide +kernel
def t4879 : CertTree := (.branch false t14672 [(0,t14673),(3,t14674),(4,t14675),(6,t14676),(7,t14677),(8,t14678)])
theorem t4879_ok : checkTreeNode 11 72 6 [0,4,1,0,0,2,0,0,0,3] [] [] t4879 = true := by
  dsimp only [t4879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14672_ok,t14673_ok,t14674_ok,t14675_ok,t14676_ok,t14677_ok,t14678_ok]
  decide +kernel
def t1261 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t1261_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,2,4,0,0] [] [] t1261 = true := by
  decide +kernel
def t1260 : CertTree := (.dual 10000 [(714,p 0x55554a41c520c44f1c83122082),(1429,p 0x2aaa2420e34910830e1882),(1428,p 0x2a4a52)] [])
theorem t1260_ok : checkTreeNode 11 72 5 [3,0,1,0,0,4,2,0,0,0] [] [] t1260 = true := by
  decide +kernel
def t1259 : CertTree := (.branch false t4901 [(1,t4902),(3,t4903),(5,t4904),(7,t4905),(8,t4906),(9,t4907)])
theorem t1259_ok : checkTreeNode 11 72 5 [3,0,1,0,4,0,2,0,0,0] [] [] t1259 = true := by
  dsimp only [t1259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4901_ok,t4902_ok,t4903_ok,t4904_ok,t4905_ok,t4906_ok,t4907_ok]
  decide +kernel
def t1258 : CertTree := (.dual 10000 [(263,p 0x55554a41c99e39481ca3162882),(921,p 0x55554a41c89a314818a3122082),(132,p 0x55554941c79a314818a3122082),(263,p 0x5554c841c796294814a3122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t1258_ok : checkTreeNode 11 72 5 [3,0,1,4,0,0,2,0,0,0] [] [] t1258 = true := by
  decide +kernel
def t1257 : CertTree := (.dual 10000 [(714,p 0x5554c941c79e58a41842082102),(2143,p 0x1555121071e5922106),(1429,p 0x55344841c6962108),(1428,p 0x1525291a294a),(1429,p 0xa528294a)] [])
theorem t1257_ok : checkTreeNode 11 72 5 [3,4,1,0,0,0,2,0,0,0] [] [] t1257 = true := by
  decide +kernel
def t1256 : CertTree := (.dual 30 [(1,p 0xaaaa94839544f1883162882),(2,p 0xaaaa9483913cd1483122082),(2,p 0xaaa52103cd14840e1882),(1,p 0x2a525234b10840a1082),(9,p 0x5294)] [])
theorem t1256_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,2,0,0,0] [4] [] t1256 = true := by
  decide +kernel
def t1255 : CertTree := (.branch false t4894 [(0,t4895),(1,t4896),(3,t4897),(4,t4898),(6,t4899),(7,t4900)])
theorem t1255_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,0,4,3] [] [] t1255 = true := by
  dsimp only [t1255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4894_ok,t4895_ok,t4896_ok,t4897_ok,t4898_ok,t4899_ok,t4900_ok]
  decide +kernel
def t1254 : CertTree := (.branch false t4887 [(0,t4888),(1,t4889),(3,t4890),(4,t4891),(6,t4892),(8,t4893)])
theorem t1254_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,4,0,3] [] [] t1254 = true := by
  dsimp only [t1254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4887_ok,t4888_ok,t4889_ok,t4890_ok,t4891_ok,t4892_ok,t4893_ok]
  decide +kernel
def t1253 : CertTree := (.branch false t4880 [(0,t4881),(1,t4882),(3,t4883),(4,t4884),(7,t4885),(8,t4886)])
theorem t1253_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,4,0,0,3] [] [] t1253 = true := by
  dsimp only [t1253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4880_ok,t4881_ok,t4882_ok,t4883_ok,t4884_ok,t4885_ok,t4886_ok]
  decide +kernel
def t1252 : CertTree := (.dual 9998 [(714,p 0x2aaaa51cc28e51e390634d),(1429,p 0x2a42101c3)] [])
theorem t1252_ok : checkTreeNode 11 72 5 [0,0,1,0,4,2,0,0,0,3] [] [] t1252 = true := by
  decide +kernel
def t1251 : CertTree := (.dual 9999 [(833,p 0x2aaaa49cc3c629031462c9),(417,p 0x2aaa641cc3462903146249),(208,p 0x2aaa239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1251_ok : checkTreeNode 11 72 5 [0,0,1,4,0,2,0,0,0,3] [] [] t1251 = true := by
  decide +kernel
def t1250 : CertTree := (.advance 1 3 t4879)
theorem t1250_ok : checkTreeNode 11 72 5 [0,4,1,0,0,2,0,0,0,3] [] [] t1250 = true := by
  dsimp only [t1250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4879_ok]
  decide +kernel
end Pure11L72
