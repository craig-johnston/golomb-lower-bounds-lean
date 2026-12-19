import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t114455 : CertTree := (.conflictDup 4 6 7 9)
theorem t114455_ok : checkTreeNode 11 72 11 [1,0,2,3,10,6,8,9,7,4] [] [] t114455 = true := by
  decide +kernel
def t114454 : CertTree := (.conflictDup 0 2 8 10)
theorem t114454_ok : checkTreeNode 11 72 11 [1,10,2,3,0,6,8,9,7,4] [] [] t114454 = true := by
  decide +kernel
def t114453 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114453_ok : checkTreeNode 11 72 11 [1,0,2,3,0,6,8,9,7,4] [10] [] t114453 = true := by
  decide +kernel
def t114452 : CertTree := (.conflictDup 2 6 7 10)
theorem t114452_ok : checkTreeNode 11 72 11 [1,0,2,3,10,6,7,9,8,4] [] [] t114452 = true := by
  decide +kernel
def t114451 : CertTree := (.conflictDup 1 3 8 10)
theorem t114451_ok : checkTreeNode 11 72 11 [1,10,2,3,0,6,7,9,8,4] [] [] t114451 = true := by
  decide +kernel
def t114450 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114450_ok : checkTreeNode 11 72 11 [1,0,2,3,0,6,7,9,8,4] [10] [] t114450 = true := by
  decide +kernel
def t75577 : CertTree := (.conflictDup 5 7 7 9)
theorem t75577_ok : checkTreeNode 11 72 10 [1,0,2,3,0,8,7,9,6,4] [] [] t75577 = true := by
  decide +kernel
def t75576 : CertTree := (.dual 10004 [(455,p 0x54a41c4a0c2505162882),(681,p 0x152907162882),(228,p 0x1529070e1882)] [])
theorem t75576_ok : checkTreeNode 11 72 10 [1,0,2,3,9,8,7,0,6,4] [] [] t75576 = true := by
  decide +kernel
def t75575 : CertTree := (.conflictDup 0 2 8 10)
theorem t75575_ok : checkTreeNode 11 72 10 [1,9,2,3,0,8,7,0,6,4] [] [] t75575 = true := by
  decide +kernel
def t75574 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75574_ok : checkTreeNode 11 72 10 [1,0,2,3,0,8,7,0,6,4] [9] [] t75574 = true := by
  decide +kernel
def t75573 : CertTree := (.conflictDup 5 7 7 9)
theorem t75573_ok : checkTreeNode 11 72 10 [1,0,2,3,0,7,8,9,6,4] [] [] t75573 = true := by
  decide +kernel
def t75572 : CertTree := (.dual 10004 [(455,p 0x54a41c4a0c2505162882),(681,p 0x152907162882),(228,p 0x1529070e1882)] [])
theorem t75572_ok : checkTreeNode 11 72 10 [1,0,2,3,9,7,8,0,6,4] [] [] t75572 = true := by
  decide +kernel
def t75571 : CertTree := (.conflictDup 0 2 8 10)
theorem t75571_ok : checkTreeNode 11 72 10 [1,9,2,3,0,7,8,0,6,4] [] [] t75571 = true := by
  decide +kernel
def t75570 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75570_ok : checkTreeNode 11 72 10 [1,0,2,3,0,7,8,0,6,4] [9] [] t75570 = true := by
  decide +kernel
def t75569 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75569_ok : checkTreeNode 11 72 10 [1,0,2,3,0,8,6,9,7,4] [] [] t75569 = true := by
  decide +kernel
def t75568 : CertTree := (.conflictDup 2 5 5 7)
theorem t75568_ok : checkTreeNode 11 72 10 [1,0,2,3,9,8,6,0,7,4] [] [] t75568 = true := by
  decide +kernel
def t75567 : CertTree := (.conflictDup 1 3 8 10)
theorem t75567_ok : checkTreeNode 11 72 10 [1,9,2,3,0,8,6,0,7,4] [] [] t75567 = true := by
  decide +kernel
def t75566 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75566_ok : checkTreeNode 11 72 10 [1,0,2,3,0,8,6,0,7,4] [9] [] t75566 = true := by
  decide +kernel
def t75565 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75565_ok : checkTreeNode 11 72 10 [1,0,2,3,0,7,6,9,8,4] [] [] t75565 = true := by
  decide +kernel
def t75564 : CertTree := (.conflictDup 3 5 8 10)
theorem t75564_ok : checkTreeNode 11 72 10 [1,0,2,3,9,7,6,0,8,4] [] [] t75564 = true := by
  decide +kernel
def t75563 : CertTree := (.conflictDup 0 3 8 10)
theorem t75563_ok : checkTreeNode 11 72 10 [1,9,2,3,0,7,6,0,8,4] [] [] t75563 = true := by
  decide +kernel
def t75562 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75562_ok : checkTreeNode 11 72 10 [1,0,2,3,0,7,6,0,8,4] [9] [] t75562 = true := by
  decide +kernel
def t75561 : CertTree := (.branch false t114453 [(1,t114454),(4,t114455)])
theorem t75561_ok : checkTreeNode 11 72 10 [1,0,2,3,0,6,8,9,7,4] [] [] t75561 = true := by
  dsimp only [t75561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114453_ok,t114454_ok,t114455_ok]
  decide +kernel
def t75560 : CertTree := (.conflictDup 2 5 5 7)
theorem t75560_ok : checkTreeNode 11 72 10 [1,0,2,3,9,6,8,0,7,4] [] [] t75560 = true := by
  decide +kernel
def t75559 : CertTree := (.conflictDup 1 3 8 10)
theorem t75559_ok : checkTreeNode 11 72 10 [1,9,2,3,0,6,8,0,7,4] [] [] t75559 = true := by
  decide +kernel
def t75558 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75558_ok : checkTreeNode 11 72 10 [1,0,2,3,0,6,8,0,7,4] [9] [] t75558 = true := by
  decide +kernel
def t75557 : CertTree := (.branch false t114450 [(1,t114451),(4,t114452)])
theorem t75557_ok : checkTreeNode 11 72 10 [1,0,2,3,0,6,7,9,8,4] [] [] t75557 = true := by
  dsimp only [t75557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114450_ok,t114451_ok,t114452_ok]
  decide +kernel
def t75556 : CertTree := (.conflictDup 3 5 8 10)
theorem t75556_ok : checkTreeNode 11 72 10 [1,0,2,3,9,6,7,0,8,4] [] [] t75556 = true := by
  decide +kernel
def t75555 : CertTree := (.conflictDup 0 3 8 10)
theorem t75555_ok : checkTreeNode 11 72 10 [1,9,2,3,0,6,7,0,8,4] [] [] t75555 = true := by
  decide +kernel
def t75554 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75554_ok : checkTreeNode 11 72 10 [1,0,2,3,0,6,7,0,8,4] [9] [] t75554 = true := by
  decide +kernel
def t42629 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t42629_ok : checkTreeNode 11 72 9 [1,0,2,3,0,0,7,8,6,4] [] [] t42629 = true := by
  decide +kernel
def t42628 : CertTree := (.branch false t75574 [(1,t75575),(4,t75576),(7,t75577)])
theorem t42628_ok : checkTreeNode 11 72 9 [1,0,2,3,0,8,7,0,6,4] [] [] t42628 = true := by
  dsimp only [t42628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75574_ok,t75575_ok,t75576_ok,t75577_ok]
  decide +kernel
def t42627 : CertTree := (.dual 10001 [(417,p 0x2a520e4c731439881cc3162882),(833,p 0x2a520e447314318818c3162882)] [])
theorem t42627_ok : checkTreeNode 11 72 9 [1,0,2,3,8,0,7,0,6,4] [] [] t42627 = true := by
  decide +kernel
def t42626 : CertTree := (.conflictDup 1 3 8 10)
theorem t42626_ok : checkTreeNode 11 72 9 [1,8,2,3,0,0,7,0,6,4] [] [] t42626 = true := by
  decide +kernel
def t42625 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t42625_ok : checkTreeNode 11 72 9 [1,0,2,3,0,0,7,0,6,4] [8] [] t42625 = true := by
  decide +kernel
def t42624 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t42624_ok : checkTreeNode 11 72 9 [1,0,2,3,0,7,0,8,6,4] [] [] t42624 = true := by
  decide +kernel
def t42623 : CertTree := (.branch false t75570 [(1,t75571),(4,t75572),(7,t75573)])
theorem t42623_ok : checkTreeNode 11 72 9 [1,0,2,3,0,7,8,0,6,4] [] [] t42623 = true := by
  dsimp only [t42623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75570_ok,t75571_ok,t75572_ok,t75573_ok]
  decide +kernel
def t42622 : CertTree := (.dual 10000 [(385,p 0x2aa92730739439c81ce3162882),(1153,p 0x55320e6122082),(385,p 0x39ce)] [])
theorem t42622_ok : checkTreeNode 11 72 9 [1,0,2,3,8,7,0,0,6,4] [] [] t42622 = true := by
  decide +kernel
def t42621 : CertTree := (.conflictDup 1 3 8 10)
theorem t42621_ok : checkTreeNode 11 72 9 [1,8,2,3,0,7,0,0,6,4] [] [] t42621 = true := by
  decide +kernel
def t42620 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42620_ok : checkTreeNode 11 72 9 [1,0,2,3,0,7,0,0,6,4] [8] [] t42620 = true := by
  decide +kernel
def t42619 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t42619_ok : checkTreeNode 11 72 9 [1,0,2,3,0,0,6,8,7,4] [] [] t42619 = true := by
  decide +kernel
def t42618 : CertTree := (.branch false t75566 [(1,t75567),(4,t75568),(7,t75569)])
theorem t42618_ok : checkTreeNode 11 72 9 [1,0,2,3,0,8,6,0,7,4] [] [] t42618 = true := by
  dsimp only [t42618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75566_ok,t75567_ok,t75568_ok,t75569_ok]
  decide +kernel
def t42617 : CertTree := (.conflictDup 3 5 8 10)
theorem t42617_ok : checkTreeNode 11 72 9 [1,0,2,3,8,0,6,0,7,4] [] [] t42617 = true := by
  decide +kernel
def t42616 : CertTree := (.conflictDup 0 3 8 10)
theorem t42616_ok : checkTreeNode 11 72 9 [1,8,2,3,0,0,6,0,7,4] [] [] t42616 = true := by
  decide +kernel
def t42615 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t42615_ok : checkTreeNode 11 72 9 [1,0,2,3,0,0,6,0,7,4] [8] [] t42615 = true := by
  decide +kernel
def t42614 : CertTree := (.branch false t75562 [(1,t75563),(4,t75564),(7,t75565)])
theorem t42614_ok : checkTreeNode 11 72 9 [1,0,2,3,0,7,6,0,8,4] [] [] t42614 = true := by
  dsimp only [t42614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75562_ok,t75563_ok,t75564_ok,t75565_ok]
  decide +kernel
def t42613 : CertTree := (.dual 10002 [(417,p 0x54a4a0524e25261e314818a3122082),(416,p 0x2a525029271e314818a3122082),(417,p 0x2a525029271a314818a3122082),(417,p 0x2a525025271a294814a3122082)] [])
theorem t42613_ok : checkTreeNode 11 72 9 [1,0,2,3,0,7,6,8,0,4] [] [] t42613 = true := by
  decide +kernel
def t42612 : CertTree := (.conflictDup 2 5 5 7)
theorem t42612_ok : checkTreeNode 11 72 9 [1,0,2,3,8,7,6,0,0,4] [] [] t42612 = true := by
  decide +kernel
def t42611 : CertTree := (.conflictDup 1 4 5 7)
theorem t42611_ok : checkTreeNode 11 72 9 [1,8,2,3,0,7,6,0,0,4] [] [] t42611 = true := by
  decide +kernel
def t42610 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t42610_ok : checkTreeNode 11 72 9 [1,0,2,3,0,7,6,0,0,4] [8] [] t42610 = true := by
  decide +kernel
def t42609 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t42609_ok : checkTreeNode 11 72 9 [1,0,2,3,0,6,0,8,7,4] [] [] t42609 = true := by
  decide +kernel
def t42608 : CertTree := (.branch false t75558 [(1,t75559),(4,t75560),(7,t75561)])
theorem t42608_ok : checkTreeNode 11 72 9 [1,0,2,3,0,6,8,0,7,4] [] [] t42608 = true := by
  dsimp only [t42608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75558_ok,t75559_ok,t75560_ok,t75561_ok]
  decide +kernel
def t42607 : CertTree := (.conflictDup 3 5 8 10)
theorem t42607_ok : checkTreeNode 11 72 9 [1,0,2,3,8,6,0,0,7,4] [] [] t42607 = true := by
  decide +kernel
def t42606 : CertTree := (.conflictDup 0 3 8 10)
theorem t42606_ok : checkTreeNode 11 72 9 [1,8,2,3,0,6,0,0,7,4] [] [] t42606 = true := by
  decide +kernel
def t42605 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42605_ok : checkTreeNode 11 72 9 [1,0,2,3,0,6,0,0,7,4] [8] [] t42605 = true := by
  decide +kernel
def t42604 : CertTree := (.branch false t75554 [(1,t75555),(4,t75556),(7,t75557)])
theorem t42604_ok : checkTreeNode 11 72 9 [1,0,2,3,0,6,7,0,8,4] [] [] t42604 = true := by
  dsimp only [t42604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75554_ok,t75555_ok,t75556_ok,t75557_ok]
  decide +kernel
def t42603 : CertTree := (.dual 10002 [(417,p 0x54a4a0524e25261e314818a3122082),(416,p 0x2a525029271e314818a3122082),(417,p 0x2a525029271a314818a3122082),(417,p 0x2a525025271a294814a3122082)] [])
theorem t42603_ok : checkTreeNode 11 72 9 [1,0,2,3,0,6,7,8,0,4] [] [] t42603 = true := by
  decide +kernel
def t42602 : CertTree := (.conflictDup 2 5 5 7)
theorem t42602_ok : checkTreeNode 11 72 9 [1,0,2,3,8,6,7,0,0,4] [] [] t42602 = true := by
  decide +kernel
def t42601 : CertTree := (.conflictDup 1 4 5 7)
theorem t42601_ok : checkTreeNode 11 72 9 [1,8,2,3,0,6,7,0,0,4] [] [] t42601 = true := by
  decide +kernel
def t42600 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t42600_ok : checkTreeNode 11 72 9 [1,0,2,3,0,6,7,0,0,4] [8] [] t42600 = true := by
  decide +kernel
def t20267 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t20267_ok : checkTreeNode 11 72 8 [1,0,2,3,0,0,0,7,6,4] [] [] t20267 = true := by
  decide +kernel
def t20266 : CertTree := (.branch false t42625 [(1,t42626),(4,t42627),(5,t42628),(7,t42629)])
theorem t20266_ok : checkTreeNode 11 72 8 [1,0,2,3,0,0,7,0,6,4] [] [] t20266 = true := by
  dsimp only [t20266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42625_ok,t42626_ok,t42627_ok,t42628_ok,t42629_ok]
  decide +kernel
def t20265 : CertTree := (.branch false t42620 [(1,t42621),(4,t42622),(6,t42623),(7,t42624)])
theorem t20265_ok : checkTreeNode 11 72 8 [1,0,2,3,0,7,0,0,6,4] [] [] t20265 = true := by
  dsimp only [t20265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42620_ok,t42621_ok,t42622_ok,t42623_ok,t42624_ok]
  decide +kernel
def t20264 : CertTree := (.conflictDup 3 5 8 10)
theorem t20264_ok : checkTreeNode 11 72 8 [1,0,2,3,7,0,0,0,6,4] [] [] t20264 = true := by
  decide +kernel
def t20263 : CertTree := (.conflictDup 0 3 8 10)
theorem t20263_ok : checkTreeNode 11 72 8 [1,7,2,3,0,0,0,0,6,4] [] [] t20263 = true := by
  decide +kernel
def t20262 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t20262_ok : checkTreeNode 11 72 8 [1,0,2,3,0,0,0,0,6,4] [7] [] t20262 = true := by
  decide +kernel
def t20261 : CertTree := (.branch false t42615 [(1,t42616),(4,t42617),(5,t42618),(7,t42619)])
theorem t20261_ok : checkTreeNode 11 72 8 [1,0,2,3,0,0,6,0,7,4] [] [] t20261 = true := by
  dsimp only [t20261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42615_ok,t42616_ok,t42617_ok,t42618_ok,t42619_ok]
  decide +kernel
def t20260 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t20260_ok : checkTreeNode 11 72 8 [1,0,2,3,0,0,6,7,0,4] [] [] t20260 = true := by
  decide +kernel
def t20259 : CertTree := (.branch false t42610 [(1,t42611),(4,t42612),(7,t42613),(8,t42614)])
theorem t20259_ok : checkTreeNode 11 72 8 [1,0,2,3,0,7,6,0,0,4] [] [] t20259 = true := by
  dsimp only [t20259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42610_ok,t42611_ok,t42612_ok,t42613_ok,t42614_ok]
  decide +kernel
def t20258 : CertTree := (.dual 16 [(1,p 0xaaa520e448314398818c3162882),(1,p 0xaaa520e3c7314398818c3162882),(1,p 0xaa2420e)] [])
theorem t20258_ok : checkTreeNode 11 72 8 [1,0,2,3,7,0,6,0,0,4] [] [] t20258 = true := by
  decide +kernel
def t20257 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t20257_ok : checkTreeNode 11 72 8 [1,7,2,3,0,0,6,0,0,4] [] [] t20257 = true := by
  decide +kernel
def t20256 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t20256_ok : checkTreeNode 11 72 8 [1,0,2,3,0,0,6,0,0,4] [7] [] t20256 = true := by
  decide +kernel
def t20255 : CertTree := (.branch false t42605 [(1,t42606),(4,t42607),(6,t42608),(7,t42609)])
theorem t20255_ok : checkTreeNode 11 72 8 [1,0,2,3,0,6,0,0,7,4] [] [] t20255 = true := by
  dsimp only [t20255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42605_ok,t42606_ok,t42607_ok,t42608_ok,t42609_ok]
  decide +kernel
def t20254 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61a314818a3122082),(1666,p 0x94a439ce)] [])
theorem t20254_ok : checkTreeNode 11 72 8 [1,0,2,3,0,6,0,7,0,4] [] [] t20254 = true := by
  decide +kernel
def t20253 : CertTree := (.branch false t42600 [(1,t42601),(4,t42602),(7,t42603),(8,t42604)])
theorem t20253_ok : checkTreeNode 11 72 8 [1,0,2,3,0,6,7,0,0,4] [] [] t20253 = true := by
  dsimp only [t20253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42600_ok,t42601_ok,t42602_ok,t42603_ok,t42604_ok]
  decide +kernel
def t20252 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t20252_ok : checkTreeNode 11 72 8 [1,0,2,3,7,6,0,0,0,4] [] [] t20252 = true := by
  decide +kernel
def t20251 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t20251_ok : checkTreeNode 11 72 8 [1,7,2,3,0,6,0,0,0,4] [] [] t20251 = true := by
  decide +kernel
def t20250 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t20250_ok : checkTreeNode 11 72 8 [1,0,2,3,0,6,0,0,0,4] [7] [] t20250 = true := by
  decide +kernel
def t7219 : CertTree := (.branch false t20262 [(1,t20263),(4,t20264),(5,t20265),(6,t20266),(7,t20267)])
theorem t7219_ok : checkTreeNode 11 72 7 [1,0,2,3,0,0,0,0,6,4] [] [] t7219 = true := by
  dsimp only [t7219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20262_ok,t20263_ok,t20264_ok,t20265_ok,t20266_ok,t20267_ok]
  decide +kernel
def t7218 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t7218_ok : checkTreeNode 11 72 7 [1,0,2,3,0,0,0,6,0,4] [] [] t7218 = true := by
  decide +kernel
def t7217 : CertTree := (.branch false t20256 [(1,t20257),(4,t20258),(5,t20259),(7,t20260),(8,t20261)])
theorem t7217_ok : checkTreeNode 11 72 7 [1,0,2,3,0,0,6,0,0,4] [] [] t7217 = true := by
  dsimp only [t7217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20256_ok,t20257_ok,t20258_ok,t20259_ok,t20260_ok,t20261_ok]
  decide +kernel
def t7216 : CertTree := (.branch false t20250 [(1,t20251),(4,t20252),(6,t20253),(7,t20254),(8,t20255)])
theorem t7216_ok : checkTreeNode 11 72 7 [1,0,2,3,0,6,0,0,0,4] [] [] t7216 = true := by
  dsimp only [t7216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20250_ok,t20251_ok,t20252_ok,t20253_ok,t20254_ok,t20255_ok]
  decide +kernel
def t7215 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t7215_ok : checkTreeNode 11 72 7 [1,0,2,3,6,0,0,0,0,4] [] [] t7215 = true := by
  decide +kernel
def t7214 : CertTree := (.dual 9999 [(833,p 0xaaaaa678c520628c2944),(417,p 0x5554d13462903146),(208,p 0x55544f3452902946),(209,p 0x29291e318c),(416,p 0xa4a439ce)] [])
theorem t7214_ok : checkTreeNode 11 72 7 [1,6,2,3,0,0,0,0,0,4] [] [] t7214 = true := by
  decide +kernel
def t7213 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t7213_ok : checkTreeNode 11 72 7 [1,0,2,3,0,0,0,0,0,4] [6] [] t7213 = true := by
  decide +kernel
def t2031 : CertTree := (.branch false t7213 [(1,t7214),(4,t7215),(5,t7216),(6,t7217),(7,t7218),(8,t7219)])
theorem t2031_ok : checkTreeNode 11 72 6 [1,0,2,3,0,0,0,0,0,4] [] [] t2031 = true := by
  dsimp only [t2031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7213_ok,t7214_ok,t7215_ok,t7216_ok,t7217_ok,t7218_ok,t7219_ok]
  decide +kernel
def t399 : CertTree := (.advance 2 4 t2031)
theorem t399_ok : checkTreeNode 11 72 5 [1,0,2,3,0,0,0,0,0,4] [] [] t399 = true := by
  dsimp only [t399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2031_ok]
  decide +kernel
def t398 : CertTree := (.dual 10000 [(385,p 0x54a524aaa99e39481ca3162882),(1153,p 0x54a524aa689a314814a3122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t398_ok : checkTreeNode 11 72 5 [1,0,2,3,0,0,0,0,4,0] [] [] t398 = true := by
  decide +kernel
def t397 : CertTree := (.dual 10000 [(263,p 0x55529282a99e39481ca3162882),(921,p 0x55529282a89a314818a3122082),(132,p 0x55529282679a314818a3122082),(263,p 0x555252822796294814a3122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t397_ok : checkTreeNode 11 72 5 [1,0,2,3,0,0,0,4,0,0] [] [] t397 = true := by
  decide +kernel
def t396 : CertTree := (.dual 10000 [(263,p 0x55554a41c99e39481ca3162882),(921,p 0x55554a41c89a314818a3122082),(132,p 0x55554941c79a314818a3122082),(263,p 0x5554c841c796294814a3122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t396_ok : checkTreeNode 11 72 5 [1,0,2,3,0,0,4,0,0,0] [] [] t396 = true := by
  decide +kernel
def t395 : CertTree := (.dual 10000 [(263,p 0x55555524e61e39481ca3162882),(921,p 0x55555520e61a314818a3122082),(132,p 0x5555531ce61a314818a3122082),(263,p 0x5554d11ce616294814a3122082),(526,p 0x5494a439ce),(658,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t395_ok : checkTreeNode 11 72 5 [1,0,2,3,0,4,0,0,0,0] [] [] t395 = true := by
  decide +kernel
def t394 : CertTree := (.dual 10000 [(263,p 0x5555554c731439881cc3162882),(921,p 0x555555446314318818c3122082),(132,p 0x5555533c6314318818c3122082),(263,p 0x5554d11cc6122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t394_ok : checkTreeNode 11 72 5 [1,0,2,3,4,0,0,0,0,0] [] [] t394 = true := by
  decide +kernel
def t393 : CertTree := (.conflictDup 0 2 2 4)
theorem t393_ok : checkTreeNode 11 72 5 [1,4,2,3,0,0,0,0,0,0] [] [] t393 = true := by
  decide +kernel
def t392 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394818a3162882),(2,p 0xaaaaaa89e314814a3122082),(2,p 0x55554f3cd14a40e1882),(1,p 0x2a52523cd14a50a1082),(9,p 0x5294)] [])
theorem t392_ok : checkTreeNode 11 72 5 [1,0,2,3,0,0,0,0,0,0] [4] [] t392 = true := by
  decide +kernel
def t67 : CertTree := (.dual 30 [(1,p 0x155555554472906962882),(2,p 0x155555513c62905922082),(2,p 0x155553cf34529038e1882),(1,p 0x2a52523cd14a50a1082),(9,p 0x5294)] [])
theorem t67_ok : checkTreeNode 11 72 4 [1,0,0,2,0,0,0,0,0,0] [3] [] t67 = true := by
  decide +kernel
def t60 : CertTree := (.branch false t392 [(1,t393),(4,t394),(5,t395),(6,t396),(7,t397),(8,t398),(9,t399)])
theorem t60_ok : checkTreeNode 11 72 4 [1,0,2,3,0,0,0,0,0,0] [] [] t60 = true := by
  dsimp only [t60, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t392_ok,t393_ok,t394_ok,t395_ok,t396_ok,t397_ok,t398_ok,t399_ok]
  decide +kernel
def t59 : CertTree := (.dual 8 [(1,p 0xaaaaa279a58a41842082102),(1,p 0x2aaa289e6922106),(2,p 0x2a9a279a294a),(1,p 0x5294)] [])
theorem t59_ok : checkTreeNode 11 72 4 [1,3,2,0,0,0,0,0,0,0] [] [] t59 = true := by
  decide +kernel
def t58 : CertTree := (.dual 30 [(1,p 0x1555555544f1883162882),(2,p 0x155555513cd1483122082),(2,p 0x55554f3cd14840e1882),(1,p 0xa94948f34b10840a1082),(9,p 0x5294)] [])
theorem t58_ok : checkTreeNode 11 72 4 [1,0,2,0,0,0,0,0,0,0] [3] [] t58 = true := by
  decide +kernel
def t52 : CertTree := (.dual 10005 [(556,p 0x1555554a39851ca3cd34d),(555,p 0x155553c739839ca3471c7),(556,p 0xaaaa9e39cc2c71c7),(3333,p 0x14a503)] [])
theorem t52_ok : checkTreeNode 11 72 3 [0,0,0,0,1,2,0,0,0,0] [] [] t52 = true := by
  decide +kernel
def t51 : CertTree := (.dual 50 [(2,p 0x1555555524c512620d34b),(1,p 0x155555511cc50e620d2cb),(2,p 0x1555554f1cc50e620b2cb),(3,p 0xaaa4210143),(2,p 0xaa64210143),(3,p 0x2a4a52143),(17,p 0x14a503)] [])
theorem t51_ok : checkTreeNode 11 72 3 [0,0,0,2,1,0,0,0,0,0] [] [] t51 = true := by
  decide +kernel
def t47 : CertTree := (.dual 30 [(1,p 0x2aaaaaaa418a3cd2cb),(2,p 0x2aaaaaa2398a34b249),(2,p 0x2aaaa79e318a2c71c7),(1,p 0x2a52523c63182108145),(9,p 0x14a503)] [])
theorem t47_ok : checkTreeNode 11 72 3 [0,0,0,0,1,0,0,0,0,0] [2] [] t47 = true := by
  decide +kernel
def t41 : CertTree := (.dual 50 [(2,p 0x1555555524c512620d34b),(1,p 0x155555511cc50e620d2cb),(2,p 0x1555554f1cc50e620b2cb),(3,p 0xaaa4210143),(2,p 0xaa64210143),(3,p 0x2a4a52143),(17,p 0x14a503)] [])
theorem t41_ok : checkTreeNode 11 72 3 [0,0,0,1,2,0,0,0,0,0] [] [] t41 = true := by
  decide +kernel
def t40 : CertTree := (.dual 10003 [(53,p 0x155555533c7290394634d),(263,p 0x155555513c62903146249),(947,p 0x155555513c62902946249),(53,p 0x155554d13c62902946249),(263,p 0x155553cf3462902946249),(158,p 0x54a4a479a294a145),(316,p 0x1525290c6303),(2947,p 0x14a503)] [])
theorem t40_ok : checkTreeNode 11 72 3 [0,0,2,1,0,0,0,0,0,0] [] [] t40 = true := by
  decide +kernel
def t37 : CertTree := (.dual 30 [(1,p 0x2aaaaaaa88e520d2cb),(2,p 0x2aaaaaa278c520b249),(2,p 0x2aaaa79e68a52071c7),(1,p 0x54a4a479a294a145),(9,p 0x14a503)] [])
theorem t37_ok : checkTreeNode 11 72 3 [0,0,0,1,0,0,0,0,0,0] [2] [] t37 = true := by
  decide +kernel
def t30 : CertTree := (.dual 10003 [(53,p 0x155555533c7290394634d),(263,p 0x155555513c62903146249),(947,p 0x155555513c62902946249),(53,p 0x155554d13c62902946249),(263,p 0x155553cf3462902946249),(158,p 0x54a4a479a294a145),(316,p 0x1525290c6303),(2947,p 0x14a503)] [])
theorem t30_ok : checkTreeNode 11 72 3 [0,0,1,2,0,0,0,0,0,0] [] [] t30 = true := by
  decide +kernel
def t29 : CertTree := (.dual 10000 [(294,p 0x1555555144d18830c410b),(588,p 0x155554d13cb14830a4109),(589,p 0x1555544f3491083084107),(294,p 0x1555144f3491083084107),(294,p 0xaaa89e78c5287),(882,p 0xaaa89e68a5287),(2353,p 0x5294)] [])
theorem t29_ok : checkTreeNode 11 72 3 [0,2,1,0,0,0,0,0,0,0] [] [] t29 = true := by
  decide +kernel
def t27 : CertTree := (.dual 30 [(1,p 0x2aaaaaaa89e31062cb),(2,p 0x2aaaaaa279a2906249),(2,p 0xaaaa9e79a29081c7),(1,p 0x1529291e6962108145),(9,p 0x14a503)] [])
theorem t27_ok : checkTreeNode 11 72 3 [0,0,1,0,0,0,0,0,0,0] [2] [] t27 = true := by
  decide +kernel
def t19 : CertTree := (.dual 10000 [(294,p 0x1555555144d18830c410b),(588,p 0x155554d13cb14830a4109),(589,p 0x1555544f3491083084107),(294,p 0x1555144f3491083084107),(294,p 0xaaa89e78c5287),(882,p 0xaaa89e68a5287),(2353,p 0x5294)] [])
theorem t19_ok : checkTreeNode 11 72 3 [0,1,2,0,0,0,0,0,0,0] [] [] t19 = true := by
  decide +kernel
def t17 : CertTree := (.dual 30 [(1,p 0x2aaaaaaa89e68a310b),(2,p 0x2aaaaaa279a5883109),(2,p 0x2aaaa79e6963863107),(1,p 0x54a4a479a5884205),(9,p 0x14a503)] [])
theorem t17_ok : checkTreeNode 11 72 3 [0,1,0,0,0,0,0,0,0,0] [2] [] t17 = true := by
  decide +kernel
def t7 : CertTree := (.dual 30 [(1,p 0x2aaaaaaa89e6962882),(2,p 0x2aaaaaa279a5922082),(2,p 0x2aaaa79e69638e1882),(1,p 0xa94948f34b10840a1082),(9,p 0x5294)] [])
theorem t7_ok : checkTreeNode 11 72 3 [1,0,0,0,0,0,0,0,0,0] [2] [] t7 = true := by
  decide +kernel
def t1 : CertTree := (.dual 30 [(1,p 0x5555555513cd2cb),(2,p 0x55555544f34b249),(2,p 0x55554f3cd2c71c7),(1,p 0x1529291e6962108145),(9,p 0x14a503)] [])
theorem t1_ok : checkTreeNode 11 72 2 [0,0,0,0,0,0,0,0,0,0] [1] [] t1 = true := by
  decide +kernel
end Pure11L72
