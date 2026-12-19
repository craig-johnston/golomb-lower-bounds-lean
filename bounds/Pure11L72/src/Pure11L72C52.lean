import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228503 : CertTree := (.conflictDup 4 7 7 10)
theorem t228503_ok : checkTreeNode 11 72 17 [1,11,2,6,15,3,7,16,4,5] [] [] t228503 = true := by
  decide +kernel
def t228502 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228502_ok : checkTreeNode 11 72 17 [1,11,2,6,15,3,7,0,4,5] [16] [] t228502 = true := by
  decide +kernel
def t228501 : CertTree := (.conflictDup 1 4 7 9)
theorem t228501_ok : checkTreeNode 11 72 17 [1,11,2,7,15,3,5,16,4,6] [] [] t228501 = true := by
  decide +kernel
def t228500 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228500_ok : checkTreeNode 11 72 17 [1,11,2,7,15,3,5,0,4,6] [16] [] t228500 = true := by
  decide +kernel
def t225905 : CertTree := (.conflictDup 1 4 7 9)
theorem t225905_ok : checkTreeNode 11 72 16 [1,11,2,6,0,3,7,15,4,5] [] [] t225905 = true := by
  decide +kernel
def t225904 : CertTree := (.branch false t228502 [(7,t228503)])
theorem t225904_ok : checkTreeNode 11 72 16 [1,11,2,6,15,3,7,0,4,5] [] [] t225904 = true := by
  dsimp only [t225904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228502_ok,t228503_ok]
  decide +kernel
def t225903 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225903_ok : checkTreeNode 11 72 16 [1,11,2,6,0,3,7,0,4,5] [15] [] t225903 = true := by
  decide +kernel
def t225902 : CertTree := (.conflictDup 1 4 6 8)
theorem t225902_ok : checkTreeNode 11 72 16 [1,11,2,7,0,3,5,15,4,6] [] [] t225902 = true := by
  decide +kernel
def t225901 : CertTree := (.branch false t228500 [(7,t228501)])
theorem t225901_ok : checkTreeNode 11 72 16 [1,11,2,7,15,3,5,0,4,6] [] [] t225901 = true := by
  dsimp only [t225901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228500_ok,t228501_ok]
  decide +kernel
def t225900 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225900_ok : checkTreeNode 11 72 16 [1,11,2,7,0,3,5,0,4,6] [15] [] t225900 = true := by
  decide +kernel
def t220505 : CertTree := (.branch false t225903 [(4,t225904),(7,t225905)])
theorem t220505_ok : checkTreeNode 11 72 15 [1,11,2,6,0,3,7,0,4,5] [] [] t220505 = true := by
  dsimp only [t220505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225903_ok,t225904_ok,t225905_ok]
  decide +kernel
def t220504 : CertTree := (.branch false t225900 [(4,t225901),(7,t225902)])
theorem t220504_ok : checkTreeNode 11 72 15 [1,11,2,7,0,3,5,0,4,6] [] [] t220504 = true := by
  dsimp only [t220504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225900_ok,t225901_ok,t225902_ok]
  decide +kernel
def t208090 : CertTree := (.advance 0 3 t220505)
theorem t208090_ok : checkTreeNode 11 72 14 [1,11,2,6,0,3,7,0,4,5] [] [] t208090 = true := by
  dsimp only [t208090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220505_ok]
  decide +kernel
def t208089 : CertTree := (.advance 0 3 t220504)
theorem t208089_ok : checkTreeNode 11 72 14 [1,11,2,7,0,3,5,0,4,6] [] [] t208089 = true := by
  dsimp only [t208089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220504_ok]
  decide +kernel
def t184661 : CertTree := (.advance 1 3 t208090)
theorem t184661_ok : checkTreeNode 11 72 13 [1,11,2,6,0,3,7,0,4,5] [] [] t184661 = true := by
  dsimp only [t184661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208090_ok]
  decide +kernel
def t184660 : CertTree := (.advance 1 3 t208089)
theorem t184660_ok : checkTreeNode 11 72 13 [1,11,2,7,0,3,5,0,4,6] [] [] t184660 = true := by
  dsimp only [t184660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208089_ok]
  decide +kernel
def t152621 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t152621_ok : checkTreeNode 11 72 12 [1,0,2,6,0,3,7,11,4,5] [] [] t152621 = true := by
  decide +kernel
def t152620 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152620_ok : checkTreeNode 11 72 12 [1,0,2,6,11,3,7,0,4,5] [] [] t152620 = true := by
  decide +kernel
def t152619 : CertTree := (.advance 0 2 t184661)
theorem t152619_ok : checkTreeNode 11 72 12 [1,11,2,6,0,3,7,0,4,5] [] [] t152619 = true := by
  dsimp only [t152619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184661_ok]
  decide +kernel
def t152618 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152618_ok : checkTreeNode 11 72 12 [1,0,2,6,0,3,7,0,4,5] [11] [] t152618 = true := by
  decide +kernel
def t152617 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t152617_ok : checkTreeNode 11 72 12 [1,0,2,7,0,3,5,11,4,6] [] [] t152617 = true := by
  decide +kernel
def t152616 : CertTree := (.dual 9998 [(789,p 0x54a41c520c29051a3082),(527,p 0x21080e1882)] [])
theorem t152616_ok : checkTreeNode 11 72 12 [1,0,2,7,11,3,5,0,4,6] [] [] t152616 = true := by
  decide +kernel
def t152615 : CertTree := (.advance 0 2 t184660)
theorem t152615_ok : checkTreeNode 11 72 12 [1,11,2,7,0,3,5,0,4,6] [] [] t152615 = true := by
  dsimp only [t152615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184660_ok]
  decide +kernel
def t152614 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152614_ok : checkTreeNode 11 72 12 [1,0,2,7,0,3,5,0,4,6] [11] [] t152614 = true := by
  decide +kernel
def t114496 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t114496_ok : checkTreeNode 11 72 11 [1,0,2,6,0,3,10,7,4,5] [] [] t114496 = true := by
  decide +kernel
def t114495 : CertTree := (.conflictDup 3 5 7 10)
theorem t114495_ok : checkTreeNode 11 72 11 [1,0,2,6,10,3,0,7,4,5] [] [] t114495 = true := by
  decide +kernel
def t114494 : CertTree := (.conflictDup 0 2 7 9)
theorem t114494_ok : checkTreeNode 11 72 11 [1,10,2,6,0,3,0,7,4,5] [] [] t114494 = true := by
  decide +kernel
def t114493 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114493_ok : checkTreeNode 11 72 11 [1,0,2,6,0,3,0,7,4,5] [10] [] t114493 = true := by
  decide +kernel
def t114492 : CertTree := (.branch false t152618 [(1,t152619),(4,t152620),(7,t152621)])
theorem t114492_ok : checkTreeNode 11 72 11 [1,0,2,6,0,3,7,0,4,5] [] [] t114492 = true := by
  dsimp only [t114492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152618_ok,t152619_ok,t152620_ok,t152621_ok]
  decide +kernel
def t114491 : CertTree := (.branch false t152614 [(1,t152615),(4,t152616),(7,t152617)])
theorem t114491_ok : checkTreeNode 11 72 11 [1,0,2,7,0,3,5,0,4,6] [] [] t114491 = true := by
  dsimp only [t114491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152614_ok,t152615_ok,t152616_ok,t152617_ok]
  decide +kernel
def t75703 : CertTree := (.branch false t114493 [(1,t114494),(4,t114495),(6,t114496)])
theorem t75703_ok : checkTreeNode 11 72 10 [1,0,2,6,0,3,0,7,4,5] [] [] t75703 = true := by
  dsimp only [t75703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114493_ok,t114494_ok,t114495_ok,t114496_ok]
  decide +kernel
def t75702 : CertTree := (.advance 5 7 t114492)
theorem t75702_ok : checkTreeNode 11 72 10 [1,0,2,6,0,3,7,0,4,5] [] [] t75702 = true := by
  dsimp only [t75702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114492_ok]
  decide +kernel
def t75701 : CertTree := (.advance 8 10 t114491)
theorem t75701_ok : checkTreeNode 11 72 10 [1,0,2,7,0,3,5,0,4,6] [] [] t75701 = true := by
  dsimp only [t75701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114491_ok]
  decide +kernel
def t75700 : CertTree := (.conflictDup 4 7 7 10)
theorem t75700_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,9,7,4,6] [] [] t75700 = true := by
  decide +kernel
def t75699 : CertTree := (.conflictDup 3 6 7 10)
theorem t75699_ok : checkTreeNode 11 72 10 [1,0,2,9,5,3,0,7,4,6] [] [] t75699 = true := by
  decide +kernel
def t75698 : CertTree := (.conflictDup 0 2 8 10)
theorem t75698_ok : checkTreeNode 11 72 10 [1,9,2,0,5,3,0,7,4,6] [] [] t75698 = true := by
  decide +kernel
def t75697 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75697_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,0,7,4,6] [9] [] t75697 = true := by
  decide +kernel
def t75696 : CertTree := (.conflictDup 4 7 7 10)
theorem t75696_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,9,6,4,7] [] [] t75696 = true := by
  decide +kernel
def t75695 : CertTree := (.conflictDup 2 4 8 10)
theorem t75695_ok : checkTreeNode 11 72 10 [1,0,2,9,5,3,0,6,4,7] [] [] t75695 = true := by
  decide +kernel
def t75694 : CertTree := (.conflictDup 1 3 8 10)
theorem t75694_ok : checkTreeNode 11 72 10 [1,9,2,0,5,3,0,6,4,7] [] [] t75694 = true := by
  decide +kernel
def t75693 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75693_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,0,6,4,7] [9] [] t75693 = true := by
  decide +kernel
def t75692 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75692_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,8,9,4,6] [] [] t75692 = true := by
  decide +kernel
def t75691 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75691_ok : checkTreeNode 11 72 10 [1,0,2,5,9,3,8,0,4,6] [] [] t75691 = true := by
  decide +kernel
def t75690 : CertTree := (.conflictDup 0 2 8 10)
theorem t75690_ok : checkTreeNode 11 72 10 [1,9,2,5,0,3,8,0,4,6] [] [] t75690 = true := by
  decide +kernel
def t75689 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75689_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,8,0,4,6] [9] [] t75689 = true := by
  decide +kernel
def t42759 : CertTree := (.advance 8 10 t75703)
theorem t42759_ok : checkTreeNode 11 72 9 [1,0,2,6,0,3,0,7,4,5] [] [] t42759 = true := by
  dsimp only [t42759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75703_ok]
  decide +kernel
def t42758 : CertTree := (.advance 8 10 t75702)
theorem t42758_ok : checkTreeNode 11 72 9 [1,0,2,6,0,3,7,0,4,5] [] [] t42758 = true := by
  dsimp only [t42758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75702_ok]
  decide +kernel
def t42757 : CertTree := (.advance 2 4 t75701)
theorem t42757_ok : checkTreeNode 11 72 9 [1,0,2,7,0,3,5,0,4,6] [] [] t42757 = true := by
  dsimp only [t42757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75701_ok]
  decide +kernel
def t42756 : CertTree := (.branch false t75697 [(1,t75698),(3,t75699),(6,t75700)])
theorem t42756_ok : checkTreeNode 11 72 9 [1,0,2,0,5,3,0,7,4,6] [] [] t42756 = true := by
  dsimp only [t42756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75697_ok,t75698_ok,t75699_ok,t75700_ok]
  decide +kernel
def t42755 : CertTree := (.branch false t75693 [(1,t75694),(3,t75695),(6,t75696)])
theorem t42755_ok : checkTreeNode 11 72 9 [1,0,2,0,5,3,0,6,4,7] [] [] t42755 = true := by
  dsimp only [t42755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75693_ok,t75694_ok,t75695_ok,t75696_ok]
  decide +kernel
def t42754 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t42754_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,0,8,4,6] [] [] t42754 = true := by
  decide +kernel
def t42753 : CertTree := (.branch false t75689 [(1,t75690),(4,t75691),(7,t75692)])
theorem t42753_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,8,0,4,6] [] [] t42753 = true := by
  dsimp only [t42753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75689_ok,t75690_ok,t75691_ok,t75692_ok]
  decide +kernel
def t42752 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t42752_ok : checkTreeNode 11 72 9 [1,0,2,5,8,3,0,0,4,6] [] [] t42752 = true := by
  decide +kernel
def t42751 : CertTree := (.conflictDup 1 3 8 10)
theorem t42751_ok : checkTreeNode 11 72 9 [1,8,2,5,0,3,0,0,4,6] [] [] t42751 = true := by
  decide +kernel
def t42750 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42750_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,0,0,4,6] [8] [] t42750 = true := by
  decide +kernel
def t20481 : CertTree := (.conflictDup 5 7 7 9)
theorem t20481_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,7,6,4,5] [] [] t20481 = true := by
  decide +kernel
def t20480 : CertTree := (.conflictDup 4 6 7 9)
theorem t20480_ok : checkTreeNode 11 72 8 [1,0,2,0,7,3,0,6,4,5] [] [] t20480 = true := by
  decide +kernel
def t20479 : CertTree := (.conflictDup 2 4 8 10)
theorem t20479_ok : checkTreeNode 11 72 8 [1,0,2,7,0,3,0,6,4,5] [] [] t20479 = true := by
  decide +kernel
def t20478 : CertTree := (.conflictDup 1 3 8 10)
theorem t20478_ok : checkTreeNode 11 72 8 [1,7,2,0,0,3,0,6,4,5] [] [] t20478 = true := by
  decide +kernel
def t20477 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20477_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,0,6,4,5] [7] [] t20477 = true := by
  decide +kernel
def t20476 : CertTree := (.advance 2 4 t42759)
theorem t20476_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,0,7,4,5] [] [] t20476 = true := by
  dsimp only [t20476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42759_ok]
  decide +kernel
def t20475 : CertTree := (.advance 2 4 t42758)
theorem t20475_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,7,0,4,5] [] [] t20475 = true := by
  dsimp only [t20475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42758_ok]
  decide +kernel
def t20474 : CertTree := (.dual 10005 [(556,p 0x1554a39851ca1ce41a3082),(555,p 0xa9e39cc1ce50e1882),(556,p 0x54f1ce60e1882)] [])
theorem t20474_ok : checkTreeNode 11 72 8 [1,0,2,6,7,3,0,0,4,5] [] [] t20474 = true := by
  decide +kernel
def t20473 : CertTree := (.conflictDup 1 3 8 10)
theorem t20473_ok : checkTreeNode 11 72 8 [1,7,2,6,0,3,0,0,4,5] [] [] t20473 = true := by
  decide +kernel
def t20472 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t20472_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,0,0,4,5] [7] [] t20472 = true := by
  decide +kernel
def t20471 : CertTree := (.conflictDup 5 7 8 10)
theorem t20471_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,7,5,4,6] [] [] t20471 = true := by
  decide +kernel
def t20470 : CertTree := (.conflictDup 4 6 8 10)
theorem t20470_ok : checkTreeNode 11 72 8 [1,0,2,0,7,3,0,5,4,6] [] [] t20470 = true := by
  decide +kernel
def t20469 : CertTree := (.conflictDup 2 4 7 9)
theorem t20469_ok : checkTreeNode 11 72 8 [1,0,2,7,0,3,0,5,4,6] [] [] t20469 = true := by
  decide +kernel
def t20468 : CertTree := (.conflictDup 0 3 8 10)
theorem t20468_ok : checkTreeNode 11 72 8 [1,7,2,0,0,3,0,5,4,6] [] [] t20468 = true := by
  decide +kernel
def t20467 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20467_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,0,5,4,6] [7] [] t20467 = true := by
  decide +kernel
def t20466 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t20466_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,5,7,4,6] [] [] t20466 = true := by
  decide +kernel
def t20465 : CertTree := (.conflictDup 4 6 8 10)
theorem t20465_ok : checkTreeNode 11 72 8 [1,0,2,0,7,3,5,0,4,6] [] [] t20465 = true := by
  decide +kernel
def t20464 : CertTree := (.advance 5 7 t42757)
theorem t20464_ok : checkTreeNode 11 72 8 [1,0,2,7,0,3,5,0,4,6] [] [] t20464 = true := by
  dsimp only [t20464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42757_ok]
  decide +kernel
def t20463 : CertTree := (.conflictDup 0 3 8 10)
theorem t20463_ok : checkTreeNode 11 72 8 [1,7,2,0,0,3,5,0,4,6] [] [] t20463 = true := by
  decide +kernel
def t20462 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t20462_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,5,0,4,6] [7] [] t20462 = true := by
  decide +kernel
def t20461 : CertTree := (.advance 4 6 t42756)
theorem t20461_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,7,4,6] [] [] t20461 = true := by
  dsimp only [t20461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42756_ok]
  decide +kernel
def t20460 : CertTree := (.conflictDup 5 7 8 10)
theorem t20460_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,7,0,4,6] [] [] t20460 = true := by
  decide +kernel
def t20459 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t20459_ok : checkTreeNode 11 72 8 [1,0,2,7,5,3,0,0,4,6] [] [] t20459 = true := by
  decide +kernel
def t20458 : CertTree := (.conflictDup 0 3 8 10)
theorem t20458_ok : checkTreeNode 11 72 8 [1,7,2,0,5,3,0,0,4,6] [] [] t20458 = true := by
  decide +kernel
def t20457 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t20457_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,0,4,6] [7] [] t20457 = true := by
  decide +kernel
def t20456 : CertTree := (.advance 4 6 t42755)
theorem t20456_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,6,4,7] [] [] t20456 = true := by
  dsimp only [t20456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42755_ok]
  decide +kernel
def t20455 : CertTree := (.conflictDup 5 7 7 9)
theorem t20455_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,7,6,4,0] [] [] t20455 = true := by
  decide +kernel
def t20454 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t20454_ok : checkTreeNode 11 72 8 [1,0,2,7,5,3,0,6,4,0] [] [] t20454 = true := by
  decide +kernel
def t20453 : CertTree := (.conflictDup 0 3 7 9)
theorem t20453_ok : checkTreeNode 11 72 8 [1,7,2,0,5,3,0,6,4,0] [] [] t20453 = true := by
  decide +kernel
def t20452 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t20452_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,6,4,0] [7] [] t20452 = true := by
  decide +kernel
def t20451 : CertTree := (.branch false t42750 [(1,t42751),(4,t42752),(6,t42753),(7,t42754)])
theorem t20451_ok : checkTreeNode 11 72 8 [1,0,2,5,0,3,0,0,4,6] [] [] t20451 = true := by
  dsimp only [t20451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42750_ok,t42751_ok,t42752_ok,t42753_ok,t42754_ok]
  decide +kernel
def t7394 : CertTree := (.branch false t20477 [(1,t20478),(3,t20479),(4,t20480),(6,t20481)])
theorem t7394_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,6,4,5] [] [] t7394 = true := by
  dsimp only [t7394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20477_ok,t20478_ok,t20479_ok,t20480_ok,t20481_ok]
  decide +kernel
def t7393 : CertTree := (.conflictDup 5 7 8 10)
theorem t7393_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,6,0,4,5] [] [] t7393 = true := by
  decide +kernel
def t7392 : CertTree := (.conflictDup 4 6 8 10)
theorem t7392_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,0,0,4,5] [] [] t7392 = true := by
  decide +kernel
def t7391 : CertTree := (.branch false t20472 [(1,t20473),(4,t20474),(6,t20475),(7,t20476)])
theorem t7391_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,0,0,4,5] [] [] t7391 = true := by
  dsimp only [t7391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20472_ok,t20473_ok,t20474_ok,t20475_ok,t20476_ok]
  decide +kernel
def t7390 : CertTree := (.conflictDup 0 3 8 10)
theorem t7390_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,0,0,4,5] [] [] t7390 = true := by
  decide +kernel
def t7389 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t7389_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,0,4,5] [6] [] t7389 = true := by
  decide +kernel
def t7388 : CertTree := (.branch false t20467 [(1,t20468),(3,t20469),(4,t20470),(6,t20471)])
theorem t7388_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,5,4,6] [] [] t7388 = true := by
  dsimp only [t7388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20467_ok,t20468_ok,t20469_ok,t20470_ok,t20471_ok]
  decide +kernel
def t7387 : CertTree := (.conflictDup 5 7 7 9)
theorem t7387_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,6,5,4,0] [] [] t7387 = true := by
  decide +kernel
def t7386 : CertTree := (.conflictDup 4 6 7 9)
theorem t7386_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,0,5,4,0] [] [] t7386 = true := by
  decide +kernel
def t7385 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7385_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,0,5,4,0] [] [] t7385 = true := by
  decide +kernel
def t7384 : CertTree := (.conflictDup 0 3 7 9)
theorem t7384_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,0,5,4,0] [] [] t7384 = true := by
  decide +kernel
def t7383 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t7383_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,5,4,0] [6] [] t7383 = true := by
  decide +kernel
def t7382 : CertTree := (.branch false t20462 [(1,t20463),(3,t20464),(4,t20465),(7,t20466)])
theorem t7382_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,5,0,4,6] [] [] t7382 = true := by
  dsimp only [t7382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20462_ok,t20463_ok,t20464_ok,t20465_ok,t20466_ok]
  decide +kernel
def t7381 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7381_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,5,6,4,0] [] [] t7381 = true := by
  decide +kernel
def t7380 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t7380_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,5,0,4,0] [] [] t7380 = true := by
  decide +kernel
def t7379 : CertTree := (.conflictDup 2 4 5 7)
theorem t7379_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,5,0,4,0] [] [] t7379 = true := by
  decide +kernel
def t7378 : CertTree := (.conflictDup 1 3 5 7)
theorem t7378_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,5,0,4,0] [] [] t7378 = true := by
  decide +kernel
def t7377 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7377_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,5,0,4,0] [6] [] t7377 = true := by
  decide +kernel
def t7376 : CertTree := (.branch false t20457 [(1,t20458),(3,t20459),(6,t20460),(7,t20461)])
theorem t7376_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,0,4,6] [] [] t7376 = true := by
  dsimp only [t7376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20457_ok,t20458_ok,t20459_ok,t20460_ok,t20461_ok]
  decide +kernel
def t7375 : CertTree := (.branch false t20452 [(1,t20453),(3,t20454),(6,t20455),(9,t20456)])
theorem t7375_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,6,4,0] [] [] t7375 = true := by
  dsimp only [t7375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20452_ok,t20453_ok,t20454_ok,t20455_ok,t20456_ok]
  decide +kernel
def t7374 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t7374_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,6,0,4,0] [] [] t7374 = true := by
  decide +kernel
def t7373 : CertTree := (.conflictDup 2 4 4 6)
theorem t7373_ok : checkTreeNode 11 72 7 [1,0,2,6,5,3,0,0,4,0] [] [] t7373 = true := by
  decide +kernel
def t7372 : CertTree := (.conflictDup 1 3 4 6)
theorem t7372_ok : checkTreeNode 11 72 7 [1,6,2,0,5,3,0,0,4,0] [] [] t7372 = true := by
  decide +kernel
def t7371 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t7371_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,0,4,0] [6] [] t7371 = true := by
  decide +kernel
def t7370 : CertTree := (.advance 2 4 t20451)
theorem t7370_ok : checkTreeNode 11 72 7 [1,0,2,5,0,3,0,0,4,6] [] [] t7370 = true := by
  dsimp only [t7370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20451_ok]
  decide +kernel
def t7369 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7369_ok : checkTreeNode 11 72 7 [1,0,2,5,0,3,0,6,4,0] [] [] t7369 = true := by
  decide +kernel
def t7368 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(2,p 0xa5281084)] [])
theorem t7368_ok : checkTreeNode 11 72 7 [1,0,2,5,0,3,6,0,4,0] [] [] t7368 = true := by
  decide +kernel
def t7367 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t7367_ok : checkTreeNode 11 72 7 [1,0,2,5,6,3,0,0,4,0] [] [] t7367 = true := by
  decide +kernel
def t7366 : CertTree := (.conflictDup 0 2 2 4)
theorem t7366_ok : checkTreeNode 11 72 7 [1,6,2,5,0,3,0,0,4,0] [] [] t7366 = true := by
  decide +kernel
def t7365 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t7365_ok : checkTreeNode 11 72 7 [1,0,2,5,0,3,0,0,4,0] [6] [] t7365 = true := by
  decide +kernel
def t2101 : CertTree := (.branch false t7389 [(1,t7390),(3,t7391),(4,t7392),(6,t7393),(7,t7394)])
theorem t2101_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,0,4,5] [] [] t2101 = true := by
  dsimp only [t2101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7389_ok,t7390_ok,t7391_ok,t7392_ok,t7393_ok,t7394_ok]
  decide +kernel
def t2100 : CertTree := (.branch false t7383 [(1,t7384),(3,t7385),(4,t7386),(6,t7387),(9,t7388)])
theorem t2100_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,5,4,0] [] [] t2100 = true := by
  dsimp only [t2100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7383_ok,t7384_ok,t7385_ok,t7386_ok,t7387_ok,t7388_ok]
  decide +kernel
def t2099 : CertTree := (.branch false t7377 [(1,t7378),(3,t7379),(4,t7380),(7,t7381),(9,t7382)])
theorem t2099_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,5,0,4,0] [] [] t2099 = true := by
  dsimp only [t2099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7377_ok,t7378_ok,t7379_ok,t7380_ok,t7381_ok,t7382_ok]
  decide +kernel
def t2098 : CertTree := (.branch false t7371 [(1,t7372),(3,t7373),(6,t7374),(7,t7375),(9,t7376)])
theorem t2098_ok : checkTreeNode 11 72 6 [1,0,2,0,5,3,0,0,4,0] [] [] t2098 = true := by
  dsimp only [t2098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7371_ok,t7372_ok,t7373_ok,t7374_ok,t7375_ok,t7376_ok]
  decide +kernel
def t2097 : CertTree := (.branch false t7365 [(1,t7366),(4,t7367),(6,t7368),(7,t7369),(9,t7370)])
theorem t2097_ok : checkTreeNode 11 72 6 [1,0,2,5,0,3,0,0,4,0] [] [] t2097 = true := by
  dsimp only [t2097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7365_ok,t7366_ok,t7367_ok,t7368_ok,t7369_ok,t7370_ok]
  decide +kernel
def t2096 : CertTree := (.dual 10000 [(208,p 0x2a529255324e62268c41862083102),(209,p 0x2a52924d11ce61a48841842082102),(1041,p 0xa94a4934473986922106),(2292,p 0xa94a4913c73986922106),(417,p 0x14a508420294a),(1875,p 0xa5284210)] [])
theorem t2096_ok : checkTreeNode 11 72 6 [1,5,2,0,0,3,0,0,4,0] [] [] t2096 = true := by
  decide +kernel
def t2095 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t2095_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,0,4,0] [5] [] t2095 = true := by
  decide +kernel
def t414 : CertTree := (.branch false t2095 [(1,t2096),(3,t2097),(4,t2098),(6,t2099),(7,t2100),(9,t2101)])
theorem t414_ok : checkTreeNode 11 72 5 [1,0,2,0,0,3,0,0,4,0] [] [] t414 = true := by
  dsimp only [t414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2095_ok,t2096_ok,t2097_ok,t2098_ok,t2099_ok,t2100_ok,t2101_ok]
  decide +kernel
end Pure11L72
