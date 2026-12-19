import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229626 : CertTree := (.conflictDup 1 4 6 10)
theorem t229626_ok : checkTreeNode 11 72 17 [6,11,1,14,9,4,16,3,5,2] [] [] t229626 = true := by
  decide +kernel
def t229625 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229625_ok : checkTreeNode 11 72 17 [6,11,1,14,9,4,0,3,5,2] [16] [] t229625 = true := by
  decide +kernel
def t228060 : CertTree := (.branch false t229625 [(6,t229626)])
theorem t228060_ok : checkTreeNode 11 72 16 [6,11,1,14,9,4,0,3,5,2] [] [] t228060 = true := by
  dsimp only [t228060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229625_ok,t229626_ok]
  decide +kernel
def t224990 : CertTree := (.conflictDup 0 2 6 8)
theorem t224990_ok : checkTreeNode 11 72 15 [6,11,1,0,9,4,14,3,5,2] [] [] t224990 = true := by
  decide +kernel
def t224989 : CertTree := (.advance 2 4 t228060)
theorem t224989_ok : checkTreeNode 11 72 15 [6,11,1,14,9,4,0,3,5,2] [] [] t224989 = true := by
  dsimp only [t224989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228060_ok]
  decide +kernel
def t224988 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t224988_ok : checkTreeNode 11 72 15 [6,11,1,0,9,4,0,3,5,2] [14] [] t224988 = true := by
  decide +kernel
def t224987 : CertTree := (.conflictDup 0 2 6 8)
theorem t224987_ok : checkTreeNode 11 72 15 [6,11,1,0,4,9,14,3,5,2] [] [] t224987 = true := by
  decide +kernel
def t224986 : CertTree := (.conflictDup 0 3 3 5)
theorem t224986_ok : checkTreeNode 11 72 15 [6,11,1,14,4,9,0,3,5,2] [] [] t224986 = true := by
  decide +kernel
def t224985 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t224985_ok : checkTreeNode 11 72 15 [6,11,1,0,4,9,0,3,5,2] [14] [] t224985 = true := by
  decide +kernel
def t218160 : CertTree := (.branch false t224988 [(3,t224989),(6,t224990)])
theorem t218160_ok : checkTreeNode 11 72 14 [6,11,1,0,9,4,0,3,5,2] [] [] t218160 = true := by
  dsimp only [t218160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224988_ok,t224989_ok,t224990_ok]
  decide +kernel
def t218159 : CertTree := (.branch false t224985 [(3,t224986),(6,t224987)])
theorem t218159_ok : checkTreeNode 11 72 14 [6,11,1,0,4,9,0,3,5,2] [] [] t218159 = true := by
  dsimp only [t218159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224985_ok,t224986_ok,t224987_ok]
  decide +kernel
def t203843 : CertTree := (.advance 4 6 t218160)
theorem t203843_ok : checkTreeNode 11 72 13 [6,11,1,0,9,4,0,3,5,2] [] [] t203843 = true := by
  dsimp only [t203843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218160_ok]
  decide +kernel
def t203842 : CertTree := (.advance 4 6 t218159)
theorem t203842_ok : checkTreeNode 11 72 13 [6,11,1,0,4,9,0,3,5,2] [] [] t203842 = true := by
  dsimp only [t203842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218159_ok]
  decide +kernel
def t177981 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t177981_ok : checkTreeNode 11 72 12 [6,0,1,0,9,4,11,3,5,2] [] [] t177981 = true := by
  decide +kernel
def t177980 : CertTree := (.dual 10000 [(1111,p 0x2a51cc1ce5122082),(1667,p 0x1884)] [])
theorem t177980_ok : checkTreeNode 11 72 12 [6,0,1,11,9,4,0,3,5,2] [] [] t177980 = true := by
  decide +kernel
def t177979 : CertTree := (.advance 1 3 t203843)
theorem t177979_ok : checkTreeNode 11 72 12 [6,11,1,0,9,4,0,3,5,2] [] [] t177979 = true := by
  dsimp only [t177979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203843_ok]
  decide +kernel
def t177978 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177978_ok : checkTreeNode 11 72 12 [6,0,1,0,9,4,0,3,5,2] [11] [] t177978 = true := by
  decide +kernel
def t177977 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t177977_ok : checkTreeNode 11 72 12 [6,0,1,0,4,9,11,3,5,2] [] [] t177977 = true := by
  decide +kernel
def t177976 : CertTree := (.dual 10002 [(417,p 0x1524e6122082),(625,p 0x1520e60e1882),(833,p 0x24e70e1882),(417,p 0x20e70e1882)] [])
theorem t177976_ok : checkTreeNode 11 72 12 [6,0,1,11,4,9,0,3,5,2] [] [] t177976 = true := by
  decide +kernel
def t177975 : CertTree := (.advance 1 3 t203842)
theorem t177975_ok : checkTreeNode 11 72 12 [6,11,1,0,4,9,0,3,5,2] [] [] t177975 = true := by
  dsimp only [t177975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203842_ok]
  decide +kernel
def t177974 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177974_ok : checkTreeNode 11 72 12 [6,0,1,0,4,9,0,3,5,2] [11] [] t177974 = true := by
  decide +kernel
def t143986 : CertTree := (.branch false t177978 [(1,t177979),(3,t177980),(6,t177981)])
theorem t143986_ok : checkTreeNode 11 72 11 [6,0,1,0,9,4,0,3,5,2] [] [] t143986 = true := by
  dsimp only [t143986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177978_ok,t177979_ok,t177980_ok,t177981_ok]
  decide +kernel
def t143985 : CertTree := (.conflictDup 0 2 7 9)
theorem t143985_ok : checkTreeNode 11 72 11 [6,7,1,0,5,4,0,3,10,2] [] [] t143985 = true := by
  decide +kernel
def t143984 : CertTree := (.conflictDup 0 2 6 8)
theorem t143984_ok : checkTreeNode 11 72 11 [6,7,1,0,5,4,10,3,0,2] [] [] t143984 = true := by
  decide +kernel
def t143983 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t143983_ok : checkTreeNode 11 72 11 [6,7,1,10,5,4,0,3,0,2] [] [] t143983 = true := by
  decide +kernel
def t143982 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143982_ok : checkTreeNode 11 72 11 [6,7,1,0,5,4,0,3,0,2] [10] [] t143982 = true := by
  decide +kernel
def t143981 : CertTree := (.branch false t177974 [(1,t177975),(3,t177976),(6,t177977)])
theorem t143981_ok : checkTreeNode 11 72 11 [6,0,1,0,4,9,0,3,5,2] [] [] t143981 = true := by
  dsimp only [t143981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177974_ok,t177975_ok,t177976_ok,t177977_ok]
  decide +kernel
def t143980 : CertTree := (.conflictDup 0 2 7 9)
theorem t143980_ok : checkTreeNode 11 72 11 [6,7,1,0,4,5,0,3,10,2] [] [] t143980 = true := by
  decide +kernel
def t143979 : CertTree := (.conflictDup 0 2 6 8)
theorem t143979_ok : checkTreeNode 11 72 11 [6,7,1,0,4,5,10,3,0,2] [] [] t143979 = true := by
  decide +kernel
def t143978 : CertTree := (.conflictDup 0 3 3 5)
theorem t143978_ok : checkTreeNode 11 72 11 [6,7,1,10,4,5,0,3,0,2] [] [] t143978 = true := by
  decide +kernel
def t143977 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143977_ok : checkTreeNode 11 72 11 [6,7,1,0,4,5,0,3,0,2] [10] [] t143977 = true := by
  decide +kernel
def t104620 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t104620_ok : checkTreeNode 11 72 10 [6,0,1,0,0,4,9,3,5,2] [] [] t104620 = true := by
  decide +kernel
def t104619 : CertTree := (.advance 7 10 t143986)
theorem t104619_ok : checkTreeNode 11 72 10 [6,0,1,0,9,4,0,3,5,2] [] [] t104619 = true := by
  dsimp only [t104619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143986_ok]
  decide +kernel
def t104618 : CertTree := (.conflictDup 2 4 7 10)
theorem t104618_ok : checkTreeNode 11 72 10 [6,0,1,9,0,4,0,3,5,2] [] [] t104618 = true := by
  decide +kernel
def t104617 : CertTree := (.conflictDup 1 3 7 10)
theorem t104617_ok : checkTreeNode 11 72 10 [6,9,1,0,0,4,0,3,5,2] [] [] t104617 = true := by
  decide +kernel
def t104616 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t104616_ok : checkTreeNode 11 72 10 [6,0,1,0,0,4,0,3,5,2] [9] [] t104616 = true := by
  decide +kernel
def t104615 : CertTree := (.branch false t143982 [(3,t143983),(6,t143984),(8,t143985)])
theorem t104615_ok : checkTreeNode 11 72 10 [6,7,1,0,5,4,0,3,0,2] [] [] t104615 = true := by
  dsimp only [t104615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143982_ok,t143983_ok,t143984_ok,t143985_ok]
  decide +kernel
def t104614 : CertTree := (.conflictDup 0 2 7 9)
theorem t104614_ok : checkTreeNode 11 72 10 [5,7,1,0,6,4,0,3,9,2] [] [] t104614 = true := by
  decide +kernel
def t104613 : CertTree := (.conflictDup 0 2 6 8)
theorem t104613_ok : checkTreeNode 11 72 10 [5,7,1,0,6,4,9,3,0,2] [] [] t104613 = true := by
  decide +kernel
def t104612 : CertTree := (.conflictDup 2 4 4 6)
theorem t104612_ok : checkTreeNode 11 72 10 [5,7,1,9,6,4,0,3,0,2] [] [] t104612 = true := by
  decide +kernel
def t104611 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104611_ok : checkTreeNode 11 72 10 [5,7,1,0,6,4,0,3,0,2] [9] [] t104611 = true := by
  decide +kernel
def t104610 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t104610_ok : checkTreeNode 11 72 10 [6,0,1,0,4,0,9,3,5,2] [] [] t104610 = true := by
  decide +kernel
def t104609 : CertTree := (.advance 7 10 t143981)
theorem t104609_ok : checkTreeNode 11 72 10 [6,0,1,0,4,9,0,3,5,2] [] [] t104609 = true := by
  dsimp only [t104609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143981_ok]
  decide +kernel
def t104608 : CertTree := (.conflictDup 2 4 7 10)
theorem t104608_ok : checkTreeNode 11 72 10 [6,0,1,9,4,0,0,3,5,2] [] [] t104608 = true := by
  decide +kernel
def t104607 : CertTree := (.conflictDup 1 3 7 10)
theorem t104607_ok : checkTreeNode 11 72 10 [6,9,1,0,4,0,0,3,5,2] [] [] t104607 = true := by
  decide +kernel
def t104606 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t104606_ok : checkTreeNode 11 72 10 [6,0,1,0,4,0,0,3,5,2] [9] [] t104606 = true := by
  decide +kernel
def t104605 : CertTree := (.branch false t143977 [(3,t143978),(6,t143979),(8,t143980)])
theorem t104605_ok : checkTreeNode 11 72 10 [6,7,1,0,4,5,0,3,0,2] [] [] t104605 = true := by
  dsimp only [t104605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143977_ok,t143978_ok,t143979_ok,t143980_ok]
  decide +kernel
def t104604 : CertTree := (.conflictDup 0 2 7 9)
theorem t104604_ok : checkTreeNode 11 72 10 [5,7,1,0,4,6,0,3,9,2] [] [] t104604 = true := by
  decide +kernel
def t104603 : CertTree := (.conflictDup 0 2 6 8)
theorem t104603_ok : checkTreeNode 11 72 10 [5,7,1,0,4,6,9,3,0,2] [] [] t104603 = true := by
  decide +kernel
def t104602 : CertTree := (.conflictDup 2 4 4 6)
theorem t104602_ok : checkTreeNode 11 72 10 [5,7,1,9,4,6,0,3,0,2] [] [] t104602 = true := by
  decide +kernel
def t104601 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104601_ok : checkTreeNode 11 72 10 [5,7,1,0,4,6,0,3,0,2] [9] [] t104601 = true := by
  decide +kernel
def t65753 : CertTree := (.branch false t104616 [(1,t104617),(3,t104618),(4,t104619),(6,t104620)])
theorem t65753_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,0,3,5,2] [] [] t65753 = true := by
  dsimp only [t65753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104616_ok,t104617_ok,t104618_ok,t104619_ok,t104620_ok]
  decide +kernel
def t65752 : CertTree := (.advance 4 6 t104615)
theorem t65752_ok : checkTreeNode 11 72 9 [6,7,1,0,5,4,0,3,0,2] [] [] t65752 = true := by
  dsimp only [t65752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104615_ok]
  decide +kernel
def t65751 : CertTree := (.conflictDup 0 3 7 10)
theorem t65751_ok : checkTreeNode 11 72 9 [7,5,1,0,0,4,0,3,8,2] [] [] t65751 = true := by
  decide +kernel
def t65750 : CertTree := (.conflictDup 0 2 5 7)
theorem t65750_ok : checkTreeNode 11 72 9 [7,5,1,0,0,4,8,3,0,2] [] [] t65750 = true := by
  decide +kernel
def t65749 : CertTree := (.conflictDup 0 2 4 6)
theorem t65749_ok : checkTreeNode 11 72 9 [7,5,1,0,8,4,0,3,0,2] [] [] t65749 = true := by
  decide +kernel
def t65748 : CertTree := (.dual 8 [(1,p 0xa94941120e61a2948),(1,p 0x2a5250448398314a)] [])
theorem t65748_ok : checkTreeNode 11 72 9 [7,5,1,8,0,4,0,3,0,2] [] [] t65748 = true := by
  decide +kernel
def t65747 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65747_ok : checkTreeNode 11 72 9 [7,5,1,0,0,4,0,3,0,2] [8] [] t65747 = true := by
  decide +kernel
def t65746 : CertTree := (.branch false t104611 [(3,t104612),(6,t104613),(8,t104614)])
theorem t65746_ok : checkTreeNode 11 72 9 [5,7,1,0,6,4,0,3,0,2] [] [] t65746 = true := by
  dsimp only [t65746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104611_ok,t104612_ok,t104613_ok,t104614_ok]
  decide +kernel
def t65745 : CertTree := (.conflictDup 0 2 7 9)
theorem t65745_ok : checkTreeNode 11 72 9 [5,6,1,0,0,4,0,3,8,2] [] [] t65745 = true := by
  decide +kernel
def t65744 : CertTree := (.conflictDup 0 2 6 8)
theorem t65744_ok : checkTreeNode 11 72 9 [5,6,1,0,0,4,8,3,0,2] [] [] t65744 = true := by
  decide +kernel
def t65743 : CertTree := (.conflictDup 0 3 4 6)
theorem t65743_ok : checkTreeNode 11 72 9 [5,6,1,0,8,4,0,3,0,2] [] [] t65743 = true := by
  decide +kernel
def t65742 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65742_ok : checkTreeNode 11 72 9 [5,6,1,8,0,4,0,3,0,2] [] [] t65742 = true := by
  decide +kernel
def t65741 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65741_ok : checkTreeNode 11 72 9 [5,6,1,0,0,4,0,3,0,2] [8] [] t65741 = true := by
  decide +kernel
def t65740 : CertTree := (.branch false t104606 [(1,t104607),(3,t104608),(5,t104609),(6,t104610)])
theorem t65740_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,0,3,5,2] [] [] t65740 = true := by
  dsimp only [t65740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104606_ok,t104607_ok,t104608_ok,t104609_ok,t104610_ok]
  decide +kernel
def t65739 : CertTree := (.advance 4 6 t104605)
theorem t65739_ok : checkTreeNode 11 72 9 [6,7,1,0,4,5,0,3,0,2] [] [] t65739 = true := by
  dsimp only [t65739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104605_ok]
  decide +kernel
def t65738 : CertTree := (.conflictDup 0 3 7 10)
theorem t65738_ok : checkTreeNode 11 72 9 [7,5,1,0,4,0,0,3,8,2] [] [] t65738 = true := by
  decide +kernel
def t65737 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(1428,p 0x94a4318c)] [])
theorem t65737_ok : checkTreeNode 11 72 9 [7,5,1,0,4,0,8,3,0,2] [] [] t65737 = true := by
  decide +kernel
def t65736 : CertTree := (.conflictDup 0 2 4 6)
theorem t65736_ok : checkTreeNode 11 72 9 [7,5,1,0,4,8,0,3,0,2] [] [] t65736 = true := by
  decide +kernel
def t65735 : CertTree := (.conflictDup 0 2 3 5)
theorem t65735_ok : checkTreeNode 11 72 9 [7,5,1,8,4,0,0,3,0,2] [] [] t65735 = true := by
  decide +kernel
def t65734 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65734_ok : checkTreeNode 11 72 9 [7,5,1,0,4,0,0,3,0,2] [8] [] t65734 = true := by
  decide +kernel
def t65733 : CertTree := (.branch false t104601 [(3,t104602),(6,t104603),(8,t104604)])
theorem t65733_ok : checkTreeNode 11 72 9 [5,7,1,0,4,6,0,3,0,2] [] [] t65733 = true := by
  dsimp only [t65733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104601_ok,t104602_ok,t104603_ok,t104604_ok]
  decide +kernel
def t65732 : CertTree := (.conflictDup 0 2 7 9)
theorem t65732_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,0,3,8,2] [] [] t65732 = true := by
  decide +kernel
def t65731 : CertTree := (.conflictDup 0 2 6 8)
theorem t65731_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,8,3,0,2] [] [] t65731 = true := by
  decide +kernel
def t65730 : CertTree := (.conflictDup 0 3 4 6)
theorem t65730_ok : checkTreeNode 11 72 9 [5,6,1,0,4,8,0,3,0,2] [] [] t65730 = true := by
  decide +kernel
def t65729 : CertTree := (.conflictDup 0 3 3 5)
theorem t65729_ok : checkTreeNode 11 72 9 [5,6,1,8,4,0,0,3,0,2] [] [] t65729 = true := by
  decide +kernel
def t65728 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65728_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,0,3,0,2] [8] [] t65728 = true := by
  decide +kernel
def t34771 : CertTree := (.advance 7 9 t65753)
theorem t34771_ok : checkTreeNode 11 72 8 [6,0,1,0,0,4,0,3,5,2] [] [] t34771 = true := by
  dsimp only [t34771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65753_ok]
  decide +kernel
def t34770 : CertTree := (.conflictDup 4 6 8 10)
theorem t34770_ok : checkTreeNode 11 72 8 [6,0,1,0,5,4,0,3,7,2] [] [] t34770 = true := by
  decide +kernel
def t34769 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t34769_ok : checkTreeNode 11 72 8 [6,0,1,0,5,4,7,3,0,2] [] [] t34769 = true := by
  decide +kernel
def t34768 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34768_ok : checkTreeNode 11 72 8 [6,0,1,7,5,4,0,3,0,2] [] [] t34768 = true := by
  decide +kernel
def t34767 : CertTree := (.advance 1 3 t65752)
theorem t34767_ok : checkTreeNode 11 72 8 [6,7,1,0,5,4,0,3,0,2] [] [] t34767 = true := by
  dsimp only [t34767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65752_ok]
  decide +kernel
def t34766 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34766_ok : checkTreeNode 11 72 8 [6,0,1,0,5,4,0,3,0,2] [7] [] t34766 = true := by
  decide +kernel
def t34765 : CertTree := (.dual 9 [(1,p 0x2239cc34b1483084107),(2,p 0x111ce61a4884187)] [])
theorem t34765_ok : checkTreeNode 11 72 8 [0,5,1,0,0,4,0,3,7,2] [] [] t34765 = true := by
  decide +kernel
def t34764 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f18830a410b),(2,p 0x54a4a0524e3cd1483084109),(2,p 0x54a4a068a4207),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t34764_ok : checkTreeNode 11 72 8 [0,5,1,0,0,4,7,3,0,2] [] [] t34764 = true := by
  decide +kernel
def t34763 : CertTree := (.dual 10000 [(714,p 0xa94941520e610728d18830a4109),(238,p 0x54a4a088e730b1483084107),(1191,p 0x2a52504473984884187)] [])
theorem t34763_ok : checkTreeNode 11 72 8 [0,5,1,0,7,4,0,3,0,2] [] [] t34763 = true := by
  decide +kernel
def t34762 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t34762_ok : checkTreeNode 11 72 8 [0,5,1,7,0,4,0,3,0,2] [] [] t34762 = true := by
  decide +kernel
def t34761 : CertTree := (.branch false t65747 [(3,t65748),(4,t65749),(6,t65750),(8,t65751)])
theorem t34761_ok : checkTreeNode 11 72 8 [7,5,1,0,0,4,0,3,0,2] [] [] t34761 = true := by
  dsimp only [t34761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65747_ok,t65748_ok,t65749_ok,t65750_ok,t65751_ok]
  decide +kernel
def t34760 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t34760_ok : checkTreeNode 11 72 8 [0,5,1,0,0,4,0,3,0,2] [7] [] t34760 = true := by
  decide +kernel
def t34759 : CertTree := (.conflictDup 5 7 7 10)
theorem t34759_ok : checkTreeNode 11 72 8 [5,0,1,0,0,4,7,3,6,2] [] [] t34759 = true := by
  decide +kernel
def t34758 : CertTree := (.conflictDup 4 6 7 10)
theorem t34758_ok : checkTreeNode 11 72 8 [5,0,1,0,7,4,0,3,6,2] [] [] t34758 = true := by
  decide +kernel
def t34757 : CertTree := (.conflictDup 2 4 8 10)
theorem t34757_ok : checkTreeNode 11 72 8 [5,0,1,7,0,4,0,3,6,2] [] [] t34757 = true := by
  decide +kernel
def t34756 : CertTree := (.conflictDup 1 3 8 10)
theorem t34756_ok : checkTreeNode 11 72 8 [5,7,1,0,0,4,0,3,6,2] [] [] t34756 = true := by
  decide +kernel
def t34755 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34755_ok : checkTreeNode 11 72 8 [5,0,1,0,0,4,0,3,6,2] [7] [] t34755 = true := by
  decide +kernel
def t34754 : CertTree := (.conflictDup 4 6 7 9)
theorem t34754_ok : checkTreeNode 11 72 8 [5,0,1,0,6,4,0,3,7,2] [] [] t34754 = true := by
  decide +kernel
def t34753 : CertTree := (.conflictDup 4 6 6 8)
theorem t34753_ok : checkTreeNode 11 72 8 [5,0,1,0,6,4,7,3,0,2] [] [] t34753 = true := by
  decide +kernel
def t34752 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34752_ok : checkTreeNode 11 72 8 [5,0,1,7,6,4,0,3,0,2] [] [] t34752 = true := by
  decide +kernel
def t34751 : CertTree := (.advance 1 3 t65746)
theorem t34751_ok : checkTreeNode 11 72 8 [5,7,1,0,6,4,0,3,0,2] [] [] t34751 = true := by
  dsimp only [t34751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65746_ok]
  decide +kernel
def t34750 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34750_ok : checkTreeNode 11 72 8 [5,0,1,0,6,4,0,3,0,2] [7] [] t34750 = true := by
  decide +kernel
def t34749 : CertTree := (.branch false t65741 [(3,t65742),(4,t65743),(6,t65744),(8,t65745)])
theorem t34749_ok : checkTreeNode 11 72 8 [5,6,1,0,0,4,0,3,0,2] [] [] t34749 = true := by
  dsimp only [t34749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65741_ok,t65742_ok,t65743_ok,t65744_ok,t65745_ok]
  decide +kernel
def t34748 : CertTree := (.advance 7 9 t65740)
theorem t34748_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,0,3,5,2] [] [] t34748 = true := by
  dsimp only [t34748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65740_ok]
  decide +kernel
def t34747 : CertTree := (.conflictDup 4 6 8 10)
theorem t34747_ok : checkTreeNode 11 72 8 [6,0,1,0,4,5,0,3,7,2] [] [] t34747 = true := by
  decide +kernel
def t34746 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t34746_ok : checkTreeNode 11 72 8 [6,0,1,0,4,5,7,3,0,2] [] [] t34746 = true := by
  decide +kernel
def t34745 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34745_ok : checkTreeNode 11 72 8 [6,0,1,7,4,5,0,3,0,2] [] [] t34745 = true := by
  decide +kernel
def t34744 : CertTree := (.advance 1 3 t65739)
theorem t34744_ok : checkTreeNode 11 72 8 [6,7,1,0,4,5,0,3,0,2] [] [] t34744 = true := by
  dsimp only [t34744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65739_ok]
  decide +kernel
def t34743 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34743_ok : checkTreeNode 11 72 8 [6,0,1,0,4,5,0,3,0,2] [7] [] t34743 = true := by
  decide +kernel
def t34742 : CertTree := (.dual 10001 [(741,p 0x2a88e628b14830a4107),(1111,p 0x2278c628b1483084107),(1481,p 0x1e68c6287)] [])
theorem t34742_ok : checkTreeNode 11 72 8 [0,5,1,0,4,0,0,3,7,2] [] [] t34742 = true := by
  decide +kernel
def t34741 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628d1483084109),(834,p 0xa94940a49c88e628b1483084107)] [])
theorem t34741_ok : checkTreeNode 11 72 8 [0,5,1,0,4,0,7,3,0,2] [] [] t34741 = true := by
  decide +kernel
def t34740 : CertTree := (.dual 9999 [(1111,p 0xa94941520e610728d18830a4109),(278,p 0x152928107387),(555,p 0x1529280e7387)] [])
theorem t34740_ok : checkTreeNode 11 72 8 [0,5,1,0,4,7,0,3,0,2] [] [] t34740 = true := by
  decide +kernel
def t34739 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t34739_ok : checkTreeNode 11 72 8 [0,5,1,7,4,0,0,3,0,2] [] [] t34739 = true := by
  decide +kernel
def t34738 : CertTree := (.branch false t65734 [(3,t65735),(5,t65736),(6,t65737),(8,t65738)])
theorem t34738_ok : checkTreeNode 11 72 8 [7,5,1,0,4,0,0,3,0,2] [] [] t34738 = true := by
  dsimp only [t34738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65734_ok,t65735_ok,t65736_ok,t65737_ok,t65738_ok]
  decide +kernel
def t34737 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t34737_ok : checkTreeNode 11 72 8 [0,5,1,0,4,0,0,3,0,2] [7] [] t34737 = true := by
  decide +kernel
def t34736 : CertTree := (.dual 11 [(1,p 0x88e628d1483122082),(1,p 0x88e628b14830e1882)] [])
theorem t34736_ok : checkTreeNode 11 72 8 [5,0,1,0,4,0,7,3,6,2] [] [] t34736 = true := by
  decide +kernel
def t34735 : CertTree := (.conflictDup 4 6 7 10)
theorem t34735_ok : checkTreeNode 11 72 8 [5,0,1,0,4,7,0,3,6,2] [] [] t34735 = true := by
  decide +kernel
def t34734 : CertTree := (.conflictDup 2 4 8 10)
theorem t34734_ok : checkTreeNode 11 72 8 [5,0,1,7,4,0,0,3,6,2] [] [] t34734 = true := by
  decide +kernel
def t34733 : CertTree := (.conflictDup 1 3 8 10)
theorem t34733_ok : checkTreeNode 11 72 8 [5,7,1,0,4,0,0,3,6,2] [] [] t34733 = true := by
  decide +kernel
def t34732 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34732_ok : checkTreeNode 11 72 8 [5,0,1,0,4,0,0,3,6,2] [7] [] t34732 = true := by
  decide +kernel
def t34731 : CertTree := (.conflictDup 4 6 7 9)
theorem t34731_ok : checkTreeNode 11 72 8 [5,0,1,0,4,6,0,3,7,2] [] [] t34731 = true := by
  decide +kernel
def t34730 : CertTree := (.conflictDup 4 6 6 8)
theorem t34730_ok : checkTreeNode 11 72 8 [5,0,1,0,4,6,7,3,0,2] [] [] t34730 = true := by
  decide +kernel
def t34729 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34729_ok : checkTreeNode 11 72 8 [5,0,1,7,4,6,0,3,0,2] [] [] t34729 = true := by
  decide +kernel
def t34728 : CertTree := (.advance 1 3 t65733)
theorem t34728_ok : checkTreeNode 11 72 8 [5,7,1,0,4,6,0,3,0,2] [] [] t34728 = true := by
  dsimp only [t34728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65733_ok]
  decide +kernel
def t34727 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34727_ok : checkTreeNode 11 72 8 [5,0,1,0,4,6,0,3,0,2] [7] [] t34727 = true := by
  decide +kernel
def t34726 : CertTree := (.branch false t65728 [(3,t65729),(5,t65730),(6,t65731),(8,t65732)])
theorem t34726_ok : checkTreeNode 11 72 8 [5,6,1,0,4,0,0,3,0,2] [] [] t34726 = true := by
  dsimp only [t34726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65728_ok,t65729_ok,t65730_ok,t65731_ok,t65732_ok]
  decide +kernel
def t15498 : CertTree := (.conflictDup 5 7 7 10)
theorem t15498_ok : checkTreeNode 11 72 7 [0,0,1,0,0,4,6,3,5,2] [] [] t15498 = true := by
  decide +kernel
def t15497 : CertTree := (.conflictDup 4 6 7 10)
theorem t15497_ok : checkTreeNode 11 72 7 [0,0,1,0,6,4,0,3,5,2] [] [] t15497 = true := by
  decide +kernel
def t15496 : CertTree := (.conflictDup 2 4 8 10)
theorem t15496_ok : checkTreeNode 11 72 7 [0,0,1,6,0,4,0,3,5,2] [] [] t15496 = true := by
  decide +kernel
def t15495 : CertTree := (.conflictDup 1 3 8 10)
theorem t15495_ok : checkTreeNode 11 72 7 [0,6,1,0,0,4,0,3,5,2] [] [] t15495 = true := by
  decide +kernel
def t15494 : CertTree := (.advance 8 10 t34771)
theorem t15494_ok : checkTreeNode 11 72 7 [6,0,1,0,0,4,0,3,5,2] [] [] t15494 = true := by
  dsimp only [t15494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34771_ok]
  decide +kernel
def t15493 : CertTree := (.dual 30 [(1,p 0x54a39889e31062cb),(2,p 0x54839879a2906249),(2,p 0xf1ce61a29081c7),(1,p 0x1ce7162108145),(9,p 0x3)] [])
theorem t15493_ok : checkTreeNode 11 72 7 [0,0,1,0,0,4,0,3,5,2] [6] [] t15493 = true := by
  decide +kernel
def t15492 : CertTree := (.conflictDup 4 6 7 9)
theorem t15492_ok : checkTreeNode 11 72 7 [0,0,1,0,5,4,0,3,6,2] [] [] t15492 = true := by
  decide +kernel
def t15491 : CertTree := (.conflictDup 4 6 6 8)
theorem t15491_ok : checkTreeNode 11 72 7 [0,0,1,0,5,4,6,3,0,2] [] [] t15491 = true := by
  decide +kernel
def t15490 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c82cb),(2,p 0x2a525054839839ca249),(2,p 0x1529281e39cc1c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t15490_ok : checkTreeNode 11 72 7 [0,0,1,6,5,4,0,3,0,2] [] [] t15490 = true := by
  decide +kernel
def t15489 : CertTree := (.dual 10002 [(682,p 0xa94941528e614728d18830c410b),(227,p 0xa94941520e610728d18830c410b),(455,p 0xa949405),(4545,p 0x3)] [])
theorem t15489_ok : checkTreeNode 11 72 7 [0,6,1,0,5,4,0,3,0,2] [] [] t15489 = true := by
  decide +kernel
def t15488 : CertTree := (.branch false t34766 [(1,t34767),(3,t34768),(6,t34769),(8,t34770)])
theorem t15488_ok : checkTreeNode 11 72 7 [6,0,1,0,5,4,0,3,0,2] [] [] t15488 = true := by
  dsimp only [t15488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34766_ok,t34767_ok,t34768_ok,t34769_ok,t34770_ok]
  decide +kernel
def t15487 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e31062cb),(2,p 0x1529282a41cc1ce51a2906249),(2,p 0x2a52503c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t15487_ok : checkTreeNode 11 72 7 [0,0,1,0,5,4,0,3,0,2] [6] [] t15487 = true := by
  decide +kernel
def t15486 : CertTree := (.branch false t34760 [(0,t34761),(3,t34762),(4,t34763),(6,t34764),(8,t34765)])
theorem t15486_ok : checkTreeNode 11 72 7 [0,5,1,0,0,4,0,3,0,2] [] [] t15486 = true := by
  dsimp only [t15486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34760_ok,t34761_ok,t34762_ok,t34763_ok,t34764_ok,t34765_ok]
  decide +kernel
def t15485 : CertTree := (.branch false t34755 [(1,t34756),(3,t34757),(4,t34758),(6,t34759)])
theorem t15485_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,0,3,6,2] [] [] t15485 = true := by
  dsimp only [t15485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34755_ok,t34756_ok,t34757_ok,t34758_ok,t34759_ok]
  decide +kernel
def t15484 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44d1883122082)] [])
theorem t15484_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,6,3,0,2] [] [] t15484 = true := by
  decide +kernel
def t15483 : CertTree := (.branch false t34750 [(1,t34751),(3,t34752),(6,t34753),(8,t34754)])
theorem t15483_ok : checkTreeNode 11 72 7 [5,0,1,0,6,4,0,3,0,2] [] [] t15483 = true := by
  dsimp only [t15483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34750_ok,t34751_ok,t34752_ok,t34753_ok,t34754_ok]
  decide +kernel
def t15482 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15482_ok : checkTreeNode 11 72 7 [5,0,1,6,0,4,0,3,0,2] [] [] t15482 = true := by
  decide +kernel
def t15481 : CertTree := (.advance 1 3 t34749)
theorem t15481_ok : checkTreeNode 11 72 7 [5,6,1,0,0,4,0,3,0,2] [] [] t15481 = true := by
  dsimp only [t15481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34749_ok]
  decide +kernel
def t15480 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t15480_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,0,3,0,2] [6] [] t15480 = true := by
  decide +kernel
def t15479 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t15479_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,6,3,5,2] [] [] t15479 = true := by
  decide +kernel
def t15478 : CertTree := (.conflictDup 4 6 7 10)
theorem t15478_ok : checkTreeNode 11 72 7 [0,0,1,0,4,6,0,3,5,2] [] [] t15478 = true := by
  decide +kernel
def t15477 : CertTree := (.conflictDup 2 4 8 10)
theorem t15477_ok : checkTreeNode 11 72 7 [0,0,1,6,4,0,0,3,5,2] [] [] t15477 = true := by
  decide +kernel
def t15476 : CertTree := (.conflictDup 1 3 8 10)
theorem t15476_ok : checkTreeNode 11 72 7 [0,6,1,0,4,0,0,3,5,2] [] [] t15476 = true := by
  decide +kernel
def t15475 : CertTree := (.advance 8 10 t34748)
theorem t15475_ok : checkTreeNode 11 72 7 [6,0,1,0,4,0,0,3,5,2] [] [] t15475 = true := by
  dsimp only [t15475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34748_ok]
  decide +kernel
def t15474 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t15474_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,0,3,5,2] [6] [] t15474 = true := by
  decide +kernel
def t15473 : CertTree := (.conflictDup 4 6 7 9)
theorem t15473_ok : checkTreeNode 11 72 7 [0,0,1,0,4,5,0,3,6,2] [] [] t15473 = true := by
  decide +kernel
def t15472 : CertTree := (.conflictDup 4 6 6 8)
theorem t15472_ok : checkTreeNode 11 72 7 [0,0,1,0,4,5,6,3,0,2] [] [] t15472 = true := by
  decide +kernel
def t15471 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c82cb),(2,p 0x2a525054839839ca249),(2,p 0x1529281e39cc1c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t15471_ok : checkTreeNode 11 72 7 [0,0,1,6,4,5,0,3,0,2] [] [] t15471 = true := by
  decide +kernel
def t15470 : CertTree := (.dual 10002 [(682,p 0xa94941528e614728d18830c410b),(227,p 0xa94941520e610728d18830c410b),(455,p 0xa949405),(4545,p 0x3)] [])
theorem t15470_ok : checkTreeNode 11 72 7 [0,6,1,0,4,5,0,3,0,2] [] [] t15470 = true := by
  decide +kernel
def t15469 : CertTree := (.branch false t34743 [(1,t34744),(3,t34745),(6,t34746),(8,t34747)])
theorem t15469_ok : checkTreeNode 11 72 7 [6,0,1,0,4,5,0,3,0,2] [] [] t15469 = true := by
  dsimp only [t15469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34743_ok,t34744_ok,t34745_ok,t34746_ok,t34747_ok]
  decide +kernel
def t15468 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e31062cb),(2,p 0x1529282a41cc1ce51a2906249),(2,p 0x2a52503c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t15468_ok : checkTreeNode 11 72 7 [0,0,1,0,4,5,0,3,0,2] [6] [] t15468 = true := by
  decide +kernel
def t15467 : CertTree := (.branch false t34737 [(0,t34738),(3,t34739),(5,t34740),(6,t34741),(8,t34742)])
theorem t15467_ok : checkTreeNode 11 72 7 [0,5,1,0,4,0,0,3,0,2] [] [] t15467 = true := by
  dsimp only [t15467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34737_ok,t34738_ok,t34739_ok,t34740_ok,t34741_ok,t34742_ok]
  decide +kernel
def t15466 : CertTree := (.branch false t34732 [(1,t34733),(3,t34734),(5,t34735),(6,t34736)])
theorem t15466_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,0,3,6,2] [] [] t15466 = true := by
  dsimp only [t15466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34732_ok,t34733_ok,t34734_ok,t34735_ok,t34736_ok]
  decide +kernel
def t15465 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t15465_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,6,3,0,2] [] [] t15465 = true := by
  decide +kernel
def t15464 : CertTree := (.branch false t34727 [(1,t34728),(3,t34729),(6,t34730),(8,t34731)])
theorem t15464_ok : checkTreeNode 11 72 7 [5,0,1,0,4,6,0,3,0,2] [] [] t15464 = true := by
  dsimp only [t15464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34727_ok,t34728_ok,t34729_ok,t34730_ok,t34731_ok]
  decide +kernel
def t15463 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t15463_ok : checkTreeNode 11 72 7 [5,0,1,6,4,0,0,3,0,2] [] [] t15463 = true := by
  decide +kernel
def t15462 : CertTree := (.advance 1 3 t34726)
theorem t15462_ok : checkTreeNode 11 72 7 [5,6,1,0,4,0,0,3,0,2] [] [] t15462 = true := by
  dsimp only [t15462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34726_ok]
  decide +kernel
def t15461 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t15461_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,0,3,0,2] [6] [] t15461 = true := by
  decide +kernel
def t5302 : CertTree := (.branch false t15493 [(0,t15494),(1,t15495),(3,t15496),(4,t15497),(6,t15498)])
theorem t5302_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,0,3,5,2] [] [] t5302 = true := by
  dsimp only [t5302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15493_ok,t15494_ok,t15495_ok,t15496_ok,t15497_ok,t15498_ok]
  decide +kernel
def t5301 : CertTree := (.dual 10001 [(435,p 0x15292814938a49889e31062cb),(326,p 0x15292814938a49889a2906249),(326,p 0xa94940a49c79a2906249),(326,p 0xa94940a49c79221061c7)] [])
theorem t5301_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,5,3,0,2] [] [] t5301 = true := by
  decide +kernel
def t5300 : CertTree := (.branch false t15487 [(0,t15488),(1,t15489),(3,t15490),(6,t15491),(8,t15492)])
theorem t5300_ok : checkTreeNode 11 72 6 [0,0,1,0,5,4,0,3,0,2] [] [] t5300 = true := by
  dsimp only [t5300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15487_ok,t15488_ok,t15489_ok,t15490_ok,t15491_ok,t15492_ok]
  decide +kernel
def t5299 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5299_ok : checkTreeNode 11 72 6 [0,0,1,5,0,4,0,3,0,2] [] [] t5299 = true := by
  decide +kernel
def t5298 : CertTree := (.advance 1 3 t15486)
theorem t5298_ok : checkTreeNode 11 72 6 [0,5,1,0,0,4,0,3,0,2] [] [] t5298 = true := by
  dsimp only [t5298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15486_ok]
  decide +kernel
def t5297 : CertTree := (.branch false t15480 [(1,t15481),(3,t15482),(4,t15483),(6,t15484),(8,t15485)])
theorem t5297_ok : checkTreeNode 11 72 6 [5,0,1,0,0,4,0,3,0,2] [] [] t5297 = true := by
  dsimp only [t5297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15480_ok,t15481_ok,t15482_ok,t15483_ok,t15484_ok,t15485_ok]
  decide +kernel
def t5296 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e31062cb),(2,p 0x2a525054839879a2906249),(2,p 0xa94940f1ce61a29081c7),(1,p 0x52521ce7162108145),(9,p 0x3)] [])
theorem t5296_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,0,3,0,2] [5] [] t5296 = true := by
  decide +kernel
def t5295 : CertTree := (.branch false t15474 [(0,t15475),(1,t15476),(3,t15477),(5,t15478),(6,t15479)])
theorem t5295_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,0,3,5,2] [] [] t5295 = true := by
  dsimp only [t5295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15474_ok,t15475_ok,t15476_ok,t15477_ok,t15478_ok,t15479_ok]
  decide +kernel
def t5294 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t5294_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,5,3,0,2] [] [] t5294 = true := by
  decide +kernel
def t5293 : CertTree := (.branch false t15468 [(0,t15469),(1,t15470),(3,t15471),(6,t15472),(8,t15473)])
theorem t5293_ok : checkTreeNode 11 72 6 [0,0,1,0,4,5,0,3,0,2] [] [] t5293 = true := by
  dsimp only [t5293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15468_ok,t15469_ok,t15470_ok,t15471_ok,t15472_ok,t15473_ok]
  decide +kernel
def t5292 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t5292_ok : checkTreeNode 11 72 6 [0,0,1,5,4,0,0,3,0,2] [] [] t5292 = true := by
  decide +kernel
def t5291 : CertTree := (.advance 1 3 t15467)
theorem t5291_ok : checkTreeNode 11 72 6 [0,5,1,0,4,0,0,3,0,2] [] [] t5291 = true := by
  dsimp only [t5291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15467_ok]
  decide +kernel
def t5290 : CertTree := (.branch false t15461 [(1,t15462),(3,t15463),(5,t15464),(6,t15465),(8,t15466)])
theorem t5290_ok : checkTreeNode 11 72 6 [5,0,1,0,4,0,0,3,0,2] [] [] t5290 = true := by
  dsimp only [t5290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15461_ok,t15462_ok,t15463_ok,t15464_ok,t15465_ok,t15466_ok]
  decide +kernel
def t5289 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t5289_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,0,3,0,2] [5] [] t5289 = true := by
  decide +kernel
def t1404 : CertTree := (.conflictDup 2 4 8 10)
theorem t1404_ok : checkTreeNode 11 72 5 [0,0,1,4,0,0,0,0,3,2] [] [] t1404 = true := by
  decide +kernel
def t1403 : CertTree := (.conflictDup 1 3 8 10)
theorem t1403_ok : checkTreeNode 11 72 5 [0,4,1,0,0,0,0,0,3,2] [] [] t1403 = true := by
  decide +kernel
def t1401 : CertTree := (.dual 30 [(1,p 0x2aaaa89e31062cb),(2,p 0x2aaa279a2906249),(2,p 0xa9e79a29081c7),(1,p 0x1e6962108145),(9,p 0x3)] [])
theorem t1401_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,0,0,3,2] [4] [] t1401 = true := by
  decide +kernel
def t1400 : CertTree := (.dual 10002 [(1429,p 0xaa26962906247),(1428,p 0x79a59221061c3),(2857,p 0x68a5283)] [])
theorem t1400_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,0,3,4,2] [] [] t1400 = true := by
  decide +kernel
def t1399 : CertTree := (.dual 10002 [(667,p 0x2a525029272289a29062c9),(333,p 0x2a52502927228962906249),(333,p 0x2a52502927227962906249),(334,p 0x2a525029272279221061c7)] [])
theorem t1399_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,4,3,0,2] [] [] t1399 = true := by
  decide +kernel
def t1398 : CertTree := (.branch false t5296 [(0,t5297),(1,t5298),(3,t5299),(4,t5300),(6,t5301),(8,t5302)])
theorem t1398_ok : checkTreeNode 11 72 5 [0,0,1,0,0,4,0,3,0,2] [] [] t1398 = true := by
  dsimp only [t1398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5296_ok,t5297_ok,t5298_ok,t5299_ok,t5300_ok,t5301_ok,t5302_ok]
  decide +kernel
def t1397 : CertTree := (.branch false t5289 [(0,t5290),(1,t5291),(3,t5292),(5,t5293),(6,t5294),(8,t5295)])
theorem t1397_ok : checkTreeNode 11 72 5 [0,0,1,0,4,0,0,3,0,2] [] [] t1397 = true := by
  dsimp only [t1397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5289_ok,t5290_ok,t5291_ok,t5292_ok,t5293_ok,t5294_ok,t5295_ok]
  decide +kernel
end Pure11L72
