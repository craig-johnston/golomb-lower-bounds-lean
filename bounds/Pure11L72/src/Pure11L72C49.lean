import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t184618 : CertTree := (.conflictDup 4 6 7 9)
theorem t184618_ok : checkTreeNode 11 72 13 [1,6,2,0,3,12,10,4,11,5] [] [] t184618 = true := by
  decide +kernel
def t184617 : CertTree := (.conflictDup 1 4 7 10)
theorem t184617_ok : checkTreeNode 11 72 13 [1,6,2,12,3,0,10,4,11,5] [] [] t184617 = true := by
  decide +kernel
def t184616 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184616_ok : checkTreeNode 11 72 13 [1,6,2,0,3,0,10,4,11,5] [12] [] t184616 = true := by
  decide +kernel
def t184615 : CertTree := (.conflictDup 6 8 8 10)
theorem t184615_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,12,4,11,5] [] [] t184615 = true := by
  decide +kernel
def t184614 : CertTree := (.conflictDup 1 4 7 10)
theorem t184614_ok : checkTreeNode 11 72 13 [1,6,2,12,3,10,0,4,11,5] [] [] t184614 = true := by
  decide +kernel
def t184613 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t184613_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,0,4,11,5] [12] [] t184613 = true := by
  decide +kernel
def t184612 : CertTree := (.conflictDup 5 7 7 10)
theorem t184612_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,11,4,12,5] [] [] t184612 = true := by
  decide +kernel
def t184611 : CertTree := (.conflictDup 3 5 6 8)
theorem t184611_ok : checkTreeNode 11 72 13 [1,6,2,12,3,10,11,4,0,5] [] [] t184611 = true := by
  decide +kernel
def t184610 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184610_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,11,4,0,5] [12] [] t184610 = true := by
  decide +kernel
def t152576 : CertTree := (.conflictDup 6 8 8 10)
theorem t152576_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,11,4,10,5] [] [] t152576 = true := by
  decide +kernel
def t152575 : CertTree := (.conflictDup 4 6 7 9)
theorem t152575_ok : checkTreeNode 11 72 12 [1,6,2,0,3,11,0,4,10,5] [] [] t152575 = true := by
  decide +kernel
def t152574 : CertTree := (.conflictDup 1 4 7 10)
theorem t152574_ok : checkTreeNode 11 72 12 [1,6,2,11,3,0,0,4,10,5] [] [] t152574 = true := by
  decide +kernel
def t152573 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t152573_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,0,4,10,5] [11] [] t152573 = true := by
  decide +kernel
def t152572 : CertTree := (.branch false t184616 [(3,t184617),(5,t184618)])
theorem t152572_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,10,4,11,5] [] [] t152572 = true := by
  dsimp only [t152572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184616_ok,t184617_ok,t184618_ok]
  decide +kernel
def t152571 : CertTree := (.conflictDup 4 6 6 8)
theorem t152571_ok : checkTreeNode 11 72 12 [1,6,2,0,3,11,10,4,0,5] [] [] t152571 = true := by
  decide +kernel
def t152570 : CertTree := (.conflictDup 3 5 6 8)
theorem t152570_ok : checkTreeNode 11 72 12 [1,6,2,11,3,0,10,4,0,5] [] [] t152570 = true := by
  decide +kernel
def t152569 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152569_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,10,4,0,5] [11] [] t152569 = true := by
  decide +kernel
def t152568 : CertTree := (.branch false t184613 [(3,t184614),(6,t184615)])
theorem t152568_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,0,4,11,5] [] [] t152568 = true := by
  dsimp only [t152568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184613_ok,t184614_ok,t184615_ok]
  decide +kernel
def t152567 : CertTree := (.branch false t184610 [(3,t184611),(8,t184612)])
theorem t152567_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,11,4,0,5] [] [] t152567 = true := by
  dsimp only [t152567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184610_ok,t184611_ok,t184612_ok]
  decide +kernel
def t152566 : CertTree := (.conflictDup 2 4 4 6)
theorem t152566_ok : checkTreeNode 11 72 12 [1,6,2,11,3,10,0,4,0,5] [] [] t152566 = true := by
  decide +kernel
def t152565 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152565_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,0,4,0,5] [11] [] t152565 = true := by
  decide +kernel
def t114470 : CertTree := (.branch false t152573 [(3,t152574),(5,t152575),(6,t152576)])
theorem t114470_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,0,4,10,5] [] [] t114470 = true := by
  dsimp only [t114470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152573_ok,t152574_ok,t152575_ok,t152576_ok]
  decide +kernel
def t114469 : CertTree := (.branch false t152569 [(3,t152570),(5,t152571),(8,t152572)])
theorem t114469_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,10,4,0,5] [] [] t114469 = true := by
  dsimp only [t114469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152569_ok,t152570_ok,t152571_ok,t152572_ok]
  decide +kernel
def t114468 : CertTree := (.branch false t152565 [(3,t152566),(6,t152567),(8,t152568)])
theorem t114468_ok : checkTreeNode 11 72 11 [1,6,2,0,3,10,0,4,0,5] [] [] t114468 = true := by
  dsimp only [t114468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152565_ok,t152566_ok,t152567_ok,t152568_ok]
  decide +kernel
def t114467 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t114467_ok : checkTreeNode 11 72 11 [1,6,2,10,3,0,0,4,0,5] [] [] t114467 = true := by
  decide +kernel
def t114466 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t114466_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,0,4,0,5] [10] [] t114466 = true := by
  decide +kernel
def t75630 : CertTree := (.conflictDup 4 7 7 10)
theorem t75630_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,9,7,4,6] [] [] t75630 = true := by
  decide +kernel
def t75629 : CertTree := (.conflictDup 3 6 7 10)
theorem t75629_ok : checkTreeNode 11 72 10 [1,0,2,9,3,5,0,7,4,6] [] [] t75629 = true := by
  decide +kernel
def t75628 : CertTree := (.conflictDup 0 2 8 10)
theorem t75628_ok : checkTreeNode 11 72 10 [1,9,2,0,3,5,0,7,4,6] [] [] t75628 = true := by
  decide +kernel
def t75627 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75627_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,0,7,4,6] [9] [] t75627 = true := by
  decide +kernel
def t75626 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t75626_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,7,9,4,6] [] [] t75626 = true := by
  decide +kernel
def t75625 : CertTree := (.conflictDup 3 5 5 7)
theorem t75625_ok : checkTreeNode 11 72 10 [1,0,2,9,3,5,7,0,4,6] [] [] t75625 = true := by
  decide +kernel
def t75624 : CertTree := (.conflictDup 0 2 8 10)
theorem t75624_ok : checkTreeNode 11 72 10 [1,9,2,0,3,5,7,0,4,6] [] [] t75624 = true := by
  decide +kernel
def t75623 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75623_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,7,0,4,6] [9] [] t75623 = true := by
  decide +kernel
def t75622 : CertTree := (.conflictDup 4 7 7 10)
theorem t75622_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,9,6,4,7] [] [] t75622 = true := by
  decide +kernel
def t75621 : CertTree := (.conflictDup 2 4 8 10)
theorem t75621_ok : checkTreeNode 11 72 10 [1,0,2,9,3,5,0,6,4,7] [] [] t75621 = true := by
  decide +kernel
def t75620 : CertTree := (.conflictDup 1 3 8 10)
theorem t75620_ok : checkTreeNode 11 72 10 [1,9,2,0,3,5,0,6,4,7] [] [] t75620 = true := by
  decide +kernel
def t75619 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75619_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,0,6,4,7] [9] [] t75619 = true := by
  decide +kernel
def t75618 : CertTree := (.branch false t114466 [(3,t114467),(5,t114468),(6,t114469),(8,t114470)])
theorem t75618_ok : checkTreeNode 11 72 10 [1,6,2,0,3,0,0,4,0,5] [] [] t75618 = true := by
  dsimp only [t75618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114466_ok,t114467_ok,t114468_ok,t114469_ok,t114470_ok]
  decide +kernel
def t75617 : CertTree := (.conflictDup 6 8 8 10)
theorem t75617_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,9,4,7,6] [] [] t75617 = true := by
  decide +kernel
def t75616 : CertTree := (.conflictDup 3 6 7 10)
theorem t75616_ok : checkTreeNode 11 72 10 [1,0,2,9,3,5,0,4,7,6] [] [] t75616 = true := by
  decide +kernel
def t75615 : CertTree := (.conflictDup 1 3 7 9)
theorem t75615_ok : checkTreeNode 11 72 10 [1,9,2,0,3,5,0,4,7,6] [] [] t75615 = true := by
  decide +kernel
def t75614 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75614_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,0,4,7,6] [9] [] t75614 = true := by
  decide +kernel
def t75613 : CertTree := (.conflictDup 6 8 8 10)
theorem t75613_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,9,4,6,7] [] [] t75613 = true := by
  decide +kernel
def t75612 : CertTree := (.conflictDup 3 6 7 10)
theorem t75612_ok : checkTreeNode 11 72 10 [1,0,2,9,3,5,0,4,6,7] [] [] t75612 = true := by
  decide +kernel
def t75611 : CertTree := (.conflictDup 0 2 7 9)
theorem t75611_ok : checkTreeNode 11 72 10 [1,9,2,0,3,5,0,4,6,7] [] [] t75611 = true := by
  decide +kernel
def t75610 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75610_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,0,4,6,7] [9] [] t75610 = true := by
  decide +kernel
def t42679 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t42679_ok : checkTreeNode 11 72 9 [1,0,2,0,3,7,6,8,4,5] [] [] t42679 = true := by
  decide +kernel
def t42678 : CertTree := (.conflictDup 2 5 5 7)
theorem t42678_ok : checkTreeNode 11 72 9 [1,0,2,8,3,7,6,0,4,5] [] [] t42678 = true := by
  decide +kernel
def t42677 : CertTree := (.conflictDup 0 2 8 10)
theorem t42677_ok : checkTreeNode 11 72 9 [1,8,2,0,3,7,6,0,4,5] [] [] t42677 = true := by
  decide +kernel
def t42676 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42676_ok : checkTreeNode 11 72 9 [1,0,2,0,3,7,6,0,4,5] [8] [] t42676 = true := by
  decide +kernel
def t42675 : CertTree := (.branch false t75627 [(1,t75628),(3,t75629),(6,t75630)])
theorem t42675_ok : checkTreeNode 11 72 9 [1,0,2,0,3,5,0,7,4,6] [] [] t42675 = true := by
  dsimp only [t42675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75627_ok,t75628_ok,t75629_ok,t75630_ok]
  decide +kernel
def t42674 : CertTree := (.branch false t75623 [(1,t75624),(3,t75625),(7,t75626)])
theorem t42674_ok : checkTreeNode 11 72 9 [1,0,2,0,3,5,7,0,4,6] [] [] t42674 = true := by
  dsimp only [t42674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75623_ok,t75624_ok,t75625_ok,t75626_ok]
  decide +kernel
def t42673 : CertTree := (.branch false t75619 [(1,t75620),(3,t75621),(6,t75622)])
theorem t42673_ok : checkTreeNode 11 72 9 [1,0,2,0,3,5,0,6,4,7] [] [] t42673 = true := by
  dsimp only [t42673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75619_ok,t75620_ok,t75621_ok,t75622_ok]
  decide +kernel
def t42672 : CertTree := (.conflictDup 6 8 8 10)
theorem t42672_ok : checkTreeNode 11 72 9 [1,0,2,0,3,6,8,4,7,5] [] [] t42672 = true := by
  decide +kernel
def t42671 : CertTree := (.conflictDup 3 5 7 9)
theorem t42671_ok : checkTreeNode 11 72 9 [1,0,2,8,3,6,0,4,7,5] [] [] t42671 = true := by
  decide +kernel
def t42670 : CertTree := (.conflictDup 0 3 7 9)
theorem t42670_ok : checkTreeNode 11 72 9 [1,8,2,0,3,6,0,4,7,5] [] [] t42670 = true := by
  decide +kernel
def t42669 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42669_ok : checkTreeNode 11 72 9 [1,0,2,0,3,6,0,4,7,5] [8] [] t42669 = true := by
  decide +kernel
def t42668 : CertTree := (.advance 0 3 t75618)
theorem t42668_ok : checkTreeNode 11 72 9 [1,6,2,0,3,0,0,4,0,5] [] [] t42668 = true := by
  dsimp only [t42668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75618_ok]
  decide +kernel
def t42667 : CertTree := (.conflictDup 5 7 7 10)
theorem t42667_ok : checkTreeNode 11 72 9 [1,0,2,0,3,7,8,4,5,6] [] [] t42667 = true := by
  decide +kernel
def t42666 : CertTree := (.conflictDup 3 5 8 10)
theorem t42666_ok : checkTreeNode 11 72 9 [1,0,2,8,3,7,0,4,5,6] [] [] t42666 = true := by
  decide +kernel
def t42665 : CertTree := (.conflictDup 0 3 8 10)
theorem t42665_ok : checkTreeNode 11 72 9 [1,8,2,0,3,7,0,4,5,6] [] [] t42665 = true := by
  decide +kernel
def t42664 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42664_ok : checkTreeNode 11 72 9 [1,0,2,0,3,7,0,4,5,6] [8] [] t42664 = true := by
  decide +kernel
def t42663 : CertTree := (.branch false t75614 [(1,t75615),(3,t75616),(6,t75617)])
theorem t42663_ok : checkTreeNode 11 72 9 [1,0,2,0,3,5,0,4,7,6] [] [] t42663 = true := by
  dsimp only [t42663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75614_ok,t75615_ok,t75616_ok,t75617_ok]
  decide +kernel
def t42662 : CertTree := (.branch false t75610 [(1,t75611),(3,t75612),(6,t75613)])
theorem t42662_ok : checkTreeNode 11 72 9 [1,0,2,0,3,5,0,4,6,7] [] [] t42662 = true := by
  dsimp only [t42662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75610_ok,t75611_ok,t75612_ok,t75613_ok]
  decide +kernel
def t20354 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t20354_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,7,6,4,5] [] [] t20354 = true := by
  decide +kernel
def t20353 : CertTree := (.conflictDup 4 6 7 9)
theorem t20353_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,0,6,4,5] [] [] t20353 = true := by
  decide +kernel
def t20352 : CertTree := (.conflictDup 2 4 8 10)
theorem t20352_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,0,6,4,5] [] [] t20352 = true := by
  decide +kernel
def t20351 : CertTree := (.conflictDup 1 3 8 10)
theorem t20351_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,0,6,4,5] [] [] t20351 = true := by
  decide +kernel
def t20350 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20350_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,0,6,4,5] [7] [] t20350 = true := by
  decide +kernel
def t20349 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t20349_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,6,7,4,5] [] [] t20349 = true := by
  decide +kernel
def t20348 : CertTree := (.branch false t42676 [(1,t42677),(3,t42678),(7,t42679)])
theorem t20348_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,6,0,4,5] [] [] t20348 = true := by
  dsimp only [t20348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42676_ok,t42677_ok,t42678_ok,t42679_ok]
  decide +kernel
def t20347 : CertTree := (.conflictDup 2 4 8 10)
theorem t20347_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,6,0,4,5] [] [] t20347 = true := by
  decide +kernel
def t20346 : CertTree := (.conflictDup 1 3 8 10)
theorem t20346_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,6,0,4,5] [] [] t20346 = true := by
  decide +kernel
def t20345 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20345_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,6,0,4,5] [7] [] t20345 = true := by
  decide +kernel
def t20344 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t20344_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,7,5,4,6] [] [] t20344 = true := by
  decide +kernel
def t20343 : CertTree := (.conflictDup 4 6 8 10)
theorem t20343_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,0,5,4,6] [] [] t20343 = true := by
  decide +kernel
def t20342 : CertTree := (.conflictDup 3 5 8 10)
theorem t20342_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,0,5,4,6] [] [] t20342 = true := by
  decide +kernel
def t20341 : CertTree := (.conflictDup 0 3 8 10)
theorem t20341_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,0,5,4,6] [] [] t20341 = true := by
  decide +kernel
def t20340 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20340_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,0,5,4,6] [7] [] t20340 = true := by
  decide +kernel
def t20339 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t20339_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,5,7,4,6] [] [] t20339 = true := by
  decide +kernel
def t20338 : CertTree := (.conflictDup 4 6 8 10)
theorem t20338_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,5,0,4,6] [] [] t20338 = true := by
  decide +kernel
def t20337 : CertTree := (.conflictDup 3 5 8 10)
theorem t20337_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,5,0,4,6] [] [] t20337 = true := by
  decide +kernel
def t20336 : CertTree := (.conflictDup 0 3 8 10)
theorem t20336_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,5,0,4,6] [] [] t20336 = true := by
  decide +kernel
def t20335 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20335_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,5,0,4,6] [7] [] t20335 = true := by
  decide +kernel
def t20334 : CertTree := (.advance 4 6 t42675)
theorem t20334_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,7,4,6] [] [] t20334 = true := by
  dsimp only [t20334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42675_ok]
  decide +kernel
def t20333 : CertTree := (.advance 4 6 t42674)
theorem t20333_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,7,0,4,6] [] [] t20333 = true := by
  dsimp only [t20333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42674_ok]
  decide +kernel
def t20332 : CertTree := (.conflictDup 3 5 8 10)
theorem t20332_ok : checkTreeNode 11 72 8 [1,0,2,7,3,5,0,0,4,6] [] [] t20332 = true := by
  decide +kernel
def t20331 : CertTree := (.conflictDup 0 3 8 10)
theorem t20331_ok : checkTreeNode 11 72 8 [1,7,2,0,3,5,0,0,4,6] [] [] t20331 = true := by
  decide +kernel
def t20330 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t20330_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,0,4,6] [7] [] t20330 = true := by
  decide +kernel
def t20329 : CertTree := (.advance 4 6 t42673)
theorem t20329_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,6,4,7] [] [] t20329 = true := by
  dsimp only [t20329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42673_ok]
  decide +kernel
def t20328 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20328_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,7,6,4,0] [] [] t20328 = true := by
  decide +kernel
def t20327 : CertTree := (.conflictDup 3 5 7 9)
theorem t20327_ok : checkTreeNode 11 72 8 [1,0,2,7,3,5,0,6,4,0] [] [] t20327 = true := by
  decide +kernel
def t20326 : CertTree := (.conflictDup 0 3 7 9)
theorem t20326_ok : checkTreeNode 11 72 8 [1,7,2,0,3,5,0,6,4,0] [] [] t20326 = true := by
  decide +kernel
def t20325 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t20325_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,6,4,0] [7] [] t20325 = true := by
  decide +kernel
def t20324 : CertTree := (.conflictDup 6 8 8 10)
theorem t20324_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,7,4,6,5] [] [] t20324 = true := by
  decide +kernel
def t20323 : CertTree := (.conflictDup 4 6 7 9)
theorem t20323_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,0,4,6,5] [] [] t20323 = true := by
  decide +kernel
def t20322 : CertTree := (.conflictDup 3 5 7 9)
theorem t20322_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,0,4,6,5] [] [] t20322 = true := by
  decide +kernel
def t20321 : CertTree := (.conflictDup 0 3 7 9)
theorem t20321_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,0,4,6,5] [] [] t20321 = true := by
  decide +kernel
def t20320 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20320_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,0,4,6,5] [7] [] t20320 = true := by
  decide +kernel
def t20319 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t20319_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,6,4,7,5] [] [] t20319 = true := by
  decide +kernel
def t20318 : CertTree := (.conflictDup 4 6 6 8)
theorem t20318_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,6,4,0,5] [] [] t20318 = true := by
  decide +kernel
def t20317 : CertTree := (.conflictDup 3 5 6 8)
theorem t20317_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,6,4,0,5] [] [] t20317 = true := by
  decide +kernel
def t20316 : CertTree := (.conflictDup 0 3 6 8)
theorem t20316_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,6,4,0,5] [] [] t20316 = true := by
  decide +kernel
def t20315 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t20315_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,6,4,0,5] [7] [] t20315 = true := by
  decide +kernel
def t20314 : CertTree := (.branch false t42669 [(1,t42670),(3,t42671),(6,t42672)])
theorem t20314_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,0,4,7,5] [] [] t20314 = true := by
  dsimp only [t20314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42669_ok,t42670_ok,t42671_ok,t42672_ok]
  decide +kernel
def t20313 : CertTree := (.dual 5000 [(357,p 0x2a5250292714930f1883162882),(536,p 0x2a525014840e1882)] [])
theorem t20313_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,7,4,0,5] [] [] t20313 = true := by
  decide +kernel
def t20312 : CertTree := (.conflictDup 2 4 4 6)
theorem t20312_ok : checkTreeNode 11 72 8 [1,0,2,7,3,6,0,4,0,5] [] [] t20312 = true := by
  decide +kernel
def t20311 : CertTree := (.conflictDup 1 3 4 6)
theorem t20311_ok : checkTreeNode 11 72 8 [1,7,2,0,3,6,0,4,0,5] [] [] t20311 = true := by
  decide +kernel
def t20310 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20310_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,0,4,0,5] [7] [] t20310 = true := by
  decide +kernel
def t20309 : CertTree := (.advance 1 3 t42668)
theorem t20309_ok : checkTreeNode 11 72 8 [1,6,2,0,3,0,0,4,0,5] [] [] t20309 = true := by
  dsimp only [t20309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42668_ok]
  decide +kernel
def t20308 : CertTree := (.conflictDup 6 8 8 10)
theorem t20308_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,7,4,5,6] [] [] t20308 = true := by
  decide +kernel
def t20307 : CertTree := (.branch false t42664 [(1,t42665),(3,t42666),(6,t42667)])
theorem t20307_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,0,4,5,6] [] [] t20307 = true := by
  dsimp only [t20307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42664_ok,t42665_ok,t42666_ok,t42667_ok]
  decide +kernel
def t20306 : CertTree := (.conflictDup 2 4 7 9)
theorem t20306_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,0,4,5,6] [] [] t20306 = true := by
  decide +kernel
def t20305 : CertTree := (.conflictDup 1 3 7 9)
theorem t20305_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,0,4,5,6] [] [] t20305 = true := by
  decide +kernel
def t20304 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20304_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,0,4,5,6] [7] [] t20304 = true := by
  decide +kernel
def t20303 : CertTree := (.advance 4 6 t42663)
theorem t20303_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,4,7,6] [] [] t20303 = true := by
  dsimp only [t20303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42663_ok]
  decide +kernel
def t20302 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t20302_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,7,4,0,6] [] [] t20302 = true := by
  decide +kernel
def t20301 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t20301_ok : checkTreeNode 11 72 8 [1,0,2,7,3,5,0,4,0,6] [] [] t20301 = true := by
  decide +kernel
def t20300 : CertTree := (.conflictDup 0 2 4 6)
theorem t20300_ok : checkTreeNode 11 72 8 [1,7,2,0,3,5,0,4,0,6] [] [] t20300 = true := by
  decide +kernel
def t20299 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20299_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,4,0,6] [7] [] t20299 = true := by
  decide +kernel
def t20298 : CertTree := (.advance 4 6 t42662)
theorem t20298_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,4,6,7] [] [] t20298 = true := by
  dsimp only [t20298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42662_ok]
  decide +kernel
def t20297 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20297_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,7,4,6,0] [] [] t20297 = true := by
  decide +kernel
def t20296 : CertTree := (.conflictDup 3 5 7 9)
theorem t20296_ok : checkTreeNode 11 72 8 [1,0,2,7,3,5,0,4,6,0] [] [] t20296 = true := by
  decide +kernel
def t20295 : CertTree := (.conflictDup 0 3 7 9)
theorem t20295_ok : checkTreeNode 11 72 8 [1,7,2,0,3,5,0,4,6,0] [] [] t20295 = true := by
  decide +kernel
def t20294 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t20294_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,4,6,0] [7] [] t20294 = true := by
  decide +kernel
def t7291 : CertTree := (.branch false t20350 [(1,t20351),(3,t20352),(5,t20353),(6,t20354)])
theorem t7291_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,6,4,5] [] [] t7291 = true := by
  dsimp only [t7291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20350_ok,t20351_ok,t20352_ok,t20353_ok,t20354_ok]
  decide +kernel
def t7290 : CertTree := (.branch false t20345 [(1,t20346),(3,t20347),(5,t20348),(7,t20349)])
theorem t7290_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,6,0,4,5] [] [] t7290 = true := by
  dsimp only [t7290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20345_ok,t20346_ok,t20347_ok,t20348_ok,t20349_ok]
  decide +kernel
def t7289 : CertTree := (.conflictDup 4 6 8 10)
theorem t7289_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,0,0,4,5] [] [] t7289 = true := by
  decide +kernel
def t7288 : CertTree := (.conflictDup 3 5 8 10)
theorem t7288_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,0,0,4,5] [] [] t7288 = true := by
  decide +kernel
def t7287 : CertTree := (.conflictDup 0 3 8 10)
theorem t7287_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,0,0,4,5] [] [] t7287 = true := by
  decide +kernel
def t7286 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7286_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,0,4,5] [6] [] t7286 = true := by
  decide +kernel
def t7285 : CertTree := (.branch false t20340 [(1,t20341),(3,t20342),(5,t20343),(6,t20344)])
theorem t7285_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,5,4,6] [] [] t7285 = true := by
  dsimp only [t7285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20340_ok,t20341_ok,t20342_ok,t20343_ok,t20344_ok]
  decide +kernel
def t7284 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7284_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,6,5,4,0] [] [] t7284 = true := by
  decide +kernel
def t7283 : CertTree := (.conflictDup 4 6 7 9)
theorem t7283_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,0,5,4,0] [] [] t7283 = true := by
  decide +kernel
def t7282 : CertTree := (.conflictDup 3 5 7 9)
theorem t7282_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,0,5,4,0] [] [] t7282 = true := by
  decide +kernel
def t7281 : CertTree := (.conflictDup 0 3 7 9)
theorem t7281_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,0,5,4,0] [] [] t7281 = true := by
  decide +kernel
def t7280 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t7280_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,5,4,0] [6] [] t7280 = true := by
  decide +kernel
def t7279 : CertTree := (.branch false t20335 [(1,t20336),(3,t20337),(5,t20338),(7,t20339)])
theorem t7279_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,5,0,4,6] [] [] t7279 = true := by
  dsimp only [t7279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20335_ok,t20336_ok,t20337_ok,t20338_ok,t20339_ok]
  decide +kernel
def t7278 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7278_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,5,6,4,0] [] [] t7278 = true := by
  decide +kernel
def t7277 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t7277_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,5,0,4,0] [] [] t7277 = true := by
  decide +kernel
def t7276 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t7276_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,5,0,4,0] [] [] t7276 = true := by
  decide +kernel
def t7275 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906),(2,p 0x5294)] [])
theorem t7275_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,5,0,4,0] [] [] t7275 = true := by
  decide +kernel
def t7274 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t7274_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,5,0,4,0] [6] [] t7274 = true := by
  decide +kernel
def t7273 : CertTree := (.branch false t20330 [(1,t20331),(3,t20332),(6,t20333),(7,t20334)])
theorem t7273_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,0,4,6] [] [] t7273 = true := by
  dsimp only [t7273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20330_ok,t20331_ok,t20332_ok,t20333_ok,t20334_ok]
  decide +kernel
def t7272 : CertTree := (.branch false t20325 [(1,t20326),(3,t20327),(6,t20328),(9,t20329)])
theorem t7272_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,6,4,0] [] [] t7272 = true := by
  dsimp only [t7272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20325_ok,t20326_ok,t20327_ok,t20328_ok,t20329_ok]
  decide +kernel
def t7271 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t7271_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,6,0,4,0] [] [] t7271 = true := by
  decide +kernel
def t7270 : CertTree := (.conflictDup 2 4 4 6)
theorem t7270_ok : checkTreeNode 11 72 7 [1,0,2,6,3,5,0,0,4,0] [] [] t7270 = true := by
  decide +kernel
def t7269 : CertTree := (.conflictDup 1 3 4 6)
theorem t7269_ok : checkTreeNode 11 72 7 [1,6,2,0,3,5,0,0,4,0] [] [] t7269 = true := by
  decide +kernel
def t7268 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t7268_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,0,4,0] [6] [] t7268 = true := by
  decide +kernel
def t7267 : CertTree := (.branch false t20320 [(1,t20321),(3,t20322),(5,t20323),(6,t20324)])
theorem t7267_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,4,6,5] [] [] t7267 = true := by
  dsimp only [t7267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20320_ok,t20321_ok,t20322_ok,t20323_ok,t20324_ok]
  decide +kernel
def t7266 : CertTree := (.branch false t20315 [(1,t20316),(3,t20317),(5,t20318),(8,t20319)])
theorem t7266_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,6,4,0,5] [] [] t7266 = true := by
  dsimp only [t7266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20315_ok,t20316_ok,t20317_ok,t20318_ok,t20319_ok]
  decide +kernel
def t7265 : CertTree := (.branch false t20310 [(1,t20311),(3,t20312),(6,t20313),(8,t20314)])
theorem t7265_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,0,4,0,5] [] [] t7265 = true := by
  dsimp only [t7265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20310_ok,t20311_ok,t20312_ok,t20313_ok,t20314_ok]
  decide +kernel
def t7264 : CertTree := (.dual 10000 [(312,p 0xa949415548314398818c3162882),(938,p 0xa9494153c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t7264_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,0,4,0,5] [] [] t7264 = true := by
  decide +kernel
def t7263 : CertTree := (.advance 0 2 t20309)
theorem t7263_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,0,4,0,5] [] [] t7263 = true := by
  dsimp only [t7263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20309_ok]
  decide +kernel
def t7262 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t7262_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,4,0,5] [6] [] t7262 = true := by
  decide +kernel
def t7261 : CertTree := (.branch false t20304 [(1,t20305),(3,t20306),(5,t20307),(6,t20308)])
theorem t7261_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,4,5,6] [] [] t7261 = true := by
  dsimp only [t7261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20304_ok,t20305_ok,t20306_ok,t20307_ok,t20308_ok]
  decide +kernel
def t7260 : CertTree := (.dual 50 [(1,p 0x15294914a40a51ca94628d1883162882),(7,p 0xa94a48a52078e628b14830e1882),(3,p 0xa94a48a52068c628b14830e1882),(2,p 0x2a52923463141084)] [])
theorem t7260_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,6,4,5,0] [] [] t7260 = true := by
  decide +kernel
def t7259 : CertTree := (.conflictDup 4 6 7 9)
theorem t7259_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,0,4,5,0] [] [] t7259 = true := by
  decide +kernel
def t7258 : CertTree := (.conflictDup 3 5 7 9)
theorem t7258_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,0,4,5,0] [] [] t7258 = true := by
  decide +kernel
def t7257 : CertTree := (.conflictDup 0 3 7 9)
theorem t7257_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,0,4,5,0] [] [] t7257 = true := by
  decide +kernel
def t7256 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t7256_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,4,5,0] [6] [] t7256 = true := by
  decide +kernel
def t7255 : CertTree := (.branch false t20299 [(1,t20300),(3,t20301),(6,t20302),(8,t20303)])
theorem t7255_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,4,0,6] [] [] t7255 = true := by
  dsimp only [t7255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20299_ok,t20300_ok,t20301_ok,t20302_ok,t20303_ok]
  decide +kernel
def t7254 : CertTree := (.branch false t20294 [(1,t20295),(3,t20296),(6,t20297),(9,t20298)])
theorem t7254_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,4,6,0] [] [] t7254 = true := by
  dsimp only [t7254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20294_ok,t20295_ok,t20296_ok,t20297_ok,t20298_ok]
  decide +kernel
def t7253 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t7253_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,6,4,0,0] [] [] t7253 = true := by
  decide +kernel
def t7252 : CertTree := (.conflictDup 2 4 4 6)
theorem t7252_ok : checkTreeNode 11 72 7 [1,0,2,6,3,5,0,4,0,0] [] [] t7252 = true := by
  decide +kernel
def t7251 : CertTree := (.conflictDup 1 3 4 6)
theorem t7251_ok : checkTreeNode 11 72 7 [1,6,2,0,3,5,0,4,0,0] [] [] t7251 = true := by
  decide +kernel
def t7250 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t7250_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,4,0,0] [6] [] t7250 = true := by
  decide +kernel
def t2059 : CertTree := (.branch false t7286 [(1,t7287),(3,t7288),(5,t7289),(6,t7290),(7,t7291)])
theorem t2059_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,0,4,5] [] [] t2059 = true := by
  dsimp only [t2059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7286_ok,t7287_ok,t7288_ok,t7289_ok,t7290_ok,t7291_ok]
  decide +kernel
def t2058 : CertTree := (.branch false t7280 [(1,t7281),(3,t7282),(5,t7283),(6,t7284),(9,t7285)])
theorem t2058_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,5,4,0] [] [] t2058 = true := by
  dsimp only [t2058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7280_ok,t7281_ok,t7282_ok,t7283_ok,t7284_ok,t7285_ok]
  decide +kernel
def t2057 : CertTree := (.branch false t7274 [(1,t7275),(3,t7276),(5,t7277),(7,t7278),(9,t7279)])
theorem t2057_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,5,0,4,0] [] [] t2057 = true := by
  dsimp only [t2057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7274_ok,t7275_ok,t7276_ok,t7277_ok,t7278_ok,t7279_ok]
  decide +kernel
def t2056 : CertTree := (.branch false t7268 [(1,t7269),(3,t7270),(6,t7271),(7,t7272),(9,t7273)])
theorem t2056_ok : checkTreeNode 11 72 6 [1,0,2,0,3,5,0,0,4,0] [] [] t2056 = true := by
  dsimp only [t2056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7268_ok,t7269_ok,t7270_ok,t7271_ok,t7272_ok,t7273_ok]
  decide +kernel
def t2055 : CertTree := (.dual 8 [(1,p 0x2a52925553c7314398818c3162882),(1,p 0x1529492239ce)] [])
theorem t2055_ok : checkTreeNode 11 72 6 [1,0,2,5,3,0,0,0,4,0] [] [] t2055 = true := by
  decide +kernel
def t2054 : CertTree := (.dual 10 [(1,p 0x2a52925533c731468c41852082902),(4,p 0xa52889e318c),(1,p 0xa52839ce),(2,p 0x5294)] [])
theorem t2054_ok : checkTreeNode 11 72 6 [1,5,2,0,3,0,0,0,4,0] [] [] t2054 = true := by
  decide +kernel
def t2053 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t2053_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,0,4,0] [5] [] t2053 = true := by
  decide +kernel
def t2052 : CertTree := (.branch false t7262 [(1,t7263),(3,t7264),(5,t7265),(6,t7266),(8,t7267)])
theorem t2052_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,4,0,5] [] [] t2052 = true := by
  dsimp only [t2052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7262_ok,t7263_ok,t7264_ok,t7265_ok,t7266_ok,t7267_ok]
  decide +kernel
def t2051 : CertTree := (.branch false t7256 [(1,t7257),(3,t7258),(5,t7259),(6,t7260),(9,t7261)])
theorem t2051_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,4,5,0] [] [] t2051 = true := by
  dsimp only [t2051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7256_ok,t7257_ok,t7258_ok,t7259_ok,t7260_ok,t7261_ok]
  decide +kernel
def t2050 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t2050_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,5,4,0,0] [] [] t2050 = true := by
  decide +kernel
def t2049 : CertTree := (.branch false t7250 [(1,t7251),(3,t7252),(6,t7253),(8,t7254),(9,t7255)])
theorem t2049_ok : checkTreeNode 11 72 6 [1,0,2,0,3,5,0,4,0,0] [] [] t2049 = true := by
  dsimp only [t2049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7250_ok,t7251_ok,t7252_ok,t7253_ok,t7254_ok,t7255_ok]
  decide +kernel
def t2048 : CertTree := (.dual 10002 [(870,p 0x2aa9494154c8314418818c3162882),(144,p 0x1554a4a099a318a18c4162882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2048_ok : checkTreeNode 11 72 6 [1,0,2,5,3,0,0,4,0,0] [] [] t2048 = true := by
  decide +kernel
def t2047 : CertTree := (.dual 10 [(1,p 0x2aa9494133c731468c41852082902),(4,p 0x1525291e318c),(1,p 0x5494a439ce),(2,p 0x5294)] [])
theorem t2047_ok : checkTreeNode 11 72 6 [1,5,2,0,3,0,0,4,0,0] [] [] t2047 = true := by
  decide +kernel
def t2046 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t2046_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,4,0,0] [5] [] t2046 = true := by
  decide +kernel
def t406 : CertTree := (.branch false t2053 [(1,t2054),(3,t2055),(5,t2056),(6,t2057),(7,t2058),(9,t2059)])
theorem t406_ok : checkTreeNode 11 72 5 [1,0,2,0,3,0,0,0,4,0] [] [] t406 = true := by
  dsimp only [t406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2053_ok,t2054_ok,t2055_ok,t2056_ok,t2057_ok,t2058_ok,t2059_ok]
  decide +kernel
def t405 : CertTree := (.branch false t2046 [(1,t2047),(3,t2048),(5,t2049),(6,t2050),(8,t2051),(9,t2052)])
theorem t405_ok : checkTreeNode 11 72 5 [1,0,2,0,3,0,0,4,0,0] [] [] t405 = true := by
  dsimp only [t405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2046_ok,t2047_ok,t2048_ok,t2049_ok,t2050_ok,t2051_ok,t2052_ok]
  decide +kernel
end Pure11L72
