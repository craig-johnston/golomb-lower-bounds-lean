import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227712 : CertTree := (.conflictDup 3 6 7 10)
theorem t227712_ok : checkTreeNode 11 72 16 [4,1,13,11,9,3,7,15,2,6] [] [] t227712 = true := by
  decide +kernel
def t227711 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227711_ok : checkTreeNode 11 72 16 [4,1,13,11,9,3,7,0,2,6] [15] [] t227711 = true := by
  decide +kernel
def t227710 : CertTree := (.conflictDup 2 6 6 10)
theorem t227710_ok : checkTreeNode 11 72 16 [4,1,15,6,8,3,13,10,2,7] [] [] t227710 = true := by
  decide +kernel
def t227709 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227709_ok : checkTreeNode 11 72 16 [4,1,0,6,8,3,13,10,2,7] [15] [] t227709 = true := by
  decide +kernel
def t224345 : CertTree := (.branch false t227711 [(7,t227712)])
theorem t224345_ok : checkTreeNode 11 72 15 [4,1,13,11,9,3,7,0,2,6] [] [] t224345 = true := by
  dsimp only [t224345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227711_ok,t227712_ok]
  decide +kernel
def t224344 : CertTree := (.conflictDup 0 4 7 10)
theorem t224344_ok : checkTreeNode 11 72 15 [4,1,10,7,13,3,9,14,2,6] [] [] t224344 = true := by
  decide +kernel
def t224343 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224343_ok : checkTreeNode 11 72 15 [4,1,10,7,13,3,9,0,2,6] [14] [] t224343 = true := by
  decide +kernel
def t224342 : CertTree := (.branch false t227709 [(2,t227710)])
theorem t224342_ok : checkTreeNode 11 72 15 [4,1,0,6,8,3,13,10,2,7] [] [] t224342 = true := by
  dsimp only [t224342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227709_ok,t227710_ok]
  decide +kernel
def t216621 : CertTree := (.conflictDup 3 5 6 8)
theorem t216621_ok : checkTreeNode 11 72 14 [4,1,0,11,9,3,7,13,2,6] [] [] t216621 = true := by
  decide +kernel
def t216620 : CertTree := (.advance 1 3 t224345)
theorem t216620_ok : checkTreeNode 11 72 14 [4,1,13,11,9,3,7,0,2,6] [] [] t216620 = true := by
  dsimp only [t216620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224345_ok]
  decide +kernel
def t216619 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216619_ok : checkTreeNode 11 72 14 [4,1,0,11,9,3,7,0,2,6] [13] [] t216619 = true := by
  decide +kernel
def t216618 : CertTree := (.conflictDup 1 4 7 10)
theorem t216618_ok : checkTreeNode 11 72 14 [4,1,11,9,0,3,7,13,2,6] [] [] t216618 = true := by
  decide +kernel
def t216617 : CertTree := (.conflictDup 0 3 4 6)
theorem t216617_ok : checkTreeNode 11 72 14 [4,1,11,9,13,3,7,0,2,6] [] [] t216617 = true := by
  decide +kernel
def t216616 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216616_ok : checkTreeNode 11 72 14 [4,1,11,9,0,3,7,0,2,6] [13] [] t216616 = true := by
  decide +kernel
def t216615 : CertTree := (.conflictDup 3 6 6 8)
theorem t216615_ok : checkTreeNode 11 72 14 [4,1,0,12,7,3,13,9,2,6] [] [] t216615 = true := by
  decide +kernel
def t216614 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t216614_ok : checkTreeNode 11 72 14 [4,1,13,12,7,3,0,9,2,6] [] [] t216614 = true := by
  decide +kernel
def t216613 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216613_ok : checkTreeNode 11 72 14 [4,1,0,12,7,3,0,9,2,6] [13] [] t216613 = true := by
  decide +kernel
def t216612 : CertTree := (.conflictDup 3 6 7 10)
theorem t216612_ok : checkTreeNode 11 72 14 [4,1,0,11,7,3,9,13,2,6] [] [] t216612 = true := by
  decide +kernel
def t216611 : CertTree := (.conflictDup 0 3 3 5)
theorem t216611_ok : checkTreeNode 11 72 14 [4,1,13,11,7,3,9,0,2,6] [] [] t216611 = true := by
  decide +kernel
def t216610 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216610_ok : checkTreeNode 11 72 14 [4,1,0,11,7,3,9,0,2,6] [13] [] t216610 = true := by
  decide +kernel
def t216609 : CertTree := (.conflictDup 0 3 7 9)
theorem t216609_ok : checkTreeNode 11 72 14 [4,1,10,7,0,3,9,13,2,6] [] [] t216609 = true := by
  decide +kernel
def t216608 : CertTree := (.branch false t224343 [(7,t224344)])
theorem t216608_ok : checkTreeNode 11 72 14 [4,1,10,7,13,3,9,0,2,6] [] [] t216608 = true := by
  dsimp only [t216608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224343_ok,t224344_ok]
  decide +kernel
def t216607 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216607_ok : checkTreeNode 11 72 14 [4,1,10,7,0,3,9,0,2,6] [13] [] t216607 = true := by
  decide +kernel
def t216606 : CertTree := (.conflictDup 0 4 7 10)
theorem t216606_ok : checkTreeNode 11 72 14 [4,1,11,7,0,3,6,13,2,8] [] [] t216606 = true := by
  decide +kernel
def t216605 : CertTree := (.conflictDup 0 3 4 6)
theorem t216605_ok : checkTreeNode 11 72 14 [4,1,11,7,13,3,6,0,2,8] [] [] t216605 = true := by
  decide +kernel
def t216604 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216604_ok : checkTreeNode 11 72 14 [4,1,11,7,0,3,6,0,2,8] [13] [] t216604 = true := by
  decide +kernel
def t216603 : CertTree := (.advance 3 5 t224342)
theorem t216603_ok : checkTreeNode 11 72 14 [4,1,0,6,8,3,13,10,2,7] [] [] t216603 = true := by
  dsimp only [t216603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224342_ok]
  decide +kernel
def t216602 : CertTree := (.conflictDup 2 4 7 10)
theorem t216602_ok : checkTreeNode 11 72 14 [4,1,13,6,8,3,0,10,2,7] [] [] t216602 = true := by
  decide +kernel
def t216601 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216601_ok : checkTreeNode 11 72 14 [4,1,0,6,8,3,0,10,2,7] [13] [] t216601 = true := by
  decide +kernel
def t200656 : CertTree := (.conflictDup 5 7 7 10)
theorem t200656_ok : checkTreeNode 11 72 13 [4,1,0,10,11,3,12,7,2,6] [] [] t200656 = true := by
  decide +kernel
def t200655 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t200655_ok : checkTreeNode 11 72 13 [4,1,12,10,11,3,0,7,2,6] [] [] t200655 = true := by
  decide +kernel
def t200654 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200654_ok : checkTreeNode 11 72 13 [4,1,0,10,11,3,0,7,2,6] [12] [] t200654 = true := by
  decide +kernel
def t200653 : CertTree := (.branch false t216619 [(2,t216620),(7,t216621)])
theorem t200653_ok : checkTreeNode 11 72 13 [4,1,0,11,9,3,7,0,2,6] [] [] t200653 = true := by
  dsimp only [t200653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216619_ok,t216620_ok,t216621_ok]
  decide +kernel
def t200652 : CertTree := (.conflictDup 3 5 7 10)
theorem t200652_ok : checkTreeNode 11 72 13 [4,1,0,9,11,3,7,12,2,6] [] [] t200652 = true := by
  decide +kernel
def t200651 : CertTree := (.conflictDup 2 4 4 7)
theorem t200651_ok : checkTreeNode 11 72 13 [4,1,12,9,11,3,7,0,2,6] [] [] t200651 = true := by
  decide +kernel
def t200650 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200650_ok : checkTreeNode 11 72 13 [4,1,0,9,11,3,7,0,2,6] [12] [] t200650 = true := by
  decide +kernel
def t200649 : CertTree := (.branch false t216616 [(4,t216617),(7,t216618)])
theorem t200649_ok : checkTreeNode 11 72 13 [4,1,11,9,0,3,7,0,2,6] [] [] t200649 = true := by
  dsimp only [t200649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216616_ok,t216617_ok,t216618_ok]
  decide +kernel
def t200648 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t200648_ok : checkTreeNode 11 72 13 [4,1,0,0,7,3,12,9,2,6] [] [] t200648 = true := by
  decide +kernel
def t200647 : CertTree := (.branch false t216613 [(2,t216614),(6,t216615)])
theorem t200647_ok : checkTreeNode 11 72 13 [4,1,0,12,7,3,0,9,2,6] [] [] t200647 = true := by
  dsimp only [t200647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216613_ok,t216614_ok,t216615_ok]
  decide +kernel
def t200646 : CertTree := (.conflictDup 0 3 7 10)
theorem t200646_ok : checkTreeNode 11 72 13 [4,1,12,0,7,3,0,9,2,6] [] [] t200646 = true := by
  decide +kernel
def t200645 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t200645_ok : checkTreeNode 11 72 13 [4,1,0,0,7,3,0,9,2,6] [12] [] t200645 = true := by
  decide +kernel
def t200644 : CertTree := (.branch false t216610 [(2,t216611),(7,t216612)])
theorem t200644_ok : checkTreeNode 11 72 13 [4,1,0,11,7,3,9,0,2,6] [] [] t200644 = true := by
  dsimp only [t200644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216610_ok,t216611_ok,t216612_ok]
  decide +kernel
def t200643 : CertTree := (.conflictDup 5 7 7 9)
theorem t200643_ok : checkTreeNode 11 72 13 [4,1,0,9,7,3,11,12,2,6] [] [] t200643 = true := by
  decide +kernel
def t200642 : CertTree := (.conflictDup 2 4 4 7)
theorem t200642_ok : checkTreeNode 11 72 13 [4,1,12,9,7,3,11,0,2,6] [] [] t200642 = true := by
  decide +kernel
def t200641 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200641_ok : checkTreeNode 11 72 13 [4,1,0,9,7,3,11,0,2,6] [12] [] t200641 = true := by
  decide +kernel
def t200640 : CertTree := (.conflictDup 3 5 6 8)
theorem t200640_ok : checkTreeNode 11 72 13 [4,1,0,7,12,3,10,9,2,6] [] [] t200640 = true := by
  decide +kernel
def t200639 : CertTree := (.conflictDup 0 3 7 10)
theorem t200639_ok : checkTreeNode 11 72 13 [4,1,12,7,0,3,10,9,2,6] [] [] t200639 = true := by
  decide +kernel
def t200638 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200638_ok : checkTreeNode 11 72 13 [4,1,0,7,0,3,10,9,2,6] [12] [] t200638 = true := by
  decide +kernel
def t200637 : CertTree := (.branch false t216607 [(4,t216608),(7,t216609)])
theorem t200637_ok : checkTreeNode 11 72 13 [4,1,10,7,0,3,9,0,2,6] [] [] t200637 = true := by
  dsimp only [t200637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216607_ok,t216608_ok,t216609_ok]
  decide +kernel
def t200636 : CertTree := (.conflictDup 5 7 7 10)
theorem t200636_ok : checkTreeNode 11 72 13 [4,1,0,10,11,3,12,6,2,7] [] [] t200636 = true := by
  decide +kernel
def t200635 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t200635_ok : checkTreeNode 11 72 13 [4,1,12,10,11,3,0,6,2,7] [] [] t200635 = true := by
  decide +kernel
def t200634 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200634_ok : checkTreeNode 11 72 13 [4,1,0,10,11,3,0,6,2,7] [12] [] t200634 = true := by
  decide +kernel
def t200633 : CertTree := (.conflictDup 4 6 7 9)
theorem t200633_ok : checkTreeNode 11 72 13 [4,1,0,7,11,3,6,12,2,8] [] [] t200633 = true := by
  decide +kernel
def t200632 : CertTree := (.conflictDup 1 4 4 7)
theorem t200632_ok : checkTreeNode 11 72 13 [4,1,12,7,11,3,6,0,2,8] [] [] t200632 = true := by
  decide +kernel
def t200631 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200631_ok : checkTreeNode 11 72 13 [4,1,0,7,11,3,6,0,2,8] [12] [] t200631 = true := by
  decide +kernel
def t200630 : CertTree := (.branch false t216604 [(4,t216605),(7,t216606)])
theorem t200630_ok : checkTreeNode 11 72 13 [4,1,11,7,0,3,6,0,2,8] [] [] t200630 = true := by
  dsimp only [t200630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216604_ok,t216605_ok,t216606_ok]
  decide +kernel
def t200629 : CertTree := (.conflictDup 3 6 6 9)
theorem t200629_ok : checkTreeNode 11 72 13 [4,1,0,6,12,3,11,8,2,7] [] [] t200629 = true := by
  decide +kernel
def t200628 : CertTree := (.conflictDup 0 3 7 10)
theorem t200628_ok : checkTreeNode 11 72 13 [4,1,12,6,0,3,11,8,2,7] [] [] t200628 = true := by
  decide +kernel
def t200627 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200627_ok : checkTreeNode 11 72 13 [4,1,0,6,0,3,11,8,2,7] [12] [] t200627 = true := by
  decide +kernel
def t200626 : CertTree := (.conflictDup 4 7 7 10)
theorem t200626_ok : checkTreeNode 11 72 13 [4,1,0,6,10,3,8,12,2,7] [] [] t200626 = true := by
  decide +kernel
def t200625 : CertTree := (.conflictDup 1 3 4 6)
theorem t200625_ok : checkTreeNode 11 72 13 [4,1,12,6,10,3,8,0,2,7] [] [] t200625 = true := by
  decide +kernel
def t200624 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200624_ok : checkTreeNode 11 72 13 [4,1,0,6,10,3,8,0,2,7] [12] [] t200624 = true := by
  decide +kernel
def t200623 : CertTree := (.branch false t216601 [(2,t216602),(6,t216603)])
theorem t200623_ok : checkTreeNode 11 72 13 [4,1,0,6,8,3,0,10,2,7] [] [] t200623 = true := by
  dsimp only [t200623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216601_ok,t216602_ok,t216603_ok]
  decide +kernel
def t200622 : CertTree := (.conflictDup 4 7 7 10)
theorem t200622_ok : checkTreeNode 11 72 13 [4,1,0,6,8,3,10,12,2,7] [] [] t200622 = true := by
  decide +kernel
def t200621 : CertTree := (.conflictDup 1 3 5 7)
theorem t200621_ok : checkTreeNode 11 72 13 [4,1,12,6,8,3,10,0,2,7] [] [] t200621 = true := by
  decide +kernel
def t200620 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200620_ok : checkTreeNode 11 72 13 [4,1,0,6,8,3,10,0,2,7] [12] [] t200620 = true := by
  decide +kernel
def t173874 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t173874_ok : checkTreeNode 11 72 12 [4,1,0,10,0,3,11,7,2,6] [] [] t173874 = true := by
  decide +kernel
def t173873 : CertTree := (.branch false t200654 [(2,t200655),(6,t200656)])
theorem t173873_ok : checkTreeNode 11 72 12 [4,1,0,10,11,3,0,7,2,6] [] [] t173873 = true := by
  dsimp only [t173873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200654_ok,t200655_ok,t200656_ok]
  decide +kernel
def t173872 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t173872_ok : checkTreeNode 11 72 12 [4,1,11,10,0,3,0,7,2,6] [] [] t173872 = true := by
  decide +kernel
def t173871 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173871_ok : checkTreeNode 11 72 12 [4,1,0,10,0,3,0,7,2,6] [11] [] t173871 = true := by
  decide +kernel
def t173870 : CertTree := (.conflictDup 4 7 7 10)
theorem t173870_ok : checkTreeNode 11 72 12 [4,1,0,0,9,3,7,11,2,6] [] [] t173870 = true := by
  decide +kernel
def t173869 : CertTree := (.advance 4 6 t200653)
theorem t173869_ok : checkTreeNode 11 72 12 [4,1,0,11,9,3,7,0,2,6] [] [] t173869 = true := by
  dsimp only [t173869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200653_ok]
  decide +kernel
def t173868 : CertTree := (.conflictDup 1 3 4 6)
theorem t173868_ok : checkTreeNode 11 72 12 [4,1,11,0,9,3,7,0,2,6] [] [] t173868 = true := by
  decide +kernel
def t173867 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t173867_ok : checkTreeNode 11 72 12 [4,1,0,0,9,3,7,0,2,6] [11] [] t173867 = true := by
  decide +kernel
def t173866 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t173866_ok : checkTreeNode 11 72 12 [4,1,0,9,0,3,7,11,2,6] [] [] t173866 = true := by
  decide +kernel
def t173865 : CertTree := (.branch false t200650 [(2,t200651),(7,t200652)])
theorem t173865_ok : checkTreeNode 11 72 12 [4,1,0,9,11,3,7,0,2,6] [] [] t173865 = true := by
  dsimp only [t173865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200650_ok,t200651_ok,t200652_ok]
  decide +kernel
def t173864 : CertTree := (.advance 1 3 t200649)
theorem t173864_ok : checkTreeNode 11 72 12 [4,1,11,9,0,3,7,0,2,6] [] [] t173864 = true := by
  dsimp only [t173864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200649_ok]
  decide +kernel
def t173863 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t173863_ok : checkTreeNode 11 72 12 [4,1,0,9,0,3,7,0,2,6] [11] [] t173863 = true := by
  decide +kernel
def t173862 : CertTree := (.branch false t200645 [(2,t200646),(3,t200647),(6,t200648)])
theorem t173862_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,0,9,2,6] [] [] t173862 = true := by
  dsimp only [t173862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200645_ok,t200646_ok,t200647_ok,t200648_ok]
  decide +kernel
def t173861 : CertTree := (.conflictDup 4 7 7 10)
theorem t173861_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,9,11,2,6] [] [] t173861 = true := by
  decide +kernel
def t173860 : CertTree := (.advance 5 7 t200644)
theorem t173860_ok : checkTreeNode 11 72 12 [4,1,0,11,7,3,9,0,2,6] [] [] t173860 = true := by
  dsimp only [t173860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200644_ok]
  decide +kernel
def t173859 : CertTree := (.conflictDup 1 3 5 7)
theorem t173859_ok : checkTreeNode 11 72 12 [4,1,11,0,7,3,9,0,2,6] [] [] t173859 = true := by
  decide +kernel
def t173858 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t173858_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,9,0,2,6] [11] [] t173858 = true := by
  decide +kernel
def t173857 : CertTree := (.conflictDup 3 6 7 10)
theorem t173857_ok : checkTreeNode 11 72 12 [4,1,0,9,7,3,0,11,2,6] [] [] t173857 = true := by
  decide +kernel
def t173856 : CertTree := (.branch false t200641 [(2,t200642),(7,t200643)])
theorem t173856_ok : checkTreeNode 11 72 12 [4,1,0,9,7,3,11,0,2,6] [] [] t173856 = true := by
  dsimp only [t173856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200641_ok,t200642_ok,t200643_ok]
  decide +kernel
def t173855 : CertTree := (.conflictDup 0 3 3 5)
theorem t173855_ok : checkTreeNode 11 72 12 [4,1,11,9,7,3,0,0,2,6] [] [] t173855 = true := by
  decide +kernel
def t173854 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173854_ok : checkTreeNode 11 72 12 [4,1,0,9,7,3,0,0,2,6] [11] [] t173854 = true := by
  decide +kernel
def t173853 : CertTree := (.branch false t200638 [(2,t200639),(4,t200640)])
theorem t173853_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,10,9,2,6] [] [] t173853 = true := by
  dsimp only [t173853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200638_ok,t200639_ok,t200640_ok]
  decide +kernel
def t173852 : CertTree := (.conflictDup 4 6 7 9)
theorem t173852_ok : checkTreeNode 11 72 12 [4,1,0,7,10,3,9,11,2,6] [] [] t173852 = true := by
  decide +kernel
def t173851 : CertTree := (.conflictDup 1 3 5 7)
theorem t173851_ok : checkTreeNode 11 72 12 [4,1,11,7,10,3,9,0,2,6] [] [] t173851 = true := by
  decide +kernel
def t173850 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173850_ok : checkTreeNode 11 72 12 [4,1,0,7,10,3,9,0,2,6] [11] [] t173850 = true := by
  decide +kernel
def t173849 : CertTree := (.advance 5 7 t200637)
theorem t173849_ok : checkTreeNode 11 72 12 [4,1,10,7,0,3,9,0,2,6] [] [] t173849 = true := by
  dsimp only [t173849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200637_ok]
  decide +kernel
def t173848 : CertTree := (.conflictDup 3 6 7 10)
theorem t173848_ok : checkTreeNode 11 72 12 [4,1,0,7,9,3,10,11,2,6] [] [] t173848 = true := by
  decide +kernel
def t173847 : CertTree := (.conflictDup 1 3 4 6)
theorem t173847_ok : checkTreeNode 11 72 12 [4,1,11,7,9,3,10,0,2,6] [] [] t173847 = true := by
  decide +kernel
def t173846 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173846_ok : checkTreeNode 11 72 12 [4,1,0,7,9,3,10,0,2,6] [11] [] t173846 = true := by
  decide +kernel
def t173845 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t173845_ok : checkTreeNode 11 72 12 [4,1,0,10,0,3,11,6,2,7] [] [] t173845 = true := by
  decide +kernel
def t173844 : CertTree := (.branch false t200634 [(2,t200635),(6,t200636)])
theorem t173844_ok : checkTreeNode 11 72 12 [4,1,0,10,11,3,0,6,2,7] [] [] t173844 = true := by
  dsimp only [t173844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200634_ok,t200635_ok,t200636_ok]
  decide +kernel
def t173843 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t173843_ok : checkTreeNode 11 72 12 [4,1,11,10,0,3,0,6,2,7] [] [] t173843 = true := by
  decide +kernel
def t173842 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173842_ok : checkTreeNode 11 72 12 [4,1,0,10,0,3,0,6,2,7] [11] [] t173842 = true := by
  decide +kernel
def t173841 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t173841_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,6,11,2,8] [] [] t173841 = true := by
  decide +kernel
def t173840 : CertTree := (.branch false t200631 [(2,t200632),(7,t200633)])
theorem t173840_ok : checkTreeNode 11 72 12 [4,1,0,7,11,3,6,0,2,8] [] [] t173840 = true := by
  dsimp only [t173840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200631_ok,t200632_ok,t200633_ok]
  decide +kernel
def t173839 : CertTree := (.advance 1 3 t200630)
theorem t173839_ok : checkTreeNode 11 72 12 [4,1,11,7,0,3,6,0,2,8] [] [] t173839 = true := by
  dsimp only [t173839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200630_ok]
  decide +kernel
def t173838 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t173838_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,6,0,2,8] [11] [] t173838 = true := by
  decide +kernel
def t173837 : CertTree := (.branch false t200627 [(2,t200628),(4,t200629)])
theorem t173837_ok : checkTreeNode 11 72 12 [4,1,0,6,0,3,11,8,2,7] [] [] t173837 = true := by
  dsimp only [t173837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200627_ok,t200628_ok,t200629_ok]
  decide +kernel
def t173836 : CertTree := (.conflictDup 3 5 7 10)
theorem t173836_ok : checkTreeNode 11 72 12 [4,1,0,6,11,3,0,8,2,7] [] [] t173836 = true := by
  decide +kernel
def t173835 : CertTree := (.conflictDup 2 4 7 10)
theorem t173835_ok : checkTreeNode 11 72 12 [4,1,11,6,0,3,0,8,2,7] [] [] t173835 = true := by
  decide +kernel
def t173834 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173834_ok : checkTreeNode 11 72 12 [4,1,0,6,0,3,0,8,2,7] [11] [] t173834 = true := by
  decide +kernel
def t173833 : CertTree := (.branch false t200624 [(2,t200625),(7,t200626)])
theorem t173833_ok : checkTreeNode 11 72 12 [4,1,0,6,10,3,8,0,2,7] [] [] t173833 = true := by
  dsimp only [t173833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200624_ok,t200625_ok,t200626_ok]
  decide +kernel
def t173832 : CertTree := (.advance 7 9 t200623)
theorem t173832_ok : checkTreeNode 11 72 12 [4,1,0,6,8,3,0,10,2,7] [] [] t173832 = true := by
  dsimp only [t173832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200623_ok]
  decide +kernel
def t173831 : CertTree := (.branch false t200620 [(2,t200621),(7,t200622)])
theorem t173831_ok : checkTreeNode 11 72 12 [4,1,0,6,8,3,10,0,2,7] [] [] t173831 = true := by
  dsimp only [t173831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200620_ok,t200621_ok,t200622_ok]
  decide +kernel
def t173830 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t173830_ok : checkTreeNode 11 72 12 [4,1,0,6,0,3,11,7,2,8] [] [] t173830 = true := by
  decide +kernel
def t173829 : CertTree := (.conflictDup 3 5 7 10)
theorem t173829_ok : checkTreeNode 11 72 12 [4,1,0,6,11,3,0,7,2,8] [] [] t173829 = true := by
  decide +kernel
def t173828 : CertTree := (.conflictDup 2 4 7 10)
theorem t173828_ok : checkTreeNode 11 72 12 [4,1,11,6,0,3,0,7,2,8] [] [] t173828 = true := by
  decide +kernel
def t173827 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173827_ok : checkTreeNode 11 72 12 [4,1,0,6,0,3,0,7,2,8] [11] [] t173827 = true := by
  decide +kernel
def t139167 : CertTree := (.dual 9 [(1,p 0x3cb24418820c2),(1,p 0x34b1c318818c2),(2,p 0x162108)] [])
theorem t139167_ok : checkTreeNode 11 72 11 [4,1,0,0,0,3,10,7,2,6] [] [] t139167 = true := by
  decide +kernel
def t139166 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t139166_ok : checkTreeNode 11 72 11 [4,1,0,0,10,3,0,7,2,6] [] [] t139166 = true := by
  decide +kernel
def t139165 : CertTree := (.branch false t173871 [(2,t173872),(4,t173873),(6,t173874)])
theorem t139165_ok : checkTreeNode 11 72 11 [4,1,0,10,0,3,0,7,2,6] [] [] t139165 = true := by
  dsimp only [t139165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173871_ok,t173872_ok,t173873_ok,t173874_ok]
  decide +kernel
def t139164 : CertTree := (.conflictDup 0 3 7 10)
theorem t139164_ok : checkTreeNode 11 72 11 [4,1,10,0,0,3,0,7,2,6] [] [] t139164 = true := by
  decide +kernel
def t139163 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t139163_ok : checkTreeNode 11 72 11 [4,1,0,0,0,3,0,7,2,6] [10] [] t139163 = true := by
  decide +kernel
def t139162 : CertTree := (.branch false t173867 [(2,t173868),(3,t173869),(7,t173870)])
theorem t139162_ok : checkTreeNode 11 72 11 [4,1,0,0,9,3,7,0,2,6] [] [] t139162 = true := by
  dsimp only [t139162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173867_ok,t173868_ok,t173869_ok,t173870_ok]
  decide +kernel
def t139161 : CertTree := (.branch false t173863 [(2,t173864),(4,t173865),(7,t173866)])
theorem t139161_ok : checkTreeNode 11 72 11 [4,1,0,9,0,3,7,0,2,6] [] [] t139161 = true := by
  dsimp only [t139161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173863_ok,t173864_ok,t173865_ok,t173866_ok]
  decide +kernel
def t139160 : CertTree := (.advance 7 9 t173862)
theorem t139160_ok : checkTreeNode 11 72 11 [4,1,0,0,7,3,0,9,2,6] [] [] t139160 = true := by
  dsimp only [t139160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173862_ok]
  decide +kernel
def t139159 : CertTree := (.branch false t173858 [(2,t173859),(3,t173860),(7,t173861)])
theorem t139159_ok : checkTreeNode 11 72 11 [4,1,0,0,7,3,9,0,2,6] [] [] t139159 = true := by
  dsimp only [t139159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173858_ok,t173859_ok,t173860_ok,t173861_ok]
  decide +kernel
def t139158 : CertTree := (.branch false t173854 [(2,t173855),(6,t173856),(7,t173857)])
theorem t139158_ok : checkTreeNode 11 72 11 [4,1,0,9,7,3,0,0,2,6] [] [] t139158 = true := by
  dsimp only [t139158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173854_ok,t173855_ok,t173856_ok,t173857_ok]
  decide +kernel
def t139157 : CertTree := (.advance 7 9 t173853)
theorem t139157_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,10,9,2,6] [] [] t139157 = true := by
  dsimp only [t139157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173853_ok]
  decide +kernel
def t139156 : CertTree := (.conflictDup 3 5 7 10)
theorem t139156_ok : checkTreeNode 11 72 11 [4,1,0,7,10,3,0,9,2,6] [] [] t139156 = true := by
  decide +kernel
def t139155 : CertTree := (.conflictDup 2 4 7 10)
theorem t139155_ok : checkTreeNode 11 72 11 [4,1,10,7,0,3,0,9,2,6] [] [] t139155 = true := by
  decide +kernel
def t139154 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139154_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,0,9,2,6] [10] [] t139154 = true := by
  decide +kernel
def t139153 : CertTree := (.conflictDup 5 7 7 9)
theorem t139153_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,9,10,2,6] [] [] t139153 = true := by
  decide +kernel
def t139152 : CertTree := (.branch false t173850 [(2,t173851),(7,t173852)])
theorem t139152_ok : checkTreeNode 11 72 11 [4,1,0,7,10,3,9,0,2,6] [] [] t139152 = true := by
  dsimp only [t139152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173850_ok,t173851_ok,t173852_ok]
  decide +kernel
def t139151 : CertTree := (.advance 1 3 t173849)
theorem t139151_ok : checkTreeNode 11 72 11 [4,1,10,7,0,3,9,0,2,6] [] [] t139151 = true := by
  dsimp only [t139151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173849_ok]
  decide +kernel
def t139150 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139150_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,9,0,2,6] [10] [] t139150 = true := by
  decide +kernel
def t139149 : CertTree := (.conflictDup 4 6 7 9)
theorem t139149_ok : checkTreeNode 11 72 11 [4,1,0,7,9,3,0,10,2,6] [] [] t139149 = true := by
  decide +kernel
def t139148 : CertTree := (.branch false t173846 [(2,t173847),(7,t173848)])
theorem t139148_ok : checkTreeNode 11 72 11 [4,1,0,7,9,3,10,0,2,6] [] [] t139148 = true := by
  dsimp only [t139148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173846_ok,t173847_ok,t173848_ok]
  decide +kernel
def t139147 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t139147_ok : checkTreeNode 11 72 11 [4,1,10,7,9,3,0,0,2,6] [] [] t139147 = true := by
  decide +kernel
def t139146 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139146_ok : checkTreeNode 11 72 11 [4,1,0,7,9,3,0,0,2,6] [10] [] t139146 = true := by
  decide +kernel
def t139145 : CertTree := (.dual 9 [(1,p 0x3cb24418820c2),(1,p 0x34b1c318818c2),(2,p 0x162108)] [])
theorem t139145_ok : checkTreeNode 11 72 11 [4,1,0,0,0,3,10,6,2,7] [] [] t139145 = true := by
  decide +kernel
def t139144 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t139144_ok : checkTreeNode 11 72 11 [4,1,0,0,10,3,0,6,2,7] [] [] t139144 = true := by
  decide +kernel
def t139143 : CertTree := (.branch false t173842 [(2,t173843),(4,t173844),(6,t173845)])
theorem t139143_ok : checkTreeNode 11 72 11 [4,1,0,10,0,3,0,6,2,7] [] [] t139143 = true := by
  dsimp only [t139143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173842_ok,t173843_ok,t173844_ok,t173845_ok]
  decide +kernel
def t139142 : CertTree := (.conflictDup 0 3 7 10)
theorem t139142_ok : checkTreeNode 11 72 11 [4,1,10,0,0,3,0,6,2,7] [] [] t139142 = true := by
  decide +kernel
def t139141 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t139141_ok : checkTreeNode 11 72 11 [4,1,0,0,0,3,0,6,2,7] [10] [] t139141 = true := by
  decide +kernel
def t139140 : CertTree := (.branch false t173838 [(2,t173839),(4,t173840),(7,t173841)])
theorem t139140_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,6,0,2,8] [] [] t139140 = true := by
  dsimp only [t139140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173838_ok,t173839_ok,t173840_ok,t173841_ok]
  decide +kernel
def t139139 : CertTree := (.branch false t173834 [(2,t173835),(4,t173836),(6,t173837)])
theorem t139139_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,0,8,2,7] [] [] t139139 = true := by
  dsimp only [t139139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173834_ok,t173835_ok,t173836_ok,t173837_ok]
  decide +kernel
def t139138 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t139138_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,8,10,2,7] [] [] t139138 = true := by
  decide +kernel
def t139137 : CertTree := (.advance 5 7 t173833)
theorem t139137_ok : checkTreeNode 11 72 11 [4,1,0,6,10,3,8,0,2,7] [] [] t139137 = true := by
  dsimp only [t139137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173833_ok]
  decide +kernel
def t139136 : CertTree := (.conflictDup 1 3 5 7)
theorem t139136_ok : checkTreeNode 11 72 11 [4,1,10,6,0,3,8,0,2,7] [] [] t139136 = true := by
  decide +kernel
def t139135 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139135_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,8,0,2,7] [10] [] t139135 = true := by
  decide +kernel
def t139134 : CertTree := (.advance 4 6 t173832)
theorem t139134_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,0,10,2,7] [] [] t139134 = true := by
  dsimp only [t139134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173832_ok]
  decide +kernel
def t139133 : CertTree := (.advance 4 6 t173831)
theorem t139133_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,10,0,2,7] [] [] t139133 = true := by
  dsimp only [t139133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173831_ok]
  decide +kernel
def t139132 : CertTree := (.conflictDup 1 3 4 6)
theorem t139132_ok : checkTreeNode 11 72 11 [4,1,10,6,8,3,0,0,2,7] [] [] t139132 = true := by
  decide +kernel
def t139131 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139131_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,0,0,2,7] [10] [] t139131 = true := by
  decide +kernel
def t139130 : CertTree := (.branch false t173827 [(2,t173828),(4,t173829),(6,t173830)])
theorem t139130_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,0,7,2,8] [] [] t139130 = true := by
  dsimp only [t139130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173827_ok,t173828_ok,t173829_ok,t173830_ok]
  decide +kernel
def t100192 : CertTree := (.branch false t139163 [(2,t139164),(3,t139165),(4,t139166),(6,t139167)])
theorem t100192_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,0,7,2,6] [] [] t100192 = true := by
  dsimp only [t100192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139163_ok,t139164_ok,t139165_ok,t139166_ok,t139167_ok]
  decide +kernel
def t100191 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x3491c318818c2),(2,p 0x162108)] [])
theorem t100191_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,7,9,2,6] [] [] t100191 = true := by
  decide +kernel
def t100190 : CertTree := (.advance 5 7 t139162)
theorem t100190_ok : checkTreeNode 11 72 10 [4,1,0,0,9,3,7,0,2,6] [] [] t100190 = true := by
  dsimp only [t100190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139162_ok]
  decide +kernel
def t100189 : CertTree := (.advance 5 7 t139161)
theorem t100189_ok : checkTreeNode 11 72 10 [4,1,0,9,0,3,7,0,2,6] [] [] t100189 = true := by
  dsimp only [t100189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139161_ok]
  decide +kernel
def t100188 : CertTree := (.conflictDup 1 3 5 7)
theorem t100188_ok : checkTreeNode 11 72 10 [4,1,9,0,0,3,7,0,2,6] [] [] t100188 = true := by
  decide +kernel
def t100187 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t100187_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,7,0,2,6] [9] [] t100187 = true := by
  decide +kernel
def t100186 : CertTree := (.advance 4 6 t139160)
theorem t100186_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,0,9,2,6] [] [] t100186 = true := by
  dsimp only [t100186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139160_ok]
  decide +kernel
def t100185 : CertTree := (.advance 4 6 t139159)
theorem t100185_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,9,0,2,6] [] [] t100185 = true := by
  dsimp only [t100185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139159_ok]
  decide +kernel
def t100184 : CertTree := (.advance 4 6 t139158)
theorem t100184_ok : checkTreeNode 11 72 10 [4,1,0,9,7,3,0,0,2,6] [] [] t100184 = true := by
  dsimp only [t100184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139158_ok]
  decide +kernel
def t100183 : CertTree := (.conflictDup 1 3 4 6)
theorem t100183_ok : checkTreeNode 11 72 10 [4,1,9,0,7,3,0,0,2,6] [] [] t100183 = true := by
  decide +kernel
def t100182 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100182_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,0,0,2,6] [9] [] t100182 = true := by
  decide +kernel
def t100181 : CertTree := (.branch false t139154 [(2,t139155),(4,t139156),(6,t139157)])
theorem t100181_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,0,9,2,6] [] [] t100181 = true := by
  dsimp only [t100181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139154_ok,t139155_ok,t139156_ok,t139157_ok]
  decide +kernel
def t100180 : CertTree := (.branch false t139150 [(2,t139151),(4,t139152),(7,t139153)])
theorem t100180_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,9,0,2,6] [] [] t100180 = true := by
  dsimp only [t100180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139150_ok,t139151_ok,t139152_ok,t139153_ok]
  decide +kernel
def t100179 : CertTree := (.branch false t139146 [(2,t139147),(6,t139148),(7,t139149)])
theorem t100179_ok : checkTreeNode 11 72 10 [4,1,0,7,9,3,0,0,2,6] [] [] t100179 = true := by
  dsimp only [t100179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139146_ok,t139147_ok,t139148_ok,t139149_ok]
  decide +kernel
def t100178 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t100178_ok : checkTreeNode 11 72 10 [4,1,9,7,0,3,0,0,2,6] [] [] t100178 = true := by
  decide +kernel
def t100177 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100177_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,0,0,2,6] [9] [] t100177 = true := by
  decide +kernel
def t100176 : CertTree := (.branch false t139141 [(2,t139142),(3,t139143),(4,t139144),(6,t139145)])
theorem t100176_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,0,6,2,7] [] [] t100176 = true := by
  dsimp only [t100176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139141_ok,t139142_ok,t139143_ok,t139144_ok,t139145_ok]
  decide +kernel
def t100175 : CertTree := (.advance 8 10 t139140)
theorem t100175_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,6,0,2,8] [] [] t100175 = true := by
  dsimp only [t100175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139140_ok]
  decide +kernel
def t100174 : CertTree := (.advance 7 9 t139139)
theorem t100174_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,0,8,2,7] [] [] t100174 = true := by
  dsimp only [t100174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139139_ok]
  decide +kernel
def t100173 : CertTree := (.branch false t139135 [(2,t139136),(4,t139137),(7,t139138)])
theorem t100173_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,8,0,2,7] [] [] t100173 = true := by
  dsimp only [t100173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139135_ok,t139136_ok,t139137_ok,t139138_ok]
  decide +kernel
def t100172 : CertTree := (.branch false t139131 [(2,t139132),(6,t139133),(7,t139134)])
theorem t100172_ok : checkTreeNode 11 72 10 [4,1,0,6,8,3,0,0,2,7] [] [] t100172 = true := by
  dsimp only [t100172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139131_ok,t139132_ok,t139133_ok,t139134_ok]
  decide +kernel
def t100171 : CertTree := (.advance 8 10 t139130)
theorem t100171_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,0,7,2,8] [] [] t100171 = true := by
  dsimp only [t100171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139130_ok]
  decide +kernel
def t61826 : CertTree := (.advance 7 9 t100192)
theorem t61826_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,0,7,2,6] [] [] t61826 = true := by
  dsimp only [t61826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100192_ok]
  decide +kernel
def t61825 : CertTree := (.branch false t100187 [(2,t100188),(3,t100189),(4,t100190),(7,t100191)])
theorem t61825_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,7,0,2,6] [] [] t61825 = true := by
  dsimp only [t61825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100187_ok,t100188_ok,t100189_ok,t100190_ok,t100191_ok]
  decide +kernel
def t61824 : CertTree := (.branch false t100182 [(2,t100183),(3,t100184),(6,t100185),(7,t100186)])
theorem t61824_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,0,0,2,6] [] [] t61824 = true := by
  dsimp only [t61824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100182_ok,t100183_ok,t100184_ok,t100185_ok,t100186_ok]
  decide +kernel
def t61823 : CertTree := (.branch false t100177 [(2,t100178),(4,t100179),(6,t100180),(7,t100181)])
theorem t61823_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,0,0,2,6] [] [] t61823 = true := by
  dsimp only [t61823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100177_ok,t100178_ok,t100179_ok,t100180_ok,t100181_ok]
  decide +kernel
def t61822 : CertTree := (.advance 8 10 t100176)
theorem t61822_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,0,6,2,7] [] [] t61822 = true := by
  dsimp only [t61822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100176_ok]
  decide +kernel
def t61821 : CertTree := (.advance 5 7 t100175)
theorem t61821_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,6,0,2,8] [] [] t61821 = true := by
  dsimp only [t61821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100175_ok]
  decide +kernel
def t61820 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61820_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,6,8,2,0] [] [] t61820 = true := by
  decide +kernel
def t61819 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t61819_ok : checkTreeNode 11 72 9 [4,1,0,7,8,3,6,0,2,0] [] [] t61819 = true := by
  decide +kernel
def t61818 : CertTree := (.conflictDup 1 3 5 7)
theorem t61818_ok : checkTreeNode 11 72 9 [4,1,8,7,0,3,6,0,2,0] [] [] t61818 = true := by
  decide +kernel
def t61817 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61817_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,6,0,2,0] [8] [] t61817 = true := by
  decide +kernel
def t61816 : CertTree := (.advance 8 10 t100174)
theorem t61816_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,0,8,2,7] [] [] t61816 = true := by
  dsimp only [t61816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100174_ok]
  decide +kernel
def t61815 : CertTree := (.advance 8 10 t100173)
theorem t61815_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,8,0,2,7] [] [] t61815 = true := by
  dsimp only [t61815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100173_ok]
  decide +kernel
def t61814 : CertTree := (.advance 8 10 t100172)
theorem t61814_ok : checkTreeNode 11 72 9 [4,1,0,6,8,3,0,0,2,7] [] [] t61814 = true := by
  dsimp only [t61814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100172_ok]
  decide +kernel
def t61813 : CertTree := (.conflictDup 1 3 8 10)
theorem t61813_ok : checkTreeNode 11 72 9 [4,1,8,6,0,3,0,0,2,7] [] [] t61813 = true := by
  decide +kernel
def t61812 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61812_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,0,0,2,7] [8] [] t61812 = true := by
  decide +kernel
def t61811 : CertTree := (.advance 7 9 t100171)
theorem t61811_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,0,7,2,8] [] [] t61811 = true := by
  dsimp only [t61811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100171_ok]
  decide +kernel
def t61810 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61810_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,8,7,2,0] [] [] t61810 = true := by
  decide +kernel
def t61809 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a94730939439c834618830c2),(5834,p 0x5294)] [])
theorem t61809_ok : checkTreeNode 11 72 9 [4,1,0,6,8,3,0,7,2,0] [] [] t61809 = true := by
  decide +kernel
def t61808 : CertTree := (.conflictDup 1 3 7 9)
theorem t61808_ok : checkTreeNode 11 72 9 [4,1,8,6,0,3,0,7,2,0] [] [] t61808 = true := by
  decide +kernel
def t61807 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t61807_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,0,7,2,0] [8] [] t61807 = true := by
  decide +kernel
def t61806 : CertTree := (.conflictDup 5 7 8 10)
theorem t61806_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,7,0,2,8] [] [] t61806 = true := by
  decide +kernel
def t61805 : CertTree := (.conflictDup 5 7 7 9)
theorem t61805_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,7,8,2,0] [] [] t61805 = true := by
  decide +kernel
def t61804 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t61804_ok : checkTreeNode 11 72 9 [4,1,0,6,8,3,7,0,2,0] [] [] t61804 = true := by
  decide +kernel
def t61803 : CertTree := (.dual 30 [(1,p 0xa94a49529071483111ca40c51852882942),(2,p 0x2a529254a41c420c3c62902946),(2,p 0x2a529229081a2948),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61803_ok : checkTreeNode 11 72 9 [4,1,8,6,0,3,7,0,2,0] [] [] t61803 = true := by
  decide +kernel
def t61802 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61802_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,7,0,2,0] [8] [] t61802 = true := by
  decide +kernel
def t61801 : CertTree := (.conflictDup 4 6 8 10)
theorem t61801_ok : checkTreeNode 11 72 9 [4,1,0,6,7,3,0,0,2,8] [] [] t61801 = true := by
  decide +kernel
def t61800 : CertTree := (.conflictDup 4 6 7 9)
theorem t61800_ok : checkTreeNode 11 72 9 [4,1,0,6,7,3,0,8,2,0] [] [] t61800 = true := by
  decide +kernel
def t61799 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t61799_ok : checkTreeNode 11 72 9 [4,1,0,6,7,3,8,0,2,0] [] [] t61799 = true := by
  decide +kernel
def t61798 : CertTree := (.conflictDup 0 3 3 5)
theorem t61798_ok : checkTreeNode 11 72 9 [4,1,8,6,7,3,0,0,2,0] [] [] t61798 = true := by
  decide +kernel
def t61797 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61797_ok : checkTreeNode 11 72 9 [4,1,0,6,7,3,0,0,2,0] [8] [] t61797 = true := by
  decide +kernel
def t31602 : CertTree := (.advance 8 10 t61826)
theorem t31602_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,7,2,6] [] [] t31602 = true := by
  dsimp only [t31602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61826_ok]
  decide +kernel
def t31601 : CertTree := (.advance 8 10 t61825)
theorem t31601_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,7,0,2,6] [] [] t31601 = true := by
  dsimp only [t31601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61825_ok]
  decide +kernel
def t31600 : CertTree := (.advance 8 10 t61824)
theorem t31600_ok : checkTreeNode 11 72 8 [4,1,0,0,7,3,0,0,2,6] [] [] t31600 = true := by
  dsimp only [t31600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61824_ok]
  decide +kernel
def t31599 : CertTree := (.advance 8 10 t61823)
theorem t31599_ok : checkTreeNode 11 72 8 [4,1,0,7,0,3,0,0,2,6] [] [] t31599 = true := by
  dsimp only [t31599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61823_ok]
  decide +kernel
def t31598 : CertTree := (.conflictDup 1 3 8 10)
theorem t31598_ok : checkTreeNode 11 72 8 [4,1,7,0,0,3,0,0,2,6] [] [] t31598 = true := by
  decide +kernel
def t31597 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t31597_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,0,2,6] [7] [] t31597 = true := by
  decide +kernel
def t31596 : CertTree := (.advance 7 9 t61822)
theorem t31596_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,6,2,7] [] [] t31596 = true := by
  dsimp only [t31596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61822_ok]
  decide +kernel
def t31595 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31595_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,7,6,2,0] [] [] t31595 = true := by
  decide +kernel
def t31594 : CertTree := (.dual 5000 [(95,p 0x15294914a41528e612728f34618830c2),(429,p 0x15294914a41324e60e728d24418818c2),(857,p 0xa94a48739c48e18c4),(762,p 0x54a5242108)] [])
theorem t31594_ok : checkTreeNode 11 72 8 [4,1,0,0,7,3,0,6,2,0] [] [] t31594 = true := by
  decide +kernel
def t31593 : CertTree := (.dual 10002 [(98,p 0x15294914a41528e626494834618830c2),(1275,p 0x15294914a41324e61a314824418820c2),(196,p 0x15294914a41320e61a314824418820c2),(2549,p 0x54a524294a)] [])
theorem t31593_ok : checkTreeNode 11 72 8 [4,1,0,7,0,3,0,6,2,0] [] [] t31593 = true := by
  decide +kernel
def t31592 : CertTree := (.conflictDup 1 3 7 9)
theorem t31592_ok : checkTreeNode 11 72 8 [4,1,7,0,0,3,0,6,2,0] [] [] t31592 = true := by
  decide +kernel
def t31591 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t31591_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,6,2,0] [7] [] t31591 = true := by
  decide +kernel
def t31590 : CertTree := (.conflictDup 5 7 8 10)
theorem t31590_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,6,0,2,7] [] [] t31590 = true := by
  decide +kernel
def t31589 : CertTree := (.conflictDup 5 7 7 9)
theorem t31589_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,6,7,2,0] [] [] t31589 = true := by
  decide +kernel
def t31588 : CertTree := (.dual 10004 [(189,p 0x1529492a520e290614828f3c718830c2),(377,p 0x1529492a520e290614828f34618828c2),(189,p 0x1529492a520e290612828f34618828c2),(377,p 0x54a52499083891c318818c2),(2453,p 0x2a5292)] [])
theorem t31588_ok : checkTreeNode 11 72 8 [4,1,0,0,7,3,6,0,2,0] [] [] t31588 = true := by
  decide +kernel
def t31587 : CertTree := (.branch false t61817 [(2,t61818),(4,t61819),(7,t61820),(9,t61821)])
theorem t31587_ok : checkTreeNode 11 72 8 [4,1,0,7,0,3,6,0,2,0] [] [] t31587 = true := by
  dsimp only [t31587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61817_ok,t61818_ok,t61819_ok,t61820_ok,t61821_ok]
  decide +kernel
def t31586 : CertTree := (.dual 9999 [(185,p 0x1529492a520e29062678c41862082902),(926,p 0x1529492a4a0e25061e58841842082102),(741,p 0x2a529225081a2108),(2407,p 0x152949162108)] [])
theorem t31586_ok : checkTreeNode 11 72 8 [4,1,7,0,0,3,6,0,2,0] [] [] t31586 = true := by
  decide +kernel
def t31585 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31585_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,6,0,2,0] [7] [] t31585 = true := by
  decide +kernel
def t31584 : CertTree := (.conflictDup 4 6 8 10)
theorem t31584_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,0,2,7] [] [] t31584 = true := by
  decide +kernel
def t31583 : CertTree := (.conflictDup 4 6 7 9)
theorem t31583_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,7,2,0] [] [] t31583 = true := by
  decide +kernel
def t31582 : CertTree := (.dual 9999 [(714,p 0x1529492a520e290612828f34618828c2),(238,p 0x54a524a92838b1c318818c2),(477,p 0x15294912840b1c318818c2)] [])
theorem t31582_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,7,0,2,0] [] [] t31582 = true := by
  decide +kernel
def t31581 : CertTree := (.dual 2 [(1,p 0x2a52924cf1ce60e18c4)] [])
theorem t31581_ok : checkTreeNode 11 72 8 [4,1,0,7,6,3,0,0,2,0] [] [] t31581 = true := by
  decide +kernel
def t31580 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t31580_ok : checkTreeNode 11 72 8 [4,1,7,0,6,3,0,0,2,0] [] [] t31580 = true := by
  decide +kernel
def t31579 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t31579_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,0,2,0] [7] [] t31579 = true := by
  decide +kernel
def t31578 : CertTree := (.branch false t61812 [(2,t61813),(4,t61814),(6,t61815),(7,t61816)])
theorem t31578_ok : checkTreeNode 11 72 8 [4,1,0,6,0,3,0,0,2,7] [] [] t31578 = true := by
  dsimp only [t31578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61812_ok,t61813_ok,t61814_ok,t61815_ok,t61816_ok]
  decide +kernel
def t31577 : CertTree := (.branch false t61807 [(2,t61808),(4,t61809),(6,t61810),(9,t61811)])
theorem t31577_ok : checkTreeNode 11 72 8 [4,1,0,6,0,3,0,7,2,0] [] [] t31577 = true := by
  dsimp only [t31577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61807_ok,t61808_ok,t61809_ok,t61810_ok,t61811_ok]
  decide +kernel
def t31576 : CertTree := (.branch false t61802 [(2,t61803),(4,t61804),(7,t61805),(9,t61806)])
theorem t31576_ok : checkTreeNode 11 72 8 [4,1,0,6,0,3,7,0,2,0] [] [] t31576 = true := by
  dsimp only [t31576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61802_ok,t61803_ok,t61804_ok,t61805_ok,t61806_ok]
  decide +kernel
def t31575 : CertTree := (.branch false t61797 [(2,t61798),(6,t61799),(7,t61800),(9,t61801)])
theorem t31575_ok : checkTreeNode 11 72 8 [4,1,0,6,7,3,0,0,2,0] [] [] t31575 = true := by
  dsimp only [t31575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61797_ok,t61798_ok,t61799_ok,t61800_ok,t61801_ok]
  decide +kernel
def t31574 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31574_ok : checkTreeNode 11 72 8 [4,1,7,6,0,3,0,0,2,0] [] [] t31574 = true := by
  decide +kernel
def t31573 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31573_ok : checkTreeNode 11 72 8 [4,1,0,6,0,3,0,0,2,0] [7] [] t31573 = true := by
  decide +kernel
def t13261 : CertTree := (.branch false t31597 [(2,t31598),(3,t31599),(4,t31600),(6,t31601),(7,t31602)])
theorem t13261_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,0,2,6] [] [] t13261 = true := by
  dsimp only [t13261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31597_ok,t31598_ok,t31599_ok,t31600_ok,t31601_ok,t31602_ok]
  decide +kernel
def t13260 : CertTree := (.branch false t31591 [(2,t31592),(3,t31593),(4,t31594),(6,t31595),(9,t31596)])
theorem t13260_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,6,2,0] [] [] t13260 = true := by
  dsimp only [t13260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31591_ok,t31592_ok,t31593_ok,t31594_ok,t31595_ok,t31596_ok]
  decide +kernel
def t13259 : CertTree := (.branch false t31585 [(2,t31586),(3,t31587),(4,t31588),(7,t31589),(9,t31590)])
theorem t13259_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,6,0,2,0] [] [] t13259 = true := by
  dsimp only [t13259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31585_ok,t31586_ok,t31587_ok,t31588_ok,t31589_ok,t31590_ok]
  decide +kernel
def t13258 : CertTree := (.branch false t31579 [(2,t31580),(3,t31581),(6,t31582),(7,t31583),(9,t31584)])
theorem t13258_ok : checkTreeNode 11 72 7 [4,1,0,0,6,3,0,0,2,0] [] [] t13258 = true := by
  dsimp only [t13258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31579_ok,t31580_ok,t31581_ok,t31582_ok,t31583_ok,t31584_ok]
  decide +kernel
def t13257 : CertTree := (.branch false t31573 [(2,t31574),(4,t31575),(6,t31576),(7,t31577),(9,t31578)])
theorem t13257_ok : checkTreeNode 11 72 7 [4,1,0,6,0,3,0,0,2,0] [] [] t13257 = true := by
  dsimp only [t13257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31573_ok,t31574_ok,t31575_ok,t31576_ok,t31577_ok,t31578_ok]
  decide +kernel
def t13256 : CertTree := (.dual 4 [(1,p 0xa94a4933c73986962106),(1,p 0x2a52924cf1ce6162108)] [])
theorem t13256_ok : checkTreeNode 11 72 7 [4,1,6,0,0,3,0,0,2,0] [] [] t13256 = true := by
  decide +kernel
def t13255 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t13255_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,0,2,0] [6] [] t13255 = true := by
  decide +kernel
def t4282 : CertTree := (.branch false t13255 [(2,t13256),(3,t13257),(4,t13258),(6,t13259),(7,t13260),(9,t13261)])
theorem t4282_ok : checkTreeNode 11 72 6 [4,1,0,0,0,3,0,0,2,0] [] [] t4282 = true := by
  dsimp only [t4282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13255_ok,t13256_ok,t13257_ok,t13258_ok,t13259_ok,t13260_ok,t13261_ok]
  decide +kernel
def t1064 : CertTree := (.dual 10000 [(294,p 0x54a524aaa39cc3cb14830a4109),(1471,p 0x54a524aa239cc3cb1083084107),(588,p 0x54a524a9e39cc3491083084107),(294,p 0x2a52924c739c5884207),(882,p 0x2a52921ce70a5285)] [])
theorem t1064_ok : checkTreeNode 11 72 5 [0,1,4,0,0,3,0,0,2,0] [] [] t1064 = true := by
  decide +kernel
def t1063 : CertTree := (.advance 0 2 t4282)
theorem t1063_ok : checkTreeNode 11 72 5 [4,1,0,0,0,3,0,0,2,0] [] [] t1063 = true := by
  dsimp only [t1063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4282_ok]
  decide +kernel
end Pure11L72
