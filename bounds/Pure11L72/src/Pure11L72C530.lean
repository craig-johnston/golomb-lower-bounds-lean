import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223608 : CertTree := (.conflictDup 3 6 6 10)
theorem t223608_ok : checkTreeNode 11 72 15 [1,11,13,8,10,5,14,3,4,2] [] [] t223608 = true := by
  decide +kernel
def t223607 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t223607_ok : checkTreeNode 11 72 15 [1,11,13,8,10,5,0,3,4,2] [14] [] t223607 = true := by
  decide +kernel
def t223606 : CertTree := (.conflictDup 0 3 6 10)
theorem t223606_ok : checkTreeNode 11 72 15 [1,12,10,8,11,5,14,3,4,2] [] [] t223606 = true := by
  decide +kernel
def t223605 : CertTree := (.dual 8 [(1,p 0x2a51cc)] [])
theorem t223605_ok : checkTreeNode 11 72 15 [1,12,10,8,11,5,0,3,4,2] [14] [] t223605 = true := by
  decide +kernel
def t223604 : CertTree := (.conflictDup 3 5 6 10)
theorem t223604_ok : checkTreeNode 11 72 15 [1,11,8,13,10,5,14,3,4,2] [] [] t223604 = true := by
  decide +kernel
def t223603 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t223603_ok : checkTreeNode 11 72 15 [1,11,8,13,10,5,0,3,4,2] [14] [] t223603 = true := by
  decide +kernel
def t215322 : CertTree := (.conflictDup 1 3 8 10)
theorem t215322_ok : checkTreeNode 11 72 14 [2,1,13,4,5,7,10,11,8,6] [] [] t215322 = true := by
  decide +kernel
def t215321 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215321_ok : checkTreeNode 11 72 14 [2,1,0,4,5,7,10,11,8,6] [13] [] t215321 = true := by
  decide +kernel
def t214748 : CertTree := (.conflictDup 3 5 5 7)
theorem t214748_ok : checkTreeNode 11 72 14 [1,11,0,8,10,5,13,3,4,2] [] [] t214748 = true := by
  decide +kernel
def t214747 : CertTree := (.branch false t223607 [(6,t223608)])
theorem t214747_ok : checkTreeNode 11 72 14 [1,11,13,8,10,5,0,3,4,2] [] [] t214747 = true := by
  dsimp only [t214747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223607_ok,t223608_ok]
  decide +kernel
def t214746 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t214746_ok : checkTreeNode 11 72 14 [1,11,0,8,10,5,0,3,4,2] [13] [] t214746 = true := by
  decide +kernel
def t214745 : CertTree := (.branch false t223605 [(6,t223606)])
theorem t214745_ok : checkTreeNode 11 72 14 [1,12,10,8,11,5,0,3,4,2] [] [] t214745 = true := by
  dsimp only [t214745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223605_ok,t223606_ok]
  decide +kernel
def t214744 : CertTree := (.conflictDup 0 3 6 10)
theorem t214744_ok : checkTreeNode 11 72 14 [1,11,10,8,0,5,13,3,4,2] [] [] t214744 = true := by
  decide +kernel
def t214743 : CertTree := (.conflictDup 2 4 4 6)
theorem t214743_ok : checkTreeNode 11 72 14 [1,11,10,8,13,5,0,3,4,2] [] [] t214743 = true := by
  decide +kernel
def t214742 : CertTree := (.dual 1 [] [])
theorem t214742_ok : checkTreeNode 11 72 14 [1,11,10,8,0,5,0,3,4,2] [13] [] t214742 = true := by
  decide +kernel
def t214741 : CertTree := (.conflictDup 0 3 6 9)
theorem t214741_ok : checkTreeNode 11 72 14 [1,11,8,0,10,5,13,3,4,2] [] [] t214741 = true := by
  decide +kernel
def t214740 : CertTree := (.branch false t223603 [(6,t223604)])
theorem t214740_ok : checkTreeNode 11 72 14 [1,11,8,13,10,5,0,3,4,2] [] [] t214740 = true := by
  dsimp only [t214740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223603_ok,t223604_ok]
  decide +kernel
def t214739 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t214739_ok : checkTreeNode 11 72 14 [1,11,8,0,10,5,0,3,4,2] [13] [] t214739 = true := by
  decide +kernel
def t214738 : CertTree := (.conflictDup 0 3 6 9)
theorem t214738_ok : checkTreeNode 11 72 14 [1,11,8,10,0,5,13,3,4,2] [] [] t214738 = true := by
  decide +kernel
def t214737 : CertTree := (.conflictDup 2 4 4 6)
theorem t214737_ok : checkTreeNode 11 72 14 [1,11,8,10,13,5,0,3,4,2] [] [] t214737 = true := by
  decide +kernel
def t214736 : CertTree := (.dual 1 [] [])
theorem t214736_ok : checkTreeNode 11 72 14 [1,11,8,10,0,5,0,3,4,2] [13] [] t214736 = true := by
  decide +kernel
def t197797 : CertTree := (.conflictDup 1 3 8 10)
theorem t197797_ok : checkTreeNode 11 72 13 [2,1,12,4,5,11,8,10,7,6] [] [] t197797 = true := by
  decide +kernel
def t197796 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197796_ok : checkTreeNode 11 72 13 [2,1,0,4,5,11,8,10,7,6] [12] [] t197796 = true := by
  decide +kernel
def t197795 : CertTree := (.branch false t215321 [(2,t215322)])
theorem t197795_ok : checkTreeNode 11 72 13 [2,1,0,4,5,7,10,11,8,6] [] [] t197795 = true := by
  dsimp only [t197795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215321_ok,t215322_ok]
  decide +kernel
def t196647 : CertTree := (.conflictDup 2 4 6 10)
theorem t196647_ok : checkTreeNode 11 72 13 [1,0,11,10,8,5,12,3,4,2] [] [] t196647 = true := by
  decide +kernel
def t196646 : CertTree := (.conflictDup 0 2 4 6)
theorem t196646_ok : checkTreeNode 11 72 13 [1,12,11,10,8,5,0,3,4,2] [] [] t196646 = true := by
  decide +kernel
def t196645 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196645_ok : checkTreeNode 11 72 13 [1,0,11,10,8,5,0,3,4,2] [12] [] t196645 = true := by
  decide +kernel
def t196644 : CertTree := (.conflictDup 2 4 6 10)
theorem t196644_ok : checkTreeNode 11 72 13 [1,0,10,11,8,5,12,3,4,2] [] [] t196644 = true := by
  decide +kernel
def t196643 : CertTree := (.conflictDup 0 2 4 6)
theorem t196643_ok : checkTreeNode 11 72 13 [1,12,10,11,8,5,0,3,4,2] [] [] t196643 = true := by
  decide +kernel
def t196642 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196642_ok : checkTreeNode 11 72 13 [1,0,10,11,8,5,0,3,4,2] [12] [] t196642 = true := by
  decide +kernel
def t196641 : CertTree := (.conflictDup 2 4 6 9)
theorem t196641_ok : checkTreeNode 11 72 13 [1,0,11,8,10,5,12,3,4,2] [] [] t196641 = true := by
  decide +kernel
def t196640 : CertTree := (.conflictDup 1 3 3 6)
theorem t196640_ok : checkTreeNode 11 72 13 [1,12,11,8,10,5,0,3,4,2] [] [] t196640 = true := by
  decide +kernel
def t196639 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196639_ok : checkTreeNode 11 72 13 [1,0,11,8,10,5,0,3,4,2] [12] [] t196639 = true := by
  decide +kernel
def t196638 : CertTree := (.branch false t214746 [(2,t214747),(6,t214748)])
theorem t196638_ok : checkTreeNode 11 72 13 [1,11,0,8,10,5,0,3,4,2] [] [] t196638 = true := by
  dsimp only [t196638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214746_ok,t214747_ok,t214748_ok]
  decide +kernel
def t196637 : CertTree := (.conflictDup 3 5 6 9)
theorem t196637_ok : checkTreeNode 11 72 13 [1,0,10,8,11,5,12,3,4,2] [] [] t196637 = true := by
  decide +kernel
def t196636 : CertTree := (.advance 0 2 t214745)
theorem t196636_ok : checkTreeNode 11 72 13 [1,12,10,8,11,5,0,3,4,2] [] [] t196636 = true := by
  dsimp only [t196636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214745_ok]
  decide +kernel
def t196635 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196635_ok : checkTreeNode 11 72 13 [1,0,10,8,11,5,0,3,4,2] [12] [] t196635 = true := by
  decide +kernel
def t196634 : CertTree := (.branch false t214742 [(4,t214743),(6,t214744)])
theorem t196634_ok : checkTreeNode 11 72 13 [1,11,10,8,0,5,0,3,4,2] [] [] t196634 = true := by
  dsimp only [t196634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214742_ok,t214743_ok,t214744_ok]
  decide +kernel
def t196633 : CertTree := (.conflictDup 3 5 6 10)
theorem t196633_ok : checkTreeNode 11 72 13 [1,0,8,11,10,5,12,3,4,2] [] [] t196633 = true := by
  decide +kernel
def t196632 : CertTree := (.conflictDup 0 3 3 5)
theorem t196632_ok : checkTreeNode 11 72 13 [1,12,8,11,10,5,0,3,4,2] [] [] t196632 = true := by
  decide +kernel
def t196631 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196631_ok : checkTreeNode 11 72 13 [1,0,8,11,10,5,0,3,4,2] [12] [] t196631 = true := by
  decide +kernel
def t196630 : CertTree := (.branch false t214739 [(3,t214740),(6,t214741)])
theorem t196630_ok : checkTreeNode 11 72 13 [1,11,8,0,10,5,0,3,4,2] [] [] t196630 = true := by
  dsimp only [t196630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214739_ok,t214740_ok,t214741_ok]
  decide +kernel
def t196629 : CertTree := (.conflictDup 3 5 6 10)
theorem t196629_ok : checkTreeNode 11 72 13 [1,0,8,10,11,5,12,3,4,2] [] [] t196629 = true := by
  decide +kernel
def t196628 : CertTree := (.conflictDup 0 3 3 5)
theorem t196628_ok : checkTreeNode 11 72 13 [1,12,8,10,11,5,0,3,4,2] [] [] t196628 = true := by
  decide +kernel
def t196627 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196627_ok : checkTreeNode 11 72 13 [1,0,8,10,11,5,0,3,4,2] [12] [] t196627 = true := by
  decide +kernel
def t196626 : CertTree := (.branch false t214736 [(4,t214737),(6,t214738)])
theorem t196626_ok : checkTreeNode 11 72 13 [1,11,8,10,0,5,0,3,4,2] [] [] t196626 = true := by
  dsimp only [t196626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214736_ok,t214737_ok,t214738_ok]
  decide +kernel
def t169632 : CertTree := (.conflictDup 5 7 7 10)
theorem t169632_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,10,8,7,6] [] [] t169632 = true := by
  decide +kernel
def t169631 : CertTree := (.conflictDup 1 5 7 10)
theorem t169631_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,10,8,7,6] [] [] t169631 = true := by
  decide +kernel
def t169630 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169630_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,10,8,7,6] [11] [] t169630 = true := by
  decide +kernel
def t169629 : CertTree := (.branch false t197796 [(2,t197797)])
theorem t169629_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,8,10,7,6] [] [] t169629 = true := by
  dsimp only [t169629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197796_ok,t197797_ok]
  decide +kernel
def t169628 : CertTree := (.conflictDup 0 5 7 10)
theorem t169628_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,8,10,7,6] [] [] t169628 = true := by
  decide +kernel
def t169627 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169627_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,8,10,7,6] [11] [] t169627 = true := by
  decide +kernel
def t169626 : CertTree := (.conflictDup 5 7 7 9)
theorem t169626_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,8,11,7,6] [] [] t169626 = true := by
  decide +kernel
def t169625 : CertTree := (.conflictDup 0 4 5 7)
theorem t169625_ok : checkTreeNode 11 72 12 [2,1,11,4,5,10,8,0,7,6] [] [] t169625 = true := by
  decide +kernel
def t169624 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169624_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,8,0,7,6] [11] [] t169624 = true := by
  decide +kernel
def t169623 : CertTree := (.conflictDup 5 7 7 10)
theorem t169623_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,10,7,8,6] [] [] t169623 = true := by
  decide +kernel
def t169622 : CertTree := (.conflictDup 0 3 8 10)
theorem t169622_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,10,7,8,6] [] [] t169622 = true := by
  decide +kernel
def t169621 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169621_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,10,7,8,6] [11] [] t169621 = true := by
  decide +kernel
def t169620 : CertTree := (.conflictDup 4 6 8 10)
theorem t169620_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,8,7,10,6] [] [] t169620 = true := by
  decide +kernel
def t169619 : CertTree := (.conflictDup 1 4 8 10)
theorem t169619_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,8,7,10,6] [] [] t169619 = true := by
  decide +kernel
def t169618 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169618_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,8,7,10,6] [11] [] t169618 = true := by
  decide +kernel
def t169617 : CertTree := (.conflictDup 5 7 7 9)
theorem t169617_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,7,10,8,6] [] [] t169617 = true := by
  decide +kernel
def t169616 : CertTree := (.conflictDup 0 3 8 10)
theorem t169616_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,7,10,8,6] [] [] t169616 = true := by
  decide +kernel
def t169615 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169615_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,7,10,8,6] [11] [] t169615 = true := by
  decide +kernel
def t169614 : CertTree := (.conflictDup 3 6 7 9)
theorem t169614_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,7,11,8,6] [] [] t169614 = true := by
  decide +kernel
def t169613 : CertTree := (.conflictDup 0 3 8 10)
theorem t169613_ok : checkTreeNode 11 72 12 [2,1,11,4,5,10,7,0,8,6] [] [] t169613 = true := by
  decide +kernel
def t169612 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169612_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,7,0,8,6] [11] [] t169612 = true := by
  decide +kernel
def t169611 : CertTree := (.conflictDup 5 7 7 9)
theorem t169611_ok : checkTreeNode 11 72 12 [2,1,0,4,5,7,11,10,8,6] [] [] t169611 = true := by
  decide +kernel
def t169610 : CertTree := (.conflictDup 0 3 8 10)
theorem t169610_ok : checkTreeNode 11 72 12 [2,1,11,4,5,7,0,10,8,6] [] [] t169610 = true := by
  decide +kernel
def t169609 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169609_ok : checkTreeNode 11 72 12 [2,1,0,4,5,7,0,10,8,6] [11] [] t169609 = true := by
  decide +kernel
def t169608 : CertTree := (.advance 4 6 t197795)
theorem t169608_ok : checkTreeNode 11 72 12 [2,1,0,4,5,7,10,11,8,6] [] [] t169608 = true := by
  dsimp only [t169608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197795_ok]
  decide +kernel
def t169607 : CertTree := (.conflictDup 0 3 8 10)
theorem t169607_ok : checkTreeNode 11 72 12 [2,1,11,4,5,7,10,0,8,6] [] [] t169607 = true := by
  decide +kernel
def t169606 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169606_ok : checkTreeNode 11 72 12 [2,1,0,4,5,7,10,0,8,6] [11] [] t169606 = true := by
  decide +kernel
def t169605 : CertTree := (.conflictDup 5 7 7 10)
theorem t169605_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,10,8,6,7] [] [] t169605 = true := by
  decide +kernel
def t169604 : CertTree := (.conflictDup 1 5 7 10)
theorem t169604_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,10,8,6,7] [] [] t169604 = true := by
  decide +kernel
def t169603 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169603_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,10,8,6,7] [11] [] t169603 = true := by
  decide +kernel
def t169602 : CertTree := (.conflictDup 5 7 7 10)
theorem t169602_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,11,8,6,7] [] [] t169602 = true := by
  decide +kernel
def t169601 : CertTree := (.conflictDup 1 5 7 10)
theorem t169601_ok : checkTreeNode 11 72 12 [2,1,11,4,5,10,0,8,6,7] [] [] t169601 = true := by
  decide +kernel
def t169600 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169600_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,0,8,6,7] [11] [] t169600 = true := by
  decide +kernel
def t169599 : CertTree := (.conflictDup 4 6 7 9)
theorem t169599_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,8,10,6,7] [] [] t169599 = true := by
  decide +kernel
def t169598 : CertTree := (.conflictDup 0 5 7 10)
theorem t169598_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,8,10,6,7] [] [] t169598 = true := by
  decide +kernel
def t169597 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169597_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,8,10,6,7] [11] [] t169597 = true := by
  decide +kernel
def t169596 : CertTree := (.conflictDup 3 6 6 8)
theorem t169596_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,8,11,6,7] [] [] t169596 = true := by
  decide +kernel
def t169595 : CertTree := (.conflictDup 0 4 5 7)
theorem t169595_ok : checkTreeNode 11 72 12 [2,1,11,4,5,10,8,0,6,7] [] [] t169595 = true := by
  decide +kernel
def t169594 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169594_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,8,0,6,7] [11] [] t169594 = true := by
  decide +kernel
def t169593 : CertTree := (.conflictDup 5 7 7 10)
theorem t169593_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,10,7,6,8] [] [] t169593 = true := by
  decide +kernel
def t169592 : CertTree := (.conflictDup 0 3 8 10)
theorem t169592_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,10,7,6,8] [] [] t169592 = true := by
  decide +kernel
def t169591 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169591_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,10,7,6,8] [11] [] t169591 = true := by
  decide +kernel
def t169590 : CertTree := (.conflictDup 5 7 7 10)
theorem t169590_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,11,7,6,8] [] [] t169590 = true := by
  decide +kernel
def t169589 : CertTree := (.conflictDup 0 3 8 10)
theorem t169589_ok : checkTreeNode 11 72 12 [2,1,11,4,5,10,0,7,6,8] [] [] t169589 = true := by
  decide +kernel
def t169588 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169588_ok : checkTreeNode 11 72 12 [2,1,0,4,5,10,0,7,6,8] [11] [] t169588 = true := by
  decide +kernel
def t169587 : CertTree := (.conflictDup 5 7 7 10)
theorem t169587_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,10,6,8,7] [] [] t169587 = true := by
  decide +kernel
def t169586 : CertTree := (.conflictDup 2 4 8 10)
theorem t169586_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,10,6,8,7] [] [] t169586 = true := by
  decide +kernel
def t169585 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169585_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,10,6,8,7] [11] [] t169585 = true := by
  decide +kernel
def t169584 : CertTree := (.conflictDup 5 7 7 10)
theorem t169584_ok : checkTreeNode 11 72 12 [2,1,0,4,5,11,10,6,7,8] [] [] t169584 = true := by
  decide +kernel
def t169583 : CertTree := (.conflictDup 2 4 8 10)
theorem t169583_ok : checkTreeNode 11 72 12 [2,1,11,4,5,0,10,6,7,8] [] [] t169583 = true := by
  decide +kernel
def t169582 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169582_ok : checkTreeNode 11 72 12 [2,1,0,4,5,0,10,6,7,8] [11] [] t169582 = true := by
  decide +kernel
def t168237 : CertTree := (.conflictDup 3 5 6 9)
theorem t168237_ok : checkTreeNode 11 72 12 [1,0,0,10,8,5,11,3,4,2] [] [] t168237 = true := by
  decide +kernel
def t168236 : CertTree := (.branch false t196645 [(1,t196646),(6,t196647)])
theorem t168236_ok : checkTreeNode 11 72 12 [1,0,11,10,8,5,0,3,4,2] [] [] t168236 = true := by
  dsimp only [t168236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196645_ok,t196646_ok,t196647_ok]
  decide +kernel
def t168235 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t168235_ok : checkTreeNode 11 72 12 [1,11,0,10,8,5,0,3,4,2] [] [] t168235 = true := by
  decide +kernel
def t168234 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t168234_ok : checkTreeNode 11 72 12 [1,0,0,10,8,5,0,3,4,2] [11] [] t168234 = true := by
  decide +kernel
def t168233 : CertTree := (.dual 16 [(1,p 0xd1883122082),(5,p 0x10840a1082)] [])
theorem t168233_ok : checkTreeNode 11 72 12 [1,0,10,0,8,5,11,3,4,2] [] [] t168233 = true := by
  decide +kernel
def t168232 : CertTree := (.branch false t196642 [(1,t196643),(6,t196644)])
theorem t168232_ok : checkTreeNode 11 72 12 [1,0,10,11,8,5,0,3,4,2] [] [] t168232 = true := by
  dsimp only [t168232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196642_ok,t196643_ok,t196644_ok]
  decide +kernel
def t168231 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t168231_ok : checkTreeNode 11 72 12 [1,11,10,0,8,5,0,3,4,2] [] [] t168231 = true := by
  decide +kernel
def t168230 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t168230_ok : checkTreeNode 11 72 12 [1,0,10,0,8,5,0,3,4,2] [11] [] t168230 = true := by
  decide +kernel
def t168229 : CertTree := (.conflictDup 3 5 6 9)
theorem t168229_ok : checkTreeNode 11 72 12 [1,0,0,8,10,5,11,3,4,2] [] [] t168229 = true := by
  decide +kernel
def t168228 : CertTree := (.branch false t196639 [(1,t196640),(6,t196641)])
theorem t168228_ok : checkTreeNode 11 72 12 [1,0,11,8,10,5,0,3,4,2] [] [] t168228 = true := by
  dsimp only [t168228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196639_ok,t196640_ok,t196641_ok]
  decide +kernel
def t168227 : CertTree := (.advance 0 2 t196638)
theorem t168227_ok : checkTreeNode 11 72 12 [1,11,0,8,10,5,0,3,4,2] [] [] t168227 = true := by
  dsimp only [t168227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196638_ok]
  decide +kernel
def t168226 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t168226_ok : checkTreeNode 11 72 12 [1,0,0,8,10,5,0,3,4,2] [11] [] t168226 = true := by
  decide +kernel
def t168225 : CertTree := (.conflictDup 2 4 6 9)
theorem t168225_ok : checkTreeNode 11 72 12 [1,0,10,8,0,5,11,3,4,2] [] [] t168225 = true := by
  decide +kernel
def t168224 : CertTree := (.branch false t196635 [(1,t196636),(6,t196637)])
theorem t168224_ok : checkTreeNode 11 72 12 [1,0,10,8,11,5,0,3,4,2] [] [] t168224 = true := by
  dsimp only [t168224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196635_ok,t196636_ok,t196637_ok]
  decide +kernel
def t168223 : CertTree := (.advance 0 2 t196634)
theorem t168223_ok : checkTreeNode 11 72 12 [1,11,10,8,0,5,0,3,4,2] [] [] t168223 = true := by
  dsimp only [t168223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196634_ok]
  decide +kernel
def t168222 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t168222_ok : checkTreeNode 11 72 12 [1,0,10,8,0,5,0,3,4,2] [11] [] t168222 = true := by
  decide +kernel
def t168221 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t168221_ok : checkTreeNode 11 72 12 [1,0,8,0,10,5,11,3,4,2] [] [] t168221 = true := by
  decide +kernel
def t168220 : CertTree := (.branch false t196631 [(1,t196632),(6,t196633)])
theorem t168220_ok : checkTreeNode 11 72 12 [1,0,8,11,10,5,0,3,4,2] [] [] t168220 = true := by
  dsimp only [t168220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196631_ok,t196632_ok,t196633_ok]
  decide +kernel
def t168219 : CertTree := (.advance 0 2 t196630)
theorem t168219_ok : checkTreeNode 11 72 12 [1,11,8,0,10,5,0,3,4,2] [] [] t168219 = true := by
  dsimp only [t168219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196630_ok]
  decide +kernel
def t168218 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t168218_ok : checkTreeNode 11 72 12 [1,0,8,0,10,5,0,3,4,2] [11] [] t168218 = true := by
  decide +kernel
def t168217 : CertTree := (.conflictDup 2 4 6 9)
theorem t168217_ok : checkTreeNode 11 72 12 [1,0,8,10,0,5,11,3,4,2] [] [] t168217 = true := by
  decide +kernel
def t168216 : CertTree := (.branch false t196627 [(1,t196628),(6,t196629)])
theorem t168216_ok : checkTreeNode 11 72 12 [1,0,8,10,11,5,0,3,4,2] [] [] t168216 = true := by
  dsimp only [t168216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196627_ok,t196628_ok,t196629_ok]
  decide +kernel
def t168215 : CertTree := (.advance 0 2 t196626)
theorem t168215_ok : checkTreeNode 11 72 12 [1,11,8,10,0,5,0,3,4,2] [] [] t168215 = true := by
  dsimp only [t168215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196626_ok]
  decide +kernel
def t168214 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t168214_ok : checkTreeNode 11 72 12 [1,0,8,10,0,5,0,3,4,2] [11] [] t168214 = true := by
  decide +kernel
def t132799 : CertTree := (.branch false t169630 [(2,t169631),(5,t169632)])
theorem t132799_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,10,8,7,6] [] [] t132799 = true := by
  dsimp only [t132799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169630_ok,t169631_ok,t169632_ok]
  decide +kernel
def t132798 : CertTree := (.conflictDup 4 6 7 9)
theorem t132798_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,0,8,7,6] [] [] t132798 = true := by
  decide +kernel
def t132797 : CertTree := (.conflictDup 0 3 8 10)
theorem t132797_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,0,8,7,6] [] [] t132797 = true := by
  decide +kernel
def t132796 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t132796_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,0,8,7,6] [10] [] t132796 = true := by
  decide +kernel
def t132795 : CertTree := (.branch false t169627 [(2,t169628),(5,t169629)])
theorem t132795_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,8,10,7,6] [] [] t132795 = true := by
  dsimp only [t132795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169627_ok,t169628_ok,t169629_ok]
  decide +kernel
def t132794 : CertTree := (.branch false t169624 [(2,t169625),(7,t169626)])
theorem t132794_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,8,0,7,6] [] [] t132794 = true := by
  dsimp only [t132794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169624_ok,t169625_ok,t169626_ok]
  decide +kernel
def t132793 : CertTree := (.conflictDup 0 3 8 10)
theorem t132793_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,8,0,7,6] [] [] t132793 = true := by
  decide +kernel
def t132792 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t132792_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,8,0,7,6] [10] [] t132792 = true := by
  decide +kernel
def t132791 : CertTree := (.branch false t169621 [(2,t169622),(5,t169623)])
theorem t132791_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,10,7,8,6] [] [] t132791 = true := by
  dsimp only [t132791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169621_ok,t169622_ok,t169623_ok]
  decide +kernel
def t132790 : CertTree := (.conflictDup 4 6 7 9)
theorem t132790_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,0,7,8,6] [] [] t132790 = true := by
  decide +kernel
def t132789 : CertTree := (.conflictDup 2 4 8 10)
theorem t132789_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,0,7,8,6] [] [] t132789 = true := by
  decide +kernel
def t132788 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t132788_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,0,7,8,6] [10] [] t132788 = true := by
  decide +kernel
def t132787 : CertTree := (.branch false t169618 [(2,t169619),(5,t169620)])
theorem t132787_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,8,7,10,6] [] [] t132787 = true := by
  dsimp only [t132787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169618_ok,t169619_ok,t169620_ok]
  decide +kernel
def t132786 : CertTree := (.conflictDup 4 6 6 8)
theorem t132786_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,8,7,0,6] [] [] t132786 = true := by
  decide +kernel
def t132785 : CertTree := (.conflictDup 1 4 6 8)
theorem t132785_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,8,7,0,6] [] [] t132785 = true := by
  decide +kernel
def t132784 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t132784_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,8,7,0,6] [10] [] t132784 = true := by
  decide +kernel
def t132783 : CertTree := (.conflictDup 3 6 7 9)
theorem t132783_ok : checkTreeNode 11 72 11 [2,1,0,4,5,8,0,7,10,6] [] [] t132783 = true := by
  decide +kernel
def t132782 : CertTree := (.conflictDup 3 6 6 8)
theorem t132782_ok : checkTreeNode 11 72 11 [2,1,0,4,5,8,10,7,0,6] [] [] t132782 = true := by
  decide +kernel
def t132781 : CertTree := (.conflictDup 0 3 4 6)
theorem t132781_ok : checkTreeNode 11 72 11 [2,1,10,4,5,8,0,7,0,6] [] [] t132781 = true := by
  decide +kernel
def t132780 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t132780_ok : checkTreeNode 11 72 11 [2,1,0,4,5,8,0,7,0,6] [10] [] t132780 = true := by
  decide +kernel
def t132779 : CertTree := (.branch false t169615 [(2,t169616),(5,t169617)])
theorem t132779_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,7,10,8,6] [] [] t132779 = true := by
  dsimp only [t132779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169615_ok,t169616_ok,t169617_ok]
  decide +kernel
def t132778 : CertTree := (.branch false t169612 [(2,t169613),(7,t169614)])
theorem t132778_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,7,0,8,6] [] [] t132778 = true := by
  dsimp only [t132778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169612_ok,t169613_ok,t169614_ok]
  decide +kernel
def t132777 : CertTree := (.conflictDup 2 4 8 10)
theorem t132777_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,7,0,8,6] [] [] t132777 = true := by
  decide +kernel
def t132776 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t132776_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,7,0,8,6] [10] [] t132776 = true := by
  decide +kernel
def t132775 : CertTree := (.branch false t169609 [(2,t169610),(6,t169611)])
theorem t132775_ok : checkTreeNode 11 72 11 [2,1,0,4,5,7,0,10,8,6] [] [] t132775 = true := by
  dsimp only [t132775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169609_ok,t169610_ok,t169611_ok]
  decide +kernel
def t132774 : CertTree := (.branch false t169606 [(2,t169607),(7,t169608)])
theorem t132774_ok : checkTreeNode 11 72 11 [2,1,0,4,5,7,10,0,8,6] [] [] t132774 = true := by
  dsimp only [t132774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169606_ok,t169607_ok,t169608_ok]
  decide +kernel
def t132773 : CertTree := (.conflictDup 2 4 8 10)
theorem t132773_ok : checkTreeNode 11 72 11 [2,1,10,4,5,7,0,0,8,6] [] [] t132773 = true := by
  decide +kernel
def t132772 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132772_ok : checkTreeNode 11 72 11 [2,1,0,4,5,7,0,0,8,6] [10] [] t132772 = true := by
  decide +kernel
def t132771 : CertTree := (.branch false t169603 [(2,t169604),(5,t169605)])
theorem t132771_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,10,8,6,7] [] [] t132771 = true := by
  dsimp only [t132771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169603_ok,t169604_ok,t169605_ok]
  decide +kernel
def t132770 : CertTree := (.branch false t169600 [(2,t169601),(6,t169602)])
theorem t132770_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,0,8,6,7] [] [] t132770 = true := by
  dsimp only [t132770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169600_ok,t169601_ok,t169602_ok]
  decide +kernel
def t132769 : CertTree := (.conflictDup 0 3 8 10)
theorem t132769_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,0,8,6,7] [] [] t132769 = true := by
  decide +kernel
def t132768 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t132768_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,0,8,6,7] [10] [] t132768 = true := by
  decide +kernel
def t132767 : CertTree := (.branch false t169597 [(2,t169598),(5,t169599)])
theorem t132767_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,8,10,6,7] [] [] t132767 = true := by
  dsimp only [t132767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169597_ok,t169598_ok,t169599_ok]
  decide +kernel
def t132766 : CertTree := (.branch false t169594 [(2,t169595),(7,t169596)])
theorem t132766_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,8,0,6,7] [] [] t132766 = true := by
  dsimp only [t132766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169594_ok,t169595_ok,t169596_ok]
  decide +kernel
def t132765 : CertTree := (.conflictDup 0 3 8 10)
theorem t132765_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,8,0,6,7] [] [] t132765 = true := by
  decide +kernel
def t132764 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t132764_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,8,0,6,7] [10] [] t132764 = true := by
  decide +kernel
def t132763 : CertTree := (.branch false t169591 [(2,t169592),(5,t169593)])
theorem t132763_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,10,7,6,8] [] [] t132763 = true := by
  dsimp only [t132763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169591_ok,t169592_ok,t169593_ok]
  decide +kernel
def t132762 : CertTree := (.branch false t169588 [(2,t169589),(6,t169590)])
theorem t132762_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,0,7,6,8] [] [] t132762 = true := by
  dsimp only [t132762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169588_ok,t169589_ok,t169590_ok]
  decide +kernel
def t132761 : CertTree := (.conflictDup 2 4 8 10)
theorem t132761_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,0,7,6,8] [] [] t132761 = true := by
  decide +kernel
def t132760 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t132760_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,0,7,6,8] [10] [] t132760 = true := by
  decide +kernel
def t132759 : CertTree := (.branch false t169585 [(2,t169586),(5,t169587)])
theorem t132759_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,10,6,8,7] [] [] t132759 = true := by
  dsimp only [t132759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169585_ok,t169586_ok,t169587_ok]
  decide +kernel
def t132758 : CertTree := (.conflictDup 4 6 8 10)
theorem t132758_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,0,6,8,7] [] [] t132758 = true := by
  decide +kernel
def t132757 : CertTree := (.conflictDup 1 4 8 10)
theorem t132757_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,0,6,8,7] [] [] t132757 = true := by
  decide +kernel
def t132756 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t132756_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,0,6,8,7] [10] [] t132756 = true := by
  decide +kernel
def t132755 : CertTree := (.branch false t169582 [(2,t169583),(5,t169584)])
theorem t132755_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,10,6,7,8] [] [] t132755 = true := by
  dsimp only [t132755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169582_ok,t169583_ok,t169584_ok]
  decide +kernel
def t132754 : CertTree := (.conflictDup 4 6 8 10)
theorem t132754_ok : checkTreeNode 11 72 11 [2,1,0,4,5,10,0,6,7,8] [] [] t132754 = true := by
  decide +kernel
def t132753 : CertTree := (.conflictDup 1 4 8 10)
theorem t132753_ok : checkTreeNode 11 72 11 [2,1,10,4,5,0,0,6,7,8] [] [] t132753 = true := by
  decide +kernel
def t132752 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t132752_ok : checkTreeNode 11 72 11 [2,1,0,4,5,0,0,6,7,8] [10] [] t132752 = true := by
  decide +kernel
def t131690 : CertTree := (.conflictDup 4 6 6 8)
theorem t131690_ok : checkTreeNode 11 72 11 [1,0,0,0,8,5,10,3,4,2] [] [] t131690 = true := by
  decide +kernel
def t131689 : CertTree := (.branch false t168234 [(1,t168235),(2,t168236),(6,t168237)])
theorem t131689_ok : checkTreeNode 11 72 11 [1,0,0,10,8,5,0,3,4,2] [] [] t131689 = true := by
  dsimp only [t131689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168234_ok,t168235_ok,t168236_ok,t168237_ok]
  decide +kernel
def t131688 : CertTree := (.branch false t168230 [(1,t168231),(3,t168232),(6,t168233)])
theorem t131688_ok : checkTreeNode 11 72 11 [1,0,10,0,8,5,0,3,4,2] [] [] t131688 = true := by
  dsimp only [t131688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168230_ok,t168231_ok,t168232_ok,t168233_ok]
  decide +kernel
def t131687 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t131687_ok : checkTreeNode 11 72 11 [1,10,0,0,8,5,0,3,4,2] [] [] t131687 = true := by
  decide +kernel
def t131686 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t131686_ok : checkTreeNode 11 72 11 [1,0,0,0,8,5,0,3,4,2] [10] [] t131686 = true := by
  decide +kernel
def t131685 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t131685_ok : checkTreeNode 11 72 11 [1,0,0,8,0,5,10,3,4,2] [] [] t131685 = true := by
  decide +kernel
def t131684 : CertTree := (.branch false t168226 [(1,t168227),(2,t168228),(6,t168229)])
theorem t131684_ok : checkTreeNode 11 72 11 [1,0,0,8,10,5,0,3,4,2] [] [] t131684 = true := by
  dsimp only [t131684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168226_ok,t168227_ok,t168228_ok,t168229_ok]
  decide +kernel
def t131683 : CertTree := (.branch false t168222 [(1,t168223),(4,t168224),(6,t168225)])
theorem t131683_ok : checkTreeNode 11 72 11 [1,0,10,8,0,5,0,3,4,2] [] [] t131683 = true := by
  dsimp only [t131683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168222_ok,t168223_ok,t168224_ok,t168225_ok]
  decide +kernel
def t131682 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t131682_ok : checkTreeNode 11 72 11 [1,10,0,8,0,5,0,3,4,2] [] [] t131682 = true := by
  decide +kernel
def t131681 : CertTree := (.dual 8 [(1,p 0x2a41cc3c62905922082),(1,p 0xe738629438a1082)] [])
theorem t131681_ok : checkTreeNode 11 72 11 [1,0,0,8,0,5,0,3,4,2] [10] [] t131681 = true := by
  decide +kernel
def t131680 : CertTree := (.dual 4 [(1,p 0x34b10830e1882),(1,p 0x162108)] [])
theorem t131680_ok : checkTreeNode 11 72 11 [1,0,8,0,0,5,10,3,4,2] [] [] t131680 = true := by
  decide +kernel
def t131679 : CertTree := (.branch false t168218 [(1,t168219),(3,t168220),(6,t168221)])
theorem t131679_ok : checkTreeNode 11 72 11 [1,0,8,0,10,5,0,3,4,2] [] [] t131679 = true := by
  dsimp only [t131679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168218_ok,t168219_ok,t168220_ok,t168221_ok]
  decide +kernel
def t131678 : CertTree := (.branch false t168214 [(1,t168215),(4,t168216),(6,t168217)])
theorem t131678_ok : checkTreeNode 11 72 11 [1,0,8,10,0,5,0,3,4,2] [] [] t131678 = true := by
  dsimp only [t131678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168214_ok,t168215_ok,t168216_ok,t168217_ok]
  decide +kernel
def t131677 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t131677_ok : checkTreeNode 11 72 11 [1,10,8,0,0,5,0,3,4,2] [] [] t131677 = true := by
  decide +kernel
def t131676 : CertTree := (.dual 8 [(1,p 0x2a41cc3cd1483122082),(1,p 0xe738d10840a1082)] [])
theorem t131676_ok : checkTreeNode 11 72 11 [1,0,8,0,0,5,0,3,4,2] [10] [] t131676 = true := by
  decide +kernel
def t92978 : CertTree := (.branch false t132796 [(2,t132797),(5,t132798),(6,t132799)])
theorem t92978_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,0,8,7,6] [] [] t92978 = true := by
  dsimp only [t92978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132796_ok,t132797_ok,t132798_ok,t132799_ok]
  decide +kernel
def t92977 : CertTree := (.branch false t132792 [(2,t132793),(5,t132794),(7,t132795)])
theorem t92977_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,8,0,7,6] [] [] t92977 = true := by
  dsimp only [t92977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132792_ok,t132793_ok,t132794_ok,t132795_ok]
  decide +kernel
def t92976 : CertTree := (.branch false t132788 [(2,t132789),(5,t132790),(6,t132791)])
theorem t92976_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,0,7,8,6] [] [] t92976 = true := by
  dsimp only [t92976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132788_ok,t132789_ok,t132790_ok,t132791_ok]
  decide +kernel
def t92975 : CertTree := (.branch false t132784 [(2,t132785),(5,t132786),(8,t132787)])
theorem t92975_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,8,7,0,6] [] [] t92975 = true := by
  dsimp only [t92975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132784_ok,t132785_ok,t132786_ok,t132787_ok]
  decide +kernel
def t92974 : CertTree := (.branch false t132780 [(2,t132781),(6,t132782),(8,t132783)])
theorem t92974_ok : checkTreeNode 11 72 10 [2,1,0,4,5,8,0,7,0,6] [] [] t92974 = true := by
  dsimp only [t92974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132780_ok,t132781_ok,t132782_ok,t132783_ok]
  decide +kernel
def t92973 : CertTree := (.branch false t132776 [(2,t132777),(5,t132778),(7,t132779)])
theorem t92973_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,7,0,8,6] [] [] t92973 = true := by
  dsimp only [t92973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132776_ok,t132777_ok,t132778_ok,t132779_ok]
  decide +kernel
def t92972 : CertTree := (.branch false t132772 [(2,t132773),(6,t132774),(7,t132775)])
theorem t92972_ok : checkTreeNode 11 72 10 [2,1,0,4,5,7,0,0,8,6] [] [] t92972 = true := by
  dsimp only [t92972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132772_ok,t132773_ok,t132774_ok,t132775_ok]
  decide +kernel
def t92971 : CertTree := (.branch false t132768 [(2,t132769),(5,t132770),(6,t132771)])
theorem t92971_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,0,8,6,7] [] [] t92971 = true := by
  dsimp only [t92971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132768_ok,t132769_ok,t132770_ok,t132771_ok]
  decide +kernel
def t92970 : CertTree := (.branch false t132764 [(2,t132765),(5,t132766),(7,t132767)])
theorem t92970_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,8,0,6,7] [] [] t92970 = true := by
  dsimp only [t92970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132764_ok,t132765_ok,t132766_ok,t132767_ok]
  decide +kernel
def t92969 : CertTree := (.branch false t132760 [(2,t132761),(5,t132762),(6,t132763)])
theorem t92969_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,0,7,6,8] [] [] t92969 = true := by
  dsimp only [t92969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132760_ok,t132761_ok,t132762_ok,t132763_ok]
  decide +kernel
def t92968 : CertTree := (.branch false t132756 [(2,t132757),(5,t132758),(6,t132759)])
theorem t92968_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,0,6,8,7] [] [] t92968 = true := by
  dsimp only [t92968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132756_ok,t132757_ok,t132758_ok,t132759_ok]
  decide +kernel
def t92967 : CertTree := (.branch false t132752 [(2,t132753),(5,t132754),(6,t132755)])
theorem t92967_ok : checkTreeNode 11 72 10 [2,1,0,4,5,0,0,6,7,8] [] [] t92967 = true := by
  dsimp only [t92967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132752_ok,t132753_ok,t132754_ok,t132755_ok]
  decide +kernel
def t92033 : CertTree := (.branch false t131686 [(1,t131687),(2,t131688),(3,t131689),(6,t131690)])
theorem t92033_ok : checkTreeNode 11 72 10 [1,0,0,0,8,5,0,3,4,2] [] [] t92033 = true := by
  dsimp only [t92033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131686_ok,t131687_ok,t131688_ok,t131689_ok,t131690_ok]
  decide +kernel
def t92032 : CertTree := (.branch false t131681 [(1,t131682),(2,t131683),(4,t131684),(6,t131685)])
theorem t92032_ok : checkTreeNode 11 72 10 [1,0,0,8,0,5,0,3,4,2] [] [] t92032 = true := by
  dsimp only [t92032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131681_ok,t131682_ok,t131683_ok,t131684_ok,t131685_ok]
  decide +kernel
def t92031 : CertTree := (.branch false t131676 [(1,t131677),(3,t131678),(4,t131679),(6,t131680)])
theorem t92031_ok : checkTreeNode 11 72 10 [1,0,8,0,0,5,0,3,4,2] [] [] t92031 = true := by
  dsimp only [t92031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131676_ok,t131677_ok,t131678_ok,t131679_ok,t131680_ok]
  decide +kernel
def t56244 : CertTree := (.advance 3 5 t92978)
theorem t56244_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,8,7,6] [] [] t56244 = true := by
  dsimp only [t56244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92978_ok]
  decide +kernel
def t56243 : CertTree := (.advance 3 5 t92977)
theorem t56243_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,8,0,7,6] [] [] t56243 = true := by
  dsimp only [t56243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92977_ok]
  decide +kernel
def t56242 : CertTree := (.conflictDup 4 6 8 10)
theorem t56242_ok : checkTreeNode 11 72 9 [2,1,0,4,5,8,0,0,7,6] [] [] t56242 = true := by
  decide +kernel
def t56241 : CertTree := (.conflictDup 1 4 8 10)
theorem t56241_ok : checkTreeNode 11 72 9 [2,1,8,4,5,0,0,0,7,6] [] [] t56241 = true := by
  decide +kernel
def t56240 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t56240_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,0,7,6] [8] [] t56240 = true := by
  decide +kernel
def t56239 : CertTree := (.advance 3 5 t92976)
theorem t56239_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,7,8,6] [] [] t56239 = true := by
  dsimp only [t56239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92976_ok]
  decide +kernel
def t56238 : CertTree := (.advance 3 5 t92975)
theorem t56238_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,8,7,0,6] [] [] t56238 = true := by
  dsimp only [t56238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92975_ok]
  decide +kernel
def t56237 : CertTree := (.advance 3 5 t92974)
theorem t56237_ok : checkTreeNode 11 72 9 [2,1,0,4,5,8,0,7,0,6] [] [] t56237 = true := by
  dsimp only [t56237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92974_ok]
  decide +kernel
def t56236 : CertTree := (.conflictDup 1 3 3 5)
theorem t56236_ok : checkTreeNode 11 72 9 [2,1,8,4,5,0,0,7,0,6] [] [] t56236 = true := by
  decide +kernel
def t56235 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56235_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,7,0,6] [8] [] t56235 = true := by
  decide +kernel
def t56234 : CertTree := (.advance 3 5 t92973)
theorem t56234_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,7,0,8,6] [] [] t56234 = true := by
  dsimp only [t56234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92973_ok]
  decide +kernel
def t56233 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c),(2,p 0x4a52)] [])
theorem t56233_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,7,8,0,6] [] [] t56233 = true := by
  decide +kernel
def t56232 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56232_ok : checkTreeNode 11 72 9 [2,1,0,4,5,8,7,0,0,6] [] [] t56232 = true := by
  decide +kernel
def t56231 : CertTree := (.conflictDup 1 3 3 5)
theorem t56231_ok : checkTreeNode 11 72 9 [2,1,8,4,5,0,7,0,0,6] [] [] t56231 = true := by
  decide +kernel
def t56230 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t56230_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,7,0,0,6] [8] [] t56230 = true := by
  decide +kernel
def t56229 : CertTree := (.advance 3 5 t92972)
theorem t56229_ok : checkTreeNode 11 72 9 [2,1,0,4,5,7,0,0,8,6] [] [] t56229 = true := by
  dsimp only [t56229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92972_ok]
  decide +kernel
def t56228 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(4167,p 0x4a52)] [])
theorem t56228_ok : checkTreeNode 11 72 9 [2,1,0,4,5,7,0,8,0,6] [] [] t56228 = true := by
  decide +kernel
def t56227 : CertTree := (.dual 9998 [(833,p 0x5552907128308414420834618830c2),(4167,p 0x4a52)] [])
theorem t56227_ok : checkTreeNode 11 72 9 [2,1,0,4,5,7,8,0,0,6] [] [] t56227 = true := by
  decide +kernel
def t56226 : CertTree := (.conflictDup 2 4 4 6)
theorem t56226_ok : checkTreeNode 11 72 9 [2,1,8,4,5,7,0,0,0,6] [] [] t56226 = true := by
  decide +kernel
def t56225 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t56225_ok : checkTreeNode 11 72 9 [2,1,0,4,5,7,0,0,0,6] [8] [] t56225 = true := by
  decide +kernel
def t56224 : CertTree := (.advance 3 5 t92971)
theorem t56224_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,8,6,7] [] [] t56224 = true := by
  dsimp only [t56224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92971_ok]
  decide +kernel
def t56223 : CertTree := (.advance 3 5 t92970)
theorem t56223_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,8,0,6,7] [] [] t56223 = true := by
  dsimp only [t56223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92970_ok]
  decide +kernel
def t56222 : CertTree := (.conflictDup 4 6 8 10)
theorem t56222_ok : checkTreeNode 11 72 9 [2,1,0,4,5,8,0,0,6,7] [] [] t56222 = true := by
  decide +kernel
def t56221 : CertTree := (.conflictDup 1 4 8 10)
theorem t56221_ok : checkTreeNode 11 72 9 [2,1,8,4,5,0,0,0,6,7] [] [] t56221 = true := by
  decide +kernel
def t56220 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t56220_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,0,6,7] [8] [] t56220 = true := by
  decide +kernel
def t56219 : CertTree := (.advance 3 5 t92969)
theorem t56219_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,7,6,8] [] [] t56219 = true := by
  dsimp only [t56219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92969_ok]
  decide +kernel
def t56218 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e4c731439882c518820c2),(666,p 0xa94a48a520528e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t56218_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,8,7,6,0] [] [] t56218 = true := by
  decide +kernel
def t56217 : CertTree := (.conflictDup 4 6 7 9)
theorem t56217_ok : checkTreeNode 11 72 9 [2,1,0,4,5,8,0,7,6,0] [] [] t56217 = true := by
  decide +kernel
def t56216 : CertTree := (.conflictDup 1 4 7 9)
theorem t56216_ok : checkTreeNode 11 72 9 [2,1,8,4,5,0,0,7,6,0] [] [] t56216 = true := by
  decide +kernel
def t56215 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56215_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,7,6,0] [8] [] t56215 = true := by
  decide +kernel
def t56214 : CertTree := (.advance 3 5 t92968)
theorem t56214_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,6,8,7] [] [] t56214 = true := by
  dsimp only [t56214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92968_ok]
  decide +kernel
def t56213 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(3,p 0x4a52)] [])
theorem t56213_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,8,6,0,7] [] [] t56213 = true := by
  decide +kernel
def t56212 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(4167,p 0x4a52)] [])
theorem t56212_ok : checkTreeNode 11 72 9 [2,1,0,4,5,8,0,6,0,7] [] [] t56212 = true := by
  decide +kernel
def t56211 : CertTree := (.conflictDup 1 3 3 5)
theorem t56211_ok : checkTreeNode 11 72 9 [2,1,8,4,5,0,0,6,0,7] [] [] t56211 = true := by
  decide +kernel
def t56210 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56210_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,6,0,7] [8] [] t56210 = true := by
  decide +kernel
def t56209 : CertTree := (.advance 3 5 t92967)
theorem t56209_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,6,7,8] [] [] t56209 = true := by
  dsimp only [t56209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92967_ok]
  decide +kernel
def t56208 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e4c731439882c518820c2),(666,p 0xa94a48a520528e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t56208_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,8,6,7,0] [] [] t56208 = true := by
  decide +kernel
def t56207 : CertTree := (.conflictDup 4 6 7 9)
theorem t56207_ok : checkTreeNode 11 72 9 [2,1,0,4,5,8,0,6,7,0] [] [] t56207 = true := by
  decide +kernel
def t56206 : CertTree := (.conflictDup 1 4 7 9)
theorem t56206_ok : checkTreeNode 11 72 9 [2,1,8,4,5,0,0,6,7,0] [] [] t56206 = true := by
  decide +kernel
def t56205 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56205_ok : checkTreeNode 11 72 9 [2,1,0,4,5,0,0,6,7,0] [8] [] t56205 = true := by
  decide +kernel
def t55727 : CertTree := (.dual 10000 [(294,p 0x20c51a58e1882),(1177,p 0x18c51648e1882),(882,p 0x18c51648a1082),(1176,p 0x18c51638a1082)] [])
theorem t55727_ok : checkTreeNode 11 72 9 [1,0,0,0,0,5,8,3,4,2] [] [] t55727 = true := by
  decide +kernel
def t55726 : CertTree := (.advance 7 10 t92033)
theorem t55726_ok : checkTreeNode 11 72 9 [1,0,0,0,8,5,0,3,4,2] [] [] t55726 = true := by
  dsimp only [t55726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92033_ok]
  decide +kernel
def t55725 : CertTree := (.advance 7 10 t92032)
theorem t55725_ok : checkTreeNode 11 72 9 [1,0,0,8,0,5,0,3,4,2] [] [] t55725 = true := by
  dsimp only [t55725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92032_ok]
  decide +kernel
def t55724 : CertTree := (.advance 7 10 t92031)
theorem t55724_ok : checkTreeNode 11 72 9 [1,0,8,0,0,5,0,3,4,2] [] [] t55724 = true := by
  dsimp only [t55724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92031_ok]
  decide +kernel
def t55723 : CertTree := (.conflictDup 0 2 7 10)
theorem t55723_ok : checkTreeNode 11 72 9 [1,8,0,0,0,5,0,3,4,2] [] [] t55723 = true := by
  decide +kernel
def t55722 : CertTree := (.dual 8 [(1,p 0x54839879a5922082),(1,p 0x739c69238a1082)] [])
theorem t55722_ok : checkTreeNode 11 72 9 [1,0,0,0,0,5,0,3,4,2] [8] [] t55722 = true := by
  decide +kernel
def t28985 : CertTree := (.branch false t56240 [(2,t56241),(5,t56242),(6,t56243),(7,t56244)])
theorem t28985_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,0,7,6] [] [] t28985 = true := by
  dsimp only [t28985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56240_ok,t56241_ok,t56242_ok,t56243_ok,t56244_ok]
  decide +kernel
def t28984 : CertTree := (.branch false t56235 [(2,t56236),(5,t56237),(6,t56238),(8,t56239)])
theorem t28984_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,7,0,6] [] [] t28984 = true := by
  dsimp only [t28984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56235_ok,t56236_ok,t56237_ok,t56238_ok,t56239_ok]
  decide +kernel
def t28983 : CertTree := (.branch false t56230 [(2,t56231),(5,t56232),(7,t56233),(8,t56234)])
theorem t28983_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,7,0,0,6] [] [] t28983 = true := by
  dsimp only [t28983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56230_ok,t56231_ok,t56232_ok,t56233_ok,t56234_ok]
  decide +kernel
def t28982 : CertTree := (.branch false t56225 [(2,t56226),(6,t56227),(7,t56228),(8,t56229)])
theorem t28982_ok : checkTreeNode 11 72 8 [2,1,0,4,5,7,0,0,0,6] [] [] t28982 = true := by
  dsimp only [t28982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56225_ok,t56226_ok,t56227_ok,t56228_ok,t56229_ok]
  decide +kernel
def t28981 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t28981_ok : checkTreeNode 11 72 8 [2,1,7,4,5,0,0,0,0,6] [] [] t28981 = true := by
  decide +kernel
def t28980 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t28980_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,0,0,6] [7] [] t28980 = true := by
  decide +kernel
def t28979 : CertTree := (.branch false t56220 [(2,t56221),(5,t56222),(6,t56223),(7,t56224)])
theorem t28979_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,0,6,7] [] [] t28979 = true := by
  dsimp only [t28979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56220_ok,t56221_ok,t56222_ok,t56223_ok,t56224_ok]
  decide +kernel
def t28978 : CertTree := (.branch false t56215 [(2,t56216),(5,t56217),(6,t56218),(9,t56219)])
theorem t28978_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,7,6,0] [] [] t28978 = true := by
  dsimp only [t28978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56215_ok,t56216_ok,t56217_ok,t56218_ok,t56219_ok]
  decide +kernel
def t28977 : CertTree := (.dual 9 [(1,p 0x1529492a520e44731439882c518828c2),(2,p 0x14a508420318c)] [])
theorem t28977_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,7,0,6,0] [] [] t28977 = true := by
  decide +kernel
def t28976 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730839439c834618830c2),(1667,p 0x294a2239ce),(833,p 0xa5284210)] [])
theorem t28976_ok : checkTreeNode 11 72 8 [2,1,0,4,5,7,0,0,6,0] [] [] t28976 = true := by
  decide +kernel
def t28975 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t28975_ok : checkTreeNode 11 72 8 [2,1,7,4,5,0,0,0,6,0] [] [] t28975 = true := by
  decide +kernel
def t28974 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t28974_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,0,6,0] [7] [] t28974 = true := by
  decide +kernel
def t28973 : CertTree := (.branch false t56210 [(2,t56211),(5,t56212),(6,t56213),(8,t56214)])
theorem t28973_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,6,0,7] [] [] t28973 = true := by
  dsimp only [t28973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56210_ok,t56211_ok,t56212_ok,t56213_ok,t56214_ok]
  decide +kernel
def t28972 : CertTree := (.branch false t56205 [(2,t56206),(5,t56207),(6,t56208),(9,t56209)])
theorem t28972_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,6,7,0] [] [] t28972 = true := by
  dsimp only [t28972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56205_ok,t56206_ok,t56207_ok,t56208_ok,t56209_ok]
  decide +kernel
def t28971 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e44831439882c518828c2),(3,p 0x2a4a52)] [])
theorem t28971_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,7,6,0,0] [] [] t28971 = true := by
  decide +kernel
def t28970 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t28970_ok : checkTreeNode 11 72 8 [2,1,0,4,5,7,0,6,0,0] [] [] t28970 = true := by
  decide +kernel
def t28969 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t28969_ok : checkTreeNode 11 72 8 [2,1,7,4,5,0,0,6,0,0] [] [] t28969 = true := by
  decide +kernel
def t28968 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t28968_ok : checkTreeNode 11 72 8 [2,1,0,4,5,0,0,6,0,0] [7] [] t28968 = true := by
  decide +kernel
def t28794 : CertTree := (.branch false t55722 [(1,t55723),(2,t55724),(3,t55725),(4,t55726),(6,t55727)])
theorem t28794_ok : checkTreeNode 11 72 8 [1,0,0,0,0,5,0,3,4,2] [] [] t28794 = true := by
  dsimp only [t28794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55722_ok,t55723_ok,t55724_ok,t55725_ok,t55726_ok,t55727_ok]
  decide +kernel
def t12094 : CertTree := (.branch false t28980 [(2,t28981),(5,t28982),(6,t28983),(7,t28984),(8,t28985)])
theorem t12094_ok : checkTreeNode 11 72 7 [2,1,0,4,5,0,0,0,0,6] [] [] t12094 = true := by
  dsimp only [t12094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28980_ok,t28981_ok,t28982_ok,t28983_ok,t28984_ok,t28985_ok]
  decide +kernel
def t12093 : CertTree := (.branch false t28974 [(2,t28975),(5,t28976),(6,t28977),(7,t28978),(9,t28979)])
theorem t12093_ok : checkTreeNode 11 72 7 [2,1,0,4,5,0,0,0,6,0] [] [] t12093 = true := by
  dsimp only [t12093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28974_ok,t28975_ok,t28976_ok,t28977_ok,t28978_ok,t28979_ok]
  decide +kernel
def t12092 : CertTree := (.branch false t28968 [(2,t28969),(5,t28970),(6,t28971),(8,t28972),(9,t28973)])
theorem t12092_ok : checkTreeNode 11 72 7 [2,1,0,4,5,0,0,6,0,0] [] [] t12092 = true := by
  dsimp only [t12092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28968_ok,t28969_ok,t28970_ok,t28971_ok,t28972_ok,t28973_ok]
  decide +kernel
def t12091 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12091_ok : checkTreeNode 11 72 7 [2,1,0,4,5,0,6,0,0,0] [] [] t12091 = true := by
  decide +kernel
def t12090 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12090_ok : checkTreeNode 11 72 7 [2,1,0,4,5,6,0,0,0,0] [] [] t12090 = true := by
  decide +kernel
def t12089 : CertTree := (.conflictDup 0 3 3 5)
theorem t12089_ok : checkTreeNode 11 72 7 [2,1,6,4,5,0,0,0,0,0] [] [] t12089 = true := by
  decide +kernel
def t12088 : CertTree := (.dual 30 [(1,p 0x555555548314398834518828c2),(2,p 0x55555544731431882c418820c2),(2,p 0x2aaaa79e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t12088_ok : checkTreeNode 11 72 7 [2,1,0,4,5,0,0,0,0,0] [6] [] t12088 = true := by
  decide +kernel
def t12045 : CertTree := (.advance 7 9 t28794)
theorem t12045_ok : checkTreeNode 11 72 7 [1,0,0,0,0,5,0,3,4,2] [] [] t12045 = true := by
  dsimp only [t12045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28794_ok]
  decide +kernel
def t3804 : CertTree := (.branch false t12088 [(2,t12089),(5,t12090),(6,t12091),(7,t12092),(8,t12093),(9,t12094)])
theorem t3804_ok : checkTreeNode 11 72 6 [2,1,0,4,5,0,0,0,0,0] [] [] t3804 = true := by
  dsimp only [t3804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12088_ok,t12089_ok,t12090_ok,t12091_ok,t12092_ok,t12093_ok,t12094_ok]
  decide +kernel
def t3803 : CertTree := (.dual 30 [(1,p 0x5555555511ca40c51852882942),(2,p 0x155555513c62902946),(2,p 0xaaaa9e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t3803_ok : checkTreeNode 11 72 6 [2,1,5,4,0,0,0,0,0,0] [] [] t3803 = true := by
  decide +kernel
def t3802 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394834518828c2),(2,p 0xaaaaaa89e31482c418820c2),(2,p 0xaaaa9e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t3802_ok : checkTreeNode 11 72 6 [2,1,0,4,0,0,0,0,0,0] [5] [] t3802 = true := by
  decide +kernel
def t3795 : CertTree := (.dual 40 [(1,p 0x2a79648e1882),(4,p 0x1e69648e1882),(1,p 0x1e69648a1082),(4,p 0x1e59648a1082),(5,p 0x1e59638a1082)] [])
theorem t3795_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,5,3,4,2] [] [] t3795 = true := by
  decide +kernel
def t3794 : CertTree := (.advance 8 10 t12045)
theorem t3794_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,0,3,4,2] [] [] t3794 = true := by
  dsimp only [t3794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12045_ok]
  decide +kernel
end Pure11L72
