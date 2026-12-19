import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227317 : CertTree := (.conflictDup 1 4 5 9)
theorem t227317_ok : checkTreeNode 11 72 16 [1,15,8,5,12,10,11,3,4,2] [] [] t227317 = true := by
  decide +kernel
def t227316 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t227316_ok : checkTreeNode 11 72 16 [1,0,8,5,12,10,11,3,4,2] [15] [] t227316 = true := by
  decide +kernel
def t223602 : CertTree := (.conflictDup 0 3 6 9)
theorem t223602_ok : checkTreeNode 11 72 15 [1,12,8,11,5,10,14,3,4,2] [] [] t223602 = true := by
  decide +kernel
def t223601 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t223601_ok : checkTreeNode 11 72 15 [1,12,8,11,5,10,0,3,4,2] [14] [] t223601 = true := by
  decide +kernel
def t223600 : CertTree := (.conflictDup 2 4 6 9)
theorem t223600_ok : checkTreeNode 11 72 15 [1,11,8,13,5,10,14,3,4,2] [] [] t223600 = true := by
  decide +kernel
def t223599 : CertTree := (.dual 1 [] [])
theorem t223599_ok : checkTreeNode 11 72 15 [1,11,8,13,5,10,0,3,4,2] [14] [] t223599 = true := by
  decide +kernel
def t223598 : CertTree := (.conflictDup 2 5 6 10)
theorem t223598_ok : checkTreeNode 11 72 15 [1,12,8,10,5,11,14,3,4,2] [] [] t223598 = true := by
  decide +kernel
def t223597 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t223597_ok : checkTreeNode 11 72 15 [1,12,8,10,5,11,0,3,4,2] [14] [] t223597 = true := by
  decide +kernel
def t223596 : CertTree := (.conflictDup 1 4 5 10)
theorem t223596_ok : checkTreeNode 11 72 15 [1,11,14,5,10,8,13,3,4,2] [] [] t223596 = true := by
  decide +kernel
def t223595 : CertTree := (.dual 1 [] [])
theorem t223595_ok : checkTreeNode 11 72 15 [1,11,0,5,10,8,13,3,4,2] [14] [] t223595 = true := by
  decide +kernel
def t223594 : CertTree := (.conflictDup 0 3 6 10)
theorem t223594_ok : checkTreeNode 11 72 15 [1,12,10,5,11,8,14,3,4,2] [] [] t223594 = true := by
  decide +kernel
def t223593 : CertTree := (.dual 8 [(1,p 0x2a51cc)] [])
theorem t223593_ok : checkTreeNode 11 72 15 [1,12,10,5,11,8,0,3,4,2] [14] [] t223593 = true := by
  decide +kernel
def t223592 : CertTree := (.conflictDup 0 2 6 8)
theorem t223592_ok : checkTreeNode 11 72 15 [1,14,11,5,8,10,12,3,4,2] [] [] t223592 = true := by
  decide +kernel
def t223591 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t223591_ok : checkTreeNode 11 72 15 [1,0,11,5,8,10,12,3,4,2] [14] [] t223591 = true := by
  decide +kernel
def t223590 : CertTree := (.branch false t227316 [(1,t227317)])
theorem t223590_ok : checkTreeNode 11 72 15 [1,0,8,5,12,10,11,3,4,2] [] [] t223590 = true := by
  dsimp only [t223590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227316_ok,t227317_ok]
  decide +kernel
def t223589 : CertTree := (.conflictDup 3 5 6 9)
theorem t223589_ok : checkTreeNode 11 72 15 [1,12,5,10,11,8,14,3,4,2] [] [] t223589 = true := by
  decide +kernel
def t223588 : CertTree := (.dual 8 [(1,p 0x2a51cc)] [])
theorem t223588_ok : checkTreeNode 11 72 15 [1,12,5,10,11,8,0,3,4,2] [14] [] t223588 = true := by
  decide +kernel
def t214735 : CertTree := (.branch false t223601 [(6,t223602)])
theorem t214735_ok : checkTreeNode 11 72 14 [1,12,8,11,5,10,0,3,4,2] [] [] t214735 = true := by
  dsimp only [t214735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223601_ok,t223602_ok]
  decide +kernel
def t214734 : CertTree := (.conflictDup 0 3 6 9)
theorem t214734_ok : checkTreeNode 11 72 14 [1,11,8,0,5,10,13,3,4,2] [] [] t214734 = true := by
  decide +kernel
def t214733 : CertTree := (.branch false t223599 [(6,t223600)])
theorem t214733_ok : checkTreeNode 11 72 14 [1,11,8,13,5,10,0,3,4,2] [] [] t214733 = true := by
  dsimp only [t214733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223599_ok,t223600_ok]
  decide +kernel
def t214732 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t214732_ok : checkTreeNode 11 72 14 [1,11,8,0,5,10,0,3,4,2] [13] [] t214732 = true := by
  decide +kernel
def t214731 : CertTree := (.branch false t223597 [(6,t223598)])
theorem t214731_ok : checkTreeNode 11 72 14 [1,12,8,10,5,11,0,3,4,2] [] [] t214731 = true := by
  dsimp only [t214731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223597_ok,t223598_ok]
  decide +kernel
def t214730 : CertTree := (.conflictDup 0 3 6 9)
theorem t214730_ok : checkTreeNode 11 72 14 [1,11,8,10,5,0,13,3,4,2] [] [] t214730 = true := by
  decide +kernel
def t214729 : CertTree := (.conflictDup 2 4 4 6)
theorem t214729_ok : checkTreeNode 11 72 14 [1,11,8,10,5,13,0,3,4,2] [] [] t214729 = true := by
  decide +kernel
def t214728 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t214728_ok : checkTreeNode 11 72 14 [1,11,8,10,5,0,0,3,4,2] [13] [] t214728 = true := by
  decide +kernel
def t214727 : CertTree := (.branch false t223595 [(2,t223596)])
theorem t214727_ok : checkTreeNode 11 72 14 [1,11,0,5,10,8,13,3,4,2] [] [] t214727 = true := by
  dsimp only [t214727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223595_ok,t223596_ok]
  decide +kernel
def t214726 : CertTree := (.conflictDup 2 4 4 6)
theorem t214726_ok : checkTreeNode 11 72 14 [1,11,13,5,10,8,0,3,4,2] [] [] t214726 = true := by
  decide +kernel
def t214725 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t214725_ok : checkTreeNode 11 72 14 [1,11,0,5,10,8,0,3,4,2] [13] [] t214725 = true := by
  decide +kernel
def t214724 : CertTree := (.branch false t223593 [(6,t223594)])
theorem t214724_ok : checkTreeNode 11 72 14 [1,12,10,5,11,8,0,3,4,2] [] [] t214724 = true := by
  dsimp only [t214724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223593_ok,t223594_ok]
  decide +kernel
def t214723 : CertTree := (.conflictDup 0 3 6 10)
theorem t214723_ok : checkTreeNode 11 72 14 [1,11,10,5,0,8,13,3,4,2] [] [] t214723 = true := by
  decide +kernel
def t214722 : CertTree := (.conflictDup 1 3 4 6)
theorem t214722_ok : checkTreeNode 11 72 14 [1,11,10,5,13,8,0,3,4,2] [] [] t214722 = true := by
  decide +kernel
def t214721 : CertTree := (.dual 1 [] [])
theorem t214721_ok : checkTreeNode 11 72 14 [1,11,10,5,0,8,0,3,4,2] [13] [] t214721 = true := by
  decide +kernel
def t214720 : CertTree := (.branch false t223591 [(1,t223592)])
theorem t214720_ok : checkTreeNode 11 72 14 [1,0,11,5,8,10,12,3,4,2] [] [] t214720 = true := by
  dsimp only [t214720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223591_ok,t223592_ok]
  decide +kernel
def t214719 : CertTree := (.advance 6 8 t223590)
theorem t214719_ok : checkTreeNode 11 72 14 [1,0,8,5,12,10,11,3,4,2] [] [] t214719 = true := by
  dsimp only [t214719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223590_ok]
  decide +kernel
def t214718 : CertTree := (.conflictDup 1 3 6 8)
theorem t214718_ok : checkTreeNode 11 72 14 [1,11,5,0,10,8,13,3,4,2] [] [] t214718 = true := by
  decide +kernel
def t214717 : CertTree := (.conflictDup 2 4 4 6)
theorem t214717_ok : checkTreeNode 11 72 14 [1,11,5,13,10,8,0,3,4,2] [] [] t214717 = true := by
  decide +kernel
def t214716 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t214716_ok : checkTreeNode 11 72 14 [1,11,5,0,10,8,0,3,4,2] [13] [] t214716 = true := by
  decide +kernel
def t214715 : CertTree := (.branch false t223588 [(6,t223589)])
theorem t214715_ok : checkTreeNode 11 72 14 [1,12,5,10,11,8,0,3,4,2] [] [] t214715 = true := by
  dsimp only [t214715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223588_ok,t223589_ok]
  decide +kernel
def t214714 : CertTree := (.conflictDup 1 3 6 8)
theorem t214714_ok : checkTreeNode 11 72 14 [1,11,5,0,8,10,13,3,4,2] [] [] t214714 = true := by
  decide +kernel
def t214713 : CertTree := (.conflictDup 2 4 4 6)
theorem t214713_ok : checkTreeNode 11 72 14 [1,11,5,13,8,10,0,3,4,2] [] [] t214713 = true := by
  decide +kernel
def t214712 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t214712_ok : checkTreeNode 11 72 14 [1,11,5,0,8,10,0,3,4,2] [13] [] t214712 = true := by
  decide +kernel
def t196625 : CertTree := (.conflictDup 2 4 6 10)
theorem t196625_ok : checkTreeNode 11 72 13 [1,0,10,11,5,8,12,3,4,2] [] [] t196625 = true := by
  decide +kernel
def t196624 : CertTree := (.conflictDup 0 2 4 6)
theorem t196624_ok : checkTreeNode 11 72 13 [1,12,10,11,5,8,0,3,4,2] [] [] t196624 = true := by
  decide +kernel
def t196623 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196623_ok : checkTreeNode 11 72 13 [1,0,10,11,5,8,0,3,4,2] [12] [] t196623 = true := by
  decide +kernel
def t196622 : CertTree := (.conflictDup 2 5 5 7)
theorem t196622_ok : checkTreeNode 11 72 13 [1,0,10,8,5,11,12,3,4,2] [] [] t196622 = true := by
  decide +kernel
def t196621 : CertTree := (.conflictDup 0 2 3 5)
theorem t196621_ok : checkTreeNode 11 72 13 [1,12,10,8,5,11,0,3,4,2] [] [] t196621 = true := by
  decide +kernel
def t196620 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196620_ok : checkTreeNode 11 72 13 [1,0,10,8,5,11,0,3,4,2] [12] [] t196620 = true := by
  decide +kernel
def t196619 : CertTree := (.conflictDup 3 5 6 9)
theorem t196619_ok : checkTreeNode 11 72 13 [1,0,8,12,5,11,10,3,4,2] [] [] t196619 = true := by
  decide +kernel
def t196618 : CertTree := (.conflictDup 0 2 6 8)
theorem t196618_ok : checkTreeNode 11 72 13 [1,12,8,0,5,11,10,3,4,2] [] [] t196618 = true := by
  decide +kernel
def t196617 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t196617_ok : checkTreeNode 11 72 13 [1,0,8,0,5,11,10,3,4,2] [12] [] t196617 = true := by
  decide +kernel
def t196616 : CertTree := (.conflictDup 2 4 6 10)
theorem t196616_ok : checkTreeNode 11 72 13 [1,0,8,12,5,10,11,3,4,2] [] [] t196616 = true := by
  decide +kernel
def t196615 : CertTree := (.conflictDup 1 3 6 10)
theorem t196615_ok : checkTreeNode 11 72 13 [1,12,8,0,5,10,11,3,4,2] [] [] t196615 = true := by
  decide +kernel
def t196614 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t196614_ok : checkTreeNode 11 72 13 [1,0,8,0,5,10,11,3,4,2] [12] [] t196614 = true := by
  decide +kernel
def t196613 : CertTree := (.conflictDup 2 4 6 9)
theorem t196613_ok : checkTreeNode 11 72 13 [1,0,8,11,5,10,12,3,4,2] [] [] t196613 = true := by
  decide +kernel
def t196612 : CertTree := (.advance 0 2 t214735)
theorem t196612_ok : checkTreeNode 11 72 13 [1,12,8,11,5,10,0,3,4,2] [] [] t196612 = true := by
  dsimp only [t196612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214735_ok]
  decide +kernel
def t196611 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196611_ok : checkTreeNode 11 72 13 [1,0,8,11,5,10,0,3,4,2] [12] [] t196611 = true := by
  decide +kernel
def t196610 : CertTree := (.branch false t214732 [(3,t214733),(6,t214734)])
theorem t196610_ok : checkTreeNode 11 72 13 [1,11,8,0,5,10,0,3,4,2] [] [] t196610 = true := by
  dsimp only [t196610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214732_ok,t214733_ok,t214734_ok]
  decide +kernel
def t196609 : CertTree := (.conflictDup 3 5 6 8)
theorem t196609_ok : checkTreeNode 11 72 13 [1,0,8,10,5,11,12,3,4,2] [] [] t196609 = true := by
  decide +kernel
def t196608 : CertTree := (.advance 0 2 t214731)
theorem t196608_ok : checkTreeNode 11 72 13 [1,12,8,10,5,11,0,3,4,2] [] [] t196608 = true := by
  dsimp only [t196608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214731_ok]
  decide +kernel
def t196607 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196607_ok : checkTreeNode 11 72 13 [1,0,8,10,5,11,0,3,4,2] [12] [] t196607 = true := by
  decide +kernel
def t196606 : CertTree := (.branch false t214728 [(5,t214729),(6,t214730)])
theorem t196606_ok : checkTreeNode 11 72 13 [1,11,8,10,5,0,0,3,4,2] [] [] t196606 = true := by
  dsimp only [t196606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214728_ok,t214729_ok,t214730_ok]
  decide +kernel
def t196605 : CertTree := (.conflictDup 3 5 6 8)
theorem t196605_ok : checkTreeNode 11 72 13 [1,0,11,5,10,8,12,3,4,2] [] [] t196605 = true := by
  decide +kernel
def t196604 : CertTree := (.conflictDup 1 3 3 6)
theorem t196604_ok : checkTreeNode 11 72 13 [1,12,11,5,10,8,0,3,4,2] [] [] t196604 = true := by
  decide +kernel
def t196603 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196603_ok : checkTreeNode 11 72 13 [1,0,11,5,10,8,0,3,4,2] [12] [] t196603 = true := by
  decide +kernel
def t196602 : CertTree := (.branch false t214725 [(2,t214726),(6,t214727)])
theorem t196602_ok : checkTreeNode 11 72 13 [1,11,0,5,10,8,0,3,4,2] [] [] t196602 = true := by
  dsimp only [t196602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214725_ok,t214726_ok,t214727_ok]
  decide +kernel
def t196601 : CertTree := (.conflictDup 4 6 6 10)
theorem t196601_ok : checkTreeNode 11 72 13 [1,0,10,5,12,8,11,3,4,2] [] [] t196601 = true := by
  decide +kernel
def t196600 : CertTree := (.conflictDup 0 4 5 10)
theorem t196600_ok : checkTreeNode 11 72 13 [1,12,10,5,0,8,11,3,4,2] [] [] t196600 = true := by
  decide +kernel
def t196599 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196599_ok : checkTreeNode 11 72 13 [1,0,10,5,0,8,11,3,4,2] [12] [] t196599 = true := by
  decide +kernel
def t196598 : CertTree := (.conflictDup 4 6 6 9)
theorem t196598_ok : checkTreeNode 11 72 13 [1,0,10,5,11,8,12,3,4,2] [] [] t196598 = true := by
  decide +kernel
def t196597 : CertTree := (.advance 0 2 t214724)
theorem t196597_ok : checkTreeNode 11 72 13 [1,12,10,5,11,8,0,3,4,2] [] [] t196597 = true := by
  dsimp only [t196597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214724_ok]
  decide +kernel
def t196596 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196596_ok : checkTreeNode 11 72 13 [1,0,10,5,11,8,0,3,4,2] [12] [] t196596 = true := by
  decide +kernel
def t196595 : CertTree := (.branch false t214721 [(4,t214722),(6,t214723)])
theorem t196595_ok : checkTreeNode 11 72 13 [1,11,10,5,0,8,0,3,4,2] [] [] t196595 = true := by
  dsimp only [t196595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214721_ok,t214722_ok,t214723_ok]
  decide +kernel
def t196594 : CertTree := (.advance 3 5 t214720)
theorem t196594_ok : checkTreeNode 11 72 13 [1,0,11,5,8,10,12,3,4,2] [] [] t196594 = true := by
  dsimp only [t196594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214720_ok]
  decide +kernel
def t196593 : CertTree := (.conflictDup 1 3 3 6)
theorem t196593_ok : checkTreeNode 11 72 13 [1,12,11,5,8,10,0,3,4,2] [] [] t196593 = true := by
  decide +kernel
def t196592 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196592_ok : checkTreeNode 11 72 13 [1,0,11,5,8,10,0,3,4,2] [12] [] t196592 = true := by
  decide +kernel
def t196591 : CertTree := (.advance 2 4 t214719)
theorem t196591_ok : checkTreeNode 11 72 13 [1,0,8,5,12,10,11,3,4,2] [] [] t196591 = true := by
  dsimp only [t196591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214719_ok]
  decide +kernel
def t196590 : CertTree := (.conflictDup 1 3 6 10)
theorem t196590_ok : checkTreeNode 11 72 13 [1,12,8,5,0,10,11,3,4,2] [] [] t196590 = true := by
  decide +kernel
def t196589 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196589_ok : checkTreeNode 11 72 13 [1,0,8,5,0,10,11,3,4,2] [12] [] t196589 = true := by
  decide +kernel
def t196588 : CertTree := (.conflictDup 4 6 6 10)
theorem t196588_ok : checkTreeNode 11 72 13 [1,0,8,5,11,10,12,3,4,2] [] [] t196588 = true := by
  decide +kernel
def t196587 : CertTree := (.conflictDup 0 3 4 6)
theorem t196587_ok : checkTreeNode 11 72 13 [1,12,8,5,11,10,0,3,4,2] [] [] t196587 = true := by
  decide +kernel
def t196586 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196586_ok : checkTreeNode 11 72 13 [1,0,8,5,11,10,0,3,4,2] [12] [] t196586 = true := by
  decide +kernel
def t196585 : CertTree := (.conflictDup 3 5 6 10)
theorem t196585_ok : checkTreeNode 11 72 13 [1,0,5,11,10,8,12,3,4,2] [] [] t196585 = true := by
  decide +kernel
def t196584 : CertTree := (.conflictDup 0 3 4 6)
theorem t196584_ok : checkTreeNode 11 72 13 [1,12,5,11,10,8,0,3,4,2] [] [] t196584 = true := by
  decide +kernel
def t196583 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196583_ok : checkTreeNode 11 72 13 [1,0,5,11,10,8,0,3,4,2] [12] [] t196583 = true := by
  decide +kernel
def t196582 : CertTree := (.branch false t214716 [(3,t214717),(6,t214718)])
theorem t196582_ok : checkTreeNode 11 72 13 [1,11,5,0,10,8,0,3,4,2] [] [] t196582 = true := by
  dsimp only [t196582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214716_ok,t214717_ok,t214718_ok]
  decide +kernel
def t196581 : CertTree := (.conflictDup 4 6 6 10)
theorem t196581_ok : checkTreeNode 11 72 13 [1,0,5,10,12,8,11,3,4,2] [] [] t196581 = true := by
  decide +kernel
def t196580 : CertTree := (.conflictDup 0 3 6 9)
theorem t196580_ok : checkTreeNode 11 72 13 [1,12,5,10,0,8,11,3,4,2] [] [] t196580 = true := by
  decide +kernel
def t196579 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196579_ok : checkTreeNode 11 72 13 [1,0,5,10,0,8,11,3,4,2] [12] [] t196579 = true := by
  decide +kernel
def t196578 : CertTree := (.conflictDup 3 5 6 10)
theorem t196578_ok : checkTreeNode 11 72 13 [1,0,5,10,11,8,12,3,4,2] [] [] t196578 = true := by
  decide +kernel
def t196577 : CertTree := (.advance 0 2 t214715)
theorem t196577_ok : checkTreeNode 11 72 13 [1,12,5,10,11,8,0,3,4,2] [] [] t196577 = true := by
  dsimp only [t196577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214715_ok]
  decide +kernel
def t196576 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196576_ok : checkTreeNode 11 72 13 [1,0,5,10,11,8,0,3,4,2] [12] [] t196576 = true := by
  decide +kernel
def t196575 : CertTree := (.conflictDup 3 5 6 9)
theorem t196575_ok : checkTreeNode 11 72 13 [1,0,5,11,8,10,12,3,4,2] [] [] t196575 = true := by
  decide +kernel
def t196574 : CertTree := (.conflictDup 0 3 4 6)
theorem t196574_ok : checkTreeNode 11 72 13 [1,12,5,11,8,10,0,3,4,2] [] [] t196574 = true := by
  decide +kernel
def t196573 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196573_ok : checkTreeNode 11 72 13 [1,0,5,11,8,10,0,3,4,2] [12] [] t196573 = true := by
  decide +kernel
def t196572 : CertTree := (.branch false t214712 [(3,t214713),(6,t214714)])
theorem t196572_ok : checkTreeNode 11 72 13 [1,11,5,0,8,10,0,3,4,2] [] [] t196572 = true := by
  dsimp only [t196572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214712_ok,t214713_ok,t214714_ok]
  decide +kernel
def t196571 : CertTree := (.conflictDup 4 6 6 9)
theorem t196571_ok : checkTreeNode 11 72 13 [1,0,5,10,8,11,12,3,4,2] [] [] t196571 = true := by
  decide +kernel
def t196570 : CertTree := (.conflictDup 0 3 3 5)
theorem t196570_ok : checkTreeNode 11 72 13 [1,12,5,10,8,11,0,3,4,2] [] [] t196570 = true := by
  decide +kernel
def t196569 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196569_ok : checkTreeNode 11 72 13 [1,0,5,10,8,11,0,3,4,2] [12] [] t196569 = true := by
  decide +kernel
def t196568 : CertTree := (.conflictDup 3 5 6 10)
theorem t196568_ok : checkTreeNode 11 72 13 [1,0,5,8,12,10,11,3,4,2] [] [] t196568 = true := by
  decide +kernel
def t196567 : CertTree := (.conflictDup 0 3 6 9)
theorem t196567_ok : checkTreeNode 11 72 13 [1,12,5,8,0,10,11,3,4,2] [] [] t196567 = true := by
  decide +kernel
def t196566 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196566_ok : checkTreeNode 11 72 13 [1,0,5,8,0,10,11,3,4,2] [12] [] t196566 = true := by
  decide +kernel
def t196565 : CertTree := (.conflictDup 4 6 6 10)
theorem t196565_ok : checkTreeNode 11 72 13 [1,0,5,8,11,10,12,3,4,2] [] [] t196565 = true := by
  decide +kernel
def t196564 : CertTree := (.conflictDup 0 2 2 4)
theorem t196564_ok : checkTreeNode 11 72 13 [1,12,5,8,11,10,0,3,4,2] [] [] t196564 = true := by
  decide +kernel
def t196563 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196563_ok : checkTreeNode 11 72 13 [1,0,5,8,11,10,0,3,4,2] [12] [] t196563 = true := by
  decide +kernel
def t196562 : CertTree := (.conflictDup 4 6 6 10)
theorem t196562_ok : checkTreeNode 11 72 13 [1,0,5,8,10,11,12,3,4,2] [] [] t196562 = true := by
  decide +kernel
def t196561 : CertTree := (.conflictDup 0 3 3 5)
theorem t196561_ok : checkTreeNode 11 72 13 [1,12,5,8,10,11,0,3,4,2] [] [] t196561 = true := by
  decide +kernel
def t196560 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196560_ok : checkTreeNode 11 72 13 [1,0,5,8,10,11,0,3,4,2] [12] [] t196560 = true := by
  decide +kernel
def t168213 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t168213_ok : checkTreeNode 11 72 12 [1,0,10,0,5,8,11,3,4,2] [] [] t168213 = true := by
  decide +kernel
def t168212 : CertTree := (.branch false t196623 [(1,t196624),(6,t196625)])
theorem t168212_ok : checkTreeNode 11 72 12 [1,0,10,11,5,8,0,3,4,2] [] [] t168212 = true := by
  dsimp only [t168212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196623_ok,t196624_ok,t196625_ok]
  decide +kernel
def t168211 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t168211_ok : checkTreeNode 11 72 12 [1,11,10,0,5,8,0,3,4,2] [] [] t168211 = true := by
  decide +kernel
def t168210 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t168210_ok : checkTreeNode 11 72 12 [1,0,10,0,5,8,0,3,4,2] [11] [] t168210 = true := by
  decide +kernel
def t168209 : CertTree := (.conflictDup 2 4 6 9)
theorem t168209_ok : checkTreeNode 11 72 12 [1,0,10,8,5,0,11,3,4,2] [] [] t168209 = true := by
  decide +kernel
def t168208 : CertTree := (.branch false t196620 [(1,t196621),(6,t196622)])
theorem t168208_ok : checkTreeNode 11 72 12 [1,0,10,8,5,11,0,3,4,2] [] [] t168208 = true := by
  dsimp only [t168208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196620_ok,t196621_ok,t196622_ok]
  decide +kernel
def t168207 : CertTree := (.dual 10000 [(3333,p 0x22318c),(3334,p 0x1e318c)] [])
theorem t168207_ok : checkTreeNode 11 72 12 [1,11,10,8,5,0,0,3,4,2] [] [] t168207 = true := by
  decide +kernel
def t168206 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t168206_ok : checkTreeNode 11 72 12 [1,0,10,8,5,0,0,3,4,2] [11] [] t168206 = true := by
  decide +kernel
def t168205 : CertTree := (.branch false t196617 [(1,t196618),(3,t196619)])
theorem t168205_ok : checkTreeNode 11 72 12 [1,0,8,0,5,11,10,3,4,2] [] [] t168205 = true := by
  dsimp only [t168205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196617_ok,t196618_ok,t196619_ok]
  decide +kernel
def t168204 : CertTree := (.conflictDup 2 4 6 10)
theorem t168204_ok : checkTreeNode 11 72 12 [1,0,8,11,5,0,10,3,4,2] [] [] t168204 = true := by
  decide +kernel
def t168203 : CertTree := (.conflictDup 1 3 6 10)
theorem t168203_ok : checkTreeNode 11 72 12 [1,11,8,0,5,0,10,3,4,2] [] [] t168203 = true := by
  decide +kernel
def t168202 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t168202_ok : checkTreeNode 11 72 12 [1,0,8,0,5,0,10,3,4,2] [11] [] t168202 = true := by
  decide +kernel
def t168201 : CertTree := (.branch false t196614 [(1,t196615),(3,t196616)])
theorem t168201_ok : checkTreeNode 11 72 12 [1,0,8,0,5,10,11,3,4,2] [] [] t168201 = true := by
  dsimp only [t168201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196614_ok,t196615_ok,t196616_ok]
  decide +kernel
def t168200 : CertTree := (.branch false t196611 [(1,t196612),(6,t196613)])
theorem t168200_ok : checkTreeNode 11 72 12 [1,0,8,11,5,10,0,3,4,2] [] [] t168200 = true := by
  dsimp only [t168200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196611_ok,t196612_ok,t196613_ok]
  decide +kernel
def t168199 : CertTree := (.advance 0 2 t196610)
theorem t168199_ok : checkTreeNode 11 72 12 [1,11,8,0,5,10,0,3,4,2] [] [] t168199 = true := by
  dsimp only [t168199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196610_ok]
  decide +kernel
def t168198 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t168198_ok : checkTreeNode 11 72 12 [1,0,8,0,5,10,0,3,4,2] [11] [] t168198 = true := by
  decide +kernel
def t168197 : CertTree := (.conflictDup 2 4 6 9)
theorem t168197_ok : checkTreeNode 11 72 12 [1,0,8,10,5,0,11,3,4,2] [] [] t168197 = true := by
  decide +kernel
def t168196 : CertTree := (.branch false t196607 [(1,t196608),(6,t196609)])
theorem t168196_ok : checkTreeNode 11 72 12 [1,0,8,10,5,11,0,3,4,2] [] [] t168196 = true := by
  dsimp only [t168196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196607_ok,t196608_ok,t196609_ok]
  decide +kernel
def t168195 : CertTree := (.advance 0 2 t196606)
theorem t168195_ok : checkTreeNode 11 72 12 [1,11,8,10,5,0,0,3,4,2] [] [] t168195 = true := by
  dsimp only [t168195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196606_ok]
  decide +kernel
def t168194 : CertTree := (.dual 16 [(1,p 0x154c9314318818c3162882),(2,p 0x4cd18c50e1082),(1,p 0xd18c50a1082)] [])
theorem t168194_ok : checkTreeNode 11 72 12 [1,0,8,10,5,0,0,3,4,2] [11] [] t168194 = true := by
  decide +kernel
def t168193 : CertTree := (.conflictDup 4 6 6 9)
theorem t168193_ok : checkTreeNode 11 72 12 [1,0,0,5,10,8,11,3,4,2] [] [] t168193 = true := by
  decide +kernel
def t168192 : CertTree := (.branch false t196603 [(1,t196604),(6,t196605)])
theorem t168192_ok : checkTreeNode 11 72 12 [1,0,11,5,10,8,0,3,4,2] [] [] t168192 = true := by
  dsimp only [t168192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196603_ok,t196604_ok,t196605_ok]
  decide +kernel
def t168191 : CertTree := (.advance 0 2 t196602)
theorem t168191_ok : checkTreeNode 11 72 12 [1,11,0,5,10,8,0,3,4,2] [] [] t168191 = true := by
  dsimp only [t168191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196602_ok]
  decide +kernel
def t168190 : CertTree := (.dual 10004 [(78,p 0x1528e612728939069a2882),(310,p 0xa9273073945922082),(620,p 0x5493985922082),(310,p 0x5483985922082),(232,p 0x739c48a1082),(698,p 0xa1082)] [])
theorem t168190_ok : checkTreeNode 11 72 12 [1,0,0,5,10,8,0,3,4,2] [11] [] t168190 = true := by
  decide +kernel
def t168189 : CertTree := (.branch false t196599 [(1,t196600),(4,t196601)])
theorem t168189_ok : checkTreeNode 11 72 12 [1,0,10,5,0,8,11,3,4,2] [] [] t168189 = true := by
  dsimp only [t168189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196599_ok,t196600_ok,t196601_ok]
  decide +kernel
def t168188 : CertTree := (.branch false t196596 [(1,t196597),(6,t196598)])
theorem t168188_ok : checkTreeNode 11 72 12 [1,0,10,5,11,8,0,3,4,2] [] [] t168188 = true := by
  dsimp only [t168188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196596_ok,t196597_ok,t196598_ok]
  decide +kernel
def t168187 : CertTree := (.advance 0 2 t196595)
theorem t168187_ok : checkTreeNode 11 72 12 [1,11,10,5,0,8,0,3,4,2] [] [] t168187 = true := by
  dsimp only [t168187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196595_ok]
  decide +kernel
def t168186 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t168186_ok : checkTreeNode 11 72 12 [1,0,10,5,0,8,0,3,4,2] [11] [] t168186 = true := by
  decide +kernel
def t168185 : CertTree := (.conflictDup 4 6 6 9)
theorem t168185_ok : checkTreeNode 11 72 12 [1,0,0,5,8,10,11,3,4,2] [] [] t168185 = true := by
  decide +kernel
def t168184 : CertTree := (.branch false t196592 [(1,t196593),(6,t196594)])
theorem t168184_ok : checkTreeNode 11 72 12 [1,0,11,5,8,10,0,3,4,2] [] [] t168184 = true := by
  dsimp only [t168184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196592_ok,t196593_ok,t196594_ok]
  decide +kernel
def t168183 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t168183_ok : checkTreeNode 11 72 12 [1,11,0,5,8,10,0,3,4,2] [] [] t168183 = true := by
  decide +kernel
def t168182 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t168182_ok : checkTreeNode 11 72 12 [1,0,0,5,8,10,0,3,4,2] [11] [] t168182 = true := by
  decide +kernel
def t168181 : CertTree := (.branch false t196589 [(1,t196590),(4,t196591)])
theorem t168181_ok : checkTreeNode 11 72 12 [1,0,8,5,0,10,11,3,4,2] [] [] t168181 = true := by
  dsimp only [t168181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196589_ok,t196590_ok,t196591_ok]
  decide +kernel
def t168180 : CertTree := (.branch false t196586 [(1,t196587),(6,t196588)])
theorem t168180_ok : checkTreeNode 11 72 12 [1,0,8,5,11,10,0,3,4,2] [] [] t168180 = true := by
  dsimp only [t168180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196586_ok,t196587_ok,t196588_ok]
  decide +kernel
def t168179 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t168179_ok : checkTreeNode 11 72 12 [1,11,8,5,0,10,0,3,4,2] [] [] t168179 = true := by
  decide +kernel
def t168178 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t168178_ok : checkTreeNode 11 72 12 [1,0,8,5,0,10,0,3,4,2] [11] [] t168178 = true := by
  decide +kernel
def t168177 : CertTree := (.conflictDup 4 6 6 9)
theorem t168177_ok : checkTreeNode 11 72 12 [1,0,5,0,10,8,11,3,4,2] [] [] t168177 = true := by
  decide +kernel
def t168176 : CertTree := (.branch false t196583 [(1,t196584),(6,t196585)])
theorem t168176_ok : checkTreeNode 11 72 12 [1,0,5,11,10,8,0,3,4,2] [] [] t168176 = true := by
  dsimp only [t168176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196583_ok,t196584_ok,t196585_ok]
  decide +kernel
def t168175 : CertTree := (.advance 0 2 t196582)
theorem t168175_ok : checkTreeNode 11 72 12 [1,11,5,0,10,8,0,3,4,2] [] [] t168175 = true := by
  dsimp only [t168175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196582_ok]
  decide +kernel
def t168174 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t168174_ok : checkTreeNode 11 72 12 [1,0,5,0,10,8,0,3,4,2] [11] [] t168174 = true := by
  decide +kernel
def t168173 : CertTree := (.branch false t196579 [(1,t196580),(4,t196581)])
theorem t168173_ok : checkTreeNode 11 72 12 [1,0,5,10,0,8,11,3,4,2] [] [] t168173 = true := by
  dsimp only [t168173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196579_ok,t196580_ok,t196581_ok]
  decide +kernel
def t168172 : CertTree := (.branch false t196576 [(1,t196577),(6,t196578)])
theorem t168172_ok : checkTreeNode 11 72 12 [1,0,5,10,11,8,0,3,4,2] [] [] t168172 = true := by
  dsimp only [t168172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196576_ok,t196577_ok,t196578_ok]
  decide +kernel
def t168171 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t168171_ok : checkTreeNode 11 72 12 [1,11,5,10,0,8,0,3,4,2] [] [] t168171 = true := by
  decide +kernel
def t168170 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t168170_ok : checkTreeNode 11 72 12 [1,0,5,10,0,8,0,3,4,2] [11] [] t168170 = true := by
  decide +kernel
def t168169 : CertTree := (.conflictDup 4 6 6 10)
theorem t168169_ok : checkTreeNode 11 72 12 [1,0,5,0,8,11,10,3,4,2] [] [] t168169 = true := by
  decide +kernel
def t168168 : CertTree := (.conflictDup 3 5 6 10)
theorem t168168_ok : checkTreeNode 11 72 12 [1,0,5,11,8,0,10,3,4,2] [] [] t168168 = true := by
  decide +kernel
def t168167 : CertTree := (.conflictDup 0 3 6 9)
theorem t168167_ok : checkTreeNode 11 72 12 [1,11,5,0,8,0,10,3,4,2] [] [] t168167 = true := by
  decide +kernel
def t168166 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t168166_ok : checkTreeNode 11 72 12 [1,0,5,0,8,0,10,3,4,2] [11] [] t168166 = true := by
  decide +kernel
def t168165 : CertTree := (.conflictDup 4 6 6 9)
theorem t168165_ok : checkTreeNode 11 72 12 [1,0,5,0,8,10,11,3,4,2] [] [] t168165 = true := by
  decide +kernel
def t168164 : CertTree := (.branch false t196573 [(1,t196574),(6,t196575)])
theorem t168164_ok : checkTreeNode 11 72 12 [1,0,5,11,8,10,0,3,4,2] [] [] t168164 = true := by
  dsimp only [t168164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196573_ok,t196574_ok,t196575_ok]
  decide +kernel
def t168163 : CertTree := (.advance 0 2 t196572)
theorem t168163_ok : checkTreeNode 11 72 12 [1,11,5,0,8,10,0,3,4,2] [] [] t168163 = true := by
  dsimp only [t168163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196572_ok]
  decide +kernel
def t168162 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t168162_ok : checkTreeNode 11 72 12 [1,0,5,0,8,10,0,3,4,2] [11] [] t168162 = true := by
  decide +kernel
def t168161 : CertTree := (.conflictDup 3 5 6 9)
theorem t168161_ok : checkTreeNode 11 72 12 [1,0,5,10,8,0,11,3,4,2] [] [] t168161 = true := by
  decide +kernel
def t168160 : CertTree := (.branch false t196569 [(1,t196570),(6,t196571)])
theorem t168160_ok : checkTreeNode 11 72 12 [1,0,5,10,8,11,0,3,4,2] [] [] t168160 = true := by
  dsimp only [t168160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196569_ok,t196570_ok,t196571_ok]
  decide +kernel
def t168159 : CertTree := (.dual 10000 [(3333,p 0x22318c),(3334,p 0x1e318c)] [])
theorem t168159_ok : checkTreeNode 11 72 12 [1,11,5,10,8,0,0,3,4,2] [] [] t168159 = true := by
  decide +kernel
def t168158 : CertTree := (.dual 10002 [(417,p 0x154c6314318818c3122082),(625,p 0x55118c50e1882),(833,p 0x4cd18c50e1882),(417,p 0x44d18c50e1882),(2083,p 0x318c)] [])
theorem t168158_ok : checkTreeNode 11 72 12 [1,0,5,10,8,0,0,3,4,2] [11] [] t168158 = true := by
  decide +kernel
def t168157 : CertTree := (.branch false t196566 [(1,t196567),(4,t196568)])
theorem t168157_ok : checkTreeNode 11 72 12 [1,0,5,8,0,10,11,3,4,2] [] [] t168157 = true := by
  dsimp only [t168157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196566_ok,t196567_ok,t196568_ok]
  decide +kernel
def t168156 : CertTree := (.branch false t196563 [(1,t196564),(6,t196565)])
theorem t168156_ok : checkTreeNode 11 72 12 [1,0,5,8,11,10,0,3,4,2] [] [] t168156 = true := by
  dsimp only [t168156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196563_ok,t196564_ok,t196565_ok]
  decide +kernel
def t168155 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t168155_ok : checkTreeNode 11 72 12 [1,11,5,8,0,10,0,3,4,2] [] [] t168155 = true := by
  decide +kernel
def t168154 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t168154_ok : checkTreeNode 11 72 12 [1,0,5,8,0,10,0,3,4,2] [11] [] t168154 = true := by
  decide +kernel
def t168153 : CertTree := (.conflictDup 3 5 6 9)
theorem t168153_ok : checkTreeNode 11 72 12 [1,0,5,8,10,0,11,3,4,2] [] [] t168153 = true := by
  decide +kernel
def t168152 : CertTree := (.branch false t196560 [(1,t196561),(6,t196562)])
theorem t168152_ok : checkTreeNode 11 72 12 [1,0,5,8,10,11,0,3,4,2] [] [] t168152 = true := by
  dsimp only [t168152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196560_ok,t196561_ok,t196562_ok]
  decide +kernel
def t168151 : CertTree := (.dual 10000 [(3333,p 0x22318c),(3334,p 0x1e318c)] [])
theorem t168151_ok : checkTreeNode 11 72 12 [1,11,5,8,10,0,0,3,4,2] [] [] t168151 = true := by
  decide +kernel
def t168150 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t168150_ok : checkTreeNode 11 72 12 [1,0,5,8,10,0,0,3,4,2] [11] [] t168150 = true := by
  decide +kernel
def t131675 : CertTree := (.conflictDup 4 6 6 8)
theorem t131675_ok : checkTreeNode 11 72 11 [1,0,0,0,5,8,10,3,4,2] [] [] t131675 = true := by
  decide +kernel
def t131674 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t131674_ok : checkTreeNode 11 72 11 [1,0,0,10,5,8,0,3,4,2] [] [] t131674 = true := by
  decide +kernel
def t131673 : CertTree := (.branch false t168210 [(1,t168211),(3,t168212),(6,t168213)])
theorem t131673_ok : checkTreeNode 11 72 11 [1,0,10,0,5,8,0,3,4,2] [] [] t131673 = true := by
  dsimp only [t131673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168210_ok,t168211_ok,t168212_ok,t168213_ok]
  decide +kernel
def t131672 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t131672_ok : checkTreeNode 11 72 11 [1,10,0,0,5,8,0,3,4,2] [] [] t131672 = true := by
  decide +kernel
def t131671 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t131671_ok : checkTreeNode 11 72 11 [1,0,0,0,5,8,0,3,4,2] [10] [] t131671 = true := by
  decide +kernel
def t131670 : CertTree := (.conflictDup 3 5 6 8)
theorem t131670_ok : checkTreeNode 11 72 11 [1,0,0,8,5,0,10,3,4,2] [] [] t131670 = true := by
  decide +kernel
def t131669 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t131669_ok : checkTreeNode 11 72 11 [1,0,0,8,5,10,0,3,4,2] [] [] t131669 = true := by
  decide +kernel
def t131668 : CertTree := (.branch false t168206 [(1,t168207),(5,t168208),(6,t168209)])
theorem t131668_ok : checkTreeNode 11 72 11 [1,0,10,8,5,0,0,3,4,2] [] [] t131668 = true := by
  dsimp only [t131668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168206_ok,t168207_ok,t168208_ok,t168209_ok]
  decide +kernel
def t131667 : CertTree := (.dual 2 [(1,p 0x44631818c6),(1,p 0x631818c6)] [])
theorem t131667_ok : checkTreeNode 11 72 11 [1,10,0,8,5,0,0,3,4,2] [] [] t131667 = true := by
  decide +kernel
def t131666 : CertTree := (.dual 2 [(1,p 0x1118c60a1082)] [])
theorem t131666_ok : checkTreeNode 11 72 11 [1,0,0,8,5,0,0,3,4,2] [10] [] t131666 = true := by
  decide +kernel
def t131665 : CertTree := (.branch false t168202 [(1,t168203),(3,t168204),(5,t168205)])
theorem t131665_ok : checkTreeNode 11 72 11 [1,0,8,0,5,0,10,3,4,2] [] [] t131665 = true := by
  dsimp only [t131665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168202_ok,t168203_ok,t168204_ok,t168205_ok]
  decide +kernel
def t131664 : CertTree := (.branch false t168198 [(1,t168199),(3,t168200),(6,t168201)])
theorem t131664_ok : checkTreeNode 11 72 11 [1,0,8,0,5,10,0,3,4,2] [] [] t131664 = true := by
  dsimp only [t131664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168198_ok,t168199_ok,t168200_ok,t168201_ok]
  decide +kernel
def t131663 : CertTree := (.branch false t168194 [(1,t168195),(5,t168196),(6,t168197)])
theorem t131663_ok : checkTreeNode 11 72 11 [1,0,8,10,5,0,0,3,4,2] [] [] t131663 = true := by
  dsimp only [t131663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168194_ok,t168195_ok,t168196_ok,t168197_ok]
  decide +kernel
def t131662 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t131662_ok : checkTreeNode 11 72 11 [1,10,8,0,5,0,0,3,4,2] [] [] t131662 = true := by
  decide +kernel
def t131661 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t131661_ok : checkTreeNode 11 72 11 [1,0,8,0,5,0,0,3,4,2] [10] [] t131661 = true := by
  decide +kernel
def t131660 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t131660_ok : checkTreeNode 11 72 11 [1,0,0,5,0,8,10,3,4,2] [] [] t131660 = true := by
  decide +kernel
def t131659 : CertTree := (.branch false t168190 [(1,t168191),(2,t168192),(6,t168193)])
theorem t131659_ok : checkTreeNode 11 72 11 [1,0,0,5,10,8,0,3,4,2] [] [] t131659 = true := by
  dsimp only [t131659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168190_ok,t168191_ok,t168192_ok,t168193_ok]
  decide +kernel
def t131658 : CertTree := (.branch false t168186 [(1,t168187),(4,t168188),(6,t168189)])
theorem t131658_ok : checkTreeNode 11 72 11 [1,0,10,5,0,8,0,3,4,2] [] [] t131658 = true := by
  dsimp only [t131658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168186_ok,t168187_ok,t168188_ok,t168189_ok]
  decide +kernel
def t131657 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t131657_ok : checkTreeNode 11 72 11 [1,10,0,5,0,8,0,3,4,2] [] [] t131657 = true := by
  decide +kernel
def t131656 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t131656_ok : checkTreeNode 11 72 11 [1,0,0,5,0,8,0,3,4,2] [10] [] t131656 = true := by
  decide +kernel
def t131655 : CertTree := (.conflictDup 3 5 6 8)
theorem t131655_ok : checkTreeNode 11 72 11 [1,0,0,5,8,0,10,3,4,2] [] [] t131655 = true := by
  decide +kernel
def t131654 : CertTree := (.branch false t168182 [(1,t168183),(2,t168184),(6,t168185)])
theorem t131654_ok : checkTreeNode 11 72 11 [1,0,0,5,8,10,0,3,4,2] [] [] t131654 = true := by
  dsimp only [t131654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168182_ok,t168183_ok,t168184_ok,t168185_ok]
  decide +kernel
def t131653 : CertTree := (.dual 2 [(1,p 0x1118c60a1082)] [])
theorem t131653_ok : checkTreeNode 11 72 11 [1,0,10,5,8,0,0,3,4,2] [] [] t131653 = true := by
  decide +kernel
def t131652 : CertTree := (.dual 2 [(1,p 0x44631820c6)] [])
theorem t131652_ok : checkTreeNode 11 72 11 [1,10,0,5,8,0,0,3,4,2] [] [] t131652 = true := by
  decide +kernel
def t131651 : CertTree := (.dual 2 [(1,p 0x1118c60a1082)] [])
theorem t131651_ok : checkTreeNode 11 72 11 [1,0,0,5,8,0,0,3,4,2] [10] [] t131651 = true := by
  decide +kernel
def t131650 : CertTree := (.conflictDup 2 4 6 8)
theorem t131650_ok : checkTreeNode 11 72 11 [1,0,8,5,0,0,10,3,4,2] [] [] t131650 = true := by
  decide +kernel
def t131649 : CertTree := (.branch false t168178 [(1,t168179),(4,t168180),(6,t168181)])
theorem t131649_ok : checkTreeNode 11 72 11 [1,0,8,5,0,10,0,3,4,2] [] [] t131649 = true := by
  dsimp only [t131649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168178_ok,t168179_ok,t168180_ok,t168181_ok]
  decide +kernel
def t131648 : CertTree := (.dual 2 [(1,p 0x1118c60a1082)] [])
theorem t131648_ok : checkTreeNode 11 72 11 [1,0,8,5,10,0,0,3,4,2] [] [] t131648 = true := by
  decide +kernel
def t131647 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t131647_ok : checkTreeNode 11 72 11 [1,10,8,5,0,0,0,3,4,2] [] [] t131647 = true := by
  decide +kernel
def t131646 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t131646_ok : checkTreeNode 11 72 11 [1,0,8,5,0,0,0,3,4,2] [10] [] t131646 = true := by
  decide +kernel
def t131645 : CertTree := (.dual 4 [(1,p 0x34b10830e1882),(1,p 0x162108)] [])
theorem t131645_ok : checkTreeNode 11 72 11 [1,0,5,0,0,8,10,3,4,2] [] [] t131645 = true := by
  decide +kernel
def t131644 : CertTree := (.branch false t168174 [(1,t168175),(3,t168176),(6,t168177)])
theorem t131644_ok : checkTreeNode 11 72 11 [1,0,5,0,10,8,0,3,4,2] [] [] t131644 = true := by
  dsimp only [t131644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168174_ok,t168175_ok,t168176_ok,t168177_ok]
  decide +kernel
def t131643 : CertTree := (.branch false t168170 [(1,t168171),(4,t168172),(6,t168173)])
theorem t131643_ok : checkTreeNode 11 72 11 [1,0,5,10,0,8,0,3,4,2] [] [] t131643 = true := by
  dsimp only [t131643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168170_ok,t168171_ok,t168172_ok,t168173_ok]
  decide +kernel
def t131642 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t131642_ok : checkTreeNode 11 72 11 [1,10,5,0,0,8,0,3,4,2] [] [] t131642 = true := by
  decide +kernel
def t131641 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t131641_ok : checkTreeNode 11 72 11 [1,0,5,0,0,8,0,3,4,2] [10] [] t131641 = true := by
  decide +kernel
def t131640 : CertTree := (.branch false t168166 [(1,t168167),(3,t168168),(5,t168169)])
theorem t131640_ok : checkTreeNode 11 72 11 [1,0,5,0,8,0,10,3,4,2] [] [] t131640 = true := by
  dsimp only [t131640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168166_ok,t168167_ok,t168168_ok,t168169_ok]
  decide +kernel
def t131639 : CertTree := (.branch false t168162 [(1,t168163),(3,t168164),(6,t168165)])
theorem t131639_ok : checkTreeNode 11 72 11 [1,0,5,0,8,10,0,3,4,2] [] [] t131639 = true := by
  dsimp only [t131639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168162_ok,t168163_ok,t168164_ok,t168165_ok]
  decide +kernel
def t131638 : CertTree := (.branch false t168158 [(1,t168159),(5,t168160),(6,t168161)])
theorem t131638_ok : checkTreeNode 11 72 11 [1,0,5,10,8,0,0,3,4,2] [] [] t131638 = true := by
  dsimp only [t131638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168158_ok,t168159_ok,t168160_ok,t168161_ok]
  decide +kernel
def t131637 : CertTree := (.dual 2 [(1,p 0x1118c6122106)] [])
theorem t131637_ok : checkTreeNode 11 72 11 [1,10,5,0,8,0,0,3,4,2] [] [] t131637 = true := by
  decide +kernel
def t131636 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t131636_ok : checkTreeNode 11 72 11 [1,0,5,0,8,0,0,3,4,2] [10] [] t131636 = true := by
  decide +kernel
def t131635 : CertTree := (.conflictDup 2 4 6 8)
theorem t131635_ok : checkTreeNode 11 72 11 [1,0,5,8,0,0,10,3,4,2] [] [] t131635 = true := by
  decide +kernel
def t131634 : CertTree := (.branch false t168154 [(1,t168155),(4,t168156),(6,t168157)])
theorem t131634_ok : checkTreeNode 11 72 11 [1,0,5,8,0,10,0,3,4,2] [] [] t131634 = true := by
  dsimp only [t131634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168154_ok,t168155_ok,t168156_ok,t168157_ok]
  decide +kernel
def t131633 : CertTree := (.branch false t168150 [(1,t168151),(5,t168152),(6,t168153)])
theorem t131633_ok : checkTreeNode 11 72 11 [1,0,5,8,10,0,0,3,4,2] [] [] t131633 = true := by
  dsimp only [t131633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168150_ok,t168151_ok,t168152_ok,t168153_ok]
  decide +kernel
def t131632 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t131632_ok : checkTreeNode 11 72 11 [1,10,5,8,0,0,0,3,4,2] [] [] t131632 = true := by
  decide +kernel
def t131631 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t131631_ok : checkTreeNode 11 72 11 [1,0,5,8,0,0,0,3,4,2] [10] [] t131631 = true := by
  decide +kernel
def t92030 : CertTree := (.branch false t131671 [(1,t131672),(2,t131673),(3,t131674),(6,t131675)])
theorem t92030_ok : checkTreeNode 11 72 10 [1,0,0,0,5,8,0,3,4,2] [] [] t92030 = true := by
  dsimp only [t92030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131671_ok,t131672_ok,t131673_ok,t131674_ok,t131675_ok]
  decide +kernel
def t92029 : CertTree := (.branch false t131666 [(1,t131667),(2,t131668),(5,t131669),(6,t131670)])
theorem t92029_ok : checkTreeNode 11 72 10 [1,0,0,8,5,0,0,3,4,2] [] [] t92029 = true := by
  dsimp only [t92029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131666_ok,t131667_ok,t131668_ok,t131669_ok,t131670_ok]
  decide +kernel
def t92028 : CertTree := (.branch false t131661 [(1,t131662),(3,t131663),(5,t131664),(6,t131665)])
theorem t92028_ok : checkTreeNode 11 72 10 [1,0,8,0,5,0,0,3,4,2] [] [] t92028 = true := by
  dsimp only [t92028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131661_ok,t131662_ok,t131663_ok,t131664_ok,t131665_ok]
  decide +kernel
def t92027 : CertTree := (.branch false t131656 [(1,t131657),(2,t131658),(4,t131659),(6,t131660)])
theorem t92027_ok : checkTreeNode 11 72 10 [1,0,0,5,0,8,0,3,4,2] [] [] t92027 = true := by
  dsimp only [t92027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131656_ok,t131657_ok,t131658_ok,t131659_ok,t131660_ok]
  decide +kernel
def t92026 : CertTree := (.branch false t131651 [(1,t131652),(2,t131653),(5,t131654),(6,t131655)])
theorem t92026_ok : checkTreeNode 11 72 10 [1,0,0,5,8,0,0,3,4,2] [] [] t92026 = true := by
  dsimp only [t92026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131651_ok,t131652_ok,t131653_ok,t131654_ok,t131655_ok]
  decide +kernel
def t92025 : CertTree := (.branch false t131646 [(1,t131647),(4,t131648),(5,t131649),(6,t131650)])
theorem t92025_ok : checkTreeNode 11 72 10 [1,0,8,5,0,0,0,3,4,2] [] [] t92025 = true := by
  dsimp only [t92025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131646_ok,t131647_ok,t131648_ok,t131649_ok,t131650_ok]
  decide +kernel
def t92024 : CertTree := (.branch false t131641 [(1,t131642),(3,t131643),(4,t131644),(6,t131645)])
theorem t92024_ok : checkTreeNode 11 72 10 [1,0,5,0,0,8,0,3,4,2] [] [] t92024 = true := by
  dsimp only [t92024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131641_ok,t131642_ok,t131643_ok,t131644_ok,t131645_ok]
  decide +kernel
def t92023 : CertTree := (.branch false t131636 [(1,t131637),(3,t131638),(5,t131639),(6,t131640)])
theorem t92023_ok : checkTreeNode 11 72 10 [1,0,5,0,8,0,0,3,4,2] [] [] t92023 = true := by
  dsimp only [t92023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131636_ok,t131637_ok,t131638_ok,t131639_ok,t131640_ok]
  decide +kernel
def t92022 : CertTree := (.branch false t131631 [(1,t131632),(4,t131633),(5,t131634),(6,t131635)])
theorem t92022_ok : checkTreeNode 11 72 10 [1,0,5,8,0,0,0,3,4,2] [] [] t92022 = true := by
  dsimp only [t92022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131631_ok,t131632_ok,t131633_ok,t131634_ok,t131635_ok]
  decide +kernel
def t55721 : CertTree := (.dual 10000 [(294,p 0x1320c51a58e1882),(1177,p 0xf18c51648e1882),(882,p 0xd18c51648a1082),(1176,p 0xd18c51638a1082)] [])
theorem t55721_ok : checkTreeNode 11 72 9 [1,0,0,0,5,0,8,3,4,2] [] [] t55721 = true := by
  decide +kernel
def t55720 : CertTree := (.advance 7 10 t92030)
theorem t55720_ok : checkTreeNode 11 72 9 [1,0,0,0,5,8,0,3,4,2] [] [] t55720 = true := by
  dsimp only [t55720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92030_ok]
  decide +kernel
def t55719 : CertTree := (.advance 7 10 t92029)
theorem t55719_ok : checkTreeNode 11 72 9 [1,0,0,8,5,0,0,3,4,2] [] [] t55719 = true := by
  dsimp only [t55719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92029_ok]
  decide +kernel
def t55718 : CertTree := (.advance 7 10 t92028)
theorem t55718_ok : checkTreeNode 11 72 9 [1,0,8,0,5,0,0,3,4,2] [] [] t55718 = true := by
  dsimp only [t55718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92028_ok]
  decide +kernel
def t55717 : CertTree := (.conflictDup 0 2 7 10)
theorem t55717_ok : checkTreeNode 11 72 9 [1,8,0,0,5,0,0,3,4,2] [] [] t55717 = true := by
  decide +kernel
def t55716 : CertTree := (.dual 16 [(1,p 0x55324c51a6962882),(2,p 0x4cd18c51638e1082),(1,p 0xd18c51638a1082),(1,p 0x18c6)] [])
theorem t55716_ok : checkTreeNode 11 72 9 [1,0,0,0,5,0,0,3,4,2] [8] [] t55716 = true := by
  decide +kernel
def t55715 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082)] [])
theorem t55715_ok : checkTreeNode 11 72 9 [1,0,0,5,0,0,8,3,4,2] [] [] t55715 = true := by
  decide +kernel
def t55714 : CertTree := (.advance 7 10 t92027)
theorem t55714_ok : checkTreeNode 11 72 9 [1,0,0,5,0,8,0,3,4,2] [] [] t55714 = true := by
  dsimp only [t55714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92027_ok]
  decide +kernel
def t55713 : CertTree := (.advance 7 10 t92026)
theorem t55713_ok : checkTreeNode 11 72 9 [1,0,0,5,8,0,0,3,4,2] [] [] t55713 = true := by
  dsimp only [t55713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92026_ok]
  decide +kernel
def t55712 : CertTree := (.advance 7 10 t92025)
theorem t55712_ok : checkTreeNode 11 72 9 [1,0,8,5,0,0,0,3,4,2] [] [] t55712 = true := by
  dsimp only [t55712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92025_ok]
  decide +kernel
def t55711 : CertTree := (.conflictDup 0 2 7 10)
theorem t55711_ok : checkTreeNode 11 72 9 [1,8,0,5,0,0,0,3,4,2] [] [] t55711 = true := by
  decide +kernel
def t55710 : CertTree := (.dual 10004 [(78,p 0x5554c929069a2882),(310,p 0x5533c62905922082),(620,p 0x5533462905922082),(310,p 0x5513462905922082),(232,p 0x3cd34629048a1082),(698,p 0x34b14a40a1082)] [])
theorem t55710_ok : checkTreeNode 11 72 9 [1,0,0,5,0,0,0,3,4,2] [8] [] t55710 = true := by
  decide +kernel
def t55709 : CertTree := (.dual 2 [(1,p 0x34b10840a1082),(1,p 0x6962108)] [])
theorem t55709_ok : checkTreeNode 11 72 9 [1,0,5,0,0,0,8,3,4,2] [] [] t55709 = true := by
  decide +kernel
def t55708 : CertTree := (.advance 7 10 t92024)
theorem t55708_ok : checkTreeNode 11 72 9 [1,0,5,0,0,8,0,3,4,2] [] [] t55708 = true := by
  dsimp only [t55708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92024_ok]
  decide +kernel
def t55707 : CertTree := (.advance 7 10 t92023)
theorem t55707_ok : checkTreeNode 11 72 9 [1,0,5,0,8,0,0,3,4,2] [] [] t55707 = true := by
  dsimp only [t55707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92023_ok]
  decide +kernel
def t55706 : CertTree := (.advance 7 10 t92022)
theorem t55706_ok : checkTreeNode 11 72 9 [1,0,5,8,0,0,0,3,4,2] [] [] t55706 = true := by
  dsimp only [t55706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92022_ok]
  decide +kernel
def t55705 : CertTree := (.conflictDup 0 2 7 10)
theorem t55705_ok : checkTreeNode 11 72 9 [1,8,5,0,0,0,0,3,4,2] [] [] t55705 = true := by
  decide +kernel
def t55704 : CertTree := (.dual 10002 [(417,p 0x55334d1883122082),(625,p 0x55134b14830e1882),(833,p 0x4cd34b14830e1882),(417,p 0x44d34910830e1882),(833,p 0x1a294a),(1250,p 0x318c)] [])
theorem t55704_ok : checkTreeNode 11 72 9 [1,0,5,0,0,0,0,3,4,2] [8] [] t55704 = true := by
  decide +kernel
def t28793 : CertTree := (.branch false t55716 [(1,t55717),(2,t55718),(3,t55719),(5,t55720),(6,t55721)])
theorem t28793_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,0,3,4,2] [] [] t28793 = true := by
  dsimp only [t28793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55716_ok,t55717_ok,t55718_ok,t55719_ok,t55720_ok,t55721_ok]
  decide +kernel
def t28792 : CertTree := (.branch false t55710 [(1,t55711),(2,t55712),(4,t55713),(5,t55714),(6,t55715)])
theorem t28792_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,0,3,4,2] [] [] t28792 = true := by
  dsimp only [t28792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55710_ok,t55711_ok,t55712_ok,t55713_ok,t55714_ok,t55715_ok]
  decide +kernel
def t28791 : CertTree := (.branch false t55704 [(1,t55705),(3,t55706),(4,t55707),(5,t55708),(6,t55709)])
theorem t28791_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,0,3,4,2] [] [] t28791 = true := by
  dsimp only [t28791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55704_ok,t55705_ok,t55706_ok,t55707_ok,t55708_ok,t55709_ok]
  decide +kernel
def t12044 : CertTree := (.advance 7 9 t28793)
theorem t12044_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,0,3,4,2] [] [] t12044 = true := by
  dsimp only [t12044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28793_ok]
  decide +kernel
def t12043 : CertTree := (.advance 7 9 t28792)
theorem t12043_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,0,3,4,2] [] [] t12043 = true := by
  dsimp only [t12043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28792_ok]
  decide +kernel
def t12042 : CertTree := (.advance 7 9 t28791)
theorem t12042_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,0,3,4,2] [] [] t12042 = true := by
  dsimp only [t12042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28791_ok]
  decide +kernel
def t3793 : CertTree := (.advance 8 10 t12044)
theorem t3793_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,0,3,4,2] [] [] t3793 = true := by
  dsimp only [t3793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12044_ok]
  decide +kernel
def t3792 : CertTree := (.advance 8 10 t12043)
theorem t3792_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,0,3,4,2] [] [] t3792 = true := by
  dsimp only [t3792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12043_ok]
  decide +kernel
def t3791 : CertTree := (.advance 8 10 t12042)
theorem t3791_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,0,3,4,2] [] [] t3791 = true := by
  dsimp only [t3791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12042_ok]
  decide +kernel
end Pure11L72
