import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230601 : CertTree := (.conflictDup 1 3 6 10)
theorem t230601_ok : checkTreeNode 11 72 21 [1,5,20,2,9,7,8,4,10,3] [] [] t230601 = true := by
  decide +kernel
def t230600 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230600_ok : checkTreeNode 11 72 21 [1,5,0,2,9,7,8,4,10,3] [20] [] t230600 = true := by
  decide +kernel
def t230556 : CertTree := (.branch false t230600 [(2,t230601)])
theorem t230556_ok : checkTreeNode 11 72 20 [1,5,0,2,9,7,8,4,10,3] [] [] t230556 = true := by
  dsimp only [t230556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230600_ok,t230601_ok]
  decide +kernel
def t230359 : CertTree := (.advance 5 8 t230556)
theorem t230359_ok : checkTreeNode 11 72 19 [1,5,0,2,9,7,8,4,10,3] [] [] t230359 = true := by
  dsimp only [t230359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230556_ok]
  decide +kernel
def t230358 : CertTree := (.conflictDup 0 3 7 10)
theorem t230358_ok : checkTreeNode 11 72 19 [1,11,14,2,7,6,4,18,5,3] [] [] t230358 = true := by
  decide +kernel
def t230357 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230357_ok : checkTreeNode 11 72 19 [1,11,14,2,7,6,4,0,5,3] [18] [] t230357 = true := by
  decide +kernel
def t229883 : CertTree := (.advance 3 6 t230359)
theorem t229883_ok : checkTreeNode 11 72 18 [1,5,0,2,9,7,8,4,10,3] [] [] t229883 = true := by
  dsimp only [t229883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230359_ok]
  decide +kernel
def t229882 : CertTree := (.branch false t230357 [(7,t230358)])
theorem t229882_ok : checkTreeNode 11 72 18 [1,11,14,2,7,6,4,0,5,3] [] [] t229882 = true := by
  dsimp only [t229882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230357_ok,t230358_ok]
  decide +kernel
def t228586 : CertTree := (.advance 7 10 t229883)
theorem t228586_ok : checkTreeNode 11 72 17 [1,5,0,2,9,7,8,4,10,3] [] [] t228586 = true := by
  dsimp only [t228586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229883_ok]
  decide +kernel
def t228585 : CertTree := (.conflictDup 2 4 6 8)
theorem t228585_ok : checkTreeNode 11 72 17 [1,5,16,2,7,10,14,4,8,3] [13] [] t228585 = true := by
  decide +kernel
def t228584 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228584_ok : checkTreeNode 11 72 17 [1,5,0,2,7,10,14,4,8,3] [16,13] [] t228584 = true := by
  decide +kernel
def t228583 : CertTree := (.advance 4 7 t229882)
theorem t228583_ok : checkTreeNode 11 72 17 [1,11,14,2,7,6,4,0,5,3] [] [] t228583 = true := by
  dsimp only [t228583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229882_ok]
  decide +kernel
def t226037 : CertTree := (.conflictDup 0 4 6 10)
theorem t226037_ok : checkTreeNode 11 72 16 [1,5,15,2,8,14,7,4,9,3] [] [] t226037 = true := by
  decide +kernel
def t226036 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t226036_ok : checkTreeNode 11 72 16 [1,5,0,2,8,14,7,4,9,3] [15] [] t226036 = true := by
  decide +kernel
def t226035 : CertTree := (.advance 4 6 t228586)
theorem t226035_ok : checkTreeNode 11 72 16 [1,5,0,2,9,7,8,4,10,3] [] [] t226035 = true := by
  dsimp only [t226035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228586_ok]
  decide +kernel
def t226034 : CertTree := (.branch false t228584 [(2,t228585)])
theorem t226034_ok : checkTreeNode 11 72 16 [1,5,0,2,7,10,14,4,8,3] [13] [] t226034 = true := by
  dsimp only [t226034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228584_ok,t228585_ok]
  decide +kernel
def t226033 : CertTree := (.conflictDup 2 4 7 10)
theorem t226033_ok : checkTreeNode 11 72 16 [1,5,15,2,7,11,8,4,10,3] [] [] t226033 = true := by
  decide +kernel
def t226032 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t226032_ok : checkTreeNode 11 72 16 [1,5,0,2,7,11,8,4,10,3] [15] [] t226032 = true := by
  decide +kernel
def t226031 : CertTree := (.advance 2 4 t228583)
theorem t226031_ok : checkTreeNode 11 72 16 [1,11,14,2,7,6,4,0,5,3] [] [] t226031 = true := by
  dsimp only [t226031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228583_ok]
  decide +kernel
def t220736 : CertTree := (.branch false t226036 [(2,t226037)])
theorem t220736_ok : checkTreeNode 11 72 15 [1,5,0,2,8,14,7,4,9,3] [] [] t220736 = true := by
  dsimp only [t220736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226036_ok,t226037_ok]
  decide +kernel
def t220735 : CertTree := (.conflictDup 2 4 7 10)
theorem t220735_ok : checkTreeNode 11 72 15 [1,5,14,2,8,0,7,4,9,3] [] [] t220735 = true := by
  decide +kernel
def t220734 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t220734_ok : checkTreeNode 11 72 15 [1,5,0,2,8,0,7,4,9,3] [14] [] t220734 = true := by
  decide +kernel
def t220733 : CertTree := (.advance 5 7 t226035)
theorem t220733_ok : checkTreeNode 11 72 15 [1,5,0,2,9,7,8,4,10,3] [] [] t220733 = true := by
  dsimp only [t220733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226035_ok]
  decide +kernel
def t220732 : CertTree := (.advance 7 10 t226034)
theorem t220732_ok : checkTreeNode 11 72 15 [1,5,0,2,7,10,14,4,8,3] [13] [] t220732 = true := by
  dsimp only [t220732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226034_ok]
  decide +kernel
def t220731 : CertTree := (.conflictDup 1 3 3 6)
theorem t220731_ok : checkTreeNode 11 72 15 [1,5,14,2,7,10,0,4,8,3] [13] [] t220731 = true := by
  decide +kernel
def t220730 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t220730_ok : checkTreeNode 11 72 15 [1,5,0,2,7,10,0,4,8,3] [14,13] [] t220730 = true := by
  decide +kernel
def t220729 : CertTree := (.branch false t226032 [(2,t226033)])
theorem t220729_ok : checkTreeNode 11 72 15 [1,5,0,2,7,11,8,4,10,3] [] [] t220729 = true := by
  dsimp only [t220729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226032_ok,t226033_ok]
  decide +kernel
def t220728 : CertTree := (.conflictDup 3 7 7 9)
theorem t220728_ok : checkTreeNode 11 72 15 [1,11,0,2,7,6,4,14,5,3] [] [] t220728 = true := by
  decide +kernel
def t220727 : CertTree := (.advance 3 6 t226031)
theorem t220727_ok : checkTreeNode 11 72 15 [1,11,14,2,7,6,4,0,5,3] [] [] t220727 = true := by
  dsimp only [t220727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226031_ok]
  decide +kernel
def t220726 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220726_ok : checkTreeNode 11 72 15 [1,11,0,2,7,6,4,0,5,3] [14] [] t220726 = true := by
  decide +kernel
def t208668 : CertTree := (.conflictDup 4 6 6 10)
theorem t208668_ok : checkTreeNode 11 72 14 [1,5,0,2,13,9,8,4,7,3] [] [] t208668 = true := by
  decide +kernel
def t208667 : CertTree := (.conflictDup 0 3 6 9)
theorem t208667_ok : checkTreeNode 11 72 14 [1,5,13,2,0,9,8,4,7,3] [] [] t208667 = true := by
  decide +kernel
def t208666 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t208666_ok : checkTreeNode 11 72 14 [1,5,0,2,0,9,8,4,7,3] [13] [] t208666 = true := by
  decide +kernel
def t208665 : CertTree := (.branch false t220734 [(2,t220735),(5,t220736)])
theorem t208665_ok : checkTreeNode 11 72 14 [1,5,0,2,8,0,7,4,9,3] [] [] t208665 = true := by
  dsimp only [t208665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220734_ok,t220735_ok,t220736_ok]
  decide +kernel
def t208664 : CertTree := (.advance 7 9 t220733)
theorem t208664_ok : checkTreeNode 11 72 14 [1,5,0,2,9,7,8,4,10,3] [] [] t208664 = true := by
  dsimp only [t208664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220733_ok]
  decide +kernel
def t208663 : CertTree := (.conflictDup 3 6 6 9)
theorem t208663_ok : checkTreeNode 11 72 14 [1,5,0,2,7,13,10,4,8,3] [] [] t208663 = true := by
  decide +kernel
def t208662 : CertTree := (.conflictDup 2 4 7 10)
theorem t208662_ok : checkTreeNode 11 72 14 [1,5,13,2,7,0,10,4,8,3] [] [] t208662 = true := by
  decide +kernel
def t208661 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208661_ok : checkTreeNode 11 72 14 [1,5,0,2,7,0,10,4,8,3] [13] [] t208661 = true := by
  decide +kernel
def t208660 : CertTree := (.conflictDup 4 6 6 8)
theorem t208660_ok : checkTreeNode 11 72 14 [1,5,0,2,7,10,13,4,8,3] [] [] t208660 = true := by
  decide +kernel
def t208659 : CertTree := (.conflictDup 2 4 7 10)
theorem t208659_ok : checkTreeNode 11 72 14 [1,5,13,2,7,10,0,4,8,3] [] [] t208659 = true := by
  decide +kernel
def t208658 : CertTree := (.branch false t220730 [(2,t220731),(6,t220732)])
theorem t208658_ok : checkTreeNode 11 72 14 [1,5,0,2,7,10,0,4,8,3] [13] [] t208658 = true := by
  dsimp only [t208658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220730_ok,t220731_ok,t220732_ok]
  decide +kernel
def t208657 : CertTree := (.advance 7 9 t220729)
theorem t208657_ok : checkTreeNode 11 72 14 [1,5,0,2,7,11,8,4,10,3] [] [] t208657 = true := by
  dsimp only [t208657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220729_ok]
  decide +kernel
def t208656 : CertTree := (.branch false t220726 [(2,t220727),(7,t220728)])
theorem t208656_ok : checkTreeNode 11 72 14 [1,11,0,2,7,6,4,0,5,3] [] [] t208656 = true := by
  dsimp only [t208656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220726_ok,t220727_ok,t220728_ok]
  decide +kernel
def t208655 : CertTree := (.conflictDup 0 4 7 10)
theorem t208655_ok : checkTreeNode 11 72 14 [1,11,7,2,0,6,4,13,5,3] [] [] t208655 = true := by
  decide +kernel
def t208654 : CertTree := (.conflictDup 0 3 4 6)
theorem t208654_ok : checkTreeNode 11 72 14 [1,11,7,2,13,6,4,0,5,3] [] [] t208654 = true := by
  decide +kernel
def t208653 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t208653_ok : checkTreeNode 11 72 14 [1,11,7,2,0,6,4,0,5,3] [13] [] t208653 = true := by
  decide +kernel
def t208652 : CertTree := (.conflictDup 2 4 7 9)
theorem t208652_ok : checkTreeNode 11 72 14 [1,6,13,2,9,12,4,10,5,3] [] [] t208652 = true := by
  decide +kernel
def t208651 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t208651_ok : checkTreeNode 11 72 14 [1,6,0,2,9,12,4,10,5,3] [13] [] t208651 = true := by
  decide +kernel
def t208650 : CertTree := (.conflictDup 2 5 7 10)
theorem t208650_ok : checkTreeNode 11 72 14 [1,6,10,2,9,0,4,13,5,3] [] [] t208650 = true := by
  decide +kernel
def t208649 : CertTree := (.conflictDup 0 3 5 7)
theorem t208649_ok : checkTreeNode 11 72 14 [1,6,10,2,9,13,4,0,5,3] [] [] t208649 = true := by
  decide +kernel
def t208648 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208648_ok : checkTreeNode 11 72 14 [1,6,10,2,9,0,4,0,5,3] [13] [] t208648 = true := by
  decide +kernel
def t208647 : CertTree := (.conflictDup 2 5 7 10)
theorem t208647_ok : checkTreeNode 11 72 14 [1,6,9,2,10,0,4,13,5,3] [] [] t208647 = true := by
  decide +kernel
def t208646 : CertTree := (.conflictDup 1 4 5 7)
theorem t208646_ok : checkTreeNode 11 72 14 [1,6,9,2,10,13,4,0,5,3] [] [] t208646 = true := by
  decide +kernel
def t208645 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208645_ok : checkTreeNode 11 72 14 [1,6,9,2,10,0,4,0,5,3] [13] [] t208645 = true := by
  decide +kernel
def t185791 : CertTree := (.conflictDup 5 7 7 10)
theorem t185791_ok : checkTreeNode 11 72 13 [1,8,0,2,5,12,6,4,11,3] [] [] t185791 = true := by
  decide +kernel
def t185790 : CertTree := (.conflictDup 2 4 8 10)
theorem t185790_ok : checkTreeNode 11 72 13 [1,8,12,2,5,0,6,4,11,3] [] [] t185790 = true := by
  decide +kernel
def t185789 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185789_ok : checkTreeNode 11 72 13 [1,8,0,2,5,0,6,4,11,3] [12] [] t185789 = true := by
  decide +kernel
def t185788 : CertTree := (.conflictDup 2 5 5 7)
theorem t185788_ok : checkTreeNode 11 72 13 [1,0,5,2,12,8,11,4,6,3] [] [] t185788 = true := by
  decide +kernel
def t185787 : CertTree := (.conflictDup 0 2 7 10)
theorem t185787_ok : checkTreeNode 11 72 13 [1,12,5,2,0,8,11,4,6,3] [] [] t185787 = true := by
  decide +kernel
def t185786 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t185786_ok : checkTreeNode 11 72 13 [1,0,5,2,0,8,11,4,6,3] [12] [] t185786 = true := by
  decide +kernel
def t185785 : CertTree := (.branch false t208666 [(2,t208667),(4,t208668)])
theorem t185785_ok : checkTreeNode 11 72 13 [1,5,0,2,0,9,8,4,7,3] [] [] t185785 = true := by
  dsimp only [t185785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208666_ok,t208667_ok,t208668_ok]
  decide +kernel
def t185784 : CertTree := (.conflictDup 3 5 7 10)
theorem t185784_ok : checkTreeNode 11 72 13 [1,5,0,2,12,8,9,4,7,3] [] [] t185784 = true := by
  decide +kernel
def t185783 : CertTree := (.conflictDup 2 4 7 10)
theorem t185783_ok : checkTreeNode 11 72 13 [1,5,12,2,0,8,9,4,7,3] [] [] t185783 = true := by
  decide +kernel
def t185782 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t185782_ok : checkTreeNode 11 72 13 [1,5,0,2,0,8,9,4,7,3] [12] [] t185782 = true := by
  decide +kernel
def t185781 : CertTree := (.advance 7 9 t208665)
theorem t185781_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,7,4,9,3] [] [] t185781 = true := by
  dsimp only [t185781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208665_ok]
  decide +kernel
def t185780 : CertTree := (.conflictDup 3 6 7 10)
theorem t185780_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,7,4,12,3] [] [] t185780 = true := by
  decide +kernel
def t185779 : CertTree := (.conflictDup 0 4 5 8)
theorem t185779_ok : checkTreeNode 11 72 13 [1,5,12,2,8,9,7,4,0,3] [] [] t185779 = true := by
  decide +kernel
def t185778 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t185778_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,7,4,0,3] [12] [] t185778 = true := by
  decide +kernel
def t185777 : CertTree := (.advance 8 10 t208664)
theorem t185777_ok : checkTreeNode 11 72 13 [1,5,0,2,9,7,8,4,10,3] [] [] t185777 = true := by
  dsimp only [t185777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208664_ok]
  decide +kernel
def t185776 : CertTree := (.branch false t208661 [(2,t208662),(5,t208663)])
theorem t185776_ok : checkTreeNode 11 72 13 [1,5,0,2,7,0,10,4,8,3] [] [] t185776 = true := by
  dsimp only [t185776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208661_ok,t208662_ok,t208663_ok]
  decide +kernel
def t185775 : CertTree := (.branch false t208658 [(2,t208659),(6,t208660)])
theorem t185775_ok : checkTreeNode 11 72 13 [1,5,0,2,7,10,0,4,8,3] [] [] t185775 = true := by
  dsimp only [t185775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208658_ok,t208659_ok,t208660_ok]
  decide +kernel
def t185774 : CertTree := (.advance 8 10 t208657)
theorem t185774_ok : checkTreeNode 11 72 13 [1,5,0,2,7,11,8,4,10,3] [] [] t185774 = true := by
  dsimp only [t185774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208657_ok]
  decide +kernel
def t185773 : CertTree := (.advance 4 6 t208656)
theorem t185773_ok : checkTreeNode 11 72 13 [1,11,0,2,7,6,4,0,5,3] [] [] t185773 = true := by
  dsimp only [t185773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208656_ok]
  decide +kernel
def t185772 : CertTree := (.conflictDup 3 6 6 9)
theorem t185772_ok : checkTreeNode 11 72 13 [1,0,7,2,12,6,4,11,5,3] [] [] t185772 = true := by
  decide +kernel
def t185771 : CertTree := (.conflictDup 1 3 7 10)
theorem t185771_ok : checkTreeNode 11 72 13 [1,12,7,2,0,6,4,11,5,3] [] [] t185771 = true := by
  decide +kernel
def t185770 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t185770_ok : checkTreeNode 11 72 13 [1,0,7,2,0,6,4,11,5,3] [12] [] t185770 = true := by
  decide +kernel
def t185769 : CertTree := (.conflictDup 2 5 7 10)
theorem t185769_ok : checkTreeNode 11 72 13 [1,0,7,2,11,6,4,12,5,3] [] [] t185769 = true := by
  decide +kernel
def t185768 : CertTree := (.conflictDup 1 4 4 7)
theorem t185768_ok : checkTreeNode 11 72 13 [1,12,7,2,11,6,4,0,5,3] [] [] t185768 = true := by
  decide +kernel
def t185767 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t185767_ok : checkTreeNode 11 72 13 [1,0,7,2,11,6,4,0,5,3] [12] [] t185767 = true := by
  decide +kernel
def t185766 : CertTree := (.branch false t208653 [(4,t208654),(7,t208655)])
theorem t185766_ok : checkTreeNode 11 72 13 [1,11,7,2,0,6,4,0,5,3] [] [] t185766 = true := by
  dsimp only [t185766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208653_ok,t208654_ok,t208655_ok]
  decide +kernel
def t185765 : CertTree := (.branch false t208651 [(2,t208652)])
theorem t185765_ok : checkTreeNode 11 72 13 [1,6,0,2,9,12,4,10,5,3] [] [] t185765 = true := by
  dsimp only [t185765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208651_ok,t208652_ok]
  decide +kernel
def t185764 : CertTree := (.conflictDup 1 3 7 10)
theorem t185764_ok : checkTreeNode 11 72 13 [1,6,12,2,9,0,4,10,5,3] [] [] t185764 = true := by
  decide +kernel
def t185763 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t185763_ok : checkTreeNode 11 72 13 [1,6,0,2,9,0,4,10,5,3] [12] [] t185763 = true := by
  decide +kernel
def t185762 : CertTree := (.conflictDup 3 6 6 9)
theorem t185762_ok : checkTreeNode 11 72 13 [1,6,0,2,9,10,4,12,5,3] [] [] t185762 = true := by
  decide +kernel
def t185761 : CertTree := (.conflictDup 2 4 5 7)
theorem t185761_ok : checkTreeNode 11 72 13 [1,6,12,2,9,10,4,0,5,3] [] [] t185761 = true := by
  decide +kernel
def t185760 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t185760_ok : checkTreeNode 11 72 13 [1,6,0,2,9,10,4,0,5,3] [12] [] t185760 = true := by
  decide +kernel
def t185759 : CertTree := (.branch false t208648 [(5,t208649),(7,t208650)])
theorem t185759_ok : checkTreeNode 11 72 13 [1,6,10,2,9,0,4,0,5,3] [] [] t185759 = true := by
  dsimp only [t185759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208648_ok,t208649_ok,t208650_ok]
  decide +kernel
def t185758 : CertTree := (.conflictDup 1 4 7 9)
theorem t185758_ok : checkTreeNode 11 72 13 [1,6,9,2,0,10,4,12,5,3] [] [] t185758 = true := by
  decide +kernel
def t185757 : CertTree := (.conflictDup 3 5 5 7)
theorem t185757_ok : checkTreeNode 11 72 13 [1,6,9,2,12,10,4,0,5,3] [] [] t185757 = true := by
  decide +kernel
def t185756 : CertTree := (.dual 10000 [(385,p 0x15290712830f1ca40e51852882942),(1153,p 0x54941c420c3462902946)] [])
theorem t185756_ok : checkTreeNode 11 72 13 [1,6,9,2,0,10,4,0,5,3] [12] [] t185756 = true := by
  decide +kernel
def t185755 : CertTree := (.branch false t208645 [(5,t208646),(7,t208647)])
theorem t185755_ok : checkTreeNode 11 72 13 [1,6,9,2,10,0,4,0,5,3] [] [] t185755 = true := by
  dsimp only [t185755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208645_ok,t208646_ok,t208647_ok]
  decide +kernel
def t154246 : CertTree := (.conflictDup 3 6 6 9)
theorem t154246_ok : checkTreeNode 11 72 12 [1,0,0,2,5,11,8,4,6,3] [] [] t154246 = true := by
  decide +kernel
def t154245 : CertTree := (.conflictDup 2 4 7 10)
theorem t154245_ok : checkTreeNode 11 72 12 [1,0,11,2,5,0,8,4,6,3] [] [] t154245 = true := by
  decide +kernel
def t154244 : CertTree := (.conflictDup 0 2 6 8)
theorem t154244_ok : checkTreeNode 11 72 12 [1,11,0,2,5,0,8,4,6,3] [] [] t154244 = true := by
  decide +kernel
def t154243 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t154243_ok : checkTreeNode 11 72 12 [1,0,0,2,5,0,8,4,6,3] [11] [] t154243 = true := by
  decide +kernel
def t154242 : CertTree := (.branch false t185789 [(2,t185790),(5,t185791)])
theorem t154242_ok : checkTreeNode 11 72 12 [1,8,0,2,5,0,6,4,11,3] [] [] t154242 = true := by
  dsimp only [t154242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185789_ok,t185790_ok,t185791_ok]
  decide +kernel
def t154241 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t154241_ok : checkTreeNode 11 72 12 [1,8,0,2,5,11,6,4,0,3] [] [] t154241 = true := by
  decide +kernel
def t154240 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t154240_ok : checkTreeNode 11 72 12 [1,8,11,2,5,0,6,4,0,3] [] [] t154240 = true := by
  decide +kernel
def t154239 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t154239_ok : checkTreeNode 11 72 12 [1,8,0,2,5,0,6,4,0,3] [11] [] t154239 = true := by
  decide +kernel
def t154238 : CertTree := (.branch false t185786 [(1,t185787),(4,t185788)])
theorem t154238_ok : checkTreeNode 11 72 12 [1,0,5,2,0,8,11,4,6,3] [] [] t154238 = true := by
  dsimp only [t154238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185786_ok,t185787_ok,t185788_ok]
  decide +kernel
def t154237 : CertTree := (.conflictDup 3 5 7 10)
theorem t154237_ok : checkTreeNode 11 72 12 [1,0,5,2,11,8,0,4,6,3] [] [] t154237 = true := by
  decide +kernel
def t154236 : CertTree := (.dual 2 [(1,p 0x20e7162948)] [])
theorem t154236_ok : checkTreeNode 11 72 12 [1,11,5,2,0,8,0,4,6,3] [] [] t154236 = true := by
  decide +kernel
def t154235 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t154235_ok : checkTreeNode 11 72 12 [1,0,5,2,0,8,0,4,6,3] [11] [] t154235 = true := by
  decide +kernel
def t154234 : CertTree := (.advance 6 8 t185785)
theorem t154234_ok : checkTreeNode 11 72 12 [1,5,0,2,0,9,8,4,7,3] [] [] t154234 = true := by
  dsimp only [t154234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185785_ok]
  decide +kernel
def t154233 : CertTree := (.branch false t185782 [(2,t185783),(4,t185784)])
theorem t154233_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,9,4,7,3] [] [] t154233 = true := by
  dsimp only [t154233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185782_ok,t185783_ok,t185784_ok]
  decide +kernel
def t154232 : CertTree := (.advance 8 10 t185781)
theorem t154232_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,7,4,9,3] [] [] t154232 = true := by
  dsimp only [t154232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185781_ok]
  decide +kernel
def t154231 : CertTree := (.branch false t185778 [(2,t185779),(8,t185780)])
theorem t154231_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,7,4,0,3] [] [] t154231 = true := by
  dsimp only [t154231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185778_ok,t185779_ok,t185780_ok]
  decide +kernel
def t154230 : CertTree := (.advance 6 8 t185777)
theorem t154230_ok : checkTreeNode 11 72 12 [1,5,0,2,9,7,8,4,10,3] [] [] t154230 = true := by
  dsimp only [t154230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185777_ok]
  decide +kernel
def t154229 : CertTree := (.conflictDup 4 6 6 8)
theorem t154229_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,11,4,9,3] [] [] t154229 = true := by
  decide +kernel
def t154228 : CertTree := (.conflictDup 1 3 7 10)
theorem t154228_ok : checkTreeNode 11 72 12 [1,5,11,2,8,7,0,4,9,3] [] [] t154228 = true := by
  decide +kernel
def t154227 : CertTree := (.dual 2 [(1,p 0x839c20c6)] [])
theorem t154227_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,0,4,9,3] [11] [] t154227 = true := by
  decide +kernel
def t154226 : CertTree := (.conflictDup 4 6 7 9)
theorem t154226_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,9,4,11,3] [] [] t154226 = true := by
  decide +kernel
def t154225 : CertTree := (.conflictDup 2 4 6 8)
theorem t154225_ok : checkTreeNode 11 72 12 [1,5,11,2,8,7,9,4,0,3] [] [] t154225 = true := by
  decide +kernel
def t154224 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154224_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,9,4,0,3] [11] [] t154224 = true := by
  decide +kernel
def t154223 : CertTree := (.advance 7 9 t185776)
theorem t154223_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,10,4,8,3] [] [] t154223 = true := by
  dsimp only [t154223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185776_ok]
  decide +kernel
def t154222 : CertTree := (.advance 7 9 t185775)
theorem t154222_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,0,4,8,3] [] [] t154222 = true := by
  dsimp only [t154222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185775_ok]
  decide +kernel
def t154221 : CertTree := (.advance 6 8 t185774)
theorem t154221_ok : checkTreeNode 11 72 12 [1,5,0,2,7,11,8,4,10,3] [] [] t154221 = true := by
  dsimp only [t154221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185774_ok]
  decide +kernel
def t154220 : CertTree := (.conflictDup 2 4 8 10)
theorem t154220_ok : checkTreeNode 11 72 12 [1,5,11,2,7,0,8,4,10,3] [] [] t154220 = true := by
  decide +kernel
def t154219 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t154219_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,8,4,10,3] [11] [] t154219 = true := by
  decide +kernel
def t154218 : CertTree := (.conflictDup 5 7 7 10)
theorem t154218_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,8,4,11,3] [] [] t154218 = true := by
  decide +kernel
def t154217 : CertTree := (.conflictDup 1 4 5 7)
theorem t154217_ok : checkTreeNode 11 72 12 [1,5,11,2,7,10,8,4,0,3] [] [] t154217 = true := by
  decide +kernel
def t154216 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154216_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,8,4,0,3] [11] [] t154216 = true := by
  decide +kernel
def t154215 : CertTree := (.conflictDup 6 8 8 10)
theorem t154215_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,10,4,11,3] [] [] t154215 = true := by
  decide +kernel
def t154214 : CertTree := (.conflictDup 1 4 5 7)
theorem t154214_ok : checkTreeNode 11 72 12 [1,5,11,2,7,8,10,4,0,3] [] [] t154214 = true := by
  decide +kernel
def t154213 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154213_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,10,4,0,3] [11] [] t154213 = true := by
  decide +kernel
def t154212 : CertTree := (.conflictDup 3 7 7 10)
theorem t154212_ok : checkTreeNode 11 72 12 [1,0,0,2,7,6,4,11,5,3] [] [] t154212 = true := by
  decide +kernel
def t154211 : CertTree := (.conflictDup 2 4 4 6)
theorem t154211_ok : checkTreeNode 11 72 12 [1,0,11,2,7,6,4,0,5,3] [] [] t154211 = true := by
  decide +kernel
def t154210 : CertTree := (.advance 0 2 t185773)
theorem t154210_ok : checkTreeNode 11 72 12 [1,11,0,2,7,6,4,0,5,3] [] [] t154210 = true := by
  dsimp only [t154210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185773_ok]
  decide +kernel
def t154209 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t154209_ok : checkTreeNode 11 72 12 [1,0,0,2,7,6,4,0,5,3] [11] [] t154209 = true := by
  decide +kernel
def t154208 : CertTree := (.branch false t185770 [(1,t185771),(4,t185772)])
theorem t154208_ok : checkTreeNode 11 72 12 [1,0,7,2,0,6,4,11,5,3] [] [] t154208 = true := by
  dsimp only [t154208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185770_ok,t185771_ok,t185772_ok]
  decide +kernel
def t154207 : CertTree := (.branch false t185767 [(1,t185768),(7,t185769)])
theorem t154207_ok : checkTreeNode 11 72 12 [1,0,7,2,11,6,4,0,5,3] [] [] t154207 = true := by
  dsimp only [t154207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185767_ok,t185768_ok,t185769_ok]
  decide +kernel
def t154206 : CertTree := (.advance 0 2 t185766)
theorem t154206_ok : checkTreeNode 11 72 12 [1,11,7,2,0,6,4,0,5,3] [] [] t154206 = true := by
  dsimp only [t154206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185766_ok]
  decide +kernel
def t154205 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t154205_ok : checkTreeNode 11 72 12 [1,0,7,2,0,6,4,0,5,3] [11] [] t154205 = true := by
  decide +kernel
def t154204 : CertTree := (.conflictDup 4 6 6 10)
theorem t154204_ok : checkTreeNode 11 72 12 [1,6,0,2,10,11,4,9,5,3] [] [] t154204 = true := by
  decide +kernel
def t154203 : CertTree := (.conflictDup 1 3 7 10)
theorem t154203_ok : checkTreeNode 11 72 12 [1,6,11,2,10,0,4,9,5,3] [] [] t154203 = true := by
  decide +kernel
def t154202 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t154202_ok : checkTreeNode 11 72 12 [1,6,0,2,10,0,4,9,5,3] [11] [] t154202 = true := by
  decide +kernel
def t154201 : CertTree := (.conflictDup 3 6 6 10)
theorem t154201_ok : checkTreeNode 11 72 12 [1,6,0,2,11,9,4,10,5,3] [] [] t154201 = true := by
  decide +kernel
def t154200 : CertTree := (.conflictDup 0 3 7 10)
theorem t154200_ok : checkTreeNode 11 72 12 [1,6,11,2,0,9,4,10,5,3] [] [] t154200 = true := by
  decide +kernel
def t154199 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t154199_ok : checkTreeNode 11 72 12 [1,6,0,2,0,9,4,10,5,3] [11] [] t154199 = true := by
  decide +kernel
def t154198 : CertTree := (.conflictDup 4 6 7 10)
theorem t154198_ok : checkTreeNode 11 72 12 [1,6,0,2,10,9,4,11,5,3] [] [] t154198 = true := by
  decide +kernel
def t154197 : CertTree := (.conflictDup 2 4 5 7)
theorem t154197_ok : checkTreeNode 11 72 12 [1,6,11,2,10,9,4,0,5,3] [] [] t154197 = true := by
  decide +kernel
def t154196 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t154196_ok : checkTreeNode 11 72 12 [1,6,0,2,10,9,4,0,5,3] [11] [] t154196 = true := by
  decide +kernel
def t154195 : CertTree := (.conflictDup 0 4 7 10)
theorem t154195_ok : checkTreeNode 11 72 12 [1,6,10,2,0,9,4,11,5,3] [] [] t154195 = true := by
  decide +kernel
def t154194 : CertTree := (.conflictDup 3 5 5 7)
theorem t154194_ok : checkTreeNode 11 72 12 [1,6,10,2,11,9,4,0,5,3] [] [] t154194 = true := by
  decide +kernel
def t154193 : CertTree := (.dual 10000 [(385,p 0x15290712830f1ca40e51852882942),(1153,p 0x54941c420c3462902946)] [])
theorem t154193_ok : checkTreeNode 11 72 12 [1,6,10,2,0,9,4,0,5,3] [11] [] t154193 = true := by
  decide +kernel
def t154192 : CertTree := (.branch false t185763 [(2,t185764),(5,t185765)])
theorem t154192_ok : checkTreeNode 11 72 12 [1,6,0,2,9,0,4,10,5,3] [] [] t154192 = true := by
  dsimp only [t154192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185763_ok,t185764_ok,t185765_ok]
  decide +kernel
def t154191 : CertTree := (.branch false t185760 [(2,t185761),(7,t185762)])
theorem t154191_ok : checkTreeNode 11 72 12 [1,6,0,2,9,10,4,0,5,3] [] [] t154191 = true := by
  dsimp only [t154191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185760_ok,t185761_ok,t185762_ok]
  decide +kernel
def t154190 : CertTree := (.advance 2 4 t185759)
theorem t154190_ok : checkTreeNode 11 72 12 [1,6,10,2,9,0,4,0,5,3] [] [] t154190 = true := by
  dsimp only [t154190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185759_ok]
  decide +kernel
def t154189 : CertTree := (.branch false t185756 [(4,t185757),(7,t185758)])
theorem t154189_ok : checkTreeNode 11 72 12 [1,6,9,2,0,10,4,0,5,3] [] [] t154189 = true := by
  dsimp only [t154189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185756_ok,t185757_ok,t185758_ok]
  decide +kernel
def t154188 : CertTree := (.advance 3 5 t185755)
theorem t154188_ok : checkTreeNode 11 72 12 [1,6,9,2,10,0,4,0,5,3] [] [] t154188 = true := by
  dsimp only [t154188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185755_ok]
  decide +kernel
def t116550 : CertTree := (.branch false t154243 [(1,t154244),(2,t154245),(5,t154246)])
theorem t116550_ok : checkTreeNode 11 72 11 [1,0,0,2,5,0,8,4,6,3] [] [] t116550 = true := by
  dsimp only [t116550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154243_ok,t154244_ok,t154245_ok,t154246_ok]
  decide +kernel
def t116549 : CertTree := (.branch false t154239 [(2,t154240),(5,t154241),(8,t154242)])
theorem t116549_ok : checkTreeNode 11 72 11 [1,8,0,2,5,0,6,4,0,3] [] [] t116549 = true := by
  dsimp only [t116549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154239_ok,t154240_ok,t154241_ok,t154242_ok]
  decide +kernel
def t116548 : CertTree := (.conflictDup 3 6 8 10)
theorem t116548_ok : checkTreeNode 11 72 11 [1,8,0,2,5,6,0,4,10,3] [] [] t116548 = true := by
  decide +kernel
def t116547 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t116547_ok : checkTreeNode 11 72 11 [1,8,0,2,5,6,10,4,0,3] [] [] t116547 = true := by
  decide +kernel
def t116546 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t116546_ok : checkTreeNode 11 72 11 [1,8,10,2,5,6,0,4,0,3] [] [] t116546 = true := by
  decide +kernel
def t116545 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116545_ok : checkTreeNode 11 72 11 [1,8,0,2,5,6,0,4,0,3] [10] [] t116545 = true := by
  decide +kernel
def t116544 : CertTree := (.branch false t154235 [(1,t154236),(4,t154237),(6,t154238)])
theorem t116544_ok : checkTreeNode 11 72 11 [1,0,5,2,0,8,0,4,6,3] [] [] t116544 = true := by
  dsimp only [t116544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154235_ok,t154236_ok,t154237_ok,t154238_ok]
  decide +kernel
def t116543 : CertTree := (.advance 7 9 t154234)
theorem t116543_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,8,4,7,3] [] [] t116543 = true := by
  dsimp only [t116543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154234_ok]
  decide +kernel
def t116542 : CertTree := (.advance 7 9 t154233)
theorem t116542_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,9,4,7,3] [] [] t116542 = true := by
  dsimp only [t116542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154233_ok]
  decide +kernel
def t116541 : CertTree := (.conflictDup 3 5 8 10)
theorem t116541_ok : checkTreeNode 11 72 11 [1,5,0,2,10,8,7,4,9,3] [] [] t116541 = true := by
  decide +kernel
def t116540 : CertTree := (.conflictDup 2 4 8 10)
theorem t116540_ok : checkTreeNode 11 72 11 [1,5,10,2,0,8,7,4,9,3] [] [] t116540 = true := by
  decide +kernel
def t116539 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t116539_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,7,4,9,3] [10] [] t116539 = true := by
  decide +kernel
def t116538 : CertTree := (.advance 6 8 t154232)
theorem t116538_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,7,4,9,3] [] [] t116538 = true := by
  dsimp only [t116538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154232_ok]
  decide +kernel
def t116537 : CertTree := (.advance 6 8 t154231)
theorem t116537_ok : checkTreeNode 11 72 11 [1,5,0,2,8,9,7,4,0,3] [] [] t116537 = true := by
  dsimp only [t116537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154231_ok]
  decide +kernel
def t116536 : CertTree := (.conflictDup 3 5 7 9)
theorem t116536_ok : checkTreeNode 11 72 11 [1,5,0,2,10,7,9,4,8,3] [] [] t116536 = true := by
  decide +kernel
def t116535 : CertTree := (.conflictDup 1 3 7 10)
theorem t116535_ok : checkTreeNode 11 72 11 [1,5,10,2,0,7,9,4,8,3] [] [] t116535 = true := by
  decide +kernel
def t116534 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t116534_ok : checkTreeNode 11 72 11 [1,5,0,2,0,7,9,4,8,3] [10] [] t116534 = true := by
  decide +kernel
def t116533 : CertTree := (.advance 3 5 t154230)
theorem t116533_ok : checkTreeNode 11 72 11 [1,5,0,2,9,7,8,4,10,3] [] [] t116533 = true := by
  dsimp only [t116533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154230_ok]
  decide +kernel
def t116532 : CertTree := (.conflictDup 2 4 6 8)
theorem t116532_ok : checkTreeNode 11 72 11 [1,5,10,2,9,7,8,4,0,3] [] [] t116532 = true := by
  decide +kernel
def t116531 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t116531_ok : checkTreeNode 11 72 11 [1,5,0,2,9,7,8,4,0,3] [10] [] t116531 = true := by
  decide +kernel
def t116530 : CertTree := (.branch false t154227 [(2,t154228),(6,t154229)])
theorem t116530_ok : checkTreeNode 11 72 11 [1,5,0,2,8,7,0,4,9,3] [] [] t116530 = true := by
  dsimp only [t116530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154227_ok,t154228_ok,t154229_ok]
  decide +kernel
def t116529 : CertTree := (.branch false t154224 [(2,t154225),(8,t154226)])
theorem t116529_ok : checkTreeNode 11 72 11 [1,5,0,2,8,7,9,4,0,3] [] [] t116529 = true := by
  dsimp only [t116529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154224_ok,t154225_ok,t154226_ok]
  decide +kernel
def t116528 : CertTree := (.advance 8 10 t154223)
theorem t116528_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,10,4,8,3] [] [] t116528 = true := by
  dsimp only [t116528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154223_ok]
  decide +kernel
def t116527 : CertTree := (.advance 8 10 t154222)
theorem t116527_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,0,4,8,3] [] [] t116527 = true := by
  dsimp only [t116527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154222_ok]
  decide +kernel
def t116526 : CertTree := (.conflictDup 1 3 7 10)
theorem t116526_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,0,4,8,3] [] [] t116526 = true := by
  decide +kernel
def t116525 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t116525_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,0,4,8,3] [10] [] t116525 = true := by
  decide +kernel
def t116524 : CertTree := (.branch false t154219 [(2,t154220),(5,t154221)])
theorem t116524_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,8,4,10,3] [] [] t116524 = true := by
  dsimp only [t116524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154219_ok,t154220_ok,t154221_ok]
  decide +kernel
def t116523 : CertTree := (.branch false t154216 [(2,t154217),(8,t154218)])
theorem t116523_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,8,4,0,3] [] [] t116523 = true := by
  dsimp only [t116523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154216_ok,t154217_ok,t154218_ok]
  decide +kernel
def t116522 : CertTree := (.conflictDup 2 4 6 8)
theorem t116522_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,8,4,0,3] [] [] t116522 = true := by
  decide +kernel
def t116521 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116521_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,8,4,0,3] [10] [] t116521 = true := by
  decide +kernel
def t116520 : CertTree := (.conflictDup 3 6 7 10)
theorem t116520_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,0,4,10,3] [] [] t116520 = true := by
  decide +kernel
def t116519 : CertTree := (.branch false t154213 [(2,t154214),(8,t154215)])
theorem t116519_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,10,4,0,3] [] [] t116519 = true := by
  dsimp only [t116519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154213_ok,t154214_ok,t154215_ok]
  decide +kernel
def t116518 : CertTree := (.conflictDup 1 3 4 6)
theorem t116518_ok : checkTreeNode 11 72 11 [1,5,10,2,7,8,0,4,0,3] [] [] t116518 = true := by
  decide +kernel
def t116517 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116517_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,0,4,0,3] [10] [] t116517 = true := by
  decide +kernel
def t116516 : CertTree := (.branch false t154209 [(1,t154210),(2,t154211),(7,t154212)])
theorem t116516_ok : checkTreeNode 11 72 11 [1,0,0,2,7,6,4,0,5,3] [] [] t116516 = true := by
  dsimp only [t116516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154209_ok,t154210_ok,t154211_ok,t154212_ok]
  decide +kernel
def t116515 : CertTree := (.branch false t154205 [(1,t154206),(4,t154207),(7,t154208)])
theorem t116515_ok : checkTreeNode 11 72 11 [1,0,7,2,0,6,4,0,5,3] [] [] t116515 = true := by
  dsimp only [t116515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154205_ok,t154206_ok,t154207_ok,t154208_ok]
  decide +kernel
def t116514 : CertTree := (.conflictDup 5 7 7 9)
theorem t116514_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,4,9,5,3] [] [] t116514 = true := by
  decide +kernel
def t116513 : CertTree := (.branch false t154202 [(2,t154203),(5,t154204)])
theorem t116513_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,4,9,5,3] [] [] t116513 = true := by
  dsimp only [t116513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154202_ok,t154203_ok,t154204_ok]
  decide +kernel
def t116512 : CertTree := (.conflictDup 0 3 7 10)
theorem t116512_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,4,9,5,3] [] [] t116512 = true := by
  decide +kernel
def t116511 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t116511_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,4,9,5,3] [10] [] t116511 = true := by
  decide +kernel
def t116510 : CertTree := (.branch false t154199 [(2,t154200),(4,t154201)])
theorem t116510_ok : checkTreeNode 11 72 11 [1,6,0,2,0,9,4,10,5,3] [] [] t116510 = true := by
  dsimp only [t116510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154199_ok,t154200_ok,t154201_ok]
  decide +kernel
def t116509 : CertTree := (.branch false t154196 [(2,t154197),(7,t154198)])
theorem t116509_ok : checkTreeNode 11 72 11 [1,6,0,2,10,9,4,0,5,3] [] [] t116509 = true := by
  dsimp only [t116509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154196_ok,t154197_ok,t154198_ok]
  decide +kernel
def t116508 : CertTree := (.branch false t154193 [(4,t154194),(7,t154195)])
theorem t116508_ok : checkTreeNode 11 72 11 [1,6,10,2,0,9,4,0,5,3] [] [] t116508 = true := by
  dsimp only [t116508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154193_ok,t154194_ok,t154195_ok]
  decide +kernel
def t116507 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t116507_ok : checkTreeNode 11 72 11 [1,6,0,2,0,9,4,0,5,3] [10] [] t116507 = true := by
  decide +kernel
def t116506 : CertTree := (.advance 3 5 t154192)
theorem t116506_ok : checkTreeNode 11 72 11 [1,6,0,2,9,0,4,10,5,3] [] [] t116506 = true := by
  dsimp only [t116506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154192_ok]
  decide +kernel
def t116505 : CertTree := (.advance 3 5 t154191)
theorem t116505_ok : checkTreeNode 11 72 11 [1,6,0,2,9,10,4,0,5,3] [] [] t116505 = true := by
  dsimp only [t116505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154191_ok]
  decide +kernel
def t116504 : CertTree := (.advance 3 5 t154190)
theorem t116504_ok : checkTreeNode 11 72 11 [1,6,10,2,9,0,4,0,5,3] [] [] t116504 = true := by
  dsimp only [t116504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154190_ok]
  decide +kernel
def t116503 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t116503_ok : checkTreeNode 11 72 11 [1,6,0,2,9,0,4,0,5,3] [10] [] t116503 = true := by
  decide +kernel
def t116502 : CertTree := (.conflictDup 0 4 7 10)
theorem t116502_ok : checkTreeNode 11 72 11 [1,6,9,2,0,0,4,10,5,3] [] [] t116502 = true := by
  decide +kernel
def t116501 : CertTree := (.advance 2 4 t154189)
theorem t116501_ok : checkTreeNode 11 72 11 [1,6,9,2,0,10,4,0,5,3] [] [] t116501 = true := by
  dsimp only [t116501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154189_ok]
  decide +kernel
def t116500 : CertTree := (.advance 2 4 t154188)
theorem t116500_ok : checkTreeNode 11 72 11 [1,6,9,2,10,0,4,0,5,3] [] [] t116500 = true := by
  dsimp only [t116500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154188_ok]
  decide +kernel
def t116499 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t116499_ok : checkTreeNode 11 72 11 [1,6,9,2,0,0,4,0,5,3] [10] [] t116499 = true := by
  decide +kernel
def t78059 : CertTree := (.advance 7 9 t116550)
theorem t78059_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,8,4,6,3] [] [] t78059 = true := by
  dsimp only [t78059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116550_ok]
  decide +kernel
def t78058 : CertTree := (.conflictDup 5 7 7 10)
theorem t78058_ok : checkTreeNode 11 72 10 [1,0,0,2,5,9,6,4,8,3] [] [] t78058 = true := by
  decide +kernel
def t78057 : CertTree := (.conflictDup 2 4 8 10)
theorem t78057_ok : checkTreeNode 11 72 10 [1,0,9,2,5,0,6,4,8,3] [] [] t78057 = true := by
  decide +kernel
def t78056 : CertTree := (.conflictDup 0 2 6 8)
theorem t78056_ok : checkTreeNode 11 72 10 [1,9,0,2,5,0,6,4,8,3] [] [] t78056 = true := by
  decide +kernel
def t78055 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78055_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,6,4,8,3] [9] [] t78055 = true := by
  decide +kernel
def t78054 : CertTree := (.advance 6 8 t116549)
theorem t78054_ok : checkTreeNode 11 72 10 [1,8,0,2,5,0,6,4,0,3] [] [] t78054 = true := by
  dsimp only [t78054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116549_ok]
  decide +kernel
def t78053 : CertTree := (.branch false t116545 [(2,t116546),(6,t116547),(8,t116548)])
theorem t78053_ok : checkTreeNode 11 72 10 [1,8,0,2,5,6,0,4,0,3] [] [] t78053 = true := by
  dsimp only [t78053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116545_ok,t116546_ok,t116547_ok,t116548_ok]
  decide +kernel
def t78052 : CertTree := (.advance 7 9 t116544)
theorem t78052_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,0,4,6,3] [] [] t78052 = true := by
  dsimp only [t78052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116544_ok]
  decide +kernel
def t78051 : CertTree := (.conflictDup 5 7 7 10)
theorem t78051_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,9,4,8,3] [] [] t78051 = true := by
  decide +kernel
def t78050 : CertTree := (.conflictDup 3 5 8 10)
theorem t78050_ok : checkTreeNode 11 72 10 [1,0,5,2,9,6,0,4,8,3] [] [] t78050 = true := by
  decide +kernel
def t78049 : CertTree := (.conflictDup 0 3 7 10)
theorem t78049_ok : checkTreeNode 11 72 10 [1,9,5,2,0,6,0,4,8,3] [] [] t78049 = true := by
  decide +kernel
def t78048 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t78048_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,0,4,8,3] [9] [] t78048 = true := by
  decide +kernel
def t78047 : CertTree := (.conflictDup 6 8 8 10)
theorem t78047_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,8,4,9,3] [] [] t78047 = true := by
  decide +kernel
def t78046 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t78046_ok : checkTreeNode 11 72 10 [1,0,5,2,9,6,8,4,0,3] [] [] t78046 = true := by
  decide +kernel
def t78045 : CertTree := (.conflictDup 1 3 5 7)
theorem t78045_ok : checkTreeNode 11 72 10 [1,9,5,2,0,6,8,4,0,3] [] [] t78045 = true := by
  decide +kernel
def t78044 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t78044_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,8,4,0,3] [9] [] t78044 = true := by
  decide +kernel
def t78043 : CertTree := (.advance 8 10 t116543)
theorem t78043_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,8,4,7,3] [] [] t78043 = true := by
  dsimp only [t78043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116543_ok]
  decide +kernel
def t78042 : CertTree := (.conflictDup 3 5 7 9)
theorem t78042_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,8,4,7,3] [] [] t78042 = true := by
  decide +kernel
def t78041 : CertTree := (.conflictDup 1 3 7 10)
theorem t78041_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,8,4,7,3] [] [] t78041 = true := by
  decide +kernel
def t78040 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t78040_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,8,4,7,3] [9] [] t78040 = true := by
  decide +kernel
def t78039 : CertTree := (.advance 8 10 t116542)
theorem t78039_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,9,4,7,3] [] [] t78039 = true := by
  dsimp only [t78039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116542_ok]
  decide +kernel
def t78038 : CertTree := (.conflictDup 3 5 7 9)
theorem t78038_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,0,4,7,3] [] [] t78038 = true := by
  decide +kernel
def t78037 : CertTree := (.conflictDup 1 3 7 10)
theorem t78037_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,0,4,7,3] [] [] t78037 = true := by
  decide +kernel
def t78036 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t78036_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,4,7,3] [9] [] t78036 = true := by
  decide +kernel
def t78035 : CertTree := (.branch false t116539 [(2,t116540),(4,t116541)])
theorem t78035_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,7,4,9,3] [] [] t78035 = true := by
  dsimp only [t78035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116539_ok,t116540_ok,t116541_ok]
  decide +kernel
def t78034 : CertTree := (.conflictDup 3 5 6 8)
theorem t78034_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,7,4,0,3] [] [] t78034 = true := by
  decide +kernel
def t78033 : CertTree := (.conflictDup 2 4 6 8)
theorem t78033_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,7,4,0,3] [] [] t78033 = true := by
  decide +kernel
def t78032 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t78032_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,7,4,0,3] [9] [] t78032 = true := by
  decide +kernel
def t78031 : CertTree := (.advance 3 5 t116538)
theorem t78031_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,7,4,9,3] [] [] t78031 = true := by
  dsimp only [t78031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116538_ok]
  decide +kernel
def t78030 : CertTree := (.advance 3 5 t116537)
theorem t78030_ok : checkTreeNode 11 72 10 [1,5,0,2,8,9,7,4,0,3] [] [] t78030 = true := by
  dsimp only [t78030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116537_ok]
  decide +kernel
def t78029 : CertTree := (.conflictDup 2 4 6 8)
theorem t78029_ok : checkTreeNode 11 72 10 [1,5,9,2,8,0,7,4,0,3] [] [] t78029 = true := by
  decide +kernel
def t78028 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t78028_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,7,4,0,3] [9] [] t78028 = true := by
  decide +kernel
def t78027 : CertTree := (.branch false t116534 [(2,t116535),(4,t116536)])
theorem t78027_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,9,4,8,3] [] [] t78027 = true := by
  dsimp only [t78027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116534_ok,t116535_ok,t116536_ok]
  decide +kernel
def t78026 : CertTree := (.conflictDup 3 5 8 10)
theorem t78026_ok : checkTreeNode 11 72 10 [1,5,0,2,9,7,0,4,8,3] [] [] t78026 = true := by
  decide +kernel
def t78025 : CertTree := (.conflictDup 2 4 8 10)
theorem t78025_ok : checkTreeNode 11 72 10 [1,5,9,2,0,7,0,4,8,3] [] [] t78025 = true := by
  decide +kernel
def t78024 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t78024_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,0,4,8,3] [9] [] t78024 = true := by
  decide +kernel
def t78023 : CertTree := (.conflictDup 6 8 8 10)
theorem t78023_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,8,4,9,3] [] [] t78023 = true := by
  decide +kernel
def t78022 : CertTree := (.branch false t116531 [(2,t116532),(8,t116533)])
theorem t78022_ok : checkTreeNode 11 72 10 [1,5,0,2,9,7,8,4,0,3] [] [] t78022 = true := by
  dsimp only [t78022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116531_ok,t116532_ok,t116533_ok]
  decide +kernel
def t78021 : CertTree := (.conflictDup 0 3 5 7)
theorem t78021_ok : checkTreeNode 11 72 10 [1,5,9,2,0,7,8,4,0,3] [] [] t78021 = true := by
  decide +kernel
def t78020 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t78020_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,8,4,0,3] [9] [] t78020 = true := by
  decide +kernel
def t78019 : CertTree := (.advance 3 5 t116530)
theorem t78019_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,0,4,9,3] [] [] t78019 = true := by
  dsimp only [t78019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116530_ok]
  decide +kernel
def t78018 : CertTree := (.advance 3 5 t116529)
theorem t78018_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,9,4,0,3] [] [] t78018 = true := by
  dsimp only [t78018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116529_ok]
  decide +kernel
def t78017 : CertTree := (.conflictDup 0 3 4 6)
theorem t78017_ok : checkTreeNode 11 72 10 [1,5,9,2,8,7,0,4,0,3] [] [] t78017 = true := by
  decide +kernel
def t78016 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t78016_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,0,4,0,3] [9] [] t78016 = true := by
  decide +kernel
def t78015 : CertTree := (.branch false t116525 [(2,t116526),(5,t116527),(6,t116528)])
theorem t78015_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,0,4,8,3] [] [] t78015 = true := by
  dsimp only [t78015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116525_ok,t116526_ok,t116527_ok,t116528_ok]
  decide +kernel
def t78014 : CertTree := (.branch false t116521 [(2,t116522),(5,t116523),(8,t116524)])
theorem t78014_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,8,4,0,3] [] [] t78014 = true := by
  dsimp only [t78014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116521_ok,t116522_ok,t116523_ok,t116524_ok]
  decide +kernel
def t78013 : CertTree := (.branch false t116517 [(2,t116518),(6,t116519),(8,t116520)])
theorem t78013_ok : checkTreeNode 11 72 10 [1,5,0,2,7,8,0,4,0,3] [] [] t78013 = true := by
  dsimp only [t78013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116517_ok,t116518_ok,t116519_ok,t116520_ok]
  decide +kernel
def t78012 : CertTree := (.advance 5 7 t116516)
theorem t78012_ok : checkTreeNode 11 72 10 [1,0,0,2,7,6,4,0,5,3] [] [] t78012 = true := by
  dsimp only [t78012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116516_ok]
  decide +kernel
def t78011 : CertTree := (.advance 5 7 t116515)
theorem t78011_ok : checkTreeNode 11 72 10 [1,0,7,2,0,6,4,0,5,3] [] [] t78011 = true := by
  dsimp only [t78011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116515_ok]
  decide +kernel
def t78010 : CertTree := (.branch false t116511 [(2,t116512),(4,t116513),(5,t116514)])
theorem t78010_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,4,9,5,3] [] [] t78010 = true := by
  dsimp only [t78010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116511_ok,t116512_ok,t116513_ok,t116514_ok]
  decide +kernel
def t78009 : CertTree := (.branch false t116507 [(2,t116508),(4,t116509),(7,t116510)])
theorem t78009_ok : checkTreeNode 11 72 10 [1,6,0,2,0,9,4,0,5,3] [] [] t78009 = true := by
  dsimp only [t78009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116507_ok,t116508_ok,t116509_ok,t116510_ok]
  decide +kernel
def t78008 : CertTree := (.branch false t116503 [(2,t116504),(5,t116505),(7,t116506)])
theorem t78008_ok : checkTreeNode 11 72 10 [1,6,0,2,9,0,4,0,5,3] [] [] t78008 = true := by
  dsimp only [t78008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116503_ok,t116504_ok,t116505_ok,t116506_ok]
  decide +kernel
def t78007 : CertTree := (.branch false t116499 [(4,t116500),(5,t116501),(7,t116502)])
theorem t78007_ok : checkTreeNode 11 72 10 [1,6,9,2,0,0,4,0,5,3] [] [] t78007 = true := by
  dsimp only [t78007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116499_ok,t116500_ok,t116501_ok,t116502_ok]
  decide +kernel
def t78006 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t78006_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,4,0,5,3] [9] [] t78006 = true := by
  decide +kernel
def t44748 : CertTree := (.advance 8 10 t78059)
theorem t44748_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,8,4,6,3] [] [] t44748 = true := by
  dsimp only [t44748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78059_ok]
  decide +kernel
def t44747 : CertTree := (.conflictDup 4 6 7 10)
theorem t44747_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,0,4,6,3] [] [] t44747 = true := by
  decide +kernel
def t44746 : CertTree := (.conflictDup 2 4 7 9)
theorem t44746_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,0,4,6,3] [] [] t44746 = true := by
  decide +kernel
def t44745 : CertTree := (.conflictDup 0 2 8 10)
theorem t44745_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,0,4,6,3] [] [] t44745 = true := by
  decide +kernel
def t44744 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t44744_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,0,4,6,3] [8] [] t44744 = true := by
  decide +kernel
def t44743 : CertTree := (.branch false t78055 [(1,t78056),(2,t78057),(5,t78058)])
theorem t44743_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,6,4,8,3] [] [] t44743 = true := by
  dsimp only [t44743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78055_ok,t78056_ok,t78057_ok,t78058_ok]
  decide +kernel
def t44742 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t44742_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,6,4,0,3] [] [] t44742 = true := by
  decide +kernel
def t44741 : CertTree := (.conflictDup 2 4 6 8)
theorem t44741_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,6,4,0,3] [] [] t44741 = true := by
  decide +kernel
def t44740 : CertTree := (.advance 0 2 t78054)
theorem t44740_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,6,4,0,3] [] [] t44740 = true := by
  dsimp only [t44740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78054_ok]
  decide +kernel
def t44739 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t44739_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,6,4,0,3] [8] [] t44739 = true := by
  decide +kernel
def t44738 : CertTree := (.conflictDup 4 6 8 10)
theorem t44738_ok : checkTreeNode 11 72 9 [1,0,0,2,5,6,0,4,8,3] [] [] t44738 = true := by
  decide +kernel
def t44737 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t44737_ok : checkTreeNode 11 72 9 [1,0,0,2,5,6,8,4,0,3] [] [] t44737 = true := by
  decide +kernel
def t44736 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t44736_ok : checkTreeNode 11 72 9 [1,0,8,2,5,6,0,4,0,3] [] [] t44736 = true := by
  decide +kernel
def t44735 : CertTree := (.advance 0 2 t78053)
theorem t44735_ok : checkTreeNode 11 72 9 [1,8,0,2,5,6,0,4,0,3] [] [] t44735 = true := by
  dsimp only [t44735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78053_ok]
  decide +kernel
def t44734 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t44734_ok : checkTreeNode 11 72 9 [1,0,0,2,5,6,0,4,0,3] [8] [] t44734 = true := by
  decide +kernel
def t44733 : CertTree := (.dual 10002 [(833,p 0x99a314814a3122082),(834,p 0x89a314814a3122082),(833,p 0x6962948)] [])
theorem t44733_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,8,4,6,3] [] [] t44733 = true := by
  decide +kernel
def t44732 : CertTree := (.advance 8 10 t78052)
theorem t44732_ok : checkTreeNode 11 72 9 [1,0,5,2,0,8,0,4,6,3] [] [] t44732 = true := by
  dsimp only [t44732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78052_ok]
  decide +kernel
def t44731 : CertTree := (.conflictDup 3 5 7 9)
theorem t44731_ok : checkTreeNode 11 72 9 [1,0,5,2,8,0,0,4,6,3] [] [] t44731 = true := by
  decide +kernel
def t44730 : CertTree := (.conflictDup 0 2 8 10)
theorem t44730_ok : checkTreeNode 11 72 9 [1,8,5,2,0,0,0,4,6,3] [] [] t44730 = true := by
  decide +kernel
def t44729 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t44729_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,0,4,6,3] [8] [] t44729 = true := by
  decide +kernel
def t44728 : CertTree := (.branch false t78048 [(1,t78049),(4,t78050),(6,t78051)])
theorem t44728_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,0,4,8,3] [] [] t44728 = true := by
  dsimp only [t44728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78048_ok,t78049_ok,t78050_ok,t78051_ok]
  decide +kernel
def t44727 : CertTree := (.branch false t78044 [(1,t78045),(4,t78046),(8,t78047)])
theorem t44727_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,8,4,0,3] [] [] t44727 = true := by
  dsimp only [t44727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78044_ok,t78045_ok,t78046_ok,t78047_ok]
  decide +kernel
def t44726 : CertTree := (.dual 10002 [(1111,p 0x1529282a41cc1ce5122082),(556,p 0xa94941120e6122082)] [])
theorem t44726_ok : checkTreeNode 11 72 9 [1,0,5,2,8,6,0,4,0,3] [] [] t44726 = true := by
  decide +kernel
def t44725 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44725_ok : checkTreeNode 11 72 9 [1,8,5,2,0,6,0,4,0,3] [] [] t44725 = true := by
  decide +kernel
def t44724 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t44724_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,0,4,0,3] [8] [] t44724 = true := by
  decide +kernel
def t44723 : CertTree := (.branch false t78040 [(2,t78041),(4,t78042),(5,t78043)])
theorem t44723_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,8,4,7,3] [] [] t44723 = true := by
  dsimp only [t44723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78040_ok,t78041_ok,t78042_ok,t78043_ok]
  decide +kernel
def t44722 : CertTree := (.branch false t78036 [(2,t78037),(4,t78038),(6,t78039)])
theorem t44722_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,0,4,7,3] [] [] t44722 = true := by
  dsimp only [t44722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78036_ok,t78037_ok,t78038_ok,t78039_ok]
  decide +kernel
def t44721 : CertTree := (.conflictDup 3 5 8 10)
theorem t44721_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,0,4,7,3] [] [] t44721 = true := by
  decide +kernel
def t44720 : CertTree := (.conflictDup 2 4 8 10)
theorem t44720_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,0,4,7,3] [] [] t44720 = true := by
  decide +kernel
def t44719 : CertTree := (.dual 9998 [(769,p 0x2a89e31482c418820c2),(769,p 0x2279a314824418820c2),(2308,p 0x79a294a)] [])
theorem t44719_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,4,7,3] [8] [] t44719 = true := by
  decide +kernel
def t44718 : CertTree := (.conflictDup 6 8 8 10)
theorem t44718_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,7,4,8,3] [] [] t44718 = true := by
  decide +kernel
def t44717 : CertTree := (.branch false t78032 [(2,t78033),(4,t78034),(8,t78035)])
theorem t44717_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,7,4,0,3] [] [] t44717 = true := by
  dsimp only [t44717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78032_ok,t78033_ok,t78034_ok,t78035_ok]
  decide +kernel
def t44716 : CertTree := (.branch false t78028 [(2,t78029),(5,t78030),(8,t78031)])
theorem t44716_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,7,4,0,3] [] [] t44716 = true := by
  dsimp only [t44716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78028_ok,t78029_ok,t78030_ok,t78031_ok]
  decide +kernel
def t44715 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t44715_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,7,4,0,3] [] [] t44715 = true := by
  decide +kernel
def t44714 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t44714_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,7,4,0,3] [8] [] t44714 = true := by
  decide +kernel
def t44713 : CertTree := (.branch false t78024 [(2,t78025),(4,t78026),(6,t78027)])
theorem t44713_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,0,4,8,3] [] [] t44713 = true := by
  dsimp only [t44713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78024_ok,t78025_ok,t78026_ok,t78027_ok]
  decide +kernel
def t44712 : CertTree := (.branch false t78020 [(2,t78021),(4,t78022),(8,t78023)])
theorem t44712_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,8,4,0,3] [] [] t44712 = true := by
  dsimp only [t44712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78020_ok,t78021_ok,t78022_ok,t78023_ok]
  decide +kernel
def t44711 : CertTree := (.branch false t78016 [(2,t78017),(6,t78018),(8,t78019)])
theorem t44711_ok : checkTreeNode 11 72 9 [1,5,0,2,8,7,0,4,0,3] [] [] t44711 = true := by
  dsimp only [t44711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78016_ok,t78017_ok,t78018_ok,t78019_ok]
  decide +kernel
def t44710 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44710_ok : checkTreeNode 11 72 9 [1,5,8,2,0,7,0,4,0,3] [] [] t44710 = true := by
  decide +kernel
def t44709 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t44709_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,0,4,0,3] [8] [] t44709 = true := by
  decide +kernel
def t44708 : CertTree := (.advance 3 5 t78015)
theorem t44708_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,0,4,8,3] [] [] t44708 = true := by
  dsimp only [t44708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78015_ok]
  decide +kernel
def t44707 : CertTree := (.advance 3 5 t78014)
theorem t44707_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,8,4,0,3] [] [] t44707 = true := by
  dsimp only [t44707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78014_ok]
  decide +kernel
def t44706 : CertTree := (.advance 3 5 t78013)
theorem t44706_ok : checkTreeNode 11 72 9 [1,5,0,2,7,8,0,4,0,3] [] [] t44706 = true := by
  dsimp only [t44706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78013_ok]
  decide +kernel
def t44705 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t44705_ok : checkTreeNode 11 72 9 [1,5,8,2,7,0,0,4,0,3] [] [] t44705 = true := by
  decide +kernel
def t44704 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t44704_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,0,4,0,3] [8] [] t44704 = true := by
  decide +kernel
def t44703 : CertTree := (.advance 3 5 t78012)
theorem t44703_ok : checkTreeNode 11 72 9 [1,0,0,2,7,6,4,0,5,3] [] [] t44703 = true := by
  dsimp only [t44703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78012_ok]
  decide +kernel
def t44702 : CertTree := (.advance 2 4 t78011)
theorem t44702_ok : checkTreeNode 11 72 9 [1,0,7,2,0,6,4,0,5,3] [] [] t44702 = true := by
  dsimp only [t44702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78011_ok]
  decide +kernel
def t44701 : CertTree := (.branch false t78006 [(2,t78007),(4,t78008),(5,t78009),(7,t78010)])
theorem t44701_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,4,0,5,3] [] [] t44701 = true := by
  dsimp only [t44701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78006_ok,t78007_ok,t78008_ok,t78009_ok,t78010_ok]
  decide +kernel
def t21946 : CertTree := (.branch false t44744 [(1,t44745),(2,t44746),(5,t44747),(6,t44748)])
theorem t21946_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,0,4,6,3] [] [] t21946 = true := by
  dsimp only [t21946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44744_ok,t44745_ok,t44746_ok,t44747_ok,t44748_ok]
  decide +kernel
def t21945 : CertTree := (.branch false t44739 [(1,t44740),(2,t44741),(5,t44742),(8,t44743)])
theorem t21945_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,6,4,0,3] [] [] t21945 = true := by
  dsimp only [t21945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44739_ok,t44740_ok,t44741_ok,t44742_ok,t44743_ok]
  decide +kernel
def t21944 : CertTree := (.branch false t44734 [(1,t44735),(2,t44736),(6,t44737),(8,t44738)])
theorem t21944_ok : checkTreeNode 11 72 8 [1,0,0,2,5,6,0,4,0,3] [] [] t21944 = true := by
  dsimp only [t21944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44734_ok,t44735_ok,t44736_ok,t44737_ok,t44738_ok]
  decide +kernel
def t21943 : CertTree := (.branch false t44729 [(1,t44730),(4,t44731),(5,t44732),(6,t44733)])
theorem t21943_ok : checkTreeNode 11 72 8 [1,0,5,2,0,0,0,4,6,3] [] [] t21943 = true := by
  dsimp only [t21943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44729_ok,t44730_ok,t44731_ok,t44732_ok,t44733_ok]
  decide +kernel
def t21942 : CertTree := (.branch false t44724 [(1,t44725),(4,t44726),(6,t44727),(8,t44728)])
theorem t21942_ok : checkTreeNode 11 72 8 [1,0,5,2,0,6,0,4,0,3] [] [] t21942 = true := by
  dsimp only [t21942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44724_ok,t44725_ok,t44726_ok,t44727_ok,t44728_ok]
  decide +kernel
def t21941 : CertTree := (.branch false t44719 [(2,t44720),(4,t44721),(5,t44722),(6,t44723)])
theorem t21941_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,0,4,7,3] [] [] t21941 = true := by
  dsimp only [t21941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44719_ok,t44720_ok,t44721_ok,t44722_ok,t44723_ok]
  decide +kernel
def t21940 : CertTree := (.branch false t44714 [(2,t44715),(4,t44716),(5,t44717),(8,t44718)])
theorem t21940_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,7,4,0,3] [] [] t21940 = true := by
  dsimp only [t21940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44714_ok,t44715_ok,t44716_ok,t44717_ok,t44718_ok]
  decide +kernel
def t21939 : CertTree := (.branch false t44709 [(2,t44710),(4,t44711),(6,t44712),(8,t44713)])
theorem t21939_ok : checkTreeNode 11 72 8 [1,5,0,2,0,7,0,4,0,3] [] [] t21939 = true := by
  dsimp only [t21939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44709_ok,t44710_ok,t44711_ok,t44712_ok,t44713_ok]
  decide +kernel
def t21938 : CertTree := (.branch false t44704 [(2,t44705),(5,t44706),(6,t44707),(8,t44708)])
theorem t21938_ok : checkTreeNode 11 72 8 [1,5,0,2,7,0,0,4,0,3] [] [] t21938 = true := by
  dsimp only [t21938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44704_ok,t44705_ok,t44706_ok,t44707_ok,t44708_ok]
  decide +kernel
def t21937 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t21937_ok : checkTreeNode 11 72 8 [1,5,7,2,0,0,0,4,0,3] [] [] t21937 = true := by
  decide +kernel
def t21936 : CertTree := (.dual 7 [(1,p 0x1529282a89e31482c418820c2)] [])
theorem t21936_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,0,4,0,3] [7] [] t21936 = true := by
  decide +kernel
def t21935 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t21935_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,4,7,5,3] [] [] t21935 = true := by
  decide +kernel
def t21934 : CertTree := (.advance 8 10 t44703)
theorem t21934_ok : checkTreeNode 11 72 8 [1,0,0,2,7,6,4,0,5,3] [] [] t21934 = true := by
  dsimp only [t21934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44703_ok]
  decide +kernel
def t21933 : CertTree := (.advance 8 10 t44702)
theorem t21933_ok : checkTreeNode 11 72 8 [1,0,7,2,0,6,4,0,5,3] [] [] t21933 = true := by
  dsimp only [t21933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44702_ok]
  decide +kernel
def t21932 : CertTree := (.conflictDup 0 2 8 10)
theorem t21932_ok : checkTreeNode 11 72 8 [1,7,0,2,0,6,4,0,5,3] [] [] t21932 = true := by
  decide +kernel
def t21931 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t21931_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,4,0,5,3] [7] [] t21931 = true := by
  decide +kernel
def t21930 : CertTree := (.advance 8 10 t44701)
theorem t21930_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,4,0,5,3] [] [] t21930 = true := by
  dsimp only [t21930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44701_ok]
  decide +kernel
def t8320 : CertTree := (.advance 3 5 t21946)
theorem t8320_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,0,4,6,3] [] [] t8320 = true := by
  dsimp only [t8320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21946_ok]
  decide +kernel
def t8319 : CertTree := (.advance 3 5 t21945)
theorem t8319_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,6,4,0,3] [] [] t8319 = true := by
  dsimp only [t8319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21945_ok]
  decide +kernel
def t8318 : CertTree := (.advance 3 5 t21944)
theorem t8318_ok : checkTreeNode 11 72 7 [1,0,0,2,5,6,0,4,0,3] [] [] t8318 = true := by
  dsimp only [t8318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21944_ok]
  decide +kernel
def t8317 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t8317_ok : checkTreeNode 11 72 7 [1,0,6,2,5,0,0,4,0,3] [] [] t8317 = true := by
  decide +kernel
def t8316 : CertTree := (.conflictDup 0 2 3 5)
theorem t8316_ok : checkTreeNode 11 72 7 [1,6,0,2,5,0,0,4,0,3] [] [] t8316 = true := by
  decide +kernel
def t8315 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t8315_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,0,4,0,3] [6] [] t8315 = true := by
  decide +kernel
def t8314 : CertTree := (.advance 2 4 t21943)
theorem t8314_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,0,4,6,3] [] [] t8314 = true := by
  dsimp only [t8314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21943_ok]
  decide +kernel
def t8313 : CertTree := (.dual 10000 [(263,p 0xa94940a49caa241481ca3162882),(1316,p 0xa94940a49c89a314814a3122082)] [])
theorem t8313_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,6,4,0,3] [] [] t8313 = true := by
  decide +kernel
def t8312 : CertTree := (.advance 2 4 t21942)
theorem t8312_ok : checkTreeNode 11 72 7 [1,0,5,2,0,6,0,4,0,3] [] [] t8312 = true := by
  dsimp only [t8312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21942_ok]
  decide +kernel
def t8311 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t8311_ok : checkTreeNode 11 72 7 [1,0,5,2,6,0,0,4,0,3] [] [] t8311 = true := by
  decide +kernel
def t8310 : CertTree := (.conflictDup 0 2 2 4)
theorem t8310_ok : checkTreeNode 11 72 7 [1,6,5,2,0,0,0,4,0,3] [] [] t8310 = true := by
  decide +kernel
def t8309 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t8309_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,0,4,0,3] [6] [] t8309 = true := by
  decide +kernel
def t8308 : CertTree := (.branch false t21936 [(2,t21937),(4,t21938),(5,t21939),(6,t21940),(8,t21941)])
theorem t8308_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,0,4,0,3] [] [] t8308 = true := by
  dsimp only [t8308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21936_ok,t21937_ok,t21938_ok,t21939_ok,t21940_ok,t21941_ok]
  decide +kernel
def t8307 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8307_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,4,6,5,3] [] [] t8307 = true := by
  decide +kernel
def t8306 : CertTree := (.branch false t21931 [(1,t21932),(2,t21933),(4,t21934),(7,t21935)])
theorem t8306_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,4,0,5,3] [] [] t8306 = true := by
  dsimp only [t8306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21931_ok,t21932_ok,t21933_ok,t21934_ok,t21935_ok]
  decide +kernel
def t8305 : CertTree := (.conflictDup 3 5 8 10)
theorem t8305_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,4,0,5,3] [] [] t8305 = true := by
  decide +kernel
def t8304 : CertTree := (.conflictDup 2 4 8 10)
theorem t8304_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,4,0,5,3] [] [] t8304 = true := by
  decide +kernel
def t8303 : CertTree := (.advance 0 2 t21930)
theorem t8303_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,4,0,5,3] [] [] t8303 = true := by
  dsimp only [t8303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21930_ok]
  decide +kernel
def t8302 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t8302_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,4,0,5,3] [6] [] t8302 = true := by
  decide +kernel
def t2458 : CertTree := (.branch false t8315 [(1,t8316),(2,t8317),(5,t8318),(6,t8319),(8,t8320)])
theorem t2458_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,0,4,0,3] [] [] t2458 = true := by
  dsimp only [t2458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8315_ok,t8316_ok,t8317_ok,t8318_ok,t8319_ok,t8320_ok]
  decide +kernel
def t2457 : CertTree := (.branch false t8309 [(1,t8310),(4,t8311),(5,t8312),(6,t8313),(8,t8314)])
theorem t2457_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,0,4,0,3] [] [] t2457 = true := by
  dsimp only [t2457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8309_ok,t8310_ok,t8311_ok,t8312_ok,t8313_ok,t8314_ok]
  decide +kernel
def t2456 : CertTree := (.advance 0 2 t8308)
theorem t2456_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,0,4,0,3] [] [] t2456 = true := by
  dsimp only [t2456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8308_ok]
  decide +kernel
def t2455 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t2455_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,4,0,3] [5] [] t2455 = true := by
  decide +kernel
def t2454 : CertTree := (.branch false t8302 [(1,t8303),(2,t8304),(4,t8305),(5,t8306),(7,t8307)])
theorem t2454_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,0,5,3] [] [] t2454 = true := by
  dsimp only [t2454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8302_ok,t8303_ok,t8304_ok,t8305_ok,t8306_ok,t8307_ok]
  decide +kernel
end Pure11L72
