import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226045 : CertTree := (.conflictDup 0 5 6 10)
theorem t226045_ok : checkTreeNode 11 72 16 [1,9,15,2,6,5,12,14,4,3] [] [] t226045 = true := by
  decide +kernel
def t226044 : CertTree := (.dual 1 [] [])
theorem t226044_ok : checkTreeNode 11 72 16 [1,9,0,2,6,5,12,14,4,3] [15] [] t226044 = true := by
  decide +kernel
def t226043 : CertTree := (.conflictDup 2 4 7 10)
theorem t226043_ok : checkTreeNode 11 72 16 [1,5,15,2,9,12,8,10,4,3] [13] [] t226043 = true := by
  decide +kernel
def t226042 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226042_ok : checkTreeNode 11 72 16 [1,5,0,2,9,12,8,10,4,3] [15,13] [] t226042 = true := by
  decide +kernel
def t226041 : CertTree := (.conflictDup 0 4 6 9)
theorem t226041_ok : checkTreeNode 11 72 16 [1,5,15,2,12,8,10,9,4,3] [11] [] t226041 = true := by
  decide +kernel
def t226040 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226040_ok : checkTreeNode 11 72 16 [1,5,0,2,12,8,10,9,4,3] [15,11] [] t226040 = true := by
  decide +kernel
def t220751 : CertTree := (.conflictDup 5 7 7 10)
theorem t220751_ok : checkTreeNode 11 72 15 [1,9,0,2,6,5,14,12,4,3] [] [] t220751 = true := by
  decide +kernel
def t220750 : CertTree := (.conflictDup 2 4 7 9)
theorem t220750_ok : checkTreeNode 11 72 15 [1,9,14,2,6,5,0,12,4,3] [] [] t220750 = true := by
  decide +kernel
def t220749 : CertTree := (.dual 1 [] [])
theorem t220749_ok : checkTreeNode 11 72 15 [1,9,0,2,6,5,0,12,4,3] [14] [] t220749 = true := by
  decide +kernel
def t220748 : CertTree := (.branch false t226044 [(2,t226045)])
theorem t220748_ok : checkTreeNode 11 72 15 [1,9,0,2,6,5,12,14,4,3] [] [] t220748 = true := by
  dsimp only [t220748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226044_ok,t226045_ok]
  decide +kernel
def t220747 : CertTree := (.conflictDup 1 3 4 7)
theorem t220747_ok : checkTreeNode 11 72 15 [1,9,14,2,6,5,12,0,4,3] [] [] t220747 = true := by
  decide +kernel
def t220746 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220746_ok : checkTreeNode 11 72 15 [1,9,0,2,6,5,12,0,4,3] [14] [] t220746 = true := by
  decide +kernel
def t220745 : CertTree := (.branch false t226042 [(2,t226043)])
theorem t220745_ok : checkTreeNode 11 72 15 [1,5,0,2,9,12,8,10,4,3] [13] [] t220745 = true := by
  dsimp only [t220745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226042_ok,t226043_ok]
  decide +kernel
def t220744 : CertTree := (.branch false t226040 [(2,t226041)])
theorem t220744_ok : checkTreeNode 11 72 15 [1,5,0,2,12,8,10,9,4,3] [11] [] t220744 = true := by
  dsimp only [t220744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226040_ok,t226041_ok]
  decide +kernel
def t220743 : CertTree := (.conflictDup 0 5 6 10)
theorem t220743_ok : checkTreeNode 11 72 15 [1,5,14,2,8,9,12,11,4,3] [13] [] t220743 = true := by
  decide +kernel
def t220742 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220742_ok : checkTreeNode 11 72 15 [1,5,0,2,8,9,12,11,4,3] [14,13] [] t220742 = true := by
  decide +kernel
def t208716 : CertTree := (.conflictDup 3 6 7 9)
theorem t208716_ok : checkTreeNode 11 72 14 [1,8,0,2,10,5,6,13,4,3] [] [] t208716 = true := by
  decide +kernel
def t208715 : CertTree := (.conflictDup 1 3 4 7)
theorem t208715_ok : checkTreeNode 11 72 14 [1,8,13,2,10,5,6,0,4,3] [] [] t208715 = true := by
  decide +kernel
def t208714 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t208714_ok : checkTreeNode 11 72 14 [1,8,0,2,10,5,6,0,4,3] [13] [] t208714 = true := by
  decide +kernel
def t208713 : CertTree := (.conflictDup 1 4 7 10)
theorem t208713_ok : checkTreeNode 11 72 14 [1,8,10,2,0,5,6,13,4,3] [] [] t208713 = true := by
  decide +kernel
def t208712 : CertTree := (.conflictDup 1 3 4 6)
theorem t208712_ok : checkTreeNode 11 72 14 [1,8,10,2,13,5,6,0,4,3] [] [] t208712 = true := by
  decide +kernel
def t208711 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t208711_ok : checkTreeNode 11 72 14 [1,8,10,2,0,5,6,0,4,3] [13] [] t208711 = true := by
  decide +kernel
def t208710 : CertTree := (.branch false t220749 [(2,t220750),(6,t220751)])
theorem t208710_ok : checkTreeNode 11 72 14 [1,9,0,2,6,5,0,12,4,3] [] [] t208710 = true := by
  dsimp only [t208710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220749_ok,t220750_ok,t220751_ok]
  decide +kernel
def t208709 : CertTree := (.branch false t220746 [(2,t220747),(7,t220748)])
theorem t208709_ok : checkTreeNode 11 72 14 [1,9,0,2,6,5,12,0,4,3] [] [] t208709 = true := by
  dsimp only [t208709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220746_ok,t220747_ok,t220748_ok]
  decide +kernel
def t208708 : CertTree := (.conflictDup 4 6 6 9)
theorem t208708_ok : checkTreeNode 11 72 14 [1,5,0,2,9,13,10,8,4,3] [] [] t208708 = true := by
  decide +kernel
def t208707 : CertTree := (.conflictDup 2 4 7 10)
theorem t208707_ok : checkTreeNode 11 72 14 [1,5,13,2,9,0,10,8,4,3] [] [] t208707 = true := by
  decide +kernel
def t208706 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t208706_ok : checkTreeNode 11 72 14 [1,5,0,2,9,0,10,8,4,3] [13] [] t208706 = true := by
  decide +kernel
def t208705 : CertTree := (.conflictDup 3 6 6 8)
theorem t208705_ok : checkTreeNode 11 72 14 [1,5,0,2,9,10,13,8,4,3] [] [] t208705 = true := by
  decide +kernel
def t208704 : CertTree := (.conflictDup 2 4 7 10)
theorem t208704_ok : checkTreeNode 11 72 14 [1,5,13,2,9,10,0,8,4,3] [] [] t208704 = true := by
  decide +kernel
def t208703 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t208703_ok : checkTreeNode 11 72 14 [1,5,0,2,9,10,0,8,4,3] [13] [] t208703 = true := by
  decide +kernel
def t208702 : CertTree := (.conflictDup 5 7 7 9)
theorem t208702_ok : checkTreeNode 11 72 14 [1,5,0,2,10,9,8,13,4,3] [11] [] t208702 = true := by
  decide +kernel
def t208701 : CertTree := (.conflictDup 0 3 4 6)
theorem t208701_ok : checkTreeNode 11 72 14 [1,5,13,2,10,9,8,0,4,3] [11] [] t208701 = true := by
  decide +kernel
def t208700 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208700_ok : checkTreeNode 11 72 14 [1,5,0,2,10,9,8,0,4,3] [13,11] [] t208700 = true := by
  decide +kernel
def t208699 : CertTree := (.conflictDup 1 3 6 8)
theorem t208699_ok : checkTreeNode 11 72 14 [1,5,13,2,9,12,8,10,4,3] [] [] t208699 = true := by
  decide +kernel
def t208698 : CertTree := (.advance 7 9 t220745)
theorem t208698_ok : checkTreeNode 11 72 14 [1,5,0,2,9,12,8,10,4,3] [13] [] t208698 = true := by
  dsimp only [t208698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220745_ok]
  decide +kernel
def t208697 : CertTree := (.conflictDup 3 6 6 8)
theorem t208697_ok : checkTreeNode 11 72 14 [1,5,0,2,9,10,8,13,4,3] [12] [] t208697 = true := by
  decide +kernel
def t208696 : CertTree := (.conflictDup 1 3 5 7)
theorem t208696_ok : checkTreeNode 11 72 14 [1,5,13,2,9,10,8,0,4,3] [12] [] t208696 = true := by
  decide +kernel
def t208695 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208695_ok : checkTreeNode 11 72 14 [1,5,0,2,9,10,8,0,4,3] [13,12] [] t208695 = true := by
  decide +kernel
def t208694 : CertTree := (.conflictDup 1 4 7 9)
theorem t208694_ok : checkTreeNode 11 72 14 [1,5,10,2,9,0,8,13,4,3] [] [] t208694 = true := by
  decide +kernel
def t208693 : CertTree := (.conflictDup 2 5 5 7)
theorem t208693_ok : checkTreeNode 11 72 14 [1,5,10,2,9,13,8,0,4,3] [] [] t208693 = true := by
  decide +kernel
def t208692 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208692_ok : checkTreeNode 11 72 14 [1,5,10,2,9,0,8,0,4,3] [13] [] t208692 = true := by
  decide +kernel
def t208691 : CertTree := (.advance 3 5 t220744)
theorem t208691_ok : checkTreeNode 11 72 14 [1,5,0,2,12,8,10,9,4,3] [11] [] t208691 = true := by
  dsimp only [t208691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220744_ok]
  decide +kernel
def t208690 : CertTree := (.conflictDup 3 6 7 10)
theorem t208690_ok : checkTreeNode 11 72 14 [1,5,0,2,10,8,9,13,4,3] [11] [] t208690 = true := by
  decide +kernel
def t208689 : CertTree := (.conflictDup 1 3 4 6)
theorem t208689_ok : checkTreeNode 11 72 14 [1,5,13,2,10,8,9,0,4,3] [11] [] t208689 = true := by
  decide +kernel
def t208688 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208688_ok : checkTreeNode 11 72 14 [1,5,0,2,10,8,9,0,4,3] [13,11] [] t208688 = true := by
  decide +kernel
def t208687 : CertTree := (.conflictDup 4 6 7 9)
theorem t208687_ok : checkTreeNode 11 72 14 [1,5,0,2,9,8,10,13,4,3] [12] [] t208687 = true := by
  decide +kernel
def t208686 : CertTree := (.conflictDup 1 3 5 7)
theorem t208686_ok : checkTreeNode 11 72 14 [1,5,13,2,9,8,10,0,4,3] [12] [] t208686 = true := by
  decide +kernel
def t208685 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208685_ok : checkTreeNode 11 72 14 [1,5,0,2,9,8,10,0,4,3] [13,12] [] t208685 = true := by
  decide +kernel
def t208684 : CertTree := (.conflictDup 1 3 7 10)
theorem t208684_ok : checkTreeNode 11 72 14 [1,5,13,2,8,9,12,11,4,3] [] [] t208684 = true := by
  decide +kernel
def t208683 : CertTree := (.branch false t220742 [(2,t220743)])
theorem t208683_ok : checkTreeNode 11 72 14 [1,5,0,2,8,9,12,11,4,3] [13] [] t208683 = true := by
  dsimp only [t208683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220742_ok,t220743_ok]
  decide +kernel
def t208682 : CertTree := (.conflictDup 5 7 7 10)
theorem t208682_ok : checkTreeNode 11 72 14 [1,5,0,2,8,9,11,13,4,3] [12] [] t208682 = true := by
  decide +kernel
def t208681 : CertTree := (.conflictDup 1 4 5 7)
theorem t208681_ok : checkTreeNode 11 72 14 [1,5,13,2,8,9,11,0,4,3] [12] [] t208681 = true := by
  decide +kernel
def t208680 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208680_ok : checkTreeNode 11 72 14 [1,5,0,2,8,9,11,0,4,3] [13,12] [] t208680 = true := by
  decide +kernel
def t185878 : CertTree := (.conflictDup 4 6 6 8)
theorem t185878_ok : checkTreeNode 11 72 13 [1,8,0,2,12,5,11,6,4,3] [] [] t185878 = true := by
  decide +kernel
def t185877 : CertTree := (.conflictDup 0 3 6 9)
theorem t185877_ok : checkTreeNode 11 72 13 [1,8,12,2,0,5,11,6,4,3] [] [] t185877 = true := by
  decide +kernel
def t185876 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t185876_ok : checkTreeNode 11 72 13 [1,8,0,2,0,5,11,6,4,3] [12] [] t185876 = true := by
  decide +kernel
def t185875 : CertTree := (.conflictDup 4 6 7 10)
theorem t185875_ok : checkTreeNode 11 72 13 [1,8,0,2,12,5,6,10,4,3] [] [] t185875 = true := by
  decide +kernel
def t185874 : CertTree := (.conflictDup 2 4 7 9)
theorem t185874_ok : checkTreeNode 11 72 13 [1,8,12,2,0,5,6,10,4,3] [] [] t185874 = true := by
  decide +kernel
def t185873 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t185873_ok : checkTreeNode 11 72 13 [1,8,0,2,0,5,6,10,4,3] [12] [] t185873 = true := by
  decide +kernel
def t185872 : CertTree := (.branch false t208714 [(2,t208715),(7,t208716)])
theorem t185872_ok : checkTreeNode 11 72 13 [1,8,0,2,10,5,6,0,4,3] [] [] t185872 = true := by
  dsimp only [t185872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208714_ok,t208715_ok,t208716_ok]
  decide +kernel
def t185871 : CertTree := (.branch false t208711 [(4,t208712),(7,t208713)])
theorem t185871_ok : checkTreeNode 11 72 13 [1,8,10,2,0,5,6,0,4,3] [] [] t185871 = true := by
  dsimp only [t185871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208711_ok,t208712_ok,t208713_ok]
  decide +kernel
def t185870 : CertTree := (.advance 3 6 t208710)
theorem t185870_ok : checkTreeNode 11 72 13 [1,9,0,2,6,5,0,12,4,3] [] [] t185870 = true := by
  dsimp only [t185870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208710_ok]
  decide +kernel
def t185869 : CertTree := (.advance 3 6 t208709)
theorem t185869_ok : checkTreeNode 11 72 13 [1,9,0,2,6,5,12,0,4,3] [] [] t185869 = true := by
  dsimp only [t185869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208709_ok]
  decide +kernel
def t185868 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t185868_ok : checkTreeNode 11 72 13 [1,9,12,2,6,5,0,0,4,3] [] [] t185868 = true := by
  decide +kernel
def t185867 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t185867_ok : checkTreeNode 11 72 13 [1,9,0,2,6,5,0,0,4,3] [12] [] t185867 = true := by
  decide +kernel
def t185866 : CertTree := (.conflictDup 0 4 7 10)
theorem t185866_ok : checkTreeNode 11 72 13 [1,10,6,2,0,5,9,12,4,3] [] [] t185866 = true := by
  decide +kernel
def t185865 : CertTree := (.conflictDup 3 5 5 7)
theorem t185865_ok : checkTreeNode 11 72 13 [1,10,6,2,12,5,9,0,4,3] [] [] t185865 = true := by
  decide +kernel
def t185864 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185864_ok : checkTreeNode 11 72 13 [1,10,6,2,0,5,9,0,4,3] [12] [] t185864 = true := by
  decide +kernel
def t185863 : CertTree := (.conflictDup 3 6 7 9)
theorem t185863_ok : checkTreeNode 11 72 13 [1,0,6,2,9,5,10,12,4,3] [] [] t185863 = true := by
  decide +kernel
def t185862 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t185862_ok : checkTreeNode 11 72 13 [1,12,6,2,9,5,10,0,4,3] [] [] t185862 = true := by
  decide +kernel
def t185861 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t185861_ok : checkTreeNode 11 72 13 [1,0,6,2,9,5,10,0,4,3] [12] [] t185861 = true := by
  decide +kernel
def t185860 : CertTree := (.branch false t208706 [(2,t208707),(5,t208708)])
theorem t185860_ok : checkTreeNode 11 72 13 [1,5,0,2,9,0,10,8,4,3] [] [] t185860 = true := by
  dsimp only [t185860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208706_ok,t208707_ok,t208708_ok]
  decide +kernel
def t185859 : CertTree := (.branch false t208703 [(2,t208704),(6,t208705)])
theorem t185859_ok : checkTreeNode 11 72 13 [1,5,0,2,9,10,0,8,4,3] [] [] t185859 = true := by
  dsimp only [t185859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208703_ok,t208704_ok,t208705_ok]
  decide +kernel
def t185858 : CertTree := (.branch false t208700 [(2,t208701),(7,t208702)])
theorem t185858_ok : checkTreeNode 11 72 13 [1,5,0,2,10,9,8,0,4,3] [11] [] t185858 = true := by
  dsimp only [t185858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208700_ok,t208701_ok,t208702_ok]
  decide +kernel
def t185857 : CertTree := (.conflictDup 3 6 6 9)
theorem t185857_ok : checkTreeNode 11 72 13 [1,5,0,2,12,9,8,11,4,3] [10] [] t185857 = true := by
  decide +kernel
def t185856 : CertTree := (.conflictDup 0 3 7 10)
theorem t185856_ok : checkTreeNode 11 72 13 [1,5,12,2,0,9,8,11,4,3] [10] [] t185856 = true := by
  decide +kernel
def t185855 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185855_ok : checkTreeNode 11 72 13 [1,5,0,2,0,9,8,11,4,3] [12,10] [] t185855 = true := by
  decide +kernel
def t185854 : CertTree := (.conflictDup 4 6 6 8)
theorem t185854_ok : checkTreeNode 11 72 13 [1,5,0,2,11,9,8,12,4,3] [10] [] t185854 = true := by
  decide +kernel
def t185853 : CertTree := (.conflictDup 1 3 5 7)
theorem t185853_ok : checkTreeNode 11 72 13 [1,5,12,2,11,9,8,0,4,3] [10] [] t185853 = true := by
  decide +kernel
def t185852 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185852_ok : checkTreeNode 11 72 13 [1,5,0,2,11,9,8,0,4,3] [12,10] [] t185852 = true := by
  decide +kernel
def t185851 : CertTree := (.branch false t208698 [(2,t208699)])
theorem t185851_ok : checkTreeNode 11 72 13 [1,5,0,2,9,12,8,10,4,3] [] [] t185851 = true := by
  dsimp only [t185851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208698_ok,t208699_ok]
  decide +kernel
def t185850 : CertTree := (.conflictDup 1 3 7 10)
theorem t185850_ok : checkTreeNode 11 72 13 [1,5,12,2,9,0,8,10,4,3] [] [] t185850 = true := by
  decide +kernel
def t185849 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t185849_ok : checkTreeNode 11 72 13 [1,5,0,2,9,0,8,10,4,3] [12] [] t185849 = true := by
  decide +kernel
def t185848 : CertTree := (.conflictDup 4 6 7 10)
theorem t185848_ok : checkTreeNode 11 72 13 [1,5,0,2,9,10,8,12,4,3] [] [] t185848 = true := by
  decide +kernel
def t185847 : CertTree := (.conflictDup 0 3 5 7)
theorem t185847_ok : checkTreeNode 11 72 13 [1,5,12,2,9,10,8,0,4,3] [] [] t185847 = true := by
  decide +kernel
def t185846 : CertTree := (.branch false t208695 [(2,t208696),(7,t208697)])
theorem t185846_ok : checkTreeNode 11 72 13 [1,5,0,2,9,10,8,0,4,3] [12] [] t185846 = true := by
  dsimp only [t185846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208695_ok,t208696_ok,t208697_ok]
  decide +kernel
def t185845 : CertTree := (.branch false t208692 [(5,t208693),(7,t208694)])
theorem t185845_ok : checkTreeNode 11 72 13 [1,5,10,2,9,0,8,0,4,3] [] [] t185845 = true := by
  dsimp only [t185845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208692_ok,t208693_ok,t208694_ok]
  decide +kernel
def t185844 : CertTree := (.conflictDup 1 4 7 9)
theorem t185844_ok : checkTreeNode 11 72 13 [1,5,9,2,0,10,8,12,4,3] [] [] t185844 = true := by
  decide +kernel
def t185843 : CertTree := (.conflictDup 1 3 3 5)
theorem t185843_ok : checkTreeNode 11 72 13 [1,5,9,2,12,10,8,0,4,3] [] [] t185843 = true := by
  decide +kernel
def t185842 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185842_ok : checkTreeNode 11 72 13 [1,5,9,2,0,10,8,0,4,3] [12] [] t185842 = true := by
  decide +kernel
def t185841 : CertTree := (.advance 7 9 t208691)
theorem t185841_ok : checkTreeNode 11 72 13 [1,5,0,2,12,8,10,9,4,3] [11] [] t185841 = true := by
  dsimp only [t185841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208691_ok]
  decide +kernel
def t185840 : CertTree := (.conflictDup 1 4 6 8)
theorem t185840_ok : checkTreeNode 11 72 13 [1,5,12,2,0,8,10,9,4,3] [11] [] t185840 = true := by
  decide +kernel
def t185839 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185839_ok : checkTreeNode 11 72 13 [1,5,0,2,0,8,10,9,4,3] [12,11] [] t185839 = true := by
  decide +kernel
def t185838 : CertTree := (.branch false t208688 [(2,t208689),(7,t208690)])
theorem t185838_ok : checkTreeNode 11 72 13 [1,5,0,2,10,8,9,0,4,3] [11] [] t185838 = true := by
  dsimp only [t185838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208688_ok,t208689_ok,t208690_ok]
  decide +kernel
def t185837 : CertTree := (.conflictDup 4 6 6 8)
theorem t185837_ok : checkTreeNode 11 72 13 [1,5,0,2,12,8,9,11,4,3] [10] [] t185837 = true := by
  decide +kernel
def t185836 : CertTree := (.conflictDup 0 3 7 10)
theorem t185836_ok : checkTreeNode 11 72 13 [1,5,12,2,0,8,9,11,4,3] [10] [] t185836 = true := by
  decide +kernel
def t185835 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185835_ok : checkTreeNode 11 72 13 [1,5,0,2,0,8,9,11,4,3] [12,10] [] t185835 = true := by
  decide +kernel
def t185834 : CertTree := (.conflictDup 4 6 7 10)
theorem t185834_ok : checkTreeNode 11 72 13 [1,5,0,2,11,8,9,12,4,3] [10] [] t185834 = true := by
  decide +kernel
def t185833 : CertTree := (.conflictDup 1 3 5 7)
theorem t185833_ok : checkTreeNode 11 72 13 [1,5,12,2,11,8,9,0,4,3] [10] [] t185833 = true := by
  decide +kernel
def t185832 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185832_ok : checkTreeNode 11 72 13 [1,5,0,2,11,8,9,0,4,3] [12,10] [] t185832 = true := by
  decide +kernel
def t185831 : CertTree := (.conflictDup 3 6 7 10)
theorem t185831_ok : checkTreeNode 11 72 13 [1,5,0,2,9,8,10,12,4,3] [] [] t185831 = true := by
  decide +kernel
def t185830 : CertTree := (.conflictDup 0 3 5 7)
theorem t185830_ok : checkTreeNode 11 72 13 [1,5,12,2,9,8,10,0,4,3] [] [] t185830 = true := by
  decide +kernel
def t185829 : CertTree := (.branch false t208685 [(2,t208686),(7,t208687)])
theorem t185829_ok : checkTreeNode 11 72 13 [1,5,0,2,9,8,10,0,4,3] [12] [] t185829 = true := by
  dsimp only [t185829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208685_ok,t208686_ok,t208687_ok]
  decide +kernel
def t185828 : CertTree := (.conflictDup 1 4 7 9)
theorem t185828_ok : checkTreeNode 11 72 13 [1,5,9,2,0,8,10,12,4,3] [] [] t185828 = true := by
  decide +kernel
def t185827 : CertTree := (.conflictDup 1 3 3 5)
theorem t185827_ok : checkTreeNode 11 72 13 [1,5,9,2,12,8,10,0,4,3] [] [] t185827 = true := by
  decide +kernel
def t185826 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185826_ok : checkTreeNode 11 72 13 [1,5,9,2,0,8,10,0,4,3] [12] [] t185826 = true := by
  decide +kernel
def t185825 : CertTree := (.conflictDup 4 6 6 8)
theorem t185825_ok : checkTreeNode 11 72 13 [1,5,0,2,8,12,11,9,4,3] [] [] t185825 = true := by
  decide +kernel
def t185824 : CertTree := (.conflictDup 1 5 6 10)
theorem t185824_ok : checkTreeNode 11 72 13 [1,5,12,2,8,0,11,9,4,3] [] [] t185824 = true := by
  decide +kernel
def t185823 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t185823_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,11,9,4,3] [12] [] t185823 = true := by
  decide +kernel
def t185822 : CertTree := (.conflictDup 3 6 6 8)
theorem t185822_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,12,9,4,3] [] [] t185822 = true := by
  decide +kernel
def t185821 : CertTree := (.conflictDup 1 4 4 6)
theorem t185821_ok : checkTreeNode 11 72 13 [1,5,12,2,8,11,0,9,4,3] [] [] t185821 = true := by
  decide +kernel
def t185820 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t185820_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,0,9,4,3] [12] [] t185820 = true := by
  decide +kernel
def t185819 : CertTree := (.conflictDup 4 6 6 8)
theorem t185819_ok : checkTreeNode 11 72 13 [1,5,0,2,8,12,9,11,4,3] [] [] t185819 = true := by
  decide +kernel
def t185818 : CertTree := (.conflictDup 0 3 7 10)
theorem t185818_ok : checkTreeNode 11 72 13 [1,5,12,2,8,0,9,11,4,3] [] [] t185818 = true := by
  decide +kernel
def t185817 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t185817_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,9,11,4,3] [12] [] t185817 = true := by
  decide +kernel
def t185816 : CertTree := (.conflictDup 4 6 7 10)
theorem t185816_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,9,12,4,3] [] [] t185816 = true := by
  decide +kernel
def t185815 : CertTree := (.conflictDup 0 4 5 7)
theorem t185815_ok : checkTreeNode 11 72 13 [1,5,12,2,8,11,9,0,4,3] [] [] t185815 = true := by
  decide +kernel
def t185814 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2)] [])
theorem t185814_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,9,0,4,3] [12] [] t185814 = true := by
  decide +kernel
def t185813 : CertTree := (.conflictDup 0 4 7 10)
theorem t185813_ok : checkTreeNode 11 72 13 [1,5,11,2,8,0,9,12,4,3] [] [] t185813 = true := by
  decide +kernel
def t185812 : CertTree := (.conflictDup 2 5 5 7)
theorem t185812_ok : checkTreeNode 11 72 13 [1,5,11,2,8,12,9,0,4,3] [] [] t185812 = true := by
  decide +kernel
def t185811 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t185811_ok : checkTreeNode 11 72 13 [1,5,11,2,8,0,9,0,4,3] [12] [] t185811 = true := by
  decide +kernel
def t185810 : CertTree := (.branch false t208683 [(2,t208684)])
theorem t185810_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,12,11,4,3] [] [] t185810 = true := by
  dsimp only [t185810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208683_ok,t208684_ok]
  decide +kernel
def t185809 : CertTree := (.conflictDup 0 3 7 10)
theorem t185809_ok : checkTreeNode 11 72 13 [1,5,12,2,8,9,0,11,4,3] [] [] t185809 = true := by
  decide +kernel
def t185808 : CertTree := (.dual 6 [(1,p 0x2239cc24418820c2)] [])
theorem t185808_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,0,11,4,3] [12] [] t185808 = true := by
  decide +kernel
def t185807 : CertTree := (.conflictDup 3 6 7 10)
theorem t185807_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,11,12,4,3] [] [] t185807 = true := by
  decide +kernel
def t185806 : CertTree := (.conflictDup 0 4 5 7)
theorem t185806_ok : checkTreeNode 11 72 13 [1,5,12,2,8,9,11,0,4,3] [] [] t185806 = true := by
  decide +kernel
def t185805 : CertTree := (.branch false t208680 [(2,t208681),(7,t208682)])
theorem t185805_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,11,0,4,3] [12] [] t185805 = true := by
  dsimp only [t185805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208680_ok,t208681_ok,t208682_ok]
  decide +kernel
def t154342 : CertTree := (.branch false t185876 [(2,t185877),(4,t185878)])
theorem t154342_ok : checkTreeNode 11 72 12 [1,8,0,2,0,5,11,6,4,3] [] [] t154342 = true := by
  dsimp only [t154342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185876_ok,t185877_ok,t185878_ok]
  decide +kernel
def t154341 : CertTree := (.conflictDup 3 5 7 10)
theorem t154341_ok : checkTreeNode 11 72 12 [1,8,0,2,11,5,0,6,4,3] [] [] t154341 = true := by
  decide +kernel
def t154340 : CertTree := (.conflictDup 2 4 7 10)
theorem t154340_ok : checkTreeNode 11 72 12 [1,8,11,2,0,5,0,6,4,3] [] [] t154340 = true := by
  decide +kernel
def t154339 : CertTree := (.dual 10000 [(1154,p 0x1520e61a314824418820c2),(769,p 0x2239cc34629020c6),(769,p 0x39ce34529020c6)] [])
theorem t154339_ok : checkTreeNode 11 72 12 [1,8,0,2,0,5,0,6,4,3] [11] [] t154339 = true := by
  decide +kernel
def t154338 : CertTree := (.branch false t185873 [(2,t185874),(4,t185875)])
theorem t154338_ok : checkTreeNode 11 72 12 [1,8,0,2,0,5,6,10,4,3] [] [] t154338 = true := by
  dsimp only [t154338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185873_ok,t185874_ok,t185875_ok]
  decide +kernel
def t154337 : CertTree := (.advance 3 5 t185872)
theorem t154337_ok : checkTreeNode 11 72 12 [1,8,0,2,10,5,6,0,4,3] [] [] t154337 = true := by
  dsimp only [t154337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185872_ok]
  decide +kernel
def t154336 : CertTree := (.advance 2 4 t185871)
theorem t154336_ok : checkTreeNode 11 72 12 [1,8,10,2,0,5,6,0,4,3] [] [] t154336 = true := by
  dsimp only [t154336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185871_ok]
  decide +kernel
def t154335 : CertTree := (.branch false t185867 [(2,t185868),(6,t185869),(7,t185870)])
theorem t154335_ok : checkTreeNode 11 72 12 [1,9,0,2,6,5,0,0,4,3] [] [] t154335 = true := by
  dsimp only [t154335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185867_ok,t185868_ok,t185869_ok,t185870_ok]
  decide +kernel
def t154334 : CertTree := (.conflictDup 4 6 7 10)
theorem t154334_ok : checkTreeNode 11 72 12 [1,0,6,2,11,5,10,9,4,3] [] [] t154334 = true := by
  decide +kernel
def t154333 : CertTree := (.conflictDup 1 4 6 8)
theorem t154333_ok : checkTreeNode 11 72 12 [1,11,6,2,0,5,10,9,4,3] [] [] t154333 = true := by
  decide +kernel
def t154332 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t154332_ok : checkTreeNode 11 72 12 [1,0,6,2,0,5,10,9,4,3] [11] [] t154332 = true := by
  decide +kernel
def t154331 : CertTree := (.conflictDup 5 7 7 10)
theorem t154331_ok : checkTreeNode 11 72 12 [1,0,6,2,10,5,11,9,4,3] [] [] t154331 = true := by
  decide +kernel
def t154330 : CertTree := (.conflictDup 1 3 3 6)
theorem t154330_ok : checkTreeNode 11 72 12 [1,11,6,2,10,5,0,9,4,3] [] [] t154330 = true := by
  decide +kernel
def t154329 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t154329_ok : checkTreeNode 11 72 12 [1,0,6,2,10,5,0,9,4,3] [11] [] t154329 = true := by
  decide +kernel
def t154328 : CertTree := (.conflictDup 2 5 7 10)
theorem t154328_ok : checkTreeNode 11 72 12 [1,0,6,2,10,5,9,11,4,3] [] [] t154328 = true := by
  decide +kernel
def t154327 : CertTree := (.conflictDup 1 3 3 6)
theorem t154327_ok : checkTreeNode 11 72 12 [1,11,6,2,10,5,9,0,4,3] [] [] t154327 = true := by
  decide +kernel
def t154326 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t154326_ok : checkTreeNode 11 72 12 [1,0,6,2,10,5,9,0,4,3] [11] [] t154326 = true := by
  decide +kernel
def t154325 : CertTree := (.branch false t185864 [(4,t185865),(7,t185866)])
theorem t154325_ok : checkTreeNode 11 72 12 [1,10,6,2,0,5,9,0,4,3] [] [] t154325 = true := by
  dsimp only [t154325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185864_ok,t185865_ok,t185866_ok]
  decide +kernel
def t154324 : CertTree := (.branch false t185861 [(1,t185862),(7,t185863)])
theorem t154324_ok : checkTreeNode 11 72 12 [1,0,6,2,9,5,10,0,4,3] [] [] t154324 = true := by
  dsimp only [t154324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185861_ok,t185862_ok,t185863_ok]
  decide +kernel
def t154323 : CertTree := (.conflictDup 0 4 7 10)
theorem t154323_ok : checkTreeNode 11 72 12 [1,9,6,2,0,5,0,11,4,3] [] [] t154323 = true := by
  decide +kernel
def t154322 : CertTree := (.conflictDup 0 3 5 7)
theorem t154322_ok : checkTreeNode 11 72 12 [1,9,6,2,0,5,11,0,4,3] [] [] t154322 = true := by
  decide +kernel
def t154321 : CertTree := (.conflictDup 0 3 4 6)
theorem t154321_ok : checkTreeNode 11 72 12 [1,9,6,2,11,5,0,0,4,3] [] [] t154321 = true := by
  decide +kernel
def t154320 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t154320_ok : checkTreeNode 11 72 12 [1,9,6,2,0,5,0,0,4,3] [11] [] t154320 = true := by
  decide +kernel
def t154319 : CertTree := (.conflictDup 4 6 6 9)
theorem t154319_ok : checkTreeNode 11 72 12 [1,5,0,2,11,10,9,8,4,3] [] [] t154319 = true := by
  decide +kernel
def t154318 : CertTree := (.conflictDup 0 3 6 8)
theorem t154318_ok : checkTreeNode 11 72 12 [1,5,11,2,0,10,9,8,4,3] [] [] t154318 = true := by
  decide +kernel
def t154317 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t154317_ok : checkTreeNode 11 72 12 [1,5,0,2,0,10,9,8,4,3] [11] [] t154317 = true := by
  decide +kernel
def t154316 : CertTree := (.conflictDup 3 6 6 9)
theorem t154316_ok : checkTreeNode 11 72 12 [1,5,0,2,11,9,10,8,4,3] [] [] t154316 = true := by
  decide +kernel
def t154315 : CertTree := (.conflictDup 1 4 6 8)
theorem t154315_ok : checkTreeNode 11 72 12 [1,5,11,2,0,9,10,8,4,3] [] [] t154315 = true := by
  decide +kernel
def t154314 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t154314_ok : checkTreeNode 11 72 12 [1,5,0,2,0,9,10,8,4,3] [11] [] t154314 = true := by
  decide +kernel
def t154313 : CertTree := (.advance 7 9 t185860)
theorem t154313_ok : checkTreeNode 11 72 12 [1,5,0,2,9,0,10,8,4,3] [] [] t154313 = true := by
  dsimp only [t154313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185860_ok]
  decide +kernel
def t154312 : CertTree := (.advance 7 9 t185859)
theorem t154312_ok : checkTreeNode 11 72 12 [1,5,0,2,9,10,0,8,4,3] [] [] t154312 = true := by
  dsimp only [t154312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185859_ok]
  decide +kernel
def t154311 : CertTree := (.conflictDup 3 5 7 9)
theorem t154311_ok : checkTreeNode 11 72 12 [1,5,0,2,11,10,8,9,4,3] [] [] t154311 = true := by
  decide +kernel
def t154310 : CertTree := (.conflictDup 1 3 7 10)
theorem t154310_ok : checkTreeNode 11 72 12 [1,5,11,2,0,10,8,9,4,3] [] [] t154310 = true := by
  decide +kernel
def t154309 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t154309_ok : checkTreeNode 11 72 12 [1,5,0,2,0,10,8,9,4,3] [11] [] t154309 = true := by
  decide +kernel
def t154308 : CertTree := (.conflictDup 4 6 6 9)
theorem t154308_ok : checkTreeNode 11 72 12 [1,5,0,2,10,11,8,9,4,3] [] [] t154308 = true := by
  decide +kernel
def t154307 : CertTree := (.conflictDup 1 3 7 10)
theorem t154307_ok : checkTreeNode 11 72 12 [1,5,11,2,10,0,8,9,4,3] [] [] t154307 = true := by
  decide +kernel
def t154306 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154306_ok : checkTreeNode 11 72 12 [1,5,0,2,10,0,8,9,4,3] [11] [] t154306 = true := by
  decide +kernel
def t154305 : CertTree := (.conflictDup 4 6 6 8)
theorem t154305_ok : checkTreeNode 11 72 12 [1,5,0,2,10,9,8,11,4,3] [] [] t154305 = true := by
  decide +kernel
def t154304 : CertTree := (.conflictDup 0 3 5 7)
theorem t154304_ok : checkTreeNode 11 72 12 [1,5,11,2,10,9,8,0,4,3] [] [] t154304 = true := by
  decide +kernel
def t154303 : CertTree := (.advance 3 5 t185858)
theorem t154303_ok : checkTreeNode 11 72 12 [1,5,0,2,10,9,8,0,4,3] [11] [] t154303 = true := by
  dsimp only [t154303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185858_ok]
  decide +kernel
def t154302 : CertTree := (.branch false t185855 [(2,t185856),(4,t185857)])
theorem t154302_ok : checkTreeNode 11 72 12 [1,5,0,2,0,9,8,11,4,3] [10] [] t154302 = true := by
  dsimp only [t154302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185855_ok,t185856_ok,t185857_ok]
  decide +kernel
def t154301 : CertTree := (.branch false t185852 [(2,t185853),(7,t185854)])
theorem t154301_ok : checkTreeNode 11 72 12 [1,5,0,2,11,9,8,0,4,3] [10] [] t154301 = true := by
  dsimp only [t154301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185852_ok,t185853_ok,t185854_ok]
  decide +kernel
def t154300 : CertTree := (.conflictDup 0 3 5 7)
theorem t154300_ok : checkTreeNode 11 72 12 [1,5,11,2,0,9,8,0,4,3] [10] [] t154300 = true := by
  decide +kernel
def t154299 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t154299_ok : checkTreeNode 11 72 12 [1,5,0,2,0,9,8,0,4,3] [11,10] [] t154299 = true := by
  decide +kernel
def t154298 : CertTree := (.branch false t185849 [(2,t185850),(5,t185851)])
theorem t154298_ok : checkTreeNode 11 72 12 [1,5,0,2,9,0,8,10,4,3] [] [] t154298 = true := by
  dsimp only [t154298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185849_ok,t185850_ok,t185851_ok]
  decide +kernel
def t154297 : CertTree := (.branch false t185846 [(2,t185847),(7,t185848)])
theorem t154297_ok : checkTreeNode 11 72 12 [1,5,0,2,9,10,8,0,4,3] [] [] t154297 = true := by
  dsimp only [t154297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185846_ok,t185847_ok,t185848_ok]
  decide +kernel
def t154296 : CertTree := (.advance 2 4 t185845)
theorem t154296_ok : checkTreeNode 11 72 12 [1,5,10,2,9,0,8,0,4,3] [] [] t154296 = true := by
  dsimp only [t154296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185845_ok]
  decide +kernel
def t154295 : CertTree := (.branch false t185842 [(4,t185843),(7,t185844)])
theorem t154295_ok : checkTreeNode 11 72 12 [1,5,9,2,0,10,8,0,4,3] [] [] t154295 = true := by
  dsimp only [t154295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185842_ok,t185843_ok,t185844_ok]
  decide +kernel
def t154294 : CertTree := (.conflictDup 3 5 7 9)
theorem t154294_ok : checkTreeNode 11 72 12 [1,5,0,2,11,8,10,9,4,3] [] [] t154294 = true := by
  decide +kernel
def t154293 : CertTree := (.conflictDup 1 3 7 10)
theorem t154293_ok : checkTreeNode 11 72 12 [1,5,11,2,0,8,10,9,4,3] [] [] t154293 = true := by
  decide +kernel
def t154292 : CertTree := (.branch false t185839 [(2,t185840),(4,t185841)])
theorem t154292_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,10,9,4,3] [11] [] t154292 = true := by
  dsimp only [t154292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185839_ok,t185840_ok,t185841_ok]
  decide +kernel
def t154291 : CertTree := (.conflictDup 3 6 6 8)
theorem t154291_ok : checkTreeNode 11 72 12 [1,5,0,2,10,8,11,9,4,3] [] [] t154291 = true := by
  decide +kernel
def t154290 : CertTree := (.conflictDup 1 3 7 10)
theorem t154290_ok : checkTreeNode 11 72 12 [1,5,11,2,10,8,0,9,4,3] [] [] t154290 = true := by
  decide +kernel
def t154289 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t154289_ok : checkTreeNode 11 72 12 [1,5,0,2,10,8,0,9,4,3] [11] [] t154289 = true := by
  decide +kernel
def t154288 : CertTree := (.conflictDup 4 6 7 10)
theorem t154288_ok : checkTreeNode 11 72 12 [1,5,0,2,10,8,9,11,4,3] [] [] t154288 = true := by
  decide +kernel
def t154287 : CertTree := (.conflictDup 0 3 5 7)
theorem t154287_ok : checkTreeNode 11 72 12 [1,5,11,2,10,8,9,0,4,3] [] [] t154287 = true := by
  decide +kernel
def t154286 : CertTree := (.advance 3 5 t185838)
theorem t154286_ok : checkTreeNode 11 72 12 [1,5,0,2,10,8,9,0,4,3] [11] [] t154286 = true := by
  dsimp only [t154286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185838_ok]
  decide +kernel
def t154285 : CertTree := (.branch false t185835 [(2,t185836),(4,t185837)])
theorem t154285_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,9,11,4,3] [10] [] t154285 = true := by
  dsimp only [t154285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185835_ok,t185836_ok,t185837_ok]
  decide +kernel
def t154284 : CertTree := (.branch false t185832 [(2,t185833),(7,t185834)])
theorem t154284_ok : checkTreeNode 11 72 12 [1,5,0,2,11,8,9,0,4,3] [10] [] t154284 = true := by
  dsimp only [t154284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185832_ok,t185833_ok,t185834_ok]
  decide +kernel
def t154283 : CertTree := (.conflictDup 0 3 5 7)
theorem t154283_ok : checkTreeNode 11 72 12 [1,5,11,2,0,8,9,0,4,3] [10] [] t154283 = true := by
  decide +kernel
def t154282 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t154282_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,9,0,4,3] [11,10] [] t154282 = true := by
  decide +kernel
def t154281 : CertTree := (.branch false t185829 [(2,t185830),(7,t185831)])
theorem t154281_ok : checkTreeNode 11 72 12 [1,5,0,2,9,8,10,0,4,3] [] [] t154281 = true := by
  dsimp only [t154281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185829_ok,t185830_ok,t185831_ok]
  decide +kernel
def t154280 : CertTree := (.branch false t185826 [(4,t185827),(7,t185828)])
theorem t154280_ok : checkTreeNode 11 72 12 [1,5,9,2,0,8,10,0,4,3] [] [] t154280 = true := by
  dsimp only [t154280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185826_ok,t185827_ok,t185828_ok]
  decide +kernel
def t154279 : CertTree := (.branch false t185823 [(2,t185824),(5,t185825)])
theorem t154279_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,11,9,4,3] [] [] t154279 = true := by
  dsimp only [t154279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185823_ok,t185824_ok,t185825_ok]
  decide +kernel
def t154278 : CertTree := (.branch false t185820 [(2,t185821),(6,t185822)])
theorem t154278_ok : checkTreeNode 11 72 12 [1,5,0,2,8,11,0,9,4,3] [] [] t154278 = true := by
  dsimp only [t154278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185820_ok,t185821_ok,t185822_ok]
  decide +kernel
def t154277 : CertTree := (.conflictDup 1 3 7 10)
theorem t154277_ok : checkTreeNode 11 72 12 [1,5,11,2,8,0,0,9,4,3] [] [] t154277 = true := by
  decide +kernel
def t154276 : CertTree := (.dual 4 [(1,p 0xf18c61220c4),(3,p 0x1e318c)] [])
theorem t154276_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,0,9,4,3] [11] [] t154276 = true := by
  decide +kernel
def t154275 : CertTree := (.branch false t185817 [(2,t185818),(5,t185819)])
theorem t154275_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,9,11,4,3] [] [] t154275 = true := by
  dsimp only [t154275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185817_ok,t185818_ok,t185819_ok]
  decide +kernel
def t154274 : CertTree := (.branch false t185814 [(2,t185815),(7,t185816)])
theorem t154274_ok : checkTreeNode 11 72 12 [1,5,0,2,8,11,9,0,4,3] [] [] t154274 = true := by
  dsimp only [t154274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185814_ok,t185815_ok,t185816_ok]
  decide +kernel
def t154273 : CertTree := (.branch false t185811 [(5,t185812),(7,t185813)])
theorem t154273_ok : checkTreeNode 11 72 12 [1,5,11,2,8,0,9,0,4,3] [] [] t154273 = true := by
  dsimp only [t154273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185811_ok,t185812_ok,t185813_ok]
  decide +kernel
def t154272 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t154272_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,9,0,4,3] [11] [] t154272 = true := by
  decide +kernel
def t154271 : CertTree := (.branch false t185808 [(2,t185809),(6,t185810)])
theorem t154271_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,0,11,4,3] [] [] t154271 = true := by
  dsimp only [t154271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185808_ok,t185809_ok,t185810_ok]
  decide +kernel
def t154270 : CertTree := (.branch false t185805 [(2,t185806),(7,t185807)])
theorem t154270_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,11,0,4,3] [] [] t154270 = true := by
  dsimp only [t154270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185805_ok,t185806_ok,t185807_ok]
  decide +kernel
def t154269 : CertTree := (.conflictDup 0 3 4 6)
theorem t154269_ok : checkTreeNode 11 72 12 [1,5,11,2,8,9,0,0,4,3] [] [] t154269 = true := by
  decide +kernel
def t154268 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t154268_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,0,0,4,3] [11] [] t154268 = true := by
  decide +kernel
def t116647 : CertTree := (.branch false t154339 [(2,t154340),(4,t154341),(6,t154342)])
theorem t116647_ok : checkTreeNode 11 72 11 [1,8,0,2,0,5,0,6,4,3] [] [] t116647 = true := by
  dsimp only [t116647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154339_ok,t154340_ok,t154341_ok,t154342_ok]
  decide +kernel
def t116646 : CertTree := (.advance 5 7 t154338)
theorem t116646_ok : checkTreeNode 11 72 11 [1,8,0,2,0,5,6,10,4,3] [] [] t116646 = true := by
  dsimp only [t116646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154338_ok]
  decide +kernel
def t116645 : CertTree := (.advance 5 7 t154337)
theorem t116645_ok : checkTreeNode 11 72 11 [1,8,0,2,10,5,6,0,4,3] [] [] t116645 = true := by
  dsimp only [t116645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154337_ok]
  decide +kernel
def t116644 : CertTree := (.advance 5 7 t154336)
theorem t116644_ok : checkTreeNode 11 72 11 [1,8,10,2,0,5,6,0,4,3] [] [] t116644 = true := by
  dsimp only [t116644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154336_ok]
  decide +kernel
def t116643 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t116643_ok : checkTreeNode 11 72 11 [1,8,0,2,0,5,6,0,4,3] [10] [] t116643 = true := by
  decide +kernel
def t116642 : CertTree := (.conflictDup 5 7 7 9)
theorem t116642_ok : checkTreeNode 11 72 11 [1,0,0,2,6,5,9,10,4,3] [] [] t116642 = true := by
  decide +kernel
def t116641 : CertTree := (.dual 5003 [(278,p 0xa94838a418520a25041a3082),(1111,p 0x21080a1082)] [])
theorem t116641_ok : checkTreeNode 11 72 11 [1,0,10,2,6,5,9,0,4,3] [] [] t116641 = true := by
  decide +kernel
def t116640 : CertTree := (.conflictDup 0 2 4 6)
theorem t116640_ok : checkTreeNode 11 72 11 [1,10,0,2,6,5,9,0,4,3] [] [] t116640 = true := by
  decide +kernel
def t116639 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t116639_ok : checkTreeNode 11 72 11 [1,0,0,2,6,5,9,0,4,3] [10] [] t116639 = true := by
  decide +kernel
def t116638 : CertTree := (.advance 4 6 t154335)
theorem t116638_ok : checkTreeNode 11 72 11 [1,9,0,2,6,5,0,0,4,3] [] [] t116638 = true := by
  dsimp only [t116638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154335_ok]
  decide +kernel
def t116637 : CertTree := (.branch false t154332 [(1,t154333),(4,t154334)])
theorem t116637_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,10,9,4,3] [] [] t116637 = true := by
  dsimp only [t116637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154332_ok,t154333_ok,t154334_ok]
  decide +kernel
def t116636 : CertTree := (.branch false t154329 [(1,t154330),(6,t154331)])
theorem t116636_ok : checkTreeNode 11 72 11 [1,0,6,2,10,5,0,9,4,3] [] [] t116636 = true := by
  dsimp only [t116636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154329_ok,t154330_ok,t154331_ok]
  decide +kernel
def t116635 : CertTree := (.conflictDup 1 3 7 10)
theorem t116635_ok : checkTreeNode 11 72 11 [1,10,6,2,0,5,0,9,4,3] [] [] t116635 = true := by
  decide +kernel
def t116634 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t116634_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,0,9,4,3] [10] [] t116634 = true := by
  decide +kernel
def t116633 : CertTree := (.conflictDup 5 7 7 9)
theorem t116633_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,9,10,4,3] [] [] t116633 = true := by
  decide +kernel
def t116632 : CertTree := (.branch false t154326 [(1,t154327),(7,t154328)])
theorem t116632_ok : checkTreeNode 11 72 11 [1,0,6,2,10,5,9,0,4,3] [] [] t116632 = true := by
  dsimp only [t116632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154326_ok,t154327_ok,t154328_ok]
  decide +kernel
def t116631 : CertTree := (.advance 0 2 t154325)
theorem t116631_ok : checkTreeNode 11 72 11 [1,10,6,2,0,5,9,0,4,3] [] [] t116631 = true := by
  dsimp only [t116631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154325_ok]
  decide +kernel
def t116630 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116630_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,9,0,4,3] [10] [] t116630 = true := by
  decide +kernel
def t116629 : CertTree := (.conflictDup 2 5 7 10)
theorem t116629_ok : checkTreeNode 11 72 11 [1,0,6,2,9,5,0,10,4,3] [] [] t116629 = true := by
  decide +kernel
def t116628 : CertTree := (.advance 3 5 t154324)
theorem t116628_ok : checkTreeNode 11 72 11 [1,0,6,2,9,5,10,0,4,3] [] [] t116628 = true := by
  dsimp only [t116628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154324_ok]
  decide +kernel
def t116627 : CertTree := (.conflictDup 1 3 3 6)
theorem t116627_ok : checkTreeNode 11 72 11 [1,10,6,2,9,5,0,0,4,3] [] [] t116627 = true := by
  decide +kernel
def t116626 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t116626_ok : checkTreeNode 11 72 11 [1,0,6,2,9,5,0,0,4,3] [10] [] t116626 = true := by
  decide +kernel
def t116625 : CertTree := (.branch false t154320 [(4,t154321),(6,t154322),(7,t154323)])
theorem t116625_ok : checkTreeNode 11 72 11 [1,9,6,2,0,5,0,0,4,3] [] [] t116625 = true := by
  dsimp only [t116625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154320_ok,t154321_ok,t154322_ok,t154323_ok]
  decide +kernel
def t116624 : CertTree := (.branch false t154317 [(2,t154318),(4,t154319)])
theorem t116624_ok : checkTreeNode 11 72 11 [1,5,0,2,0,10,9,8,4,3] [] [] t116624 = true := by
  dsimp only [t116624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154317_ok,t154318_ok,t154319_ok]
  decide +kernel
def t116623 : CertTree := (.conflictDup 3 5 7 9)
theorem t116623_ok : checkTreeNode 11 72 11 [1,5,0,2,10,0,9,8,4,3] [] [] t116623 = true := by
  decide +kernel
def t116622 : CertTree := (.conflictDup 1 3 7 10)
theorem t116622_ok : checkTreeNode 11 72 11 [1,5,10,2,0,0,9,8,4,3] [] [] t116622 = true := by
  decide +kernel
def t116621 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t116621_ok : checkTreeNode 11 72 11 [1,5,0,2,0,0,9,8,4,3] [10] [] t116621 = true := by
  decide +kernel
def t116620 : CertTree := (.branch false t154314 [(2,t154315),(4,t154316)])
theorem t116620_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,10,8,4,3] [] [] t116620 = true := by
  dsimp only [t116620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154314_ok,t154315_ok,t154316_ok]
  decide +kernel
def t116619 : CertTree := (.conflictDup 3 5 7 9)
theorem t116619_ok : checkTreeNode 11 72 11 [1,5,0,2,10,9,0,8,4,3] [] [] t116619 = true := by
  decide +kernel
def t116618 : CertTree := (.conflictDup 1 3 7 10)
theorem t116618_ok : checkTreeNode 11 72 11 [1,5,10,2,0,9,0,8,4,3] [] [] t116618 = true := by
  decide +kernel
def t116617 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t116617_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,0,8,4,3] [10] [] t116617 = true := by
  decide +kernel
def t116616 : CertTree := (.advance 3 5 t154313)
theorem t116616_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,10,8,4,3] [] [] t116616 = true := by
  dsimp only [t116616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154313_ok]
  decide +kernel
def t116615 : CertTree := (.advance 3 5 t154312)
theorem t116615_ok : checkTreeNode 11 72 11 [1,5,0,2,9,10,0,8,4,3] [] [] t116615 = true := by
  dsimp only [t116615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154312_ok]
  decide +kernel
def t116614 : CertTree := (.conflictDup 1 3 7 10)
theorem t116614_ok : checkTreeNode 11 72 11 [1,5,10,2,9,0,0,8,4,3] [] [] t116614 = true := by
  decide +kernel
def t116613 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t116613_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,0,8,4,3] [10] [] t116613 = true := by
  decide +kernel
def t116612 : CertTree := (.branch false t154309 [(2,t154310),(4,t154311)])
theorem t116612_ok : checkTreeNode 11 72 11 [1,5,0,2,0,10,8,9,4,3] [] [] t116612 = true := by
  dsimp only [t116612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154309_ok,t154310_ok,t154311_ok]
  decide +kernel
def t116611 : CertTree := (.branch false t154306 [(2,t154307),(5,t154308)])
theorem t116611_ok : checkTreeNode 11 72 11 [1,5,0,2,10,0,8,9,4,3] [] [] t116611 = true := by
  dsimp only [t116611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154306_ok,t154307_ok,t154308_ok]
  decide +kernel
def t116610 : CertTree := (.conflictDup 0 3 7 10)
theorem t116610_ok : checkTreeNode 11 72 11 [1,5,10,2,0,0,8,9,4,3] [] [] t116610 = true := by
  decide +kernel
def t116609 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t116609_ok : checkTreeNode 11 72 11 [1,5,0,2,0,0,8,9,4,3] [10] [] t116609 = true := by
  decide +kernel
def t116608 : CertTree := (.conflictDup 5 7 7 10)
theorem t116608_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,8,10,4,3] [] [] t116608 = true := by
  decide +kernel
def t116607 : CertTree := (.branch false t154303 [(2,t154304),(7,t154305)])
theorem t116607_ok : checkTreeNode 11 72 11 [1,5,0,2,10,9,8,0,4,3] [] [] t116607 = true := by
  dsimp only [t116607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154303_ok,t154304_ok,t154305_ok]
  decide +kernel
def t116606 : CertTree := (.conflictDup 1 4 5 7)
theorem t116606_ok : checkTreeNode 11 72 11 [1,5,10,2,0,9,8,0,4,3] [] [] t116606 = true := by
  decide +kernel
def t116605 : CertTree := (.branch false t154299 [(2,t154300),(4,t154301),(7,t154302)])
theorem t116605_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,8,0,4,3] [10] [] t116605 = true := by
  dsimp only [t116605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154299_ok,t154300_ok,t154301_ok,t154302_ok]
  decide +kernel
def t116604 : CertTree := (.advance 3 5 t154298)
theorem t116604_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,8,10,4,3] [] [] t116604 = true := by
  dsimp only [t116604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154298_ok]
  decide +kernel
def t116603 : CertTree := (.advance 3 5 t154297)
theorem t116603_ok : checkTreeNode 11 72 11 [1,5,0,2,9,10,8,0,4,3] [] [] t116603 = true := by
  dsimp only [t116603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154297_ok]
  decide +kernel
def t116602 : CertTree := (.advance 3 5 t154296)
theorem t116602_ok : checkTreeNode 11 72 11 [1,5,10,2,9,0,8,0,4,3] [] [] t116602 = true := by
  dsimp only [t116602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154296_ok]
  decide +kernel
def t116601 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t116601_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,8,0,4,3] [10] [] t116601 = true := by
  decide +kernel
def t116600 : CertTree := (.conflictDup 0 4 7 10)
theorem t116600_ok : checkTreeNode 11 72 11 [1,5,9,2,0,0,8,10,4,3] [] [] t116600 = true := by
  decide +kernel
def t116599 : CertTree := (.advance 2 4 t154295)
theorem t116599_ok : checkTreeNode 11 72 11 [1,5,9,2,0,10,8,0,4,3] [] [] t116599 = true := by
  dsimp only [t116599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154295_ok]
  decide +kernel
def t116598 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t116598_ok : checkTreeNode 11 72 11 [1,5,9,2,10,0,8,0,4,3] [] [] t116598 = true := by
  decide +kernel
def t116597 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t116597_ok : checkTreeNode 11 72 11 [1,5,9,2,0,0,8,0,4,3] [10] [] t116597 = true := by
  decide +kernel
def t116596 : CertTree := (.branch false t154292 [(2,t154293),(4,t154294)])
theorem t116596_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,10,9,4,3] [] [] t116596 = true := by
  dsimp only [t116596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154292_ok,t154293_ok,t154294_ok]
  decide +kernel
def t116595 : CertTree := (.branch false t154289 [(2,t154290),(6,t154291)])
theorem t116595_ok : checkTreeNode 11 72 11 [1,5,0,2,10,8,0,9,4,3] [] [] t116595 = true := by
  dsimp only [t116595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154289_ok,t154290_ok,t154291_ok]
  decide +kernel
def t116594 : CertTree := (.conflictDup 0 3 7 10)
theorem t116594_ok : checkTreeNode 11 72 11 [1,5,10,2,0,8,0,9,4,3] [] [] t116594 = true := by
  decide +kernel
def t116593 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t116593_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,0,9,4,3] [10] [] t116593 = true := by
  decide +kernel
def t116592 : CertTree := (.conflictDup 5 7 7 10)
theorem t116592_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,9,10,4,3] [] [] t116592 = true := by
  decide +kernel
def t116591 : CertTree := (.branch false t154286 [(2,t154287),(7,t154288)])
theorem t116591_ok : checkTreeNode 11 72 11 [1,5,0,2,10,8,9,0,4,3] [] [] t116591 = true := by
  dsimp only [t116591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154286_ok,t154287_ok,t154288_ok]
  decide +kernel
def t116590 : CertTree := (.conflictDup 1 4 5 7)
theorem t116590_ok : checkTreeNode 11 72 11 [1,5,10,2,0,8,9,0,4,3] [] [] t116590 = true := by
  decide +kernel
def t116589 : CertTree := (.branch false t154282 [(2,t154283),(4,t154284),(7,t154285)])
theorem t116589_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,9,0,4,3] [10] [] t116589 = true := by
  dsimp only [t116589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154282_ok,t154283_ok,t154284_ok,t154285_ok]
  decide +kernel
def t116588 : CertTree := (.conflictDup 4 6 7 10)
theorem t116588_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,0,10,4,3] [] [] t116588 = true := by
  decide +kernel
def t116587 : CertTree := (.advance 3 5 t154281)
theorem t116587_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,10,0,4,3] [] [] t116587 = true := by
  dsimp only [t116587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154281_ok]
  decide +kernel
def t116586 : CertTree := (.conflictDup 1 4 4 6)
theorem t116586_ok : checkTreeNode 11 72 11 [1,5,10,2,9,8,0,0,4,3] [] [] t116586 = true := by
  decide +kernel
def t116585 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t116585_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,0,0,4,3] [10] [] t116585 = true := by
  decide +kernel
def t116584 : CertTree := (.conflictDup 0 4 7 10)
theorem t116584_ok : checkTreeNode 11 72 11 [1,5,9,2,0,8,0,10,4,3] [] [] t116584 = true := by
  decide +kernel
def t116583 : CertTree := (.advance 2 4 t154280)
theorem t116583_ok : checkTreeNode 11 72 11 [1,5,9,2,0,8,10,0,4,3] [] [] t116583 = true := by
  dsimp only [t116583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154280_ok]
  decide +kernel
def t116582 : CertTree := (.dual 10000 [(714,p 0x2aa90730739439c8),(715,p 0xaa239cc),(2142,p 0x2239ce)] [])
theorem t116582_ok : checkTreeNode 11 72 11 [1,5,9,2,10,8,0,0,4,3] [] [] t116582 = true := by
  decide +kernel
def t116581 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t116581_ok : checkTreeNode 11 72 11 [1,5,9,2,0,8,0,0,4,3] [10] [] t116581 = true := by
  decide +kernel
def t116580 : CertTree := (.branch false t154276 [(2,t154277),(5,t154278),(6,t154279)])
theorem t116580_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,0,9,4,3] [] [] t116580 = true := by
  dsimp only [t116580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154276_ok,t154277_ok,t154278_ok,t154279_ok]
  decide +kernel
def t116579 : CertTree := (.branch false t154272 [(2,t154273),(5,t154274),(7,t154275)])
theorem t116579_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,9,0,4,3] [] [] t116579 = true := by
  dsimp only [t116579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154272_ok,t154273_ok,t154274_ok,t154275_ok]
  decide +kernel
def t116578 : CertTree := (.branch false t154268 [(2,t154269),(6,t154270),(7,t154271)])
theorem t116578_ok : checkTreeNode 11 72 11 [1,5,0,2,8,9,0,0,4,3] [] [] t116578 = true := by
  dsimp only [t116578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154268_ok,t154269_ok,t154270_ok,t154271_ok]
  decide +kernel
def t78131 : CertTree := (.advance 7 9 t116647)
theorem t78131_ok : checkTreeNode 11 72 10 [1,8,0,2,0,5,0,6,4,3] [] [] t78131 = true := by
  dsimp only [t78131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116647_ok]
  decide +kernel
def t78130 : CertTree := (.conflictDup 4 6 7 9)
theorem t78130_ok : checkTreeNode 11 72 10 [1,0,0,2,8,5,6,9,4,3] [] [] t78130 = true := by
  decide +kernel
def t78129 : CertTree := (.conflictDup 2 4 5 7)
theorem t78129_ok : checkTreeNode 11 72 10 [1,0,9,2,8,5,6,0,4,3] [] [] t78129 = true := by
  decide +kernel
def t78128 : CertTree := (.conflictDup 0 2 3 5)
theorem t78128_ok : checkTreeNode 11 72 10 [1,9,0,2,8,5,6,0,4,3] [] [] t78128 = true := by
  decide +kernel
def t78127 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t78127_ok : checkTreeNode 11 72 10 [1,0,0,2,8,5,6,0,4,3] [9] [] t78127 = true := by
  decide +kernel
def t78126 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t78126_ok : checkTreeNode 11 72 10 [1,0,8,2,0,5,6,9,4,3] [] [] t78126 = true := by
  decide +kernel
def t78125 : CertTree := (.conflictDup 3 5 5 7)
theorem t78125_ok : checkTreeNode 11 72 10 [1,0,8,2,9,5,6,0,4,3] [] [] t78125 = true := by
  decide +kernel
def t78124 : CertTree := (.conflictDup 0 2 2 4)
theorem t78124_ok : checkTreeNode 11 72 10 [1,9,8,2,0,5,6,0,4,3] [] [] t78124 = true := by
  decide +kernel
def t78123 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t78123_ok : checkTreeNode 11 72 10 [1,0,8,2,0,5,6,0,4,3] [9] [] t78123 = true := by
  decide +kernel
def t78122 : CertTree := (.branch false t116643 [(2,t116644),(4,t116645),(7,t116646)])
theorem t78122_ok : checkTreeNode 11 72 10 [1,8,0,2,0,5,6,0,4,3] [] [] t78122 = true := by
  dsimp only [t78122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116643_ok,t116644_ok,t116645_ok,t116646_ok]
  decide +kernel
def t78121 : CertTree := (.conflictDup 3 6 7 9)
theorem t78121_ok : checkTreeNode 11 72 10 [1,0,0,2,6,5,0,9,4,3] [] [] t78121 = true := by
  decide +kernel
def t78120 : CertTree := (.branch false t116639 [(1,t116640),(2,t116641),(7,t116642)])
theorem t78120_ok : checkTreeNode 11 72 10 [1,0,0,2,6,5,9,0,4,3] [] [] t78120 = true := by
  dsimp only [t78120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116639_ok,t116640_ok,t116641_ok,t116642_ok]
  decide +kernel
def t78119 : CertTree := (.conflictDup 2 4 4 6)
theorem t78119_ok : checkTreeNode 11 72 10 [1,0,9,2,6,5,0,0,4,3] [] [] t78119 = true := by
  decide +kernel
def t78118 : CertTree := (.advance 0 2 t116638)
theorem t78118_ok : checkTreeNode 11 72 10 [1,9,0,2,6,5,0,0,4,3] [] [] t78118 = true := by
  dsimp only [t78118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116638_ok]
  decide +kernel
def t78117 : CertTree := (.dual 8 [(1,p 0x2aa9073073945922082),(1,p 0x44739c38a1082)] [])
theorem t78117_ok : checkTreeNode 11 72 10 [1,0,0,2,6,5,0,0,4,3] [9] [] t78117 = true := by
  decide +kernel
def t78116 : CertTree := (.branch false t116634 [(1,t116635),(4,t116636),(6,t116637)])
theorem t78116_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,0,9,4,3] [] [] t78116 = true := by
  dsimp only [t78116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116634_ok,t116635_ok,t116636_ok,t116637_ok]
  decide +kernel
def t78115 : CertTree := (.branch false t116630 [(1,t116631),(4,t116632),(7,t116633)])
theorem t78115_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,9,0,4,3] [] [] t78115 = true := by
  dsimp only [t78115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116630_ok,t116631_ok,t116632_ok,t116633_ok]
  decide +kernel
def t78114 : CertTree := (.branch false t116626 [(1,t116627),(6,t116628),(7,t116629)])
theorem t78114_ok : checkTreeNode 11 72 10 [1,0,6,2,9,5,0,0,4,3] [] [] t78114 = true := by
  dsimp only [t78114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116626_ok,t116627_ok,t116628_ok,t116629_ok]
  decide +kernel
def t78113 : CertTree := (.advance 0 2 t116625)
theorem t78113_ok : checkTreeNode 11 72 10 [1,9,6,2,0,5,0,0,4,3] [] [] t78113 = true := by
  dsimp only [t78113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116625_ok]
  decide +kernel
def t78112 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t78112_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,0,0,4,3] [9] [] t78112 = true := by
  decide +kernel
def t78111 : CertTree := (.branch false t116621 [(2,t116622),(4,t116623),(5,t116624)])
theorem t78111_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,9,8,4,3] [] [] t78111 = true := by
  dsimp only [t78111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116621_ok,t116622_ok,t116623_ok,t116624_ok]
  decide +kernel
def t78110 : CertTree := (.branch false t116617 [(2,t116618),(4,t116619),(6,t116620)])
theorem t78110_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,0,8,4,3] [] [] t78110 = true := by
  dsimp only [t78110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116617_ok,t116618_ok,t116619_ok,t116620_ok]
  decide +kernel
def t78109 : CertTree := (.branch false t116613 [(2,t116614),(5,t116615),(6,t116616)])
theorem t78109_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,0,8,4,3] [] [] t78109 = true := by
  dsimp only [t78109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116613_ok,t116614_ok,t116615_ok,t116616_ok]
  decide +kernel
def t78108 : CertTree := (.conflictDup 0 3 7 10)
theorem t78108_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,0,8,4,3] [] [] t78108 = true := by
  decide +kernel
def t78107 : CertTree := (.dual 10003 [(714,p 0x2a89e31482c418820c2),(715,p 0x2679a31482c418820c2),(2142,p 0x79a294a)] [])
theorem t78107_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,0,8,4,3] [9] [] t78107 = true := by
  decide +kernel
def t78106 : CertTree := (.branch false t116609 [(2,t116610),(4,t116611),(5,t116612)])
theorem t78106_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,8,9,4,3] [] [] t78106 = true := by
  dsimp only [t78106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116609_ok,t116610_ok,t116611_ok,t116612_ok]
  decide +kernel
def t78105 : CertTree := (.branch false t116605 [(2,t116606),(4,t116607),(7,t116608)])
theorem t78105_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,8,0,4,3] [] [] t78105 = true := by
  dsimp only [t78105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116605_ok,t116606_ok,t116607_ok,t116608_ok]
  decide +kernel
def t78104 : CertTree := (.branch false t116601 [(2,t116602),(5,t116603),(7,t116604)])
theorem t78104_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,8,0,4,3] [] [] t78104 = true := by
  dsimp only [t78104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116601_ok,t116602_ok,t116603_ok,t116604_ok]
  decide +kernel
def t78103 : CertTree := (.branch false t116597 [(4,t116598),(5,t116599),(7,t116600)])
theorem t78103_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,8,0,4,3] [] [] t78103 = true := by
  dsimp only [t78103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116597_ok,t116598_ok,t116599_ok,t116600_ok]
  decide +kernel
def t78102 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t78102_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,8,0,4,3] [9] [] t78102 = true := by
  decide +kernel
def t78101 : CertTree := (.branch false t116593 [(2,t116594),(4,t116595),(6,t116596)])
theorem t78101_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,9,4,3] [] [] t78101 = true := by
  dsimp only [t78101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116593_ok,t116594_ok,t116595_ok,t116596_ok]
  decide +kernel
def t78100 : CertTree := (.branch false t116589 [(2,t116590),(4,t116591),(7,t116592)])
theorem t78100_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,9,0,4,3] [] [] t78100 = true := by
  dsimp only [t78100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116589_ok,t116590_ok,t116591_ok,t116592_ok]
  decide +kernel
def t78099 : CertTree := (.branch false t116585 [(2,t116586),(6,t116587),(7,t116588)])
theorem t78099_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,0,0,4,3] [] [] t78099 = true := by
  dsimp only [t78099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116585_ok,t116586_ok,t116587_ok,t116588_ok]
  decide +kernel
def t78098 : CertTree := (.branch false t116581 [(4,t116582),(6,t116583),(7,t116584)])
theorem t78098_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,0,0,4,3] [] [] t78098 = true := by
  dsimp only [t78098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116581_ok,t116582_ok,t116583_ok,t116584_ok]
  decide +kernel
def t78097 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t78097_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,0,4,3] [9] [] t78097 = true := by
  decide +kernel
def t78096 : CertTree := (.advance 3 5 t116580)
theorem t78096_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,0,9,4,3] [] [] t78096 = true := by
  dsimp only [t78096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116580_ok]
  decide +kernel
def t78095 : CertTree := (.advance 3 5 t116579)
theorem t78095_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,9,0,4,3] [] [] t78095 = true := by
  dsimp only [t78095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116579_ok]
  decide +kernel
def t78094 : CertTree := (.advance 3 5 t116578)
theorem t78094_ok : checkTreeNode 11 72 10 [1,5,0,2,8,9,0,0,4,3] [] [] t78094 = true := by
  dsimp only [t78094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116578_ok]
  decide +kernel
def t78093 : CertTree := (.dual 10000 [(1111,p 0x5533c63143188),(2222,p 0x99e318c),(3334,p 0x1e318c)] [])
theorem t78093_ok : checkTreeNode 11 72 10 [1,5,9,2,8,0,0,0,4,3] [] [] t78093 = true := by
  decide +kernel
def t78092 : CertTree := (.dual 10000 [(1111,p 0x5533c631431882c418820c2),(2222,p 0x133c631818c6),(3334,p 0x1e318c)] [])
theorem t78092_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,0,0,4,3] [9] [] t78092 = true := by
  decide +kernel
def t44787 : CertTree := (.conflictDup 5 7 7 10)
theorem t44787_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,8,6,4,3] [] [] t44787 = true := by
  decide +kernel
def t44786 : CertTree := (.conflictDup 4 6 7 10)
theorem t44786_ok : checkTreeNode 11 72 9 [1,0,0,2,8,5,0,6,4,3] [] [] t44786 = true := by
  decide +kernel
def t44785 : CertTree := (.conflictDup 2 4 7 9)
theorem t44785_ok : checkTreeNode 11 72 9 [1,0,8,2,0,5,0,6,4,3] [] [] t44785 = true := by
  decide +kernel
def t44784 : CertTree := (.advance 0 2 t78131)
theorem t44784_ok : checkTreeNode 11 72 9 [1,8,0,2,0,5,0,6,4,3] [] [] t44784 = true := by
  dsimp only [t44784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78131_ok]
  decide +kernel
def t44783 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t44783_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,0,6,4,3] [8] [] t44783 = true := by
  decide +kernel
def t44782 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t44782_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,6,8,4,3] [] [] t44782 = true := by
  decide +kernel
def t44781 : CertTree := (.branch false t78127 [(1,t78128),(2,t78129),(7,t78130)])
theorem t44781_ok : checkTreeNode 11 72 9 [1,0,0,2,8,5,6,0,4,3] [] [] t44781 = true := by
  dsimp only [t44781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78127_ok,t78128_ok,t78129_ok,t78130_ok]
  decide +kernel
def t44780 : CertTree := (.branch false t78123 [(1,t78124),(4,t78125),(7,t78126)])
theorem t44780_ok : checkTreeNode 11 72 9 [1,0,8,2,0,5,6,0,4,3] [] [] t44780 = true := by
  dsimp only [t44780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78123_ok,t78124_ok,t78125_ok,t78126_ok]
  decide +kernel
def t44779 : CertTree := (.advance 0 2 t78122)
theorem t44779_ok : checkTreeNode 11 72 9 [1,8,0,2,0,5,6,0,4,3] [] [] t44779 = true := by
  dsimp only [t44779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78122_ok]
  decide +kernel
def t44778 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t44778_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,6,0,4,3] [8] [] t44778 = true := by
  decide +kernel
def t44777 : CertTree := (.branch false t78117 [(1,t78118),(2,t78119),(6,t78120),(7,t78121)])
theorem t44777_ok : checkTreeNode 11 72 9 [1,0,0,2,6,5,0,0,4,3] [] [] t44777 = true := by
  dsimp only [t44777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78117_ok,t78118_ok,t78119_ok,t78120_ok,t78121_ok]
  decide +kernel
def t44776 : CertTree := (.branch false t78112 [(1,t78113),(4,t78114),(6,t78115),(7,t78116)])
theorem t44776_ok : checkTreeNode 11 72 9 [1,0,6,2,0,5,0,0,4,3] [] [] t44776 = true := by
  dsimp only [t44776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78112_ok,t78113_ok,t78114_ok,t78115_ok,t78116_ok]
  decide +kernel
def t44775 : CertTree := (.branch false t78107 [(2,t78108),(4,t78109),(5,t78110),(6,t78111)])
theorem t44775_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,8,4,3] [] [] t44775 = true := by
  dsimp only [t44775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78107_ok,t78108_ok,t78109_ok,t78110_ok,t78111_ok]
  decide +kernel
def t44774 : CertTree := (.branch false t78102 [(2,t78103),(4,t78104),(5,t78105),(7,t78106)])
theorem t44774_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,8,0,4,3] [] [] t44774 = true := by
  dsimp only [t44774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78102_ok,t78103_ok,t78104_ok,t78105_ok,t78106_ok]
  decide +kernel
def t44773 : CertTree := (.branch false t78097 [(2,t78098),(4,t78099),(6,t78100),(7,t78101)])
theorem t44773_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,0,0,4,3] [] [] t44773 = true := by
  dsimp only [t44773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78097_ok,t78098_ok,t78099_ok,t78100_ok,t78101_ok]
  decide +kernel
def t44772 : CertTree := (.branch false t78092 [(2,t78093),(5,t78094),(6,t78095),(7,t78096)])
theorem t44772_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,0,0,4,3] [] [] t44772 = true := by
  dsimp only [t44772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78092_ok,t78093_ok,t78094_ok,t78095_ok,t78096_ok]
  decide +kernel
def t44771 : CertTree := (.dual 3 [(1,p 0xa9e79a2948)] [])
theorem t44771_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,0,0,4,3] [] [] t44771 = true := by
  decide +kernel
def t44770 : CertTree := (.dual 8 [(1,p 0xaaa89e31482c418820c2),(1,p 0x113cd2c529018c6)] [])
theorem t44770_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,0,4,3] [8] [] t44770 = true := by
  decide +kernel
def t21994 : CertTree := (.branch false t44783 [(1,t44784),(2,t44785),(4,t44786),(6,t44787)])
theorem t21994_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,0,6,4,3] [] [] t21994 = true := by
  dsimp only [t21994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44783_ok,t44784_ok,t44785_ok,t44786_ok,t44787_ok]
  decide +kernel
def t21993 : CertTree := (.branch false t44778 [(1,t44779),(2,t44780),(4,t44781),(7,t44782)])
theorem t21993_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,6,0,4,3] [] [] t21993 = true := by
  dsimp only [t21993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44778_ok,t44779_ok,t44780_ok,t44781_ok,t44782_ok]
  decide +kernel
def t21992 : CertTree := (.advance 3 5 t44777)
theorem t21992_ok : checkTreeNode 11 72 8 [1,0,0,2,6,5,0,0,4,3] [] [] t21992 = true := by
  dsimp only [t21992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44777_ok]
  decide +kernel
def t21991 : CertTree := (.advance 2 4 t44776)
theorem t21991_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,0,0,4,3] [] [] t21991 = true := by
  dsimp only [t21991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44776_ok]
  decide +kernel
def t21990 : CertTree := (.branch false t44770 [(2,t44771),(4,t44772),(5,t44773),(6,t44774),(7,t44775)])
theorem t21990_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,0,0,4,3] [] [] t21990 = true := by
  dsimp only [t21990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44770_ok,t44771_ok,t44772_ok,t44773_ok,t44774_ok,t44775_ok]
  decide +kernel
def t8345 : CertTree := (.advance 8 10 t21994)
theorem t8345_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,6,4,3] [] [] t8345 = true := by
  dsimp only [t8345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21994_ok]
  decide +kernel
def t8344 : CertTree := (.advance 8 10 t21993)
theorem t8344_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,6,0,4,3] [] [] t8344 = true := by
  dsimp only [t8344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21993_ok]
  decide +kernel
def t8343 : CertTree := (.advance 8 10 t21992)
theorem t8343_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,0,0,4,3] [] [] t8343 = true := by
  dsimp only [t8343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21992_ok]
  decide +kernel
def t8342 : CertTree := (.advance 8 10 t21991)
theorem t8342_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,0,0,4,3] [] [] t8342 = true := by
  dsimp only [t8342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21991_ok]
  decide +kernel
def t8341 : CertTree := (.conflictDup 0 2 8 10)
theorem t8341_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,0,0,4,3] [] [] t8341 = true := by
  decide +kernel
def t8340 : CertTree := (.dual 10001 [(159,p 0xaaa49cc3c72906962882),(1111,p 0xaaa41cc3c62905922082),(317,p 0x2a39ce34629048a1082),(476,p 0x39ce14a50a1082)] [])
theorem t8340_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,0,4,3] [6] [] t8340 = true := by
  decide +kernel
def t8339 : CertTree := (.advance 8 10 t21990)
theorem t8339_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,0,0,4,3] [] [] t8339 = true := by
  dsimp only [t8339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21990_ok]
  decide +kernel
def t2466 : CertTree := (.branch false t8340 [(1,t8341),(2,t8342),(4,t8343),(6,t8344),(7,t8345)])
theorem t2466_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,0,0,4,3] [] [] t2466 = true := by
  dsimp only [t2466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8340_ok,t8341_ok,t8342_ok,t8343_ok,t8344_ok,t8345_ok]
  decide +kernel
def t2465 : CertTree := (.conflictDup 3 5 8 10)
theorem t2465_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,0,0,4,3] [] [] t2465 = true := by
  decide +kernel
def t2464 : CertTree := (.conflictDup 2 4 8 10)
theorem t2464_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,0,0,4,3] [] [] t2464 = true := by
  decide +kernel
def t2463 : CertTree := (.advance 0 2 t8339)
theorem t2463_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,0,0,4,3] [] [] t2463 = true := by
  dsimp only [t2463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8339_ok]
  decide +kernel
end Pure11L72
