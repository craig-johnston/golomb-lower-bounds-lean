import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229331 : CertTree := (.conflictDup 1 3 6 10)
theorem t229331_ok : checkTreeNode 11 72 17 [1,6,16,4,11,10,8,9,3,2] [13] [] t229331 = true := by
  decide +kernel
def t229330 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229330_ok : checkTreeNode 11 72 17 [1,6,0,4,11,10,8,9,3,2] [16,13] [] t229330 = true := by
  decide +kernel
def t227340 : CertTree := (.branch false t229330 [(2,t229331)])
theorem t227340_ok : checkTreeNode 11 72 16 [1,6,0,4,11,10,8,9,3,2] [13] [] t227340 = true := by
  dsimp only [t227340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229330_ok,t229331_ok]
  decide +kernel
def t227339 : CertTree := (.conflictDup 0 3 6 9)
theorem t227339_ok : checkTreeNode 11 72 16 [1,6,15,4,9,12,8,11,3,2] [10] [] t227339 = true := by
  decide +kernel
def t227338 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227338_ok : checkTreeNode 11 72 16 [1,6,0,4,9,12,8,11,3,2] [15,10] [] t227338 = true := by
  decide +kernel
def t227337 : CertTree := (.conflictDup 0 3 6 9)
theorem t227337_ok : checkTreeNode 11 72 16 [1,6,15,4,13,8,10,9,3,2] [11] [] t227337 = true := by
  decide +kernel
def t227336 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227336_ok : checkTreeNode 11 72 16 [1,6,0,4,13,8,10,9,3,2] [15,11] [] t227336 = true := by
  decide +kernel
def t227335 : CertTree := (.conflictDup 2 5 6 10)
theorem t227335_ok : checkTreeNode 11 72 16 [1,6,15,4,9,8,12,11,3,2] [10] [] t227335 = true := by
  decide +kernel
def t227334 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227334_ok : checkTreeNode 11 72 16 [1,6,0,4,9,8,12,11,3,2] [15,10] [] t227334 = true := by
  decide +kernel
def t227333 : CertTree := (.conflictDup 1 4 6 10)
theorem t227333_ok : checkTreeNode 11 72 16 [1,6,15,4,8,10,9,11,3,2] [13] [] t227333 = true := by
  decide +kernel
def t227332 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227332_ok : checkTreeNode 11 72 16 [1,6,0,4,8,10,9,11,3,2] [15,13] [] t227332 = true := by
  decide +kernel
def t223663 : CertTree := (.advance 3 5 t227340)
theorem t223663_ok : checkTreeNode 11 72 15 [1,6,0,4,11,10,8,9,3,2] [13] [] t223663 = true := by
  dsimp only [t223663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227340_ok]
  decide +kernel
def t223662 : CertTree := (.branch false t227338 [(2,t227339)])
theorem t223662_ok : checkTreeNode 11 72 15 [1,6,0,4,9,12,8,11,3,2] [10] [] t223662 = true := by
  dsimp only [t223662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227338_ok,t227339_ok]
  decide +kernel
def t223661 : CertTree := (.branch false t227336 [(2,t227337)])
theorem t223661_ok : checkTreeNode 11 72 15 [1,6,0,4,13,8,10,9,3,2] [11] [] t223661 = true := by
  dsimp only [t223661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227336_ok,t227337_ok]
  decide +kernel
def t223660 : CertTree := (.branch false t227334 [(2,t227335)])
theorem t223660_ok : checkTreeNode 11 72 15 [1,6,0,4,9,8,12,11,3,2] [10] [] t223660 = true := by
  dsimp only [t223660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227334_ok,t227335_ok]
  decide +kernel
def t223659 : CertTree := (.branch false t227332 [(2,t227333)])
theorem t223659_ok : checkTreeNode 11 72 15 [1,6,0,4,8,10,9,11,3,2] [13] [] t223659 = true := by
  dsimp only [t223659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227332_ok,t227333_ok]
  decide +kernel
def t223658 : CertTree := (.conflictDup 2 4 7 10)
theorem t223658_ok : checkTreeNode 11 72 15 [1,6,14,4,8,11,9,13,3,2] [10] [] t223658 = true := by
  decide +kernel
def t223657 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223657_ok : checkTreeNode 11 72 15 [1,6,0,4,8,11,9,13,3,2] [14,10] [] t223657 = true := by
  decide +kernel
def t223656 : CertTree := (.conflictDup 2 4 7 10)
theorem t223656_ok : checkTreeNode 11 72 15 [1,6,14,4,8,9,10,13,3,2] [11] [] t223656 = true := by
  decide +kernel
def t223655 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223655_ok : checkTreeNode 11 72 15 [1,6,0,4,8,9,10,13,3,2] [14,11] [] t223655 = true := by
  decide +kernel
def t223654 : CertTree := (.conflictDup 2 4 7 10)
theorem t223654_ok : checkTreeNode 11 72 15 [1,6,14,4,8,9,11,13,3,2] [10] [] t223654 = true := by
  decide +kernel
def t223653 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223653_ok : checkTreeNode 11 72 15 [1,6,0,4,8,9,11,13,3,2] [14,10] [] t223653 = true := by
  decide +kernel
def t214830 : CertTree := (.conflictDup 0 3 6 9)
theorem t214830_ok : checkTreeNode 11 72 14 [1,6,13,4,11,10,8,9,3,2] [] [] t214830 = true := by
  decide +kernel
def t214829 : CertTree := (.advance 7 10 t223663)
theorem t214829_ok : checkTreeNode 11 72 14 [1,6,0,4,11,10,8,9,3,2] [13] [] t214829 = true := by
  dsimp only [t214829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223663_ok]
  decide +kernel
def t214828 : CertTree := (.conflictDup 1 3 7 10)
theorem t214828_ok : checkTreeNode 11 72 14 [1,6,12,4,11,9,8,13,3,2] [10] [] t214828 = true := by
  decide +kernel
def t214827 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t214827_ok : checkTreeNode 11 72 14 [1,6,12,4,11,9,8,0,3,2] [13,10] [] t214827 = true := by
  decide +kernel
def t214826 : CertTree := (.advance 7 9 t223662)
theorem t214826_ok : checkTreeNode 11 72 14 [1,6,0,4,9,12,8,11,3,2] [10] [] t214826 = true := by
  dsimp only [t214826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223662_ok]
  decide +kernel
def t214825 : CertTree := (.advance 7 10 t223661)
theorem t214825_ok : checkTreeNode 11 72 14 [1,6,0,4,13,8,10,9,3,2] [11] [] t214825 = true := by
  dsimp only [t214825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223661_ok]
  decide +kernel
def t214824 : CertTree := (.conflictDup 0 4 6 10)
theorem t214824_ok : checkTreeNode 11 72 14 [1,6,13,4,0,8,10,9,3,2] [11] [] t214824 = true := by
  decide +kernel
def t214823 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214823_ok : checkTreeNode 11 72 14 [1,6,0,4,0,8,10,9,3,2] [13,11] [] t214823 = true := by
  decide +kernel
def t214822 : CertTree := (.advance 7 9 t223660)
theorem t214822_ok : checkTreeNode 11 72 14 [1,6,0,4,9,8,12,11,3,2] [10] [] t214822 = true := by
  dsimp only [t214822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223660_ok]
  decide +kernel
def t214821 : CertTree := (.conflictDup 2 4 7 10)
theorem t214821_ok : checkTreeNode 11 72 14 [1,6,13,4,10,8,11,12,3,2] [9] [] t214821 = true := by
  decide +kernel
def t214820 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t214820_ok : checkTreeNode 11 72 14 [1,6,0,4,10,8,11,12,3,2] [13,9] [] t214820 = true := by
  decide +kernel
def t214819 : CertTree := (.conflictDup 2 5 6 10)
theorem t214819_ok : checkTreeNode 11 72 14 [1,6,13,4,8,10,9,11,3,2] [] [] t214819 = true := by
  decide +kernel
def t214818 : CertTree := (.advance 7 9 t223659)
theorem t214818_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,9,11,3,2] [13] [] t214818 = true := by
  dsimp only [t214818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223659_ok]
  decide +kernel
def t214817 : CertTree := (.conflictDup 4 6 7 10)
theorem t214817_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,9,13,3,2] [11] [] t214817 = true := by
  decide +kernel
def t214816 : CertTree := (.conflictDup 1 3 5 7)
theorem t214816_ok : checkTreeNode 11 72 14 [1,6,13,4,8,10,9,0,3,2] [11] [] t214816 = true := by
  decide +kernel
def t214815 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214815_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,9,0,3,2] [13,11] [] t214815 = true := by
  decide +kernel
def t214814 : CertTree := (.branch false t223657 [(2,t223658)])
theorem t214814_ok : checkTreeNode 11 72 14 [1,6,0,4,8,11,9,13,3,2] [10] [] t214814 = true := by
  dsimp only [t214814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223657_ok,t223658_ok]
  decide +kernel
def t214813 : CertTree := (.conflictDup 0 3 5 7)
theorem t214813_ok : checkTreeNode 11 72 14 [1,6,13,4,8,11,9,0,3,2] [10] [] t214813 = true := by
  decide +kernel
def t214812 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214812_ok : checkTreeNode 11 72 14 [1,6,0,4,8,11,9,0,3,2] [13,10] [] t214812 = true := by
  decide +kernel
def t214811 : CertTree := (.branch false t223655 [(2,t223656)])
theorem t214811_ok : checkTreeNode 11 72 14 [1,6,0,4,8,9,10,13,3,2] [11] [] t214811 = true := by
  dsimp only [t214811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223655_ok,t223656_ok]
  decide +kernel
def t214810 : CertTree := (.conflictDup 1 3 5 7)
theorem t214810_ok : checkTreeNode 11 72 14 [1,6,13,4,8,9,10,0,3,2] [11] [] t214810 = true := by
  decide +kernel
def t214809 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214809_ok : checkTreeNode 11 72 14 [1,6,0,4,8,9,10,0,3,2] [13,11] [] t214809 = true := by
  decide +kernel
def t214808 : CertTree := (.branch false t223653 [(2,t223654)])
theorem t214808_ok : checkTreeNode 11 72 14 [1,6,0,4,8,9,11,13,3,2] [10] [] t214808 = true := by
  dsimp only [t214808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223653_ok,t223654_ok]
  decide +kernel
def t214807 : CertTree := (.conflictDup 0 3 5 7)
theorem t214807_ok : checkTreeNode 11 72 14 [1,6,13,4,8,9,11,0,3,2] [10] [] t214807 = true := by
  decide +kernel
def t214806 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214806_ok : checkTreeNode 11 72 14 [1,6,0,4,8,9,11,0,3,2] [13,10] [] t214806 = true := by
  decide +kernel
def t196774 : CertTree := (.branch false t214829 [(2,t214830)])
theorem t196774_ok : checkTreeNode 11 72 13 [1,6,0,4,11,10,8,9,3,2] [] [] t196774 = true := by
  dsimp only [t196774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214829_ok,t214830_ok]
  decide +kernel
def t196773 : CertTree := (.conflictDup 4 6 6 9)
theorem t196773_ok : checkTreeNode 11 72 13 [1,6,0,4,12,9,8,10,3,2] [11] [] t196773 = true := by
  decide +kernel
def t196772 : CertTree := (.conflictDup 0 4 6 10)
theorem t196772_ok : checkTreeNode 11 72 13 [1,6,12,4,0,9,8,10,3,2] [11] [] t196772 = true := by
  decide +kernel
def t196771 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196771_ok : checkTreeNode 11 72 13 [1,6,0,4,0,9,8,10,3,2] [12,11] [] t196771 = true := by
  decide +kernel
def t196770 : CertTree := (.conflictDup 5 7 7 10)
theorem t196770_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,8,12,3,2] [11] [] t196770 = true := by
  decide +kernel
def t196769 : CertTree := (.conflictDup 0 3 4 6)
theorem t196769_ok : checkTreeNode 11 72 13 [1,6,12,4,10,9,8,0,3,2] [11] [] t196769 = true := by
  decide +kernel
def t196768 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196768_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,8,0,3,2] [12,11] [] t196768 = true := by
  decide +kernel
def t196767 : CertTree := (.conflictDup 3 5 7 10)
theorem t196767_ok : checkTreeNode 11 72 13 [1,6,0,4,12,9,8,11,3,2] [10] [] t196767 = true := by
  decide +kernel
def t196766 : CertTree := (.conflictDup 2 4 7 10)
theorem t196766_ok : checkTreeNode 11 72 13 [1,6,12,4,0,9,8,11,3,2] [10] [] t196766 = true := by
  decide +kernel
def t196765 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196765_ok : checkTreeNode 11 72 13 [1,6,0,4,0,9,8,11,3,2] [12,10] [] t196765 = true := by
  decide +kernel
def t196764 : CertTree := (.conflictDup 5 7 7 10)
theorem t196764_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,8,12,3,2] [10] [] t196764 = true := by
  decide +kernel
def t196763 : CertTree := (.branch false t214827 [(7,t214828)])
theorem t196763_ok : checkTreeNode 11 72 13 [1,6,12,4,11,9,8,0,3,2] [10] [] t196763 = true := by
  dsimp only [t196763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214827_ok,t214828_ok]
  decide +kernel
def t196762 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196762_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,8,0,3,2] [12,10] [] t196762 = true := by
  decide +kernel
def t196761 : CertTree := (.conflictDup 3 6 6 9)
theorem t196761_ok : checkTreeNode 11 72 13 [1,6,0,4,9,10,8,12,3,2] [11] [] t196761 = true := by
  decide +kernel
def t196760 : CertTree := (.conflictDup 1 3 5 7)
theorem t196760_ok : checkTreeNode 11 72 13 [1,6,12,4,9,10,8,0,3,2] [11] [] t196760 = true := by
  decide +kernel
def t196759 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196759_ok : checkTreeNode 11 72 13 [1,6,0,4,9,10,8,0,3,2] [12,11] [] t196759 = true := by
  decide +kernel
def t196758 : CertTree := (.advance 3 5 t214826)
theorem t196758_ok : checkTreeNode 11 72 13 [1,6,0,4,9,12,8,11,3,2] [10] [] t196758 = true := by
  dsimp only [t196758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214826_ok]
  decide +kernel
def t196757 : CertTree := (.conflictDup 2 4 7 10)
theorem t196757_ok : checkTreeNode 11 72 13 [1,6,12,4,9,0,8,11,3,2] [10] [] t196757 = true := by
  decide +kernel
def t196756 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196756_ok : checkTreeNode 11 72 13 [1,6,0,4,9,0,8,11,3,2] [12,10] [] t196756 = true := by
  decide +kernel
def t196755 : CertTree := (.conflictDup 4 6 6 8)
theorem t196755_ok : checkTreeNode 11 72 13 [1,6,0,4,9,11,8,12,3,2] [10] [] t196755 = true := by
  decide +kernel
def t196754 : CertTree := (.conflictDup 0 3 5 7)
theorem t196754_ok : checkTreeNode 11 72 13 [1,6,12,4,9,11,8,0,3,2] [10] [] t196754 = true := by
  decide +kernel
def t196753 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196753_ok : checkTreeNode 11 72 13 [1,6,0,4,9,11,8,0,3,2] [12,10] [] t196753 = true := by
  decide +kernel
def t196752 : CertTree := (.conflictDup 3 5 7 9)
theorem t196752_ok : checkTreeNode 11 72 13 [1,6,0,4,11,10,8,12,3,2] [9] [] t196752 = true := by
  decide +kernel
def t196751 : CertTree := (.conflictDup 1 3 5 7)
theorem t196751_ok : checkTreeNode 11 72 13 [1,6,12,4,11,10,8,0,3,2] [9] [] t196751 = true := by
  decide +kernel
def t196750 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196750_ok : checkTreeNode 11 72 13 [1,6,0,4,11,10,8,0,3,2] [12,9] [] t196750 = true := by
  decide +kernel
def t196749 : CertTree := (.conflictDup 3 6 6 10)
theorem t196749_ok : checkTreeNode 11 72 13 [1,6,0,4,10,11,8,12,3,2] [9] [] t196749 = true := by
  decide +kernel
def t196748 : CertTree := (.conflictDup 0 3 5 7)
theorem t196748_ok : checkTreeNode 11 72 13 [1,6,12,4,10,11,8,0,3,2] [9] [] t196748 = true := by
  decide +kernel
def t196747 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196747_ok : checkTreeNode 11 72 13 [1,6,0,4,10,11,8,0,3,2] [12,9] [] t196747 = true := by
  decide +kernel
def t196746 : CertTree := (.branch false t214823 [(2,t214824),(4,t214825)])
theorem t196746_ok : checkTreeNode 11 72 13 [1,6,0,4,0,8,10,9,3,2] [11] [] t196746 = true := by
  dsimp only [t196746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214823_ok,t214824_ok,t214825_ok]
  decide +kernel
def t196745 : CertTree := (.conflictDup 3 6 6 10)
theorem t196745_ok : checkTreeNode 11 72 13 [1,6,0,4,12,8,9,10,3,2] [11] [] t196745 = true := by
  decide +kernel
def t196744 : CertTree := (.conflictDup 1 4 6 9)
theorem t196744_ok : checkTreeNode 11 72 13 [1,6,12,4,0,8,9,10,3,2] [11] [] t196744 = true := by
  decide +kernel
def t196743 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196743_ok : checkTreeNode 11 72 13 [1,6,0,4,0,8,9,10,3,2] [12,11] [] t196743 = true := by
  decide +kernel
def t196742 : CertTree := (.conflictDup 5 7 7 10)
theorem t196742_ok : checkTreeNode 11 72 13 [1,6,0,4,10,8,9,12,3,2] [11] [] t196742 = true := by
  decide +kernel
def t196741 : CertTree := (.conflictDup 1 3 4 6)
theorem t196741_ok : checkTreeNode 11 72 13 [1,6,12,4,10,8,9,0,3,2] [11] [] t196741 = true := by
  decide +kernel
def t196740 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196740_ok : checkTreeNode 11 72 13 [1,6,0,4,10,8,9,0,3,2] [12,11] [] t196740 = true := by
  decide +kernel
def t196739 : CertTree := (.conflictDup 3 5 7 10)
theorem t196739_ok : checkTreeNode 11 72 13 [1,6,0,4,12,8,9,11,3,2] [10] [] t196739 = true := by
  decide +kernel
def t196738 : CertTree := (.conflictDup 2 4 7 10)
theorem t196738_ok : checkTreeNode 11 72 13 [1,6,12,4,0,8,9,11,3,2] [10] [] t196738 = true := by
  decide +kernel
def t196737 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196737_ok : checkTreeNode 11 72 13 [1,6,0,4,0,8,9,11,3,2] [12,10] [] t196737 = true := by
  decide +kernel
def t196736 : CertTree := (.conflictDup 5 7 7 10)
theorem t196736_ok : checkTreeNode 11 72 13 [1,6,0,4,11,8,9,12,3,2] [10] [] t196736 = true := by
  decide +kernel
def t196735 : CertTree := (.conflictDup 0 3 4 6)
theorem t196735_ok : checkTreeNode 11 72 13 [1,6,12,4,11,8,9,0,3,2] [10] [] t196735 = true := by
  decide +kernel
def t196734 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196734_ok : checkTreeNode 11 72 13 [1,6,0,4,11,8,9,0,3,2] [12,10] [] t196734 = true := by
  decide +kernel
def t196733 : CertTree := (.conflictDup 4 6 7 10)
theorem t196733_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,10,12,3,2] [11] [] t196733 = true := by
  decide +kernel
def t196732 : CertTree := (.conflictDup 1 3 5 7)
theorem t196732_ok : checkTreeNode 11 72 13 [1,6,12,4,9,8,10,0,3,2] [11] [] t196732 = true := by
  decide +kernel
def t196731 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196731_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,10,0,3,2] [12,11] [] t196731 = true := by
  decide +kernel
def t196730 : CertTree := (.advance 3 5 t214822)
theorem t196730_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,12,11,3,2] [10] [] t196730 = true := by
  dsimp only [t196730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214822_ok]
  decide +kernel
def t196729 : CertTree := (.conflictDup 2 4 7 10)
theorem t196729_ok : checkTreeNode 11 72 13 [1,6,12,4,9,8,0,11,3,2] [10] [] t196729 = true := by
  decide +kernel
def t196728 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t196728_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,0,11,3,2] [12,10] [] t196728 = true := by
  decide +kernel
def t196727 : CertTree := (.conflictDup 4 6 7 10)
theorem t196727_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,11,12,3,2] [10] [] t196727 = true := by
  decide +kernel
def t196726 : CertTree := (.conflictDup 0 3 5 7)
theorem t196726_ok : checkTreeNode 11 72 13 [1,6,12,4,9,8,11,0,3,2] [10] [] t196726 = true := by
  decide +kernel
def t196725 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196725_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,11,0,3,2] [12,10] [] t196725 = true := by
  decide +kernel
def t196724 : CertTree := (.conflictDup 3 6 6 9)
theorem t196724_ok : checkTreeNode 11 72 13 [1,6,0,4,12,8,11,10,3,2] [9] [] t196724 = true := by
  decide +kernel
def t196723 : CertTree := (.conflictDup 0 3 5 7)
theorem t196723_ok : checkTreeNode 11 72 13 [1,6,12,4,0,8,11,10,3,2] [9] [] t196723 = true := by
  decide +kernel
def t196722 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196722_ok : checkTreeNode 11 72 13 [1,6,0,4,0,8,11,10,3,2] [12,9] [] t196722 = true := by
  decide +kernel
def t196721 : CertTree := (.conflictDup 3 5 7 10)
theorem t196721_ok : checkTreeNode 11 72 13 [1,6,0,4,12,8,10,11,3,2] [9] [] t196721 = true := by
  decide +kernel
def t196720 : CertTree := (.conflictDup 2 4 7 10)
theorem t196720_ok : checkTreeNode 11 72 13 [1,6,12,4,0,8,10,11,3,2] [9] [] t196720 = true := by
  decide +kernel
def t196719 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196719_ok : checkTreeNode 11 72 13 [1,6,0,4,0,8,10,11,3,2] [12,9] [] t196719 = true := by
  decide +kernel
def t196718 : CertTree := (.conflictDup 3 5 7 9)
theorem t196718_ok : checkTreeNode 11 72 13 [1,6,0,4,11,8,10,12,3,2] [9] [] t196718 = true := by
  decide +kernel
def t196717 : CertTree := (.conflictDup 1 3 5 7)
theorem t196717_ok : checkTreeNode 11 72 13 [1,6,12,4,11,8,10,0,3,2] [9] [] t196717 = true := by
  decide +kernel
def t196716 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196716_ok : checkTreeNode 11 72 13 [1,6,0,4,11,8,10,0,3,2] [12,9] [] t196716 = true := by
  decide +kernel
def t196715 : CertTree := (.branch false t214820 [(2,t214821)])
theorem t196715_ok : checkTreeNode 11 72 13 [1,6,0,4,10,8,11,12,3,2] [9] [] t196715 = true := by
  dsimp only [t196715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214820_ok,t214821_ok]
  decide +kernel
def t196714 : CertTree := (.conflictDup 0 3 5 7)
theorem t196714_ok : checkTreeNode 11 72 13 [1,6,12,4,10,8,11,0,3,2] [9] [] t196714 = true := by
  decide +kernel
def t196713 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196713_ok : checkTreeNode 11 72 13 [1,6,0,4,10,8,11,0,3,2] [12,9] [] t196713 = true := by
  decide +kernel
def t196712 : CertTree := (.branch false t214818 [(2,t214819)])
theorem t196712_ok : checkTreeNode 11 72 13 [1,6,0,4,8,10,9,11,3,2] [] [] t196712 = true := by
  dsimp only [t196712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214818_ok,t214819_ok]
  decide +kernel
def t196711 : CertTree := (.branch false t214815 [(2,t214816),(7,t214817)])
theorem t196711_ok : checkTreeNode 11 72 13 [1,6,0,4,8,10,9,0,3,2] [11] [] t196711 = true := by
  dsimp only [t196711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214815_ok,t214816_ok,t214817_ok]
  decide +kernel
def t196710 : CertTree := (.branch false t214812 [(2,t214813),(7,t214814)])
theorem t196710_ok : checkTreeNode 11 72 13 [1,6,0,4,8,11,9,0,3,2] [10] [] t196710 = true := by
  dsimp only [t196710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214812_ok,t214813_ok,t214814_ok]
  decide +kernel
def t196709 : CertTree := (.branch false t214809 [(2,t214810),(7,t214811)])
theorem t196709_ok : checkTreeNode 11 72 13 [1,6,0,4,8,9,10,0,3,2] [11] [] t196709 = true := by
  dsimp only [t196709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214809_ok,t214810_ok,t214811_ok]
  decide +kernel
def t196708 : CertTree := (.branch false t214806 [(2,t214807),(7,t214808)])
theorem t196708_ok : checkTreeNode 11 72 13 [1,6,0,4,8,9,11,0,3,2] [10] [] t196708 = true := by
  dsimp only [t196708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214806_ok,t214807_ok,t214808_ok]
  decide +kernel
def t196707 : CertTree := (.conflictDup 3 5 7 9)
theorem t196707_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,10,12,3,2] [8] [] t196707 = true := by
  decide +kernel
def t196706 : CertTree := (.conflictDup 0 3 5 7)
theorem t196706_ok : checkTreeNode 11 72 13 [1,6,12,4,11,9,10,0,3,2] [8] [] t196706 = true := by
  decide +kernel
def t196705 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196705_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,10,0,3,2] [12,8] [] t196705 = true := by
  decide +kernel
def t196704 : CertTree := (.conflictDup 3 6 6 8)
theorem t196704_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,11,12,3,2] [8] [] t196704 = true := by
  decide +kernel
def t196703 : CertTree := (.conflictDup 0 3 4 6)
theorem t196703_ok : checkTreeNode 11 72 13 [1,6,12,4,10,9,11,0,3,2] [8] [] t196703 = true := by
  decide +kernel
def t196702 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196702_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,11,0,3,2] [12,8] [] t196702 = true := by
  decide +kernel
def t168442 : CertTree := (.advance 7 9 t196774)
theorem t168442_ok : checkTreeNode 11 72 12 [1,6,0,4,11,10,8,9,3,2] [] [] t168442 = true := by
  dsimp only [t168442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196774_ok]
  decide +kernel
def t168441 : CertTree := (.conflictDup 0 4 6 10)
theorem t168441_ok : checkTreeNode 11 72 12 [1,6,11,4,0,10,8,9,3,2] [] [] t168441 = true := by
  decide +kernel
def t168440 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t168440_ok : checkTreeNode 11 72 12 [1,6,0,4,0,10,8,9,3,2] [11] [] t168440 = true := by
  decide +kernel
def t168439 : CertTree := (.conflictDup 3 5 7 10)
theorem t168439_ok : checkTreeNode 11 72 12 [1,6,0,4,11,9,8,10,3,2] [] [] t168439 = true := by
  decide +kernel
def t168438 : CertTree := (.conflictDup 2 4 7 10)
theorem t168438_ok : checkTreeNode 11 72 12 [1,6,11,4,0,9,8,10,3,2] [] [] t168438 = true := by
  decide +kernel
def t168437 : CertTree := (.branch false t196771 [(2,t196772),(4,t196773)])
theorem t168437_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,8,10,3,2] [11] [] t168437 = true := by
  dsimp only [t168437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196771_ok,t196772_ok,t196773_ok]
  decide +kernel
def t168436 : CertTree := (.conflictDup 3 5 7 9)
theorem t168436_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,8,11,3,2] [] [] t168436 = true := by
  decide +kernel
def t168435 : CertTree := (.conflictDup 1 3 5 7)
theorem t168435_ok : checkTreeNode 11 72 12 [1,6,11,4,10,9,8,0,3,2] [] [] t168435 = true := by
  decide +kernel
def t168434 : CertTree := (.branch false t196768 [(2,t196769),(7,t196770)])
theorem t168434_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,8,0,3,2] [11] [] t168434 = true := by
  dsimp only [t168434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196768_ok,t196769_ok,t196770_ok]
  decide +kernel
def t168433 : CertTree := (.branch false t196765 [(2,t196766),(4,t196767)])
theorem t168433_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,8,11,3,2] [10] [] t168433 = true := by
  dsimp only [t168433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196765_ok,t196766_ok,t196767_ok]
  decide +kernel
def t168432 : CertTree := (.branch false t196762 [(2,t196763),(7,t196764)])
theorem t168432_ok : checkTreeNode 11 72 12 [1,6,0,4,11,9,8,0,3,2] [10] [] t168432 = true := by
  dsimp only [t168432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196762_ok,t196763_ok,t196764_ok]
  decide +kernel
def t168431 : CertTree := (.conflictDup 1 3 5 7)
theorem t168431_ok : checkTreeNode 11 72 12 [1,6,11,4,0,9,8,0,3,2] [10] [] t168431 = true := by
  decide +kernel
def t168430 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168430_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,8,0,3,2] [11,10] [] t168430 = true := by
  decide +kernel
def t168429 : CertTree := (.conflictDup 4 6 6 8)
theorem t168429_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,8,11,3,2] [] [] t168429 = true := by
  decide +kernel
def t168428 : CertTree := (.conflictDup 0 3 5 7)
theorem t168428_ok : checkTreeNode 11 72 12 [1,6,11,4,9,10,8,0,3,2] [] [] t168428 = true := by
  decide +kernel
def t168427 : CertTree := (.branch false t196759 [(2,t196760),(7,t196761)])
theorem t168427_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,8,0,3,2] [11] [] t168427 = true := by
  dsimp only [t168427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196759_ok,t196760_ok,t196761_ok]
  decide +kernel
def t168426 : CertTree := (.conflictDup 1 3 7 10)
theorem t168426_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,8,11,3,2] [] [] t168426 = true := by
  decide +kernel
def t168425 : CertTree := (.conflictDup 1 4 4 6)
theorem t168425_ok : checkTreeNode 11 72 12 [1,6,10,4,9,11,8,0,3,2] [] [] t168425 = true := by
  decide +kernel
def t168424 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t168424_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,8,0,3,2] [11] [] t168424 = true := by
  decide +kernel
def t168423 : CertTree := (.branch false t196756 [(2,t196757),(5,t196758)])
theorem t168423_ok : checkTreeNode 11 72 12 [1,6,0,4,9,0,8,11,3,2] [10] [] t168423 = true := by
  dsimp only [t168423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196756_ok,t196757_ok,t196758_ok]
  decide +kernel
def t168422 : CertTree := (.branch false t196753 [(2,t196754),(7,t196755)])
theorem t168422_ok : checkTreeNode 11 72 12 [1,6,0,4,9,11,8,0,3,2] [10] [] t168422 = true := by
  dsimp only [t168422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196753_ok,t196754_ok,t196755_ok]
  decide +kernel
def t168421 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t168421_ok : checkTreeNode 11 72 12 [1,6,11,4,9,0,8,0,3,2] [10] [] t168421 = true := by
  decide +kernel
def t168420 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168420_ok : checkTreeNode 11 72 12 [1,6,0,4,9,0,8,0,3,2] [11,10] [] t168420 = true := by
  decide +kernel
def t168419 : CertTree := (.conflictDup 0 3 7 10)
theorem t168419_ok : checkTreeNode 11 72 12 [1,6,9,4,0,10,8,11,3,2] [] [] t168419 = true := by
  decide +kernel
def t168418 : CertTree := (.conflictDup 1 3 3 5)
theorem t168418_ok : checkTreeNode 11 72 12 [1,6,9,4,11,10,8,0,3,2] [] [] t168418 = true := by
  decide +kernel
def t168417 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t168417_ok : checkTreeNode 11 72 12 [1,6,9,4,0,10,8,0,3,2] [11] [] t168417 = true := by
  decide +kernel
def t168416 : CertTree := (.conflictDup 0 3 7 10)
theorem t168416_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,8,11,3,2] [] [] t168416 = true := by
  decide +kernel
def t168415 : CertTree := (.conflictDup 1 4 5 7)
theorem t168415_ok : checkTreeNode 11 72 12 [1,6,9,4,10,11,8,0,3,2] [] [] t168415 = true := by
  decide +kernel
def t168414 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t168414_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,8,0,3,2] [11] [] t168414 = true := by
  decide +kernel
def t168413 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t168413_ok : checkTreeNode 11 72 12 [1,6,0,4,0,10,8,11,3,2] [9] [] t168413 = true := by
  decide +kernel
def t168412 : CertTree := (.branch false t196750 [(2,t196751),(7,t196752)])
theorem t168412_ok : checkTreeNode 11 72 12 [1,6,0,4,11,10,8,0,3,2] [9] [] t168412 = true := by
  dsimp only [t168412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196750_ok,t196751_ok,t196752_ok]
  decide +kernel
def t168411 : CertTree := (.conflictDup 0 3 5 7)
theorem t168411_ok : checkTreeNode 11 72 12 [1,6,11,4,0,10,8,0,3,2] [9] [] t168411 = true := by
  decide +kernel
def t168410 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168410_ok : checkTreeNode 11 72 12 [1,6,0,4,0,10,8,0,3,2] [11,9] [] t168410 = true := by
  decide +kernel
def t168409 : CertTree := (.conflictDup 3 5 7 9)
theorem t168409_ok : checkTreeNode 11 72 12 [1,6,0,4,10,0,8,11,3,2] [9] [] t168409 = true := by
  decide +kernel
def t168408 : CertTree := (.branch false t196747 [(2,t196748),(7,t196749)])
theorem t168408_ok : checkTreeNode 11 72 12 [1,6,0,4,10,11,8,0,3,2] [9] [] t168408 = true := by
  dsimp only [t168408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196747_ok,t196748_ok,t196749_ok]
  decide +kernel
def t168407 : CertTree := (.dual 4 [(1,p 0x2a420e3c63143188)] [])
theorem t168407_ok : checkTreeNode 11 72 12 [1,6,11,4,10,0,8,0,3,2] [9] [] t168407 = true := by
  decide +kernel
def t168406 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168406_ok : checkTreeNode 11 72 12 [1,6,0,4,10,0,8,0,3,2] [11,9] [] t168406 = true := by
  decide +kernel
def t168405 : CertTree := (.conflictDup 4 6 6 8)
theorem t168405_ok : checkTreeNode 11 72 12 [1,6,0,4,11,8,10,9,3,2] [] [] t168405 = true := by
  decide +kernel
def t168404 : CertTree := (.conflictDup 0 4 6 9)
theorem t168404_ok : checkTreeNode 11 72 12 [1,6,11,4,0,8,10,9,3,2] [] [] t168404 = true := by
  decide +kernel
def t168403 : CertTree := (.advance 7 9 t196746)
theorem t168403_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,10,9,3,2] [11] [] t168403 = true := by
  dsimp only [t168403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196746_ok]
  decide +kernel
def t168402 : CertTree := (.conflictDup 3 5 7 10)
theorem t168402_ok : checkTreeNode 11 72 12 [1,6,0,4,11,8,9,10,3,2] [] [] t168402 = true := by
  decide +kernel
def t168401 : CertTree := (.conflictDup 2 4 7 10)
theorem t168401_ok : checkTreeNode 11 72 12 [1,6,11,4,0,8,9,10,3,2] [] [] t168401 = true := by
  decide +kernel
def t168400 : CertTree := (.branch false t196743 [(2,t196744),(4,t196745)])
theorem t168400_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,9,10,3,2] [11] [] t168400 = true := by
  dsimp only [t168400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196743_ok,t196744_ok,t196745_ok]
  decide +kernel
def t168399 : CertTree := (.conflictDup 3 5 7 9)
theorem t168399_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,9,11,3,2] [] [] t168399 = true := by
  decide +kernel
def t168398 : CertTree := (.conflictDup 1 3 5 7)
theorem t168398_ok : checkTreeNode 11 72 12 [1,6,11,4,10,8,9,0,3,2] [] [] t168398 = true := by
  decide +kernel
def t168397 : CertTree := (.branch false t196740 [(2,t196741),(7,t196742)])
theorem t168397_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,9,0,3,2] [11] [] t168397 = true := by
  dsimp only [t168397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196740_ok,t196741_ok,t196742_ok]
  decide +kernel
def t168396 : CertTree := (.branch false t196737 [(2,t196738),(4,t196739)])
theorem t168396_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,9,11,3,2] [10] [] t168396 = true := by
  dsimp only [t168396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196737_ok,t196738_ok,t196739_ok]
  decide +kernel
def t168395 : CertTree := (.branch false t196734 [(2,t196735),(7,t196736)])
theorem t168395_ok : checkTreeNode 11 72 12 [1,6,0,4,11,8,9,0,3,2] [10] [] t168395 = true := by
  dsimp only [t168395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196734_ok,t196735_ok,t196736_ok]
  decide +kernel
def t168394 : CertTree := (.conflictDup 1 3 5 7)
theorem t168394_ok : checkTreeNode 11 72 12 [1,6,11,4,0,8,9,0,3,2] [10] [] t168394 = true := by
  decide +kernel
def t168393 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168393_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,9,0,3,2] [11,10] [] t168393 = true := by
  decide +kernel
def t168392 : CertTree := (.conflictDup 3 6 6 8)
theorem t168392_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,10,11,3,2] [] [] t168392 = true := by
  decide +kernel
def t168391 : CertTree := (.conflictDup 0 3 5 7)
theorem t168391_ok : checkTreeNode 11 72 12 [1,6,11,4,9,8,10,0,3,2] [] [] t168391 = true := by
  decide +kernel
def t168390 : CertTree := (.branch false t196731 [(2,t196732),(7,t196733)])
theorem t168390_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,10,0,3,2] [11] [] t168390 = true := by
  dsimp only [t168390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196731_ok,t196732_ok,t196733_ok]
  decide +kernel
def t168389 : CertTree := (.branch false t196728 [(2,t196729),(6,t196730)])
theorem t168389_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,0,11,3,2] [10] [] t168389 = true := by
  dsimp only [t168389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196728_ok,t196729_ok,t196730_ok]
  decide +kernel
def t168388 : CertTree := (.branch false t196725 [(2,t196726),(7,t196727)])
theorem t168388_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,11,0,3,2] [10] [] t168388 = true := by
  dsimp only [t168388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196725_ok,t196726_ok,t196727_ok]
  decide +kernel
def t168387 : CertTree := (.conflictDup 1 3 4 6)
theorem t168387_ok : checkTreeNode 11 72 12 [1,6,11,4,9,8,0,0,3,2] [10] [] t168387 = true := by
  decide +kernel
def t168386 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168386_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,0,0,3,2] [11,10] [] t168386 = true := by
  decide +kernel
def t168385 : CertTree := (.conflictDup 0 3 7 10)
theorem t168385_ok : checkTreeNode 11 72 12 [1,6,9,4,0,8,10,11,3,2] [] [] t168385 = true := by
  decide +kernel
def t168384 : CertTree := (.conflictDup 1 4 4 6)
theorem t168384_ok : checkTreeNode 11 72 12 [1,6,9,4,11,8,10,0,3,2] [] [] t168384 = true := by
  decide +kernel
def t168383 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t168383_ok : checkTreeNode 11 72 12 [1,6,9,4,0,8,10,0,3,2] [11] [] t168383 = true := by
  decide +kernel
def t168382 : CertTree := (.conflictDup 0 3 7 10)
theorem t168382_ok : checkTreeNode 11 72 12 [1,6,9,4,10,8,0,11,3,2] [] [] t168382 = true := by
  decide +kernel
def t168381 : CertTree := (.conflictDup 1 4 5 7)
theorem t168381_ok : checkTreeNode 11 72 12 [1,6,9,4,10,8,11,0,3,2] [] [] t168381 = true := by
  decide +kernel
def t168380 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t168380_ok : checkTreeNode 11 72 12 [1,6,9,4,10,8,0,0,3,2] [11] [] t168380 = true := by
  decide +kernel
def t168379 : CertTree := (.branch false t196722 [(2,t196723),(4,t196724)])
theorem t168379_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,11,10,3,2] [9] [] t168379 = true := by
  dsimp only [t168379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196722_ok,t196723_ok,t196724_ok]
  decide +kernel
def t168378 : CertTree := (.conflictDup 3 5 7 10)
theorem t168378_ok : checkTreeNode 11 72 12 [1,6,0,4,11,8,0,10,3,2] [9] [] t168378 = true := by
  decide +kernel
def t168377 : CertTree := (.conflictDup 2 4 7 10)
theorem t168377_ok : checkTreeNode 11 72 12 [1,6,11,4,0,8,0,10,3,2] [9] [] t168377 = true := by
  decide +kernel
def t168376 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t168376_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,0,10,3,2] [11,9] [] t168376 = true := by
  decide +kernel
def t168375 : CertTree := (.branch false t196719 [(2,t196720),(4,t196721)])
theorem t168375_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,10,11,3,2] [9] [] t168375 = true := by
  dsimp only [t168375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196719_ok,t196720_ok,t196721_ok]
  decide +kernel
def t168374 : CertTree := (.branch false t196716 [(2,t196717),(7,t196718)])
theorem t168374_ok : checkTreeNode 11 72 12 [1,6,0,4,11,8,10,0,3,2] [9] [] t168374 = true := by
  dsimp only [t168374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196716_ok,t196717_ok,t196718_ok]
  decide +kernel
def t168373 : CertTree := (.conflictDup 0 3 5 7)
theorem t168373_ok : checkTreeNode 11 72 12 [1,6,11,4,0,8,10,0,3,2] [9] [] t168373 = true := by
  decide +kernel
def t168372 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168372_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,10,0,3,2] [11,9] [] t168372 = true := by
  decide +kernel
def t168371 : CertTree := (.conflictDup 3 5 7 9)
theorem t168371_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,0,11,3,2] [9] [] t168371 = true := by
  decide +kernel
def t168370 : CertTree := (.branch false t196713 [(2,t196714),(7,t196715)])
theorem t168370_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,11,0,3,2] [9] [] t168370 = true := by
  dsimp only [t168370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196713_ok,t196714_ok,t196715_ok]
  decide +kernel
def t168369 : CertTree := (.conflictDup 0 3 4 6)
theorem t168369_ok : checkTreeNode 11 72 12 [1,6,11,4,10,8,0,0,3,2] [9] [] t168369 = true := by
  decide +kernel
def t168368 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168368_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,0,0,3,2] [11,9] [] t168368 = true := by
  decide +kernel
def t168367 : CertTree := (.conflictDup 4 6 6 8)
theorem t168367_ok : checkTreeNode 11 72 12 [1,6,0,4,8,11,9,10,3,2] [] [] t168367 = true := by
  decide +kernel
def t168366 : CertTree := (.conflictDup 2 4 7 10)
theorem t168366_ok : checkTreeNode 11 72 12 [1,6,11,4,8,0,9,10,3,2] [] [] t168366 = true := by
  decide +kernel
def t168365 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t168365_ok : checkTreeNode 11 72 12 [1,6,0,4,8,0,9,10,3,2] [11] [] t168365 = true := by
  decide +kernel
def t168364 : CertTree := (.advance 3 5 t196712)
theorem t168364_ok : checkTreeNode 11 72 12 [1,6,0,4,8,10,9,11,3,2] [] [] t168364 = true := by
  dsimp only [t168364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196712_ok]
  decide +kernel
def t168363 : CertTree := (.conflictDup 0 3 4 6)
theorem t168363_ok : checkTreeNode 11 72 12 [1,6,11,4,8,10,9,0,3,2] [] [] t168363 = true := by
  decide +kernel
def t168362 : CertTree := (.advance 3 5 t196711)
theorem t168362_ok : checkTreeNode 11 72 12 [1,6,0,4,8,10,9,0,3,2] [11] [] t168362 = true := by
  dsimp only [t168362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196711_ok]
  decide +kernel
def t168361 : CertTree := (.conflictDup 1 3 7 10)
theorem t168361_ok : checkTreeNode 11 72 12 [1,6,10,4,8,0,9,11,3,2] [] [] t168361 = true := by
  decide +kernel
def t168360 : CertTree := (.conflictDup 1 4 5 7)
theorem t168360_ok : checkTreeNode 11 72 12 [1,6,10,4,8,11,9,0,3,2] [] [] t168360 = true := by
  decide +kernel
def t168359 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t168359_ok : checkTreeNode 11 72 12 [1,6,10,4,8,0,9,0,3,2] [11] [] t168359 = true := by
  decide +kernel
def t168358 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t168358_ok : checkTreeNode 11 72 12 [1,6,0,4,8,0,9,11,3,2] [10] [] t168358 = true := by
  decide +kernel
def t168357 : CertTree := (.advance 3 5 t196710)
theorem t168357_ok : checkTreeNode 11 72 12 [1,6,0,4,8,11,9,0,3,2] [10] [] t168357 = true := by
  dsimp only [t168357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196710_ok]
  decide +kernel
def t168356 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t168356_ok : checkTreeNode 11 72 12 [1,6,11,4,8,0,9,0,3,2] [10] [] t168356 = true := by
  decide +kernel
def t168355 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168355_ok : checkTreeNode 11 72 12 [1,6,0,4,8,0,9,0,3,2] [11,10] [] t168355 = true := by
  decide +kernel
def t168354 : CertTree := (.conflictDup 3 6 6 8)
theorem t168354_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,11,10,3,2] [] [] t168354 = true := by
  decide +kernel
def t168353 : CertTree := (.conflictDup 2 4 7 10)
theorem t168353_ok : checkTreeNode 11 72 12 [1,6,11,4,8,9,0,10,3,2] [] [] t168353 = true := by
  decide +kernel
def t168352 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t168352_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,0,10,3,2] [11] [] t168352 = true := by
  decide +kernel
def t168351 : CertTree := (.conflictDup 3 6 6 8)
theorem t168351_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,10,11,3,2] [] [] t168351 = true := by
  decide +kernel
def t168350 : CertTree := (.conflictDup 1 3 4 6)
theorem t168350_ok : checkTreeNode 11 72 12 [1,6,11,4,8,9,10,0,3,2] [] [] t168350 = true := by
  decide +kernel
def t168349 : CertTree := (.advance 3 5 t196709)
theorem t168349_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,10,0,3,2] [11] [] t168349 = true := by
  dsimp only [t168349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196709_ok]
  decide +kernel
def t168348 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t168348_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,0,11,3,2] [10] [] t168348 = true := by
  decide +kernel
def t168347 : CertTree := (.advance 3 5 t196708)
theorem t168347_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,11,0,3,2] [10] [] t168347 = true := by
  dsimp only [t168347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196708_ok]
  decide +kernel
def t168346 : CertTree := (.conflictDup 1 3 4 6)
theorem t168346_ok : checkTreeNode 11 72 12 [1,6,11,4,8,9,0,0,3,2] [10] [] t168346 = true := by
  decide +kernel
def t168345 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168345_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,0,0,3,2] [11,10] [] t168345 = true := by
  decide +kernel
def t168344 : CertTree := (.conflictDup 0 3 7 10)
theorem t168344_ok : checkTreeNode 11 72 12 [1,6,9,4,8,0,10,11,3,2] [] [] t168344 = true := by
  decide +kernel
def t168343 : CertTree := (.conflictDup 2 5 5 7)
theorem t168343_ok : checkTreeNode 11 72 12 [1,6,9,4,8,11,10,0,3,2] [] [] t168343 = true := by
  decide +kernel
def t168342 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t168342_ok : checkTreeNode 11 72 12 [1,6,9,4,8,0,10,0,3,2] [11] [] t168342 = true := by
  decide +kernel
def t168341 : CertTree := (.conflictDup 0 3 7 10)
theorem t168341_ok : checkTreeNode 11 72 12 [1,6,9,4,8,10,0,11,3,2] [] [] t168341 = true := by
  decide +kernel
def t168340 : CertTree := (.conflictDup 2 5 5 7)
theorem t168340_ok : checkTreeNode 11 72 12 [1,6,9,4,8,10,11,0,3,2] [] [] t168340 = true := by
  decide +kernel
def t168339 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t168339_ok : checkTreeNode 11 72 12 [1,6,9,4,8,10,0,0,3,2] [11] [] t168339 = true := by
  decide +kernel
def t168338 : CertTree := (.conflictDup 1 3 7 9)
theorem t168338_ok : checkTreeNode 11 72 12 [1,6,8,4,9,0,10,11,3,2] [] [] t168338 = true := by
  decide +kernel
def t168337 : CertTree := (.conflictDup 2 5 5 7)
theorem t168337_ok : checkTreeNode 11 72 12 [1,6,8,4,9,11,10,0,3,2] [] [] t168337 = true := by
  decide +kernel
def t168336 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t168336_ok : checkTreeNode 11 72 12 [1,6,8,4,9,0,10,0,3,2] [11] [] t168336 = true := by
  decide +kernel
def t168335 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t168335_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,10,11,3,2] [8] [] t168335 = true := by
  decide +kernel
def t168334 : CertTree := (.branch false t196705 [(2,t196706),(7,t196707)])
theorem t168334_ok : checkTreeNode 11 72 12 [1,6,0,4,11,9,10,0,3,2] [8] [] t168334 = true := by
  dsimp only [t168334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196705_ok,t196706_ok,t196707_ok]
  decide +kernel
def t168333 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t168333_ok : checkTreeNode 11 72 12 [1,6,11,4,0,9,10,0,3,2] [8] [] t168333 = true := by
  decide +kernel
def t168332 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168332_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,10,0,3,2] [11,8] [] t168332 = true := by
  decide +kernel
def t168331 : CertTree := (.conflictDup 3 5 7 9)
theorem t168331_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,0,11,3,2] [8] [] t168331 = true := by
  decide +kernel
def t168330 : CertTree := (.branch false t196702 [(2,t196703),(7,t196704)])
theorem t168330_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,11,0,3,2] [8] [] t168330 = true := by
  dsimp only [t168330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196702_ok,t196703_ok,t196704_ok]
  decide +kernel
def t168329 : CertTree := (.dual 9 [(1,p 0xa9e39cc),(2,p 0x2a39ce)] [])
theorem t168329_ok : checkTreeNode 11 72 12 [1,6,11,4,10,9,0,0,3,2] [8] [] t168329 = true := by
  decide +kernel
def t168328 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168328_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,0,0,3,2] [11,8] [] t168328 = true := by
  decide +kernel
def t131919 : CertTree := (.branch false t168440 [(2,t168441),(4,t168442)])
theorem t131919_ok : checkTreeNode 11 72 11 [1,6,0,4,0,10,8,9,3,2] [] [] t131919 = true := by
  dsimp only [t131919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168440_ok,t168441_ok,t168442_ok]
  decide +kernel
def t131918 : CertTree := (.conflictDup 3 5 7 10)
theorem t131918_ok : checkTreeNode 11 72 11 [1,6,0,4,10,0,8,9,3,2] [] [] t131918 = true := by
  decide +kernel
def t131917 : CertTree := (.conflictDup 2 4 7 10)
theorem t131917_ok : checkTreeNode 11 72 11 [1,6,10,4,0,0,8,9,3,2] [] [] t131917 = true := by
  decide +kernel
def t131916 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t131916_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,8,9,3,2] [10] [] t131916 = true := by
  decide +kernel
def t131915 : CertTree := (.branch false t168437 [(2,t168438),(4,t168439)])
theorem t131915_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,8,10,3,2] [] [] t131915 = true := by
  dsimp only [t131915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168437_ok,t168438_ok,t168439_ok]
  decide +kernel
def t131914 : CertTree := (.branch false t168434 [(2,t168435),(7,t168436)])
theorem t131914_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,8,0,3,2] [] [] t131914 = true := by
  dsimp only [t131914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168434_ok,t168435_ok,t168436_ok]
  decide +kernel
def t131913 : CertTree := (.conflictDup 0 3 5 7)
theorem t131913_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,8,0,3,2] [] [] t131913 = true := by
  decide +kernel
def t131912 : CertTree := (.branch false t168430 [(2,t168431),(4,t168432),(7,t168433)])
theorem t131912_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,8,0,3,2] [10] [] t131912 = true := by
  dsimp only [t131912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168430_ok,t168431_ok,t168432_ok,t168433_ok]
  decide +kernel
def t131911 : CertTree := (.conflictDup 3 5 7 9)
theorem t131911_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,8,10,3,2] [] [] t131911 = true := by
  decide +kernel
def t131910 : CertTree := (.branch false t168427 [(2,t168428),(7,t168429)])
theorem t131910_ok : checkTreeNode 11 72 11 [1,6,0,4,9,10,8,0,3,2] [] [] t131910 = true := by
  dsimp only [t131910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168427_ok,t168428_ok,t168429_ok]
  decide +kernel
def t131909 : CertTree := (.branch false t168424 [(5,t168425),(7,t168426)])
theorem t131909_ok : checkTreeNode 11 72 11 [1,6,10,4,9,0,8,0,3,2] [] [] t131909 = true := by
  dsimp only [t131909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168424_ok,t168425_ok,t168426_ok]
  decide +kernel
def t131908 : CertTree := (.branch false t168420 [(2,t168421),(5,t168422),(7,t168423)])
theorem t131908_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,8,0,3,2] [10] [] t131908 = true := by
  dsimp only [t131908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168420_ok,t168421_ok,t168422_ok,t168423_ok]
  decide +kernel
def t131907 : CertTree := (.conflictDup 1 3 7 10)
theorem t131907_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,8,10,3,2] [] [] t131907 = true := by
  decide +kernel
def t131906 : CertTree := (.branch false t168417 [(4,t168418),(7,t168419)])
theorem t131906_ok : checkTreeNode 11 72 11 [1,6,9,4,0,10,8,0,3,2] [] [] t131906 = true := by
  dsimp only [t131906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168417_ok,t168418_ok,t168419_ok]
  decide +kernel
def t131905 : CertTree := (.branch false t168414 [(5,t168415),(7,t168416)])
theorem t131905_ok : checkTreeNode 11 72 11 [1,6,9,4,10,0,8,0,3,2] [] [] t131905 = true := by
  dsimp only [t131905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168414_ok,t168415_ok,t168416_ok]
  decide +kernel
def t131904 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t131904_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,8,0,3,2] [10] [] t131904 = true := by
  decide +kernel
def t131903 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t131903_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,8,10,3,2] [9] [] t131903 = true := by
  decide +kernel
def t131902 : CertTree := (.branch false t168410 [(2,t168411),(4,t168412),(7,t168413)])
theorem t131902_ok : checkTreeNode 11 72 11 [1,6,0,4,0,10,8,0,3,2] [9] [] t131902 = true := by
  dsimp only [t131902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168410_ok,t168411_ok,t168412_ok,t168413_ok]
  decide +kernel
def t131901 : CertTree := (.branch false t168406 [(2,t168407),(5,t168408),(7,t168409)])
theorem t131901_ok : checkTreeNode 11 72 11 [1,6,0,4,10,0,8,0,3,2] [9] [] t131901 = true := by
  dsimp only [t131901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168406_ok,t168407_ok,t168408_ok,t168409_ok]
  decide +kernel
def t131900 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t131900_ok : checkTreeNode 11 72 11 [1,6,10,4,0,0,8,0,3,2] [9] [] t131900 = true := by
  decide +kernel
def t131899 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t131899_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,8,0,3,2] [10,9] [] t131899 = true := by
  decide +kernel
def t131898 : CertTree := (.branch false t168403 [(2,t168404),(4,t168405)])
theorem t131898_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,10,9,3,2] [] [] t131898 = true := by
  dsimp only [t131898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168403_ok,t168404_ok,t168405_ok]
  decide +kernel
def t131897 : CertTree := (.conflictDup 3 5 7 10)
theorem t131897_ok : checkTreeNode 11 72 11 [1,6,0,4,10,8,0,9,3,2] [] [] t131897 = true := by
  decide +kernel
def t131896 : CertTree := (.conflictDup 2 4 7 10)
theorem t131896_ok : checkTreeNode 11 72 11 [1,6,10,4,0,8,0,9,3,2] [] [] t131896 = true := by
  decide +kernel
def t131895 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t131895_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,0,9,3,2] [10] [] t131895 = true := by
  decide +kernel
def t131894 : CertTree := (.branch false t168400 [(2,t168401),(4,t168402)])
theorem t131894_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,9,10,3,2] [] [] t131894 = true := by
  dsimp only [t131894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168400_ok,t168401_ok,t168402_ok]
  decide +kernel
def t131893 : CertTree := (.branch false t168397 [(2,t168398),(7,t168399)])
theorem t131893_ok : checkTreeNode 11 72 11 [1,6,0,4,10,8,9,0,3,2] [] [] t131893 = true := by
  dsimp only [t131893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168397_ok,t168398_ok,t168399_ok]
  decide +kernel
def t131892 : CertTree := (.conflictDup 0 3 5 7)
theorem t131892_ok : checkTreeNode 11 72 11 [1,6,10,4,0,8,9,0,3,2] [] [] t131892 = true := by
  decide +kernel
def t131891 : CertTree := (.branch false t168393 [(2,t168394),(4,t168395),(7,t168396)])
theorem t131891_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,9,0,3,2] [10] [] t131891 = true := by
  dsimp only [t131891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168393_ok,t168394_ok,t168395_ok,t168396_ok]
  decide +kernel
def t131890 : CertTree := (.conflictDup 3 5 7 9)
theorem t131890_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,0,10,3,2] [] [] t131890 = true := by
  decide +kernel
def t131889 : CertTree := (.branch false t168390 [(2,t168391),(7,t168392)])
theorem t131889_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,10,0,3,2] [] [] t131889 = true := by
  dsimp only [t131889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168390_ok,t168391_ok,t168392_ok]
  decide +kernel
def t131888 : CertTree := (.conflictDup 0 3 4 6)
theorem t131888_ok : checkTreeNode 11 72 11 [1,6,10,4,9,8,0,0,3,2] [] [] t131888 = true := by
  decide +kernel
def t131887 : CertTree := (.branch false t168386 [(2,t168387),(6,t168388),(7,t168389)])
theorem t131887_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,0,0,3,2] [10] [] t131887 = true := by
  dsimp only [t131887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168386_ok,t168387_ok,t168388_ok,t168389_ok]
  decide +kernel
def t131886 : CertTree := (.conflictDup 1 3 7 10)
theorem t131886_ok : checkTreeNode 11 72 11 [1,6,9,4,0,8,0,10,3,2] [] [] t131886 = true := by
  decide +kernel
def t131885 : CertTree := (.branch false t168383 [(4,t168384),(7,t168385)])
theorem t131885_ok : checkTreeNode 11 72 11 [1,6,9,4,0,8,10,0,3,2] [] [] t131885 = true := by
  dsimp only [t131885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168383_ok,t168384_ok,t168385_ok]
  decide +kernel
def t131884 : CertTree := (.branch false t168380 [(6,t168381),(7,t168382)])
theorem t131884_ok : checkTreeNode 11 72 11 [1,6,9,4,10,8,0,0,3,2] [] [] t131884 = true := by
  dsimp only [t131884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168380_ok,t168381_ok,t168382_ok]
  decide +kernel
def t131883 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131883_ok : checkTreeNode 11 72 11 [1,6,9,4,0,8,0,0,3,2] [10] [] t131883 = true := by
  decide +kernel
def t131882 : CertTree := (.branch false t168376 [(2,t168377),(4,t168378),(6,t168379)])
theorem t131882_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,0,10,3,2] [9] [] t131882 = true := by
  dsimp only [t131882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168376_ok,t168377_ok,t168378_ok,t168379_ok]
  decide +kernel
def t131881 : CertTree := (.branch false t168372 [(2,t168373),(4,t168374),(7,t168375)])
theorem t131881_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,10,0,3,2] [9] [] t131881 = true := by
  dsimp only [t131881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168372_ok,t168373_ok,t168374_ok,t168375_ok]
  decide +kernel
def t131880 : CertTree := (.branch false t168368 [(2,t168369),(6,t168370),(7,t168371)])
theorem t131880_ok : checkTreeNode 11 72 11 [1,6,0,4,10,8,0,0,3,2] [9] [] t131880 = true := by
  dsimp only [t131880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168368_ok,t168369_ok,t168370_ok,t168371_ok]
  decide +kernel
def t131879 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131879_ok : checkTreeNode 11 72 11 [1,6,10,4,0,8,0,0,3,2] [9] [] t131879 = true := by
  decide +kernel
def t131878 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t131878_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,0,0,3,2] [10,9] [] t131878 = true := by
  decide +kernel
def t131877 : CertTree := (.branch false t168365 [(2,t168366),(5,t168367)])
theorem t131877_ok : checkTreeNode 11 72 11 [1,6,0,4,8,0,9,10,3,2] [] [] t131877 = true := by
  dsimp only [t131877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168365_ok,t168366_ok,t168367_ok]
  decide +kernel
def t131876 : CertTree := (.branch false t168362 [(2,t168363),(7,t168364)])
theorem t131876_ok : checkTreeNode 11 72 11 [1,6,0,4,8,10,9,0,3,2] [] [] t131876 = true := by
  dsimp only [t131876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168362_ok,t168363_ok,t168364_ok]
  decide +kernel
def t131875 : CertTree := (.branch false t168359 [(5,t168360),(7,t168361)])
theorem t131875_ok : checkTreeNode 11 72 11 [1,6,10,4,8,0,9,0,3,2] [] [] t131875 = true := by
  dsimp only [t131875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168359_ok,t168360_ok,t168361_ok]
  decide +kernel
def t131874 : CertTree := (.branch false t168355 [(2,t168356),(5,t168357),(7,t168358)])
theorem t131874_ok : checkTreeNode 11 72 11 [1,6,0,4,8,0,9,0,3,2] [10] [] t131874 = true := by
  dsimp only [t131874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168355_ok,t168356_ok,t168357_ok,t168358_ok]
  decide +kernel
def t131873 : CertTree := (.branch false t168352 [(2,t168353),(6,t168354)])
theorem t131873_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,0,10,3,2] [] [] t131873 = true := by
  dsimp only [t131873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168352_ok,t168353_ok,t168354_ok]
  decide +kernel
def t131872 : CertTree := (.branch false t168349 [(2,t168350),(7,t168351)])
theorem t131872_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,10,0,3,2] [] [] t131872 = true := by
  dsimp only [t131872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168349_ok,t168350_ok,t168351_ok]
  decide +kernel
def t131871 : CertTree := (.conflictDup 0 3 4 6)
theorem t131871_ok : checkTreeNode 11 72 11 [1,6,10,4,8,9,0,0,3,2] [] [] t131871 = true := by
  decide +kernel
def t131870 : CertTree := (.branch false t168345 [(2,t168346),(6,t168347),(7,t168348)])
theorem t131870_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,0,0,3,2] [10] [] t131870 = true := by
  dsimp only [t131870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168345_ok,t168346_ok,t168347_ok,t168348_ok]
  decide +kernel
def t131869 : CertTree := (.conflictDup 1 3 7 10)
theorem t131869_ok : checkTreeNode 11 72 11 [1,6,9,4,8,0,0,10,3,2] [] [] t131869 = true := by
  decide +kernel
def t131868 : CertTree := (.branch false t168342 [(5,t168343),(7,t168344)])
theorem t131868_ok : checkTreeNode 11 72 11 [1,6,9,4,8,0,10,0,3,2] [] [] t131868 = true := by
  dsimp only [t131868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168342_ok,t168343_ok,t168344_ok]
  decide +kernel
def t131867 : CertTree := (.branch false t168339 [(6,t168340),(7,t168341)])
theorem t131867_ok : checkTreeNode 11 72 11 [1,6,9,4,8,10,0,0,3,2] [] [] t131867 = true := by
  dsimp only [t131867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168339_ok,t168340_ok,t168341_ok]
  decide +kernel
def t131866 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t131866_ok : checkTreeNode 11 72 11 [1,6,9,4,8,0,0,0,3,2] [10] [] t131866 = true := by
  decide +kernel
def t131865 : CertTree := (.conflictDup 0 3 7 10)
theorem t131865_ok : checkTreeNode 11 72 11 [1,6,8,4,0,0,9,10,3,2] [] [] t131865 = true := by
  decide +kernel
def t131864 : CertTree := (.conflictDup 0 4 5 7)
theorem t131864_ok : checkTreeNode 11 72 11 [1,6,8,4,0,10,9,0,3,2] [] [] t131864 = true := by
  decide +kernel
def t131863 : CertTree := (.conflictDup 1 3 3 5)
theorem t131863_ok : checkTreeNode 11 72 11 [1,6,8,4,10,0,9,0,3,2] [] [] t131863 = true := by
  decide +kernel
def t131862 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t131862_ok : checkTreeNode 11 72 11 [1,6,8,4,0,0,9,0,3,2] [10] [] t131862 = true := by
  decide +kernel
def t131861 : CertTree := (.conflictDup 0 3 7 10)
theorem t131861_ok : checkTreeNode 11 72 11 [1,6,8,4,0,9,0,10,3,2] [] [] t131861 = true := by
  decide +kernel
def t131860 : CertTree := (.conflictDup 0 4 5 7)
theorem t131860_ok : checkTreeNode 11 72 11 [1,6,8,4,0,9,10,0,3,2] [] [] t131860 = true := by
  decide +kernel
def t131859 : CertTree := (.conflictDup 0 4 4 6)
theorem t131859_ok : checkTreeNode 11 72 11 [1,6,8,4,10,9,0,0,3,2] [] [] t131859 = true := by
  decide +kernel
def t131858 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131858_ok : checkTreeNode 11 72 11 [1,6,8,4,0,9,0,0,3,2] [10] [] t131858 = true := by
  decide +kernel
def t131857 : CertTree := (.conflictDup 0 3 7 10)
theorem t131857_ok : checkTreeNode 11 72 11 [1,6,8,4,9,0,0,10,3,2] [] [] t131857 = true := by
  decide +kernel
def t131856 : CertTree := (.branch false t168336 [(5,t168337),(7,t168338)])
theorem t131856_ok : checkTreeNode 11 72 11 [1,6,8,4,9,0,10,0,3,2] [] [] t131856 = true := by
  dsimp only [t131856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168336_ok,t168337_ok,t168338_ok]
  decide +kernel
def t131855 : CertTree := (.conflictDup 0 4 4 6)
theorem t131855_ok : checkTreeNode 11 72 11 [1,6,8,4,9,10,0,0,3,2] [] [] t131855 = true := by
  decide +kernel
def t131854 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t131854_ok : checkTreeNode 11 72 11 [1,6,8,4,9,0,0,0,3,2] [10] [] t131854 = true := by
  decide +kernel
def t131853 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t131853_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,0,10,3,2] [8] [] t131853 = true := by
  decide +kernel
def t131852 : CertTree := (.branch false t168332 [(2,t168333),(4,t168334),(7,t168335)])
theorem t131852_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,10,0,3,2] [8] [] t131852 = true := by
  dsimp only [t131852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168332_ok,t168333_ok,t168334_ok,t168335_ok]
  decide +kernel
def t131851 : CertTree := (.branch false t168328 [(2,t168329),(6,t168330),(7,t168331)])
theorem t131851_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,0,0,3,2] [8] [] t131851 = true := by
  dsimp only [t131851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168328_ok,t168329_ok,t168330_ok,t168331_ok]
  decide +kernel
def t131850 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131850_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,0,0,3,2] [8] [] t131850 = true := by
  decide +kernel
def t131849 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t131849_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,0,0,3,2] [10,8] [] t131849 = true := by
  decide +kernel
def t92239 : CertTree := (.branch false t131916 [(2,t131917),(4,t131918),(5,t131919)])
theorem t92239_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,8,9,3,2] [] [] t92239 = true := by
  dsimp only [t92239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131916_ok,t131917_ok,t131918_ok,t131919_ok]
  decide +kernel
def t92238 : CertTree := (.branch false t131912 [(2,t131913),(4,t131914),(7,t131915)])
theorem t92238_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,8,0,3,2] [] [] t92238 = true := by
  dsimp only [t92238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131912_ok,t131913_ok,t131914_ok,t131915_ok]
  decide +kernel
def t92237 : CertTree := (.branch false t131908 [(2,t131909),(5,t131910),(7,t131911)])
theorem t92237_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,8,0,3,2] [] [] t92237 = true := by
  dsimp only [t92237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131908_ok,t131909_ok,t131910_ok,t131911_ok]
  decide +kernel
def t92236 : CertTree := (.branch false t131904 [(4,t131905),(5,t131906),(7,t131907)])
theorem t92236_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,8,0,3,2] [] [] t92236 = true := by
  dsimp only [t92236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131904_ok,t131905_ok,t131906_ok,t131907_ok]
  decide +kernel
def t92235 : CertTree := (.branch false t131899 [(2,t131900),(4,t131901),(5,t131902),(7,t131903)])
theorem t92235_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,8,0,3,2] [9] [] t92235 = true := by
  dsimp only [t92235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131899_ok,t131900_ok,t131901_ok,t131902_ok,t131903_ok]
  decide +kernel
def t92234 : CertTree := (.branch false t131895 [(2,t131896),(4,t131897),(6,t131898)])
theorem t92234_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,0,9,3,2] [] [] t92234 = true := by
  dsimp only [t92234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131895_ok,t131896_ok,t131897_ok,t131898_ok]
  decide +kernel
def t92233 : CertTree := (.branch false t131891 [(2,t131892),(4,t131893),(7,t131894)])
theorem t92233_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,9,0,3,2] [] [] t92233 = true := by
  dsimp only [t92233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131891_ok,t131892_ok,t131893_ok,t131894_ok]
  decide +kernel
def t92232 : CertTree := (.branch false t131887 [(2,t131888),(6,t131889),(7,t131890)])
theorem t92232_ok : checkTreeNode 11 72 10 [1,6,0,4,9,8,0,0,3,2] [] [] t92232 = true := by
  dsimp only [t92232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131887_ok,t131888_ok,t131889_ok,t131890_ok]
  decide +kernel
def t92231 : CertTree := (.branch false t131883 [(4,t131884),(6,t131885),(7,t131886)])
theorem t92231_ok : checkTreeNode 11 72 10 [1,6,9,4,0,8,0,0,3,2] [] [] t92231 = true := by
  dsimp only [t92231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131883_ok,t131884_ok,t131885_ok,t131886_ok]
  decide +kernel
def t92230 : CertTree := (.branch false t131878 [(2,t131879),(4,t131880),(6,t131881),(7,t131882)])
theorem t92230_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,0,0,3,2] [9] [] t92230 = true := by
  dsimp only [t92230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131878_ok,t131879_ok,t131880_ok,t131881_ok,t131882_ok]
  decide +kernel
def t92229 : CertTree := (.conflictDup 3 5 7 9)
theorem t92229_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,0,9,3,2] [] [] t92229 = true := by
  decide +kernel
def t92228 : CertTree := (.branch false t131874 [(2,t131875),(5,t131876),(7,t131877)])
theorem t92228_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,9,0,3,2] [] [] t92228 = true := by
  dsimp only [t92228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131874_ok,t131875_ok,t131876_ok,t131877_ok]
  decide +kernel
def t92227 : CertTree := (.branch false t131870 [(2,t131871),(6,t131872),(7,t131873)])
theorem t92227_ok : checkTreeNode 11 72 10 [1,6,0,4,8,9,0,0,3,2] [] [] t92227 = true := by
  dsimp only [t92227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131870_ok,t131871_ok,t131872_ok,t131873_ok]
  decide +kernel
def t92226 : CertTree := (.branch false t131866 [(5,t131867),(6,t131868),(7,t131869)])
theorem t92226_ok : checkTreeNode 11 72 10 [1,6,9,4,8,0,0,0,3,2] [] [] t92226 = true := by
  dsimp only [t92226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131866_ok,t131867_ok,t131868_ok,t131869_ok]
  decide +kernel
def t92225 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t92225_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,0,0,3,2] [9] [] t92225 = true := by
  decide +kernel
def t92224 : CertTree := (.conflictDup 1 3 7 10)
theorem t92224_ok : checkTreeNode 11 72 10 [1,6,8,4,0,0,0,9,3,2] [] [] t92224 = true := by
  decide +kernel
def t92223 : CertTree := (.branch false t131862 [(4,t131863),(5,t131864),(7,t131865)])
theorem t92223_ok : checkTreeNode 11 72 10 [1,6,8,4,0,0,9,0,3,2] [] [] t92223 = true := by
  dsimp only [t92223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131862_ok,t131863_ok,t131864_ok,t131865_ok]
  decide +kernel
def t92222 : CertTree := (.branch false t131858 [(4,t131859),(6,t131860),(7,t131861)])
theorem t92222_ok : checkTreeNode 11 72 10 [1,6,8,4,0,9,0,0,3,2] [] [] t92222 = true := by
  dsimp only [t92222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131858_ok,t131859_ok,t131860_ok,t131861_ok]
  decide +kernel
def t92221 : CertTree := (.branch false t131854 [(5,t131855),(6,t131856),(7,t131857)])
theorem t92221_ok : checkTreeNode 11 72 10 [1,6,8,4,9,0,0,0,3,2] [] [] t92221 = true := by
  dsimp only [t92221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131854_ok,t131855_ok,t131856_ok,t131857_ok]
  decide +kernel
def t92220 : CertTree := (.dual 30 [(1,p 0x5555511ca40c51852882942),(2,p 0x155513c62902946),(2,p 0xa9e79a2948),(1,p 0x79a294a)] [])
theorem t92220_ok : checkTreeNode 11 72 10 [1,6,8,4,0,0,0,0,3,2] [9] [] t92220 = true := by
  decide +kernel
def t92219 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t92219_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,0,9,3,2] [8] [] t92219 = true := by
  decide +kernel
def t92218 : CertTree := (.dual 10002 [(1667,p 0x54a41c79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t92218_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,9,0,3,2] [8] [] t92218 = true := by
  decide +kernel
def t92217 : CertTree := (.branch false t131849 [(2,t131850),(4,t131851),(6,t131852),(7,t131853)])
theorem t92217_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,0,0,3,2] [8] [] t92217 = true := by
  dsimp only [t92217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131849_ok,t131850_ok,t131851_ok,t131852_ok,t131853_ok]
  decide +kernel
def t92216 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t92216_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,0,0,3,2] [8] [] t92216 = true := by
  decide +kernel
def t92215 : CertTree := (.dual 10000 [(294,p 0x2aa9e78a520528c2944),(1471,p 0xaa279e2948),(588,p 0x2a79e314a),(294,p 0x2679a294a),(882,p 0x79a294a)] [])
theorem t92215_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,0,0,3,2] [8] [] t92215 = true := by
  decide +kernel
def t92214 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t92214_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,0,0,3,2] [9,8] [] t92214 = true := by
  decide +kernel
def t55831 : CertTree := (.branch false t92235 [(2,t92236),(4,t92237),(5,t92238),(7,t92239)])
theorem t55831_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,8,0,3,2] [] [] t55831 = true := by
  dsimp only [t55831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92235_ok,t92236_ok,t92237_ok,t92238_ok,t92239_ok]
  decide +kernel
def t55830 : CertTree := (.branch false t92230 [(2,t92231),(4,t92232),(6,t92233),(7,t92234)])
theorem t55830_ok : checkTreeNode 11 72 9 [1,6,0,4,0,8,0,0,3,2] [] [] t55830 = true := by
  dsimp only [t55830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92230_ok,t92231_ok,t92232_ok,t92233_ok,t92234_ok]
  decide +kernel
def t55829 : CertTree := (.branch false t92225 [(2,t92226),(5,t92227),(6,t92228),(7,t92229)])
theorem t55829_ok : checkTreeNode 11 72 9 [1,6,0,4,8,0,0,0,3,2] [] [] t55829 = true := by
  dsimp only [t55829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92225_ok,t92226_ok,t92227_ok,t92228_ok,t92229_ok]
  decide +kernel
def t55828 : CertTree := (.branch false t92220 [(4,t92221),(5,t92222),(6,t92223),(7,t92224)])
theorem t55828_ok : checkTreeNode 11 72 9 [1,6,8,4,0,0,0,0,3,2] [] [] t55828 = true := by
  dsimp only [t55828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92220_ok,t92221_ok,t92222_ok,t92223_ok,t92224_ok]
  decide +kernel
def t55827 : CertTree := (.branch false t92214 [(2,t92215),(4,t92216),(5,t92217),(6,t92218),(7,t92219)])
theorem t55827_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,0,0,3,2] [8] [] t55827 = true := by
  dsimp only [t55827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92214_ok,t92215_ok,t92216_ok,t92217_ok,t92218_ok,t92219_ok]
  decide +kernel
end Pure11L72
