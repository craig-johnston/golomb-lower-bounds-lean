import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226486 : CertTree := (.conflictDup 0 3 7 10)
theorem t226486_ok : checkTreeNode 11 72 16 [1,3,15,5,7,6,14,9,2,8] [] [] t226486 = true := by
  decide +kernel
def t226485 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226485_ok : checkTreeNode 11 72 16 [1,3,0,5,7,6,14,9,2,8] [15] [] t226485 = true := by
  decide +kernel
def t226484 : CertTree := (.conflictDup 0 3 7 10)
theorem t226484_ok : checkTreeNode 11 72 16 [1,3,15,5,7,6,14,8,2,9] [] [] t226484 = true := by
  decide +kernel
def t226483 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226483_ok : checkTreeNode 11 72 16 [1,3,0,5,7,6,14,8,2,9] [15] [] t226483 = true := by
  decide +kernel
def t221806 : CertTree := (.branch false t226485 [(2,t226486)])
theorem t221806_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,14,9,2,8] [] [] t221806 = true := by
  dsimp only [t221806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226485_ok,t226486_ok]
  decide +kernel
def t221805 : CertTree := (.conflictDup 2 4 7 10)
theorem t221805_ok : checkTreeNode 11 72 15 [1,3,14,5,7,6,0,9,2,8] [] [] t221805 = true := by
  decide +kernel
def t221804 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t221804_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,0,9,2,8] [14] [] t221804 = true := by
  decide +kernel
def t221803 : CertTree := (.branch false t226483 [(2,t226484)])
theorem t221803_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,14,8,2,9] [] [] t221803 = true := by
  dsimp only [t221803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226483_ok,t226484_ok]
  decide +kernel
def t221802 : CertTree := (.conflictDup 2 4 7 10)
theorem t221802_ok : checkTreeNode 11 72 15 [1,3,14,5,7,6,0,8,2,9] [] [] t221802 = true := by
  decide +kernel
def t221801 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t221801_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,0,8,2,9] [14] [] t221801 = true := by
  decide +kernel
def t221800 : CertTree := (.conflictDup 1 3 7 10)
theorem t221800_ok : checkTreeNode 11 72 15 [1,3,14,5,6,13,12,8,2,7] [] [] t221800 = true := by
  decide +kernel
def t221799 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221799_ok : checkTreeNode 11 72 15 [1,3,0,5,6,13,12,8,2,7] [14] [] t221799 = true := by
  decide +kernel
def t221798 : CertTree := (.conflictDup 1 3 7 10)
theorem t221798_ok : checkTreeNode 11 72 15 [1,3,14,5,6,12,13,7,2,8] [] [] t221798 = true := by
  decide +kernel
def t221797 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221797_ok : checkTreeNode 11 72 15 [1,3,0,5,6,12,13,7,2,8] [14] [] t221797 = true := by
  decide +kernel
def t210885 : CertTree := (.conflictDup 5 7 7 10)
theorem t210885_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,6,9,2,8] [] [] t210885 = true := by
  decide +kernel
def t210884 : CertTree := (.conflictDup 2 5 6 10)
theorem t210884_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,6,9,2,8] [] [] t210884 = true := by
  decide +kernel
def t210883 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210883_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,6,9,2,8] [13] [] t210883 = true := by
  decide +kernel
def t210882 : CertTree := (.conflictDup 5 7 7 10)
theorem t210882_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,6,8,2,9] [] [] t210882 = true := by
  decide +kernel
def t210881 : CertTree := (.conflictDup 2 5 6 10)
theorem t210881_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,6,8,2,9] [] [] t210881 = true := by
  decide +kernel
def t210880 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210880_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,6,8,2,9] [13] [] t210880 = true := by
  decide +kernel
def t210879 : CertTree := (.conflictDup 2 4 6 8)
theorem t210879_ok : checkTreeNode 11 72 14 [1,3,13,5,11,6,8,10,2,7] [] [] t210879 = true := by
  decide +kernel
def t210878 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210878_ok : checkTreeNode 11 72 14 [1,3,0,5,11,6,8,10,2,7] [13] [] t210878 = true := by
  decide +kernel
def t210877 : CertTree := (.branch false t221804 [(2,t221805),(6,t221806)])
theorem t210877_ok : checkTreeNode 11 72 14 [1,3,0,5,7,6,0,9,2,8] [] [] t210877 = true := by
  dsimp only [t210877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221804_ok,t221805_ok,t221806_ok]
  decide +kernel
def t210876 : CertTree := (.branch false t221801 [(2,t221802),(6,t221803)])
theorem t210876_ok : checkTreeNode 11 72 14 [1,3,0,5,7,6,0,8,2,9] [] [] t210876 = true := by
  dsimp only [t210876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221801_ok,t221802_ok,t221803_ok]
  decide +kernel
def t210875 : CertTree := (.branch false t221799 [(2,t221800)])
theorem t210875_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,12,8,2,7] [] [] t210875 = true := by
  dsimp only [t210875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221799_ok,t221800_ok]
  decide +kernel
def t210874 : CertTree := (.conflictDup 0 3 7 10)
theorem t210874_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,12,8,2,7] [] [] t210874 = true := by
  decide +kernel
def t210873 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t210873_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,12,8,2,7] [13] [] t210873 = true := by
  decide +kernel
def t210872 : CertTree := (.conflictDup 3 6 6 9)
theorem t210872_ok : checkTreeNode 11 72 14 [1,3,0,5,6,12,13,8,2,7] [] [] t210872 = true := by
  decide +kernel
def t210871 : CertTree := (.conflictDup 0 3 7 10)
theorem t210871_ok : checkTreeNode 11 72 14 [1,3,13,5,6,12,0,8,2,7] [] [] t210871 = true := by
  decide +kernel
def t210870 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t210870_ok : checkTreeNode 11 72 14 [1,3,0,5,6,12,0,8,2,7] [13] [] t210870 = true := by
  decide +kernel
def t210869 : CertTree := (.conflictDup 4 6 7 10)
theorem t210869_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,8,10,2,7] [] [] t210869 = true := by
  decide +kernel
def t210868 : CertTree := (.conflictDup 1 5 6 10)
theorem t210868_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,8,10,2,7] [] [] t210868 = true := by
  decide +kernel
def t210867 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t210867_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,8,10,2,7] [13] [] t210867 = true := by
  decide +kernel
def t210866 : CertTree := (.conflictDup 1 3 7 9)
theorem t210866_ok : checkTreeNode 11 72 14 [1,3,12,5,6,8,10,13,2,7] [] [] t210866 = true := by
  decide +kernel
def t210865 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t210865_ok : checkTreeNode 11 72 14 [1,3,12,5,6,8,10,0,2,7] [13] [] t210865 = true := by
  decide +kernel
def t210864 : CertTree := (.conflictDup 4 6 6 8)
theorem t210864_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,12,7,2,8] [] [] t210864 = true := by
  decide +kernel
def t210863 : CertTree := (.conflictDup 0 3 7 10)
theorem t210863_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,12,7,2,8] [] [] t210863 = true := by
  decide +kernel
def t210862 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210862_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,12,7,2,8] [13] [] t210862 = true := by
  decide +kernel
def t210861 : CertTree := (.branch false t221797 [(2,t221798)])
theorem t210861_ok : checkTreeNode 11 72 14 [1,3,0,5,6,12,13,7,2,8] [] [] t210861 = true := by
  dsimp only [t210861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221797_ok,t221798_ok]
  decide +kernel
def t210860 : CertTree := (.conflictDup 0 3 7 10)
theorem t210860_ok : checkTreeNode 11 72 14 [1,3,13,5,6,12,0,7,2,8] [] [] t210860 = true := by
  decide +kernel
def t210859 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t210859_ok : checkTreeNode 11 72 14 [1,3,0,5,6,12,0,7,2,8] [13] [] t210859 = true := by
  decide +kernel
def t210858 : CertTree := (.conflictDup 4 6 7 10)
theorem t210858_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,8,7,2,10] [] [] t210858 = true := by
  decide +kernel
def t210857 : CertTree := (.conflictDup 1 5 6 10)
theorem t210857_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,8,7,2,10] [] [] t210857 = true := by
  decide +kernel
def t210856 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210856_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,8,7,2,10] [13] [] t210856 = true := by
  decide +kernel
def t189665 : CertTree := (.conflictDup 1 4 7 10)
theorem t189665_ok : checkTreeNode 11 72 13 [1,3,12,5,10,8,6,11,2,7] [] [] t189665 = true := by
  decide +kernel
def t189664 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t189664_ok : checkTreeNode 11 72 13 [1,3,0,5,10,8,6,11,2,7] [12] [] t189664 = true := by
  decide +kernel
def t189663 : CertTree := (.conflictDup 4 6 6 10)
theorem t189663_ok : checkTreeNode 11 72 13 [1,3,0,5,11,12,6,7,2,8] [] [] t189663 = true := by
  decide +kernel
def t189662 : CertTree := (.conflictDup 2 4 7 10)
theorem t189662_ok : checkTreeNode 11 72 13 [1,3,12,5,11,0,6,7,2,8] [] [] t189662 = true := by
  decide +kernel
def t189661 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189661_ok : checkTreeNode 11 72 13 [1,3,0,5,11,0,6,7,2,8] [12] [] t189661 = true := by
  decide +kernel
def t189660 : CertTree := (.conflictDup 4 6 7 10)
theorem t189660_ok : checkTreeNode 11 72 13 [1,3,0,5,12,7,6,9,2,8] [] [] t189660 = true := by
  decide +kernel
def t189659 : CertTree := (.conflictDup 2 4 6 9)
theorem t189659_ok : checkTreeNode 11 72 13 [1,3,12,5,0,7,6,9,2,8] [] [] t189659 = true := by
  decide +kernel
def t189658 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189658_ok : checkTreeNode 11 72 13 [1,3,0,5,0,7,6,9,2,8] [12] [] t189658 = true := by
  decide +kernel
def t189657 : CertTree := (.branch false t210883 [(2,t210884),(5,t210885)])
theorem t189657_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,6,9,2,8] [] [] t189657 = true := by
  dsimp only [t189657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210883_ok,t210884_ok,t210885_ok]
  decide +kernel
def t189656 : CertTree := (.branch false t210880 [(2,t210881),(5,t210882)])
theorem t189656_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,6,8,2,9] [] [] t189656 = true := by
  dsimp only [t189656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210880_ok,t210881_ok,t210882_ok]
  decide +kernel
def t189655 : CertTree := (.conflictDup 0 4 6 8)
theorem t189655_ok : checkTreeNode 11 72 13 [1,3,11,5,0,6,12,8,2,7] [] [] t189655 = true := by
  decide +kernel
def t189654 : CertTree := (.conflictDup 3 5 7 10)
theorem t189654_ok : checkTreeNode 11 72 13 [1,3,11,5,12,6,0,8,2,7] [] [] t189654 = true := by
  decide +kernel
def t189653 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t189653_ok : checkTreeNode 11 72 13 [1,3,11,5,0,6,0,8,2,7] [12] [] t189653 = true := by
  decide +kernel
def t189652 : CertTree := (.branch false t210878 [(2,t210879)])
theorem t189652_ok : checkTreeNode 11 72 13 [1,3,0,5,11,6,8,10,2,7] [] [] t189652 = true := by
  dsimp only [t189652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210878_ok,t210879_ok]
  decide +kernel
def t189651 : CertTree := (.conflictDup 4 6 6 9)
theorem t189651_ok : checkTreeNode 11 72 13 [1,3,0,5,12,6,7,9,2,8] [] [] t189651 = true := by
  decide +kernel
def t189650 : CertTree := (.conflictDup 0 3 6 8)
theorem t189650_ok : checkTreeNode 11 72 13 [1,3,12,5,0,6,7,9,2,8] [] [] t189650 = true := by
  decide +kernel
def t189649 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189649_ok : checkTreeNode 11 72 13 [1,3,0,5,0,6,7,9,2,8] [12] [] t189649 = true := by
  decide +kernel
def t189648 : CertTree := (.advance 4 6 t210877)
theorem t189648_ok : checkTreeNode 11 72 13 [1,3,0,5,7,6,0,9,2,8] [] [] t189648 = true := by
  dsimp only [t189648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210877_ok]
  decide +kernel
def t189647 : CertTree := (.advance 4 6 t210876)
theorem t189647_ok : checkTreeNode 11 72 13 [1,3,0,5,7,6,0,8,2,9] [] [] t189647 = true := by
  dsimp only [t189647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210876_ok]
  decide +kernel
def t189646 : CertTree := (.branch false t210873 [(2,t210874),(5,t210875)])
theorem t189646_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,12,8,2,7] [] [] t189646 = true := by
  dsimp only [t189646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210873_ok,t210874_ok,t210875_ok]
  decide +kernel
def t189645 : CertTree := (.branch false t210870 [(2,t210871),(6,t210872)])
theorem t189645_ok : checkTreeNode 11 72 13 [1,3,0,5,6,12,0,8,2,7] [] [] t189645 = true := by
  dsimp only [t189645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210870_ok,t210871_ok,t210872_ok]
  decide +kernel
def t189644 : CertTree := (.conflictDup 2 4 7 10)
theorem t189644_ok : checkTreeNode 11 72 13 [1,3,12,5,6,0,0,8,2,7] [] [] t189644 = true := by
  decide +kernel
def t189643 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t189643_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,0,8,2,7] [12] [] t189643 = true := by
  decide +kernel
def t189642 : CertTree := (.branch false t210867 [(2,t210868),(5,t210869)])
theorem t189642_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,8,10,2,7] [] [] t189642 = true := by
  dsimp only [t189642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210867_ok,t210868_ok,t210869_ok]
  decide +kernel
def t189641 : CertTree := (.conflictDup 3 6 7 10)
theorem t189641_ok : checkTreeNode 11 72 13 [1,3,0,5,6,10,8,12,2,7] [] [] t189641 = true := by
  decide +kernel
def t189640 : CertTree := (.conflictDup 0 3 4 6)
theorem t189640_ok : checkTreeNode 11 72 13 [1,3,12,5,6,10,8,0,2,7] [] [] t189640 = true := by
  decide +kernel
def t189639 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t189639_ok : checkTreeNode 11 72 13 [1,3,0,5,6,10,8,0,2,7] [12] [] t189639 = true := by
  decide +kernel
def t189638 : CertTree := (.conflictDup 4 6 7 9)
theorem t189638_ok : checkTreeNode 11 72 13 [1,3,0,5,6,8,10,12,2,7] [] [] t189638 = true := by
  decide +kernel
def t189637 : CertTree := (.branch false t210865 [(7,t210866)])
theorem t189637_ok : checkTreeNode 11 72 13 [1,3,12,5,6,8,10,0,2,7] [] [] t189637 = true := by
  dsimp only [t189637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210865_ok,t210866_ok]
  decide +kernel
def t189636 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t189636_ok : checkTreeNode 11 72 13 [1,3,0,5,6,8,10,0,2,7] [12] [] t189636 = true := by
  decide +kernel
def t189635 : CertTree := (.branch false t210862 [(2,t210863),(5,t210864)])
theorem t189635_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,12,7,2,8] [] [] t189635 = true := by
  dsimp only [t189635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210862_ok,t210863_ok,t210864_ok]
  decide +kernel
def t189634 : CertTree := (.branch false t210859 [(2,t210860),(6,t210861)])
theorem t189634_ok : checkTreeNode 11 72 13 [1,3,0,5,6,12,0,7,2,8] [] [] t189634 = true := by
  dsimp only [t189634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210859_ok,t210860_ok,t210861_ok]
  decide +kernel
def t189633 : CertTree := (.conflictDup 2 4 7 10)
theorem t189633_ok : checkTreeNode 11 72 13 [1,3,12,5,6,0,0,7,2,8] [] [] t189633 = true := by
  decide +kernel
def t189632 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t189632_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,0,7,2,8] [12] [] t189632 = true := by
  decide +kernel
def t189631 : CertTree := (.branch false t210856 [(2,t210857),(5,t210858)])
theorem t189631_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,8,7,2,10] [] [] t189631 = true := by
  dsimp only [t189631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210856_ok,t210857_ok,t210858_ok]
  decide +kernel
def t189630 : CertTree := (.conflictDup 4 7 7 10)
theorem t189630_ok : checkTreeNode 11 72 13 [1,3,0,5,6,9,7,12,2,8] [] [] t189630 = true := by
  decide +kernel
def t189629 : CertTree := (.conflictDup 0 3 5 7)
theorem t189629_ok : checkTreeNode 11 72 13 [1,3,12,5,6,9,7,0,2,8] [] [] t189629 = true := by
  decide +kernel
def t189628 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189628_ok : checkTreeNode 11 72 13 [1,3,0,5,6,9,7,0,2,8] [12] [] t189628 = true := by
  decide +kernel
def t189627 : CertTree := (.conflictDup 4 7 7 10)
theorem t189627_ok : checkTreeNode 11 72 13 [1,3,0,5,6,7,9,12,2,8] [] [] t189627 = true := by
  decide +kernel
def t189626 : CertTree := (.conflictDup 0 3 5 7)
theorem t189626_ok : checkTreeNode 11 72 13 [1,3,12,5,6,7,9,0,2,8] [] [] t189626 = true := by
  decide +kernel
def t189625 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189625_ok : checkTreeNode 11 72 13 [1,3,0,5,6,7,9,0,2,8] [12] [] t189625 = true := by
  decide +kernel
def t159624 : CertTree := (.conflictDup 5 7 7 10)
theorem t159624_ok : checkTreeNode 11 72 12 [1,3,0,5,0,11,6,8,2,7] [] [] t159624 = true := by
  decide +kernel
def t159623 : CertTree := (.conflictDup 3 5 6 9)
theorem t159623_ok : checkTreeNode 11 72 12 [1,3,0,5,11,0,6,8,2,7] [] [] t159623 = true := by
  decide +kernel
def t159622 : CertTree := (.conflictDup 2 4 6 9)
theorem t159622_ok : checkTreeNode 11 72 12 [1,3,11,5,0,0,6,8,2,7] [] [] t159622 = true := by
  decide +kernel
def t159621 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t159621_ok : checkTreeNode 11 72 12 [1,3,0,5,0,0,6,8,2,7] [11] [] t159621 = true := by
  decide +kernel
def t159620 : CertTree := (.conflictDup 4 6 7 10)
theorem t159620_ok : checkTreeNode 11 72 12 [1,3,0,5,11,8,6,10,2,7] [] [] t159620 = true := by
  decide +kernel
def t159619 : CertTree := (.conflictDup 1 4 7 10)
theorem t159619_ok : checkTreeNode 11 72 12 [1,3,11,5,0,8,6,10,2,7] [] [] t159619 = true := by
  decide +kernel
def t159618 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159618_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,6,10,2,7] [11] [] t159618 = true := by
  decide +kernel
def t159617 : CertTree := (.branch false t189664 [(2,t189665)])
theorem t159617_ok : checkTreeNode 11 72 12 [1,3,0,5,10,8,6,11,2,7] [] [] t159617 = true := by
  dsimp only [t159617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189664_ok,t189665_ok]
  decide +kernel
def t159616 : CertTree := (.conflictDup 1 3 5 7)
theorem t159616_ok : checkTreeNode 11 72 12 [1,3,11,5,10,8,6,0,2,7] [] [] t159616 = true := by
  decide +kernel
def t159615 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(1428,p 0x18c6)] [])
theorem t159615_ok : checkTreeNode 11 72 12 [1,3,0,5,10,8,6,0,2,7] [11] [] t159615 = true := by
  decide +kernel
def t159614 : CertTree := (.conflictDup 4 6 7 10)
theorem t159614_ok : checkTreeNode 11 72 12 [1,3,0,5,8,11,6,10,2,7] [] [] t159614 = true := by
  decide +kernel
def t159613 : CertTree := (.conflictDup 1 4 7 10)
theorem t159613_ok : checkTreeNode 11 72 12 [1,3,11,5,8,0,6,10,2,7] [] [] t159613 = true := by
  decide +kernel
def t159612 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159612_ok : checkTreeNode 11 72 12 [1,3,0,5,8,0,6,10,2,7] [11] [] t159612 = true := by
  decide +kernel
def t159611 : CertTree := (.conflictDup 3 5 7 9)
theorem t159611_ok : checkTreeNode 11 72 12 [1,3,0,5,8,10,6,11,2,7] [] [] t159611 = true := by
  decide +kernel
def t159610 : CertTree := (.conflictDup 2 4 5 7)
theorem t159610_ok : checkTreeNode 11 72 12 [1,3,11,5,8,10,6,0,2,7] [] [] t159610 = true := by
  decide +kernel
def t159609 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t159609_ok : checkTreeNode 11 72 12 [1,3,0,5,8,10,6,0,2,7] [11] [] t159609 = true := by
  decide +kernel
def t159608 : CertTree := (.conflictDup 5 7 7 10)
theorem t159608_ok : checkTreeNode 11 72 12 [1,3,0,5,0,11,6,7,2,8] [] [] t159608 = true := by
  decide +kernel
def t159607 : CertTree := (.branch false t189661 [(2,t189662),(5,t189663)])
theorem t159607_ok : checkTreeNode 11 72 12 [1,3,0,5,11,0,6,7,2,8] [] [] t159607 = true := by
  dsimp only [t159607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189661_ok,t189662_ok,t189663_ok]
  decide +kernel
def t159606 : CertTree := (.conflictDup 0 3 6 9)
theorem t159606_ok : checkTreeNode 11 72 12 [1,3,11,5,0,0,6,7,2,8] [] [] t159606 = true := by
  decide +kernel
def t159605 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t159605_ok : checkTreeNode 11 72 12 [1,3,0,5,0,0,6,7,2,8] [11] [] t159605 = true := by
  decide +kernel
def t159604 : CertTree := (.branch false t189658 [(2,t189659),(4,t189660)])
theorem t159604_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,6,9,2,8] [] [] t159604 = true := by
  dsimp only [t159604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189658_ok,t189659_ok,t189660_ok]
  decide +kernel
def t159603 : CertTree := (.conflictDup 3 6 7 10)
theorem t159603_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,6,11,2,8] [] [] t159603 = true := by
  decide +kernel
def t159602 : CertTree := (.conflictDup 2 4 4 6)
theorem t159602_ok : checkTreeNode 11 72 12 [1,3,11,5,9,7,6,0,2,8] [] [] t159602 = true := by
  decide +kernel
def t159601 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159601_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,6,0,2,8] [11] [] t159601 = true := by
  decide +kernel
def t159600 : CertTree := (.advance 3 5 t189657)
theorem t159600_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,6,9,2,8] [] [] t159600 = true := by
  dsimp only [t159600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189657_ok]
  decide +kernel
def t159599 : CertTree := (.conflictDup 3 6 7 10)
theorem t159599_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,6,11,2,8] [] [] t159599 = true := by
  decide +kernel
def t159598 : CertTree := (.conflictDup 0 3 5 7)
theorem t159598_ok : checkTreeNode 11 72 12 [1,3,11,5,7,9,6,0,2,8] [] [] t159598 = true := by
  decide +kernel
def t159597 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159597_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,6,0,2,8] [11] [] t159597 = true := by
  decide +kernel
def t159596 : CertTree := (.advance 3 5 t189656)
theorem t159596_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,6,8,2,9] [] [] t159596 = true := by
  dsimp only [t159596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189656_ok]
  decide +kernel
def t159595 : CertTree := (.conflictDup 5 7 7 10)
theorem t159595_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,11,8,2,7] [] [] t159595 = true := by
  decide +kernel
def t159594 : CertTree := (.conflictDup 4 6 7 10)
theorem t159594_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,0,8,2,7] [] [] t159594 = true := by
  decide +kernel
def t159593 : CertTree := (.branch false t189653 [(4,t189654),(6,t189655)])
theorem t159593_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,0,8,2,7] [] [] t159593 = true := by
  dsimp only [t159593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189653_ok,t189654_ok,t189655_ok]
  decide +kernel
def t159592 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159592_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,0,8,2,7] [11] [] t159592 = true := by
  decide +kernel
def t159591 : CertTree := (.advance 7 9 t189652)
theorem t159591_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,8,10,2,7] [] [] t159591 = true := by
  dsimp only [t159591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189652_ok]
  decide +kernel
def t159590 : CertTree := (.conflictDup 1 4 7 10)
theorem t159590_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,8,10,2,7] [] [] t159590 = true := by
  decide +kernel
def t159589 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159589_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,8,10,2,7] [11] [] t159589 = true := by
  decide +kernel
def t159588 : CertTree := (.conflictDup 3 6 6 9)
theorem t159588_ok : checkTreeNode 11 72 12 [1,3,0,5,10,6,8,11,2,7] [] [] t159588 = true := by
  decide +kernel
def t159587 : CertTree := (.conflictDup 1 3 5 7)
theorem t159587_ok : checkTreeNode 11 72 12 [1,3,11,5,10,6,8,0,2,7] [] [] t159587 = true := by
  decide +kernel
def t159586 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t159586_ok : checkTreeNode 11 72 12 [1,3,0,5,10,6,8,0,2,7] [11] [] t159586 = true := by
  decide +kernel
def t159585 : CertTree := (.conflictDup 3 5 7 9)
theorem t159585_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,10,11,2,7] [] [] t159585 = true := by
  decide +kernel
def t159584 : CertTree := (.conflictDup 2 4 5 7)
theorem t159584_ok : checkTreeNode 11 72 12 [1,3,11,5,8,6,10,0,2,7] [] [] t159584 = true := by
  decide +kernel
def t159583 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159583_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,10,0,2,7] [11] [] t159583 = true := by
  decide +kernel
def t159582 : CertTree := (.conflictDup 5 7 7 10)
theorem t159582_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,11,7,2,8] [] [] t159582 = true := by
  decide +kernel
def t159581 : CertTree := (.conflictDup 4 6 7 10)
theorem t159581_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,0,7,2,8] [] [] t159581 = true := by
  decide +kernel
def t159580 : CertTree := (.dual 8 [(1,p 0x1320e61a3148),(1,p 0x111ce61a3148)] [])
theorem t159580_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,0,7,2,8] [] [] t159580 = true := by
  decide +kernel
def t159579 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159579_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,0,7,2,8] [11] [] t159579 = true := by
  decide +kernel
def t159578 : CertTree := (.branch false t189649 [(2,t189650),(4,t189651)])
theorem t159578_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,7,9,2,8] [] [] t159578 = true := by
  dsimp only [t159578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189649_ok,t189650_ok,t189651_ok]
  decide +kernel
def t159577 : CertTree := (.conflictDup 5 7 7 9)
theorem t159577_ok : checkTreeNode 11 72 12 [1,3,0,5,9,6,7,11,2,8] [] [] t159577 = true := by
  decide +kernel
def t159576 : CertTree := (.conflictDup 0 3 4 6)
theorem t159576_ok : checkTreeNode 11 72 12 [1,3,11,5,9,6,7,0,2,8] [] [] t159576 = true := by
  decide +kernel
def t159575 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159575_ok : checkTreeNode 11 72 12 [1,3,0,5,9,6,7,0,2,8] [11] [] t159575 = true := by
  decide +kernel
def t159574 : CertTree := (.advance 3 5 t189648)
theorem t159574_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,0,9,2,8] [] [] t159574 = true := by
  dsimp only [t159574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189648_ok]
  decide +kernel
def t159573 : CertTree := (.conflictDup 4 6 7 9)
theorem t159573_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,9,11,2,8] [] [] t159573 = true := by
  decide +kernel
def t159572 : CertTree := (.conflictDup 0 3 5 7)
theorem t159572_ok : checkTreeNode 11 72 12 [1,3,11,5,7,6,9,0,2,8] [] [] t159572 = true := by
  decide +kernel
def t159571 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159571_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,9,0,2,8] [11] [] t159571 = true := by
  decide +kernel
def t159570 : CertTree := (.advance 3 5 t189647)
theorem t159570_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,0,8,2,9] [] [] t159570 = true := by
  dsimp only [t159570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189647_ok]
  decide +kernel
def t159569 : CertTree := (.branch false t189643 [(2,t189644),(5,t189645),(6,t189646)])
theorem t159569_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,0,8,2,7] [] [] t159569 = true := by
  dsimp only [t159569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189643_ok,t189644_ok,t189645_ok,t189646_ok]
  decide +kernel
def t159568 : CertTree := (.advance 7 9 t189642)
theorem t159568_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,8,10,2,7] [] [] t159568 = true := by
  dsimp only [t159568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189642_ok]
  decide +kernel
def t159567 : CertTree := (.branch false t189639 [(2,t189640),(7,t189641)])
theorem t159567_ok : checkTreeNode 11 72 12 [1,3,0,5,6,10,8,0,2,7] [] [] t159567 = true := by
  dsimp only [t159567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189639_ok,t189640_ok,t189641_ok]
  decide +kernel
def t159566 : CertTree := (.branch false t189636 [(2,t189637),(7,t189638)])
theorem t159566_ok : checkTreeNode 11 72 12 [1,3,0,5,6,8,10,0,2,7] [] [] t159566 = true := by
  dsimp only [t159566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189636_ok,t189637_ok,t189638_ok]
  decide +kernel
def t159565 : CertTree := (.branch false t189632 [(2,t189633),(5,t189634),(6,t189635)])
theorem t159565_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,0,7,2,8] [] [] t159565 = true := by
  dsimp only [t159565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189632_ok,t189633_ok,t189634_ok,t189635_ok]
  decide +kernel
def t159564 : CertTree := (.advance 8 10 t189631)
theorem t159564_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,8,7,2,10] [] [] t159564 = true := by
  dsimp only [t159564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189631_ok]
  decide +kernel
def t159563 : CertTree := (.branch false t189628 [(2,t189629),(7,t189630)])
theorem t159563_ok : checkTreeNode 11 72 12 [1,3,0,5,6,9,7,0,2,8] [] [] t159563 = true := by
  dsimp only [t159563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189628_ok,t189629_ok,t189630_ok]
  decide +kernel
def t159562 : CertTree := (.branch false t189625 [(2,t189626),(7,t189627)])
theorem t159562_ok : checkTreeNode 11 72 12 [1,3,0,5,6,7,9,0,2,8] [] [] t159562 = true := by
  dsimp only [t159562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189625_ok,t189626_ok,t189627_ok]
  decide +kernel
def t123199 : CertTree := (.branch false t159621 [(2,t159622),(4,t159623),(5,t159624)])
theorem t123199_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,6,8,2,7] [] [] t123199 = true := by
  dsimp only [t123199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159621_ok,t159622_ok,t159623_ok,t159624_ok]
  decide +kernel
def t123198 : CertTree := (.branch false t159618 [(2,t159619),(4,t159620)])
theorem t123198_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,6,10,2,7] [] [] t123198 = true := by
  dsimp only [t123198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159618_ok,t159619_ok,t159620_ok]
  decide +kernel
def t123197 : CertTree := (.branch false t159615 [(2,t159616),(7,t159617)])
theorem t123197_ok : checkTreeNode 11 72 11 [1,3,0,5,10,8,6,0,2,7] [] [] t123197 = true := by
  dsimp only [t123197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159615_ok,t159616_ok,t159617_ok]
  decide +kernel
def t123196 : CertTree := (.conflictDup 0 3 5 7)
theorem t123196_ok : checkTreeNode 11 72 11 [1,3,10,5,0,8,6,0,2,7] [] [] t123196 = true := by
  decide +kernel
def t123195 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t123195_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,6,0,2,7] [10] [] t123195 = true := by
  decide +kernel
def t123194 : CertTree := (.branch false t159612 [(2,t159613),(5,t159614)])
theorem t123194_ok : checkTreeNode 11 72 11 [1,3,0,5,8,0,6,10,2,7] [] [] t123194 = true := by
  dsimp only [t123194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159612_ok,t159613_ok,t159614_ok]
  decide +kernel
def t123193 : CertTree := (.branch false t159609 [(2,t159610),(7,t159611)])
theorem t123193_ok : checkTreeNode 11 72 11 [1,3,0,5,8,10,6,0,2,7] [] [] t123193 = true := by
  dsimp only [t123193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159609_ok,t159610_ok,t159611_ok]
  decide +kernel
def t123192 : CertTree := (.conflictDup 1 3 3 5)
theorem t123192_ok : checkTreeNode 11 72 11 [1,3,10,5,8,0,6,0,2,7] [] [] t123192 = true := by
  decide +kernel
def t123191 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t123191_ok : checkTreeNode 11 72 11 [1,3,0,5,8,0,6,0,2,7] [10] [] t123191 = true := by
  decide +kernel
def t123190 : CertTree := (.branch false t159605 [(2,t159606),(4,t159607),(5,t159608)])
theorem t123190_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,6,7,2,8] [] [] t123190 = true := by
  dsimp only [t123190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159605_ok,t159606_ok,t159607_ok,t159608_ok]
  decide +kernel
def t123189 : CertTree := (.advance 7 9 t159604)
theorem t123189_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,6,9,2,8] [] [] t123189 = true := by
  dsimp only [t123189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159604_ok]
  decide +kernel
def t123188 : CertTree := (.branch false t159601 [(2,t159602),(7,t159603)])
theorem t123188_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,6,0,2,8] [] [] t123188 = true := by
  dsimp only [t123188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159601_ok,t159602_ok,t159603_ok]
  decide +kernel
def t123187 : CertTree := (.advance 7 9 t159600)
theorem t123187_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,6,9,2,8] [] [] t123187 = true := by
  dsimp only [t123187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159600_ok]
  decide +kernel
def t123186 : CertTree := (.branch false t159597 [(2,t159598),(7,t159599)])
theorem t123186_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,6,0,2,8] [] [] t123186 = true := by
  dsimp only [t123186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159597_ok,t159598_ok,t159599_ok]
  decide +kernel
def t123185 : CertTree := (.advance 8 10 t159596)
theorem t123185_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,6,8,2,9] [] [] t123185 = true := by
  dsimp only [t123185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159596_ok]
  decide +kernel
def t123184 : CertTree := (.conflictDup 4 7 7 10)
theorem t123184_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,6,10,2,9] [] [] t123184 = true := by
  decide +kernel
def t123183 : CertTree := (.conflictDup 0 3 5 7)
theorem t123183_ok : checkTreeNode 11 72 11 [1,3,10,5,7,8,6,0,2,9] [] [] t123183 = true := by
  decide +kernel
def t123182 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t123182_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,6,0,2,9] [10] [] t123182 = true := by
  decide +kernel
def t123181 : CertTree := (.branch false t159592 [(2,t159593),(4,t159594),(6,t159595)])
theorem t123181_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,0,8,2,7] [] [] t123181 = true := by
  dsimp only [t123181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159592_ok,t159593_ok,t159594_ok,t159595_ok]
  decide +kernel
def t123180 : CertTree := (.branch false t159589 [(2,t159590),(4,t159591)])
theorem t123180_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,8,10,2,7] [] [] t123180 = true := by
  dsimp only [t123180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159589_ok,t159590_ok,t159591_ok]
  decide +kernel
def t123179 : CertTree := (.branch false t159586 [(2,t159587),(7,t159588)])
theorem t123179_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,8,0,2,7] [] [] t123179 = true := by
  dsimp only [t123179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159586_ok,t159587_ok,t159588_ok]
  decide +kernel
def t123178 : CertTree := (.conflictDup 0 3 5 7)
theorem t123178_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,8,0,2,7] [] [] t123178 = true := by
  decide +kernel
def t123177 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t123177_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,8,0,2,7] [10] [] t123177 = true := by
  decide +kernel
def t123176 : CertTree := (.conflictDup 3 6 7 10)
theorem t123176_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,10,2,7] [] [] t123176 = true := by
  decide +kernel
def t123175 : CertTree := (.branch false t159583 [(2,t159584),(7,t159585)])
theorem t123175_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,10,0,2,7] [] [] t123175 = true := by
  dsimp only [t123175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159583_ok,t159584_ok,t159585_ok]
  decide +kernel
def t123174 : CertTree := (.conflictDup 0 3 4 6)
theorem t123174_ok : checkTreeNode 11 72 11 [1,3,10,5,8,6,0,0,2,7] [] [] t123174 = true := by
  decide +kernel
def t123173 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t123173_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,0,2,7] [10] [] t123173 = true := by
  decide +kernel
def t123172 : CertTree := (.branch false t159579 [(2,t159580),(4,t159581),(6,t159582)])
theorem t123172_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,0,7,2,8] [] [] t123172 = true := by
  dsimp only [t123172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159579_ok,t159580_ok,t159581_ok,t159582_ok]
  decide +kernel
def t123171 : CertTree := (.conflictDup 3 6 7 10)
theorem t123171_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,7,2,10] [] [] t123171 = true := by
  decide +kernel
def t123170 : CertTree := (.conflictDup 3 6 6 9)
theorem t123170_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,10,7,2,0] [] [] t123170 = true := by
  decide +kernel
def t123169 : CertTree := (.conflictDup 0 3 4 6)
theorem t123169_ok : checkTreeNode 11 72 11 [1,3,10,5,8,6,0,7,2,0] [] [] t123169 = true := by
  decide +kernel
def t123168 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123168_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,7,2,0] [10] [] t123168 = true := by
  decide +kernel
def t123167 : CertTree := (.advance 7 9 t159578)
theorem t123167_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,7,9,2,8] [] [] t123167 = true := by
  dsimp only [t123167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159578_ok]
  decide +kernel
def t123166 : CertTree := (.branch false t159575 [(2,t159576),(7,t159577)])
theorem t123166_ok : checkTreeNode 11 72 11 [1,3,0,5,9,6,7,0,2,8] [] [] t123166 = true := by
  dsimp only [t123166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159575_ok,t159576_ok,t159577_ok]
  decide +kernel
def t123165 : CertTree := (.advance 7 9 t159574)
theorem t123165_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,0,9,2,8] [] [] t123165 = true := by
  dsimp only [t123165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159574_ok]
  decide +kernel
def t123164 : CertTree := (.branch false t159571 [(2,t159572),(7,t159573)])
theorem t123164_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,9,0,2,8] [] [] t123164 = true := by
  dsimp only [t123164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159571_ok,t159572_ok,t159573_ok]
  decide +kernel
def t123163 : CertTree := (.advance 8 10 t159570)
theorem t123163_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,0,8,2,9] [] [] t123163 = true := by
  dsimp only [t123163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159570_ok]
  decide +kernel
def t123162 : CertTree := (.conflictDup 4 7 7 10)
theorem t123162_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,8,10,2,9] [] [] t123162 = true := by
  decide +kernel
def t123161 : CertTree := (.conflictDup 0 3 5 7)
theorem t123161_ok : checkTreeNode 11 72 11 [1,3,10,5,7,6,8,0,2,9] [] [] t123161 = true := by
  decide +kernel
def t123160 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t123160_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,8,0,2,9] [10] [] t123160 = true := by
  decide +kernel
def t123159 : CertTree := (.advance 3 5 t159569)
theorem t123159_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,0,8,2,7] [] [] t123159 = true := by
  dsimp only [t123159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159569_ok]
  decide +kernel
def t123158 : CertTree := (.advance 3 5 t159568)
theorem t123158_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,8,10,2,7] [] [] t123158 = true := by
  dsimp only [t123158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159568_ok]
  decide +kernel
def t123157 : CertTree := (.advance 3 5 t159567)
theorem t123157_ok : checkTreeNode 11 72 11 [1,3,0,5,6,10,8,0,2,7] [] [] t123157 = true := by
  dsimp only [t123157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159567_ok]
  decide +kernel
def t123156 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t123156_ok : checkTreeNode 11 72 11 [1,3,10,5,6,0,8,0,2,7] [] [] t123156 = true := by
  decide +kernel
def t123155 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t123155_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,8,0,2,7] [10] [] t123155 = true := by
  decide +kernel
def t123154 : CertTree := (.conflictDup 3 6 7 10)
theorem t123154_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,0,10,2,7] [] [] t123154 = true := by
  decide +kernel
def t123153 : CertTree := (.advance 3 5 t159566)
theorem t123153_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,10,0,2,7] [] [] t123153 = true := by
  dsimp only [t123153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159566_ok]
  decide +kernel
def t123152 : CertTree := (.conflictDup 0 3 4 6)
theorem t123152_ok : checkTreeNode 11 72 11 [1,3,10,5,6,8,0,0,2,7] [] [] t123152 = true := by
  decide +kernel
def t123151 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t123151_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,0,0,2,7] [10] [] t123151 = true := by
  decide +kernel
def t123150 : CertTree := (.advance 3 5 t159565)
theorem t123150_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,0,7,2,8] [] [] t123150 = true := by
  dsimp only [t123150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159565_ok]
  decide +kernel
def t123149 : CertTree := (.advance 3 5 t159564)
theorem t123149_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,8,7,2,10] [] [] t123149 = true := by
  dsimp only [t123149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159564_ok]
  decide +kernel
def t123148 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t123148_ok : checkTreeNode 11 72 11 [1,3,0,5,6,10,8,7,2,0] [] [] t123148 = true := by
  decide +kernel
def t123147 : CertTree := (.conflictDup 2 4 6 8)
theorem t123147_ok : checkTreeNode 11 72 11 [1,3,10,5,6,0,8,7,2,0] [] [] t123147 = true := by
  decide +kernel
def t123146 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t123146_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,8,7,2,0] [10] [] t123146 = true := by
  decide +kernel
def t123145 : CertTree := (.conflictDup 3 6 7 10)
theorem t123145_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,0,7,2,10] [] [] t123145 = true := by
  decide +kernel
def t123144 : CertTree := (.conflictDup 3 6 6 9)
theorem t123144_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,10,7,2,0] [] [] t123144 = true := by
  decide +kernel
def t123143 : CertTree := (.conflictDup 0 3 4 6)
theorem t123143_ok : checkTreeNode 11 72 11 [1,3,10,5,6,8,0,7,2,0] [] [] t123143 = true := by
  decide +kernel
def t123142 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123142_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,0,7,2,0] [10] [] t123142 = true := by
  decide +kernel
def t123141 : CertTree := (.advance 3 5 t159563)
theorem t123141_ok : checkTreeNode 11 72 11 [1,3,0,5,6,9,7,0,2,8] [] [] t123141 = true := by
  dsimp only [t123141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159563_ok]
  decide +kernel
def t123140 : CertTree := (.advance 3 5 t159562)
theorem t123140_ok : checkTreeNode 11 72 11 [1,3,0,5,6,7,9,0,2,8] [] [] t123140 = true := by
  dsimp only [t123140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159562_ok]
  decide +kernel
def t84561 : CertTree := (.advance 7 9 t123199)
theorem t84561_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,6,8,2,7] [] [] t84561 = true := by
  dsimp only [t84561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123199_ok]
  decide +kernel
def t84560 : CertTree := (.branch false t123195 [(2,t123196),(4,t123197),(7,t123198)])
theorem t84560_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,6,0,2,7] [] [] t84560 = true := by
  dsimp only [t84560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123195_ok,t123196_ok,t123197_ok,t123198_ok]
  decide +kernel
def t84559 : CertTree := (.branch false t123191 [(2,t123192),(5,t123193),(7,t123194)])
theorem t84559_ok : checkTreeNode 11 72 10 [1,3,0,5,8,0,6,0,2,7] [] [] t84559 = true := by
  dsimp only [t84559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123191_ok,t123192_ok,t123193_ok,t123194_ok]
  decide +kernel
def t84558 : CertTree := (.advance 8 10 t123190)
theorem t84558_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,6,7,2,8] [] [] t84558 = true := by
  dsimp only [t84558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123190_ok]
  decide +kernel
def t84557 : CertTree := (.advance 8 10 t123189)
theorem t84557_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,6,9,2,8] [] [] t84557 = true := by
  dsimp only [t84557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123189_ok]
  decide +kernel
def t84556 : CertTree := (.advance 8 10 t123188)
theorem t84556_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,6,0,2,8] [] [] t84556 = true := by
  dsimp only [t84556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123188_ok]
  decide +kernel
def t84555 : CertTree := (.conflictDup 0 3 5 7)
theorem t84555_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,6,0,2,8] [] [] t84555 = true := by
  decide +kernel
def t84554 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t84554_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,6,0,2,8] [9] [] t84554 = true := by
  decide +kernel
def t84553 : CertTree := (.advance 8 10 t123187)
theorem t84553_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,6,9,2,8] [] [] t84553 = true := by
  dsimp only [t84553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123187_ok]
  decide +kernel
def t84552 : CertTree := (.advance 8 10 t123186)
theorem t84552_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,6,0,2,8] [] [] t84552 = true := by
  dsimp only [t84552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123186_ok]
  decide +kernel
def t84551 : CertTree := (.conflictDup 1 3 3 5)
theorem t84551_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,6,0,2,8] [] [] t84551 = true := by
  decide +kernel
def t84550 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t84550_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,6,0,2,8] [9] [] t84550 = true := by
  decide +kernel
def t84549 : CertTree := (.advance 7 9 t123185)
theorem t84549_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,6,8,2,9] [] [] t84549 = true := by
  dsimp only [t84549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123185_ok]
  decide +kernel
def t84548 : CertTree := (.conflictDup 4 6 6 9)
theorem t84548_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,6,8,2,0] [] [] t84548 = true := by
  decide +kernel
def t84547 : CertTree := (.conflictDup 2 4 6 8)
theorem t84547_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,6,8,2,0] [] [] t84547 = true := by
  decide +kernel
def t84546 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t84546_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,6,8,2,0] [9] [] t84546 = true := by
  decide +kernel
def t84545 : CertTree := (.branch false t123182 [(2,t123183),(7,t123184)])
theorem t84545_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,6,0,2,9] [] [] t84545 = true := by
  dsimp only [t84545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123182_ok,t123183_ok,t123184_ok]
  decide +kernel
def t84544 : CertTree := (.conflictDup 4 6 6 8)
theorem t84544_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,6,9,2,0] [] [] t84544 = true := by
  decide +kernel
def t84543 : CertTree := (.conflictDup 2 4 5 7)
theorem t84543_ok : checkTreeNode 11 72 10 [1,3,9,5,7,8,6,0,2,0] [] [] t84543 = true := by
  decide +kernel
def t84542 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84542_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,6,0,2,0] [9] [] t84542 = true := by
  decide +kernel
def t84541 : CertTree := (.advance 7 9 t123181)
theorem t84541_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,0,8,2,7] [] [] t84541 = true := by
  dsimp only [t84541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123181_ok]
  decide +kernel
def t84540 : CertTree := (.branch false t123177 [(2,t123178),(4,t123179),(7,t123180)])
theorem t84540_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,8,0,2,7] [] [] t84540 = true := by
  dsimp only [t84540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123177_ok,t123178_ok,t123179_ok,t123180_ok]
  decide +kernel
def t84539 : CertTree := (.branch false t123173 [(2,t123174),(6,t123175),(7,t123176)])
theorem t84539_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,0,0,2,7] [] [] t84539 = true := by
  dsimp only [t84539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123173_ok,t123174_ok,t123175_ok,t123176_ok]
  decide +kernel
def t84538 : CertTree := (.advance 8 10 t123172)
theorem t84538_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,0,7,2,8] [] [] t84538 = true := by
  dsimp only [t84538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123172_ok]
  decide +kernel
def t84537 : CertTree := (.branch false t123168 [(2,t123169),(6,t123170),(9,t123171)])
theorem t84537_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,0,7,2,0] [] [] t84537 = true := by
  dsimp only [t84537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123168_ok,t123169_ok,t123170_ok,t123171_ok]
  decide +kernel
def t84536 : CertTree := (.advance 8 10 t123167)
theorem t84536_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,9,2,8] [] [] t84536 = true := by
  dsimp only [t84536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123167_ok]
  decide +kernel
def t84535 : CertTree := (.advance 8 10 t123166)
theorem t84535_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,7,0,2,8] [] [] t84535 = true := by
  dsimp only [t84535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123166_ok]
  decide +kernel
def t84534 : CertTree := (.conflictDup 0 3 5 7)
theorem t84534_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,7,0,2,8] [] [] t84534 = true := by
  decide +kernel
def t84533 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t84533_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,0,2,8] [9] [] t84533 = true := by
  decide +kernel
def t84532 : CertTree := (.advance 8 10 t123165)
theorem t84532_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,9,2,8] [] [] t84532 = true := by
  dsimp only [t84532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123165_ok]
  decide +kernel
def t84531 : CertTree := (.advance 8 10 t123164)
theorem t84531_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,9,0,2,8] [] [] t84531 = true := by
  dsimp only [t84531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123164_ok]
  decide +kernel
def t84530 : CertTree := (.conflictDup 0 3 4 6)
theorem t84530_ok : checkTreeNode 11 72 10 [1,3,9,5,7,6,0,0,2,8] [] [] t84530 = true := by
  decide +kernel
def t84529 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t84529_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,0,2,8] [9] [] t84529 = true := by
  decide +kernel
def t84528 : CertTree := (.advance 7 9 t123163)
theorem t84528_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,8,2,9] [] [] t84528 = true := by
  dsimp only [t84528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123163_ok]
  decide +kernel
def t84527 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84527_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,9,8,2,0] [] [] t84527 = true := by
  decide +kernel
def t84526 : CertTree := (.conflictDup 0 3 4 6)
theorem t84526_ok : checkTreeNode 11 72 10 [1,3,9,5,7,6,0,8,2,0] [] [] t84526 = true := by
  decide +kernel
def t84525 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t84525_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,8,2,0] [9] [] t84525 = true := by
  decide +kernel
def t84524 : CertTree := (.branch false t123160 [(2,t123161),(7,t123162)])
theorem t84524_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,8,0,2,9] [] [] t84524 = true := by
  dsimp only [t84524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123160_ok,t123161_ok,t123162_ok]
  decide +kernel
def t84523 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84523_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,8,9,2,0] [] [] t84523 = true := by
  decide +kernel
def t84522 : CertTree := (.conflictDup 2 4 5 7)
theorem t84522_ok : checkTreeNode 11 72 10 [1,3,9,5,7,6,8,0,2,0] [] [] t84522 = true := by
  decide +kernel
def t84521 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84521_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,8,0,2,0] [9] [] t84521 = true := by
  decide +kernel
def t84520 : CertTree := (.advance 7 9 t123159)
theorem t84520_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,0,8,2,7] [] [] t84520 = true := by
  dsimp only [t84520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123159_ok]
  decide +kernel
def t84519 : CertTree := (.branch false t123155 [(2,t123156),(5,t123157),(7,t123158)])
theorem t84519_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,8,0,2,7] [] [] t84519 = true := by
  dsimp only [t84519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123155_ok,t123156_ok,t123157_ok,t123158_ok]
  decide +kernel
def t84518 : CertTree := (.branch false t123151 [(2,t123152),(6,t123153),(7,t123154)])
theorem t84518_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,0,0,2,7] [] [] t84518 = true := by
  dsimp only [t84518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123151_ok,t123152_ok,t123153_ok,t123154_ok]
  decide +kernel
def t84517 : CertTree := (.advance 8 10 t123150)
theorem t84517_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,0,7,2,8] [] [] t84517 = true := by
  dsimp only [t84517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123150_ok]
  decide +kernel
def t84516 : CertTree := (.branch false t123146 [(2,t123147),(5,t123148),(9,t123149)])
theorem t84516_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,8,7,2,0] [] [] t84516 = true := by
  dsimp only [t84516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123146_ok,t123147_ok,t123148_ok,t123149_ok]
  decide +kernel
def t84515 : CertTree := (.branch false t123142 [(2,t123143),(6,t123144),(9,t123145)])
theorem t84515_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,0,7,2,0] [] [] t84515 = true := by
  dsimp only [t84515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123142_ok,t123143_ok,t123144_ok,t123145_ok]
  decide +kernel
def t84514 : CertTree := (.conflictDup 3 5 7 9)
theorem t84514_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,7,9,2,8] [] [] t84514 = true := by
  decide +kernel
def t84513 : CertTree := (.advance 8 10 t123141)
theorem t84513_ok : checkTreeNode 11 72 10 [1,3,0,5,6,9,7,0,2,8] [] [] t84513 = true := by
  dsimp only [t84513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123141_ok]
  decide +kernel
def t84512 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t84512_ok : checkTreeNode 11 72 10 [1,3,9,5,6,0,7,0,2,8] [] [] t84512 = true := by
  decide +kernel
def t84511 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t84511_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,7,0,2,8] [9] [] t84511 = true := by
  decide +kernel
def t84510 : CertTree := (.conflictDup 3 5 8 10)
theorem t84510_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,7,8,2,9] [] [] t84510 = true := by
  decide +kernel
def t84509 : CertTree := (.conflictDup 4 6 6 8)
theorem t84509_ok : checkTreeNode 11 72 10 [1,3,0,5,6,9,7,8,2,0] [] [] t84509 = true := by
  decide +kernel
def t84508 : CertTree := (.conflictDup 1 4 6 9)
theorem t84508_ok : checkTreeNode 11 72 10 [1,3,9,5,6,0,7,8,2,0] [] [] t84508 = true := by
  decide +kernel
def t84507 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t84507_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,7,8,2,0] [9] [] t84507 = true := by
  decide +kernel
def t84506 : CertTree := (.conflictDup 3 5 8 10)
theorem t84506_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,7,0,2,9] [] [] t84506 = true := by
  decide +kernel
def t84505 : CertTree := (.conflictDup 3 5 7 9)
theorem t84505_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,7,9,2,0] [] [] t84505 = true := by
  decide +kernel
def t84504 : CertTree := (.conflictDup 2 4 4 6)
theorem t84504_ok : checkTreeNode 11 72 10 [1,3,9,5,6,8,7,0,2,0] [] [] t84504 = true := by
  decide +kernel
def t84503 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84503_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,7,0,2,0] [9] [] t84503 = true := by
  decide +kernel
def t84502 : CertTree := (.conflictDup 3 5 7 9)
theorem t84502_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,9,2,8] [] [] t84502 = true := by
  decide +kernel
def t84501 : CertTree := (.advance 8 10 t123140)
theorem t84501_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,9,0,2,8] [] [] t84501 = true := by
  dsimp only [t84501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123140_ok]
  decide +kernel
def t84500 : CertTree := (.conflictDup 0 3 4 6)
theorem t84500_ok : checkTreeNode 11 72 10 [1,3,9,5,6,7,0,0,2,8] [] [] t84500 = true := by
  decide +kernel
def t84499 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t84499_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,0,2,8] [9] [] t84499 = true := by
  decide +kernel
def t84498 : CertTree := (.conflictDup 3 5 8 10)
theorem t84498_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,8,2,9] [] [] t84498 = true := by
  decide +kernel
def t84497 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84497_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,9,8,2,0] [] [] t84497 = true := by
  decide +kernel
def t84496 : CertTree := (.conflictDup 0 3 4 6)
theorem t84496_ok : checkTreeNode 11 72 10 [1,3,9,5,6,7,0,8,2,0] [] [] t84496 = true := by
  decide +kernel
def t84495 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t84495_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,8,2,0] [9] [] t84495 = true := by
  decide +kernel
def t84494 : CertTree := (.conflictDup 3 5 8 10)
theorem t84494_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,8,0,2,9] [] [] t84494 = true := by
  decide +kernel
def t84493 : CertTree := (.conflictDup 3 5 7 9)
theorem t84493_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,8,9,2,0] [] [] t84493 = true := by
  decide +kernel
def t84492 : CertTree := (.conflictDup 0 3 4 6)
theorem t84492_ok : checkTreeNode 11 72 10 [1,3,9,5,6,7,8,0,2,0] [] [] t84492 = true := by
  decide +kernel
def t84491 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84491_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,8,0,2,0] [9] [] t84491 = true := by
  decide +kernel
def t50531 : CertTree := (.advance 8 10 t84561)
theorem t50531_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,8,2,7] [] [] t50531 = true := by
  dsimp only [t50531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84561_ok]
  decide +kernel
def t50530 : CertTree := (.advance 8 10 t84560)
theorem t50530_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,6,0,2,7] [] [] t50530 = true := by
  dsimp only [t50530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84560_ok]
  decide +kernel
def t50529 : CertTree := (.advance 8 10 t84559)
theorem t50529_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,6,0,2,7] [] [] t50529 = true := by
  dsimp only [t50529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84559_ok]
  decide +kernel
def t50528 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t50528_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,6,0,2,7] [] [] t50528 = true := by
  decide +kernel
def t50527 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t50527_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,0,2,7] [8] [] t50527 = true := by
  decide +kernel
def t50526 : CertTree := (.advance 7 9 t84558)
theorem t50526_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,7,2,8] [] [] t50526 = true := by
  dsimp only [t50526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84558_ok]
  decide +kernel
def t50525 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50525_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,6,7,2,0] [] [] t50525 = true := by
  decide +kernel
def t50524 : CertTree := (.conflictDup 3 5 6 8)
theorem t50524_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,6,7,2,0] [] [] t50524 = true := by
  decide +kernel
def t50523 : CertTree := (.conflictDup 2 4 6 8)
theorem t50523_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,6,7,2,0] [] [] t50523 = true := by
  decide +kernel
def t50522 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t50522_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,7,2,0] [8] [] t50522 = true := by
  decide +kernel
def t50521 : CertTree := (.branch false t84554 [(2,t84555),(4,t84556),(7,t84557)])
theorem t50521_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,6,0,2,8] [] [] t50521 = true := by
  dsimp only [t50521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84554_ok,t84555_ok,t84556_ok,t84557_ok]
  decide +kernel
def t50520 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50520_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,6,8,2,0] [] [] t50520 = true := by
  decide +kernel
def t50519 : CertTree := (.conflictDup 3 5 5 7)
theorem t50519_ok : checkTreeNode 11 72 9 [1,3,0,5,8,7,6,0,2,0] [] [] t50519 = true := by
  decide +kernel
def t50518 : CertTree := (.conflictDup 2 4 5 7)
theorem t50518_ok : checkTreeNode 11 72 9 [1,3,8,5,0,7,6,0,2,0] [] [] t50518 = true := by
  decide +kernel
def t50517 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t50517_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,6,0,2,0] [8] [] t50517 = true := by
  decide +kernel
def t50516 : CertTree := (.branch false t84550 [(2,t84551),(5,t84552),(7,t84553)])
theorem t50516_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,6,0,2,8] [] [] t50516 = true := by
  dsimp only [t50516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84550_ok,t84551_ok,t84552_ok,t84553_ok]
  decide +kernel
def t50515 : CertTree := (.branch false t84546 [(2,t84547),(5,t84548),(9,t84549)])
theorem t50515_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,6,8,2,0] [] [] t50515 = true := by
  dsimp only [t50515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84546_ok,t84547_ok,t84548_ok,t84549_ok]
  decide +kernel
def t50514 : CertTree := (.branch false t84542 [(2,t84543),(7,t84544),(9,t84545)])
theorem t50514_ok : checkTreeNode 11 72 9 [1,3,0,5,7,8,6,0,2,0] [] [] t50514 = true := by
  dsimp only [t50514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84542_ok,t84543_ok,t84544_ok,t84545_ok]
  decide +kernel
def t50513 : CertTree := (.conflictDup 0 3 3 5)
theorem t50513_ok : checkTreeNode 11 72 9 [1,3,8,5,7,0,6,0,2,0] [] [] t50513 = true := by
  decide +kernel
def t50512 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50512_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,6,0,2,0] [8] [] t50512 = true := by
  decide +kernel
def t50511 : CertTree := (.advance 8 10 t84541)
theorem t50511_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,8,2,7] [] [] t50511 = true := by
  dsimp only [t50511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84541_ok]
  decide +kernel
def t50510 : CertTree := (.advance 8 10 t84540)
theorem t50510_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,8,0,2,7] [] [] t50510 = true := by
  dsimp only [t50510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84540_ok]
  decide +kernel
def t50509 : CertTree := (.advance 8 10 t84539)
theorem t50509_ok : checkTreeNode 11 72 9 [1,3,0,5,8,6,0,0,2,7] [] [] t50509 = true := by
  dsimp only [t50509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84539_ok]
  decide +kernel
def t50508 : CertTree := (.dual 10002 [(286,p 0x55528e61e3148),(1143,p 0x54f1ce61a2948),(1428,p 0x133c7398314a),(1143,p 0x113c7398314a)] [])
theorem t50508_ok : checkTreeNode 11 72 9 [1,3,8,5,0,6,0,0,2,7] [] [] t50508 = true := by
  decide +kernel
def t50507 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50507_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,0,2,7] [8] [] t50507 = true := by
  decide +kernel
def t50506 : CertTree := (.advance 7 9 t84538)
theorem t50506_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,7,2,8] [] [] t50506 = true := by
  dsimp only [t50506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84538_ok]
  decide +kernel
def t50505 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50505_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,8,7,2,0] [] [] t50505 = true := by
  decide +kernel
def t50504 : CertTree := (.advance 7 9 t84537)
theorem t50504_ok : checkTreeNode 11 72 9 [1,3,0,5,8,6,0,7,2,0] [] [] t50504 = true := by
  dsimp only [t50504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84537_ok]
  decide +kernel
def t50503 : CertTree := (.dual 5 [(1,p 0x15294914a41320e61a2948),(2,p 0xa528294a)] [])
theorem t50503_ok : checkTreeNode 11 72 9 [1,3,8,5,0,6,0,7,2,0] [] [] t50503 = true := by
  decide +kernel
def t50502 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t50502_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,7,2,0] [8] [] t50502 = true := by
  decide +kernel
def t50501 : CertTree := (.branch false t84533 [(2,t84534),(4,t84535),(7,t84536)])
theorem t50501_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,7,0,2,8] [] [] t50501 = true := by
  dsimp only [t50501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84533_ok,t84534_ok,t84535_ok,t84536_ok]
  decide +kernel
def t50500 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t50500_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,7,8,2,0] [] [] t50500 = true := by
  decide +kernel
def t50499 : CertTree := (.conflictDup 3 5 5 7)
theorem t50499_ok : checkTreeNode 11 72 9 [1,3,0,5,8,6,7,0,2,0] [] [] t50499 = true := by
  decide +kernel
def t50498 : CertTree := (.conflictDup 2 4 5 7)
theorem t50498_ok : checkTreeNode 11 72 9 [1,3,8,5,0,6,7,0,2,0] [] [] t50498 = true := by
  decide +kernel
def t50497 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t50497_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,7,0,2,0] [8] [] t50497 = true := by
  decide +kernel
def t50496 : CertTree := (.branch false t84529 [(2,t84530),(6,t84531),(7,t84532)])
theorem t50496_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,0,2,8] [] [] t50496 = true := by
  dsimp only [t50496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84529_ok,t84530_ok,t84531_ok,t84532_ok]
  decide +kernel
def t50495 : CertTree := (.branch false t84525 [(2,t84526),(6,t84527),(9,t84528)])
theorem t50495_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,8,2,0] [] [] t50495 = true := by
  dsimp only [t50495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84525_ok,t84526_ok,t84527_ok,t84528_ok]
  decide +kernel
def t50494 : CertTree := (.branch false t84521 [(2,t84522),(7,t84523),(9,t84524)])
theorem t50494_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,8,0,2,0] [] [] t50494 = true := by
  dsimp only [t50494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84521_ok,t84522_ok,t84523_ok,t84524_ok]
  decide +kernel
def t50493 : CertTree := (.conflictDup 2 4 4 6)
theorem t50493_ok : checkTreeNode 11 72 9 [1,3,8,5,7,6,0,0,2,0] [] [] t50493 = true := by
  decide +kernel
def t50492 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t50492_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,0,2,0] [8] [] t50492 = true := by
  decide +kernel
def t50491 : CertTree := (.advance 8 10 t84520)
theorem t50491_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,8,2,7] [] [] t50491 = true := by
  dsimp only [t50491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84520_ok]
  decide +kernel
def t50490 : CertTree := (.advance 8 10 t84519)
theorem t50490_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,8,0,2,7] [] [] t50490 = true := by
  dsimp only [t50490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84519_ok]
  decide +kernel
def t50489 : CertTree := (.advance 8 10 t84518)
theorem t50489_ok : checkTreeNode 11 72 9 [1,3,0,5,6,8,0,0,2,7] [] [] t50489 = true := by
  dsimp only [t50489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84518_ok]
  decide +kernel
def t50488 : CertTree := (.conflictDup 1 3 3 5)
theorem t50488_ok : checkTreeNode 11 72 9 [1,3,8,5,6,0,0,0,2,7] [] [] t50488 = true := by
  decide +kernel
def t50487 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t50487_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,0,2,7] [8] [] t50487 = true := by
  decide +kernel
def t50486 : CertTree := (.advance 7 9 t84517)
theorem t50486_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,7,2,8] [] [] t50486 = true := by
  dsimp only [t50486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84517_ok]
  decide +kernel
def t50485 : CertTree := (.advance 7 9 t84516)
theorem t50485_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,8,7,2,0] [] [] t50485 = true := by
  dsimp only [t50485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84516_ok]
  decide +kernel
def t50484 : CertTree := (.advance 7 9 t84515)
theorem t50484_ok : checkTreeNode 11 72 9 [1,3,0,5,6,8,0,7,2,0] [] [] t50484 = true := by
  dsimp only [t50484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84515_ok]
  decide +kernel
def t50483 : CertTree := (.conflictDup 1 3 3 5)
theorem t50483_ok : checkTreeNode 11 72 9 [1,3,8,5,6,0,0,7,2,0] [] [] t50483 = true := by
  decide +kernel
def t50482 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t50482_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,7,2,0] [8] [] t50482 = true := by
  decide +kernel
def t50481 : CertTree := (.branch false t84511 [(2,t84512),(5,t84513),(7,t84514)])
theorem t50481_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,7,0,2,8] [] [] t50481 = true := by
  dsimp only [t50481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84511_ok,t84512_ok,t84513_ok,t84514_ok]
  decide +kernel
def t50480 : CertTree := (.branch false t84507 [(2,t84508),(5,t84509),(9,t84510)])
theorem t50480_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,7,8,2,0] [] [] t50480 = true := by
  dsimp only [t50480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84507_ok,t84508_ok,t84509_ok,t84510_ok]
  decide +kernel
def t50479 : CertTree := (.branch false t84503 [(2,t84504),(7,t84505),(9,t84506)])
theorem t50479_ok : checkTreeNode 11 72 9 [1,3,0,5,6,8,7,0,2,0] [] [] t50479 = true := by
  dsimp only [t50479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84503_ok,t84504_ok,t84505_ok,t84506_ok]
  decide +kernel
def t50478 : CertTree := (.conflictDup 1 3 3 5)
theorem t50478_ok : checkTreeNode 11 72 9 [1,3,8,5,6,0,7,0,2,0] [] [] t50478 = true := by
  decide +kernel
def t50477 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50477_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,7,0,2,0] [8] [] t50477 = true := by
  decide +kernel
def t50476 : CertTree := (.branch false t84499 [(2,t84500),(6,t84501),(7,t84502)])
theorem t50476_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,0,2,8] [] [] t50476 = true := by
  dsimp only [t50476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84499_ok,t84500_ok,t84501_ok,t84502_ok]
  decide +kernel
def t50475 : CertTree := (.branch false t84495 [(2,t84496),(6,t84497),(9,t84498)])
theorem t50475_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,8,2,0] [] [] t50475 = true := by
  dsimp only [t50475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84495_ok,t84496_ok,t84497_ok,t84498_ok]
  decide +kernel
def t50474 : CertTree := (.branch false t84491 [(2,t84492),(7,t84493),(9,t84494)])
theorem t50474_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,8,0,2,0] [] [] t50474 = true := by
  dsimp only [t50474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84491_ok,t84492_ok,t84493_ok,t84494_ok]
  decide +kernel
def t50473 : CertTree := (.conflictDup 2 4 4 6)
theorem t50473_ok : checkTreeNode 11 72 9 [1,3,8,5,6,7,0,0,2,0] [] [] t50473 = true := by
  decide +kernel
def t50472 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t50472_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,0,2,0] [8] [] t50472 = true := by
  decide +kernel
def t25886 : CertTree := (.branch false t50527 [(2,t50528),(4,t50529),(5,t50530),(7,t50531)])
theorem t25886_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,0,2,7] [] [] t25886 = true := by
  dsimp only [t25886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50527_ok,t50528_ok,t50529_ok,t50530_ok,t50531_ok]
  decide +kernel
def t25885 : CertTree := (.branch false t50522 [(2,t50523),(4,t50524),(5,t50525),(9,t50526)])
theorem t25885_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,7,2,0] [] [] t25885 = true := by
  dsimp only [t25885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50522_ok,t50523_ok,t50524_ok,t50525_ok,t50526_ok]
  decide +kernel
def t25884 : CertTree := (.branch false t50517 [(2,t50518),(4,t50519),(7,t50520),(9,t50521)])
theorem t25884_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,6,0,2,0] [] [] t25884 = true := by
  dsimp only [t25884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50517_ok,t50518_ok,t50519_ok,t50520_ok,t50521_ok]
  decide +kernel
def t25883 : CertTree := (.branch false t50512 [(2,t50513),(5,t50514),(7,t50515),(9,t50516)])
theorem t25883_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,6,0,2,0] [] [] t25883 = true := by
  dsimp only [t25883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50512_ok,t50513_ok,t50514_ok,t50515_ok,t50516_ok]
  decide +kernel
def t25882 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t25882_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,6,0,2,0] [] [] t25882 = true := by
  decide +kernel
def t25881 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t25881_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,0,2,0] [7] [] t25881 = true := by
  decide +kernel
def t25880 : CertTree := (.branch false t50507 [(2,t50508),(4,t50509),(6,t50510),(7,t50511)])
theorem t25880_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,0,2,7] [] [] t25880 = true := by
  dsimp only [t25880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50507_ok,t50508_ok,t50509_ok,t50510_ok,t50511_ok]
  decide +kernel
def t25879 : CertTree := (.branch false t50502 [(2,t50503),(4,t50504),(6,t50505),(9,t50506)])
theorem t25879_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,7,2,0] [] [] t25879 = true := by
  dsimp only [t25879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50502_ok,t50503_ok,t50504_ok,t50505_ok,t50506_ok]
  decide +kernel
def t25878 : CertTree := (.branch false t50497 [(2,t50498),(4,t50499),(7,t50500),(9,t50501)])
theorem t25878_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,7,0,2,0] [] [] t25878 = true := by
  dsimp only [t25878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50497_ok,t50498_ok,t50499_ok,t50500_ok,t50501_ok]
  decide +kernel
def t25877 : CertTree := (.branch false t50492 [(2,t50493),(6,t50494),(7,t50495),(9,t50496)])
theorem t25877_ok : checkTreeNode 11 72 8 [1,3,0,5,7,6,0,0,2,0] [] [] t25877 = true := by
  dsimp only [t25877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50492_ok,t50493_ok,t50494_ok,t50495_ok,t50496_ok]
  decide +kernel
def t25876 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t25876_ok : checkTreeNode 11 72 8 [1,3,7,5,0,6,0,0,2,0] [] [] t25876 = true := by
  decide +kernel
def t25875 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t25875_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,0,2,0] [7] [] t25875 = true := by
  decide +kernel
def t25874 : CertTree := (.branch false t50487 [(2,t50488),(5,t50489),(6,t50490),(7,t50491)])
theorem t25874_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,0,2,7] [] [] t25874 = true := by
  dsimp only [t25874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50487_ok,t50488_ok,t50489_ok,t50490_ok,t50491_ok]
  decide +kernel
def t25873 : CertTree := (.branch false t50482 [(2,t50483),(5,t50484),(6,t50485),(9,t50486)])
theorem t25873_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,7,2,0] [] [] t25873 = true := by
  dsimp only [t25873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50482_ok,t50483_ok,t50484_ok,t50485_ok,t50486_ok]
  decide +kernel
def t25872 : CertTree := (.branch false t50477 [(2,t50478),(5,t50479),(7,t50480),(9,t50481)])
theorem t25872_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,7,0,2,0] [] [] t25872 = true := by
  dsimp only [t25872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50477_ok,t50478_ok,t50479_ok,t50480_ok,t50481_ok]
  decide +kernel
def t25871 : CertTree := (.branch false t50472 [(2,t50473),(6,t50474),(7,t50475),(9,t50476)])
theorem t25871_ok : checkTreeNode 11 72 8 [1,3,0,5,6,7,0,0,2,0] [] [] t25871 = true := by
  dsimp only [t25871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50472_ok,t50473_ok,t50474_ok,t50475_ok,t50476_ok]
  decide +kernel
def t25870 : CertTree := (.conflictDup 0 3 3 5)
theorem t25870_ok : checkTreeNode 11 72 8 [1,3,7,5,6,0,0,0,2,0] [] [] t25870 = true := by
  decide +kernel
def t25869 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t25869_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,0,2,0] [7] [] t25869 = true := by
  decide +kernel
def t10509 : CertTree := (.branch false t25881 [(2,t25882),(4,t25883),(5,t25884),(7,t25885),(9,t25886)])
theorem t10509_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,6,0,2,0] [] [] t10509 = true := by
  dsimp only [t10509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25881_ok,t25882_ok,t25883_ok,t25884_ok,t25885_ok,t25886_ok]
  decide +kernel
def t10508 : CertTree := (.branch false t25875 [(2,t25876),(4,t25877),(6,t25878),(7,t25879),(9,t25880)])
theorem t10508_ok : checkTreeNode 11 72 7 [1,3,0,5,0,6,0,0,2,0] [] [] t10508 = true := by
  dsimp only [t10508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25875_ok,t25876_ok,t25877_ok,t25878_ok,t25879_ok,t25880_ok]
  decide +kernel
def t10507 : CertTree := (.branch false t25869 [(2,t25870),(5,t25871),(6,t25872),(7,t25873),(9,t25874)])
theorem t10507_ok : checkTreeNode 11 72 7 [1,3,0,5,6,0,0,0,2,0] [] [] t10507 = true := by
  dsimp only [t10507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25869_ok,t25870_ok,t25871_ok,t25872_ok,t25873_ok,t25874_ok]
  decide +kernel
end Pure11L72
