import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203872 : CertTree := (.conflictDup 4 6 8 11)
theorem t203872_ok : checkTreeNode 12 85 15 [1,6,11,0,10,9,4,8,14,2,3] [] [] t203872 = true := by
  decide +kernel
def t203871 : CertTree := (.conflictDup 1 4 4 8)
theorem t203871_ok : checkTreeNode 12 85 15 [1,6,11,14,10,9,4,8,0,2,3] [] [] t203871 = true := by
  decide +kernel
def t203870 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203870_ok : checkTreeNode 12 85 15 [1,6,11,0,10,9,4,8,0,2,3] [14] [] t203870 = true := by
  decide +kernel
def t203869 : CertTree := (.conflictDup 1 3 8 10)
theorem t203869_ok : checkTreeNode 12 85 15 [1,6,10,0,11,9,4,8,14,2,3] [] [] t203869 = true := by
  decide +kernel
def t203868 : CertTree := (.conflictDup 2 4 4 7)
theorem t203868_ok : checkTreeNode 12 85 15 [1,6,10,14,11,9,4,8,0,2,3] [] [] t203868 = true := by
  decide +kernel
def t203867 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203867_ok : checkTreeNode 12 85 15 [1,6,10,0,11,9,4,8,0,2,3] [14] [] t203867 = true := by
  decide +kernel
def t203866 : CertTree := (.conflictDup 2 4 8 11)
theorem t203866_ok : checkTreeNode 12 85 15 [1,6,10,9,13,11,4,8,14,2,3] [] [] t203866 = true := by
  decide +kernel
def t203865 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203865_ok : checkTreeNode 12 85 15 [1,6,10,9,13,11,4,8,0,2,3] [14] [] t203865 = true := by
  decide +kernel
def t191997 : CertTree := (.conflictDup 0 3 8 10)
theorem t191997_ok : checkTreeNode 12 85 14 [1,6,8,9,11,10,12,4,13,2,3] [] [] t191997 = true := by
  decide +kernel
def t191996 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t191996_ok : checkTreeNode 12 85 14 [1,6,8,9,11,10,12,4,0,2,3] [13] [] t191996 = true := by
  decide +kernel
def t191765 : CertTree := (.branch false t203870 [(3,t203871),(8,t203872)])
theorem t191765_ok : checkTreeNode 12 85 14 [1,6,11,0,10,9,4,8,0,2,3] [] [] t191765 = true := by
  dsimp only [t191765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203870_ok,t203871_ok,t203872_ok]
  decide +kernel
def t191764 : CertTree := (.branch false t203867 [(3,t203868),(8,t203869)])
theorem t191764_ok : checkTreeNode 12 85 14 [1,6,10,0,11,9,4,8,0,2,3] [] [] t191764 = true := by
  dsimp only [t191764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203867_ok,t203868_ok,t203869_ok]
  decide +kernel
def t191763 : CertTree := (.conflictDup 4 7 7 10)
theorem t191763_ok : checkTreeNode 12 85 14 [1,6,0,11,9,10,4,8,13,2,3] [] [] t191763 = true := by
  decide +kernel
def t191762 : CertTree := (.conflictDup 0 4 4 8)
theorem t191762_ok : checkTreeNode 12 85 14 [1,6,13,11,9,10,4,8,0,2,3] [] [] t191762 = true := by
  decide +kernel
def t191761 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191761_ok : checkTreeNode 12 85 14 [1,6,0,11,9,10,4,8,0,2,3] [13] [] t191761 = true := by
  decide +kernel
def t191760 : CertTree := (.conflictDup 0 3 8 11)
theorem t191760_ok : checkTreeNode 12 85 14 [1,6,11,0,9,10,4,8,13,2,3] [] [] t191760 = true := by
  decide +kernel
def t191759 : CertTree := (.conflictDup 3 5 5 8)
theorem t191759_ok : checkTreeNode 12 85 14 [1,6,11,13,9,10,4,8,0,2,3] [] [] t191759 = true := by
  decide +kernel
def t191758 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191758_ok : checkTreeNode 12 85 14 [1,6,11,0,9,10,4,8,0,2,3] [13] [] t191758 = true := by
  decide +kernel
def t191757 : CertTree := (.conflictDup 5 7 8 10)
theorem t191757_ok : checkTreeNode 12 85 14 [1,6,0,10,9,11,4,8,13,2,3] [] [] t191757 = true := by
  decide +kernel
def t191756 : CertTree := (.conflictDup 2 4 5 8)
theorem t191756_ok : checkTreeNode 12 85 14 [1,6,13,10,9,11,4,8,0,2,3] [] [] t191756 = true := by
  decide +kernel
def t191755 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191755_ok : checkTreeNode 12 85 14 [1,6,0,10,9,11,4,8,0,2,3] [13] [] t191755 = true := by
  decide +kernel
def t191754 : CertTree := (.conflictDup 0 3 8 11)
theorem t191754_ok : checkTreeNode 12 85 14 [1,6,11,10,9,0,4,8,13,2,3] [] [] t191754 = true := by
  decide +kernel
def t191753 : CertTree := (.conflictDup 1 3 5 7)
theorem t191753_ok : checkTreeNode 12 85 14 [1,6,11,10,9,13,4,8,0,2,3] [] [] t191753 = true := by
  decide +kernel
def t191752 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191752_ok : checkTreeNode 12 85 14 [1,6,11,10,9,0,4,8,0,2,3] [13] [] t191752 = true := by
  decide +kernel
def t191751 : CertTree := (.conflictDup 5 7 8 10)
theorem t191751_ok : checkTreeNode 12 85 14 [1,6,10,0,9,11,4,8,13,2,3] [] [] t191751 = true := by
  decide +kernel
def t191750 : CertTree := (.conflictDup 2 4 5 8)
theorem t191750_ok : checkTreeNode 12 85 14 [1,6,10,13,9,11,4,8,0,2,3] [] [] t191750 = true := by
  decide +kernel
def t191749 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191749_ok : checkTreeNode 12 85 14 [1,6,10,0,9,11,4,8,0,2,3] [13] [] t191749 = true := by
  decide +kernel
def t191748 : CertTree := (.conflictDup 2 4 7 9)
theorem t191748_ok : checkTreeNode 12 85 14 [1,6,10,11,9,0,4,8,13,2,3] [] [] t191748 = true := by
  decide +kernel
def t191747 : CertTree := (.conflictDup 0 3 5 7)
theorem t191747_ok : checkTreeNode 12 85 14 [1,6,10,11,9,13,4,8,0,2,3] [] [] t191747 = true := by
  decide +kernel
def t191746 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191746_ok : checkTreeNode 12 85 14 [1,6,10,11,9,0,4,8,0,2,3] [13] [] t191746 = true := by
  decide +kernel
def t191745 : CertTree := (.conflictDup 4 6 7 9)
theorem t191745_ok : checkTreeNode 12 85 14 [1,6,0,9,11,10,4,8,13,2,3] [] [] t191745 = true := by
  decide +kernel
def t191744 : CertTree := (.conflictDup 2 4 5 8)
theorem t191744_ok : checkTreeNode 12 85 14 [1,6,13,9,11,10,4,8,0,2,3] [] [] t191744 = true := by
  decide +kernel
def t191743 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191743_ok : checkTreeNode 12 85 14 [1,6,0,9,11,10,4,8,0,2,3] [13] [] t191743 = true := by
  decide +kernel
def t191742 : CertTree := (.conflictDup 0 3 8 11)
theorem t191742_ok : checkTreeNode 12 85 14 [1,6,11,9,0,10,4,8,13,2,3] [] [] t191742 = true := by
  decide +kernel
def t191741 : CertTree := (.conflictDup 3 5 5 8)
theorem t191741_ok : checkTreeNode 12 85 14 [1,6,11,9,13,10,4,8,0,2,3] [] [] t191741 = true := by
  decide +kernel
def t191740 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191740_ok : checkTreeNode 12 85 14 [1,6,11,9,0,10,4,8,0,2,3] [13] [] t191740 = true := by
  decide +kernel
def t191739 : CertTree := (.conflictDup 5 7 8 10)
theorem t191739_ok : checkTreeNode 12 85 14 [1,6,0,9,10,11,4,8,13,2,3] [] [] t191739 = true := by
  decide +kernel
def t191738 : CertTree := (.conflictDup 1 3 3 5)
theorem t191738_ok : checkTreeNode 12 85 14 [1,6,13,9,10,11,4,8,0,2,3] [] [] t191738 = true := by
  decide +kernel
def t191737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191737_ok : checkTreeNode 12 85 14 [1,6,0,9,10,11,4,8,0,2,3] [13] [] t191737 = true := by
  decide +kernel
def t191736 : CertTree := (.conflictDup 0 3 8 11)
theorem t191736_ok : checkTreeNode 12 85 14 [1,6,11,9,10,0,4,8,13,2,3] [] [] t191736 = true := by
  decide +kernel
def t191735 : CertTree := (.conflictDup 1 3 5 7)
theorem t191735_ok : checkTreeNode 12 85 14 [1,6,11,9,10,13,4,8,0,2,3] [] [] t191735 = true := by
  decide +kernel
def t191734 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191734_ok : checkTreeNode 12 85 14 [1,6,11,9,10,0,4,8,0,2,3] [13] [] t191734 = true := by
  decide +kernel
def t191733 : CertTree := (.conflictDup 5 7 8 10)
theorem t191733_ok : checkTreeNode 12 85 14 [1,6,10,9,0,11,4,8,13,2,3] [] [] t191733 = true := by
  decide +kernel
def t191732 : CertTree := (.branch false t203865 [(8,t203866)])
theorem t191732_ok : checkTreeNode 12 85 14 [1,6,10,9,13,11,4,8,0,2,3] [] [] t191732 = true := by
  dsimp only [t191732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203865_ok,t203866_ok]
  decide +kernel
def t191731 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191731_ok : checkTreeNode 12 85 14 [1,6,10,9,0,11,4,8,0,2,3] [13] [] t191731 = true := by
  decide +kernel
def t191730 : CertTree := (.conflictDup 0 4 7 11)
theorem t191730_ok : checkTreeNode 12 85 14 [1,6,10,9,11,0,4,8,13,2,3] [] [] t191730 = true := by
  decide +kernel
def t191729 : CertTree := (.conflictDup 1 4 5 8)
theorem t191729_ok : checkTreeNode 12 85 14 [1,6,10,9,11,13,4,8,0,2,3] [] [] t191729 = true := by
  decide +kernel
def t191728 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191728_ok : checkTreeNode 12 85 14 [1,6,10,9,11,0,4,8,0,2,3] [13] [] t191728 = true := by
  decide +kernel
def t191727 : CertTree := (.conflictDup 1 3 8 10)
theorem t191727_ok : checkTreeNode 12 85 14 [1,6,9,0,11,10,4,8,13,2,3] [] [] t191727 = true := by
  decide +kernel
def t191726 : CertTree := (.conflictDup 2 4 5 8)
theorem t191726_ok : checkTreeNode 12 85 14 [1,6,9,13,11,10,4,8,0,2,3] [] [] t191726 = true := by
  decide +kernel
def t191725 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191725_ok : checkTreeNode 12 85 14 [1,6,9,0,11,10,4,8,0,2,3] [13] [] t191725 = true := by
  decide +kernel
def t191724 : CertTree := (.conflictDup 1 3 8 10)
theorem t191724_ok : checkTreeNode 12 85 14 [1,6,9,11,0,10,4,8,13,2,3] [] [] t191724 = true := by
  decide +kernel
def t191723 : CertTree := (.conflictDup 0 4 4 7)
theorem t191723_ok : checkTreeNode 12 85 14 [1,6,9,11,13,10,4,8,0,2,3] [] [] t191723 = true := by
  decide +kernel
def t191722 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191722_ok : checkTreeNode 12 85 14 [1,6,9,11,0,10,4,8,0,2,3] [13] [] t191722 = true := by
  decide +kernel
def t191721 : CertTree := (.conflictDup 1 3 8 10)
theorem t191721_ok : checkTreeNode 12 85 14 [1,6,9,11,10,0,4,8,13,2,3] [] [] t191721 = true := by
  decide +kernel
def t191720 : CertTree := (.conflictDup 0 4 4 7)
theorem t191720_ok : checkTreeNode 12 85 14 [1,6,9,11,10,13,4,8,0,2,3] [] [] t191720 = true := by
  decide +kernel
def t191719 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191719_ok : checkTreeNode 12 85 14 [1,6,9,11,10,0,4,8,0,2,3] [13] [] t191719 = true := by
  decide +kernel
def t191718 : CertTree := (.conflictDup 1 3 8 10)
theorem t191718_ok : checkTreeNode 12 85 14 [1,6,9,10,11,0,4,8,13,2,3] [] [] t191718 = true := by
  decide +kernel
def t191717 : CertTree := (.conflictDup 1 4 5 8)
theorem t191717_ok : checkTreeNode 12 85 14 [1,6,9,10,11,13,4,8,0,2,3] [] [] t191717 = true := by
  decide +kernel
def t191716 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191716_ok : checkTreeNode 12 85 14 [1,6,9,10,11,0,4,8,0,2,3] [13] [] t191716 = true := by
  decide +kernel
def t167932 : CertTree := (.conflictDup 4 6 7 11)
theorem t167932_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,9,4,12,2,3] [] [] t167932 = true := by
  decide +kernel
def t167931 : CertTree := (.conflictDup 2 4 5 7)
theorem t167931_ok : checkTreeNode 12 85 13 [1,6,12,8,10,11,9,4,0,2,3] [] [] t167931 = true := by
  decide +kernel
def t167930 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167930_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,9,4,0,2,3] [12] [] t167930 = true := by
  decide +kernel
def t167929 : CertTree := (.conflictDup 0 3 8 11)
theorem t167929_ok : checkTreeNode 12 85 13 [1,6,10,8,11,0,9,4,12,2,3] [] [] t167929 = true := by
  decide +kernel
def t167928 : CertTree := (.conflictDup 0 4 5 8)
theorem t167928_ok : checkTreeNode 12 85 13 [1,6,10,8,11,12,9,4,0,2,3] [] [] t167928 = true := by
  decide +kernel
def t167927 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167927_ok : checkTreeNode 12 85 13 [1,6,10,8,11,0,9,4,0,2,3] [12] [] t167927 = true := by
  decide +kernel
def t167926 : CertTree := (.conflictDup 6 8 8 11)
theorem t167926_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,12,4,11,2,3] [] [] t167926 = true := by
  decide +kernel
def t167925 : CertTree := (.conflictDup 2 4 7 11)
theorem t167925_ok : checkTreeNode 12 85 13 [1,6,12,8,10,9,0,4,11,2,3] [] [] t167925 = true := by
  decide +kernel
def t167924 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167924_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,0,4,11,2,3] [12] [] t167924 = true := by
  decide +kernel
def t167923 : CertTree := (.conflictDup 3 5 7 10)
theorem t167923_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,11,4,12,2,3] [] [] t167923 = true := by
  decide +kernel
def t167922 : CertTree := (.conflictDup 2 4 5 7)
theorem t167922_ok : checkTreeNode 12 85 13 [1,6,12,8,10,9,11,4,0,2,3] [] [] t167922 = true := by
  decide +kernel
def t167921 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167921_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,11,4,0,2,3] [12] [] t167921 = true := by
  decide +kernel
def t167920 : CertTree := (.conflictDup 0 3 8 11)
theorem t167920_ok : checkTreeNode 12 85 13 [1,6,10,8,11,9,0,4,12,2,3] [] [] t167920 = true := by
  decide +kernel
def t167919 : CertTree := (.conflictDup 1 3 6 8)
theorem t167919_ok : checkTreeNode 12 85 13 [1,6,10,8,11,9,12,4,0,2,3] [] [] t167919 = true := by
  decide +kernel
def t167918 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167918_ok : checkTreeNode 12 85 13 [1,6,10,8,11,9,0,4,0,2,3] [12] [] t167918 = true := by
  decide +kernel
def t167917 : CertTree := (.conflictDup 3 5 8 11)
theorem t167917_ok : checkTreeNode 12 85 13 [1,6,0,8,9,11,10,4,12,2,3] [] [] t167917 = true := by
  decide +kernel
def t167916 : CertTree := (.conflictDup 2 4 4 6)
theorem t167916_ok : checkTreeNode 12 85 13 [1,6,12,8,9,11,10,4,0,2,3] [] [] t167916 = true := by
  decide +kernel
def t167915 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167915_ok : checkTreeNode 12 85 13 [1,6,0,8,9,11,10,4,0,2,3] [12] [] t167915 = true := by
  decide +kernel
def t167914 : CertTree := (.conflictDup 3 5 8 11)
theorem t167914_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,11,4,12,2,3] [] [] t167914 = true := by
  decide +kernel
def t167913 : CertTree := (.conflictDup 0 3 4 6)
theorem t167913_ok : checkTreeNode 12 85 13 [1,6,12,8,9,10,11,4,0,2,3] [] [] t167913 = true := by
  decide +kernel
def t167912 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167912_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,11,4,0,2,3] [12] [] t167912 = true := by
  decide +kernel
def t167911 : CertTree := (.conflictDup 2 4 8 11)
theorem t167911_ok : checkTreeNode 12 85 13 [1,6,9,8,0,11,10,4,12,2,3] [] [] t167911 = true := by
  decide +kernel
def t167910 : CertTree := (.conflictDup 1 4 4 6)
theorem t167910_ok : checkTreeNode 12 85 13 [1,6,9,8,12,11,10,4,0,2,3] [] [] t167910 = true := by
  decide +kernel
def t167909 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167909_ok : checkTreeNode 12 85 13 [1,6,9,8,0,11,10,4,0,2,3] [12] [] t167909 = true := by
  decide +kernel
def t167908 : CertTree := (.conflictDup 2 4 8 11)
theorem t167908_ok : checkTreeNode 12 85 13 [1,6,9,8,11,0,10,4,12,2,3] [] [] t167908 = true := by
  decide +kernel
def t167907 : CertTree := (.conflictDup 1 4 4 6)
theorem t167907_ok : checkTreeNode 12 85 13 [1,6,9,8,11,12,10,4,0,2,3] [] [] t167907 = true := by
  decide +kernel
def t167906 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167906_ok : checkTreeNode 12 85 13 [1,6,9,8,11,0,10,4,0,2,3] [12] [] t167906 = true := by
  decide +kernel
def t167905 : CertTree := (.conflictDup 2 4 8 11)
theorem t167905_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,0,4,12,2,3] [] [] t167905 = true := by
  decide +kernel
def t167904 : CertTree := (.conflictDup 0 3 6 8)
theorem t167904_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,12,4,0,2,3] [] [] t167904 = true := by
  decide +kernel
def t167903 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167903_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,0,4,0,2,3] [12] [] t167903 = true := by
  decide +kernel
def t167902 : CertTree := (.conflictDup 2 4 8 11)
theorem t167902_ok : checkTreeNode 12 85 13 [1,6,9,8,10,11,0,4,12,2,3] [] [] t167902 = true := by
  decide +kernel
def t167901 : CertTree := (.conflictDup 0 3 6 8)
theorem t167901_ok : checkTreeNode 12 85 13 [1,6,9,8,10,11,12,4,0,2,3] [] [] t167901 = true := by
  decide +kernel
def t167900 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167900_ok : checkTreeNode 12 85 13 [1,6,9,8,10,11,0,4,0,2,3] [12] [] t167900 = true := by
  decide +kernel
def t167899 : CertTree := (.conflictDup 1 3 8 10)
theorem t167899_ok : checkTreeNode 12 85 13 [1,6,8,0,11,10,9,4,12,2,3] [] [] t167899 = true := by
  decide +kernel
def t167898 : CertTree := (.conflictDup 3 5 5 8)
theorem t167898_ok : checkTreeNode 12 85 13 [1,6,8,12,11,10,9,4,0,2,3] [] [] t167898 = true := by
  decide +kernel
def t167897 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167897_ok : checkTreeNode 12 85 13 [1,6,8,0,11,10,9,4,0,2,3] [12] [] t167897 = true := by
  decide +kernel
def t167896 : CertTree := (.conflictDup 1 3 8 10)
theorem t167896_ok : checkTreeNode 12 85 13 [1,6,8,0,10,11,9,4,12,2,3] [] [] t167896 = true := by
  decide +kernel
def t167895 : CertTree := (.conflictDup 2 4 5 7)
theorem t167895_ok : checkTreeNode 12 85 13 [1,6,8,12,10,11,9,4,0,2,3] [] [] t167895 = true := by
  decide +kernel
def t167894 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167894_ok : checkTreeNode 12 85 13 [1,6,8,0,10,11,9,4,0,2,3] [12] [] t167894 = true := by
  decide +kernel
def t167893 : CertTree := (.conflictDup 1 3 8 10)
theorem t167893_ok : checkTreeNode 12 85 13 [1,6,8,11,10,0,9,4,12,2,3] [] [] t167893 = true := by
  decide +kernel
def t167892 : CertTree := (.conflictDup 1 4 5 8)
theorem t167892_ok : checkTreeNode 12 85 13 [1,6,8,11,10,12,9,4,0,2,3] [] [] t167892 = true := by
  decide +kernel
def t167891 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167891_ok : checkTreeNode 12 85 13 [1,6,8,11,10,0,9,4,0,2,3] [12] [] t167891 = true := by
  decide +kernel
def t167890 : CertTree := (.conflictDup 1 3 8 10)
theorem t167890_ok : checkTreeNode 12 85 13 [1,6,8,10,11,0,9,4,12,2,3] [] [] t167890 = true := by
  decide +kernel
def t167889 : CertTree := (.conflictDup 0 4 5 8)
theorem t167889_ok : checkTreeNode 12 85 13 [1,6,8,10,11,12,9,4,0,2,3] [] [] t167889 = true := by
  decide +kernel
def t167888 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167888_ok : checkTreeNode 12 85 13 [1,6,8,10,11,0,9,4,0,2,3] [12] [] t167888 = true := by
  decide +kernel
def t167887 : CertTree := (.conflictDup 1 3 8 10)
theorem t167887_ok : checkTreeNode 12 85 13 [1,6,8,10,11,9,0,4,12,2,3] [] [] t167887 = true := by
  decide +kernel
def t167886 : CertTree := (.conflictDup 0 4 5 8)
theorem t167886_ok : checkTreeNode 12 85 13 [1,6,8,10,11,9,12,4,0,2,3] [] [] t167886 = true := by
  decide +kernel
def t167885 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167885_ok : checkTreeNode 12 85 13 [1,6,8,10,11,9,0,4,0,2,3] [12] [] t167885 = true := by
  decide +kernel
def t167884 : CertTree := (.conflictDup 1 3 8 10)
theorem t167884_ok : checkTreeNode 12 85 13 [1,6,8,10,9,11,0,4,12,2,3] [] [] t167884 = true := by
  decide +kernel
def t167883 : CertTree := (.conflictDup 2 5 5 8)
theorem t167883_ok : checkTreeNode 12 85 13 [1,6,8,10,9,11,12,4,0,2,3] [] [] t167883 = true := by
  decide +kernel
def t167882 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167882_ok : checkTreeNode 12 85 13 [1,6,8,10,9,11,0,4,0,2,3] [12] [] t167882 = true := by
  decide +kernel
def t167881 : CertTree := (.conflictDup 2 4 8 11)
theorem t167881_ok : checkTreeNode 12 85 13 [1,6,8,9,11,10,0,4,12,2,3] [] [] t167881 = true := by
  decide +kernel
def t167880 : CertTree := (.branch false t191996 [(8,t191997)])
theorem t167880_ok : checkTreeNode 12 85 13 [1,6,8,9,11,10,12,4,0,2,3] [] [] t167880 = true := by
  dsimp only [t167880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191996_ok,t191997_ok]
  decide +kernel
def t167879 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167879_ok : checkTreeNode 12 85 13 [1,6,8,9,11,10,0,4,0,2,3] [12] [] t167879 = true := by
  decide +kernel
def t167878 : CertTree := (.conflictDup 2 4 8 11)
theorem t167878_ok : checkTreeNode 12 85 13 [1,6,8,9,10,11,0,4,12,2,3] [] [] t167878 = true := by
  decide +kernel
def t167877 : CertTree := (.conflictDup 2 5 5 8)
theorem t167877_ok : checkTreeNode 12 85 13 [1,6,8,9,10,11,12,4,0,2,3] [] [] t167877 = true := by
  decide +kernel
def t167876 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167876_ok : checkTreeNode 12 85 13 [1,6,8,9,10,11,0,4,0,2,3] [12] [] t167876 = true := by
  decide +kernel
def t167472 : CertTree := (.advance 5 7 t191765)
theorem t167472_ok : checkTreeNode 12 85 13 [1,6,11,0,10,9,4,8,0,2,3] [] [] t167472 = true := by
  dsimp only [t167472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191765_ok]
  decide +kernel
def t167471 : CertTree := (.advance 5 7 t191764)
theorem t167471_ok : checkTreeNode 12 85 13 [1,6,10,0,11,9,4,8,0,2,3] [] [] t167471 = true := by
  dsimp only [t167471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191764_ok]
  decide +kernel
def t167470 : CertTree := (.branch false t191761 [(2,t191762),(8,t191763)])
theorem t167470_ok : checkTreeNode 12 85 13 [1,6,0,11,9,10,4,8,0,2,3] [] [] t167470 = true := by
  dsimp only [t167470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191761_ok,t191762_ok,t191763_ok]
  decide +kernel
def t167469 : CertTree := (.branch false t191758 [(3,t191759),(8,t191760)])
theorem t167469_ok : checkTreeNode 12 85 13 [1,6,11,0,9,10,4,8,0,2,3] [] [] t167469 = true := by
  dsimp only [t167469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191758_ok,t191759_ok,t191760_ok]
  decide +kernel
def t167468 : CertTree := (.branch false t191755 [(2,t191756),(8,t191757)])
theorem t167468_ok : checkTreeNode 12 85 13 [1,6,0,10,9,11,4,8,0,2,3] [] [] t167468 = true := by
  dsimp only [t167468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191755_ok,t191756_ok,t191757_ok]
  decide +kernel
def t167467 : CertTree := (.branch false t191752 [(5,t191753),(8,t191754)])
theorem t167467_ok : checkTreeNode 12 85 13 [1,6,11,10,9,0,4,8,0,2,3] [] [] t167467 = true := by
  dsimp only [t167467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191752_ok,t191753_ok,t191754_ok]
  decide +kernel
def t167466 : CertTree := (.branch false t191749 [(3,t191750),(8,t191751)])
theorem t167466_ok : checkTreeNode 12 85 13 [1,6,10,0,9,11,4,8,0,2,3] [] [] t167466 = true := by
  dsimp only [t167466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191749_ok,t191750_ok,t191751_ok]
  decide +kernel
def t167465 : CertTree := (.branch false t191746 [(5,t191747),(8,t191748)])
theorem t167465_ok : checkTreeNode 12 85 13 [1,6,10,11,9,0,4,8,0,2,3] [] [] t167465 = true := by
  dsimp only [t167465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191746_ok,t191747_ok,t191748_ok]
  decide +kernel
def t167464 : CertTree := (.branch false t191743 [(2,t191744),(8,t191745)])
theorem t167464_ok : checkTreeNode 12 85 13 [1,6,0,9,11,10,4,8,0,2,3] [] [] t167464 = true := by
  dsimp only [t167464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191743_ok,t191744_ok,t191745_ok]
  decide +kernel
def t167463 : CertTree := (.branch false t191740 [(4,t191741),(8,t191742)])
theorem t167463_ok : checkTreeNode 12 85 13 [1,6,11,9,0,10,4,8,0,2,3] [] [] t167463 = true := by
  dsimp only [t167463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191740_ok,t191741_ok,t191742_ok]
  decide +kernel
def t167462 : CertTree := (.branch false t191737 [(2,t191738),(8,t191739)])
theorem t167462_ok : checkTreeNode 12 85 13 [1,6,0,9,10,11,4,8,0,2,3] [] [] t167462 = true := by
  dsimp only [t167462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191737_ok,t191738_ok,t191739_ok]
  decide +kernel
def t167461 : CertTree := (.branch false t191734 [(5,t191735),(8,t191736)])
theorem t167461_ok : checkTreeNode 12 85 13 [1,6,11,9,10,0,4,8,0,2,3] [] [] t167461 = true := by
  dsimp only [t167461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191734_ok,t191735_ok,t191736_ok]
  decide +kernel
def t167460 : CertTree := (.branch false t191731 [(4,t191732),(8,t191733)])
theorem t167460_ok : checkTreeNode 12 85 13 [1,6,10,9,0,11,4,8,0,2,3] [] [] t167460 = true := by
  dsimp only [t167460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191731_ok,t191732_ok,t191733_ok]
  decide +kernel
def t167459 : CertTree := (.branch false t191728 [(5,t191729),(8,t191730)])
theorem t167459_ok : checkTreeNode 12 85 13 [1,6,10,9,11,0,4,8,0,2,3] [] [] t167459 = true := by
  dsimp only [t167459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191728_ok,t191729_ok,t191730_ok]
  decide +kernel
def t167458 : CertTree := (.branch false t191725 [(3,t191726),(8,t191727)])
theorem t167458_ok : checkTreeNode 12 85 13 [1,6,9,0,11,10,4,8,0,2,3] [] [] t167458 = true := by
  dsimp only [t167458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191725_ok,t191726_ok,t191727_ok]
  decide +kernel
def t167457 : CertTree := (.branch false t191722 [(4,t191723),(8,t191724)])
theorem t167457_ok : checkTreeNode 12 85 13 [1,6,9,11,0,10,4,8,0,2,3] [] [] t167457 = true := by
  dsimp only [t167457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191722_ok,t191723_ok,t191724_ok]
  decide +kernel
def t167456 : CertTree := (.branch false t191719 [(5,t191720),(8,t191721)])
theorem t167456_ok : checkTreeNode 12 85 13 [1,6,9,11,10,0,4,8,0,2,3] [] [] t167456 = true := by
  dsimp only [t167456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191719_ok,t191720_ok,t191721_ok]
  decide +kernel
def t167455 : CertTree := (.branch false t191716 [(5,t191717),(8,t191718)])
theorem t167455_ok : checkTreeNode 12 85 13 [1,6,9,10,11,0,4,8,0,2,3] [] [] t167455 = true := by
  dsimp only [t167455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191716_ok,t191717_ok,t191718_ok]
  decide +kernel
def t132288 : CertTree := (.conflictDup 6 8 8 10)
theorem t132288_ok : checkTreeNode 12 85 12 [1,6,0,8,0,10,9,4,11,2,3] [] [] t132288 = true := by
  decide +kernel
def t132287 : CertTree := (.conflictDup 3 5 5 7)
theorem t132287_ok : checkTreeNode 12 85 12 [1,6,0,8,11,10,9,4,0,2,3] [] [] t132287 = true := by
  decide +kernel
def t132286 : CertTree := (.conflictDup 2 4 5 7)
theorem t132286_ok : checkTreeNode 12 85 12 [1,6,11,8,0,10,9,4,0,2,3] [] [] t132286 = true := by
  decide +kernel
def t132285 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132285_ok : checkTreeNode 12 85 12 [1,6,0,8,0,10,9,4,0,2,3] [11] [] t132285 = true := by
  decide +kernel
def t132284 : CertTree := (.conflictDup 6 8 8 10)
theorem t132284_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,9,4,11,2,3] [] [] t132284 = true := by
  decide +kernel
def t132283 : CertTree := (.branch false t167930 [(2,t167931),(8,t167932)])
theorem t132283_ok : checkTreeNode 12 85 12 [1,6,0,8,10,11,9,4,0,2,3] [] [] t132283 = true := by
  dsimp only [t132283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167930_ok,t167931_ok,t167932_ok]
  decide +kernel
def t132282 : CertTree := (.conflictDup 0 3 3 5)
theorem t132282_ok : checkTreeNode 12 85 12 [1,6,11,8,10,0,9,4,0,2,3] [] [] t132282 = true := by
  decide +kernel
def t132281 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132281_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,9,4,0,2,3] [11] [] t132281 = true := by
  decide +kernel
def t132280 : CertTree := (.conflictDup 1 3 8 11)
theorem t132280_ok : checkTreeNode 12 85 12 [1,6,10,8,0,0,9,4,11,2,3] [] [] t132280 = true := by
  decide +kernel
def t132279 : CertTree := (.conflictDup 1 4 5 8)
theorem t132279_ok : checkTreeNode 12 85 12 [1,6,10,8,0,11,9,4,0,2,3] [] [] t132279 = true := by
  decide +kernel
def t132278 : CertTree := (.branch false t167927 [(5,t167928),(8,t167929)])
theorem t132278_ok : checkTreeNode 12 85 12 [1,6,10,8,11,0,9,4,0,2,3] [] [] t132278 = true := by
  dsimp only [t132278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167927_ok,t167928_ok,t167929_ok]
  decide +kernel
def t132277 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132277_ok : checkTreeNode 12 85 12 [1,6,10,8,0,0,9,4,0,2,3] [11] [] t132277 = true := by
  decide +kernel
def t132276 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132276_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,10,4,11,2,3] [] [] t132276 = true := by
  decide +kernel
def t132275 : CertTree := (.conflictDup 3 5 5 7)
theorem t132275_ok : checkTreeNode 12 85 12 [1,6,0,8,11,9,10,4,0,2,3] [] [] t132275 = true := by
  decide +kernel
def t132274 : CertTree := (.conflictDup 2 4 5 7)
theorem t132274_ok : checkTreeNode 12 85 12 [1,6,11,8,0,9,10,4,0,2,3] [] [] t132274 = true := by
  decide +kernel
def t132273 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132273_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,10,4,0,2,3] [11] [] t132273 = true := by
  decide +kernel
def t132272 : CertTree := (.branch false t167924 [(2,t167925),(6,t167926)])
theorem t132272_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,0,4,11,2,3] [] [] t132272 = true := by
  dsimp only [t132272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167924_ok,t167925_ok,t167926_ok]
  decide +kernel
def t132271 : CertTree := (.branch false t167921 [(2,t167922),(8,t167923)])
theorem t132271_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,11,4,0,2,3] [] [] t132271 = true := by
  dsimp only [t132271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167921_ok,t167922_ok,t167923_ok]
  decide +kernel
def t132270 : CertTree := (.conflictDup 2 4 4 6)
theorem t132270_ok : checkTreeNode 12 85 12 [1,6,11,8,10,9,0,4,0,2,3] [] [] t132270 = true := by
  decide +kernel
def t132269 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132269_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,0,4,0,2,3] [11] [] t132269 = true := by
  decide +kernel
def t132268 : CertTree := (.conflictDup 1 3 8 11)
theorem t132268_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,0,4,11,2,3] [] [] t132268 = true := by
  decide +kernel
def t132267 : CertTree := (.conflictDup 1 4 5 8)
theorem t132267_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,11,4,0,2,3] [] [] t132267 = true := by
  decide +kernel
def t132266 : CertTree := (.branch false t167918 [(6,t167919),(8,t167920)])
theorem t132266_ok : checkTreeNode 12 85 12 [1,6,10,8,11,9,0,4,0,2,3] [] [] t132266 = true := by
  dsimp only [t132266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167918_ok,t167919_ok,t167920_ok]
  decide +kernel
def t132265 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132265_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,0,4,0,2,3] [11] [] t132265 = true := by
  decide +kernel
def t132264 : CertTree := (.conflictDup 3 5 7 10)
theorem t132264_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,10,4,11,2,3] [] [] t132264 = true := by
  decide +kernel
def t132263 : CertTree := (.branch false t167915 [(2,t167916),(8,t167917)])
theorem t132263_ok : checkTreeNode 12 85 12 [1,6,0,8,9,11,10,4,0,2,3] [] [] t132263 = true := by
  dsimp only [t132263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167915_ok,t167916_ok,t167917_ok]
  decide +kernel
def t132262 : CertTree := (.conflictDup 1 3 3 5)
theorem t132262_ok : checkTreeNode 12 85 12 [1,6,11,8,9,0,10,4,0,2,3] [] [] t132262 = true := by
  decide +kernel
def t132261 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132261_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,10,4,0,2,3] [11] [] t132261 = true := by
  decide +kernel
def t132260 : CertTree := (.conflictDup 3 5 7 10)
theorem t132260_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,0,4,11,2,3] [] [] t132260 = true := by
  decide +kernel
def t132259 : CertTree := (.branch false t167912 [(2,t167913),(8,t167914)])
theorem t132259_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,11,4,0,2,3] [] [] t132259 = true := by
  dsimp only [t132259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167912_ok,t167913_ok,t167914_ok]
  decide +kernel
def t132258 : CertTree := (.conflictDup 2 4 4 6)
theorem t132258_ok : checkTreeNode 12 85 12 [1,6,11,8,9,10,0,4,0,2,3] [] [] t132258 = true := by
  decide +kernel
def t132257 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132257_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,0,4,0,2,3] [11] [] t132257 = true := by
  decide +kernel
def t132256 : CertTree := (.conflictDup 0 3 8 11)
theorem t132256_ok : checkTreeNode 12 85 12 [1,6,9,8,0,0,10,4,11,2,3] [] [] t132256 = true := by
  decide +kernel
def t132255 : CertTree := (.branch false t167909 [(4,t167910),(8,t167911)])
theorem t132255_ok : checkTreeNode 12 85 12 [1,6,9,8,0,11,10,4,0,2,3] [] [] t132255 = true := by
  dsimp only [t132255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167909_ok,t167910_ok,t167911_ok]
  decide +kernel
def t132254 : CertTree := (.branch false t167906 [(5,t167907),(8,t167908)])
theorem t132254_ok : checkTreeNode 12 85 12 [1,6,9,8,11,0,10,4,0,2,3] [] [] t132254 = true := by
  dsimp only [t132254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167906_ok,t167907_ok,t167908_ok]
  decide +kernel
def t132253 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132253_ok : checkTreeNode 12 85 12 [1,6,9,8,0,0,10,4,0,2,3] [11] [] t132253 = true := by
  decide +kernel
def t132252 : CertTree := (.conflictDup 0 3 8 11)
theorem t132252_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,0,4,11,2,3] [] [] t132252 = true := by
  decide +kernel
def t132251 : CertTree := (.conflictDup 1 3 6 8)
theorem t132251_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,11,4,0,2,3] [] [] t132251 = true := by
  decide +kernel
def t132250 : CertTree := (.branch false t167903 [(6,t167904),(8,t167905)])
theorem t132250_ok : checkTreeNode 12 85 12 [1,6,9,8,11,10,0,4,0,2,3] [] [] t132250 = true := by
  dsimp only [t132250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167903_ok,t167904_ok,t167905_ok]
  decide +kernel
def t132249 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132249_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,0,4,0,2,3] [11] [] t132249 = true := by
  decide +kernel
def t132248 : CertTree := (.conflictDup 0 3 8 11)
theorem t132248_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,0,4,11,2,3] [] [] t132248 = true := by
  decide +kernel
def t132247 : CertTree := (.conflictDup 1 3 6 8)
theorem t132247_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,11,4,0,2,3] [] [] t132247 = true := by
  decide +kernel
def t132246 : CertTree := (.branch false t167900 [(6,t167901),(8,t167902)])
theorem t132246_ok : checkTreeNode 12 85 12 [1,6,9,8,10,11,0,4,0,2,3] [] [] t132246 = true := by
  dsimp only [t132246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167900_ok,t167901_ok,t167902_ok]
  decide +kernel
def t132245 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132245_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,0,4,0,2,3] [11] [] t132245 = true := by
  decide +kernel
def t132244 : CertTree := (.conflictDup 6 8 8 10)
theorem t132244_ok : checkTreeNode 12 85 12 [1,6,8,0,0,10,9,4,11,2,3] [] [] t132244 = true := by
  decide +kernel
def t132243 : CertTree := (.branch false t167897 [(3,t167898),(8,t167899)])
theorem t132243_ok : checkTreeNode 12 85 12 [1,6,8,0,11,10,9,4,0,2,3] [] [] t132243 = true := by
  dsimp only [t132243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167897_ok,t167898_ok,t167899_ok]
  decide +kernel
def t132242 : CertTree := (.conflictDup 2 4 5 7)
theorem t132242_ok : checkTreeNode 12 85 12 [1,6,8,11,0,10,9,4,0,2,3] [] [] t132242 = true := by
  decide +kernel
def t132241 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t132241_ok : checkTreeNode 12 85 12 [1,6,8,0,0,10,9,4,0,2,3] [11] [] t132241 = true := by
  decide +kernel
def t132240 : CertTree := (.conflictDup 6 8 8 10)
theorem t132240_ok : checkTreeNode 12 85 12 [1,6,8,0,10,0,9,4,11,2,3] [] [] t132240 = true := by
  decide +kernel
def t132239 : CertTree := (.branch false t167894 [(3,t167895),(8,t167896)])
theorem t132239_ok : checkTreeNode 12 85 12 [1,6,8,0,10,11,9,4,0,2,3] [] [] t132239 = true := by
  dsimp only [t132239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167894_ok,t167895_ok,t167896_ok]
  decide +kernel
def t132238 : CertTree := (.branch false t167891 [(5,t167892),(8,t167893)])
theorem t132238_ok : checkTreeNode 12 85 12 [1,6,8,11,10,0,9,4,0,2,3] [] [] t132238 = true := by
  dsimp only [t132238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167891_ok,t167892_ok,t167893_ok]
  decide +kernel
def t132237 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132237_ok : checkTreeNode 12 85 12 [1,6,8,0,10,0,9,4,0,2,3] [11] [] t132237 = true := by
  decide +kernel
def t132236 : CertTree := (.conflictDup 6 8 8 10)
theorem t132236_ok : checkTreeNode 12 85 12 [1,6,8,10,0,0,9,4,11,2,3] [] [] t132236 = true := by
  decide +kernel
def t132235 : CertTree := (.conflictDup 1 4 5 8)
theorem t132235_ok : checkTreeNode 12 85 12 [1,6,8,10,0,11,9,4,0,2,3] [] [] t132235 = true := by
  decide +kernel
def t132234 : CertTree := (.branch false t167888 [(5,t167889),(8,t167890)])
theorem t132234_ok : checkTreeNode 12 85 12 [1,6,8,10,11,0,9,4,0,2,3] [] [] t132234 = true := by
  dsimp only [t132234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167888_ok,t167889_ok,t167890_ok]
  decide +kernel
def t132233 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132233_ok : checkTreeNode 12 85 12 [1,6,8,10,0,0,9,4,0,2,3] [11] [] t132233 = true := by
  decide +kernel
def t132232 : CertTree := (.conflictDup 0 3 7 9)
theorem t132232_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,0,4,11,2,3] [] [] t132232 = true := by
  decide +kernel
def t132231 : CertTree := (.conflictDup 0 3 6 8)
theorem t132231_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,11,4,0,2,3] [] [] t132231 = true := by
  decide +kernel
def t132230 : CertTree := (.conflictDup 2 4 4 6)
theorem t132230_ok : checkTreeNode 12 85 12 [1,6,8,11,10,9,0,4,0,2,3] [] [] t132230 = true := by
  decide +kernel
def t132229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132229_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,0,4,0,2,3] [11] [] t132229 = true := by
  decide +kernel
def t132228 : CertTree := (.conflictDup 0 3 7 9)
theorem t132228_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,0,4,11,2,3] [] [] t132228 = true := by
  decide +kernel
def t132227 : CertTree := (.conflictDup 0 3 6 8)
theorem t132227_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,11,4,0,2,3] [] [] t132227 = true := by
  decide +kernel
def t132226 : CertTree := (.branch false t167885 [(6,t167886),(8,t167887)])
theorem t132226_ok : checkTreeNode 12 85 12 [1,6,8,10,11,9,0,4,0,2,3] [] [] t132226 = true := by
  dsimp only [t132226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167885_ok,t167886_ok,t167887_ok]
  decide +kernel
def t132225 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132225_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,0,4,0,2,3] [11] [] t132225 = true := by
  decide +kernel
def t132224 : CertTree := (.conflictDup 0 3 7 9)
theorem t132224_ok : checkTreeNode 12 85 12 [1,6,8,0,9,10,0,4,11,2,3] [] [] t132224 = true := by
  decide +kernel
def t132223 : CertTree := (.conflictDup 0 3 6 8)
theorem t132223_ok : checkTreeNode 12 85 12 [1,6,8,0,9,10,11,4,0,2,3] [] [] t132223 = true := by
  decide +kernel
def t132222 : CertTree := (.conflictDup 2 4 4 6)
theorem t132222_ok : checkTreeNode 12 85 12 [1,6,8,11,9,10,0,4,0,2,3] [] [] t132222 = true := by
  decide +kernel
def t132221 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132221_ok : checkTreeNode 12 85 12 [1,6,8,0,9,10,0,4,0,2,3] [11] [] t132221 = true := by
  decide +kernel
def t132220 : CertTree := (.conflictDup 0 3 7 9)
theorem t132220_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,0,4,11,2,3] [] [] t132220 = true := by
  decide +kernel
def t132219 : CertTree := (.conflictDup 0 3 6 8)
theorem t132219_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,11,4,0,2,3] [] [] t132219 = true := by
  decide +kernel
def t132218 : CertTree := (.branch false t167882 [(6,t167883),(8,t167884)])
theorem t132218_ok : checkTreeNode 12 85 12 [1,6,8,10,9,11,0,4,0,2,3] [] [] t132218 = true := by
  dsimp only [t132218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167882_ok,t167883_ok,t167884_ok]
  decide +kernel
def t132217 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132217_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,0,4,0,2,3] [11] [] t132217 = true := by
  decide +kernel
def t132216 : CertTree := (.conflictDup 2 4 7 10)
theorem t132216_ok : checkTreeNode 12 85 12 [1,6,8,9,0,10,0,4,11,2,3] [] [] t132216 = true := by
  decide +kernel
def t132215 : CertTree := (.conflictDup 0 3 6 8)
theorem t132215_ok : checkTreeNode 12 85 12 [1,6,8,9,0,10,11,4,0,2,3] [] [] t132215 = true := by
  decide +kernel
def t132214 : CertTree := (.branch false t167879 [(6,t167880),(8,t167881)])
theorem t132214_ok : checkTreeNode 12 85 12 [1,6,8,9,11,10,0,4,0,2,3] [] [] t132214 = true := by
  dsimp only [t132214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167879_ok,t167880_ok,t167881_ok]
  decide +kernel
def t132213 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132213_ok : checkTreeNode 12 85 12 [1,6,8,9,0,10,0,4,0,2,3] [11] [] t132213 = true := by
  decide +kernel
def t132212 : CertTree := (.conflictDup 2 4 7 10)
theorem t132212_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,0,4,11,2,3] [] [] t132212 = true := by
  decide +kernel
def t132211 : CertTree := (.conflictDup 0 3 6 8)
theorem t132211_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,11,4,0,2,3] [] [] t132211 = true := by
  decide +kernel
def t132210 : CertTree := (.branch false t167876 [(6,t167877),(8,t167878)])
theorem t132210_ok : checkTreeNode 12 85 12 [1,6,8,9,10,11,0,4,0,2,3] [] [] t132210 = true := by
  dsimp only [t132210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167876_ok,t167877_ok,t167878_ok]
  decide +kernel
def t132209 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132209_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,0,4,0,2,3] [11] [] t132209 = true := by
  decide +kernel
def t131827 : CertTree := (.conflictDup 5 7 8 10)
theorem t131827_ok : checkTreeNode 12 85 12 [1,6,0,0,10,9,4,8,11,2,3] [] [] t131827 = true := by
  decide +kernel
def t131826 : CertTree := (.conflictDup 3 5 5 8)
theorem t131826_ok : checkTreeNode 12 85 12 [1,6,0,11,10,9,4,8,0,2,3] [] [] t131826 = true := by
  decide +kernel
def t131825 : CertTree := (.advance 6 8 t167472)
theorem t131825_ok : checkTreeNode 12 85 12 [1,6,11,0,10,9,4,8,0,2,3] [] [] t131825 = true := by
  dsimp only [t131825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167472_ok]
  decide +kernel
def t131824 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131824_ok : checkTreeNode 12 85 12 [1,6,0,0,10,9,4,8,0,2,3] [11] [] t131824 = true := by
  decide +kernel
def t131823 : CertTree := (.conflictDup 5 7 8 10)
theorem t131823_ok : checkTreeNode 12 85 12 [1,6,0,10,0,9,4,8,11,2,3] [] [] t131823 = true := by
  decide +kernel
def t131822 : CertTree := (.conflictDup 3 5 5 8)
theorem t131822_ok : checkTreeNode 12 85 12 [1,6,0,10,11,9,4,8,0,2,3] [] [] t131822 = true := by
  decide +kernel
def t131821 : CertTree := (.conflictDup 2 4 5 8)
theorem t131821_ok : checkTreeNode 12 85 12 [1,6,11,10,0,9,4,8,0,2,3] [] [] t131821 = true := by
  decide +kernel
def t131820 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131820_ok : checkTreeNode 12 85 12 [1,6,0,10,0,9,4,8,0,2,3] [11] [] t131820 = true := by
  decide +kernel
def t131819 : CertTree := (.conflictDup 1 3 8 11)
theorem t131819_ok : checkTreeNode 12 85 12 [1,6,10,0,0,9,4,8,11,2,3] [] [] t131819 = true := by
  decide +kernel
def t131818 : CertTree := (.advance 6 8 t167471)
theorem t131818_ok : checkTreeNode 12 85 12 [1,6,10,0,11,9,4,8,0,2,3] [] [] t131818 = true := by
  dsimp only [t131818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167471_ok]
  decide +kernel
def t131817 : CertTree := (.conflictDup 2 4 5 8)
theorem t131817_ok : checkTreeNode 12 85 12 [1,6,10,11,0,9,4,8,0,2,3] [] [] t131817 = true := by
  decide +kernel
def t131816 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131816_ok : checkTreeNode 12 85 12 [1,6,10,0,0,9,4,8,0,2,3] [11] [] t131816 = true := by
  decide +kernel
def t131815 : CertTree := (.conflictDup 4 6 7 9)
theorem t131815_ok : checkTreeNode 12 85 12 [1,6,0,0,9,10,4,8,11,2,3] [] [] t131815 = true := by
  decide +kernel
def t131814 : CertTree := (.advance 6 8 t167470)
theorem t131814_ok : checkTreeNode 12 85 12 [1,6,0,11,9,10,4,8,0,2,3] [] [] t131814 = true := by
  dsimp only [t131814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167470_ok]
  decide +kernel
def t131813 : CertTree := (.advance 6 8 t167469)
theorem t131813_ok : checkTreeNode 12 85 12 [1,6,11,0,9,10,4,8,0,2,3] [] [] t131813 = true := by
  dsimp only [t131813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167469_ok]
  decide +kernel
def t131812 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131812_ok : checkTreeNode 12 85 12 [1,6,0,0,9,10,4,8,0,2,3] [11] [] t131812 = true := by
  decide +kernel
def t131811 : CertTree := (.conflictDup 3 5 7 9)
theorem t131811_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,4,8,11,2,3] [] [] t131811 = true := by
  decide +kernel
def t131810 : CertTree := (.advance 6 8 t167468)
theorem t131810_ok : checkTreeNode 12 85 12 [1,6,0,10,9,11,4,8,0,2,3] [] [] t131810 = true := by
  dsimp only [t131810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167468_ok]
  decide +kernel
def t131809 : CertTree := (.advance 6 8 t167467)
theorem t131809_ok : checkTreeNode 12 85 12 [1,6,11,10,9,0,4,8,0,2,3] [] [] t131809 = true := by
  dsimp only [t131809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167467_ok]
  decide +kernel
def t131808 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131808_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,4,8,0,2,3] [11] [] t131808 = true := by
  decide +kernel
def t131807 : CertTree := (.conflictDup 1 3 8 11)
theorem t131807_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,4,8,11,2,3] [] [] t131807 = true := by
  decide +kernel
def t131806 : CertTree := (.advance 6 8 t167466)
theorem t131806_ok : checkTreeNode 12 85 12 [1,6,10,0,9,11,4,8,0,2,3] [] [] t131806 = true := by
  dsimp only [t131806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167466_ok]
  decide +kernel
def t131805 : CertTree := (.advance 6 8 t167465)
theorem t131805_ok : checkTreeNode 12 85 12 [1,6,10,11,9,0,4,8,0,2,3] [] [] t131805 = true := by
  dsimp only [t131805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167465_ok]
  decide +kernel
def t131804 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131804_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,4,8,0,2,3] [11] [] t131804 = true := by
  decide +kernel
def t131803 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t131803_ok : checkTreeNode 12 85 12 [1,6,0,9,0,10,4,8,11,2,3] [] [] t131803 = true := by
  decide +kernel
def t131802 : CertTree := (.advance 6 8 t167464)
theorem t131802_ok : checkTreeNode 12 85 12 [1,6,0,9,11,10,4,8,0,2,3] [] [] t131802 = true := by
  dsimp only [t131802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167464_ok]
  decide +kernel
def t131801 : CertTree := (.advance 6 8 t167463)
theorem t131801_ok : checkTreeNode 12 85 12 [1,6,11,9,0,10,4,8,0,2,3] [] [] t131801 = true := by
  dsimp only [t131801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167463_ok]
  decide +kernel
def t131800 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131800_ok : checkTreeNode 12 85 12 [1,6,0,9,0,10,4,8,0,2,3] [11] [] t131800 = true := by
  decide +kernel
def t131799 : CertTree := (.conflictDup 3 5 7 9)
theorem t131799_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,4,8,11,2,3] [] [] t131799 = true := by
  decide +kernel
def t131798 : CertTree := (.advance 6 8 t167462)
theorem t131798_ok : checkTreeNode 12 85 12 [1,6,0,9,10,11,4,8,0,2,3] [] [] t131798 = true := by
  dsimp only [t131798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167462_ok]
  decide +kernel
def t131797 : CertTree := (.advance 6 8 t167461)
theorem t131797_ok : checkTreeNode 12 85 12 [1,6,11,9,10,0,4,8,0,2,3] [] [] t131797 = true := by
  dsimp only [t131797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167461_ok]
  decide +kernel
def t131796 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131796_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,4,8,0,2,3] [11] [] t131796 = true := by
  decide +kernel
def t131795 : CertTree := (.conflictDup 1 3 8 11)
theorem t131795_ok : checkTreeNode 12 85 12 [1,6,10,9,0,0,4,8,11,2,3] [] [] t131795 = true := by
  decide +kernel
def t131794 : CertTree := (.advance 6 8 t167460)
theorem t131794_ok : checkTreeNode 12 85 12 [1,6,10,9,0,11,4,8,0,2,3] [] [] t131794 = true := by
  dsimp only [t131794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167460_ok]
  decide +kernel
def t131793 : CertTree := (.advance 6 8 t167459)
theorem t131793_ok : checkTreeNode 12 85 12 [1,6,10,9,11,0,4,8,0,2,3] [] [] t131793 = true := by
  dsimp only [t131793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167459_ok]
  decide +kernel
def t131792 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131792_ok : checkTreeNode 12 85 12 [1,6,10,9,0,0,4,8,0,2,3] [11] [] t131792 = true := by
  decide +kernel
def t131791 : CertTree := (.conflictDup 0 3 8 11)
theorem t131791_ok : checkTreeNode 12 85 12 [1,6,9,0,0,10,4,8,11,2,3] [] [] t131791 = true := by
  decide +kernel
def t131790 : CertTree := (.advance 6 8 t167458)
theorem t131790_ok : checkTreeNode 12 85 12 [1,6,9,0,11,10,4,8,0,2,3] [] [] t131790 = true := by
  dsimp only [t131790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167458_ok]
  decide +kernel
def t131789 : CertTree := (.advance 6 8 t167457)
theorem t131789_ok : checkTreeNode 12 85 12 [1,6,9,11,0,10,4,8,0,2,3] [] [] t131789 = true := by
  dsimp only [t131789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167457_ok]
  decide +kernel
def t131788 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131788_ok : checkTreeNode 12 85 12 [1,6,9,0,0,10,4,8,0,2,3] [11] [] t131788 = true := by
  decide +kernel
def t131787 : CertTree := (.conflictDup 0 3 8 11)
theorem t131787_ok : checkTreeNode 12 85 12 [1,6,9,0,10,0,4,8,11,2,3] [] [] t131787 = true := by
  decide +kernel
def t131786 : CertTree := (.conflictDup 1 3 5 7)
theorem t131786_ok : checkTreeNode 12 85 12 [1,6,9,0,10,11,4,8,0,2,3] [] [] t131786 = true := by
  decide +kernel
def t131785 : CertTree := (.advance 6 8 t167456)
theorem t131785_ok : checkTreeNode 12 85 12 [1,6,9,11,10,0,4,8,0,2,3] [] [] t131785 = true := by
  dsimp only [t131785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167456_ok]
  decide +kernel
def t131784 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131784_ok : checkTreeNode 12 85 12 [1,6,9,0,10,0,4,8,0,2,3] [11] [] t131784 = true := by
  decide +kernel
def t131783 : CertTree := (.conflictDup 0 3 8 11)
theorem t131783_ok : checkTreeNode 12 85 12 [1,6,9,10,0,0,4,8,11,2,3] [] [] t131783 = true := by
  decide +kernel
def t131782 : CertTree := (.conflictDup 1 3 5 7)
theorem t131782_ok : checkTreeNode 12 85 12 [1,6,9,10,0,11,4,8,0,2,3] [] [] t131782 = true := by
  decide +kernel
def t131781 : CertTree := (.advance 6 8 t167455)
theorem t131781_ok : checkTreeNode 12 85 12 [1,6,9,10,11,0,4,8,0,2,3] [] [] t131781 = true := by
  dsimp only [t131781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167455_ok]
  decide +kernel
def t131780 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131780_ok : checkTreeNode 12 85 12 [1,6,9,10,0,0,4,8,0,2,3] [11] [] t131780 = true := by
  decide +kernel
def t93926 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93926_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,9,4,10,2,3] [] [] t93926 = true := by
  decide +kernel
def t93925 : CertTree := (.branch false t132285 [(2,t132286),(4,t132287),(8,t132288)])
theorem t93925_ok : checkTreeNode 12 85 11 [1,6,0,8,0,10,9,4,0,2,3] [] [] t93925 = true := by
  dsimp only [t93925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132285_ok,t132286_ok,t132287_ok,t132288_ok]
  decide +kernel
def t93924 : CertTree := (.branch false t132281 [(2,t132282),(5,t132283),(8,t132284)])
theorem t93924_ok : checkTreeNode 12 85 11 [1,6,0,8,10,0,9,4,0,2,3] [] [] t93924 = true := by
  dsimp only [t93924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132281_ok,t132282_ok,t132283_ok,t132284_ok]
  decide +kernel
def t93923 : CertTree := (.branch false t132277 [(4,t132278),(5,t132279),(8,t132280)])
theorem t93923_ok : checkTreeNode 12 85 11 [1,6,10,8,0,0,9,4,0,2,3] [] [] t93923 = true := by
  dsimp only [t93923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132277_ok,t132278_ok,t132279_ok,t132280_ok]
  decide +kernel
def t93922 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93922_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,9,4,0,2,3] [10] [] t93922 = true := by
  decide +kernel
def t93921 : CertTree := (.dual 4 [(1,p 0x111ce61a294824318818c2),(1,p 0x739c294a)] [])
theorem t93921_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,0,4,10,2,3] [] [] t93921 = true := by
  decide +kernel
def t93920 : CertTree := (.branch false t132273 [(2,t132274),(4,t132275),(8,t132276)])
theorem t93920_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,10,4,0,2,3] [] [] t93920 = true := by
  dsimp only [t93920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132273_ok,t132274_ok,t132275_ok,t132276_ok]
  decide +kernel
def t93919 : CertTree := (.branch false t132269 [(2,t132270),(6,t132271),(8,t132272)])
theorem t93919_ok : checkTreeNode 12 85 11 [1,6,0,8,10,9,0,4,0,2,3] [] [] t93919 = true := by
  dsimp only [t93919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132269_ok,t132270_ok,t132271_ok,t132272_ok]
  decide +kernel
def t93918 : CertTree := (.branch false t132265 [(4,t132266),(6,t132267),(8,t132268)])
theorem t93918_ok : checkTreeNode 12 85 11 [1,6,10,8,0,9,0,4,0,2,3] [] [] t93918 = true := by
  dsimp only [t93918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132265_ok,t132266_ok,t132267_ok,t132268_ok]
  decide +kernel
def t93917 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93917_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,0,4,0,2,3] [10] [] t93917 = true := by
  decide +kernel
def t93916 : CertTree := (.dual 10001 [(1667,p 0x89a318a24318818c2),(3333,p 0x1134631418c6)] [])
theorem t93916_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,0,4,10,2,3] [] [] t93916 = true := by
  decide +kernel
def t93915 : CertTree := (.branch false t132261 [(2,t132262),(5,t132263),(8,t132264)])
theorem t93915_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,10,4,0,2,3] [] [] t93915 = true := by
  dsimp only [t93915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132261_ok,t132262_ok,t132263_ok,t132264_ok]
  decide +kernel
def t93914 : CertTree := (.branch false t132257 [(2,t132258),(6,t132259),(8,t132260)])
theorem t93914_ok : checkTreeNode 12 85 11 [1,6,0,8,9,10,0,4,0,2,3] [] [] t93914 = true := by
  dsimp only [t93914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132257_ok,t132258_ok,t132259_ok,t132260_ok]
  decide +kernel
def t93913 : CertTree := (.conflictDup 0 3 3 5)
theorem t93913_ok : checkTreeNode 12 85 11 [1,6,10,8,9,0,0,4,0,2,3] [] [] t93913 = true := by
  decide +kernel
def t93912 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93912_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,0,4,0,2,3] [10] [] t93912 = true := by
  decide +kernel
def t93911 : CertTree := (.conflictDup 1 3 8 11)
theorem t93911_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,0,4,10,2,3] [] [] t93911 = true := by
  decide +kernel
def t93910 : CertTree := (.branch false t132253 [(4,t132254),(5,t132255),(8,t132256)])
theorem t93910_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,10,4,0,2,3] [] [] t93910 = true := by
  dsimp only [t93910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132253_ok,t132254_ok,t132255_ok,t132256_ok]
  decide +kernel
def t93909 : CertTree := (.branch false t132249 [(4,t132250),(6,t132251),(8,t132252)])
theorem t93909_ok : checkTreeNode 12 85 11 [1,6,9,8,0,10,0,4,0,2,3] [] [] t93909 = true := by
  dsimp only [t93909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132249_ok,t132250_ok,t132251_ok,t132252_ok]
  decide +kernel
def t93908 : CertTree := (.branch false t132245 [(5,t132246),(6,t132247),(8,t132248)])
theorem t93908_ok : checkTreeNode 12 85 11 [1,6,9,8,10,0,0,4,0,2,3] [] [] t93908 = true := by
  dsimp only [t93908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132245_ok,t132246_ok,t132247_ok,t132248_ok]
  decide +kernel
def t93907 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t93907_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,0,4,0,2,3] [10] [] t93907 = true := by
  decide +kernel
def t93906 : CertTree := (.conflictDup 0 3 8 11)
theorem t93906_ok : checkTreeNode 12 85 11 [1,6,8,0,0,0,9,4,10,2,3] [] [] t93906 = true := by
  decide +kernel
def t93905 : CertTree := (.branch false t132241 [(3,t132242),(4,t132243),(8,t132244)])
theorem t93905_ok : checkTreeNode 12 85 11 [1,6,8,0,0,10,9,4,0,2,3] [] [] t93905 = true := by
  dsimp only [t93905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132241_ok,t132242_ok,t132243_ok,t132244_ok]
  decide +kernel
def t93904 : CertTree := (.branch false t132237 [(3,t132238),(5,t132239),(8,t132240)])
theorem t93904_ok : checkTreeNode 12 85 11 [1,6,8,0,10,0,9,4,0,2,3] [] [] t93904 = true := by
  dsimp only [t93904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132237_ok,t132238_ok,t132239_ok,t132240_ok]
  decide +kernel
def t93903 : CertTree := (.branch false t132233 [(4,t132234),(5,t132235),(8,t132236)])
theorem t93903_ok : checkTreeNode 12 85 11 [1,6,8,10,0,0,9,4,0,2,3] [] [] t93903 = true := by
  dsimp only [t93903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132233_ok,t132234_ok,t132235_ok,t132236_ok]
  decide +kernel
def t93902 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t93902_ok : checkTreeNode 12 85 11 [1,6,8,0,0,0,9,4,0,2,3] [10] [] t93902 = true := by
  decide +kernel
def t93901 : CertTree := (.conflictDup 0 3 8 11)
theorem t93901_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,0,4,10,2,3] [] [] t93901 = true := by
  decide +kernel
def t93900 : CertTree := (.conflictDup 1 3 6 8)
theorem t93900_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,10,4,0,2,3] [] [] t93900 = true := by
  decide +kernel
def t93899 : CertTree := (.branch false t132229 [(3,t132230),(6,t132231),(8,t132232)])
theorem t93899_ok : checkTreeNode 12 85 11 [1,6,8,0,10,9,0,4,0,2,3] [] [] t93899 = true := by
  dsimp only [t93899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132229_ok,t132230_ok,t132231_ok,t132232_ok]
  decide +kernel
def t93898 : CertTree := (.branch false t132225 [(4,t132226),(6,t132227),(8,t132228)])
theorem t93898_ok : checkTreeNode 12 85 11 [1,6,8,10,0,9,0,4,0,2,3] [] [] t93898 = true := by
  dsimp only [t93898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132225_ok,t132226_ok,t132227_ok,t132228_ok]
  decide +kernel
def t93897 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93897_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,0,4,0,2,3] [10] [] t93897 = true := by
  decide +kernel
def t93896 : CertTree := (.conflictDup 0 3 8 11)
theorem t93896_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,0,4,10,2,3] [] [] t93896 = true := by
  decide +kernel
def t93895 : CertTree := (.conflictDup 1 3 6 8)
theorem t93895_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,10,4,0,2,3] [] [] t93895 = true := by
  decide +kernel
def t93894 : CertTree := (.branch false t132221 [(3,t132222),(6,t132223),(8,t132224)])
theorem t93894_ok : checkTreeNode 12 85 11 [1,6,8,0,9,10,0,4,0,2,3] [] [] t93894 = true := by
  dsimp only [t93894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132221_ok,t132222_ok,t132223_ok,t132224_ok]
  decide +kernel
def t93893 : CertTree := (.branch false t132217 [(5,t132218),(6,t132219),(8,t132220)])
theorem t93893_ok : checkTreeNode 12 85 11 [1,6,8,10,9,0,0,4,0,2,3] [] [] t93893 = true := by
  dsimp only [t93893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132217_ok,t132218_ok,t132219_ok,t132220_ok]
  decide +kernel
def t93892 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t93892_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,0,4,0,2,3] [10] [] t93892 = true := by
  decide +kernel
def t93891 : CertTree := (.conflictDup 0 3 8 11)
theorem t93891_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,0,4,10,2,3] [] [] t93891 = true := by
  decide +kernel
def t93890 : CertTree := (.conflictDup 1 3 6 8)
theorem t93890_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,10,4,0,2,3] [] [] t93890 = true := by
  decide +kernel
def t93889 : CertTree := (.branch false t132213 [(4,t132214),(6,t132215),(8,t132216)])
theorem t93889_ok : checkTreeNode 12 85 11 [1,6,8,9,0,10,0,4,0,2,3] [] [] t93889 = true := by
  dsimp only [t93889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132213_ok,t132214_ok,t132215_ok,t132216_ok]
  decide +kernel
def t93888 : CertTree := (.branch false t132209 [(5,t132210),(6,t132211),(8,t132212)])
theorem t93888_ok : checkTreeNode 12 85 11 [1,6,8,9,10,0,0,4,0,2,3] [] [] t93888 = true := by
  dsimp only [t93888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132209_ok,t132210_ok,t132211_ok,t132212_ok]
  decide +kernel
def t93887 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t93887_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,0,4,0,2,3] [10] [] t93887 = true := by
  decide +kernel
def t93580 : CertTree := (.conflictDup 6 8 8 10)
theorem t93580_ok : checkTreeNode 12 85 11 [1,6,0,0,0,9,4,8,10,2,3] [] [] t93580 = true := by
  decide +kernel
def t93579 : CertTree := (.branch false t131824 [(2,t131825),(3,t131826),(8,t131827)])
theorem t93579_ok : checkTreeNode 12 85 11 [1,6,0,0,10,9,4,8,0,2,3] [] [] t93579 = true := by
  dsimp only [t93579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131824_ok,t131825_ok,t131826_ok,t131827_ok]
  decide +kernel
def t93578 : CertTree := (.branch false t131820 [(2,t131821),(4,t131822),(8,t131823)])
theorem t93578_ok : checkTreeNode 12 85 11 [1,6,0,10,0,9,4,8,0,2,3] [] [] t93578 = true := by
  dsimp only [t93578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131820_ok,t131821_ok,t131822_ok,t131823_ok]
  decide +kernel
def t93577 : CertTree := (.branch false t131816 [(3,t131817),(4,t131818),(8,t131819)])
theorem t93577_ok : checkTreeNode 12 85 11 [1,6,10,0,0,9,4,8,0,2,3] [] [] t93577 = true := by
  dsimp only [t93577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131816_ok,t131817_ok,t131818_ok,t131819_ok]
  decide +kernel
def t93576 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t93576_ok : checkTreeNode 12 85 11 [1,6,0,0,0,9,4,8,0,2,3] [10] [] t93576 = true := by
  decide +kernel
def t93575 : CertTree := (.conflictDup 6 8 8 10)
theorem t93575_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,4,8,10,2,3] [] [] t93575 = true := by
  decide +kernel
def t93574 : CertTree := (.branch false t131812 [(2,t131813),(3,t131814),(8,t131815)])
theorem t93574_ok : checkTreeNode 12 85 11 [1,6,0,0,9,10,4,8,0,2,3] [] [] t93574 = true := by
  dsimp only [t93574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131812_ok,t131813_ok,t131814_ok,t131815_ok]
  decide +kernel
def t93573 : CertTree := (.branch false t131808 [(2,t131809),(5,t131810),(8,t131811)])
theorem t93573_ok : checkTreeNode 12 85 11 [1,6,0,10,9,0,4,8,0,2,3] [] [] t93573 = true := by
  dsimp only [t93573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131808_ok,t131809_ok,t131810_ok,t131811_ok]
  decide +kernel
def t93572 : CertTree := (.branch false t131804 [(3,t131805),(5,t131806),(8,t131807)])
theorem t93572_ok : checkTreeNode 12 85 11 [1,6,10,0,9,0,4,8,0,2,3] [] [] t93572 = true := by
  dsimp only [t93572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131804_ok,t131805_ok,t131806_ok,t131807_ok]
  decide +kernel
def t93571 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93571_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,4,8,0,2,3] [10] [] t93571 = true := by
  decide +kernel
def t93570 : CertTree := (.conflictDup 6 8 8 10)
theorem t93570_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,4,8,10,2,3] [] [] t93570 = true := by
  decide +kernel
def t93569 : CertTree := (.branch false t131800 [(2,t131801),(4,t131802),(8,t131803)])
theorem t93569_ok : checkTreeNode 12 85 11 [1,6,0,9,0,10,4,8,0,2,3] [] [] t93569 = true := by
  dsimp only [t93569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131800_ok,t131801_ok,t131802_ok,t131803_ok]
  decide +kernel
def t93568 : CertTree := (.branch false t131796 [(2,t131797),(5,t131798),(8,t131799)])
theorem t93568_ok : checkTreeNode 12 85 11 [1,6,0,9,10,0,4,8,0,2,3] [] [] t93568 = true := by
  dsimp only [t93568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131796_ok,t131797_ok,t131798_ok,t131799_ok]
  decide +kernel
def t93567 : CertTree := (.branch false t131792 [(4,t131793),(5,t131794),(8,t131795)])
theorem t93567_ok : checkTreeNode 12 85 11 [1,6,10,9,0,0,4,8,0,2,3] [] [] t93567 = true := by
  dsimp only [t93567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131792_ok,t131793_ok,t131794_ok,t131795_ok]
  decide +kernel
def t93566 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93566_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,4,8,0,2,3] [10] [] t93566 = true := by
  decide +kernel
def t93565 : CertTree := (.conflictDup 1 3 8 11)
theorem t93565_ok : checkTreeNode 12 85 11 [1,6,9,0,0,0,4,8,10,2,3] [] [] t93565 = true := by
  decide +kernel
def t93564 : CertTree := (.branch false t131788 [(3,t131789),(4,t131790),(8,t131791)])
theorem t93564_ok : checkTreeNode 12 85 11 [1,6,9,0,0,10,4,8,0,2,3] [] [] t93564 = true := by
  dsimp only [t93564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131788_ok,t131789_ok,t131790_ok,t131791_ok]
  decide +kernel
def t93563 : CertTree := (.branch false t131784 [(3,t131785),(5,t131786),(8,t131787)])
theorem t93563_ok : checkTreeNode 12 85 11 [1,6,9,0,10,0,4,8,0,2,3] [] [] t93563 = true := by
  dsimp only [t93563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131784_ok,t131785_ok,t131786_ok,t131787_ok]
  decide +kernel
def t93562 : CertTree := (.branch false t131780 [(4,t131781),(5,t131782),(8,t131783)])
theorem t93562_ok : checkTreeNode 12 85 11 [1,6,9,10,0,0,4,8,0,2,3] [] [] t93562 = true := by
  dsimp only [t93562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131780_ok,t131781_ok,t131782_ok,t131783_ok]
  decide +kernel
def t93561 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t93561_ok : checkTreeNode 12 85 11 [1,6,9,0,0,0,4,8,0,2,3] [10] [] t93561 = true := by
  decide +kernel
def t57155 : CertTree := (.dual 2 [(1,p 0x44d2c529020c6)] [])
theorem t57155_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,0,4,9,2,3] [] [] t57155 = true := by
  decide +kernel
def t57154 : CertTree := (.branch false t93922 [(2,t93923),(4,t93924),(5,t93925),(8,t93926)])
theorem t57154_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,9,4,0,2,3] [] [] t57154 = true := by
  dsimp only [t57154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93922_ok,t93923_ok,t93924_ok,t93925_ok,t93926_ok]
  decide +kernel
def t57153 : CertTree := (.branch false t93917 [(2,t93918),(4,t93919),(6,t93920),(8,t93921)])
theorem t57153_ok : checkTreeNode 12 85 10 [1,6,0,8,0,9,0,4,0,2,3] [] [] t57153 = true := by
  dsimp only [t57153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93917_ok,t93918_ok,t93919_ok,t93920_ok,t93921_ok]
  decide +kernel
def t57152 : CertTree := (.branch false t93912 [(2,t93913),(5,t93914),(6,t93915),(8,t93916)])
theorem t57152_ok : checkTreeNode 12 85 10 [1,6,0,8,9,0,0,4,0,2,3] [] [] t57152 = true := by
  dsimp only [t57152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93912_ok,t93913_ok,t93914_ok,t93915_ok,t93916_ok]
  decide +kernel
def t57151 : CertTree := (.branch false t93907 [(4,t93908),(5,t93909),(6,t93910),(8,t93911)])
theorem t57151_ok : checkTreeNode 12 85 10 [1,6,9,8,0,0,0,4,0,2,3] [] [] t57151 = true := by
  dsimp only [t57151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93907_ok,t93908_ok,t93909_ok,t93910_ok,t93911_ok]
  decide +kernel
def t57150 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57150_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,0,4,0,2,3] [9] [] t57150 = true := by
  decide +kernel
def t57149 : CertTree := (.conflictDup 1 3 8 11)
theorem t57149_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,0,4,9,2,3] [] [] t57149 = true := by
  decide +kernel
def t57148 : CertTree := (.branch false t93902 [(3,t93903),(4,t93904),(5,t93905),(8,t93906)])
theorem t57148_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,9,4,0,2,3] [] [] t57148 = true := by
  dsimp only [t57148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93902_ok,t93903_ok,t93904_ok,t93905_ok,t93906_ok]
  decide +kernel
def t57147 : CertTree := (.branch false t93897 [(3,t93898),(4,t93899),(6,t93900),(8,t93901)])
theorem t57147_ok : checkTreeNode 12 85 10 [1,6,8,0,0,9,0,4,0,2,3] [] [] t57147 = true := by
  dsimp only [t57147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93897_ok,t93898_ok,t93899_ok,t93900_ok,t93901_ok]
  decide +kernel
def t57146 : CertTree := (.branch false t93892 [(3,t93893),(5,t93894),(6,t93895),(8,t93896)])
theorem t57146_ok : checkTreeNode 12 85 10 [1,6,8,0,9,0,0,4,0,2,3] [] [] t57146 = true := by
  dsimp only [t57146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93892_ok,t93893_ok,t93894_ok,t93895_ok,t93896_ok]
  decide +kernel
def t57145 : CertTree := (.branch false t93887 [(4,t93888),(5,t93889),(6,t93890),(8,t93891)])
theorem t57145_ok : checkTreeNode 12 85 10 [1,6,8,9,0,0,0,4,0,2,3] [] [] t57145 = true := by
  dsimp only [t57145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93887_ok,t93888_ok,t93889_ok,t93890_ok,t93891_ok]
  decide +kernel
def t57144 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t57144_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,0,4,0,2,3] [9] [] t57144 = true := by
  decide +kernel
def t56847 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t56847_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,4,8,9,2,3] [] [] t56847 = true := by
  decide +kernel
def t56846 : CertTree := (.branch false t93576 [(2,t93577),(3,t93578),(4,t93579),(8,t93580)])
theorem t56846_ok : checkTreeNode 12 85 10 [1,6,0,0,0,9,4,8,0,2,3] [] [] t56846 = true := by
  dsimp only [t56846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93576_ok,t93577_ok,t93578_ok,t93579_ok,t93580_ok]
  decide +kernel
def t56845 : CertTree := (.branch false t93571 [(2,t93572),(3,t93573),(5,t93574),(8,t93575)])
theorem t56845_ok : checkTreeNode 12 85 10 [1,6,0,0,9,0,4,8,0,2,3] [] [] t56845 = true := by
  dsimp only [t56845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93571_ok,t93572_ok,t93573_ok,t93574_ok,t93575_ok]
  decide +kernel
def t56844 : CertTree := (.branch false t93566 [(2,t93567),(4,t93568),(5,t93569),(8,t93570)])
theorem t56844_ok : checkTreeNode 12 85 10 [1,6,0,9,0,0,4,8,0,2,3] [] [] t56844 = true := by
  dsimp only [t56844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93566_ok,t93567_ok,t93568_ok,t93569_ok,t93570_ok]
  decide +kernel
def t56843 : CertTree := (.branch false t93561 [(3,t93562),(4,t93563),(5,t93564),(8,t93565)])
theorem t56843_ok : checkTreeNode 12 85 10 [1,6,9,0,0,0,4,8,0,2,3] [] [] t56843 = true := by
  dsimp only [t56843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93561_ok,t93562_ok,t93563_ok,t93564_ok,t93565_ok]
  decide +kernel
def t56842 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t56842_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,4,8,0,2,3] [9] [] t56842 = true := by
  decide +kernel
def t30514 : CertTree := (.branch false t57150 [(2,t57151),(4,t57152),(5,t57153),(6,t57154),(8,t57155)])
theorem t30514_ok : checkTreeNode 12 85 9 [1,6,0,8,0,0,0,4,0,2,3] [] [] t30514 = true := by
  dsimp only [t30514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57150_ok,t57151_ok,t57152_ok,t57153_ok,t57154_ok,t57155_ok]
  decide +kernel
def t30513 : CertTree := (.branch false t57144 [(3,t57145),(4,t57146),(5,t57147),(6,t57148),(8,t57149)])
theorem t30513_ok : checkTreeNode 12 85 9 [1,6,8,0,0,0,0,4,0,2,3] [] [] t30513 = true := by
  dsimp only [t30513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57144_ok,t57145_ok,t57146_ok,t57147_ok,t57148_ok,t57149_ok]
  decide +kernel
def t30512 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t30512_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,0,4,0,2,3] [8] [] t30512 = true := by
  decide +kernel
def t30378 : CertTree := (.dual 1 [(1,p 0x21081a59218c6)] [])
theorem t30378_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,4,0,8,2,3] [] [] t30378 = true := by
  decide +kernel
def t30377 : CertTree := (.branch false t56842 [(2,t56843),(3,t56844),(4,t56845),(5,t56846),(8,t56847)])
theorem t30377_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,4,8,0,2,3] [] [] t30377 = true := by
  dsimp only [t30377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56842_ok,t56843_ok,t56844_ok,t56845_ok,t56846_ok,t56847_ok]
  decide +kernel
end Pure12L85
