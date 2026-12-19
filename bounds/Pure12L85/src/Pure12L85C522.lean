import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202921 : CertTree := (.conflictDup 1 4 8 11)
theorem t202921_ok : checkTreeNode 12 85 15 [1,4,8,11,10,7,0,2,14,6,3] [] [] t202921 = true := by
  decide +kernel
def t202920 : CertTree := (.conflictDup 1 4 5 8)
theorem t202920_ok : checkTreeNode 12 85 15 [1,4,8,11,10,7,14,2,0,6,3] [] [] t202920 = true := by
  decide +kernel
def t202919 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202919_ok : checkTreeNode 12 85 15 [1,4,8,11,10,7,0,2,0,6,3] [14] [] t202919 = true := by
  decide +kernel
def t202918 : CertTree := (.conflictDup 3 5 8 10)
theorem t202918_ok : checkTreeNode 12 85 15 [1,4,12,13,7,11,8,2,14,6,3] [] [] t202918 = true := by
  decide +kernel
def t202917 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t202917_ok : checkTreeNode 12 85 15 [1,4,12,13,7,11,8,2,0,6,3] [14] [] t202917 = true := by
  decide +kernel
def t202916 : CertTree := (.conflictDup 5 8 8 11)
theorem t202916_ok : checkTreeNode 12 85 15 [1,4,13,7,8,11,10,2,14,6,3] [] [] t202916 = true := by
  decide +kernel
def t202915 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t202915_ok : checkTreeNode 12 85 15 [1,4,13,7,8,11,10,2,0,6,3] [14] [] t202915 = true := by
  decide +kernel
def t202914 : CertTree := (.conflictDup 5 8 8 11)
theorem t202914_ok : checkTreeNode 12 85 15 [1,4,7,0,10,8,13,2,14,6,3] [] [] t202914 = true := by
  decide +kernel
def t202913 : CertTree := (.conflictDup 2 4 5 7)
theorem t202913_ok : checkTreeNode 12 85 15 [1,4,7,14,10,8,13,2,0,6,3] [] [] t202913 = true := by
  decide +kernel
def t202912 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202912_ok : checkTreeNode 12 85 15 [1,4,7,0,10,8,13,2,0,6,3] [14] [] t202912 = true := by
  decide +kernel
def t202911 : CertTree := (.conflictDup 3 5 8 11)
theorem t202911_ok : checkTreeNode 12 85 15 [1,4,7,13,10,8,0,2,14,6,3] [] [] t202911 = true := by
  decide +kernel
def t202910 : CertTree := (.conflictDup 1 4 5 8)
theorem t202910_ok : checkTreeNode 12 85 15 [1,4,7,13,10,8,14,2,0,6,3] [] [] t202910 = true := by
  decide +kernel
def t202909 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202909_ok : checkTreeNode 12 85 15 [1,4,7,13,10,8,0,2,0,6,3] [14] [] t202909 = true := by
  decide +kernel
def t202908 : CertTree := (.conflictDup 5 7 7 11)
theorem t202908_ok : checkTreeNode 12 85 15 [1,4,7,0,8,10,14,2,13,6,3] [] [] t202908 = true := by
  decide +kernel
def t202907 : CertTree := (.conflictDup 3 5 8 11)
theorem t202907_ok : checkTreeNode 12 85 15 [1,4,7,14,8,10,0,2,13,6,3] [] [] t202907 = true := by
  decide +kernel
def t202906 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t202906_ok : checkTreeNode 12 85 15 [1,4,7,0,8,10,0,2,13,6,3] [14] [] t202906 = true := by
  decide +kernel
def t202905 : CertTree := (.conflictDup 5 7 8 11)
theorem t202905_ok : checkTreeNode 12 85 15 [1,4,7,0,8,10,13,2,14,6,3] [] [] t202905 = true := by
  decide +kernel
def t202904 : CertTree := (.conflictDup 1 4 5 8)
theorem t202904_ok : checkTreeNode 12 85 15 [1,4,7,14,8,10,13,2,0,6,3] [] [] t202904 = true := by
  decide +kernel
def t202903 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202903_ok : checkTreeNode 12 85 15 [1,4,7,0,8,10,13,2,0,6,3] [14] [] t202903 = true := by
  decide +kernel
def t202902 : CertTree := (.conflictDup 2 4 8 10)
theorem t202902_ok : checkTreeNode 12 85 15 [1,4,7,13,8,10,0,2,14,6,3] [] [] t202902 = true := by
  decide +kernel
def t202901 : CertTree := (.conflictDup 1 4 5 7)
theorem t202901_ok : checkTreeNode 12 85 15 [1,4,7,13,8,10,14,2,0,6,3] [] [] t202901 = true := by
  decide +kernel
def t202900 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202900_ok : checkTreeNode 12 85 15 [1,4,7,13,8,10,0,2,0,6,3] [14] [] t202900 = true := by
  decide +kernel
def t189764 : CertTree := (.conflictDup 5 7 7 9)
theorem t189764_ok : checkTreeNode 12 85 14 [1,4,0,12,11,7,8,2,13,6,3] [] [] t189764 = true := by
  decide +kernel
def t189763 : CertTree := (.conflictDup 1 3 5 8)
theorem t189763_ok : checkTreeNode 12 85 14 [1,4,13,12,11,7,8,2,0,6,3] [] [] t189763 = true := by
  decide +kernel
def t189762 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189762_ok : checkTreeNode 12 85 14 [1,4,0,12,11,7,8,2,0,6,3] [13] [] t189762 = true := by
  decide +kernel
def t189761 : CertTree := (.conflictDup 4 6 8 10)
theorem t189761_ok : checkTreeNode 12 85 14 [1,4,0,11,12,7,8,2,13,6,3] [] [] t189761 = true := by
  decide +kernel
def t189760 : CertTree := (.conflictDup 1 3 5 8)
theorem t189760_ok : checkTreeNode 12 85 14 [1,4,13,11,12,7,8,2,0,6,3] [] [] t189760 = true := by
  decide +kernel
def t189759 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189759_ok : checkTreeNode 12 85 14 [1,4,0,11,12,7,8,2,0,6,3] [13] [] t189759 = true := by
  decide +kernel
def t189758 : CertTree := (.branch false t202919 [(6,t202920),(8,t202921)])
theorem t189758_ok : checkTreeNode 12 85 14 [1,4,8,11,10,7,0,2,0,6,3] [] [] t189758 = true := by
  dsimp only [t189758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202919_ok,t202920_ok,t202921_ok]
  decide +kernel
def t189757 : CertTree := (.conflictDup 5 7 8 10)
theorem t189757_ok : checkTreeNode 12 85 14 [1,4,12,0,7,11,8,2,13,6,3] [] [] t189757 = true := by
  decide +kernel
def t189756 : CertTree := (.branch false t202917 [(8,t202918)])
theorem t189756_ok : checkTreeNode 12 85 14 [1,4,12,13,7,11,8,2,0,6,3] [] [] t189756 = true := by
  dsimp only [t189756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202917_ok,t202918_ok]
  decide +kernel
def t189755 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189755_ok : checkTreeNode 12 85 14 [1,4,12,0,7,11,8,2,0,6,3] [13] [] t189755 = true := by
  decide +kernel
def t189754 : CertTree := (.conflictDup 5 8 8 11)
theorem t189754_ok : checkTreeNode 12 85 14 [1,4,0,11,7,12,8,2,13,6,3] [] [] t189754 = true := by
  decide +kernel
def t189753 : CertTree := (.conflictDup 0 4 4 8)
theorem t189753_ok : checkTreeNode 12 85 14 [1,4,13,11,7,12,8,2,0,6,3] [] [] t189753 = true := by
  decide +kernel
def t189752 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189752_ok : checkTreeNode 12 85 14 [1,4,0,11,7,12,8,2,0,6,3] [13] [] t189752 = true := by
  decide +kernel
def t189751 : CertTree := (.conflictDup 2 4 6 9)
theorem t189751_ok : checkTreeNode 12 85 14 [1,4,12,11,7,0,8,2,13,6,3] [] [] t189751 = true := by
  decide +kernel
def t189750 : CertTree := (.conflictDup 2 4 5 8)
theorem t189750_ok : checkTreeNode 12 85 14 [1,4,12,11,7,13,8,2,0,6,3] [] [] t189750 = true := by
  decide +kernel
def t189749 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189749_ok : checkTreeNode 12 85 14 [1,4,12,11,7,0,8,2,0,6,3] [13] [] t189749 = true := by
  decide +kernel
def t189748 : CertTree := (.conflictDup 5 8 8 11)
theorem t189748_ok : checkTreeNode 12 85 14 [1,4,11,0,7,12,8,2,13,6,3] [] [] t189748 = true := by
  decide +kernel
def t189747 : CertTree := (.conflictDup 3 5 5 7)
theorem t189747_ok : checkTreeNode 12 85 14 [1,4,11,13,7,12,8,2,0,6,3] [] [] t189747 = true := by
  decide +kernel
def t189746 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189746_ok : checkTreeNode 12 85 14 [1,4,11,0,7,12,8,2,0,6,3] [13] [] t189746 = true := by
  decide +kernel
def t189745 : CertTree := (.conflictDup 3 5 8 10)
theorem t189745_ok : checkTreeNode 12 85 14 [1,4,11,12,7,0,8,2,13,6,3] [] [] t189745 = true := by
  decide +kernel
def t189744 : CertTree := (.conflictDup 2 4 5 8)
theorem t189744_ok : checkTreeNode 12 85 14 [1,4,11,12,7,13,8,2,0,6,3] [] [] t189744 = true := by
  decide +kernel
def t189743 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189743_ok : checkTreeNode 12 85 14 [1,4,11,12,7,0,8,2,0,6,3] [13] [] t189743 = true := by
  decide +kernel
def t189742 : CertTree := (.conflictDup 5 7 7 10)
theorem t189742_ok : checkTreeNode 12 85 14 [1,4,0,8,7,11,10,2,13,6,3] [] [] t189742 = true := by
  decide +kernel
def t189741 : CertTree := (.conflictDup 2 4 5 7)
theorem t189741_ok : checkTreeNode 12 85 14 [1,4,13,8,7,11,10,2,0,6,3] [] [] t189741 = true := by
  decide +kernel
def t189740 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189740_ok : checkTreeNode 12 85 14 [1,4,0,8,7,11,10,2,0,6,3] [13] [] t189740 = true := by
  decide +kernel
def t189739 : CertTree := (.conflictDup 5 8 8 11)
theorem t189739_ok : checkTreeNode 12 85 14 [1,4,0,7,11,12,8,2,13,6,3] [] [] t189739 = true := by
  decide +kernel
def t189738 : CertTree := (.conflictDup 2 4 5 7)
theorem t189738_ok : checkTreeNode 12 85 14 [1,4,13,7,11,12,8,2,0,6,3] [] [] t189738 = true := by
  decide +kernel
def t189737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189737_ok : checkTreeNode 12 85 14 [1,4,0,7,11,12,8,2,0,6,3] [13] [] t189737 = true := by
  decide +kernel
def t189736 : CertTree := (.conflictDup 2 4 8 10)
theorem t189736_ok : checkTreeNode 12 85 14 [1,4,12,7,11,0,8,2,13,6,3] [] [] t189736 = true := by
  decide +kernel
def t189735 : CertTree := (.conflictDup 1 4 5 8)
theorem t189735_ok : checkTreeNode 12 85 14 [1,4,12,7,11,13,8,2,0,6,3] [] [] t189735 = true := by
  decide +kernel
def t189734 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189734_ok : checkTreeNode 12 85 14 [1,4,12,7,11,0,8,2,0,6,3] [13] [] t189734 = true := by
  decide +kernel
def t189733 : CertTree := (.conflictDup 1 4 8 11)
theorem t189733_ok : checkTreeNode 12 85 14 [1,4,11,7,12,0,8,2,13,6,3] [] [] t189733 = true := by
  decide +kernel
def t189732 : CertTree := (.conflictDup 0 4 5 8)
theorem t189732_ok : checkTreeNode 12 85 14 [1,4,11,7,12,13,8,2,0,6,3] [] [] t189732 = true := by
  decide +kernel
def t189731 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189731_ok : checkTreeNode 12 85 14 [1,4,11,7,12,0,8,2,0,6,3] [13] [] t189731 = true := by
  decide +kernel
def t189730 : CertTree := (.conflictDup 4 6 8 10)
theorem t189730_ok : checkTreeNode 12 85 14 [1,4,0,7,8,11,10,2,13,6,3] [] [] t189730 = true := by
  decide +kernel
def t189729 : CertTree := (.branch false t202915 [(8,t202916)])
theorem t189729_ok : checkTreeNode 12 85 14 [1,4,13,7,8,11,10,2,0,6,3] [] [] t189729 = true := by
  dsimp only [t189729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202915_ok,t202916_ok]
  decide +kernel
def t189728 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189728_ok : checkTreeNode 12 85 14 [1,4,0,7,8,11,10,2,0,6,3] [13] [] t189728 = true := by
  decide +kernel
def t189727 : CertTree := (.dual 10001 [(1667,p 0x44839858841842082102),(1666,p 0x839c2108)] [])
theorem t189727_ok : checkTreeNode 12 85 14 [1,4,7,0,10,8,0,2,13,6,3] [] [] t189727 = true := by
  decide +kernel
def t189726 : CertTree := (.branch false t202912 [(3,t202913),(8,t202914)])
theorem t189726_ok : checkTreeNode 12 85 14 [1,4,7,0,10,8,13,2,0,6,3] [] [] t189726 = true := by
  dsimp only [t189726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202912_ok,t202913_ok,t202914_ok]
  decide +kernel
def t189725 : CertTree := (.branch false t202909 [(6,t202910),(8,t202911)])
theorem t189725_ok : checkTreeNode 12 85 14 [1,4,7,13,10,8,0,2,0,6,3] [] [] t189725 = true := by
  dsimp only [t189725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202909_ok,t202910_ok,t202911_ok]
  decide +kernel
def t189724 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t189724_ok : checkTreeNode 12 85 14 [1,4,7,0,10,8,0,2,0,6,3] [13] [] t189724 = true := by
  decide +kernel
def t189723 : CertTree := (.branch false t202906 [(3,t202907),(6,t202908)])
theorem t189723_ok : checkTreeNode 12 85 14 [1,4,7,0,8,10,0,2,13,6,3] [] [] t189723 = true := by
  dsimp only [t189723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202906_ok,t202907_ok,t202908_ok]
  decide +kernel
def t189722 : CertTree := (.branch false t202903 [(3,t202904),(8,t202905)])
theorem t189722_ok : checkTreeNode 12 85 14 [1,4,7,0,8,10,13,2,0,6,3] [] [] t189722 = true := by
  dsimp only [t189722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202903_ok,t202904_ok,t202905_ok]
  decide +kernel
def t189721 : CertTree := (.branch false t202900 [(6,t202901),(8,t202902)])
theorem t189721_ok : checkTreeNode 12 85 14 [1,4,7,13,8,10,0,2,0,6,3] [] [] t189721 = true := by
  dsimp only [t189721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202900_ok,t202901_ok,t202902_ok]
  decide +kernel
def t189720 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t189720_ok : checkTreeNode 12 85 14 [1,4,7,0,8,10,0,2,0,6,3] [13] [] t189720 = true := by
  decide +kernel
def t163573 : CertTree := (.conflictDup 4 6 8 10)
theorem t163573_ok : checkTreeNode 12 85 13 [1,4,0,0,11,7,8,2,12,6,3] [] [] t163573 = true := by
  decide +kernel
def t163572 : CertTree := (.branch false t189762 [(2,t189763),(8,t189764)])
theorem t163572_ok : checkTreeNode 12 85 13 [1,4,0,12,11,7,8,2,0,6,3] [] [] t163572 = true := by
  dsimp only [t163572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189762_ok,t189763_ok,t189764_ok]
  decide +kernel
def t163571 : CertTree := (.conflictDup 0 3 5 8)
theorem t163571_ok : checkTreeNode 12 85 13 [1,4,12,0,11,7,8,2,0,6,3] [] [] t163571 = true := by
  decide +kernel
def t163570 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163570_ok : checkTreeNode 12 85 13 [1,4,0,0,11,7,8,2,0,6,3] [12] [] t163570 = true := by
  decide +kernel
def t163569 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163569_ok : checkTreeNode 12 85 13 [1,4,0,11,0,7,8,2,12,6,3] [] [] t163569 = true := by
  decide +kernel
def t163568 : CertTree := (.branch false t189759 [(2,t189760),(8,t189761)])
theorem t163568_ok : checkTreeNode 12 85 13 [1,4,0,11,12,7,8,2,0,6,3] [] [] t163568 = true := by
  dsimp only [t163568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189759_ok,t189760_ok,t189761_ok]
  decide +kernel
def t163567 : CertTree := (.conflictDup 0 3 5 8)
theorem t163567_ok : checkTreeNode 12 85 13 [1,4,12,11,0,7,8,2,0,6,3] [] [] t163567 = true := by
  decide +kernel
def t163566 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163566_ok : checkTreeNode 12 85 13 [1,4,0,11,0,7,8,2,0,6,3] [12] [] t163566 = true := by
  decide +kernel
def t163565 : CertTree := (.conflictDup 5 7 7 10)
theorem t163565_ok : checkTreeNode 12 85 13 [1,4,0,10,8,7,12,2,11,6,3] [] [] t163565 = true := by
  decide +kernel
def t163564 : CertTree := (.conflictDup 0 3 8 10)
theorem t163564_ok : checkTreeNode 12 85 13 [1,4,12,10,8,7,0,2,11,6,3] [] [] t163564 = true := by
  decide +kernel
def t163563 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163563_ok : checkTreeNode 12 85 13 [1,4,0,10,8,7,0,2,11,6,3] [12] [] t163563 = true := by
  decide +kernel
def t163562 : CertTree := (.conflictDup 3 5 8 10)
theorem t163562_ok : checkTreeNode 12 85 13 [1,4,11,8,10,7,0,2,12,6,3] [] [] t163562 = true := by
  decide +kernel
def t163561 : CertTree := (.conflictDup 2 4 5 7)
theorem t163561_ok : checkTreeNode 12 85 13 [1,4,11,8,10,7,12,2,0,6,3] [] [] t163561 = true := by
  decide +kernel
def t163560 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163560_ok : checkTreeNode 12 85 13 [1,4,11,8,10,7,0,2,0,6,3] [12] [] t163560 = true := by
  decide +kernel
def t163559 : CertTree := (.advance 0 3 t189758)
theorem t163559_ok : checkTreeNode 12 85 13 [1,4,8,11,10,7,0,2,0,6,3] [] [] t163559 = true := by
  dsimp only [t163559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189758_ok]
  decide +kernel
def t163558 : CertTree := (.conflictDup 5 8 8 11)
theorem t163558_ok : checkTreeNode 12 85 13 [1,4,0,0,7,11,8,2,12,6,3] [] [] t163558 = true := by
  decide +kernel
def t163557 : CertTree := (.conflictDup 3 5 5 7)
theorem t163557_ok : checkTreeNode 12 85 13 [1,4,0,12,7,11,8,2,0,6,3] [] [] t163557 = true := by
  decide +kernel
def t163556 : CertTree := (.branch false t189755 [(3,t189756),(8,t189757)])
theorem t163556_ok : checkTreeNode 12 85 13 [1,4,12,0,7,11,8,2,0,6,3] [] [] t163556 = true := by
  dsimp only [t163556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189755_ok,t189756_ok,t189757_ok]
  decide +kernel
def t163555 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163555_ok : checkTreeNode 12 85 13 [1,4,0,0,7,11,8,2,0,6,3] [12] [] t163555 = true := by
  decide +kernel
def t163554 : CertTree := (.conflictDup 3 5 8 10)
theorem t163554_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,8,2,12,6,3] [] [] t163554 = true := by
  decide +kernel
def t163553 : CertTree := (.branch false t189752 [(2,t189753),(8,t189754)])
theorem t163553_ok : checkTreeNode 12 85 13 [1,4,0,11,7,12,8,2,0,6,3] [] [] t163553 = true := by
  dsimp only [t163553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189752_ok,t189753_ok,t189754_ok]
  decide +kernel
def t163552 : CertTree := (.branch false t189749 [(5,t189750),(8,t189751)])
theorem t163552_ok : checkTreeNode 12 85 13 [1,4,12,11,7,0,8,2,0,6,3] [] [] t163552 = true := by
  dsimp only [t163552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189749_ok,t189750_ok,t189751_ok]
  decide +kernel
def t163551 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163551_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,8,2,0,6,3] [12] [] t163551 = true := by
  decide +kernel
def t163550 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t163550_ok : checkTreeNode 12 85 13 [1,4,11,0,7,0,8,2,12,6,3] [] [] t163550 = true := by
  decide +kernel
def t163549 : CertTree := (.branch false t189746 [(3,t189747),(8,t189748)])
theorem t163549_ok : checkTreeNode 12 85 13 [1,4,11,0,7,12,8,2,0,6,3] [] [] t163549 = true := by
  dsimp only [t163549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189746_ok,t189747_ok,t189748_ok]
  decide +kernel
def t163548 : CertTree := (.branch false t189743 [(5,t189744),(8,t189745)])
theorem t163548_ok : checkTreeNode 12 85 13 [1,4,11,12,7,0,8,2,0,6,3] [] [] t163548 = true := by
  dsimp only [t163548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189743_ok,t189744_ok,t189745_ok]
  decide +kernel
def t163547 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163547_ok : checkTreeNode 12 85 13 [1,4,11,0,7,0,8,2,0,6,3] [12] [] t163547 = true := by
  decide +kernel
def t163546 : CertTree := (.conflictDup 5 8 8 11)
theorem t163546_ok : checkTreeNode 12 85 13 [1,4,0,10,7,8,11,2,12,6,3] [] [] t163546 = true := by
  decide +kernel
def t163545 : CertTree := (.conflictDup 1 4 4 7)
theorem t163545_ok : checkTreeNode 12 85 13 [1,4,12,10,7,8,11,2,0,6,3] [] [] t163545 = true := by
  decide +kernel
def t163544 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163544_ok : checkTreeNode 12 85 13 [1,4,0,10,7,8,11,2,0,6,3] [12] [] t163544 = true := by
  decide +kernel
def t163543 : CertTree := (.branch false t189740 [(2,t189741),(8,t189742)])
theorem t163543_ok : checkTreeNode 12 85 13 [1,4,0,8,7,11,10,2,0,6,3] [] [] t163543 = true := by
  dsimp only [t163543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189740_ok,t189741_ok,t189742_ok]
  decide +kernel
def t163542 : CertTree := (.conflictDup 5 7 8 11)
theorem t163542_ok : checkTreeNode 12 85 13 [1,4,0,8,7,10,11,2,12,6,3] [] [] t163542 = true := by
  decide +kernel
def t163541 : CertTree := (.conflictDup 0 3 4 6)
theorem t163541_ok : checkTreeNode 12 85 13 [1,4,12,8,7,10,11,2,0,6,3] [] [] t163541 = true := by
  decide +kernel
def t163540 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163540_ok : checkTreeNode 12 85 13 [1,4,0,8,7,10,11,2,0,6,3] [12] [] t163540 = true := by
  decide +kernel
def t163539 : CertTree := (.conflictDup 5 8 8 11)
theorem t163539_ok : checkTreeNode 12 85 13 [1,4,0,7,0,11,8,2,12,6,3] [] [] t163539 = true := by
  decide +kernel
def t163538 : CertTree := (.conflictDup 3 5 5 7)
theorem t163538_ok : checkTreeNode 12 85 13 [1,4,0,7,12,11,8,2,0,6,3] [] [] t163538 = true := by
  decide +kernel
def t163537 : CertTree := (.conflictDup 2 4 5 7)
theorem t163537_ok : checkTreeNode 12 85 13 [1,4,12,7,0,11,8,2,0,6,3] [] [] t163537 = true := by
  decide +kernel
def t163536 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163536_ok : checkTreeNode 12 85 13 [1,4,0,7,0,11,8,2,0,6,3] [12] [] t163536 = true := by
  decide +kernel
def t163535 : CertTree := (.conflictDup 3 5 8 10)
theorem t163535_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,8,2,12,6,3] [] [] t163535 = true := by
  decide +kernel
def t163534 : CertTree := (.branch false t189737 [(2,t189738),(8,t189739)])
theorem t163534_ok : checkTreeNode 12 85 13 [1,4,0,7,11,12,8,2,0,6,3] [] [] t163534 = true := by
  dsimp only [t163534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189737_ok,t189738_ok,t189739_ok]
  decide +kernel
def t163533 : CertTree := (.branch false t189734 [(5,t189735),(8,t189736)])
theorem t163533_ok : checkTreeNode 12 85 13 [1,4,12,7,11,0,8,2,0,6,3] [] [] t163533 = true := by
  dsimp only [t163533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189734_ok,t189735_ok,t189736_ok]
  decide +kernel
def t163532 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163532_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,8,2,0,6,3] [12] [] t163532 = true := by
  decide +kernel
def t163531 : CertTree := (.conflictDup 2 4 8 10)
theorem t163531_ok : checkTreeNode 12 85 13 [1,4,11,7,0,0,8,2,12,6,3] [] [] t163531 = true := by
  decide +kernel
def t163530 : CertTree := (.conflictDup 1 4 5 8)
theorem t163530_ok : checkTreeNode 12 85 13 [1,4,11,7,0,12,8,2,0,6,3] [] [] t163530 = true := by
  decide +kernel
def t163529 : CertTree := (.branch false t189731 [(5,t189732),(8,t189733)])
theorem t163529_ok : checkTreeNode 12 85 13 [1,4,11,7,12,0,8,2,0,6,3] [] [] t163529 = true := by
  dsimp only [t163529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189731_ok,t189732_ok,t189733_ok]
  decide +kernel
def t163528 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t163528_ok : checkTreeNode 12 85 13 [1,4,11,7,0,0,8,2,0,6,3] [12] [] t163528 = true := by
  decide +kernel
def t163527 : CertTree := (.conflictDup 5 8 8 11)
theorem t163527_ok : checkTreeNode 12 85 13 [1,4,0,7,10,8,11,2,12,6,3] [] [] t163527 = true := by
  decide +kernel
def t163526 : CertTree := (.conflictDup 2 4 5 7)
theorem t163526_ok : checkTreeNode 12 85 13 [1,4,12,7,10,8,11,2,0,6,3] [] [] t163526 = true := by
  decide +kernel
def t163525 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163525_ok : checkTreeNode 12 85 13 [1,4,0,7,10,8,11,2,0,6,3] [12] [] t163525 = true := by
  decide +kernel
def t163524 : CertTree := (.conflictDup 1 4 8 11)
theorem t163524_ok : checkTreeNode 12 85 13 [1,4,10,7,11,8,0,2,12,6,3] [] [] t163524 = true := by
  decide +kernel
def t163523 : CertTree := (.conflictDup 1 3 6 8)
theorem t163523_ok : checkTreeNode 12 85 13 [1,4,10,7,11,8,12,2,0,6,3] [] [] t163523 = true := by
  decide +kernel
def t163522 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163522_ok : checkTreeNode 12 85 13 [1,4,10,7,11,8,0,2,0,6,3] [12] [] t163522 = true := by
  decide +kernel
def t163521 : CertTree := (.branch false t189728 [(2,t189729),(8,t189730)])
theorem t163521_ok : checkTreeNode 12 85 13 [1,4,0,7,8,11,10,2,0,6,3] [] [] t163521 = true := by
  dsimp only [t163521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189728_ok,t189729_ok,t189730_ok]
  decide +kernel
def t163520 : CertTree := (.conflictDup 5 7 7 11)
theorem t163520_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,12,2,11,6,3] [] [] t163520 = true := by
  decide +kernel
def t163519 : CertTree := (.conflictDup 0 3 8 10)
theorem t163519_ok : checkTreeNode 12 85 13 [1,4,12,7,8,10,0,2,11,6,3] [] [] t163519 = true := by
  decide +kernel
def t163518 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163518_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,0,2,11,6,3] [12] [] t163518 = true := by
  decide +kernel
def t163517 : CertTree := (.conflictDup 5 7 8 11)
theorem t163517_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,11,2,12,6,3] [] [] t163517 = true := by
  decide +kernel
def t163516 : CertTree := (.conflictDup 1 4 5 8)
theorem t163516_ok : checkTreeNode 12 85 13 [1,4,12,7,8,10,11,2,0,6,3] [] [] t163516 = true := by
  decide +kernel
def t163515 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163515_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,11,2,0,6,3] [12] [] t163515 = true := by
  decide +kernel
def t163514 : CertTree := (.branch false t189724 [(3,t189725),(6,t189726),(8,t189727)])
theorem t163514_ok : checkTreeNode 12 85 13 [1,4,7,0,10,8,0,2,0,6,3] [] [] t163514 = true := by
  dsimp only [t163514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189724_ok,t189725_ok,t189726_ok,t189727_ok]
  decide +kernel
def t163513 : CertTree := (.branch false t189720 [(3,t189721),(6,t189722),(8,t189723)])
theorem t163513_ok : checkTreeNode 12 85 13 [1,4,7,0,8,10,0,2,0,6,3] [] [] t163513 = true := by
  dsimp only [t163513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189720_ok,t189721_ok,t189722_ok,t189723_ok]
  decide +kernel
def t125937 : CertTree := (.conflictDup 5 8 8 10)
theorem t125937_ok : checkTreeNode 12 85 12 [1,4,0,0,0,7,8,2,11,6,3] [] [] t125937 = true := by
  decide +kernel
def t125936 : CertTree := (.branch false t163570 [(2,t163571),(3,t163572),(8,t163573)])
theorem t125936_ok : checkTreeNode 12 85 12 [1,4,0,0,11,7,8,2,0,6,3] [] [] t125936 = true := by
  dsimp only [t125936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163570_ok,t163571_ok,t163572_ok,t163573_ok]
  decide +kernel
def t125935 : CertTree := (.branch false t163566 [(2,t163567),(4,t163568),(8,t163569)])
theorem t125935_ok : checkTreeNode 12 85 12 [1,4,0,11,0,7,8,2,0,6,3] [] [] t125935 = true := by
  dsimp only [t125935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163566_ok,t163567_ok,t163568_ok,t163569_ok]
  decide +kernel
def t125934 : CertTree := (.conflictDup 1 3 5 7)
theorem t125934_ok : checkTreeNode 12 85 12 [1,4,11,0,0,7,8,2,0,6,3] [] [] t125934 = true := by
  decide +kernel
def t125933 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t125933_ok : checkTreeNode 12 85 12 [1,4,0,0,0,7,8,2,0,6,3] [11] [] t125933 = true := by
  decide +kernel
def t125932 : CertTree := (.conflictDup 5 7 7 10)
theorem t125932_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,11,2,10,6,3] [] [] t125932 = true := by
  decide +kernel
def t125931 : CertTree := (.conflictDup 3 5 8 11)
theorem t125931_ok : checkTreeNode 12 85 12 [1,4,0,11,8,7,0,2,10,6,3] [] [] t125931 = true := by
  decide +kernel
def t125930 : CertTree := (.conflictDup 0 3 8 10)
theorem t125930_ok : checkTreeNode 12 85 12 [1,4,11,0,8,7,0,2,10,6,3] [] [] t125930 = true := by
  decide +kernel
def t125929 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t125929_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,0,2,10,6,3] [11] [] t125929 = true := by
  decide +kernel
def t125928 : CertTree := (.conflictDup 5 7 8 10)
theorem t125928_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,10,2,11,6,3] [] [] t125928 = true := by
  decide +kernel
def t125927 : CertTree := (.conflictDup 3 5 5 8)
theorem t125927_ok : checkTreeNode 12 85 12 [1,4,0,11,8,7,10,2,0,6,3] [] [] t125927 = true := by
  decide +kernel
def t125926 : CertTree := (.conflictDup 1 3 4 6)
theorem t125926_ok : checkTreeNode 12 85 12 [1,4,11,0,8,7,10,2,0,6,3] [] [] t125926 = true := by
  decide +kernel
def t125925 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t125925_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,10,2,0,6,3] [11] [] t125925 = true := by
  decide +kernel
def t125924 : CertTree := (.branch false t163563 [(2,t163564),(6,t163565)])
theorem t125924_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,0,2,11,6,3] [] [] t125924 = true := by
  dsimp only [t125924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163563_ok,t163564_ok,t163565_ok]
  decide +kernel
def t125923 : CertTree := (.conflictDup 3 5 5 7)
theorem t125923_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,11,2,0,6,3] [] [] t125923 = true := by
  decide +kernel
def t125922 : CertTree := (.conflictDup 1 3 4 6)
theorem t125922_ok : checkTreeNode 12 85 12 [1,4,11,10,8,7,0,2,0,6,3] [] [] t125922 = true := by
  decide +kernel
def t125921 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125921_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,0,2,0,6,3] [11] [] t125921 = true := by
  decide +kernel
def t125920 : CertTree := (.conflictDup 5 7 8 10)
theorem t125920_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,10,2,11,6,3] [] [] t125920 = true := by
  decide +kernel
def t125919 : CertTree := (.conflictDup 3 5 5 8)
theorem t125919_ok : checkTreeNode 12 85 12 [1,4,0,8,11,7,10,2,0,6,3] [] [] t125919 = true := by
  decide +kernel
def t125918 : CertTree := (.conflictDup 2 4 5 8)
theorem t125918_ok : checkTreeNode 12 85 12 [1,4,11,8,0,7,10,2,0,6,3] [] [] t125918 = true := by
  decide +kernel
def t125917 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125917_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,10,2,0,6,3] [11] [] t125917 = true := by
  decide +kernel
def t125916 : CertTree := (.conflictDup 4 6 8 10)
theorem t125916_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,0,2,11,6,3] [] [] t125916 = true := by
  decide +kernel
def t125915 : CertTree := (.conflictDup 3 5 5 7)
theorem t125915_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,11,2,0,6,3] [] [] t125915 = true := by
  decide +kernel
def t125914 : CertTree := (.branch false t163560 [(6,t163561),(8,t163562)])
theorem t125914_ok : checkTreeNode 12 85 12 [1,4,11,8,10,7,0,2,0,6,3] [] [] t125914 = true := by
  dsimp only [t125914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163560_ok,t163561_ok,t163562_ok]
  decide +kernel
def t125913 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125913_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,0,2,0,6,3] [11] [] t125913 = true := by
  decide +kernel
def t125912 : CertTree := (.conflictDup 1 4 7 11)
theorem t125912_ok : checkTreeNode 12 85 12 [1,4,10,8,0,7,0,2,11,6,3] [] [] t125912 = true := by
  decide +kernel
def t125911 : CertTree := (.conflictDup 2 4 5 7)
theorem t125911_ok : checkTreeNode 12 85 12 [1,4,10,8,0,7,11,2,0,6,3] [] [] t125911 = true := by
  decide +kernel
def t125910 : CertTree := (.conflictDup 2 4 4 6)
theorem t125910_ok : checkTreeNode 12 85 12 [1,4,10,8,11,7,0,2,0,6,3] [] [] t125910 = true := by
  decide +kernel
def t125909 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125909_ok : checkTreeNode 12 85 12 [1,4,10,8,0,7,0,2,0,6,3] [11] [] t125909 = true := by
  decide +kernel
def t125908 : CertTree := (.conflictDup 4 6 8 10)
theorem t125908_ok : checkTreeNode 12 85 12 [1,4,8,0,10,7,0,2,11,6,3] [] [] t125908 = true := by
  decide +kernel
def t125907 : CertTree := (.conflictDup 0 3 6 8)
theorem t125907_ok : checkTreeNode 12 85 12 [1,4,8,0,10,7,11,2,0,6,3] [] [] t125907 = true := by
  decide +kernel
def t125906 : CertTree := (.advance 1 3 t163559)
theorem t125906_ok : checkTreeNode 12 85 12 [1,4,8,11,10,7,0,2,0,6,3] [] [] t125906 = true := by
  dsimp only [t125906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163559_ok]
  decide +kernel
def t125905 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125905_ok : checkTreeNode 12 85 12 [1,4,8,0,10,7,0,2,0,6,3] [11] [] t125905 = true := by
  decide +kernel
def t125904 : CertTree := (.conflictDup 1 4 7 11)
theorem t125904_ok : checkTreeNode 12 85 12 [1,4,8,10,0,7,0,2,11,6,3] [] [] t125904 = true := by
  decide +kernel
def t125903 : CertTree := (.conflictDup 0 3 6 8)
theorem t125903_ok : checkTreeNode 12 85 12 [1,4,8,10,0,7,11,2,0,6,3] [] [] t125903 = true := by
  decide +kernel
def t125902 : CertTree := (.conflictDup 2 4 4 6)
theorem t125902_ok : checkTreeNode 12 85 12 [1,4,8,10,11,7,0,2,0,6,3] [] [] t125902 = true := by
  decide +kernel
def t125901 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125901_ok : checkTreeNode 12 85 12 [1,4,8,10,0,7,0,2,0,6,3] [11] [] t125901 = true := by
  decide +kernel
def t125900 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t125900_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,8,2,11,6,3] [] [] t125900 = true := by
  decide +kernel
def t125899 : CertTree := (.branch false t163555 [(2,t163556),(3,t163557),(8,t163558)])
theorem t125899_ok : checkTreeNode 12 85 12 [1,4,0,0,7,11,8,2,0,6,3] [] [] t125899 = true := by
  dsimp only [t125899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163555_ok,t163556_ok,t163557_ok,t163558_ok]
  decide +kernel
def t125898 : CertTree := (.branch false t163551 [(2,t163552),(5,t163553),(8,t163554)])
theorem t125898_ok : checkTreeNode 12 85 12 [1,4,0,11,7,0,8,2,0,6,3] [] [] t125898 = true := by
  dsimp only [t125898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163551_ok,t163552_ok,t163553_ok,t163554_ok]
  decide +kernel
def t125897 : CertTree := (.branch false t163547 [(3,t163548),(5,t163549),(8,t163550)])
theorem t125897_ok : checkTreeNode 12 85 12 [1,4,11,0,7,0,8,2,0,6,3] [] [] t125897 = true := by
  dsimp only [t125897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163547_ok,t163548_ok,t163549_ok,t163550_ok]
  decide +kernel
def t125896 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t125896_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,8,2,0,6,3] [11] [] t125896 = true := by
  decide +kernel
def t125895 : CertTree := (.conflictDup 5 7 8 11)
theorem t125895_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,11,2,10,6,3] [] [] t125895 = true := by
  decide +kernel
def t125894 : CertTree := (.conflictDup 3 5 7 10)
theorem t125894_ok : checkTreeNode 12 85 12 [1,4,0,11,7,8,0,2,10,6,3] [] [] t125894 = true := by
  decide +kernel
def t125893 : CertTree := (.conflictDup 0 3 8 10)
theorem t125893_ok : checkTreeNode 12 85 12 [1,4,11,0,7,8,0,2,10,6,3] [] [] t125893 = true := by
  decide +kernel
def t125892 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t125892_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,0,2,10,6,3] [11] [] t125892 = true := by
  decide +kernel
def t125891 : CertTree := (.conflictDup 5 8 8 11)
theorem t125891_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,10,2,11,6,3] [] [] t125891 = true := by
  decide +kernel
def t125890 : CertTree := (.conflictDup 3 5 5 7)
theorem t125890_ok : checkTreeNode 12 85 12 [1,4,0,11,7,8,10,2,0,6,3] [] [] t125890 = true := by
  decide +kernel
def t125889 : CertTree := (.conflictDup 1 3 4 6)
theorem t125889_ok : checkTreeNode 12 85 12 [1,4,11,0,7,8,10,2,0,6,3] [] [] t125889 = true := by
  decide +kernel
def t125888 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t125888_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,10,2,0,6,3] [11] [] t125888 = true := by
  decide +kernel
def t125887 : CertTree := (.conflictDup 3 5 8 10)
theorem t125887_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,0,2,11,6,3] [] [] t125887 = true := by
  decide +kernel
def t125886 : CertTree := (.branch false t163544 [(2,t163545),(8,t163546)])
theorem t125886_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,11,2,0,6,3] [] [] t125886 = true := by
  dsimp only [t125886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163544_ok,t163545_ok,t163546_ok]
  decide +kernel
def t125885 : CertTree := (.conflictDup 1 3 4 6)
theorem t125885_ok : checkTreeNode 12 85 12 [1,4,11,10,7,8,0,2,0,6,3] [] [] t125885 = true := by
  decide +kernel
def t125884 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125884_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,0,2,0,6,3] [11] [] t125884 = true := by
  decide +kernel
def t125883 : CertTree := (.dual 7 [(1,p 0x44831431882c418820c2)] [])
theorem t125883_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,11,2,10,6,3] [] [] t125883 = true := by
  decide +kernel
def t125882 : CertTree := (.conflictDup 4 6 7 10)
theorem t125882_ok : checkTreeNode 12 85 12 [1,4,0,8,7,11,0,2,10,6,3] [] [] t125882 = true := by
  decide +kernel
def t125881 : CertTree := (.conflictDup 2 4 8 11)
theorem t125881_ok : checkTreeNode 12 85 12 [1,4,11,8,7,0,0,2,10,6,3] [] [] t125881 = true := by
  decide +kernel
def t125880 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t125880_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,0,2,10,6,3] [11] [] t125880 = true := by
  decide +kernel
def t125879 : CertTree := (.dual 7 [(1,p 0x44831431882c418820c2)] [])
theorem t125879_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,10,2,11,6,3] [] [] t125879 = true := by
  decide +kernel
def t125878 : CertTree := (.advance 6 8 t163543)
theorem t125878_ok : checkTreeNode 12 85 12 [1,4,0,8,7,11,10,2,0,6,3] [] [] t125878 = true := by
  dsimp only [t125878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163543_ok]
  decide +kernel
def t125877 : CertTree := (.conflictDup 1 3 3 5)
theorem t125877_ok : checkTreeNode 12 85 12 [1,4,11,8,7,0,10,2,0,6,3] [] [] t125877 = true := by
  decide +kernel
def t125876 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t125876_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,10,2,0,6,3] [11] [] t125876 = true := by
  decide +kernel
def t125875 : CertTree := (.conflictDup 4 6 8 10)
theorem t125875_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,0,2,11,6,3] [] [] t125875 = true := by
  decide +kernel
def t125874 : CertTree := (.branch false t163540 [(2,t163541),(8,t163542)])
theorem t125874_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,11,2,0,6,3] [] [] t125874 = true := by
  dsimp only [t125874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163540_ok,t163541_ok,t163542_ok]
  decide +kernel
def t125873 : CertTree := (.conflictDup 1 3 3 5)
theorem t125873_ok : checkTreeNode 12 85 12 [1,4,11,8,7,10,0,2,0,6,3] [] [] t125873 = true := by
  decide +kernel
def t125872 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125872_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,0,2,0,6,3] [11] [] t125872 = true := by
  decide +kernel
def t125871 : CertTree := (.conflictDup 4 6 8 10)
theorem t125871_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,0,2,11,6,3] [] [] t125871 = true := by
  decide +kernel
def t125870 : CertTree := (.conflictDup 0 3 6 8)
theorem t125870_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,11,2,0,6,3] [] [] t125870 = true := by
  decide +kernel
def t125869 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t125869_ok : checkTreeNode 12 85 12 [1,4,8,11,7,10,0,2,0,6,3] [] [] t125869 = true := by
  decide +kernel
def t125868 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125868_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,0,2,0,6,3] [11] [] t125868 = true := by
  decide +kernel
def t125867 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t125867_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,8,2,11,6,3] [] [] t125867 = true := by
  decide +kernel
def t125866 : CertTree := (.branch false t163536 [(2,t163537),(4,t163538),(8,t163539)])
theorem t125866_ok : checkTreeNode 12 85 12 [1,4,0,7,0,11,8,2,0,6,3] [] [] t125866 = true := by
  dsimp only [t125866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163536_ok,t163537_ok,t163538_ok,t163539_ok]
  decide +kernel
def t125865 : CertTree := (.branch false t163532 [(2,t163533),(5,t163534),(8,t163535)])
theorem t125865_ok : checkTreeNode 12 85 12 [1,4,0,7,11,0,8,2,0,6,3] [] [] t125865 = true := by
  dsimp only [t125865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163532_ok,t163533_ok,t163534_ok,t163535_ok]
  decide +kernel
def t125864 : CertTree := (.branch false t163528 [(4,t163529),(5,t163530),(8,t163531)])
theorem t125864_ok : checkTreeNode 12 85 12 [1,4,11,7,0,0,8,2,0,6,3] [] [] t125864 = true := by
  dsimp only [t125864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163528_ok,t163529_ok,t163530_ok,t163531_ok]
  decide +kernel
def t125863 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t125863_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,8,2,0,6,3] [11] [] t125863 = true := by
  decide +kernel
def t125862 : CertTree := (.conflictDup 5 8 8 11)
theorem t125862_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,10,2,11,6,3] [] [] t125862 = true := by
  decide +kernel
def t125861 : CertTree := (.conflictDup 3 5 5 7)
theorem t125861_ok : checkTreeNode 12 85 12 [1,4,0,7,11,8,10,2,0,6,3] [] [] t125861 = true := by
  decide +kernel
def t125860 : CertTree := (.conflictDup 2 4 5 7)
theorem t125860_ok : checkTreeNode 12 85 12 [1,4,11,7,0,8,10,2,0,6,3] [] [] t125860 = true := by
  decide +kernel
def t125859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125859_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,10,2,0,6,3] [11] [] t125859 = true := by
  decide +kernel
def t125858 : CertTree := (.conflictDup 3 5 8 10)
theorem t125858_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,0,2,11,6,3] [] [] t125858 = true := by
  decide +kernel
def t125857 : CertTree := (.branch false t163525 [(2,t163526),(8,t163527)])
theorem t125857_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,11,2,0,6,3] [] [] t125857 = true := by
  dsimp only [t125857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163525_ok,t163526_ok,t163527_ok]
  decide +kernel
def t125856 : CertTree := (.conflictDup 2 4 4 6)
theorem t125856_ok : checkTreeNode 12 85 12 [1,4,11,7,10,8,0,2,0,6,3] [] [] t125856 = true := by
  decide +kernel
def t125855 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125855_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,0,2,0,6,3] [11] [] t125855 = true := by
  decide +kernel
def t125854 : CertTree := (.conflictDup 2 4 8 10)
theorem t125854_ok : checkTreeNode 12 85 12 [1,4,10,7,0,8,0,2,11,6,3] [] [] t125854 = true := by
  decide +kernel
def t125853 : CertTree := (.conflictDup 1 4 5 8)
theorem t125853_ok : checkTreeNode 12 85 12 [1,4,10,7,0,8,11,2,0,6,3] [] [] t125853 = true := by
  decide +kernel
def t125852 : CertTree := (.branch false t163522 [(6,t163523),(8,t163524)])
theorem t125852_ok : checkTreeNode 12 85 12 [1,4,10,7,11,8,0,2,0,6,3] [] [] t125852 = true := by
  dsimp only [t125852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163522_ok,t163523_ok,t163524_ok]
  decide +kernel
def t125851 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125851_ok : checkTreeNode 12 85 12 [1,4,10,7,0,8,0,2,0,6,3] [11] [] t125851 = true := by
  decide +kernel
def t125850 : CertTree := (.dual 7 [(1,p 0x44831431882c418820c2)] [])
theorem t125850_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,11,2,10,6,3] [] [] t125850 = true := by
  decide +kernel
def t125849 : CertTree := (.conflictDup 4 6 8 11)
theorem t125849_ok : checkTreeNode 12 85 12 [1,4,0,7,8,11,0,2,10,6,3] [] [] t125849 = true := by
  decide +kernel
def t125848 : CertTree := (.conflictDup 0 3 8 10)
theorem t125848_ok : checkTreeNode 12 85 12 [1,4,11,7,8,0,0,2,10,6,3] [] [] t125848 = true := by
  decide +kernel
def t125847 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t125847_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,0,2,10,6,3] [11] [] t125847 = true := by
  decide +kernel
def t125846 : CertTree := (.dual 7 [(1,p 0x44831431882c418820c2)] [])
theorem t125846_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,10,2,11,6,3] [] [] t125846 = true := by
  decide +kernel
def t125845 : CertTree := (.advance 6 8 t163521)
theorem t125845_ok : checkTreeNode 12 85 12 [1,4,0,7,8,11,10,2,0,6,3] [] [] t125845 = true := by
  dsimp only [t125845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163521_ok]
  decide +kernel
def t125844 : CertTree := (.conflictDup 1 3 3 5)
theorem t125844_ok : checkTreeNode 12 85 12 [1,4,11,7,8,0,10,2,0,6,3] [] [] t125844 = true := by
  decide +kernel
def t125843 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t125843_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,10,2,0,6,3] [11] [] t125843 = true := by
  decide +kernel
def t125842 : CertTree := (.branch false t163518 [(2,t163519),(6,t163520)])
theorem t125842_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,0,2,11,6,3] [] [] t125842 = true := by
  dsimp only [t125842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163518_ok,t163519_ok,t163520_ok]
  decide +kernel
def t125841 : CertTree := (.branch false t163515 [(2,t163516),(8,t163517)])
theorem t125841_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,11,2,0,6,3] [] [] t125841 = true := by
  dsimp only [t125841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163515_ok,t163516_ok,t163517_ok]
  decide +kernel
def t125840 : CertTree := (.conflictDup 2 4 4 6)
theorem t125840_ok : checkTreeNode 12 85 12 [1,4,11,7,8,10,0,2,0,6,3] [] [] t125840 = true := by
  decide +kernel
def t125839 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125839_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,0,2,0,6,3] [11] [] t125839 = true := by
  decide +kernel
def t125838 : CertTree := (.advance 0 3 t163514)
theorem t125838_ok : checkTreeNode 12 85 12 [1,4,7,0,10,8,0,2,0,6,3] [] [] t125838 = true := by
  dsimp only [t125838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163514_ok]
  decide +kernel
def t125837 : CertTree := (.advance 0 3 t163513)
theorem t125837_ok : checkTreeNode 12 85 12 [1,4,7,0,8,10,0,2,0,6,3] [] [] t125837 = true := by
  dsimp only [t125837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163513_ok]
  decide +kernel
def t88943 : CertTree := (.branch false t125933 [(2,t125934),(3,t125935),(4,t125936),(8,t125937)])
theorem t88943_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,8,2,0,6,3] [] [] t88943 = true := by
  dsimp only [t88943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125933_ok,t125934_ok,t125935_ok,t125936_ok,t125937_ok]
  decide +kernel
def t88942 : CertTree := (.branch false t125929 [(2,t125930),(3,t125931),(6,t125932)])
theorem t88942_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,0,2,10,6,3] [] [] t88942 = true := by
  dsimp only [t88942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125929_ok,t125930_ok,t125931_ok,t125932_ok]
  decide +kernel
def t88941 : CertTree := (.branch false t125925 [(2,t125926),(3,t125927),(8,t125928)])
theorem t88941_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,10,2,0,6,3] [] [] t88941 = true := by
  dsimp only [t88941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125925_ok,t125926_ok,t125927_ok,t125928_ok]
  decide +kernel
def t88940 : CertTree := (.branch false t125921 [(2,t125922),(6,t125923),(8,t125924)])
theorem t88940_ok : checkTreeNode 12 85 11 [1,4,0,10,8,7,0,2,0,6,3] [] [] t88940 = true := by
  dsimp only [t88940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125921_ok,t125922_ok,t125923_ok,t125924_ok]
  decide +kernel
def t88939 : CertTree := (.conflictDup 0 3 4 6)
theorem t88939_ok : checkTreeNode 12 85 11 [1,4,10,0,8,7,0,2,0,6,3] [] [] t88939 = true := by
  decide +kernel
def t88938 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88938_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,0,2,0,6,3] [10] [] t88938 = true := by
  decide +kernel
def t88937 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t88937_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,0,2,10,6,3] [] [] t88937 = true := by
  decide +kernel
def t88936 : CertTree := (.branch false t125917 [(2,t125918),(4,t125919),(8,t125920)])
theorem t88936_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,10,2,0,6,3] [] [] t88936 = true := by
  dsimp only [t88936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125917_ok,t125918_ok,t125919_ok,t125920_ok]
  decide +kernel
def t88935 : CertTree := (.branch false t125913 [(2,t125914),(6,t125915),(8,t125916)])
theorem t88935_ok : checkTreeNode 12 85 11 [1,4,0,8,10,7,0,2,0,6,3] [] [] t88935 = true := by
  dsimp only [t88935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125913_ok,t125914_ok,t125915_ok,t125916_ok]
  decide +kernel
def t88934 : CertTree := (.branch false t125909 [(4,t125910),(6,t125911),(8,t125912)])
theorem t88934_ok : checkTreeNode 12 85 11 [1,4,10,8,0,7,0,2,0,6,3] [] [] t88934 = true := by
  dsimp only [t88934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125909_ok,t125910_ok,t125911_ok,t125912_ok]
  decide +kernel
def t88933 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88933_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,0,2,0,6,3] [10] [] t88933 = true := by
  decide +kernel
def t88932 : CertTree := (.conflictDup 1 3 7 9)
theorem t88932_ok : checkTreeNode 12 85 11 [1,4,8,0,0,7,0,2,10,6,3] [] [] t88932 = true := by
  decide +kernel
def t88931 : CertTree := (.conflictDup 1 3 6 8)
theorem t88931_ok : checkTreeNode 12 85 11 [1,4,8,0,0,7,10,2,0,6,3] [] [] t88931 = true := by
  decide +kernel
def t88930 : CertTree := (.branch false t125905 [(3,t125906),(6,t125907),(8,t125908)])
theorem t88930_ok : checkTreeNode 12 85 11 [1,4,8,0,10,7,0,2,0,6,3] [] [] t88930 = true := by
  dsimp only [t88930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125905_ok,t125906_ok,t125907_ok,t125908_ok]
  decide +kernel
def t88929 : CertTree := (.branch false t125901 [(4,t125902),(6,t125903),(8,t125904)])
theorem t88929_ok : checkTreeNode 12 85 11 [1,4,8,10,0,7,0,2,0,6,3] [] [] t88929 = true := by
  dsimp only [t88929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125901_ok,t125902_ok,t125903_ok,t125904_ok]
  decide +kernel
def t88928 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88928_ok : checkTreeNode 12 85 11 [1,4,8,0,0,7,0,2,0,6,3] [10] [] t88928 = true := by
  decide +kernel
def t88927 : CertTree := (.branch false t125896 [(2,t125897),(3,t125898),(5,t125899),(8,t125900)])
theorem t88927_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,8,2,0,6,3] [] [] t88927 = true := by
  dsimp only [t88927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125896_ok,t125897_ok,t125898_ok,t125899_ok,t125900_ok]
  decide +kernel
def t88926 : CertTree := (.branch false t125892 [(2,t125893),(3,t125894),(6,t125895)])
theorem t88926_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,0,2,10,6,3] [] [] t88926 = true := by
  dsimp only [t88926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125892_ok,t125893_ok,t125894_ok,t125895_ok]
  decide +kernel
def t88925 : CertTree := (.branch false t125888 [(2,t125889),(3,t125890),(8,t125891)])
theorem t88925_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,10,2,0,6,3] [] [] t88925 = true := by
  dsimp only [t88925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125888_ok,t125889_ok,t125890_ok,t125891_ok]
  decide +kernel
def t88924 : CertTree := (.branch false t125884 [(2,t125885),(6,t125886),(8,t125887)])
theorem t88924_ok : checkTreeNode 12 85 11 [1,4,0,10,7,8,0,2,0,6,3] [] [] t88924 = true := by
  dsimp only [t88924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125884_ok,t125885_ok,t125886_ok,t125887_ok]
  decide +kernel
def t88923 : CertTree := (.conflictDup 0 3 4 6)
theorem t88923_ok : checkTreeNode 12 85 11 [1,4,10,0,7,8,0,2,0,6,3] [] [] t88923 = true := by
  decide +kernel
def t88922 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88922_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,0,2,0,6,3] [10] [] t88922 = true := by
  decide +kernel
def t88921 : CertTree := (.branch false t125880 [(2,t125881),(5,t125882),(6,t125883)])
theorem t88921_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,0,2,10,6,3] [] [] t88921 = true := by
  dsimp only [t88921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125880_ok,t125881_ok,t125882_ok,t125883_ok]
  decide +kernel
def t88920 : CertTree := (.branch false t125876 [(2,t125877),(5,t125878),(8,t125879)])
theorem t88920_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,10,2,0,6,3] [] [] t88920 = true := by
  dsimp only [t88920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125876_ok,t125877_ok,t125878_ok,t125879_ok]
  decide +kernel
def t88919 : CertTree := (.branch false t125872 [(2,t125873),(6,t125874),(8,t125875)])
theorem t88919_ok : checkTreeNode 12 85 11 [1,4,0,8,7,10,0,2,0,6,3] [] [] t88919 = true := by
  dsimp only [t88919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125872_ok,t125873_ok,t125874_ok,t125875_ok]
  decide +kernel
def t88918 : CertTree := (.conflictDup 0 3 3 5)
theorem t88918_ok : checkTreeNode 12 85 11 [1,4,10,8,7,0,0,2,0,6,3] [] [] t88918 = true := by
  decide +kernel
def t88917 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88917_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,0,2,0,6,3] [10] [] t88917 = true := by
  decide +kernel
def t88916 : CertTree := (.conflictDup 1 3 7 9)
theorem t88916_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,0,2,10,6,3] [] [] t88916 = true := by
  decide +kernel
def t88915 : CertTree := (.conflictDup 1 3 6 8)
theorem t88915_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,10,2,0,6,3] [] [] t88915 = true := by
  decide +kernel
def t88914 : CertTree := (.branch false t125868 [(3,t125869),(6,t125870),(8,t125871)])
theorem t88914_ok : checkTreeNode 12 85 11 [1,4,8,0,7,10,0,2,0,6,3] [] [] t88914 = true := by
  dsimp only [t88914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125868_ok,t125869_ok,t125870_ok,t125871_ok]
  decide +kernel
def t88913 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t88913_ok : checkTreeNode 12 85 11 [1,4,8,10,7,0,0,2,0,6,3] [] [] t88913 = true := by
  decide +kernel
def t88912 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88912_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,0,2,0,6,3] [10] [] t88912 = true := by
  decide +kernel
def t88911 : CertTree := (.branch false t125863 [(2,t125864),(4,t125865),(5,t125866),(8,t125867)])
theorem t88911_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,8,2,0,6,3] [] [] t88911 = true := by
  dsimp only [t88911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125863_ok,t125864_ok,t125865_ok,t125866_ok,t125867_ok]
  decide +kernel
def t88910 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t88910_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,0,2,10,6,3] [] [] t88910 = true := by
  decide +kernel
def t88909 : CertTree := (.branch false t125859 [(2,t125860),(4,t125861),(8,t125862)])
theorem t88909_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,10,2,0,6,3] [] [] t88909 = true := by
  dsimp only [t88909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125859_ok,t125860_ok,t125861_ok,t125862_ok]
  decide +kernel
def t88908 : CertTree := (.branch false t125855 [(2,t125856),(6,t125857),(8,t125858)])
theorem t88908_ok : checkTreeNode 12 85 11 [1,4,0,7,10,8,0,2,0,6,3] [] [] t88908 = true := by
  dsimp only [t88908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125855_ok,t125856_ok,t125857_ok,t125858_ok]
  decide +kernel
def t88907 : CertTree := (.branch false t125851 [(4,t125852),(6,t125853),(8,t125854)])
theorem t88907_ok : checkTreeNode 12 85 11 [1,4,10,7,0,8,0,2,0,6,3] [] [] t88907 = true := by
  dsimp only [t88907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125851_ok,t125852_ok,t125853_ok,t125854_ok]
  decide +kernel
def t88906 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88906_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,0,2,0,6,3] [10] [] t88906 = true := by
  decide +kernel
def t88905 : CertTree := (.branch false t125847 [(2,t125848),(5,t125849),(6,t125850)])
theorem t88905_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,0,2,10,6,3] [] [] t88905 = true := by
  dsimp only [t88905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125847_ok,t125848_ok,t125849_ok,t125850_ok]
  decide +kernel
def t88904 : CertTree := (.branch false t125843 [(2,t125844),(5,t125845),(8,t125846)])
theorem t88904_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,10,2,0,6,3] [] [] t88904 = true := by
  dsimp only [t88904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125843_ok,t125844_ok,t125845_ok,t125846_ok]
  decide +kernel
def t88903 : CertTree := (.branch false t125839 [(2,t125840),(6,t125841),(8,t125842)])
theorem t88903_ok : checkTreeNode 12 85 11 [1,4,0,7,8,10,0,2,0,6,3] [] [] t88903 = true := by
  dsimp only [t88903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125839_ok,t125840_ok,t125841_ok,t125842_ok]
  decide +kernel
def t88902 : CertTree := (.conflictDup 0 3 3 5)
theorem t88902_ok : checkTreeNode 12 85 11 [1,4,10,7,8,0,0,2,0,6,3] [] [] t88902 = true := by
  decide +kernel
def t88901 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88901_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,0,2,0,6,3] [10] [] t88901 = true := by
  decide +kernel
def t88900 : CertTree := (.conflictDup 0 3 7 9)
theorem t88900_ok : checkTreeNode 12 85 11 [1,4,7,0,0,8,0,2,10,6,3] [] [] t88900 = true := by
  decide +kernel
def t88899 : CertTree := (.conflictDup 0 3 6 8)
theorem t88899_ok : checkTreeNode 12 85 11 [1,4,7,0,0,8,10,2,0,6,3] [] [] t88899 = true := by
  decide +kernel
def t88898 : CertTree := (.advance 1 3 t125838)
theorem t88898_ok : checkTreeNode 12 85 11 [1,4,7,0,10,8,0,2,0,6,3] [] [] t88898 = true := by
  dsimp only [t88898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125838_ok]
  decide +kernel
def t88897 : CertTree := (.dual 10001 [(526,p 0x172d282641cc3462902946),(527,p 0x172d282241cc3462902946),(526,p 0xb96941120e61a2948),(3158,p 0x739c294a)] [])
theorem t88897_ok : checkTreeNode 12 85 11 [1,4,7,10,0,8,0,2,0,6,3] [] [] t88897 = true := by
  decide +kernel
def t88896 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88896_ok : checkTreeNode 12 85 11 [1,4,7,0,0,8,0,2,0,6,3] [10] [] t88896 = true := by
  decide +kernel
def t88895 : CertTree := (.conflictDup 0 3 7 9)
theorem t88895_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,0,2,10,6,3] [] [] t88895 = true := by
  decide +kernel
def t88894 : CertTree := (.conflictDup 0 3 6 8)
theorem t88894_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,10,2,0,6,3] [] [] t88894 = true := by
  decide +kernel
def t88893 : CertTree := (.advance 1 3 t125837)
theorem t88893_ok : checkTreeNode 12 85 11 [1,4,7,0,8,10,0,2,0,6,3] [] [] t88893 = true := by
  dsimp only [t88893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125837_ok]
  decide +kernel
def t88892 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t88892_ok : checkTreeNode 12 85 11 [1,4,7,10,8,0,0,2,0,6,3] [] [] t88892 = true := by
  decide +kernel
def t88891 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88891_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,0,2,0,6,3] [10] [] t88891 = true := by
  decide +kernel
def t52891 : CertTree := (.advance 6 8 t88943)
theorem t52891_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,8,2,0,6,3] [] [] t52891 = true := by
  dsimp only [t52891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88943_ok]
  decide +kernel
def t52890 : CertTree := (.branch false t88938 [(2,t88939),(3,t88940),(6,t88941),(8,t88942)])
theorem t52890_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,0,2,0,6,3] [] [] t52890 = true := by
  dsimp only [t52890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88938_ok,t88939_ok,t88940_ok,t88941_ok,t88942_ok]
  decide +kernel
def t52889 : CertTree := (.branch false t88933 [(2,t88934),(4,t88935),(6,t88936),(8,t88937)])
theorem t52889_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,0,2,0,6,3] [] [] t52889 = true := by
  dsimp only [t52889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88933_ok,t88934_ok,t88935_ok,t88936_ok,t88937_ok]
  decide +kernel
def t52888 : CertTree := (.branch false t88928 [(3,t88929),(4,t88930),(6,t88931),(8,t88932)])
theorem t52888_ok : checkTreeNode 12 85 10 [1,4,8,0,0,7,0,2,0,6,3] [] [] t52888 = true := by
  dsimp only [t52888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88928_ok,t88929_ok,t88930_ok,t88931_ok,t88932_ok]
  decide +kernel
def t52887 : CertTree := (.advance 6 8 t88927)
theorem t52887_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,8,2,0,6,3] [] [] t52887 = true := by
  dsimp only [t52887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88927_ok]
  decide +kernel
def t52886 : CertTree := (.branch false t88922 [(2,t88923),(3,t88924),(6,t88925),(8,t88926)])
theorem t52886_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,0,2,0,6,3] [] [] t52886 = true := by
  dsimp only [t52886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88922_ok,t88923_ok,t88924_ok,t88925_ok,t88926_ok]
  decide +kernel
def t52885 : CertTree := (.branch false t88917 [(2,t88918),(5,t88919),(6,t88920),(8,t88921)])
theorem t52885_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,0,2,0,6,3] [] [] t52885 = true := by
  dsimp only [t52885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88917_ok,t88918_ok,t88919_ok,t88920_ok,t88921_ok]
  decide +kernel
def t52884 : CertTree := (.branch false t88912 [(3,t88913),(5,t88914),(6,t88915),(8,t88916)])
theorem t52884_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,0,2,0,6,3] [] [] t52884 = true := by
  dsimp only [t52884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88912_ok,t88913_ok,t88914_ok,t88915_ok,t88916_ok]
  decide +kernel
def t52883 : CertTree := (.advance 6 8 t88911)
theorem t52883_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,8,2,0,6,3] [] [] t52883 = true := by
  dsimp only [t52883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88911_ok]
  decide +kernel
def t52882 : CertTree := (.branch false t88906 [(2,t88907),(4,t88908),(6,t88909),(8,t88910)])
theorem t52882_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,0,2,0,6,3] [] [] t52882 = true := by
  dsimp only [t52882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88906_ok,t88907_ok,t88908_ok,t88909_ok,t88910_ok]
  decide +kernel
def t52881 : CertTree := (.branch false t88901 [(2,t88902),(5,t88903),(6,t88904),(8,t88905)])
theorem t52881_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,0,2,0,6,3] [] [] t52881 = true := by
  dsimp only [t52881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88901_ok,t88902_ok,t88903_ok,t88904_ok,t88905_ok]
  decide +kernel
def t52880 : CertTree := (.branch false t88896 [(3,t88897),(4,t88898),(6,t88899),(8,t88900)])
theorem t52880_ok : checkTreeNode 12 85 10 [1,4,7,0,0,8,0,2,0,6,3] [] [] t52880 = true := by
  dsimp only [t52880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88896_ok,t88897_ok,t88898_ok,t88899_ok,t88900_ok]
  decide +kernel
def t52879 : CertTree := (.branch false t88891 [(3,t88892),(5,t88893),(6,t88894),(8,t88895)])
theorem t52879_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,0,2,0,6,3] [] [] t52879 = true := by
  dsimp only [t52879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88891_ok,t88892_ok,t88893_ok,t88894_ok,t88895_ok]
  decide +kernel
def t27982 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t27982_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,2,8,6,3] [] [] t27982 = true := by
  decide +kernel
def t27981 : CertTree := (.advance 9 11 t52891)
theorem t27981_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,8,2,0,6,3] [] [] t27981 = true := by
  dsimp only [t27981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52891_ok]
  decide +kernel
def t27980 : CertTree := (.advance 9 11 t52890)
theorem t27980_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,0,2,0,6,3] [] [] t27980 = true := by
  dsimp only [t27980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52890_ok]
  decide +kernel
def t27979 : CertTree := (.advance 9 11 t52889)
theorem t27979_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,0,2,0,6,3] [] [] t27979 = true := by
  dsimp only [t27979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52889_ok]
  decide +kernel
def t27978 : CertTree := (.advance 9 11 t52888)
theorem t27978_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,0,2,0,6,3] [] [] t27978 = true := by
  dsimp only [t27978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52888_ok]
  decide +kernel
def t27977 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27977_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,2,0,6,3] [8] [] t27977 = true := by
  decide +kernel
def t27976 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t27976_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,2,8,6,3] [] [] t27976 = true := by
  decide +kernel
def t27975 : CertTree := (.advance 9 11 t52887)
theorem t27975_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,8,2,0,6,3] [] [] t27975 = true := by
  dsimp only [t27975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52887_ok]
  decide +kernel
def t27974 : CertTree := (.advance 9 11 t52886)
theorem t27974_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,0,2,0,6,3] [] [] t27974 = true := by
  dsimp only [t27974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52886_ok]
  decide +kernel
def t27973 : CertTree := (.advance 9 11 t52885)
theorem t27973_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,0,2,0,6,3] [] [] t27973 = true := by
  dsimp only [t27973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52885_ok]
  decide +kernel
def t27972 : CertTree := (.advance 9 11 t52884)
theorem t27972_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,0,2,0,6,3] [] [] t27972 = true := by
  dsimp only [t27972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52884_ok]
  decide +kernel
def t27971 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27971_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,2,0,6,3] [8] [] t27971 = true := by
  decide +kernel
def t27970 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t27970_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,2,8,6,3] [] [] t27970 = true := by
  decide +kernel
def t27969 : CertTree := (.advance 9 11 t52883)
theorem t27969_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,8,2,0,6,3] [] [] t27969 = true := by
  dsimp only [t27969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52883_ok]
  decide +kernel
def t27968 : CertTree := (.advance 9 11 t52882)
theorem t27968_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,0,2,0,6,3] [] [] t27968 = true := by
  dsimp only [t27968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52882_ok]
  decide +kernel
def t27967 : CertTree := (.advance 9 11 t52881)
theorem t27967_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,0,2,0,6,3] [] [] t27967 = true := by
  dsimp only [t27967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52881_ok]
  decide +kernel
def t27966 : CertTree := (.dual 10001 [(968,p 0xb96941344d18a40a51852882942),(645,p 0x1729282289a2948),(1290,p 0x89a294a),(1291,p 0x318c)] [])
theorem t27966_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,0,2,0,6,3] [] [] t27966 = true := by
  decide +kernel
def t27965 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27965_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,2,0,6,3] [8] [] t27965 = true := by
  decide +kernel
def t27964 : CertTree := (.dual 10000 [(234,p 0x2eb9e78c41842082102),(351,p 0x2a79e68a41842082102),(351,p 0x99e79a2906),(204,p 0x99e79a2106),(556,p 0x79e6962106),(29,p 0x1e79a2908),(1140,p 0x1e6962108)] [])
theorem t27964_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,0,2,8,6,3] [] [] t27964 = true := by
  decide +kernel
def t27963 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a268a41842082102),(2,p 0x6962108)] [])
theorem t27963_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,8,2,0,6,3] [] [] t27963 = true := by
  decide +kernel
def t27962 : CertTree := (.advance 9 11 t52880)
theorem t27962_ok : checkTreeNode 12 85 9 [1,4,7,0,0,8,0,2,0,6,3] [] [] t27962 = true := by
  dsimp only [t27962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52880_ok]
  decide +kernel
def t27961 : CertTree := (.advance 9 11 t52879)
theorem t27961_ok : checkTreeNode 12 85 9 [1,4,7,0,8,0,0,2,0,6,3] [] [] t27961 = true := by
  dsimp only [t27961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52879_ok]
  decide +kernel
def t27960 : CertTree := (.dual 10001 [(417,p 0xb96941144d18a40a51852882942),(833,p 0x172d282289a2948),(2500,p 0x94a489a294a),(2083,p 0x1a294a)] [])
theorem t27960_ok : checkTreeNode 12 85 9 [1,4,7,8,0,0,0,2,0,6,3] [] [] t27960 = true := by
  decide +kernel
def t27959 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t27959_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,0,2,0,6,3] [8] [] t27959 = true := by
  decide +kernel
def t14085 : CertTree := (.conflictDup 7 9 9 11)
theorem t14085_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,2,7,6,3] [] [] t14085 = true := by
  decide +kernel
def t14084 : CertTree := (.conflictDup 6 8 9 11)
theorem t14084_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,7,2,0,6,3] [] [] t14084 = true := by
  decide +kernel
def t14083 : CertTree := (.branch false t27977 [(2,t27978),(3,t27979),(4,t27980),(6,t27981),(8,t27982)])
theorem t14083_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,0,2,0,6,3] [] [] t14083 = true := by
  dsimp only [t14083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27977_ok,t27978_ok,t27979_ok,t27980_ok,t27981_ok,t27982_ok]
  decide +kernel
def t14082 : CertTree := (.branch false t27971 [(2,t27972),(3,t27973),(5,t27974),(6,t27975),(8,t27976)])
theorem t14082_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,0,2,0,6,3] [] [] t14082 = true := by
  dsimp only [t14082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27971_ok,t27972_ok,t27973_ok,t27974_ok,t27975_ok,t27976_ok]
  decide +kernel
def t14081 : CertTree := (.branch false t27965 [(2,t27966),(4,t27967),(5,t27968),(6,t27969),(8,t27970)])
theorem t14081_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,0,2,0,6,3] [] [] t14081 = true := by
  dsimp only [t14081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27965_ok,t27966_ok,t27967_ok,t27968_ok,t27969_ok,t27970_ok]
  decide +kernel
def t14080 : CertTree := (.branch false t27959 [(3,t27960),(4,t27961),(5,t27962),(6,t27963),(8,t27964)])
theorem t14080_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,0,2,0,6,3] [] [] t14080 = true := by
  dsimp only [t14080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27959_ok,t27960_ok,t27961_ok,t27962_ok,t27963_ok,t27964_ok]
  decide +kernel
def t14079 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t14079_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,2,0,6,3] [7] [] t14079 = true := by
  decide +kernel
def t6587 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t6587_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,0,2,0,5] [6] [] t6587 = true := by
  decide +kernel
def t6446 : CertTree := (.branch false t14079 [(2,t14080),(3,t14081),(4,t14082),(5,t14083),(6,t14084),(8,t14085)])
theorem t6446_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,2,0,6,3] [] [] t6446 = true := by
  dsimp only [t6446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14079_ok,t14080_ok,t14081_ok,t14082_ok,t14083_ok,t14084_ok,t14085_ok]
  decide +kernel
end Pure12L85
