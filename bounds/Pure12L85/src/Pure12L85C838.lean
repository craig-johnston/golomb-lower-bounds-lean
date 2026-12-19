import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211180 : CertTree := (.conflictDup 3 7 7 11)
theorem t211180_ok : checkTreeNode 12 85 19 [1,4,12,10,9,11,3,18,7,6,2] [] [] t211180 = true := by
  decide +kernel
def t211179 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t211179_ok : checkTreeNode 12 85 19 [1,4,12,10,9,11,3,0,7,6,2] [18] [] t211179 = true := by
  decide +kernel
def t211046 : CertTree := (.branch false t211179 [(7,t211180)])
theorem t211046_ok : checkTreeNode 12 85 18 [1,4,12,10,9,11,3,0,7,6,2] [] [] t211046 = true := by
  dsimp only [t211046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211179_ok,t211180_ok]
  decide +kernel
def t210668 : CertTree := (.conflictDup 4 7 8 11)
theorem t210668_ok : checkTreeNode 12 85 17 [1,7,13,5,10,9,3,11,16,4,2] [] [] t210668 = true := by
  decide +kernel
def t210667 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210667_ok : checkTreeNode 12 85 17 [1,7,13,5,10,9,3,11,0,4,2] [16] [] t210667 = true := by
  decide +kernel
def t210642 : CertTree := (.conflictDup 0 4 7 10)
theorem t210642_ok : checkTreeNode 12 85 17 [1,4,14,10,11,9,3,16,7,6,2] [] [] t210642 = true := by
  decide +kernel
def t210641 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210641_ok : checkTreeNode 12 85 17 [1,4,14,10,11,9,3,0,7,6,2] [16] [] t210641 = true := by
  decide +kernel
def t210640 : CertTree := (.advance 0 3 t211046)
theorem t210640_ok : checkTreeNode 12 85 17 [1,4,12,10,9,11,3,0,7,6,2] [] [] t210640 = true := by
  dsimp only [t210640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211046_ok]
  decide +kernel
def t209564 : CertTree := (.branch false t210667 [(8,t210668)])
theorem t209564_ok : checkTreeNode 12 85 16 [1,7,13,5,10,9,3,11,0,4,2] [] [] t209564 = true := by
  dsimp only [t209564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210667_ok,t210668_ok]
  decide +kernel
def t209491 : CertTree := (.branch false t210641 [(7,t210642)])
theorem t209491_ok : checkTreeNode 12 85 16 [1,4,14,10,11,9,3,0,7,6,2] [] [] t209491 = true := by
  dsimp only [t209491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210641_ok,t210642_ok]
  decide +kernel
def t209490 : CertTree := (.advance 1 3 t210640)
theorem t209490_ok : checkTreeNode 12 85 16 [1,4,12,10,9,11,3,0,7,6,2] [] [] t209490 = true := by
  dsimp only [t209490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210640_ok]
  decide +kernel
def t205822 : CertTree := (.conflictDup 3 5 8 10)
theorem t205822_ok : checkTreeNode 12 85 15 [1,9,7,5,13,0,3,8,14,4,2] [] [] t205822 = true := by
  decide +kernel
def t205821 : CertTree := (.conflictDup 2 5 5 8)
theorem t205821_ok : checkTreeNode 12 85 15 [1,9,7,5,13,14,3,8,0,4,2] [] [] t205821 = true := by
  decide +kernel
def t205820 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205820_ok : checkTreeNode 12 85 15 [1,9,7,5,13,0,3,8,0,4,2] [14] [] t205820 = true := by
  decide +kernel
def t205819 : CertTree := (.conflictDup 3 7 7 11)
theorem t205819_ok : checkTreeNode 12 85 15 [1,7,0,5,11,10,3,9,14,4,2] [] [] t205819 = true := by
  decide +kernel
def t205818 : CertTree := (.conflictDup 0 3 5 8)
theorem t205818_ok : checkTreeNode 12 85 15 [1,7,14,5,11,10,3,9,0,4,2] [] [] t205818 = true := by
  decide +kernel
def t205817 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205817_ok : checkTreeNode 12 85 15 [1,7,0,5,11,10,3,9,0,4,2] [14] [] t205817 = true := by
  decide +kernel
def t205816 : CertTree := (.conflictDup 1 3 8 10)
theorem t205816_ok : checkTreeNode 12 85 15 [1,7,11,5,0,10,3,9,14,4,2] [] [] t205816 = true := by
  decide +kernel
def t205815 : CertTree := (.conflictDup 0 4 4 6)
theorem t205815_ok : checkTreeNode 12 85 15 [1,7,11,5,14,10,3,9,0,4,2] [] [] t205815 = true := by
  decide +kernel
def t205814 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205814_ok : checkTreeNode 12 85 15 [1,7,11,5,0,10,3,9,0,4,2] [14] [] t205814 = true := by
  decide +kernel
def t205813 : CertTree := (.conflictDup 4 6 8 11)
theorem t205813_ok : checkTreeNode 12 85 15 [1,7,0,5,11,9,3,10,14,4,2] [] [] t205813 = true := by
  decide +kernel
def t205812 : CertTree := (.conflictDup 0 3 5 8)
theorem t205812_ok : checkTreeNode 12 85 15 [1,7,14,5,11,9,3,10,0,4,2] [] [] t205812 = true := by
  decide +kernel
def t205811 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205811_ok : checkTreeNode 12 85 15 [1,7,0,5,11,9,3,10,0,4,2] [14] [] t205811 = true := by
  decide +kernel
def t205810 : CertTree := (.conflictDup 1 3 8 10)
theorem t205810_ok : checkTreeNode 12 85 15 [1,7,11,5,0,9,3,10,14,4,2] [] [] t205810 = true := by
  decide +kernel
def t205809 : CertTree := (.conflictDup 1 4 4 6)
theorem t205809_ok : checkTreeNode 12 85 15 [1,7,11,5,14,9,3,10,0,4,2] [] [] t205809 = true := by
  decide +kernel
def t205808 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205808_ok : checkTreeNode 12 85 15 [1,7,11,5,0,9,3,10,0,4,2] [14] [] t205808 = true := by
  decide +kernel
def t205807 : CertTree := (.advance 3 5 t209564)
theorem t205807_ok : checkTreeNode 12 85 15 [1,7,13,5,10,9,3,11,0,4,2] [] [] t205807 = true := by
  dsimp only [t205807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209564_ok]
  decide +kernel
def t205690 : CertTree := (.conflictDup 3 5 7 9)
theorem t205690_ok : checkTreeNode 12 85 15 [1,4,0,11,10,9,3,14,7,6,2] [] [] t205690 = true := by
  decide +kernel
def t205689 : CertTree := (.conflictDup 0 3 4 6)
theorem t205689_ok : checkTreeNode 12 85 15 [1,4,14,11,10,9,3,0,7,6,2] [] [] t205689 = true := by
  decide +kernel
def t205688 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205688_ok : checkTreeNode 12 85 15 [1,4,0,11,10,9,3,0,7,6,2] [14] [] t205688 = true := by
  decide +kernel
def t205687 : CertTree := (.conflictDup 3 5 7 9)
theorem t205687_ok : checkTreeNode 12 85 15 [1,4,0,10,11,9,3,14,7,6,2] [] [] t205687 = true := by
  decide +kernel
def t205686 : CertTree := (.advance 8 11 t209491)
theorem t205686_ok : checkTreeNode 12 85 15 [1,4,14,10,11,9,3,0,7,6,2] [] [] t205686 = true := by
  dsimp only [t205686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209491_ok]
  decide +kernel
def t205685 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205685_ok : checkTreeNode 12 85 15 [1,4,0,10,11,9,3,0,7,6,2] [14] [] t205685 = true := by
  decide +kernel
def t205684 : CertTree := (.advance 8 11 t209490)
theorem t205684_ok : checkTreeNode 12 85 15 [1,4,12,10,9,11,3,0,7,6,2] [] [] t205684 = true := by
  dsimp only [t205684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209490_ok]
  decide +kernel
def t195924 : CertTree := (.conflictDup 0 3 8 10)
theorem t195924_ok : checkTreeNode 12 85 14 [1,9,7,5,0,0,3,8,13,4,2] [] [] t195924 = true := by
  decide +kernel
def t195923 : CertTree := (.conflictDup 1 3 5 7)
theorem t195923_ok : checkTreeNode 12 85 14 [1,9,7,5,0,13,3,8,0,4,2] [] [] t195923 = true := by
  decide +kernel
def t195922 : CertTree := (.branch false t205820 [(5,t205821),(8,t205822)])
theorem t195922_ok : checkTreeNode 12 85 14 [1,9,7,5,13,0,3,8,0,4,2] [] [] t195922 = true := by
  dsimp only [t195922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205820_ok,t205821_ok,t205822_ok]
  decide +kernel
def t195921 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t195921_ok : checkTreeNode 12 85 14 [1,9,7,5,0,0,3,8,0,4,2] [13] [] t195921 = true := by
  decide +kernel
def t195920 : CertTree := (.conflictDup 0 3 8 10)
theorem t195920_ok : checkTreeNode 12 85 14 [1,9,7,5,0,8,3,0,13,4,2] [] [] t195920 = true := by
  decide +kernel
def t195919 : CertTree := (.conflictDup 1 3 6 8)
theorem t195919_ok : checkTreeNode 12 85 14 [1,9,7,5,0,8,3,13,0,4,2] [] [] t195919 = true := by
  decide +kernel
def t195918 : CertTree := (.conflictDup 1 4 4 6)
theorem t195918_ok : checkTreeNode 12 85 14 [1,9,7,5,13,8,3,0,0,4,2] [] [] t195918 = true := by
  decide +kernel
def t195917 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t195917_ok : checkTreeNode 12 85 14 [1,9,7,5,0,8,3,0,0,4,2] [13] [] t195917 = true := by
  decide +kernel
def t195916 : CertTree := (.branch false t205817 [(2,t205818),(8,t205819)])
theorem t195916_ok : checkTreeNode 12 85 14 [1,7,0,5,11,10,3,9,0,4,2] [] [] t195916 = true := by
  dsimp only [t195916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205817_ok,t205818_ok,t205819_ok]
  decide +kernel
def t195915 : CertTree := (.branch false t205814 [(4,t205815),(8,t205816)])
theorem t195915_ok : checkTreeNode 12 85 14 [1,7,11,5,0,10,3,9,0,4,2] [] [] t195915 = true := by
  dsimp only [t195915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205814_ok,t205815_ok,t205816_ok]
  decide +kernel
def t195914 : CertTree := (.conflictDup 3 6 7 10)
theorem t195914_ok : checkTreeNode 12 85 14 [1,7,0,5,10,11,3,9,13,4,2] [] [] t195914 = true := by
  decide +kernel
def t195913 : CertTree := (.conflictDup 0 3 4 6)
theorem t195913_ok : checkTreeNode 12 85 14 [1,7,13,5,10,11,3,9,0,4,2] [] [] t195913 = true := by
  decide +kernel
def t195912 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195912_ok : checkTreeNode 12 85 14 [1,7,0,5,10,11,3,9,0,4,2] [13] [] t195912 = true := by
  decide +kernel
def t195911 : CertTree := (.conflictDup 0 3 8 11)
theorem t195911_ok : checkTreeNode 12 85 14 [1,7,11,5,10,0,3,9,13,4,2] [] [] t195911 = true := by
  decide +kernel
def t195910 : CertTree := (.conflictDup 2 4 5 7)
theorem t195910_ok : checkTreeNode 12 85 14 [1,7,11,5,10,13,3,9,0,4,2] [] [] t195910 = true := by
  decide +kernel
def t195909 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195909_ok : checkTreeNode 12 85 14 [1,7,11,5,10,0,3,9,0,4,2] [13] [] t195909 = true := by
  decide +kernel
def t195908 : CertTree := (.conflictDup 1 3 8 10)
theorem t195908_ok : checkTreeNode 12 85 14 [1,7,10,5,11,0,3,9,13,4,2] [] [] t195908 = true := by
  decide +kernel
def t195907 : CertTree := (.conflictDup 3 5 5 7)
theorem t195907_ok : checkTreeNode 12 85 14 [1,7,10,5,11,13,3,9,0,4,2] [] [] t195907 = true := by
  decide +kernel
def t195906 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195906_ok : checkTreeNode 12 85 14 [1,7,10,5,11,0,3,9,0,4,2] [13] [] t195906 = true := by
  decide +kernel
def t195905 : CertTree := (.branch false t205811 [(2,t205812),(8,t205813)])
theorem t195905_ok : checkTreeNode 12 85 14 [1,7,0,5,11,9,3,10,0,4,2] [] [] t195905 = true := by
  dsimp only [t195905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205811_ok,t205812_ok,t205813_ok]
  decide +kernel
def t195904 : CertTree := (.branch false t205808 [(4,t205809),(8,t205810)])
theorem t195904_ok : checkTreeNode 12 85 14 [1,7,11,5,0,9,3,10,0,4,2] [] [] t195904 = true := by
  dsimp only [t195904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205808_ok,t205809_ok,t205810_ok]
  decide +kernel
def t195903 : CertTree := (.conflictDup 4 6 8 11)
theorem t195903_ok : checkTreeNode 12 85 14 [1,7,0,5,10,9,3,11,13,4,2] [] [] t195903 = true := by
  decide +kernel
def t195902 : CertTree := (.advance 6 8 t205807)
theorem t195902_ok : checkTreeNode 12 85 14 [1,7,13,5,10,9,3,11,0,4,2] [] [] t195902 = true := by
  dsimp only [t195902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205807_ok]
  decide +kernel
def t195901 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195901_ok : checkTreeNode 12 85 14 [1,7,0,5,10,9,3,11,0,4,2] [13] [] t195901 = true := by
  decide +kernel
def t195654 : CertTree := (.branch false t205688 [(2,t205689),(7,t205690)])
theorem t195654_ok : checkTreeNode 12 85 14 [1,4,0,11,10,9,3,0,7,6,2] [] [] t195654 = true := by
  dsimp only [t195654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205688_ok,t205689_ok,t205690_ok]
  decide +kernel
def t195653 : CertTree := (.branch false t205685 [(2,t205686),(7,t205687)])
theorem t195653_ok : checkTreeNode 12 85 14 [1,4,0,10,11,9,3,0,7,6,2] [] [] t195653 = true := by
  dsimp only [t195653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205685_ok,t205686_ok,t205687_ok]
  decide +kernel
def t195652 : CertTree := (.advance 5 7 t205684)
theorem t195652_ok : checkTreeNode 12 85 14 [1,4,12,10,9,11,3,0,7,6,2] [] [] t195652 = true := by
  dsimp only [t195652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205684_ok]
  decide +kernel
def t195651 : CertTree := (.conflictDup 5 8 8 11)
theorem t195651_ok : checkTreeNode 12 85 14 [1,4,12,0,9,11,3,7,13,6,2] [] [] t195651 = true := by
  decide +kernel
def t195650 : CertTree := (.conflictDup 0 4 4 8)
theorem t195650_ok : checkTreeNode 12 85 14 [1,4,12,13,9,11,3,7,0,6,2] [] [] t195650 = true := by
  decide +kernel
def t195649 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195649_ok : checkTreeNode 12 85 14 [1,4,12,0,9,11,3,7,0,6,2] [13] [] t195649 = true := by
  decide +kernel
def t195648 : CertTree := (.conflictDup 4 6 8 11)
theorem t195648_ok : checkTreeNode 12 85 14 [1,4,0,11,9,12,3,7,13,6,2] [] [] t195648 = true := by
  decide +kernel
def t195647 : CertTree := (.conflictDup 2 4 4 7)
theorem t195647_ok : checkTreeNode 12 85 14 [1,4,13,11,9,12,3,7,0,6,2] [] [] t195647 = true := by
  decide +kernel
def t195646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195646_ok : checkTreeNode 12 85 14 [1,4,0,11,9,12,3,7,0,6,2] [13] [] t195646 = true := by
  decide +kernel
def t195645 : CertTree := (.conflictDup 0 4 7 11)
theorem t195645_ok : checkTreeNode 12 85 14 [1,4,12,11,9,0,3,7,13,6,2] [] [] t195645 = true := by
  decide +kernel
def t195644 : CertTree := (.conflictDup 2 4 5 8)
theorem t195644_ok : checkTreeNode 12 85 14 [1,4,12,11,9,13,3,7,0,6,2] [] [] t195644 = true := by
  decide +kernel
def t195643 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195643_ok : checkTreeNode 12 85 14 [1,4,12,11,9,0,3,7,0,6,2] [13] [] t195643 = true := by
  decide +kernel
def t195642 : CertTree := (.conflictDup 4 7 7 10)
theorem t195642_ok : checkTreeNode 12 85 14 [1,4,11,0,9,13,3,7,12,6,2] [] [] t195642 = true := by
  decide +kernel
def t195641 : CertTree := (.conflictDup 1 4 6 10)
theorem t195641_ok : checkTreeNode 12 85 14 [1,4,11,13,9,0,3,7,12,6,2] [] [] t195641 = true := by
  decide +kernel
def t195640 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t195640_ok : checkTreeNode 12 85 14 [1,4,11,0,9,0,3,7,12,6,2] [13] [] t195640 = true := by
  decide +kernel
def t195639 : CertTree := (.conflictDup 3 5 8 11)
theorem t195639_ok : checkTreeNode 12 85 14 [1,4,11,12,9,0,3,7,13,6,2] [] [] t195639 = true := by
  decide +kernel
def t195638 : CertTree := (.conflictDup 2 4 5 8)
theorem t195638_ok : checkTreeNode 12 85 14 [1,4,11,12,9,13,3,7,0,6,2] [] [] t195638 = true := by
  decide +kernel
def t195637 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195637_ok : checkTreeNode 12 85 14 [1,4,11,12,9,0,3,7,0,6,2] [13] [] t195637 = true := by
  decide +kernel
def t195636 : CertTree := (.conflictDup 4 7 7 10)
theorem t195636_ok : checkTreeNode 12 85 14 [1,4,0,9,11,12,3,7,13,6,2] [] [] t195636 = true := by
  decide +kernel
def t195635 : CertTree := (.conflictDup 2 4 5 8)
theorem t195635_ok : checkTreeNode 12 85 14 [1,4,13,9,11,12,3,7,0,6,2] [] [] t195635 = true := by
  decide +kernel
def t195634 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195634_ok : checkTreeNode 12 85 14 [1,4,0,9,11,12,3,7,0,6,2] [13] [] t195634 = true := by
  decide +kernel
def t195633 : CertTree := (.conflictDup 2 4 8 11)
theorem t195633_ok : checkTreeNode 12 85 14 [1,4,12,9,11,0,3,7,13,6,2] [] [] t195633 = true := by
  decide +kernel
def t195632 : CertTree := (.conflictDup 1 3 5 7)
theorem t195632_ok : checkTreeNode 12 85 14 [1,4,12,9,11,13,3,7,0,6,2] [] [] t195632 = true := by
  decide +kernel
def t195631 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195631_ok : checkTreeNode 12 85 14 [1,4,12,9,11,0,3,7,0,6,2] [13] [] t195631 = true := by
  decide +kernel
def t195630 : CertTree := (.conflictDup 3 5 8 11)
theorem t195630_ok : checkTreeNode 12 85 14 [1,4,11,9,12,0,3,7,13,6,2] [] [] t195630 = true := by
  decide +kernel
def t195629 : CertTree := (.conflictDup 0 3 5 7)
theorem t195629_ok : checkTreeNode 12 85 14 [1,4,11,9,12,13,3,7,0,6,2] [] [] t195629 = true := by
  decide +kernel
def t195628 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195628_ok : checkTreeNode 12 85 14 [1,4,11,9,12,0,3,7,0,6,2] [13] [] t195628 = true := by
  decide +kernel
def t175513 : CertTree := (.branch false t195921 [(4,t195922),(5,t195923),(8,t195924)])
theorem t175513_ok : checkTreeNode 12 85 13 [1,9,7,5,0,0,3,8,0,4,2] [] [] t175513 = true := by
  dsimp only [t175513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195921_ok,t195922_ok,t195923_ok,t195924_ok]
  decide +kernel
def t175512 : CertTree := (.branch false t195917 [(4,t195918),(7,t195919),(8,t195920)])
theorem t175512_ok : checkTreeNode 12 85 13 [1,9,7,5,0,8,3,0,0,4,2] [] [] t175512 = true := by
  dsimp only [t175512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195917_ok,t195918_ok,t195919_ok,t195920_ok]
  decide +kernel
def t175511 : CertTree := (.advance 5 7 t195916)
theorem t175511_ok : checkTreeNode 12 85 13 [1,7,0,5,11,10,3,9,0,4,2] [] [] t175511 = true := by
  dsimp only [t175511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195916_ok]
  decide +kernel
def t175510 : CertTree := (.advance 5 7 t195915)
theorem t175510_ok : checkTreeNode 12 85 13 [1,7,11,5,0,10,3,9,0,4,2] [] [] t175510 = true := by
  dsimp only [t175510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195915_ok]
  decide +kernel
def t175509 : CertTree := (.branch false t195912 [(2,t195913),(8,t195914)])
theorem t175509_ok : checkTreeNode 12 85 13 [1,7,0,5,10,11,3,9,0,4,2] [] [] t175509 = true := by
  dsimp only [t175509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195912_ok,t195913_ok,t195914_ok]
  decide +kernel
def t175508 : CertTree := (.branch false t195909 [(5,t195910),(8,t195911)])
theorem t175508_ok : checkTreeNode 12 85 13 [1,7,11,5,10,0,3,9,0,4,2] [] [] t175508 = true := by
  dsimp only [t175508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195909_ok,t195910_ok,t195911_ok]
  decide +kernel
def t175507 : CertTree := (.branch false t195906 [(5,t195907),(8,t195908)])
theorem t175507_ok : checkTreeNode 12 85 13 [1,7,10,5,11,0,3,9,0,4,2] [] [] t175507 = true := by
  dsimp only [t175507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195906_ok,t195907_ok,t195908_ok]
  decide +kernel
def t175506 : CertTree := (.advance 6 8 t195905)
theorem t175506_ok : checkTreeNode 12 85 13 [1,7,0,5,11,9,3,10,0,4,2] [] [] t175506 = true := by
  dsimp only [t175506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195905_ok]
  decide +kernel
def t175505 : CertTree := (.advance 6 8 t195904)
theorem t175505_ok : checkTreeNode 12 85 13 [1,7,11,5,0,9,3,10,0,4,2] [] [] t175505 = true := by
  dsimp only [t175505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195904_ok]
  decide +kernel
def t175504 : CertTree := (.branch false t195901 [(2,t195902),(8,t195903)])
theorem t175504_ok : checkTreeNode 12 85 13 [1,7,0,5,10,9,3,11,0,4,2] [] [] t175504 = true := by
  dsimp only [t175504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195901_ok,t195902_ok,t195903_ok]
  decide +kernel
def t175503 : CertTree := (.conflictDup 5 7 8 10)
theorem t175503_ok : checkTreeNode 12 85 13 [1,7,0,5,9,12,3,10,11,4,2] [] [] t175503 = true := by
  decide +kernel
def t175502 : CertTree := (.conflictDup 2 4 8 11)
theorem t175502_ok : checkTreeNode 12 85 13 [1,7,12,5,9,0,3,10,11,4,2] [] [] t175502 = true := by
  decide +kernel
def t175501 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175501_ok : checkTreeNode 12 85 13 [1,7,0,5,9,0,3,10,11,4,2] [12] [] t175501 = true := by
  decide +kernel
def t175500 : CertTree := (.conflictDup 1 3 8 11)
theorem t175500_ok : checkTreeNode 12 85 13 [1,7,11,5,9,0,3,10,12,4,2] [] [] t175500 = true := by
  decide +kernel
def t175499 : CertTree := (.conflictDup 2 5 5 8)
theorem t175499_ok : checkTreeNode 12 85 13 [1,7,11,5,9,12,3,10,0,4,2] [] [] t175499 = true := by
  decide +kernel
def t175498 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t175498_ok : checkTreeNode 12 85 13 [1,7,11,5,9,0,3,10,0,4,2] [12] [] t175498 = true := by
  decide +kernel
def t175497 : CertTree := (.conflictDup 6 8 8 10)
theorem t175497_ok : checkTreeNode 12 85 13 [1,7,0,5,9,10,3,12,11,4,2] [] [] t175497 = true := by
  decide +kernel
def t175496 : CertTree := (.conflictDup 2 4 8 11)
theorem t175496_ok : checkTreeNode 12 85 13 [1,7,12,5,9,10,3,0,11,4,2] [] [] t175496 = true := by
  decide +kernel
def t175495 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t175495_ok : checkTreeNode 12 85 13 [1,7,0,5,9,10,3,0,11,4,2] [12] [] t175495 = true := by
  decide +kernel
def t175007 : CertTree := (.advance 8 10 t195654)
theorem t175007_ok : checkTreeNode 12 85 13 [1,4,0,11,10,9,3,0,7,6,2] [] [] t175007 = true := by
  dsimp only [t175007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195654_ok]
  decide +kernel
def t175006 : CertTree := (.advance 8 10 t195653)
theorem t175006_ok : checkTreeNode 12 85 13 [1,4,0,10,11,9,3,0,7,6,2] [] [] t175006 = true := by
  dsimp only [t175006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195653_ok]
  decide +kernel
def t175005 : CertTree := (.conflictDup 5 7 8 11)
theorem t175005_ok : checkTreeNode 12 85 13 [1,4,0,10,9,12,3,11,7,6,2] [] [] t175005 = true := by
  decide +kernel
def t175004 : CertTree := (.conflictDup 1 4 7 11)
theorem t175004_ok : checkTreeNode 12 85 13 [1,4,12,10,9,0,3,11,7,6,2] [] [] t175004 = true := by
  decide +kernel
def t175003 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175003_ok : checkTreeNode 12 85 13 [1,4,0,10,9,0,3,11,7,6,2] [12] [] t175003 = true := by
  decide +kernel
def t175002 : CertTree := (.conflictDup 6 8 8 11)
theorem t175002_ok : checkTreeNode 12 85 13 [1,4,0,10,9,11,3,12,7,6,2] [] [] t175002 = true := by
  decide +kernel
def t175001 : CertTree := (.advance 8 10 t195652)
theorem t175001_ok : checkTreeNode 12 85 13 [1,4,12,10,9,11,3,0,7,6,2] [] [] t175001 = true := by
  dsimp only [t175001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195652_ok]
  decide +kernel
def t175000 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t175000_ok : checkTreeNode 12 85 13 [1,4,0,10,9,11,3,0,7,6,2] [12] [] t175000 = true := by
  decide +kernel
def t174999 : CertTree := (.conflictDup 5 7 8 11)
theorem t174999_ok : checkTreeNode 12 85 13 [1,4,0,9,10,12,3,11,7,6,2] [] [] t174999 = true := by
  decide +kernel
def t174998 : CertTree := (.conflictDup 0 4 7 11)
theorem t174998_ok : checkTreeNode 12 85 13 [1,4,12,9,10,0,3,11,7,6,2] [] [] t174998 = true := by
  decide +kernel
def t174997 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174997_ok : checkTreeNode 12 85 13 [1,4,0,9,10,0,3,11,7,6,2] [12] [] t174997 = true := by
  decide +kernel
def t174996 : CertTree := (.conflictDup 6 8 8 11)
theorem t174996_ok : checkTreeNode 12 85 13 [1,4,0,9,10,11,3,12,7,6,2] [] [] t174996 = true := by
  decide +kernel
def t174995 : CertTree := (.conflictDup 2 4 4 6)
theorem t174995_ok : checkTreeNode 12 85 13 [1,4,12,9,10,11,3,0,7,6,2] [] [] t174995 = true := by
  decide +kernel
def t174994 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t174994_ok : checkTreeNode 12 85 13 [1,4,0,9,10,11,3,0,7,6,2] [12] [] t174994 = true := by
  decide +kernel
def t174993 : CertTree := (.conflictDup 4 7 7 10)
theorem t174993_ok : checkTreeNode 12 85 13 [1,4,0,0,9,12,3,7,11,6,2] [] [] t174993 = true := by
  decide +kernel
def t174992 : CertTree := (.conflictDup 3 5 6 9)
theorem t174992_ok : checkTreeNode 12 85 13 [1,4,0,12,9,0,3,7,11,6,2] [] [] t174992 = true := by
  decide +kernel
def t174991 : CertTree := (.conflictDup 0 3 8 10)
theorem t174991_ok : checkTreeNode 12 85 13 [1,4,12,0,9,0,3,7,11,6,2] [] [] t174991 = true := by
  decide +kernel
def t174990 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t174990_ok : checkTreeNode 12 85 13 [1,4,0,0,9,0,3,7,11,6,2] [12] [] t174990 = true := by
  decide +kernel
def t174989 : CertTree := (.conflictDup 4 6 8 11)
theorem t174989_ok : checkTreeNode 12 85 13 [1,4,0,0,9,11,3,7,12,6,2] [] [] t174989 = true := by
  decide +kernel
def t174988 : CertTree := (.conflictDup 3 5 5 8)
theorem t174988_ok : checkTreeNode 12 85 13 [1,4,0,12,9,11,3,7,0,6,2] [] [] t174988 = true := by
  decide +kernel
def t174987 : CertTree := (.branch false t195649 [(3,t195650),(8,t195651)])
theorem t174987_ok : checkTreeNode 12 85 13 [1,4,12,0,9,11,3,7,0,6,2] [] [] t174987 = true := by
  dsimp only [t174987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195649_ok,t195650_ok,t195651_ok]
  decide +kernel
def t174986 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174986_ok : checkTreeNode 12 85 13 [1,4,0,0,9,11,3,7,0,6,2] [12] [] t174986 = true := by
  decide +kernel
def t174985 : CertTree := (.conflictDup 3 5 8 11)
theorem t174985_ok : checkTreeNode 12 85 13 [1,4,0,11,9,0,3,7,12,6,2] [] [] t174985 = true := by
  decide +kernel
def t174984 : CertTree := (.branch false t195646 [(2,t195647),(8,t195648)])
theorem t174984_ok : checkTreeNode 12 85 13 [1,4,0,11,9,12,3,7,0,6,2] [] [] t174984 = true := by
  dsimp only [t174984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195646_ok,t195647_ok,t195648_ok]
  decide +kernel
def t174983 : CertTree := (.branch false t195643 [(5,t195644),(8,t195645)])
theorem t174983_ok : checkTreeNode 12 85 13 [1,4,12,11,9,0,3,7,0,6,2] [] [] t174983 = true := by
  dsimp only [t174983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195643_ok,t195644_ok,t195645_ok]
  decide +kernel
def t174982 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t174982_ok : checkTreeNode 12 85 13 [1,4,0,11,9,0,3,7,0,6,2] [12] [] t174982 = true := by
  decide +kernel
def t174981 : CertTree := (.branch false t195640 [(3,t195641),(5,t195642)])
theorem t174981_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,3,7,12,6,2] [] [] t174981 = true := by
  dsimp only [t174981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195640_ok,t195641_ok,t195642_ok]
  decide +kernel
def t174980 : CertTree := (.conflictDup 1 3 5 7)
theorem t174980_ok : checkTreeNode 12 85 13 [1,4,11,0,9,12,3,7,0,6,2] [] [] t174980 = true := by
  decide +kernel
def t174979 : CertTree := (.branch false t195637 [(5,t195638),(8,t195639)])
theorem t174979_ok : checkTreeNode 12 85 13 [1,4,11,12,9,0,3,7,0,6,2] [] [] t174979 = true := by
  dsimp only [t174979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195637_ok,t195638_ok,t195639_ok]
  decide +kernel
def t174978 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t174978_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,3,7,0,6,2] [12] [] t174978 = true := by
  decide +kernel
def t174977 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t174977_ok : checkTreeNode 12 85 13 [1,4,0,9,0,11,3,7,12,6,2] [] [] t174977 = true := by
  decide +kernel
def t174976 : CertTree := (.conflictDup 3 5 5 8)
theorem t174976_ok : checkTreeNode 12 85 13 [1,4,0,9,12,11,3,7,0,6,2] [] [] t174976 = true := by
  decide +kernel
def t174975 : CertTree := (.conflictDup 2 4 5 8)
theorem t174975_ok : checkTreeNode 12 85 13 [1,4,12,9,0,11,3,7,0,6,2] [] [] t174975 = true := by
  decide +kernel
def t174974 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174974_ok : checkTreeNode 12 85 13 [1,4,0,9,0,11,3,7,0,6,2] [12] [] t174974 = true := by
  decide +kernel
def t174973 : CertTree := (.conflictDup 3 5 8 11)
theorem t174973_ok : checkTreeNode 12 85 13 [1,4,0,9,11,0,3,7,12,6,2] [] [] t174973 = true := by
  decide +kernel
def t174972 : CertTree := (.branch false t195634 [(2,t195635),(8,t195636)])
theorem t174972_ok : checkTreeNode 12 85 13 [1,4,0,9,11,12,3,7,0,6,2] [] [] t174972 = true := by
  dsimp only [t174972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195634_ok,t195635_ok,t195636_ok]
  decide +kernel
def t174971 : CertTree := (.branch false t195631 [(5,t195632),(8,t195633)])
theorem t174971_ok : checkTreeNode 12 85 13 [1,4,12,9,11,0,3,7,0,6,2] [] [] t174971 = true := by
  dsimp only [t174971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195631_ok,t195632_ok,t195633_ok]
  decide +kernel
def t174970 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t174970_ok : checkTreeNode 12 85 13 [1,4,0,9,11,0,3,7,0,6,2] [12] [] t174970 = true := by
  decide +kernel
def t174969 : CertTree := (.conflictDup 2 4 8 11)
theorem t174969_ok : checkTreeNode 12 85 13 [1,4,11,9,0,0,3,7,12,6,2] [] [] t174969 = true := by
  decide +kernel
def t174968 : CertTree := (.conflictDup 1 3 5 7)
theorem t174968_ok : checkTreeNode 12 85 13 [1,4,11,9,0,12,3,7,0,6,2] [] [] t174968 = true := by
  decide +kernel
def t174967 : CertTree := (.branch false t195628 [(5,t195629),(8,t195630)])
theorem t174967_ok : checkTreeNode 12 85 13 [1,4,11,9,12,0,3,7,0,6,2] [] [] t174967 = true := by
  dsimp only [t174967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195628_ok,t195629_ok,t195630_ok]
  decide +kernel
def t174966 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t174966_ok : checkTreeNode 12 85 13 [1,4,11,9,0,0,3,7,0,6,2] [12] [] t174966 = true := by
  decide +kernel
def t141834 : CertTree := (.advance 2 4 t175513)
theorem t141834_ok : checkTreeNode 12 85 12 [1,9,7,5,0,0,3,8,0,4,2] [] [] t141834 = true := by
  dsimp only [t141834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175513_ok]
  decide +kernel
def t141833 : CertTree := (.advance 2 4 t175512)
theorem t141833_ok : checkTreeNode 12 85 12 [1,9,7,5,0,8,3,0,0,4,2] [] [] t141833 = true := by
  dsimp only [t141833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175512_ok]
  decide +kernel
def t141832 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t141832_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,3,9,11,4,2] [] [] t141832 = true := by
  decide +kernel
def t141831 : CertTree := (.advance 6 8 t175511)
theorem t141831_ok : checkTreeNode 12 85 12 [1,7,0,5,11,10,3,9,0,4,2] [] [] t141831 = true := by
  dsimp only [t141831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175511_ok]
  decide +kernel
def t141830 : CertTree := (.advance 6 8 t175510)
theorem t141830_ok : checkTreeNode 12 85 12 [1,7,11,5,0,10,3,9,0,4,2] [] [] t141830 = true := by
  dsimp only [t141830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175510_ok]
  decide +kernel
def t141829 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t141829_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,3,9,0,4,2] [11] [] t141829 = true := by
  decide +kernel
def t141828 : CertTree := (.conflictDup 3 5 8 10)
theorem t141828_ok : checkTreeNode 12 85 12 [1,7,0,5,10,0,3,9,11,4,2] [] [] t141828 = true := by
  decide +kernel
def t141827 : CertTree := (.advance 6 8 t175509)
theorem t141827_ok : checkTreeNode 12 85 12 [1,7,0,5,10,11,3,9,0,4,2] [] [] t141827 = true := by
  dsimp only [t141827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175509_ok]
  decide +kernel
def t141826 : CertTree := (.advance 6 8 t175508)
theorem t141826_ok : checkTreeNode 12 85 12 [1,7,11,5,10,0,3,9,0,4,2] [] [] t141826 = true := by
  dsimp only [t141826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175508_ok]
  decide +kernel
def t141825 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141825_ok : checkTreeNode 12 85 12 [1,7,0,5,10,0,3,9,0,4,2] [11] [] t141825 = true := by
  decide +kernel
def t141824 : CertTree := (.conflictDup 1 3 8 11)
theorem t141824_ok : checkTreeNode 12 85 12 [1,7,10,5,0,0,3,9,11,4,2] [] [] t141824 = true := by
  decide +kernel
def t141823 : CertTree := (.conflictDup 0 4 5 8)
theorem t141823_ok : checkTreeNode 12 85 12 [1,7,10,5,0,11,3,9,0,4,2] [] [] t141823 = true := by
  decide +kernel
def t141822 : CertTree := (.advance 6 8 t175507)
theorem t141822_ok : checkTreeNode 12 85 12 [1,7,10,5,11,0,3,9,0,4,2] [] [] t141822 = true := by
  dsimp only [t141822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175507_ok]
  decide +kernel
def t141821 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t141821_ok : checkTreeNode 12 85 12 [1,7,10,5,0,0,3,9,0,4,2] [11] [] t141821 = true := by
  decide +kernel
def t141820 : CertTree := (.conflictDup 6 8 8 10)
theorem t141820_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,3,11,10,4,2] [] [] t141820 = true := by
  decide +kernel
def t141819 : CertTree := (.conflictDup 3 5 8 11)
theorem t141819_ok : checkTreeNode 12 85 12 [1,7,0,5,11,9,3,0,10,4,2] [] [] t141819 = true := by
  decide +kernel
def t141818 : CertTree := (.conflictDup 2 4 8 11)
theorem t141818_ok : checkTreeNode 12 85 12 [1,7,11,5,0,9,3,0,10,4,2] [] [] t141818 = true := by
  decide +kernel
def t141817 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141817_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,3,0,10,4,2] [11] [] t141817 = true := by
  decide +kernel
def t141816 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t141816_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,3,10,11,4,2] [] [] t141816 = true := by
  decide +kernel
def t141815 : CertTree := (.advance 5 7 t175506)
theorem t141815_ok : checkTreeNode 12 85 12 [1,7,0,5,11,9,3,10,0,4,2] [] [] t141815 = true := by
  dsimp only [t141815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175506_ok]
  decide +kernel
def t141814 : CertTree := (.advance 5 7 t175505)
theorem t141814_ok : checkTreeNode 12 85 12 [1,7,11,5,0,9,3,10,0,4,2] [] [] t141814 = true := by
  dsimp only [t141814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175505_ok]
  decide +kernel
def t141813 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t141813_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,3,10,0,4,2] [11] [] t141813 = true := by
  decide +kernel
def t141812 : CertTree := (.conflictDup 3 5 8 10)
theorem t141812_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,3,0,11,4,2] [] [] t141812 = true := by
  decide +kernel
def t141811 : CertTree := (.advance 5 7 t175504)
theorem t141811_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,3,11,0,4,2] [] [] t141811 = true := by
  dsimp only [t141811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175504_ok]
  decide +kernel
def t141810 : CertTree := (.conflictDup 0 3 4 6)
theorem t141810_ok : checkTreeNode 12 85 12 [1,7,11,5,10,9,3,0,0,4,2] [] [] t141810 = true := by
  decide +kernel
def t141809 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141809_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,3,0,0,4,2] [11] [] t141809 = true := by
  decide +kernel
def t141808 : CertTree := (.conflictDup 1 3 8 11)
theorem t141808_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,3,0,11,4,2] [] [] t141808 = true := by
  decide +kernel
def t141807 : CertTree := (.conflictDup 0 4 5 8)
theorem t141807_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,3,11,0,4,2] [] [] t141807 = true := by
  decide +kernel
def t141806 : CertTree := (.conflictDup 0 4 4 7)
theorem t141806_ok : checkTreeNode 12 85 12 [1,7,10,5,11,9,3,0,0,4,2] [] [] t141806 = true := by
  decide +kernel
def t141805 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t141805_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,3,0,0,4,2] [11] [] t141805 = true := by
  decide +kernel
def t141804 : CertTree := (.branch false t175501 [(2,t175502),(5,t175503)])
theorem t141804_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,3,10,11,4,2] [] [] t141804 = true := by
  dsimp only [t141804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175501_ok,t175502_ok,t175503_ok]
  decide +kernel
def t141803 : CertTree := (.conflictDup 3 5 5 7)
theorem t141803_ok : checkTreeNode 12 85 12 [1,7,0,5,9,11,3,10,0,4,2] [] [] t141803 = true := by
  decide +kernel
def t141802 : CertTree := (.branch false t175498 [(5,t175499),(8,t175500)])
theorem t141802_ok : checkTreeNode 12 85 12 [1,7,11,5,9,0,3,10,0,4,2] [] [] t141802 = true := by
  dsimp only [t141802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175498_ok,t175499_ok,t175500_ok]
  decide +kernel
def t141801 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141801_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,3,10,0,4,2] [11] [] t141801 = true := by
  decide +kernel
def t141800 : CertTree := (.branch false t175495 [(2,t175496),(7,t175497)])
theorem t141800_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,3,0,11,4,2] [] [] t141800 = true := by
  dsimp only [t141800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175495_ok,t175496_ok,t175497_ok]
  decide +kernel
def t141799 : CertTree := (.conflictDup 3 5 6 8)
theorem t141799_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,3,11,0,4,2] [] [] t141799 = true := by
  decide +kernel
def t141798 : CertTree := (.conflictDup 0 3 4 6)
theorem t141798_ok : checkTreeNode 12 85 12 [1,7,11,5,9,10,3,0,0,4,2] [] [] t141798 = true := by
  decide +kernel
def t141797 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141797_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,3,0,0,4,2] [11] [] t141797 = true := by
  decide +kernel
def t141796 : CertTree := (.conflictDup 1 3 8 11)
theorem t141796_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,3,0,11,4,2] [] [] t141796 = true := by
  decide +kernel
def t141795 : CertTree := (.conflictDup 3 5 6 8)
theorem t141795_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,3,11,0,4,2] [] [] t141795 = true := by
  decide +kernel
def t141794 : CertTree := (.conflictDup 3 5 5 7)
theorem t141794_ok : checkTreeNode 12 85 12 [1,7,10,5,9,11,3,0,0,4,2] [] [] t141794 = true := by
  decide +kernel
def t141793 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141793_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,3,0,0,4,2] [11] [] t141793 = true := by
  decide +kernel
def t141792 : CertTree := (.conflictDup 0 3 8 11)
theorem t141792_ok : checkTreeNode 12 85 12 [1,7,9,5,0,0,3,10,11,4,2] [] [] t141792 = true := by
  decide +kernel
def t141791 : CertTree := (.conflictDup 2 4 5 7)
theorem t141791_ok : checkTreeNode 12 85 12 [1,7,9,5,0,11,3,10,0,4,2] [] [] t141791 = true := by
  decide +kernel
def t141790 : CertTree := (.conflictDup 1 3 3 5)
theorem t141790_ok : checkTreeNode 12 85 12 [1,7,9,5,11,0,3,10,0,4,2] [] [] t141790 = true := by
  decide +kernel
def t141789 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t141789_ok : checkTreeNode 12 85 12 [1,7,9,5,0,0,3,10,0,4,2] [11] [] t141789 = true := by
  decide +kernel
def t141788 : CertTree := (.conflictDup 0 3 8 11)
theorem t141788_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,3,0,11,4,2] [] [] t141788 = true := by
  decide +kernel
def t141787 : CertTree := (.conflictDup 2 4 6 8)
theorem t141787_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,3,11,0,4,2] [] [] t141787 = true := by
  decide +kernel
def t141786 : CertTree := (.conflictDup 1 4 4 6)
theorem t141786_ok : checkTreeNode 12 85 12 [1,7,9,5,11,10,3,0,0,4,2] [] [] t141786 = true := by
  decide +kernel
def t141785 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t141785_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,3,0,0,4,2] [11] [] t141785 = true := by
  decide +kernel
def t141784 : CertTree := (.conflictDup 0 3 8 11)
theorem t141784_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,3,0,11,4,2] [] [] t141784 = true := by
  decide +kernel
def t141783 : CertTree := (.conflictDup 2 4 6 8)
theorem t141783_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,3,11,0,4,2] [] [] t141783 = true := by
  decide +kernel
def t141782 : CertTree := (.conflictDup 2 4 5 7)
theorem t141782_ok : checkTreeNode 12 85 12 [1,7,9,5,10,11,3,0,0,4,2] [] [] t141782 = true := by
  decide +kernel
def t141781 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141781_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,3,0,0,4,2] [11] [] t141781 = true := by
  decide +kernel
def t141298 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t141298_ok : checkTreeNode 12 85 12 [1,4,0,0,10,9,3,11,7,6,2] [] [] t141298 = true := by
  decide +kernel
def t141297 : CertTree := (.advance 5 7 t175007)
theorem t141297_ok : checkTreeNode 12 85 12 [1,4,0,11,10,9,3,0,7,6,2] [] [] t141297 = true := by
  dsimp only [t141297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175007_ok]
  decide +kernel
def t141296 : CertTree := (.conflictDup 1 3 8 11)
theorem t141296_ok : checkTreeNode 12 85 12 [1,4,11,0,10,9,3,0,7,6,2] [] [] t141296 = true := by
  decide +kernel
def t141295 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t141295_ok : checkTreeNode 12 85 12 [1,4,0,0,10,9,3,0,7,6,2] [11] [] t141295 = true := by
  decide +kernel
def t141294 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t141294_ok : checkTreeNode 12 85 12 [1,4,0,10,0,9,3,11,7,6,2] [] [] t141294 = true := by
  decide +kernel
def t141293 : CertTree := (.advance 5 7 t175006)
theorem t141293_ok : checkTreeNode 12 85 12 [1,4,0,10,11,9,3,0,7,6,2] [] [] t141293 = true := by
  dsimp only [t141293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175006_ok]
  decide +kernel
def t141292 : CertTree := (.conflictDup 1 3 8 11)
theorem t141292_ok : checkTreeNode 12 85 12 [1,4,11,10,0,9,3,0,7,6,2] [] [] t141292 = true := by
  decide +kernel
def t141291 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141291_ok : checkTreeNode 12 85 12 [1,4,0,10,0,9,3,0,7,6,2] [11] [] t141291 = true := by
  decide +kernel
def t141290 : CertTree := (.branch false t175003 [(2,t175004),(5,t175005)])
theorem t141290_ok : checkTreeNode 12 85 12 [1,4,0,10,9,0,3,11,7,6,2] [] [] t141290 = true := by
  dsimp only [t141290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175003_ok,t175004_ok,t175005_ok]
  decide +kernel
def t141289 : CertTree := (.branch false t175000 [(2,t175001),(7,t175002)])
theorem t141289_ok : checkTreeNode 12 85 12 [1,4,0,10,9,11,3,0,7,6,2] [] [] t141289 = true := by
  dsimp only [t141289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175000_ok,t175001_ok,t175002_ok]
  decide +kernel
def t141288 : CertTree := (.conflictDup 1 3 8 11)
theorem t141288_ok : checkTreeNode 12 85 12 [1,4,11,10,9,0,3,0,7,6,2] [] [] t141288 = true := by
  decide +kernel
def t141287 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141287_ok : checkTreeNode 12 85 12 [1,4,0,10,9,0,3,0,7,6,2] [11] [] t141287 = true := by
  decide +kernel
def t141286 : CertTree := (.branch false t174997 [(2,t174998),(5,t174999)])
theorem t141286_ok : checkTreeNode 12 85 12 [1,4,0,9,10,0,3,11,7,6,2] [] [] t141286 = true := by
  dsimp only [t141286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174997_ok,t174998_ok,t174999_ok]
  decide +kernel
def t141285 : CertTree := (.branch false t174994 [(2,t174995),(7,t174996)])
theorem t141285_ok : checkTreeNode 12 85 12 [1,4,0,9,10,11,3,0,7,6,2] [] [] t141285 = true := by
  dsimp only [t141285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174994_ok,t174995_ok,t174996_ok]
  decide +kernel
def t141284 : CertTree := (.conflictDup 1 3 8 11)
theorem t141284_ok : checkTreeNode 12 85 12 [1,4,11,9,10,0,3,0,7,6,2] [] [] t141284 = true := by
  decide +kernel
def t141283 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141283_ok : checkTreeNode 12 85 12 [1,4,0,9,10,0,3,0,7,6,2] [11] [] t141283 = true := by
  decide +kernel
def t141282 : CertTree := (.branch false t174990 [(2,t174991),(3,t174992),(5,t174993)])
theorem t141282_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,3,7,11,6,2] [] [] t141282 = true := by
  dsimp only [t141282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174990_ok,t174991_ok,t174992_ok,t174993_ok]
  decide +kernel
def t141281 : CertTree := (.branch false t174986 [(2,t174987),(3,t174988),(8,t174989)])
theorem t141281_ok : checkTreeNode 12 85 12 [1,4,0,0,9,11,3,7,0,6,2] [] [] t141281 = true := by
  dsimp only [t141281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174986_ok,t174987_ok,t174988_ok,t174989_ok]
  decide +kernel
def t141280 : CertTree := (.branch false t174982 [(2,t174983),(5,t174984),(8,t174985)])
theorem t141280_ok : checkTreeNode 12 85 12 [1,4,0,11,9,0,3,7,0,6,2] [] [] t141280 = true := by
  dsimp only [t141280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174982_ok,t174983_ok,t174984_ok,t174985_ok]
  decide +kernel
def t141279 : CertTree := (.branch false t174978 [(3,t174979),(5,t174980),(8,t174981)])
theorem t141279_ok : checkTreeNode 12 85 12 [1,4,11,0,9,0,3,7,0,6,2] [] [] t141279 = true := by
  dsimp only [t141279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174978_ok,t174979_ok,t174980_ok,t174981_ok]
  decide +kernel
def t141278 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141278_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,3,7,0,6,2] [11] [] t141278 = true := by
  decide +kernel
def t141277 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t141277_ok : checkTreeNode 12 85 12 [1,4,0,9,0,0,3,7,11,6,2] [] [] t141277 = true := by
  decide +kernel
def t141276 : CertTree := (.branch false t174974 [(2,t174975),(4,t174976),(8,t174977)])
theorem t141276_ok : checkTreeNode 12 85 12 [1,4,0,9,0,11,3,7,0,6,2] [] [] t141276 = true := by
  dsimp only [t141276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174974_ok,t174975_ok,t174976_ok,t174977_ok]
  decide +kernel
def t141275 : CertTree := (.branch false t174970 [(2,t174971),(5,t174972),(8,t174973)])
theorem t141275_ok : checkTreeNode 12 85 12 [1,4,0,9,11,0,3,7,0,6,2] [] [] t141275 = true := by
  dsimp only [t141275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174970_ok,t174971_ok,t174972_ok,t174973_ok]
  decide +kernel
def t141274 : CertTree := (.branch false t174966 [(4,t174967),(5,t174968),(8,t174969)])
theorem t141274_ok : checkTreeNode 12 85 12 [1,4,11,9,0,0,3,7,0,6,2] [] [] t141274 = true := by
  dsimp only [t141274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174966_ok,t174967_ok,t174968_ok,t174969_ok]
  decide +kernel
def t141273 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141273_ok : checkTreeNode 12 85 12 [1,4,0,9,0,0,3,7,0,6,2] [11] [] t141273 = true := by
  decide +kernel
def t102932 : CertTree := (.advance 6 8 t141834)
theorem t102932_ok : checkTreeNode 12 85 11 [1,9,7,5,0,0,3,8,0,4,2] [] [] t102932 = true := by
  dsimp only [t102932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141834_ok]
  decide +kernel
def t102931 : CertTree := (.conflictDup 6 8 8 10)
theorem t102931_ok : checkTreeNode 12 85 11 [1,0,7,5,0,8,3,10,9,4,2] [] [] t102931 = true := by
  decide +kernel
def t102930 : CertTree := (.conflictDup 3 5 8 11)
theorem t102930_ok : checkTreeNode 12 85 11 [1,0,7,5,10,8,3,0,9,4,2] [] [] t102930 = true := by
  decide +kernel
def t102929 : CertTree := (.conflictDup 0 2 5 7)
theorem t102929_ok : checkTreeNode 12 85 11 [1,10,7,5,0,8,3,0,9,4,2] [] [] t102929 = true := by
  decide +kernel
def t102928 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t102928_ok : checkTreeNode 12 85 11 [1,0,7,5,0,8,3,0,9,4,2] [10] [] t102928 = true := by
  decide +kernel
def t102927 : CertTree := (.advance 5 7 t141833)
theorem t102927_ok : checkTreeNode 12 85 11 [1,9,7,5,0,8,3,0,0,4,2] [] [] t102927 = true := by
  dsimp only [t102927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141833_ok]
  decide +kernel
def t102926 : CertTree := (.conflictDup 6 8 8 10)
theorem t102926_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,3,10,9,4,2] [] [] t102926 = true := by
  decide +kernel
def t102925 : CertTree := (.conflictDup 5 7 8 10)
theorem t102925_ok : checkTreeNode 12 85 11 [1,7,0,5,0,10,3,0,9,4,2] [] [] t102925 = true := by
  decide +kernel
def t102924 : CertTree := (.conflictDup 3 5 8 11)
theorem t102924_ok : checkTreeNode 12 85 11 [1,7,0,5,10,0,3,0,9,4,2] [] [] t102924 = true := by
  decide +kernel
def t102923 : CertTree := (.conflictDup 2 4 8 11)
theorem t102923_ok : checkTreeNode 12 85 11 [1,7,10,5,0,0,3,0,9,4,2] [] [] t102923 = true := by
  decide +kernel
def t102922 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102922_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,3,0,9,4,2] [10] [] t102922 = true := by
  decide +kernel
def t102921 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t102921_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,3,9,10,4,2] [] [] t102921 = true := by
  decide +kernel
def t102920 : CertTree := (.branch false t141829 [(2,t141830),(4,t141831),(8,t141832)])
theorem t102920_ok : checkTreeNode 12 85 11 [1,7,0,5,0,10,3,9,0,4,2] [] [] t102920 = true := by
  dsimp only [t102920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141829_ok,t141830_ok,t141831_ok,t141832_ok]
  decide +kernel
def t102919 : CertTree := (.branch false t141825 [(2,t141826),(5,t141827),(8,t141828)])
theorem t102919_ok : checkTreeNode 12 85 11 [1,7,0,5,10,0,3,9,0,4,2] [] [] t102919 = true := by
  dsimp only [t102919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141825_ok,t141826_ok,t141827_ok,t141828_ok]
  decide +kernel
def t102918 : CertTree := (.branch false t141821 [(4,t141822),(5,t141823),(8,t141824)])
theorem t102918_ok : checkTreeNode 12 85 11 [1,7,10,5,0,0,3,9,0,4,2] [] [] t102918 = true := by
  dsimp only [t102918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141821_ok,t141822_ok,t141823_ok,t141824_ok]
  decide +kernel
def t102917 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102917_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,3,9,0,4,2] [10] [] t102917 = true := by
  decide +kernel
def t102916 : CertTree := (.branch false t141817 [(2,t141818),(4,t141819),(7,t141820)])
theorem t102916_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,3,0,10,4,2] [] [] t102916 = true := by
  dsimp only [t102916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141817_ok,t141818_ok,t141819_ok,t141820_ok]
  decide +kernel
def t102915 : CertTree := (.branch false t141813 [(2,t141814),(4,t141815),(8,t141816)])
theorem t102915_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,3,10,0,4,2] [] [] t102915 = true := by
  dsimp only [t102915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141813_ok,t141814_ok,t141815_ok,t141816_ok]
  decide +kernel
def t102914 : CertTree := (.branch false t141809 [(2,t141810),(7,t141811),(8,t141812)])
theorem t102914_ok : checkTreeNode 12 85 11 [1,7,0,5,10,9,3,0,0,4,2] [] [] t102914 = true := by
  dsimp only [t102914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141809_ok,t141810_ok,t141811_ok,t141812_ok]
  decide +kernel
def t102913 : CertTree := (.branch false t141805 [(4,t141806),(7,t141807),(8,t141808)])
theorem t102913_ok : checkTreeNode 12 85 11 [1,7,10,5,0,9,3,0,0,4,2] [] [] t102913 = true := by
  dsimp only [t102913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141805_ok,t141806_ok,t141807_ok,t141808_ok]
  decide +kernel
def t102912 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t102912_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,3,0,0,4,2] [10] [] t102912 = true := by
  decide +kernel
def t102911 : CertTree := (.conflictDup 3 5 8 10)
theorem t102911_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,3,0,10,4,2] [] [] t102911 = true := by
  decide +kernel
def t102910 : CertTree := (.branch false t141801 [(2,t141802),(5,t141803),(8,t141804)])
theorem t102910_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,3,10,0,4,2] [] [] t102910 = true := by
  dsimp only [t102910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141801_ok,t141802_ok,t141803_ok,t141804_ok]
  decide +kernel
def t102909 : CertTree := (.branch false t141797 [(2,t141798),(7,t141799),(8,t141800)])
theorem t102909_ok : checkTreeNode 12 85 11 [1,7,0,5,9,10,3,0,0,4,2] [] [] t102909 = true := by
  dsimp only [t102909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141797_ok,t141798_ok,t141799_ok,t141800_ok]
  decide +kernel
def t102908 : CertTree := (.branch false t141793 [(5,t141794),(7,t141795),(8,t141796)])
theorem t102908_ok : checkTreeNode 12 85 11 [1,7,10,5,9,0,3,0,0,4,2] [] [] t102908 = true := by
  dsimp only [t102908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141793_ok,t141794_ok,t141795_ok,t141796_ok]
  decide +kernel
def t102907 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102907_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,3,0,0,4,2] [10] [] t102907 = true := by
  decide +kernel
def t102906 : CertTree := (.conflictDup 1 3 8 11)
theorem t102906_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,3,0,10,4,2] [] [] t102906 = true := by
  decide +kernel
def t102905 : CertTree := (.branch false t141789 [(4,t141790),(5,t141791),(8,t141792)])
theorem t102905_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,3,10,0,4,2] [] [] t102905 = true := by
  dsimp only [t102905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141789_ok,t141790_ok,t141791_ok,t141792_ok]
  decide +kernel
def t102904 : CertTree := (.branch false t141785 [(4,t141786),(7,t141787),(8,t141788)])
theorem t102904_ok : checkTreeNode 12 85 11 [1,7,9,5,0,10,3,0,0,4,2] [] [] t102904 = true := by
  dsimp only [t102904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141785_ok,t141786_ok,t141787_ok,t141788_ok]
  decide +kernel
def t102903 : CertTree := (.branch false t141781 [(5,t141782),(7,t141783),(8,t141784)])
theorem t102903_ok : checkTreeNode 12 85 11 [1,7,9,5,10,0,3,0,0,4,2] [] [] t102903 = true := by
  dsimp only [t102903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141781_ok,t141782_ok,t141783_ok,t141784_ok]
  decide +kernel
def t102902 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t102902_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,3,0,0,4,2] [10] [] t102902 = true := by
  decide +kernel
def t102291 : CertTree := (.conflictDup 6 8 8 10)
theorem t102291_ok : checkTreeNode 12 85 11 [1,4,0,0,0,9,3,10,7,6,2] [] [] t102291 = true := by
  decide +kernel
def t102290 : CertTree := (.branch false t141295 [(2,t141296),(3,t141297),(7,t141298)])
theorem t102290_ok : checkTreeNode 12 85 11 [1,4,0,0,10,9,3,0,7,6,2] [] [] t102290 = true := by
  dsimp only [t102290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141295_ok,t141296_ok,t141297_ok,t141298_ok]
  decide +kernel
def t102289 : CertTree := (.branch false t141291 [(2,t141292),(4,t141293),(7,t141294)])
theorem t102289_ok : checkTreeNode 12 85 11 [1,4,0,10,0,9,3,0,7,6,2] [] [] t102289 = true := by
  dsimp only [t102289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141291_ok,t141292_ok,t141293_ok,t141294_ok]
  decide +kernel
def t102288 : CertTree := (.conflictDup 0 3 8 11)
theorem t102288_ok : checkTreeNode 12 85 11 [1,4,10,0,0,9,3,0,7,6,2] [] [] t102288 = true := by
  decide +kernel
def t102287 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t102287_ok : checkTreeNode 12 85 11 [1,4,0,0,0,9,3,0,7,6,2] [10] [] t102287 = true := by
  decide +kernel
def t102286 : CertTree := (.conflictDup 6 8 8 10)
theorem t102286_ok : checkTreeNode 12 85 11 [1,4,0,0,9,0,3,10,7,6,2] [] [] t102286 = true := by
  decide +kernel
def t102285 : CertTree := (.conflictDup 5 7 8 10)
theorem t102285_ok : checkTreeNode 12 85 11 [1,4,0,0,9,10,3,0,7,6,2] [] [] t102285 = true := by
  decide +kernel
def t102284 : CertTree := (.branch false t141287 [(2,t141288),(5,t141289),(7,t141290)])
theorem t102284_ok : checkTreeNode 12 85 11 [1,4,0,10,9,0,3,0,7,6,2] [] [] t102284 = true := by
  dsimp only [t102284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141287_ok,t141288_ok,t141289_ok,t141290_ok]
  decide +kernel
def t102283 : CertTree := (.conflictDup 0 3 8 11)
theorem t102283_ok : checkTreeNode 12 85 11 [1,4,10,0,9,0,3,0,7,6,2] [] [] t102283 = true := by
  decide +kernel
def t102282 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102282_ok : checkTreeNode 12 85 11 [1,4,0,0,9,0,3,0,7,6,2] [10] [] t102282 = true := by
  decide +kernel
def t102281 : CertTree := (.conflictDup 6 8 8 10)
theorem t102281_ok : checkTreeNode 12 85 11 [1,4,0,9,0,0,3,10,7,6,2] [] [] t102281 = true := by
  decide +kernel
def t102280 : CertTree := (.conflictDup 5 7 8 10)
theorem t102280_ok : checkTreeNode 12 85 11 [1,4,0,9,0,10,3,0,7,6,2] [] [] t102280 = true := by
  decide +kernel
def t102279 : CertTree := (.branch false t141283 [(2,t141284),(5,t141285),(7,t141286)])
theorem t102279_ok : checkTreeNode 12 85 11 [1,4,0,9,10,0,3,0,7,6,2] [] [] t102279 = true := by
  dsimp only [t102279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141283_ok,t141284_ok,t141285_ok,t141286_ok]
  decide +kernel
def t102278 : CertTree := (.conflictDup 0 3 8 11)
theorem t102278_ok : checkTreeNode 12 85 11 [1,4,10,9,0,0,3,0,7,6,2] [] [] t102278 = true := by
  decide +kernel
def t102277 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102277_ok : checkTreeNode 12 85 11 [1,4,0,9,0,0,3,0,7,6,2] [10] [] t102277 = true := by
  decide +kernel
def t102276 : CertTree := (.branch false t141278 [(2,t141279),(3,t141280),(5,t141281),(8,t141282)])
theorem t102276_ok : checkTreeNode 12 85 11 [1,4,0,0,9,0,3,7,0,6,2] [] [] t102276 = true := by
  dsimp only [t102276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141278_ok,t141279_ok,t141280_ok,t141281_ok,t141282_ok]
  decide +kernel
def t102275 : CertTree := (.branch false t141273 [(2,t141274),(4,t141275),(5,t141276),(8,t141277)])
theorem t102275_ok : checkTreeNode 12 85 11 [1,4,0,9,0,0,3,7,0,6,2] [] [] t102275 = true := by
  dsimp only [t102275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141273_ok,t141274_ok,t141275_ok,t141276_ok,t141277_ok]
  decide +kernel
def t65011 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65011_ok : checkTreeNode 12 85 10 [1,0,7,5,0,0,3,8,9,4,2] [] [] t65011 = true := by
  decide +kernel
def t65010 : CertTree := (.conflictDup 2 4 5 7)
theorem t65010_ok : checkTreeNode 12 85 10 [1,0,7,5,0,9,3,8,0,4,2] [] [] t65010 = true := by
  decide +kernel
def t65009 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65009_ok : checkTreeNode 12 85 10 [1,0,7,5,9,0,3,8,0,4,2] [] [] t65009 = true := by
  decide +kernel
def t65008 : CertTree := (.advance 0 2 t102932)
theorem t65008_ok : checkTreeNode 12 85 10 [1,9,7,5,0,0,3,8,0,4,2] [] [] t65008 = true := by
  dsimp only [t65008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102932_ok]
  decide +kernel
def t65007 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65007_ok : checkTreeNode 12 85 10 [1,0,7,5,0,0,3,8,0,4,2] [9] [] t65007 = true := by
  decide +kernel
def t65006 : CertTree := (.branch false t102928 [(1,t102929),(4,t102930),(7,t102931)])
theorem t65006_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,3,0,9,4,2] [] [] t65006 = true := by
  dsimp only [t65006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102928_ok,t102929_ok,t102930_ok,t102931_ok]
  decide +kernel
def t65005 : CertTree := (.conflictDup 2 4 6 8)
theorem t65005_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,3,9,0,4,2] [] [] t65005 = true := by
  decide +kernel
def t65004 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t65004_ok : checkTreeNode 12 85 10 [1,0,7,5,9,8,3,0,0,4,2] [] [] t65004 = true := by
  decide +kernel
def t65003 : CertTree := (.advance 0 2 t102927)
theorem t65003_ok : checkTreeNode 12 85 10 [1,9,7,5,0,8,3,0,0,4,2] [] [] t65003 = true := by
  dsimp only [t65003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102927_ok]
  decide +kernel
def t65002 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t65002_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,3,0,0,4,2] [9] [] t65002 = true := by
  decide +kernel
def t65001 : CertTree := (.branch false t102922 [(2,t102923),(4,t102924),(5,t102925),(7,t102926)])
theorem t65001_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,3,0,9,4,2] [] [] t65001 = true := by
  dsimp only [t65001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102922_ok,t102923_ok,t102924_ok,t102925_ok,t102926_ok]
  decide +kernel
def t65000 : CertTree := (.branch false t102917 [(2,t102918),(4,t102919),(5,t102920),(8,t102921)])
theorem t65000_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,3,9,0,4,2] [] [] t65000 = true := by
  dsimp only [t65000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102917_ok,t102918_ok,t102919_ok,t102920_ok,t102921_ok]
  decide +kernel
def t64999 : CertTree := (.branch false t102912 [(2,t102913),(4,t102914),(7,t102915),(8,t102916)])
theorem t64999_ok : checkTreeNode 12 85 10 [1,7,0,5,0,9,3,0,0,4,2] [] [] t64999 = true := by
  dsimp only [t64999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102912_ok,t102913_ok,t102914_ok,t102915_ok,t102916_ok]
  decide +kernel
def t64998 : CertTree := (.branch false t102907 [(2,t102908),(5,t102909),(7,t102910),(8,t102911)])
theorem t64998_ok : checkTreeNode 12 85 10 [1,7,0,5,9,0,3,0,0,4,2] [] [] t64998 = true := by
  dsimp only [t64998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102907_ok,t102908_ok,t102909_ok,t102910_ok,t102911_ok]
  decide +kernel
def t64997 : CertTree := (.branch false t102902 [(4,t102903),(5,t102904),(7,t102905),(8,t102906)])
theorem t64997_ok : checkTreeNode 12 85 10 [1,7,9,5,0,0,3,0,0,4,2] [] [] t64997 = true := by
  dsimp only [t64997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102902_ok,t102903_ok,t102904_ok,t102905_ok,t102906_ok]
  decide +kernel
def t64996 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t64996_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,3,0,0,4,2] [9] [] t64996 = true := by
  decide +kernel
def t64248 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t64248_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,3,9,7,6,2] [] [] t64248 = true := by
  decide +kernel
def t64247 : CertTree := (.branch false t102287 [(2,t102288),(3,t102289),(4,t102290),(7,t102291)])
theorem t64247_ok : checkTreeNode 12 85 10 [1,4,0,0,0,9,3,0,7,6,2] [] [] t64247 = true := by
  dsimp only [t64247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102287_ok,t102288_ok,t102289_ok,t102290_ok,t102291_ok]
  decide +kernel
def t64246 : CertTree := (.branch false t102282 [(2,t102283),(3,t102284),(5,t102285),(7,t102286)])
theorem t64246_ok : checkTreeNode 12 85 10 [1,4,0,0,9,0,3,0,7,6,2] [] [] t64246 = true := by
  dsimp only [t64246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102282_ok,t102283_ok,t102284_ok,t102285_ok,t102286_ok]
  decide +kernel
def t64245 : CertTree := (.branch false t102277 [(2,t102278),(4,t102279),(5,t102280),(7,t102281)])
theorem t64245_ok : checkTreeNode 12 85 10 [1,4,0,9,0,0,3,0,7,6,2] [] [] t64245 = true := by
  dsimp only [t64245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102277_ok,t102278_ok,t102279_ok,t102280_ok,t102281_ok]
  decide +kernel
def t64244 : CertTree := (.conflictDup 1 3 8 10)
theorem t64244_ok : checkTreeNode 12 85 10 [1,4,9,0,0,0,3,0,7,6,2] [] [] t64244 = true := by
  decide +kernel
def t64243 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t64243_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,3,0,7,6,2] [9] [] t64243 = true := by
  decide +kernel
def t64242 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t64242_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,3,7,9,6,2] [] [] t64242 = true := by
  decide +kernel
def t64241 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t64241_ok : checkTreeNode 12 85 10 [1,4,0,0,0,9,3,7,0,6,2] [] [] t64241 = true := by
  decide +kernel
def t64240 : CertTree := (.advance 6 8 t102276)
theorem t64240_ok : checkTreeNode 12 85 10 [1,4,0,0,9,0,3,7,0,6,2] [] [] t64240 = true := by
  dsimp only [t64240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102276_ok]
  decide +kernel
def t64239 : CertTree := (.advance 6 8 t102275)
theorem t64239_ok : checkTreeNode 12 85 10 [1,4,0,9,0,0,3,7,0,6,2] [] [] t64239 = true := by
  dsimp only [t64239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102275_ok]
  decide +kernel
def t64238 : CertTree := (.dual 2 [(1,p 0x94a47962108),(1,p 0x2529162108)] [])
theorem t64238_ok : checkTreeNode 12 85 10 [1,4,9,0,0,0,3,7,0,6,2] [] [] t64238 = true := by
  decide +kernel
def t64237 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t64237_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,3,7,0,6,2] [9] [] t64237 = true := by
  decide +kernel
def t34810 : CertTree := (.conflictDup 2 4 8 10)
theorem t34810_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,3,0,8,4,2] [] [] t34810 = true := by
  decide +kernel
def t34809 : CertTree := (.branch false t65007 [(1,t65008),(4,t65009),(5,t65010),(8,t65011)])
theorem t34809_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,3,8,0,4,2] [] [] t34809 = true := by
  dsimp only [t34809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65007_ok,t65008_ok,t65009_ok,t65010_ok,t65011_ok]
  decide +kernel
def t34808 : CertTree := (.branch false t65002 [(1,t65003),(4,t65004),(7,t65005),(8,t65006)])
theorem t34808_ok : checkTreeNode 12 85 9 [1,0,7,5,0,8,3,0,0,4,2] [] [] t34808 = true := by
  dsimp only [t34808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65002_ok,t65003_ok,t65004_ok,t65005_ok,t65006_ok]
  decide +kernel
def t34807 : CertTree := (.dual 9999 [(333,p 0xbae5a0e44831439881cc3162882),(334,p 0xbae5a0e44731439881cc3162882),(333,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t34807_ok : checkTreeNode 12 85 9 [1,0,7,5,8,0,3,0,0,4,2] [] [] t34807 = true := by
  decide +kernel
def t34806 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t34806_ok : checkTreeNode 12 85 9 [1,8,7,5,0,0,3,0,0,4,2] [] [] t34806 = true := by
  decide +kernel
def t34805 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34805_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,3,0,0,4,2] [8] [] t34805 = true := by
  decide +kernel
def t34804 : CertTree := (.branch false t64996 [(2,t64997),(4,t64998),(5,t64999),(7,t65000),(8,t65001)])
theorem t34804_ok : checkTreeNode 12 85 9 [1,7,0,5,0,0,3,0,0,4,2] [] [] t34804 = true := by
  dsimp only [t34804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64996_ok,t64997_ok,t64998_ok,t64999_ok,t65000_ok,t65001_ok]
  decide +kernel
def t34326 : CertTree := (.branch false t64243 [(2,t64244),(3,t64245),(4,t64246),(5,t64247),(7,t64248)])
theorem t34326_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,3,0,7,6,2] [] [] t34326 = true := by
  dsimp only [t34326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64243_ok,t64244_ok,t64245_ok,t64246_ok,t64247_ok,t64248_ok]
  decide +kernel
def t34325 : CertTree := (.branch false t64237 [(2,t64238),(3,t64239),(4,t64240),(5,t64241),(8,t64242)])
theorem t34325_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,3,7,0,6,2] [] [] t34325 = true := by
  dsimp only [t34325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64237_ok,t64238_ok,t64239_ok,t64240_ok,t64241_ok,t64242_ok]
  decide +kernel
def t17623 : CertTree := (.branch false t34805 [(1,t34806),(4,t34807),(5,t34808),(7,t34809),(8,t34810)])
theorem t17623_ok : checkTreeNode 12 85 8 [1,0,7,5,0,0,3,0,0,4,2] [] [] t17623 = true := by
  dsimp only [t17623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34805_ok,t34806_ok,t34807_ok,t34808_ok,t34809_ok,t34810_ok]
  decide +kernel
def t17622 : CertTree := (.advance 0 2 t34804)
theorem t17622_ok : checkTreeNode 12 85 8 [1,7,0,5,0,0,3,0,0,4,2] [] [] t17622 = true := by
  dsimp only [t17622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34804_ok]
  decide +kernel
def t17621 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t17621_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,3,0,0,4,2] [7] [] t17621 = true := by
  decide +kernel
def t17290 : CertTree := (.advance 9 11 t34326)
theorem t17290_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,0,7,6,2] [] [] t17290 = true := by
  dsimp only [t17290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34326_ok]
  decide +kernel
def t17289 : CertTree := (.advance 9 11 t34325)
theorem t17289_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,7,0,6,2] [] [] t17289 = true := by
  dsimp only [t17289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34325_ok]
  decide +kernel
end Pure12L85
