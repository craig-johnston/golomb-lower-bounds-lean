import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210322 : CertTree := (.conflictDup 2 4 8 11)
theorem t210322_ok : checkTreeNode 12 85 17 [1,5,8,15,11,9,10,2,16,4,3] [] [] t210322 = true := by
  decide +kernel
def t210321 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210321_ok : checkTreeNode 12 85 17 [1,5,8,15,11,9,10,2,0,4,3] [16] [] t210321 = true := by
  decide +kernel
def t210305 : CertTree := (.conflictDup 4 6 8 10)
theorem t210305_ok : checkTreeNode 12 85 17 [1,5,9,13,11,8,10,2,16,3,4] [] [] t210305 = true := by
  decide +kernel
def t210304 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210304_ok : checkTreeNode 12 85 17 [1,5,9,13,11,8,10,2,0,3,4] [16] [] t210304 = true := by
  decide +kernel
def t208656 : CertTree := (.conflictDup 5 7 8 10)
theorem t208656_ok : checkTreeNode 12 85 16 [1,5,8,0,11,9,10,2,15,4,3] [] [] t208656 = true := by
  decide +kernel
def t208655 : CertTree := (.branch false t210321 [(8,t210322)])
theorem t208655_ok : checkTreeNode 12 85 16 [1,5,8,15,11,9,10,2,0,4,3] [] [] t208655 = true := by
  dsimp only [t208655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210321_ok,t210322_ok]
  decide +kernel
def t208654 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208654_ok : checkTreeNode 12 85 16 [1,5,8,0,11,9,10,2,0,4,3] [15] [] t208654 = true := by
  decide +kernel
def t208653 : CertTree := (.conflictDup 5 7 7 10)
theorem t208653_ok : checkTreeNode 12 85 16 [1,5,8,0,9,11,10,2,15,4,3] [] [] t208653 = true := by
  decide +kernel
def t208652 : CertTree := (.conflictDup 2 4 5 8)
theorem t208652_ok : checkTreeNode 12 85 16 [1,5,8,15,9,11,10,2,0,4,3] [] [] t208652 = true := by
  decide +kernel
def t208651 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208651_ok : checkTreeNode 12 85 16 [1,5,8,0,9,11,10,2,0,4,3] [15] [] t208651 = true := by
  decide +kernel
def t208619 : CertTree := (.branch false t210304 [(8,t210305)])
theorem t208619_ok : checkTreeNode 12 85 16 [1,5,9,13,11,8,10,2,0,3,4] [] [] t208619 = true := by
  dsimp only [t208619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210304_ok,t210305_ok]
  decide +kernel
def t202966 : CertTree := (.branch false t208654 [(3,t208655),(8,t208656)])
theorem t202966_ok : checkTreeNode 12 85 15 [1,5,8,0,11,9,10,2,0,4,3] [] [] t202966 = true := by
  dsimp only [t202966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208654_ok,t208655_ok,t208656_ok]
  decide +kernel
def t202965 : CertTree := (.branch false t208651 [(3,t208652),(8,t208653)])
theorem t202965_ok : checkTreeNode 12 85 15 [1,5,8,0,9,11,10,2,0,4,3] [] [] t202965 = true := by
  dsimp only [t202965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208651_ok,t208652_ok,t208653_ok]
  decide +kernel
def t202871 : CertTree := (.conflictDup 4 6 8 11)
theorem t202871_ok : checkTreeNode 12 85 15 [1,5,10,12,13,8,9,2,14,3,4] [] [] t202871 = true := by
  decide +kernel
def t202870 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t202870_ok : checkTreeNode 12 85 15 [1,5,10,12,13,8,9,2,0,3,4] [14] [] t202870 = true := by
  decide +kernel
def t202869 : CertTree := (.advance 0 3 t208619)
theorem t202869_ok : checkTreeNode 12 85 15 [1,5,9,13,11,8,10,2,0,3,4] [] [] t202869 = true := by
  dsimp only [t202869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208619_ok]
  decide +kernel
def t189862 : CertTree := (.conflictDup 3 5 8 11)
theorem t189862_ok : checkTreeNode 12 85 14 [1,5,0,8,12,10,9,2,13,4,3] [] [] t189862 = true := by
  decide +kernel
def t189861 : CertTree := (.conflictDup 2 4 5 8)
theorem t189861_ok : checkTreeNode 12 85 14 [1,5,13,8,12,10,9,2,0,4,3] [] [] t189861 = true := by
  decide +kernel
def t189860 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189860_ok : checkTreeNode 12 85 14 [1,5,0,8,12,10,9,2,0,4,3] [13] [] t189860 = true := by
  decide +kernel
def t189859 : CertTree := (.conflictDup 2 4 8 11)
theorem t189859_ok : checkTreeNode 12 85 14 [1,5,12,8,0,10,9,2,13,4,3] [] [] t189859 = true := by
  decide +kernel
def t189858 : CertTree := (.conflictDup 3 5 5 8)
theorem t189858_ok : checkTreeNode 12 85 14 [1,5,12,8,13,10,9,2,0,4,3] [] [] t189858 = true := by
  decide +kernel
def t189857 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189857_ok : checkTreeNode 12 85 14 [1,5,12,8,0,10,9,2,0,4,3] [13] [] t189857 = true := by
  decide +kernel
def t189856 : CertTree := (.conflictDup 4 6 7 11)
theorem t189856_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,9,2,13,4,3] [] [] t189856 = true := by
  decide +kernel
def t189855 : CertTree := (.conflictDup 2 4 5 7)
theorem t189855_ok : checkTreeNode 12 85 14 [1,5,13,8,10,12,9,2,0,4,3] [] [] t189855 = true := by
  decide +kernel
def t189854 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189854_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,9,2,0,4,3] [13] [] t189854 = true := by
  decide +kernel
def t189853 : CertTree := (.conflictDup 3 5 8 11)
theorem t189853_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,9,2,13,4,3] [] [] t189853 = true := by
  decide +kernel
def t189852 : CertTree := (.conflictDup 0 4 5 8)
theorem t189852_ok : checkTreeNode 12 85 14 [1,5,10,8,12,13,9,2,0,4,3] [] [] t189852 = true := by
  decide +kernel
def t189851 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189851_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,9,2,0,4,3] [13] [] t189851 = true := by
  decide +kernel
def t189850 : CertTree := (.conflictDup 4 6 8 11)
theorem t189850_ok : checkTreeNode 12 85 14 [1,5,0,8,9,11,10,2,13,4,3] [] [] t189850 = true := by
  decide +kernel
def t189849 : CertTree := (.conflictDup 2 4 5 7)
theorem t189849_ok : checkTreeNode 12 85 14 [1,5,13,8,9,11,10,2,0,4,3] [] [] t189849 = true := by
  decide +kernel
def t189848 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189848_ok : checkTreeNode 12 85 14 [1,5,0,8,9,11,10,2,0,4,3] [13] [] t189848 = true := by
  decide +kernel
def t189847 : CertTree := (.conflictDup 2 4 8 10)
theorem t189847_ok : checkTreeNode 12 85 14 [1,5,9,8,11,0,10,2,13,4,3] [] [] t189847 = true := by
  decide +kernel
def t189846 : CertTree := (.conflictDup 0 4 5 7)
theorem t189846_ok : checkTreeNode 12 85 14 [1,5,9,8,11,13,10,2,0,4,3] [] [] t189846 = true := by
  decide +kernel
def t189845 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189845_ok : checkTreeNode 12 85 14 [1,5,9,8,11,0,10,2,0,4,3] [13] [] t189845 = true := by
  decide +kernel
def t189844 : CertTree := (.advance 0 3 t202966)
theorem t189844_ok : checkTreeNode 12 85 14 [1,5,8,0,11,9,10,2,0,4,3] [] [] t189844 = true := by
  dsimp only [t189844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202966_ok]
  decide +kernel
def t189843 : CertTree := (.advance 0 3 t202965)
theorem t189843_ok : checkTreeNode 12 85 14 [1,5,8,0,9,11,10,2,0,4,3] [] [] t189843 = true := by
  dsimp only [t189843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202965_ok]
  decide +kernel
def t189652 : CertTree := (.conflictDup 3 5 7 11)
theorem t189652_ok : checkTreeNode 12 85 14 [1,5,0,12,10,8,9,2,13,3,4] [] [] t189652 = true := by
  decide +kernel
def t189651 : CertTree := (.conflictDup 0 3 5 8)
theorem t189651_ok : checkTreeNode 12 85 14 [1,5,13,12,10,8,9,2,0,3,4] [] [] t189651 = true := by
  decide +kernel
def t189650 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189650_ok : checkTreeNode 12 85 14 [1,5,0,12,10,8,9,2,0,3,4] [13] [] t189650 = true := by
  decide +kernel
def t189649 : CertTree := (.conflictDup 4 6 8 11)
theorem t189649_ok : checkTreeNode 12 85 14 [1,5,0,10,12,8,9,2,13,3,4] [] [] t189649 = true := by
  decide +kernel
def t189648 : CertTree := (.conflictDup 0 3 5 8)
theorem t189648_ok : checkTreeNode 12 85 14 [1,5,13,10,12,8,9,2,0,3,4] [] [] t189648 = true := by
  decide +kernel
def t189647 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189647_ok : checkTreeNode 12 85 14 [1,5,0,10,12,8,9,2,0,3,4] [13] [] t189647 = true := by
  decide +kernel
def t189646 : CertTree := (.conflictDup 4 6 8 11)
theorem t189646_ok : checkTreeNode 12 85 14 [1,5,10,0,12,8,9,2,13,3,4] [] [] t189646 = true := by
  decide +kernel
def t189645 : CertTree := (.conflictDup 0 4 4 7)
theorem t189645_ok : checkTreeNode 12 85 14 [1,5,10,13,12,8,9,2,0,3,4] [] [] t189645 = true := by
  decide +kernel
def t189644 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189644_ok : checkTreeNode 12 85 14 [1,5,10,0,12,8,9,2,0,3,4] [13] [] t189644 = true := by
  decide +kernel
def t189643 : CertTree := (.conflictDup 0 3 8 10)
theorem t189643_ok : checkTreeNode 12 85 14 [1,5,10,12,0,8,9,2,13,3,4] [] [] t189643 = true := by
  decide +kernel
def t189642 : CertTree := (.branch false t202870 [(8,t202871)])
theorem t189642_ok : checkTreeNode 12 85 14 [1,5,10,12,13,8,9,2,0,3,4] [] [] t189642 = true := by
  dsimp only [t189642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202870_ok,t202871_ok]
  decide +kernel
def t189641 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189641_ok : checkTreeNode 12 85 14 [1,5,10,12,0,8,9,2,0,3,4] [13] [] t189641 = true := by
  decide +kernel
def t189640 : CertTree := (.conflictDup 5 8 8 11)
theorem t189640_ok : checkTreeNode 12 85 14 [1,5,9,0,11,8,10,2,13,3,4] [] [] t189640 = true := by
  decide +kernel
def t189639 : CertTree := (.advance 1 3 t202869)
theorem t189639_ok : checkTreeNode 12 85 14 [1,5,9,13,11,8,10,2,0,3,4] [] [] t189639 = true := by
  dsimp only [t189639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202869_ok]
  decide +kernel
def t189638 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189638_ok : checkTreeNode 12 85 14 [1,5,9,0,11,8,10,2,0,3,4] [13] [] t189638 = true := by
  decide +kernel
def t163742 : CertTree := (.conflictDup 5 7 8 11)
theorem t163742_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,9,2,12,4,3] [] [] t163742 = true := by
  decide +kernel
def t163741 : CertTree := (.branch false t189860 [(2,t189861),(8,t189862)])
theorem t163741_ok : checkTreeNode 12 85 13 [1,5,0,8,12,10,9,2,0,4,3] [] [] t163741 = true := by
  dsimp only [t163741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189860_ok,t189861_ok,t189862_ok]
  decide +kernel
def t163740 : CertTree := (.branch false t189857 [(4,t189858),(8,t189859)])
theorem t163740_ok : checkTreeNode 12 85 13 [1,5,12,8,0,10,9,2,0,4,3] [] [] t163740 = true := by
  dsimp only [t163740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189857_ok,t189858_ok,t189859_ok]
  decide +kernel
def t163739 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163739_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,9,2,0,4,3] [12] [] t163739 = true := by
  decide +kernel
def t163738 : CertTree := (.conflictDup 3 5 7 10)
theorem t163738_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,9,2,12,4,3] [] [] t163738 = true := by
  decide +kernel
def t163737 : CertTree := (.branch false t189854 [(2,t189855),(8,t189856)])
theorem t163737_ok : checkTreeNode 12 85 13 [1,5,0,8,10,12,9,2,0,4,3] [] [] t163737 = true := by
  dsimp only [t163737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189854_ok,t189855_ok,t189856_ok]
  decide +kernel
def t163736 : CertTree := (.conflictDup 0 3 3 5)
theorem t163736_ok : checkTreeNode 12 85 13 [1,5,12,8,10,0,9,2,0,4,3] [] [] t163736 = true := by
  decide +kernel
def t163735 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163735_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,9,2,0,4,3] [12] [] t163735 = true := by
  decide +kernel
def t163734 : CertTree := (.conflictDup 0 3 8 10)
theorem t163734_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,9,2,12,4,3] [] [] t163734 = true := by
  decide +kernel
def t163733 : CertTree := (.conflictDup 1 4 5 8)
theorem t163733_ok : checkTreeNode 12 85 13 [1,5,10,8,0,12,9,2,0,4,3] [] [] t163733 = true := by
  decide +kernel
def t163732 : CertTree := (.branch false t189851 [(5,t189852),(8,t189853)])
theorem t163732_ok : checkTreeNode 12 85 13 [1,5,10,8,12,0,9,2,0,4,3] [] [] t163732 = true := by
  dsimp only [t163732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189851_ok,t189852_ok,t189853_ok]
  decide +kernel
def t163731 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t163731_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,9,2,0,4,3] [12] [] t163731 = true := by
  decide +kernel
def t163730 : CertTree := (.conflictDup 4 6 8 11)
theorem t163730_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,11,2,12,4,3] [] [] t163730 = true := by
  decide +kernel
def t163729 : CertTree := (.conflictDup 2 4 5 7)
theorem t163729_ok : checkTreeNode 12 85 13 [1,5,12,8,10,9,11,2,0,4,3] [] [] t163729 = true := by
  decide +kernel
def t163728 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163728_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,11,2,0,4,3] [12] [] t163728 = true := by
  decide +kernel
def t163727 : CertTree := (.conflictDup 0 3 8 10)
theorem t163727_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,11,2,12,4,3] [] [] t163727 = true := by
  decide +kernel
def t163726 : CertTree := (.conflictDup 3 5 5 7)
theorem t163726_ok : checkTreeNode 12 85 13 [1,5,10,8,12,9,11,2,0,4,3] [] [] t163726 = true := by
  decide +kernel
def t163725 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t163725_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,11,2,0,4,3] [12] [] t163725 = true := by
  decide +kernel
def t163724 : CertTree := (.conflictDup 3 5 8 11)
theorem t163724_ok : checkTreeNode 12 85 13 [1,5,10,8,11,9,0,2,12,4,3] [] [] t163724 = true := by
  decide +kernel
def t163723 : CertTree := (.conflictDup 1 4 5 8)
theorem t163723_ok : checkTreeNode 12 85 13 [1,5,10,8,11,9,12,2,0,4,3] [] [] t163723 = true := by
  decide +kernel
def t163722 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163722_ok : checkTreeNode 12 85 13 [1,5,10,8,11,9,0,2,0,4,3] [12] [] t163722 = true := by
  decide +kernel
def t163721 : CertTree := (.branch false t189848 [(2,t189849),(8,t189850)])
theorem t163721_ok : checkTreeNode 12 85 13 [1,5,0,8,9,11,10,2,0,4,3] [] [] t163721 = true := by
  dsimp only [t163721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189848_ok,t189849_ok,t189850_ok]
  decide +kernel
def t163720 : CertTree := (.conflictDup 4 6 8 11)
theorem t163720_ok : checkTreeNode 12 85 13 [1,5,0,8,9,10,11,2,12,4,3] [] [] t163720 = true := by
  decide +kernel
def t163719 : CertTree := (.conflictDup 1 3 3 5)
theorem t163719_ok : checkTreeNode 12 85 13 [1,5,12,8,9,10,11,2,0,4,3] [] [] t163719 = true := by
  decide +kernel
def t163718 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163718_ok : checkTreeNode 12 85 13 [1,5,0,8,9,10,11,2,0,4,3] [12] [] t163718 = true := by
  decide +kernel
def t163717 : CertTree := (.conflictDup 0 3 8 10)
theorem t163717_ok : checkTreeNode 12 85 13 [1,5,10,8,9,0,11,2,12,4,3] [] [] t163717 = true := by
  decide +kernel
def t163716 : CertTree := (.conflictDup 1 4 5 7)
theorem t163716_ok : checkTreeNode 12 85 13 [1,5,10,8,9,12,11,2,0,4,3] [] [] t163716 = true := by
  decide +kernel
def t163715 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163715_ok : checkTreeNode 12 85 13 [1,5,10,8,9,0,11,2,0,4,3] [12] [] t163715 = true := by
  decide +kernel
def t163714 : CertTree := (.conflictDup 0 3 8 10)
theorem t163714_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,0,2,12,4,3] [] [] t163714 = true := by
  decide +kernel
def t163713 : CertTree := (.conflictDup 1 4 5 7)
theorem t163713_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,12,2,0,4,3] [] [] t163713 = true := by
  decide +kernel
def t163712 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163712_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,0,2,0,4,3] [12] [] t163712 = true := by
  decide +kernel
def t163711 : CertTree := (.branch false t189845 [(5,t189846),(8,t189847)])
theorem t163711_ok : checkTreeNode 12 85 13 [1,5,9,8,11,0,10,2,0,4,3] [] [] t163711 = true := by
  dsimp only [t163711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189845_ok,t189846_ok,t189847_ok]
  decide +kernel
def t163710 : CertTree := (.conflictDup 3 5 8 11)
theorem t163710_ok : checkTreeNode 12 85 13 [1,5,9,8,11,10,0,2,12,4,3] [] [] t163710 = true := by
  decide +kernel
def t163709 : CertTree := (.conflictDup 1 3 6 8)
theorem t163709_ok : checkTreeNode 12 85 13 [1,5,9,8,11,10,12,2,0,4,3] [] [] t163709 = true := by
  decide +kernel
def t163708 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163708_ok : checkTreeNode 12 85 13 [1,5,9,8,11,10,0,2,0,4,3] [12] [] t163708 = true := by
  decide +kernel
def t163707 : CertTree := (.conflictDup 3 5 7 10)
theorem t163707_ok : checkTreeNode 12 85 13 [1,5,9,8,10,0,11,2,12,4,3] [] [] t163707 = true := by
  decide +kernel
def t163706 : CertTree := (.conflictDup 0 4 5 7)
theorem t163706_ok : checkTreeNode 12 85 13 [1,5,9,8,10,12,11,2,0,4,3] [] [] t163706 = true := by
  decide +kernel
def t163705 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163705_ok : checkTreeNode 12 85 13 [1,5,9,8,10,0,11,2,0,4,3] [12] [] t163705 = true := by
  decide +kernel
def t163704 : CertTree := (.conflictDup 4 6 7 11)
theorem t163704_ok : checkTreeNode 12 85 13 [1,5,9,8,10,11,0,2,12,4,3] [] [] t163704 = true := by
  decide +kernel
def t163703 : CertTree := (.conflictDup 1 3 6 8)
theorem t163703_ok : checkTreeNode 12 85 13 [1,5,9,8,10,11,12,2,0,4,3] [] [] t163703 = true := by
  decide +kernel
def t163702 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163702_ok : checkTreeNode 12 85 13 [1,5,9,8,10,11,0,2,0,4,3] [12] [] t163702 = true := by
  decide +kernel
def t163701 : CertTree := (.advance 1 3 t189844)
theorem t163701_ok : checkTreeNode 12 85 13 [1,5,8,0,11,9,10,2,0,4,3] [] [] t163701 = true := by
  dsimp only [t163701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189844_ok]
  decide +kernel
def t163700 : CertTree := (.conflictDup 3 5 7 11)
theorem t163700_ok : checkTreeNode 12 85 13 [1,5,8,10,11,9,0,2,12,4,3] [] [] t163700 = true := by
  decide +kernel
def t163699 : CertTree := (.conflictDup 0 3 6 8)
theorem t163699_ok : checkTreeNode 12 85 13 [1,5,8,10,11,9,12,2,0,4,3] [] [] t163699 = true := by
  decide +kernel
def t163698 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163698_ok : checkTreeNode 12 85 13 [1,5,8,10,11,9,0,2,0,4,3] [12] [] t163698 = true := by
  decide +kernel
def t163697 : CertTree := (.advance 1 3 t189843)
theorem t163697_ok : checkTreeNode 12 85 13 [1,5,8,0,9,11,10,2,0,4,3] [] [] t163697 = true := by
  dsimp only [t163697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189843_ok]
  decide +kernel
def t163696 : CertTree := (.conflictDup 3 5 8 11)
theorem t163696_ok : checkTreeNode 12 85 13 [1,5,8,10,9,11,0,2,12,4,3] [] [] t163696 = true := by
  decide +kernel
def t163695 : CertTree := (.conflictDup 0 3 6 8)
theorem t163695_ok : checkTreeNode 12 85 13 [1,5,8,10,9,11,12,2,0,4,3] [] [] t163695 = true := by
  decide +kernel
def t163694 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163694_ok : checkTreeNode 12 85 13 [1,5,8,10,9,11,0,2,0,4,3] [12] [] t163694 = true := by
  decide +kernel
def t163693 : CertTree := (.conflictDup 4 6 7 11)
theorem t163693_ok : checkTreeNode 12 85 13 [1,5,8,9,11,10,0,2,12,4,3] [] [] t163693 = true := by
  decide +kernel
def t163692 : CertTree := (.conflictDup 0 3 6 8)
theorem t163692_ok : checkTreeNode 12 85 13 [1,5,8,9,11,10,12,2,0,4,3] [] [] t163692 = true := by
  decide +kernel
def t163691 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163691_ok : checkTreeNode 12 85 13 [1,5,8,9,11,10,0,2,0,4,3] [12] [] t163691 = true := by
  decide +kernel
def t163690 : CertTree := (.conflictDup 3 5 8 11)
theorem t163690_ok : checkTreeNode 12 85 13 [1,5,8,9,10,11,0,2,12,4,3] [] [] t163690 = true := by
  decide +kernel
def t163689 : CertTree := (.conflictDup 0 3 6 8)
theorem t163689_ok : checkTreeNode 12 85 13 [1,5,8,9,10,11,12,2,0,4,3] [] [] t163689 = true := by
  decide +kernel
def t163688 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163688_ok : checkTreeNode 12 85 13 [1,5,8,9,10,11,0,2,0,4,3] [12] [] t163688 = true := by
  decide +kernel
def t163377 : CertTree := (.conflictDup 5 8 8 11)
theorem t163377_ok : checkTreeNode 12 85 13 [1,5,0,0,10,8,9,2,12,3,4] [] [] t163377 = true := by
  decide +kernel
def t163376 : CertTree := (.branch false t189650 [(2,t189651),(8,t189652)])
theorem t163376_ok : checkTreeNode 12 85 13 [1,5,0,12,10,8,9,2,0,3,4] [] [] t163376 = true := by
  dsimp only [t163376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189650_ok,t189651_ok,t189652_ok]
  decide +kernel
def t163375 : CertTree := (.conflictDup 1 3 5 7)
theorem t163375_ok : checkTreeNode 12 85 13 [1,5,12,0,10,8,9,2,0,3,4] [] [] t163375 = true := by
  decide +kernel
def t163374 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163374_ok : checkTreeNode 12 85 13 [1,5,0,0,10,8,9,2,0,3,4] [12] [] t163374 = true := by
  decide +kernel
def t163373 : CertTree := (.conflictDup 5 8 8 11)
theorem t163373_ok : checkTreeNode 12 85 13 [1,5,0,10,0,8,9,2,12,3,4] [] [] t163373 = true := by
  decide +kernel
def t163372 : CertTree := (.branch false t189647 [(2,t189648),(8,t189649)])
theorem t163372_ok : checkTreeNode 12 85 13 [1,5,0,10,12,8,9,2,0,3,4] [] [] t163372 = true := by
  dsimp only [t163372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189647_ok,t189648_ok,t189649_ok]
  decide +kernel
def t163371 : CertTree := (.conflictDup 1 3 5 7)
theorem t163371_ok : checkTreeNode 12 85 13 [1,5,12,10,0,8,9,2,0,3,4] [] [] t163371 = true := by
  decide +kernel
def t163370 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163370_ok : checkTreeNode 12 85 13 [1,5,0,10,0,8,9,2,0,3,4] [12] [] t163370 = true := by
  decide +kernel
def t163369 : CertTree := (.conflictDup 5 8 8 11)
theorem t163369_ok : checkTreeNode 12 85 13 [1,5,10,0,0,8,9,2,12,3,4] [] [] t163369 = true := by
  decide +kernel
def t163368 : CertTree := (.branch false t189644 [(3,t189645),(8,t189646)])
theorem t163368_ok : checkTreeNode 12 85 13 [1,5,10,0,12,8,9,2,0,3,4] [] [] t163368 = true := by
  dsimp only [t163368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189644_ok,t189645_ok,t189646_ok]
  decide +kernel
def t163367 : CertTree := (.branch false t189641 [(4,t189642),(8,t189643)])
theorem t163367_ok : checkTreeNode 12 85 13 [1,5,10,12,0,8,9,2,0,3,4] [] [] t163367 = true := by
  dsimp only [t163367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189641_ok,t189642_ok,t189643_ok]
  decide +kernel
def t163366 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t163366_ok : checkTreeNode 12 85 13 [1,5,10,0,0,8,9,2,0,3,4] [12] [] t163366 = true := by
  decide +kernel
def t163365 : CertTree := (.conflictDup 5 7 8 11)
theorem t163365_ok : checkTreeNode 12 85 13 [1,5,10,0,9,8,11,2,12,3,4] [] [] t163365 = true := by
  decide +kernel
def t163364 : CertTree := (.conflictDup 3 5 5 8)
theorem t163364_ok : checkTreeNode 12 85 13 [1,5,10,12,9,8,11,2,0,3,4] [] [] t163364 = true := by
  decide +kernel
def t163363 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163363_ok : checkTreeNode 12 85 13 [1,5,10,0,9,8,11,2,0,3,4] [12] [] t163363 = true := by
  decide +kernel
def t163362 : CertTree := (.conflictDup 1 3 8 10)
theorem t163362_ok : checkTreeNode 12 85 13 [1,5,10,11,9,8,0,2,12,3,4] [] [] t163362 = true := by
  decide +kernel
def t163361 : CertTree := (.conflictDup 3 5 5 7)
theorem t163361_ok : checkTreeNode 12 85 13 [1,5,10,11,9,8,12,2,0,3,4] [] [] t163361 = true := by
  decide +kernel
def t163360 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163360_ok : checkTreeNode 12 85 13 [1,5,10,11,9,8,0,2,0,3,4] [12] [] t163360 = true := by
  decide +kernel
def t163359 : CertTree := (.conflictDup 3 5 8 11)
theorem t163359_ok : checkTreeNode 12 85 13 [1,5,11,9,10,8,0,2,12,3,4] [] [] t163359 = true := by
  decide +kernel
def t163358 : CertTree := (.conflictDup 2 4 5 7)
theorem t163358_ok : checkTreeNode 12 85 13 [1,5,11,9,10,8,12,2,0,3,4] [] [] t163358 = true := by
  decide +kernel
def t163357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163357_ok : checkTreeNode 12 85 13 [1,5,11,9,10,8,0,2,0,3,4] [12] [] t163357 = true := by
  decide +kernel
def t163356 : CertTree := (.branch false t189638 [(3,t189639),(8,t189640)])
theorem t163356_ok : checkTreeNode 12 85 13 [1,5,9,0,11,8,10,2,0,3,4] [] [] t163356 = true := by
  dsimp only [t163356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189638_ok,t189639_ok,t189640_ok]
  decide +kernel
def t163355 : CertTree := (.conflictDup 5 7 8 11)
theorem t163355_ok : checkTreeNode 12 85 13 [1,5,9,0,10,8,11,2,12,3,4] [] [] t163355 = true := by
  decide +kernel
def t163354 : CertTree := (.conflictDup 2 4 5 8)
theorem t163354_ok : checkTreeNode 12 85 13 [1,5,9,12,10,8,11,2,0,3,4] [] [] t163354 = true := by
  decide +kernel
def t163353 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163353_ok : checkTreeNode 12 85 13 [1,5,9,0,10,8,11,2,0,3,4] [12] [] t163353 = true := by
  decide +kernel
def t163352 : CertTree := (.conflictDup 0 3 8 10)
theorem t163352_ok : checkTreeNode 12 85 13 [1,5,9,11,10,8,0,2,12,3,4] [] [] t163352 = true := by
  decide +kernel
def t163351 : CertTree := (.conflictDup 1 3 6 8)
theorem t163351_ok : checkTreeNode 12 85 13 [1,5,9,11,10,8,12,2,0,3,4] [] [] t163351 = true := by
  decide +kernel
def t163350 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163350_ok : checkTreeNode 12 85 13 [1,5,9,11,10,8,0,2,0,3,4] [12] [] t163350 = true := by
  decide +kernel
def t126222 : CertTree := (.branch false t163739 [(2,t163740),(4,t163741),(8,t163742)])
theorem t126222_ok : checkTreeNode 12 85 12 [1,5,0,8,0,10,9,2,0,4,3] [] [] t126222 = true := by
  dsimp only [t126222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163739_ok,t163740_ok,t163741_ok,t163742_ok]
  decide +kernel
def t126221 : CertTree := (.branch false t163735 [(2,t163736),(5,t163737),(8,t163738)])
theorem t126221_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,9,2,0,4,3] [] [] t126221 = true := by
  dsimp only [t126221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163735_ok,t163736_ok,t163737_ok,t163738_ok]
  decide +kernel
def t126220 : CertTree := (.branch false t163731 [(4,t163732),(5,t163733),(8,t163734)])
theorem t126220_ok : checkTreeNode 12 85 12 [1,5,10,8,0,0,9,2,0,4,3] [] [] t126220 = true := by
  dsimp only [t126220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163731_ok,t163732_ok,t163733_ok,t163734_ok]
  decide +kernel
def t126219 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126219_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,10,2,11,4,3] [] [] t126219 = true := by
  decide +kernel
def t126218 : CertTree := (.conflictDup 3 5 5 7)
theorem t126218_ok : checkTreeNode 12 85 12 [1,5,0,8,11,9,10,2,0,4,3] [] [] t126218 = true := by
  decide +kernel
def t126217 : CertTree := (.conflictDup 2 4 5 7)
theorem t126217_ok : checkTreeNode 12 85 12 [1,5,11,8,0,9,10,2,0,4,3] [] [] t126217 = true := by
  decide +kernel
def t126216 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126216_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,10,2,0,4,3] [11] [] t126216 = true := by
  decide +kernel
def t126215 : CertTree := (.conflictDup 3 5 8 11)
theorem t126215_ok : checkTreeNode 12 85 12 [1,5,0,8,10,9,0,2,11,4,3] [] [] t126215 = true := by
  decide +kernel
def t126214 : CertTree := (.branch false t163728 [(2,t163729),(8,t163730)])
theorem t126214_ok : checkTreeNode 12 85 12 [1,5,0,8,10,9,11,2,0,4,3] [] [] t126214 = true := by
  dsimp only [t126214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163728_ok,t163729_ok,t163730_ok]
  decide +kernel
def t126213 : CertTree := (.conflictDup 2 4 4 6)
theorem t126213_ok : checkTreeNode 12 85 12 [1,5,11,8,10,9,0,2,0,4,3] [] [] t126213 = true := by
  decide +kernel
def t126212 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126212_ok : checkTreeNode 12 85 12 [1,5,0,8,10,9,0,2,0,4,3] [11] [] t126212 = true := by
  decide +kernel
def t126211 : CertTree := (.conflictDup 2 4 8 11)
theorem t126211_ok : checkTreeNode 12 85 12 [1,5,10,8,0,9,0,2,11,4,3] [] [] t126211 = true := by
  decide +kernel
def t126210 : CertTree := (.branch false t163725 [(4,t163726),(8,t163727)])
theorem t126210_ok : checkTreeNode 12 85 12 [1,5,10,8,0,9,11,2,0,4,3] [] [] t126210 = true := by
  dsimp only [t126210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163725_ok,t163726_ok,t163727_ok]
  decide +kernel
def t126209 : CertTree := (.branch false t163722 [(6,t163723),(8,t163724)])
theorem t126209_ok : checkTreeNode 12 85 12 [1,5,10,8,11,9,0,2,0,4,3] [] [] t126209 = true := by
  dsimp only [t126209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163722_ok,t163723_ok,t163724_ok]
  decide +kernel
def t126208 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126208_ok : checkTreeNode 12 85 12 [1,5,10,8,0,9,0,2,0,4,3] [11] [] t126208 = true := by
  decide +kernel
def t126207 : CertTree := (.conflictDup 3 5 7 10)
theorem t126207_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,10,2,11,4,3] [] [] t126207 = true := by
  decide +kernel
def t126206 : CertTree := (.advance 6 8 t163721)
theorem t126206_ok : checkTreeNode 12 85 12 [1,5,0,8,9,11,10,2,0,4,3] [] [] t126206 = true := by
  dsimp only [t126206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163721_ok]
  decide +kernel
def t126205 : CertTree := (.conflictDup 0 3 3 5)
theorem t126205_ok : checkTreeNode 12 85 12 [1,5,11,8,9,0,10,2,0,4,3] [] [] t126205 = true := by
  decide +kernel
def t126204 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126204_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,10,2,0,4,3] [11] [] t126204 = true := by
  decide +kernel
def t126203 : CertTree := (.conflictDup 3 5 7 10)
theorem t126203_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,0,2,11,4,3] [] [] t126203 = true := by
  decide +kernel
def t126202 : CertTree := (.branch false t163718 [(2,t163719),(8,t163720)])
theorem t126202_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,11,2,0,4,3] [] [] t126202 = true := by
  dsimp only [t126202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163718_ok,t163719_ok,t163720_ok]
  decide +kernel
def t126201 : CertTree := (.conflictDup 2 4 4 6)
theorem t126201_ok : checkTreeNode 12 85 12 [1,5,11,8,9,10,0,2,0,4,3] [] [] t126201 = true := by
  decide +kernel
def t126200 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126200_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,0,2,0,4,3] [11] [] t126200 = true := by
  decide +kernel
def t126199 : CertTree := (.conflictDup 2 4 8 11)
theorem t126199_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,0,2,11,4,3] [] [] t126199 = true := by
  decide +kernel
def t126198 : CertTree := (.branch false t163715 [(5,t163716),(8,t163717)])
theorem t126198_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,11,2,0,4,3] [] [] t126198 = true := by
  dsimp only [t126198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163715_ok,t163716_ok,t163717_ok]
  decide +kernel
def t126197 : CertTree := (.branch false t163712 [(6,t163713),(8,t163714)])
theorem t126197_ok : checkTreeNode 12 85 12 [1,5,10,8,9,11,0,2,0,4,3] [] [] t126197 = true := by
  dsimp only [t126197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163712_ok,t163713_ok,t163714_ok]
  decide +kernel
def t126196 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t126196_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,0,2,0,4,3] [11] [] t126196 = true := by
  decide +kernel
def t126195 : CertTree := (.conflictDup 0 3 8 10)
theorem t126195_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,10,2,11,4,3] [] [] t126195 = true := by
  decide +kernel
def t126194 : CertTree := (.conflictDup 0 4 5 8)
theorem t126194_ok : checkTreeNode 12 85 12 [1,5,9,8,0,11,10,2,0,4,3] [] [] t126194 = true := by
  decide +kernel
def t126193 : CertTree := (.advance 6 8 t163711)
theorem t126193_ok : checkTreeNode 12 85 12 [1,5,9,8,11,0,10,2,0,4,3] [] [] t126193 = true := by
  dsimp only [t126193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163711_ok]
  decide +kernel
def t126192 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t126192_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,10,2,0,4,3] [11] [] t126192 = true := by
  decide +kernel
def t126191 : CertTree := (.conflictDup 0 3 8 10)
theorem t126191_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,0,2,11,4,3] [] [] t126191 = true := by
  decide +kernel
def t126190 : CertTree := (.conflictDup 0 4 5 8)
theorem t126190_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,11,2,0,4,3] [] [] t126190 = true := by
  decide +kernel
def t126189 : CertTree := (.branch false t163708 [(6,t163709),(8,t163710)])
theorem t126189_ok : checkTreeNode 12 85 12 [1,5,9,8,11,10,0,2,0,4,3] [] [] t126189 = true := by
  dsimp only [t126189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163708_ok,t163709_ok,t163710_ok]
  decide +kernel
def t126188 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126188_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,0,2,0,4,3] [11] [] t126188 = true := by
  decide +kernel
def t126187 : CertTree := (.conflictDup 3 5 8 11)
theorem t126187_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,0,2,11,4,3] [] [] t126187 = true := by
  decide +kernel
def t126186 : CertTree := (.branch false t163705 [(5,t163706),(8,t163707)])
theorem t126186_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,11,2,0,4,3] [] [] t126186 = true := by
  dsimp only [t126186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163705_ok,t163706_ok,t163707_ok]
  decide +kernel
def t126185 : CertTree := (.branch false t163702 [(6,t163703),(8,t163704)])
theorem t126185_ok : checkTreeNode 12 85 12 [1,5,9,8,10,11,0,2,0,4,3] [] [] t126185 = true := by
  dsimp only [t126185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163702_ok,t163703_ok,t163704_ok]
  decide +kernel
def t126184 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t126184_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,0,2,0,4,3] [11] [] t126184 = true := by
  decide +kernel
def t126183 : CertTree := (.conflictDup 1 3 7 9)
theorem t126183_ok : checkTreeNode 12 85 12 [1,5,8,0,0,9,10,2,11,4,3] [] [] t126183 = true := by
  decide +kernel
def t126182 : CertTree := (.advance 6 8 t163701)
theorem t126182_ok : checkTreeNode 12 85 12 [1,5,8,0,11,9,10,2,0,4,3] [] [] t126182 = true := by
  dsimp only [t126182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163701_ok]
  decide +kernel
def t126181 : CertTree := (.conflictDup 2 4 5 7)
theorem t126181_ok : checkTreeNode 12 85 12 [1,5,8,11,0,9,10,2,0,4,3] [] [] t126181 = true := by
  decide +kernel
def t126180 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t126180_ok : checkTreeNode 12 85 12 [1,5,8,0,0,9,10,2,0,4,3] [11] [] t126180 = true := by
  decide +kernel
def t126179 : CertTree := (.conflictDup 1 3 7 9)
theorem t126179_ok : checkTreeNode 12 85 12 [1,5,8,0,10,9,0,2,11,4,3] [] [] t126179 = true := by
  decide +kernel
def t126178 : CertTree := (.conflictDup 1 3 6 8)
theorem t126178_ok : checkTreeNode 12 85 12 [1,5,8,0,10,9,11,2,0,4,3] [] [] t126178 = true := by
  decide +kernel
def t126177 : CertTree := (.conflictDup 2 4 4 6)
theorem t126177_ok : checkTreeNode 12 85 12 [1,5,8,11,10,9,0,2,0,4,3] [] [] t126177 = true := by
  decide +kernel
def t126176 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126176_ok : checkTreeNode 12 85 12 [1,5,8,0,10,9,0,2,0,4,3] [11] [] t126176 = true := by
  decide +kernel
def t126175 : CertTree := (.conflictDup 2 4 8 11)
theorem t126175_ok : checkTreeNode 12 85 12 [1,5,8,10,0,9,0,2,11,4,3] [] [] t126175 = true := by
  decide +kernel
def t126174 : CertTree := (.conflictDup 1 3 6 8)
theorem t126174_ok : checkTreeNode 12 85 12 [1,5,8,10,0,9,11,2,0,4,3] [] [] t126174 = true := by
  decide +kernel
def t126173 : CertTree := (.branch false t163698 [(6,t163699),(8,t163700)])
theorem t126173_ok : checkTreeNode 12 85 12 [1,5,8,10,11,9,0,2,0,4,3] [] [] t126173 = true := by
  dsimp only [t126173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163698_ok,t163699_ok,t163700_ok]
  decide +kernel
def t126172 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126172_ok : checkTreeNode 12 85 12 [1,5,8,10,0,9,0,2,0,4,3] [11] [] t126172 = true := by
  decide +kernel
def t126171 : CertTree := (.conflictDup 1 3 7 9)
theorem t126171_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,10,2,11,4,3] [] [] t126171 = true := by
  decide +kernel
def t126170 : CertTree := (.advance 6 8 t163697)
theorem t126170_ok : checkTreeNode 12 85 12 [1,5,8,0,9,11,10,2,0,4,3] [] [] t126170 = true := by
  dsimp only [t126170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163697_ok]
  decide +kernel
def t126169 : CertTree := (.dual 10003 [(1429,p 0x2e5a50252722318a),(4285,p 0x318c)] [])
theorem t126169_ok : checkTreeNode 12 85 12 [1,5,8,11,9,0,10,2,0,4,3] [] [] t126169 = true := by
  decide +kernel
def t126168 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t126168_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,10,2,0,4,3] [11] [] t126168 = true := by
  decide +kernel
def t126167 : CertTree := (.conflictDup 1 3 7 9)
theorem t126167_ok : checkTreeNode 12 85 12 [1,5,8,0,9,10,0,2,11,4,3] [] [] t126167 = true := by
  decide +kernel
def t126166 : CertTree := (.conflictDup 1 3 6 8)
theorem t126166_ok : checkTreeNode 12 85 12 [1,5,8,0,9,10,11,2,0,4,3] [] [] t126166 = true := by
  decide +kernel
def t126165 : CertTree := (.conflictDup 2 4 4 6)
theorem t126165_ok : checkTreeNode 12 85 12 [1,5,8,11,9,10,0,2,0,4,3] [] [] t126165 = true := by
  decide +kernel
def t126164 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126164_ok : checkTreeNode 12 85 12 [1,5,8,0,9,10,0,2,0,4,3] [11] [] t126164 = true := by
  decide +kernel
def t126163 : CertTree := (.conflictDup 2 4 8 11)
theorem t126163_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,0,2,11,4,3] [] [] t126163 = true := by
  decide +kernel
def t126162 : CertTree := (.conflictDup 1 3 6 8)
theorem t126162_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,11,2,0,4,3] [] [] t126162 = true := by
  decide +kernel
def t126161 : CertTree := (.branch false t163694 [(6,t163695),(8,t163696)])
theorem t126161_ok : checkTreeNode 12 85 12 [1,5,8,10,9,11,0,2,0,4,3] [] [] t126161 = true := by
  dsimp only [t126161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163694_ok,t163695_ok,t163696_ok]
  decide +kernel
def t126160 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t126160_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,0,2,0,4,3] [11] [] t126160 = true := by
  decide +kernel
def t126159 : CertTree := (.conflictDup 2 4 7 10)
theorem t126159_ok : checkTreeNode 12 85 12 [1,5,8,9,0,10,0,2,11,4,3] [] [] t126159 = true := by
  decide +kernel
def t126158 : CertTree := (.conflictDup 1 3 6 8)
theorem t126158_ok : checkTreeNode 12 85 12 [1,5,8,9,0,10,11,2,0,4,3] [] [] t126158 = true := by
  decide +kernel
def t126157 : CertTree := (.branch false t163691 [(6,t163692),(8,t163693)])
theorem t126157_ok : checkTreeNode 12 85 12 [1,5,8,9,11,10,0,2,0,4,3] [] [] t126157 = true := by
  dsimp only [t126157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163691_ok,t163692_ok,t163693_ok]
  decide +kernel
def t126156 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126156_ok : checkTreeNode 12 85 12 [1,5,8,9,0,10,0,2,0,4,3] [11] [] t126156 = true := by
  decide +kernel
def t126155 : CertTree := (.conflictDup 2 4 7 10)
theorem t126155_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,0,2,11,4,3] [] [] t126155 = true := by
  decide +kernel
def t126154 : CertTree := (.conflictDup 1 3 6 8)
theorem t126154_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,11,2,0,4,3] [] [] t126154 = true := by
  decide +kernel
def t126153 : CertTree := (.branch false t163688 [(6,t163689),(8,t163690)])
theorem t126153_ok : checkTreeNode 12 85 12 [1,5,8,9,10,11,0,2,0,4,3] [] [] t126153 = true := by
  dsimp only [t126153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163688_ok,t163689_ok,t163690_ok]
  decide +kernel
def t126152 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t126152_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,0,2,0,4,3] [11] [] t126152 = true := by
  decide +kernel
def t125592 : CertTree := (.branch false t163374 [(2,t163375),(3,t163376),(8,t163377)])
theorem t125592_ok : checkTreeNode 12 85 12 [1,5,0,0,10,8,9,2,0,3,4] [] [] t125592 = true := by
  dsimp only [t125592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163374_ok,t163375_ok,t163376_ok,t163377_ok]
  decide +kernel
def t125591 : CertTree := (.branch false t163370 [(2,t163371),(4,t163372),(8,t163373)])
theorem t125591_ok : checkTreeNode 12 85 12 [1,5,0,10,0,8,9,2,0,3,4] [] [] t125591 = true := by
  dsimp only [t125591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163370_ok,t163371_ok,t163372_ok,t163373_ok]
  decide +kernel
def t125590 : CertTree := (.branch false t163366 [(3,t163367),(4,t163368),(8,t163369)])
theorem t125590_ok : checkTreeNode 12 85 12 [1,5,10,0,0,8,9,2,0,3,4] [] [] t125590 = true := by
  dsimp only [t125590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163366_ok,t163367_ok,t163368_ok,t163369_ok]
  decide +kernel
def t125589 : CertTree := (.conflictDup 5 7 8 11)
theorem t125589_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,10,2,11,3,4] [] [] t125589 = true := by
  decide +kernel
def t125588 : CertTree := (.conflictDup 3 5 5 8)
theorem t125588_ok : checkTreeNode 12 85 12 [1,5,0,11,9,8,10,2,0,3,4] [] [] t125588 = true := by
  decide +kernel
def t125587 : CertTree := (.conflictDup 0 3 4 6)
theorem t125587_ok : checkTreeNode 12 85 12 [1,5,11,0,9,8,10,2,0,3,4] [] [] t125587 = true := by
  decide +kernel
def t125586 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t125586_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,10,2,0,3,4] [11] [] t125586 = true := by
  decide +kernel
def t125585 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t125585_ok : checkTreeNode 12 85 12 [1,5,0,10,9,8,0,2,11,3,4] [] [] t125585 = true := by
  decide +kernel
def t125584 : CertTree := (.conflictDup 3 5 5 7)
theorem t125584_ok : checkTreeNode 12 85 12 [1,5,0,10,9,8,11,2,0,3,4] [] [] t125584 = true := by
  decide +kernel
def t125583 : CertTree := (.conflictDup 0 3 4 6)
theorem t125583_ok : checkTreeNode 12 85 12 [1,5,11,10,9,8,0,2,0,3,4] [] [] t125583 = true := by
  decide +kernel
def t125582 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125582_ok : checkTreeNode 12 85 12 [1,5,0,10,9,8,0,2,0,3,4] [11] [] t125582 = true := by
  decide +kernel
def t125581 : CertTree := (.conflictDup 0 3 7 10)
theorem t125581_ok : checkTreeNode 12 85 12 [1,5,10,0,9,8,0,2,11,3,4] [] [] t125581 = true := by
  decide +kernel
def t125580 : CertTree := (.branch false t163363 [(3,t163364),(8,t163365)])
theorem t125580_ok : checkTreeNode 12 85 12 [1,5,10,0,9,8,11,2,0,3,4] [] [] t125580 = true := by
  dsimp only [t125580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163363_ok,t163364_ok,t163365_ok]
  decide +kernel
def t125579 : CertTree := (.branch false t163360 [(6,t163361),(8,t163362)])
theorem t125579_ok : checkTreeNode 12 85 12 [1,5,10,11,9,8,0,2,0,3,4] [] [] t125579 = true := by
  dsimp only [t125579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163360_ok,t163361_ok,t163362_ok]
  decide +kernel
def t125578 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125578_ok : checkTreeNode 12 85 12 [1,5,10,0,9,8,0,2,0,3,4] [11] [] t125578 = true := by
  decide +kernel
def t125577 : CertTree := (.conflictDup 5 7 8 11)
theorem t125577_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,10,2,11,3,4] [] [] t125577 = true := by
  decide +kernel
def t125576 : CertTree := (.conflictDup 3 5 5 8)
theorem t125576_ok : checkTreeNode 12 85 12 [1,5,0,9,11,8,10,2,0,3,4] [] [] t125576 = true := by
  decide +kernel
def t125575 : CertTree := (.conflictDup 2 4 5 8)
theorem t125575_ok : checkTreeNode 12 85 12 [1,5,11,9,0,8,10,2,0,3,4] [] [] t125575 = true := by
  decide +kernel
def t125574 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125574_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,10,2,0,3,4] [11] [] t125574 = true := by
  decide +kernel
def t125573 : CertTree := (.conflictDup 4 6 8 11)
theorem t125573_ok : checkTreeNode 12 85 12 [1,5,0,9,10,8,0,2,11,3,4] [] [] t125573 = true := by
  decide +kernel
def t125572 : CertTree := (.conflictDup 3 5 5 7)
theorem t125572_ok : checkTreeNode 12 85 12 [1,5,0,9,10,8,11,2,0,3,4] [] [] t125572 = true := by
  decide +kernel
def t125571 : CertTree := (.branch false t163357 [(6,t163358),(8,t163359)])
theorem t125571_ok : checkTreeNode 12 85 12 [1,5,11,9,10,8,0,2,0,3,4] [] [] t125571 = true := by
  dsimp only [t125571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163357_ok,t163358_ok,t163359_ok]
  decide +kernel
def t125570 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125570_ok : checkTreeNode 12 85 12 [1,5,0,9,10,8,0,2,0,3,4] [11] [] t125570 = true := by
  decide +kernel
def t125569 : CertTree := (.conflictDup 0 3 7 10)
theorem t125569_ok : checkTreeNode 12 85 12 [1,5,10,9,0,8,0,2,11,3,4] [] [] t125569 = true := by
  decide +kernel
def t125568 : CertTree := (.conflictDup 2 4 5 7)
theorem t125568_ok : checkTreeNode 12 85 12 [1,5,10,9,0,8,11,2,0,3,4] [] [] t125568 = true := by
  decide +kernel
def t125567 : CertTree := (.conflictDup 2 4 4 6)
theorem t125567_ok : checkTreeNode 12 85 12 [1,5,10,9,11,8,0,2,0,3,4] [] [] t125567 = true := by
  decide +kernel
def t125566 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125566_ok : checkTreeNode 12 85 12 [1,5,10,9,0,8,0,2,0,3,4] [11] [] t125566 = true := by
  decide +kernel
def t125565 : CertTree := (.conflictDup 5 7 8 11)
theorem t125565_ok : checkTreeNode 12 85 12 [1,5,9,0,0,8,10,2,11,3,4] [] [] t125565 = true := by
  decide +kernel
def t125564 : CertTree := (.advance 6 8 t163356)
theorem t125564_ok : checkTreeNode 12 85 12 [1,5,9,0,11,8,10,2,0,3,4] [] [] t125564 = true := by
  dsimp only [t125564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163356_ok]
  decide +kernel
def t125563 : CertTree := (.conflictDup 2 4 5 8)
theorem t125563_ok : checkTreeNode 12 85 12 [1,5,9,11,0,8,10,2,0,3,4] [] [] t125563 = true := by
  decide +kernel
def t125562 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t125562_ok : checkTreeNode 12 85 12 [1,5,9,0,0,8,10,2,0,3,4] [11] [] t125562 = true := by
  decide +kernel
def t125561 : CertTree := (.conflictDup 4 6 8 11)
theorem t125561_ok : checkTreeNode 12 85 12 [1,5,9,0,10,8,0,2,11,3,4] [] [] t125561 = true := by
  decide +kernel
def t125560 : CertTree := (.branch false t163353 [(3,t163354),(8,t163355)])
theorem t125560_ok : checkTreeNode 12 85 12 [1,5,9,0,10,8,11,2,0,3,4] [] [] t125560 = true := by
  dsimp only [t125560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163353_ok,t163354_ok,t163355_ok]
  decide +kernel
def t125559 : CertTree := (.branch false t163350 [(6,t163351),(8,t163352)])
theorem t125559_ok : checkTreeNode 12 85 12 [1,5,9,11,10,8,0,2,0,3,4] [] [] t125559 = true := by
  dsimp only [t125559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163350_ok,t163351_ok,t163352_ok]
  decide +kernel
def t125558 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125558_ok : checkTreeNode 12 85 12 [1,5,9,0,10,8,0,2,0,3,4] [11] [] t125558 = true := by
  decide +kernel
def t125557 : CertTree := (.conflictDup 1 3 8 10)
theorem t125557_ok : checkTreeNode 12 85 12 [1,5,9,10,0,8,0,2,11,3,4] [] [] t125557 = true := by
  decide +kernel
def t125556 : CertTree := (.conflictDup 2 4 5 7)
theorem t125556_ok : checkTreeNode 12 85 12 [1,5,9,10,0,8,11,2,0,3,4] [] [] t125556 = true := by
  decide +kernel
def t125555 : CertTree := (.conflictDup 2 4 4 6)
theorem t125555_ok : checkTreeNode 12 85 12 [1,5,9,10,11,8,0,2,0,3,4] [] [] t125555 = true := by
  decide +kernel
def t125554 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125554_ok : checkTreeNode 12 85 12 [1,5,9,10,0,8,0,2,0,3,4] [11] [] t125554 = true := by
  decide +kernel
def t89178 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t89178_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,9,2,10,4,3] [] [] t89178 = true := by
  decide +kernel
def t89177 : CertTree := (.advance 6 8 t126222)
theorem t89177_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,9,2,0,4,3] [] [] t89177 = true := by
  dsimp only [t89177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126222_ok]
  decide +kernel
def t89176 : CertTree := (.advance 6 8 t126221)
theorem t89176_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,9,2,0,4,3] [] [] t89176 = true := by
  dsimp only [t89176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126221_ok]
  decide +kernel
def t89175 : CertTree := (.advance 6 8 t126220)
theorem t89175_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,9,2,0,4,3] [] [] t89175 = true := by
  dsimp only [t89175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126220_ok]
  decide +kernel
def t89174 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t89174_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,9,2,0,4,3] [10] [] t89174 = true := by
  decide +kernel
def t89173 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89173_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,0,2,10,4,3] [] [] t89173 = true := by
  decide +kernel
def t89172 : CertTree := (.branch false t126216 [(2,t126217),(4,t126218),(8,t126219)])
theorem t89172_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,10,2,0,4,3] [] [] t89172 = true := by
  dsimp only [t89172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126216_ok,t126217_ok,t126218_ok,t126219_ok]
  decide +kernel
def t89171 : CertTree := (.branch false t126212 [(2,t126213),(6,t126214),(8,t126215)])
theorem t89171_ok : checkTreeNode 12 85 11 [1,5,0,8,10,9,0,2,0,4,3] [] [] t89171 = true := by
  dsimp only [t89171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126212_ok,t126213_ok,t126214_ok,t126215_ok]
  decide +kernel
def t89170 : CertTree := (.branch false t126208 [(4,t126209),(6,t126210),(8,t126211)])
theorem t89170_ok : checkTreeNode 12 85 11 [1,5,10,8,0,9,0,2,0,4,3] [] [] t89170 = true := by
  dsimp only [t89170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126208_ok,t126209_ok,t126210_ok,t126211_ok]
  decide +kernel
def t89169 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89169_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,0,2,0,4,3] [10] [] t89169 = true := by
  decide +kernel
def t89168 : CertTree := (.conflictDup 3 5 8 11)
theorem t89168_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,0,2,10,4,3] [] [] t89168 = true := by
  decide +kernel
def t89167 : CertTree := (.branch false t126204 [(2,t126205),(5,t126206),(8,t126207)])
theorem t89167_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,10,2,0,4,3] [] [] t89167 = true := by
  dsimp only [t89167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126204_ok,t126205_ok,t126206_ok,t126207_ok]
  decide +kernel
def t89166 : CertTree := (.branch false t126200 [(2,t126201),(6,t126202),(8,t126203)])
theorem t89166_ok : checkTreeNode 12 85 11 [1,5,0,8,9,10,0,2,0,4,3] [] [] t89166 = true := by
  dsimp only [t89166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126200_ok,t126201_ok,t126202_ok,t126203_ok]
  decide +kernel
def t89165 : CertTree := (.branch false t126196 [(5,t126197),(6,t126198),(8,t126199)])
theorem t89165_ok : checkTreeNode 12 85 11 [1,5,10,8,9,0,0,2,0,4,3] [] [] t89165 = true := by
  dsimp only [t89165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126196_ok,t126197_ok,t126198_ok,t126199_ok]
  decide +kernel
def t89164 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t89164_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,0,2,0,4,3] [10] [] t89164 = true := by
  decide +kernel
def t89163 : CertTree := (.conflictDup 2 4 8 11)
theorem t89163_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,0,2,10,4,3] [] [] t89163 = true := by
  decide +kernel
def t89162 : CertTree := (.branch false t126192 [(4,t126193),(5,t126194),(8,t126195)])
theorem t89162_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,10,2,0,4,3] [] [] t89162 = true := by
  dsimp only [t89162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126192_ok,t126193_ok,t126194_ok,t126195_ok]
  decide +kernel
def t89161 : CertTree := (.branch false t126188 [(4,t126189),(6,t126190),(8,t126191)])
theorem t89161_ok : checkTreeNode 12 85 11 [1,5,9,8,0,10,0,2,0,4,3] [] [] t89161 = true := by
  dsimp only [t89161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126188_ok,t126189_ok,t126190_ok,t126191_ok]
  decide +kernel
def t89160 : CertTree := (.branch false t126184 [(5,t126185),(6,t126186),(8,t126187)])
theorem t89160_ok : checkTreeNode 12 85 11 [1,5,9,8,10,0,0,2,0,4,3] [] [] t89160 = true := by
  dsimp only [t89160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126184_ok,t126185_ok,t126186_ok,t126187_ok]
  decide +kernel
def t89159 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t89159_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,0,2,0,4,3] [10] [] t89159 = true := by
  decide +kernel
def t89158 : CertTree := (.conflictDup 0 3 8 10)
theorem t89158_ok : checkTreeNode 12 85 11 [1,5,8,0,0,9,0,2,10,4,3] [] [] t89158 = true := by
  decide +kernel
def t89157 : CertTree := (.branch false t126180 [(3,t126181),(4,t126182),(8,t126183)])
theorem t89157_ok : checkTreeNode 12 85 11 [1,5,8,0,0,9,10,2,0,4,3] [] [] t89157 = true := by
  dsimp only [t89157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126180_ok,t126181_ok,t126182_ok,t126183_ok]
  decide +kernel
def t89156 : CertTree := (.branch false t126176 [(3,t126177),(6,t126178),(8,t126179)])
theorem t89156_ok : checkTreeNode 12 85 11 [1,5,8,0,10,9,0,2,0,4,3] [] [] t89156 = true := by
  dsimp only [t89156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126176_ok,t126177_ok,t126178_ok,t126179_ok]
  decide +kernel
def t89155 : CertTree := (.branch false t126172 [(4,t126173),(6,t126174),(8,t126175)])
theorem t89155_ok : checkTreeNode 12 85 11 [1,5,8,10,0,9,0,2,0,4,3] [] [] t89155 = true := by
  dsimp only [t89155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126172_ok,t126173_ok,t126174_ok,t126175_ok]
  decide +kernel
def t89154 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t89154_ok : checkTreeNode 12 85 11 [1,5,8,0,0,9,0,2,0,4,3] [10] [] t89154 = true := by
  decide +kernel
def t89153 : CertTree := (.conflictDup 0 3 8 10)
theorem t89153_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,0,2,10,4,3] [] [] t89153 = true := by
  decide +kernel
def t89152 : CertTree := (.branch false t126168 [(3,t126169),(5,t126170),(8,t126171)])
theorem t89152_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,10,2,0,4,3] [] [] t89152 = true := by
  dsimp only [t89152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126168_ok,t126169_ok,t126170_ok,t126171_ok]
  decide +kernel
def t89151 : CertTree := (.branch false t126164 [(3,t126165),(6,t126166),(8,t126167)])
theorem t89151_ok : checkTreeNode 12 85 11 [1,5,8,0,9,10,0,2,0,4,3] [] [] t89151 = true := by
  dsimp only [t89151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126164_ok,t126165_ok,t126166_ok,t126167_ok]
  decide +kernel
def t89150 : CertTree := (.branch false t126160 [(5,t126161),(6,t126162),(8,t126163)])
theorem t89150_ok : checkTreeNode 12 85 11 [1,5,8,10,9,0,0,2,0,4,3] [] [] t89150 = true := by
  dsimp only [t89150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126160_ok,t126161_ok,t126162_ok,t126163_ok]
  decide +kernel
def t89149 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t89149_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,0,2,0,4,3] [10] [] t89149 = true := by
  decide +kernel
def t89148 : CertTree := (.conflictDup 2 4 8 11)
theorem t89148_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,0,2,10,4,3] [] [] t89148 = true := by
  decide +kernel
def t89147 : CertTree := (.dual 8 [(1,p 0x172d281493913452902946),(4,p 0x1a294a)] [])
theorem t89147_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,10,2,0,4,3] [] [] t89147 = true := by
  decide +kernel
def t89146 : CertTree := (.branch false t126156 [(4,t126157),(6,t126158),(8,t126159)])
theorem t89146_ok : checkTreeNode 12 85 11 [1,5,8,9,0,10,0,2,0,4,3] [] [] t89146 = true := by
  dsimp only [t89146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126156_ok,t126157_ok,t126158_ok,t126159_ok]
  decide +kernel
def t89145 : CertTree := (.branch false t126152 [(5,t126153),(6,t126154),(8,t126155)])
theorem t89145_ok : checkTreeNode 12 85 11 [1,5,8,9,10,0,0,2,0,4,3] [] [] t89145 = true := by
  dsimp only [t89145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126152_ok,t126153_ok,t126154_ok,t126155_ok]
  decide +kernel
def t89144 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t89144_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,0,2,0,4,3] [10] [] t89144 = true := by
  decide +kernel
def t88660 : CertTree := (.conflictDup 5 7 8 11)
theorem t88660_ok : checkTreeNode 12 85 11 [1,5,0,0,0,8,9,2,10,3,4] [] [] t88660 = true := by
  decide +kernel
def t88659 : CertTree := (.advance 6 8 t125592)
theorem t88659_ok : checkTreeNode 12 85 11 [1,5,0,0,10,8,9,2,0,3,4] [] [] t88659 = true := by
  dsimp only [t88659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125592_ok]
  decide +kernel
def t88658 : CertTree := (.advance 6 8 t125591)
theorem t88658_ok : checkTreeNode 12 85 11 [1,5,0,10,0,8,9,2,0,3,4] [] [] t88658 = true := by
  dsimp only [t88658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125591_ok]
  decide +kernel
def t88657 : CertTree := (.advance 6 8 t125590)
theorem t88657_ok : checkTreeNode 12 85 11 [1,5,10,0,0,8,9,2,0,3,4] [] [] t88657 = true := by
  dsimp only [t88657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125590_ok]
  decide +kernel
def t88656 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t88656_ok : checkTreeNode 12 85 11 [1,5,0,0,0,8,9,2,0,3,4] [10] [] t88656 = true := by
  decide +kernel
def t88655 : CertTree := (.conflictDup 4 6 8 11)
theorem t88655_ok : checkTreeNode 12 85 11 [1,5,0,0,9,8,0,2,10,3,4] [] [] t88655 = true := by
  decide +kernel
def t88654 : CertTree := (.branch false t125586 [(2,t125587),(3,t125588),(8,t125589)])
theorem t88654_ok : checkTreeNode 12 85 11 [1,5,0,0,9,8,10,2,0,3,4] [] [] t88654 = true := by
  dsimp only [t88654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125586_ok,t125587_ok,t125588_ok,t125589_ok]
  decide +kernel
def t88653 : CertTree := (.branch false t125582 [(2,t125583),(6,t125584),(8,t125585)])
theorem t88653_ok : checkTreeNode 12 85 11 [1,5,0,10,9,8,0,2,0,3,4] [] [] t88653 = true := by
  dsimp only [t88653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125582_ok,t125583_ok,t125584_ok,t125585_ok]
  decide +kernel
def t88652 : CertTree := (.branch false t125578 [(3,t125579),(6,t125580),(8,t125581)])
theorem t88652_ok : checkTreeNode 12 85 11 [1,5,10,0,9,8,0,2,0,3,4] [] [] t88652 = true := by
  dsimp only [t88652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125578_ok,t125579_ok,t125580_ok,t125581_ok]
  decide +kernel
def t88651 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88651_ok : checkTreeNode 12 85 11 [1,5,0,0,9,8,0,2,0,3,4] [10] [] t88651 = true := by
  decide +kernel
def t88650 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t88650_ok : checkTreeNode 12 85 11 [1,5,0,9,0,8,0,2,10,3,4] [] [] t88650 = true := by
  decide +kernel
def t88649 : CertTree := (.branch false t125574 [(2,t125575),(4,t125576),(8,t125577)])
theorem t88649_ok : checkTreeNode 12 85 11 [1,5,0,9,0,8,10,2,0,3,4] [] [] t88649 = true := by
  dsimp only [t88649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125574_ok,t125575_ok,t125576_ok,t125577_ok]
  decide +kernel
def t88648 : CertTree := (.branch false t125570 [(2,t125571),(6,t125572),(8,t125573)])
theorem t88648_ok : checkTreeNode 12 85 11 [1,5,0,9,10,8,0,2,0,3,4] [] [] t88648 = true := by
  dsimp only [t88648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125570_ok,t125571_ok,t125572_ok,t125573_ok]
  decide +kernel
def t88647 : CertTree := (.branch false t125566 [(4,t125567),(6,t125568),(8,t125569)])
theorem t88647_ok : checkTreeNode 12 85 11 [1,5,10,9,0,8,0,2,0,3,4] [] [] t88647 = true := by
  dsimp only [t88647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125566_ok,t125567_ok,t125568_ok,t125569_ok]
  decide +kernel
def t88646 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88646_ok : checkTreeNode 12 85 11 [1,5,0,9,0,8,0,2,0,3,4] [10] [] t88646 = true := by
  decide +kernel
def t88645 : CertTree := (.conflictDup 0 3 7 10)
theorem t88645_ok : checkTreeNode 12 85 11 [1,5,9,0,0,8,0,2,10,3,4] [] [] t88645 = true := by
  decide +kernel
def t88644 : CertTree := (.branch false t125562 [(3,t125563),(4,t125564),(8,t125565)])
theorem t88644_ok : checkTreeNode 12 85 11 [1,5,9,0,0,8,10,2,0,3,4] [] [] t88644 = true := by
  dsimp only [t88644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125562_ok,t125563_ok,t125564_ok,t125565_ok]
  decide +kernel
def t88643 : CertTree := (.branch false t125558 [(3,t125559),(6,t125560),(8,t125561)])
theorem t88643_ok : checkTreeNode 12 85 11 [1,5,9,0,10,8,0,2,0,3,4] [] [] t88643 = true := by
  dsimp only [t88643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125558_ok,t125559_ok,t125560_ok,t125561_ok]
  decide +kernel
def t88642 : CertTree := (.branch false t125554 [(4,t125555),(6,t125556),(8,t125557)])
theorem t88642_ok : checkTreeNode 12 85 11 [1,5,9,10,0,8,0,2,0,3,4] [] [] t88642 = true := by
  dsimp only [t88642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125554_ok,t125555_ok,t125556_ok,t125557_ok]
  decide +kernel
def t88641 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88641_ok : checkTreeNode 12 85 11 [1,5,9,0,0,8,0,2,0,3,4] [10] [] t88641 = true := by
  decide +kernel
def t53114 : CertTree := (.dual 7 [(1,p 0x2e89a31482c418820c2)] [])
theorem t53114_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,0,2,9,4,3] [] [] t53114 = true := by
  decide +kernel
def t53113 : CertTree := (.branch false t89174 [(2,t89175),(4,t89176),(5,t89177),(8,t89178)])
theorem t53113_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,9,2,0,4,3] [] [] t53113 = true := by
  dsimp only [t53113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89174_ok,t89175_ok,t89176_ok,t89177_ok,t89178_ok]
  decide +kernel
def t53112 : CertTree := (.branch false t89169 [(2,t89170),(4,t89171),(6,t89172),(8,t89173)])
theorem t53112_ok : checkTreeNode 12 85 10 [1,5,0,8,0,9,0,2,0,4,3] [] [] t53112 = true := by
  dsimp only [t53112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89169_ok,t89170_ok,t89171_ok,t89172_ok,t89173_ok]
  decide +kernel
def t53111 : CertTree := (.branch false t89164 [(2,t89165),(5,t89166),(6,t89167),(8,t89168)])
theorem t53111_ok : checkTreeNode 12 85 10 [1,5,0,8,9,0,0,2,0,4,3] [] [] t53111 = true := by
  dsimp only [t53111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89164_ok,t89165_ok,t89166_ok,t89167_ok,t89168_ok]
  decide +kernel
def t53110 : CertTree := (.branch false t89159 [(4,t89160),(5,t89161),(6,t89162),(8,t89163)])
theorem t53110_ok : checkTreeNode 12 85 10 [1,5,9,8,0,0,0,2,0,4,3] [] [] t53110 = true := by
  dsimp only [t53110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89159_ok,t89160_ok,t89161_ok,t89162_ok,t89163_ok]
  decide +kernel
def t53109 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t53109_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,0,2,0,4,3] [9] [] t53109 = true := by
  decide +kernel
def t53108 : CertTree := (.conflictDup 1 3 8 10)
theorem t53108_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,0,2,9,4,3] [] [] t53108 = true := by
  decide +kernel
def t53107 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t53107_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,9,2,0,4,3] [] [] t53107 = true := by
  decide +kernel
def t53106 : CertTree := (.branch false t89154 [(3,t89155),(4,t89156),(6,t89157),(8,t89158)])
theorem t53106_ok : checkTreeNode 12 85 10 [1,5,8,0,0,9,0,2,0,4,3] [] [] t53106 = true := by
  dsimp only [t53106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89154_ok,t89155_ok,t89156_ok,t89157_ok,t89158_ok]
  decide +kernel
def t53105 : CertTree := (.branch false t89149 [(3,t89150),(5,t89151),(6,t89152),(8,t89153)])
theorem t53105_ok : checkTreeNode 12 85 10 [1,5,8,0,9,0,0,2,0,4,3] [] [] t53105 = true := by
  dsimp only [t53105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89149_ok,t89150_ok,t89151_ok,t89152_ok,t89153_ok]
  decide +kernel
def t53104 : CertTree := (.branch false t89144 [(4,t89145),(5,t89146),(6,t89147),(8,t89148)])
theorem t53104_ok : checkTreeNode 12 85 10 [1,5,8,9,0,0,0,2,0,4,3] [] [] t53104 = true := by
  dsimp only [t53104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89144_ok,t89145_ok,t89146_ok,t89147_ok,t89148_ok]
  decide +kernel
def t53103 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t53103_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,0,2,0,4,3] [9] [] t53103 = true := by
  decide +kernel
def t52616 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t52616_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,0,2,9,3,4] [] [] t52616 = true := by
  decide +kernel
def t52615 : CertTree := (.branch false t88656 [(2,t88657),(3,t88658),(4,t88659),(8,t88660)])
theorem t52615_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,9,2,0,3,4] [] [] t52615 = true := by
  dsimp only [t52615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88656_ok,t88657_ok,t88658_ok,t88659_ok,t88660_ok]
  decide +kernel
def t52614 : CertTree := (.branch false t88651 [(2,t88652),(3,t88653),(6,t88654),(8,t88655)])
theorem t52614_ok : checkTreeNode 12 85 10 [1,5,0,0,9,8,0,2,0,3,4] [] [] t52614 = true := by
  dsimp only [t52614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88651_ok,t88652_ok,t88653_ok,t88654_ok,t88655_ok]
  decide +kernel
def t52613 : CertTree := (.branch false t88646 [(2,t88647),(4,t88648),(6,t88649),(8,t88650)])
theorem t52613_ok : checkTreeNode 12 85 10 [1,5,0,9,0,8,0,2,0,3,4] [] [] t52613 = true := by
  dsimp only [t52613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88646_ok,t88647_ok,t88648_ok,t88649_ok,t88650_ok]
  decide +kernel
def t52612 : CertTree := (.branch false t88641 [(3,t88642),(4,t88643),(6,t88644),(8,t88645)])
theorem t52612_ok : checkTreeNode 12 85 10 [1,5,9,0,0,8,0,2,0,3,4] [] [] t52612 = true := by
  dsimp only [t52612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88641_ok,t88642_ok,t88643_ok,t88644_ok,t88645_ok]
  decide +kernel
def t52611 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t52611_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,0,2,0,3,4] [9] [] t52611 = true := by
  decide +kernel
def t28168 : CertTree := (.branch false t53109 [(2,t53110),(4,t53111),(5,t53112),(6,t53113),(8,t53114)])
theorem t28168_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,0,2,0,4,3] [] [] t28168 = true := by
  dsimp only [t28168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53109_ok,t53110_ok,t53111_ok,t53112_ok,t53113_ok,t53114_ok]
  decide +kernel
def t28167 : CertTree := (.branch false t53103 [(3,t53104),(4,t53105),(5,t53106),(6,t53107),(8,t53108)])
theorem t28167_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,0,2,0,4,3] [] [] t28167 = true := by
  dsimp only [t28167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53103_ok,t53104_ok,t53105_ok,t53106_ok,t53107_ok,t53108_ok]
  decide +kernel
def t28166 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t28166_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,0,2,0,4,3] [8] [] t28166 = true := by
  decide +kernel
def t27792 : CertTree := (.dual 10001 [(234,p 0x5d73cf34418820c2),(351,p 0x54f3cd2c418820c2),(351,p 0x4cf3cd2c318818c2),(204,p 0x4cf3cd24318818c2),(410,p 0x3cf34b24318818c2),(146,p 0x79e69620c6),(29,p 0x79e69618c6),(1140,p 0x79a59218c6)] [])
theorem t27792_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,0,2,8,3,4] [] [] t27792 = true := by
  decide +kernel
def t27791 : CertTree := (.dual 9 [(1,p 0x172d2816939144d2c418820c2),(2,p 0x1a59218c6)] [])
theorem t27791_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,8,2,0,3,4] [] [] t27791 = true := by
  decide +kernel
def t27790 : CertTree := (.branch false t52611 [(2,t52612),(3,t52613),(4,t52614),(6,t52615),(8,t52616)])
theorem t27790_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,0,2,0,3,4] [] [] t27790 = true := by
  dsimp only [t27790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52611_ok,t52612_ok,t52613_ok,t52614_ok,t52615_ok,t52616_ok]
  decide +kernel
end Pure12L85
