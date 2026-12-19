import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210326 : CertTree := (.conflictDup 4 6 8 11)
theorem t210326_ok : checkTreeNode 12 85 17 [1,5,9,13,12,11,8,2,16,4,3] [] [] t210326 = true := by
  decide +kernel
def t210325 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210325_ok : checkTreeNode 12 85 17 [1,5,9,13,12,11,8,2,0,4,3] [16] [] t210325 = true := by
  decide +kernel
def t210324 : CertTree := (.conflictDup 5 8 8 10)
theorem t210324_ok : checkTreeNode 12 85 17 [1,5,9,13,11,8,10,2,16,4,3] [] [] t210324 = true := by
  decide +kernel
def t210323 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210323_ok : checkTreeNode 12 85 17 [1,5,9,13,11,8,10,2,0,4,3] [16] [] t210323 = true := by
  decide +kernel
def t208658 : CertTree := (.branch false t210325 [(8,t210326)])
theorem t208658_ok : checkTreeNode 12 85 16 [1,5,9,13,12,11,8,2,0,4,3] [] [] t208658 = true := by
  dsimp only [t208658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210325_ok,t210326_ok]
  decide +kernel
def t208657 : CertTree := (.branch false t210323 [(8,t210324)])
theorem t208657_ok : checkTreeNode 12 85 16 [1,5,9,13,11,8,10,2,0,4,3] [] [] t208657 = true := by
  dsimp only [t208657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210323_ok,t210324_ok]
  decide +kernel
def t202970 : CertTree := (.advance 0 3 t208658)
theorem t202970_ok : checkTreeNode 12 85 15 [1,5,9,13,12,11,8,2,0,4,3] [] [] t202970 = true := by
  dsimp only [t202970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208658_ok]
  decide +kernel
def t202969 : CertTree := (.conflictDup 4 6 8 11)
theorem t202969_ok : checkTreeNode 12 85 15 [1,5,10,12,13,8,9,2,14,4,3] [] [] t202969 = true := by
  decide +kernel
def t202968 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t202968_ok : checkTreeNode 12 85 15 [1,5,10,12,13,8,9,2,0,4,3] [14] [] t202968 = true := by
  decide +kernel
def t202967 : CertTree := (.advance 0 3 t208657)
theorem t202967_ok : checkTreeNode 12 85 15 [1,5,9,13,11,8,10,2,0,4,3] [] [] t202967 = true := by
  dsimp only [t202967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208657_ok]
  decide +kernel
def t189931 : CertTree := (.conflictDup 4 6 8 11)
theorem t189931_ok : checkTreeNode 12 85 14 [1,5,0,12,11,9,8,2,13,4,3] [] [] t189931 = true := by
  decide +kernel
def t189930 : CertTree := (.conflictDup 0 3 5 8)
theorem t189930_ok : checkTreeNode 12 85 14 [1,5,13,12,11,9,8,2,0,4,3] [] [] t189930 = true := by
  decide +kernel
def t189929 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189929_ok : checkTreeNode 12 85 14 [1,5,0,12,11,9,8,2,0,4,3] [13] [] t189929 = true := by
  decide +kernel
def t189928 : CertTree := (.conflictDup 5 7 8 10)
theorem t189928_ok : checkTreeNode 12 85 14 [1,5,0,11,12,9,8,2,13,4,3] [] [] t189928 = true := by
  decide +kernel
def t189927 : CertTree := (.conflictDup 0 3 5 8)
theorem t189927_ok : checkTreeNode 12 85 14 [1,5,13,11,12,9,8,2,0,4,3] [] [] t189927 = true := by
  decide +kernel
def t189926 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189926_ok : checkTreeNode 12 85 14 [1,5,0,11,12,9,8,2,0,4,3] [13] [] t189926 = true := by
  decide +kernel
def t189925 : CertTree := (.conflictDup 4 6 8 11)
theorem t189925_ok : checkTreeNode 12 85 14 [1,5,12,0,9,11,8,2,13,4,3] [] [] t189925 = true := by
  decide +kernel
def t189924 : CertTree := (.conflictDup 1 4 4 8)
theorem t189924_ok : checkTreeNode 12 85 14 [1,5,12,13,9,11,8,2,0,4,3] [] [] t189924 = true := by
  decide +kernel
def t189923 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189923_ok : checkTreeNode 12 85 14 [1,5,12,0,9,11,8,2,0,4,3] [13] [] t189923 = true := by
  decide +kernel
def t189922 : CertTree := (.conflictDup 3 5 8 11)
theorem t189922_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,8,2,13,4,3] [] [] t189922 = true := by
  decide +kernel
def t189921 : CertTree := (.conflictDup 2 4 5 8)
theorem t189921_ok : checkTreeNode 12 85 14 [1,5,12,11,9,13,8,2,0,4,3] [] [] t189921 = true := by
  decide +kernel
def t189920 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189920_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,8,2,0,4,3] [13] [] t189920 = true := by
  decide +kernel
def t189919 : CertTree := (.conflictDup 5 7 8 11)
theorem t189919_ok : checkTreeNode 12 85 14 [1,5,11,0,9,12,8,2,13,4,3] [] [] t189919 = true := by
  decide +kernel
def t189918 : CertTree := (.conflictDup 3 5 5 8)
theorem t189918_ok : checkTreeNode 12 85 14 [1,5,11,13,9,12,8,2,0,4,3] [] [] t189918 = true := by
  decide +kernel
def t189917 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189917_ok : checkTreeNode 12 85 14 [1,5,11,0,9,12,8,2,0,4,3] [13] [] t189917 = true := by
  decide +kernel
def t189916 : CertTree := (.conflictDup 0 3 8 10)
theorem t189916_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,8,2,13,4,3] [] [] t189916 = true := by
  decide +kernel
def t189915 : CertTree := (.conflictDup 2 4 5 8)
theorem t189915_ok : checkTreeNode 12 85 14 [1,5,11,12,9,13,8,2,0,4,3] [] [] t189915 = true := by
  decide +kernel
def t189914 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189914_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,8,2,0,4,3] [13] [] t189914 = true := by
  decide +kernel
def t189913 : CertTree := (.conflictDup 3 5 8 11)
theorem t189913_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,8,2,13,4,3] [] [] t189913 = true := by
  decide +kernel
def t189912 : CertTree := (.conflictDup 2 4 5 7)
theorem t189912_ok : checkTreeNode 12 85 14 [1,5,12,9,11,13,8,2,0,4,3] [] [] t189912 = true := by
  decide +kernel
def t189911 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189911_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,8,2,0,4,3] [13] [] t189911 = true := by
  decide +kernel
def t189910 : CertTree := (.conflictDup 2 4 8 11)
theorem t189910_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,8,2,13,4,3] [] [] t189910 = true := by
  decide +kernel
def t189909 : CertTree := (.conflictDup 3 5 5 7)
theorem t189909_ok : checkTreeNode 12 85 14 [1,5,11,9,12,13,8,2,0,4,3] [] [] t189909 = true := by
  decide +kernel
def t189908 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189908_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,8,2,0,4,3] [13] [] t189908 = true := by
  decide +kernel
def t189907 : CertTree := (.conflictDup 5 7 7 10)
theorem t189907_ok : checkTreeNode 12 85 14 [1,5,9,0,12,11,8,2,13,4,3] [] [] t189907 = true := by
  decide +kernel
def t189906 : CertTree := (.advance 1 3 t202970)
theorem t189906_ok : checkTreeNode 12 85 14 [1,5,9,13,12,11,8,2,0,4,3] [] [] t189906 = true := by
  dsimp only [t189906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202970_ok]
  decide +kernel
def t189905 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189905_ok : checkTreeNode 12 85 14 [1,5,9,0,12,11,8,2,0,4,3] [13] [] t189905 = true := by
  decide +kernel
def t189904 : CertTree := (.conflictDup 5 7 8 11)
theorem t189904_ok : checkTreeNode 12 85 14 [1,5,9,0,11,12,8,2,13,4,3] [] [] t189904 = true := by
  decide +kernel
def t189903 : CertTree := (.conflictDup 2 4 5 8)
theorem t189903_ok : checkTreeNode 12 85 14 [1,5,9,13,11,12,8,2,0,4,3] [] [] t189903 = true := by
  decide +kernel
def t189902 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189902_ok : checkTreeNode 12 85 14 [1,5,9,0,11,12,8,2,0,4,3] [13] [] t189902 = true := by
  decide +kernel
def t189901 : CertTree := (.conflictDup 0 3 7 9)
theorem t189901_ok : checkTreeNode 12 85 14 [1,5,9,12,11,0,8,2,13,4,3] [] [] t189901 = true := by
  decide +kernel
def t189900 : CertTree := (.conflictDup 3 5 5 8)
theorem t189900_ok : checkTreeNode 12 85 14 [1,5,9,12,11,13,8,2,0,4,3] [] [] t189900 = true := by
  decide +kernel
def t189899 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189899_ok : checkTreeNode 12 85 14 [1,5,9,12,11,0,8,2,0,4,3] [13] [] t189899 = true := by
  decide +kernel
def t189898 : CertTree := (.conflictDup 5 7 8 10)
theorem t189898_ok : checkTreeNode 12 85 14 [1,5,0,12,10,8,9,2,13,4,3] [] [] t189898 = true := by
  decide +kernel
def t189897 : CertTree := (.conflictDup 0 3 5 8)
theorem t189897_ok : checkTreeNode 12 85 14 [1,5,13,12,10,8,9,2,0,4,3] [] [] t189897 = true := by
  decide +kernel
def t189896 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189896_ok : checkTreeNode 12 85 14 [1,5,0,12,10,8,9,2,0,4,3] [13] [] t189896 = true := by
  decide +kernel
def t189895 : CertTree := (.conflictDup 4 6 8 11)
theorem t189895_ok : checkTreeNode 12 85 14 [1,5,0,10,12,8,9,2,13,4,3] [] [] t189895 = true := by
  decide +kernel
def t189894 : CertTree := (.conflictDup 0 3 5 8)
theorem t189894_ok : checkTreeNode 12 85 14 [1,5,13,10,12,8,9,2,0,4,3] [] [] t189894 = true := by
  decide +kernel
def t189893 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189893_ok : checkTreeNode 12 85 14 [1,5,0,10,12,8,9,2,0,4,3] [13] [] t189893 = true := by
  decide +kernel
def t189892 : CertTree := (.conflictDup 4 6 8 11)
theorem t189892_ok : checkTreeNode 12 85 14 [1,5,10,0,12,8,9,2,13,4,3] [] [] t189892 = true := by
  decide +kernel
def t189891 : CertTree := (.conflictDup 0 4 4 7)
theorem t189891_ok : checkTreeNode 12 85 14 [1,5,10,13,12,8,9,2,0,4,3] [] [] t189891 = true := by
  decide +kernel
def t189890 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189890_ok : checkTreeNode 12 85 14 [1,5,10,0,12,8,9,2,0,4,3] [13] [] t189890 = true := by
  decide +kernel
def t189889 : CertTree := (.conflictDup 5 7 8 10)
theorem t189889_ok : checkTreeNode 12 85 14 [1,5,10,12,0,8,9,2,13,4,3] [] [] t189889 = true := by
  decide +kernel
def t189888 : CertTree := (.branch false t202968 [(8,t202969)])
theorem t189888_ok : checkTreeNode 12 85 14 [1,5,10,12,13,8,9,2,0,4,3] [] [] t189888 = true := by
  dsimp only [t189888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202968_ok,t202969_ok]
  decide +kernel
def t189887 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189887_ok : checkTreeNode 12 85 14 [1,5,10,12,0,8,9,2,0,4,3] [13] [] t189887 = true := by
  decide +kernel
def t189886 : CertTree := (.conflictDup 5 8 8 11)
theorem t189886_ok : checkTreeNode 12 85 14 [1,5,9,0,11,8,10,2,13,4,3] [] [] t189886 = true := by
  decide +kernel
def t189885 : CertTree := (.advance 1 3 t202967)
theorem t189885_ok : checkTreeNode 12 85 14 [1,5,9,13,11,8,10,2,0,4,3] [] [] t189885 = true := by
  dsimp only [t189885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202967_ok]
  decide +kernel
def t189884 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189884_ok : checkTreeNode 12 85 14 [1,5,9,0,11,8,10,2,0,4,3] [13] [] t189884 = true := by
  decide +kernel
def t189883 : CertTree := (.conflictDup 3 5 8 11)
theorem t189883_ok : checkTreeNode 12 85 14 [1,5,0,12,8,10,9,2,13,4,3] [] [] t189883 = true := by
  decide +kernel
def t189882 : CertTree := (.conflictDup 0 3 5 7)
theorem t189882_ok : checkTreeNode 12 85 14 [1,5,13,12,8,10,9,2,0,4,3] [] [] t189882 = true := by
  decide +kernel
def t189881 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189881_ok : checkTreeNode 12 85 14 [1,5,0,12,8,10,9,2,0,4,3] [13] [] t189881 = true := by
  decide +kernel
def t189880 : CertTree := (.conflictDup 4 6 8 11)
theorem t189880_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,9,2,13,4,3] [] [] t189880 = true := by
  decide +kernel
def t189879 : CertTree := (.conflictDup 2 4 5 8)
theorem t189879_ok : checkTreeNode 12 85 14 [1,5,13,10,8,12,9,2,0,4,3] [] [] t189879 = true := by
  decide +kernel
def t189878 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189878_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,9,2,0,4,3] [13] [] t189878 = true := by
  decide +kernel
def t189877 : CertTree := (.conflictDup 4 6 8 11)
theorem t189877_ok : checkTreeNode 12 85 14 [1,5,10,0,8,12,9,2,13,4,3] [] [] t189877 = true := by
  decide +kernel
def t189876 : CertTree := (.conflictDup 2 4 5 8)
theorem t189876_ok : checkTreeNode 12 85 14 [1,5,10,13,8,12,9,2,0,4,3] [] [] t189876 = true := by
  decide +kernel
def t189875 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189875_ok : checkTreeNode 12 85 14 [1,5,10,0,8,12,9,2,0,4,3] [13] [] t189875 = true := by
  decide +kernel
def t189874 : CertTree := (.conflictDup 3 5 8 11)
theorem t189874_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,9,2,13,4,3] [] [] t189874 = true := by
  decide +kernel
def t189873 : CertTree := (.conflictDup 2 4 5 7)
theorem t189873_ok : checkTreeNode 12 85 14 [1,5,10,12,8,13,9,2,0,4,3] [] [] t189873 = true := by
  decide +kernel
def t189872 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189872_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,9,2,0,4,3] [13] [] t189872 = true := by
  decide +kernel
def t189871 : CertTree := (.conflictDup 3 5 8 10)
theorem t189871_ok : checkTreeNode 12 85 14 [1,5,0,9,8,11,10,2,13,4,3] [] [] t189871 = true := by
  decide +kernel
def t189870 : CertTree := (.conflictDup 0 3 4 6)
theorem t189870_ok : checkTreeNode 12 85 14 [1,5,13,9,8,11,10,2,0,4,3] [] [] t189870 = true := by
  decide +kernel
def t189869 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189869_ok : checkTreeNode 12 85 14 [1,5,0,9,8,11,10,2,0,4,3] [13] [] t189869 = true := by
  decide +kernel
def t189868 : CertTree := (.conflictDup 4 6 7 10)
theorem t189868_ok : checkTreeNode 12 85 14 [1,5,9,0,8,11,10,2,13,4,3] [] [] t189868 = true := by
  decide +kernel
def t189867 : CertTree := (.conflictDup 3 5 5 7)
theorem t189867_ok : checkTreeNode 12 85 14 [1,5,9,13,8,11,10,2,0,4,3] [] [] t189867 = true := by
  decide +kernel
def t189866 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189866_ok : checkTreeNode 12 85 14 [1,5,9,0,8,11,10,2,0,4,3] [13] [] t189866 = true := by
  decide +kernel
def t189865 : CertTree := (.conflictDup 2 4 8 11)
theorem t189865_ok : checkTreeNode 12 85 14 [1,5,9,11,8,0,10,2,13,4,3] [] [] t189865 = true := by
  decide +kernel
def t189864 : CertTree := (.conflictDup 1 4 5 8)
theorem t189864_ok : checkTreeNode 12 85 14 [1,5,9,11,8,13,10,2,0,4,3] [] [] t189864 = true := by
  decide +kernel
def t189863 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189863_ok : checkTreeNode 12 85 14 [1,5,9,11,8,0,10,2,0,4,3] [13] [] t189863 = true := by
  decide +kernel
def t163849 : CertTree := (.conflictDup 5 8 8 11)
theorem t163849_ok : checkTreeNode 12 85 13 [1,5,0,0,11,9,8,2,12,4,3] [] [] t163849 = true := by
  decide +kernel
def t163848 : CertTree := (.branch false t189929 [(2,t189930),(8,t189931)])
theorem t163848_ok : checkTreeNode 12 85 13 [1,5,0,12,11,9,8,2,0,4,3] [] [] t163848 = true := by
  dsimp only [t163848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189929_ok,t189930_ok,t189931_ok]
  decide +kernel
def t163847 : CertTree := (.conflictDup 1 3 5 7)
theorem t163847_ok : checkTreeNode 12 85 13 [1,5,12,0,11,9,8,2,0,4,3] [] [] t163847 = true := by
  decide +kernel
def t163846 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163846_ok : checkTreeNode 12 85 13 [1,5,0,0,11,9,8,2,0,4,3] [12] [] t163846 = true := by
  decide +kernel
def t163845 : CertTree := (.conflictDup 5 8 8 11)
theorem t163845_ok : checkTreeNode 12 85 13 [1,5,0,11,0,9,8,2,12,4,3] [] [] t163845 = true := by
  decide +kernel
def t163844 : CertTree := (.branch false t189926 [(2,t189927),(8,t189928)])
theorem t163844_ok : checkTreeNode 12 85 13 [1,5,0,11,12,9,8,2,0,4,3] [] [] t163844 = true := by
  dsimp only [t163844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189926_ok,t189927_ok,t189928_ok]
  decide +kernel
def t163843 : CertTree := (.conflictDup 1 3 5 7)
theorem t163843_ok : checkTreeNode 12 85 13 [1,5,12,11,0,9,8,2,0,4,3] [] [] t163843 = true := by
  decide +kernel
def t163842 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163842_ok : checkTreeNode 12 85 13 [1,5,0,11,0,9,8,2,0,4,3] [12] [] t163842 = true := by
  decide +kernel
def t163841 : CertTree := (.conflictDup 5 7 8 11)
theorem t163841_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,8,2,12,4,3] [] [] t163841 = true := by
  decide +kernel
def t163840 : CertTree := (.conflictDup 3 5 5 8)
theorem t163840_ok : checkTreeNode 12 85 13 [1,5,0,12,9,11,8,2,0,4,3] [] [] t163840 = true := by
  decide +kernel
def t163839 : CertTree := (.branch false t189923 [(3,t189924),(8,t189925)])
theorem t163839_ok : checkTreeNode 12 85 13 [1,5,12,0,9,11,8,2,0,4,3] [] [] t163839 = true := by
  dsimp only [t163839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189923_ok,t189924_ok,t189925_ok]
  decide +kernel
def t163838 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163838_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,8,2,0,4,3] [12] [] t163838 = true := by
  decide +kernel
def t163837 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t163837_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,8,2,12,4,3] [] [] t163837 = true := by
  decide +kernel
def t163836 : CertTree := (.conflictDup 3 5 5 7)
theorem t163836_ok : checkTreeNode 12 85 13 [1,5,0,11,9,12,8,2,0,4,3] [] [] t163836 = true := by
  decide +kernel
def t163835 : CertTree := (.branch false t189920 [(5,t189921),(8,t189922)])
theorem t163835_ok : checkTreeNode 12 85 13 [1,5,12,11,9,0,8,2,0,4,3] [] [] t163835 = true := by
  dsimp only [t163835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189920_ok,t189921_ok,t189922_ok]
  decide +kernel
def t163834 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163834_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,8,2,0,4,3] [12] [] t163834 = true := by
  decide +kernel
def t163833 : CertTree := (.conflictDup 1 3 8 10)
theorem t163833_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,8,2,12,4,3] [] [] t163833 = true := by
  decide +kernel
def t163832 : CertTree := (.branch false t189917 [(3,t189918),(8,t189919)])
theorem t163832_ok : checkTreeNode 12 85 13 [1,5,11,0,9,12,8,2,0,4,3] [] [] t163832 = true := by
  dsimp only [t163832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189917_ok,t189918_ok,t189919_ok]
  decide +kernel
def t163831 : CertTree := (.branch false t189914 [(5,t189915),(8,t189916)])
theorem t163831_ok : checkTreeNode 12 85 13 [1,5,11,12,9,0,8,2,0,4,3] [] [] t163831 = true := by
  dsimp only [t163831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189914_ok,t189915_ok,t189916_ok]
  decide +kernel
def t163830 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163830_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,8,2,0,4,3] [12] [] t163830 = true := by
  decide +kernel
def t163829 : CertTree := (.conflictDup 5 7 8 11)
theorem t163829_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,8,2,12,4,3] [] [] t163829 = true := by
  decide +kernel
def t163828 : CertTree := (.conflictDup 3 5 5 8)
theorem t163828_ok : checkTreeNode 12 85 13 [1,5,0,9,12,11,8,2,0,4,3] [] [] t163828 = true := by
  decide +kernel
def t163827 : CertTree := (.conflictDup 2 4 5 8)
theorem t163827_ok : checkTreeNode 12 85 13 [1,5,12,9,0,11,8,2,0,4,3] [] [] t163827 = true := by
  decide +kernel
def t163826 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163826_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,8,2,0,4,3] [12] [] t163826 = true := by
  decide +kernel
def t163825 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t163825_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,8,2,12,4,3] [] [] t163825 = true := by
  decide +kernel
def t163824 : CertTree := (.conflictDup 3 5 5 7)
theorem t163824_ok : checkTreeNode 12 85 13 [1,5,0,9,11,12,8,2,0,4,3] [] [] t163824 = true := by
  decide +kernel
def t163823 : CertTree := (.branch false t189911 [(5,t189912),(8,t189913)])
theorem t163823_ok : checkTreeNode 12 85 13 [1,5,12,9,11,0,8,2,0,4,3] [] [] t163823 = true := by
  dsimp only [t163823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189911_ok,t189912_ok,t189913_ok]
  decide +kernel
def t163822 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163822_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,8,2,0,4,3] [12] [] t163822 = true := by
  decide +kernel
def t163821 : CertTree := (.conflictDup 1 3 8 10)
theorem t163821_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,8,2,12,4,3] [] [] t163821 = true := by
  decide +kernel
def t163820 : CertTree := (.conflictDup 2 4 5 7)
theorem t163820_ok : checkTreeNode 12 85 13 [1,5,11,9,0,12,8,2,0,4,3] [] [] t163820 = true := by
  decide +kernel
def t163819 : CertTree := (.branch false t189908 [(5,t189909),(8,t189910)])
theorem t163819_ok : checkTreeNode 12 85 13 [1,5,11,9,12,0,8,2,0,4,3] [] [] t163819 = true := by
  dsimp only [t163819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189908_ok,t189909_ok,t189910_ok]
  decide +kernel
def t163818 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t163818_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,8,2,0,4,3] [12] [] t163818 = true := by
  decide +kernel
def t163817 : CertTree := (.conflictDup 5 7 8 11)
theorem t163817_ok : checkTreeNode 12 85 13 [1,5,9,0,0,11,8,2,12,4,3] [] [] t163817 = true := by
  decide +kernel
def t163816 : CertTree := (.branch false t189905 [(3,t189906),(8,t189907)])
theorem t163816_ok : checkTreeNode 12 85 13 [1,5,9,0,12,11,8,2,0,4,3] [] [] t163816 = true := by
  dsimp only [t163816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189905_ok,t189906_ok,t189907_ok]
  decide +kernel
def t163815 : CertTree := (.conflictDup 2 4 5 8)
theorem t163815_ok : checkTreeNode 12 85 13 [1,5,9,12,0,11,8,2,0,4,3] [] [] t163815 = true := by
  decide +kernel
def t163814 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t163814_ok : checkTreeNode 12 85 13 [1,5,9,0,0,11,8,2,0,4,3] [12] [] t163814 = true := by
  decide +kernel
def t163813 : CertTree := (.conflictDup 1 3 7 9)
theorem t163813_ok : checkTreeNode 12 85 13 [1,5,9,0,11,0,8,2,12,4,3] [] [] t163813 = true := by
  decide +kernel
def t163812 : CertTree := (.branch false t189902 [(3,t189903),(8,t189904)])
theorem t163812_ok : checkTreeNode 12 85 13 [1,5,9,0,11,12,8,2,0,4,3] [] [] t163812 = true := by
  dsimp only [t163812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189902_ok,t189903_ok,t189904_ok]
  decide +kernel
def t163811 : CertTree := (.branch false t189899 [(5,t189900),(8,t189901)])
theorem t163811_ok : checkTreeNode 12 85 13 [1,5,9,12,11,0,8,2,0,4,3] [] [] t163811 = true := by
  dsimp only [t163811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189899_ok,t189900_ok,t189901_ok]
  decide +kernel
def t163810 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163810_ok : checkTreeNode 12 85 13 [1,5,9,0,11,0,8,2,0,4,3] [12] [] t163810 = true := by
  decide +kernel
def t163809 : CertTree := (.conflictDup 5 8 8 11)
theorem t163809_ok : checkTreeNode 12 85 13 [1,5,0,0,10,8,9,2,12,4,3] [] [] t163809 = true := by
  decide +kernel
def t163808 : CertTree := (.branch false t189896 [(2,t189897),(8,t189898)])
theorem t163808_ok : checkTreeNode 12 85 13 [1,5,0,12,10,8,9,2,0,4,3] [] [] t163808 = true := by
  dsimp only [t163808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189896_ok,t189897_ok,t189898_ok]
  decide +kernel
def t163807 : CertTree := (.conflictDup 1 3 5 7)
theorem t163807_ok : checkTreeNode 12 85 13 [1,5,12,0,10,8,9,2,0,4,3] [] [] t163807 = true := by
  decide +kernel
def t163806 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163806_ok : checkTreeNode 12 85 13 [1,5,0,0,10,8,9,2,0,4,3] [12] [] t163806 = true := by
  decide +kernel
def t163805 : CertTree := (.conflictDup 5 8 8 11)
theorem t163805_ok : checkTreeNode 12 85 13 [1,5,0,10,0,8,9,2,12,4,3] [] [] t163805 = true := by
  decide +kernel
def t163804 : CertTree := (.branch false t189893 [(2,t189894),(8,t189895)])
theorem t163804_ok : checkTreeNode 12 85 13 [1,5,0,10,12,8,9,2,0,4,3] [] [] t163804 = true := by
  dsimp only [t163804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189893_ok,t189894_ok,t189895_ok]
  decide +kernel
def t163803 : CertTree := (.conflictDup 1 3 5 7)
theorem t163803_ok : checkTreeNode 12 85 13 [1,5,12,10,0,8,9,2,0,4,3] [] [] t163803 = true := by
  decide +kernel
def t163802 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163802_ok : checkTreeNode 12 85 13 [1,5,0,10,0,8,9,2,0,4,3] [12] [] t163802 = true := by
  decide +kernel
def t163801 : CertTree := (.conflictDup 5 8 8 11)
theorem t163801_ok : checkTreeNode 12 85 13 [1,5,10,0,0,8,9,2,12,4,3] [] [] t163801 = true := by
  decide +kernel
def t163800 : CertTree := (.branch false t189890 [(3,t189891),(8,t189892)])
theorem t163800_ok : checkTreeNode 12 85 13 [1,5,10,0,12,8,9,2,0,4,3] [] [] t163800 = true := by
  dsimp only [t163800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189890_ok,t189891_ok,t189892_ok]
  decide +kernel
def t163799 : CertTree := (.branch false t189887 [(4,t189888),(8,t189889)])
theorem t163799_ok : checkTreeNode 12 85 13 [1,5,10,12,0,8,9,2,0,4,3] [] [] t163799 = true := by
  dsimp only [t163799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189887_ok,t189888_ok,t189889_ok]
  decide +kernel
def t163798 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t163798_ok : checkTreeNode 12 85 13 [1,5,10,0,0,8,9,2,0,4,3] [12] [] t163798 = true := by
  decide +kernel
def t163797 : CertTree := (.conflictDup 5 7 8 11)
theorem t163797_ok : checkTreeNode 12 85 13 [1,5,10,0,9,8,11,2,12,4,3] [] [] t163797 = true := by
  decide +kernel
def t163796 : CertTree := (.conflictDup 3 5 5 8)
theorem t163796_ok : checkTreeNode 12 85 13 [1,5,10,12,9,8,11,2,0,4,3] [] [] t163796 = true := by
  decide +kernel
def t163795 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163795_ok : checkTreeNode 12 85 13 [1,5,10,0,9,8,11,2,0,4,3] [12] [] t163795 = true := by
  decide +kernel
def t163794 : CertTree := (.conflictDup 0 3 8 10)
theorem t163794_ok : checkTreeNode 12 85 13 [1,5,10,11,9,8,0,2,12,4,3] [] [] t163794 = true := by
  decide +kernel
def t163793 : CertTree := (.conflictDup 3 5 5 7)
theorem t163793_ok : checkTreeNode 12 85 13 [1,5,10,11,9,8,12,2,0,4,3] [] [] t163793 = true := by
  decide +kernel
def t163792 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163792_ok : checkTreeNode 12 85 13 [1,5,10,11,9,8,0,2,0,4,3] [12] [] t163792 = true := by
  decide +kernel
def t163791 : CertTree := (.conflictDup 3 5 8 11)
theorem t163791_ok : checkTreeNode 12 85 13 [1,5,11,9,10,8,0,2,12,4,3] [] [] t163791 = true := by
  decide +kernel
def t163790 : CertTree := (.conflictDup 2 4 5 7)
theorem t163790_ok : checkTreeNode 12 85 13 [1,5,11,9,10,8,12,2,0,4,3] [] [] t163790 = true := by
  decide +kernel
def t163789 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163789_ok : checkTreeNode 12 85 13 [1,5,11,9,10,8,0,2,0,4,3] [12] [] t163789 = true := by
  decide +kernel
def t163788 : CertTree := (.branch false t189884 [(3,t189885),(8,t189886)])
theorem t163788_ok : checkTreeNode 12 85 13 [1,5,9,0,11,8,10,2,0,4,3] [] [] t163788 = true := by
  dsimp only [t163788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189884_ok,t189885_ok,t189886_ok]
  decide +kernel
def t163787 : CertTree := (.conflictDup 5 7 8 11)
theorem t163787_ok : checkTreeNode 12 85 13 [1,5,9,0,10,8,11,2,12,4,3] [] [] t163787 = true := by
  decide +kernel
def t163786 : CertTree := (.conflictDup 2 4 5 8)
theorem t163786_ok : checkTreeNode 12 85 13 [1,5,9,12,10,8,11,2,0,4,3] [] [] t163786 = true := by
  decide +kernel
def t163785 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163785_ok : checkTreeNode 12 85 13 [1,5,9,0,10,8,11,2,0,4,3] [12] [] t163785 = true := by
  decide +kernel
def t163784 : CertTree := (.conflictDup 3 5 7 11)
theorem t163784_ok : checkTreeNode 12 85 13 [1,5,9,11,10,8,0,2,12,4,3] [] [] t163784 = true := by
  decide +kernel
def t163783 : CertTree := (.conflictDup 1 3 6 8)
theorem t163783_ok : checkTreeNode 12 85 13 [1,5,9,11,10,8,12,2,0,4,3] [] [] t163783 = true := by
  decide +kernel
def t163782 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163782_ok : checkTreeNode 12 85 13 [1,5,9,11,10,8,0,2,0,4,3] [12] [] t163782 = true := by
  decide +kernel
def t163781 : CertTree := (.conflictDup 5 7 8 11)
theorem t163781_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,9,2,12,4,3] [] [] t163781 = true := by
  decide +kernel
def t163780 : CertTree := (.branch false t189881 [(2,t189882),(8,t189883)])
theorem t163780_ok : checkTreeNode 12 85 13 [1,5,0,12,8,10,9,2,0,4,3] [] [] t163780 = true := by
  dsimp only [t163780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189881_ok,t189882_ok,t189883_ok]
  decide +kernel
def t163779 : CertTree := (.conflictDup 0 3 4 6)
theorem t163779_ok : checkTreeNode 12 85 13 [1,5,12,0,8,10,9,2,0,4,3] [] [] t163779 = true := by
  decide +kernel
def t163778 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163778_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,9,2,0,4,3] [12] [] t163778 = true := by
  decide +kernel
def t163777 : CertTree := (.conflictDup 3 5 7 10)
theorem t163777_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,9,2,12,4,3] [] [] t163777 = true := by
  decide +kernel
def t163776 : CertTree := (.branch false t189878 [(2,t189879),(8,t189880)])
theorem t163776_ok : checkTreeNode 12 85 13 [1,5,0,10,8,12,9,2,0,4,3] [] [] t163776 = true := by
  dsimp only [t163776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189878_ok,t189879_ok,t189880_ok]
  decide +kernel
def t163775 : CertTree := (.conflictDup 0 3 3 5)
theorem t163775_ok : checkTreeNode 12 85 13 [1,5,12,10,8,0,9,2,0,4,3] [] [] t163775 = true := by
  decide +kernel
def t163774 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163774_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,9,2,0,4,3] [12] [] t163774 = true := by
  decide +kernel
def t163773 : CertTree := (.conflictDup 0 3 8 10)
theorem t163773_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,9,2,12,4,3] [] [] t163773 = true := by
  decide +kernel
def t163772 : CertTree := (.branch false t189875 [(3,t189876),(8,t189877)])
theorem t163772_ok : checkTreeNode 12 85 13 [1,5,10,0,8,12,9,2,0,4,3] [] [] t163772 = true := by
  dsimp only [t163772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189875_ok,t189876_ok,t189877_ok]
  decide +kernel
def t163771 : CertTree := (.branch false t189872 [(5,t189873),(8,t189874)])
theorem t163771_ok : checkTreeNode 12 85 13 [1,5,10,12,8,0,9,2,0,4,3] [] [] t163771 = true := by
  dsimp only [t163771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189872_ok,t189873_ok,t189874_ok]
  decide +kernel
def t163770 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163770_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,9,2,0,4,3] [12] [] t163770 = true := by
  decide +kernel
def t163769 : CertTree := (.conflictDup 3 5 7 10)
theorem t163769_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,11,2,12,4,3] [] [] t163769 = true := by
  decide +kernel
def t163768 : CertTree := (.conflictDup 2 4 5 8)
theorem t163768_ok : checkTreeNode 12 85 13 [1,5,12,10,8,9,11,2,0,4,3] [] [] t163768 = true := by
  decide +kernel
def t163767 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163767_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,11,2,0,4,3] [12] [] t163767 = true := by
  decide +kernel
def t163766 : CertTree := (.conflictDup 0 3 8 10)
theorem t163766_ok : checkTreeNode 12 85 13 [1,5,10,0,8,9,11,2,12,4,3] [] [] t163766 = true := by
  decide +kernel
def t163765 : CertTree := (.conflictDup 2 4 5 8)
theorem t163765_ok : checkTreeNode 12 85 13 [1,5,10,12,8,9,11,2,0,4,3] [] [] t163765 = true := by
  decide +kernel
def t163764 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163764_ok : checkTreeNode 12 85 13 [1,5,10,0,8,9,11,2,0,4,3] [12] [] t163764 = true := by
  decide +kernel
def t163763 : CertTree := (.conflictDup 3 5 8 11)
theorem t163763_ok : checkTreeNode 12 85 13 [1,5,10,11,8,9,0,2,12,4,3] [] [] t163763 = true := by
  decide +kernel
def t163762 : CertTree := (.conflictDup 2 4 5 7)
theorem t163762_ok : checkTreeNode 12 85 13 [1,5,10,11,8,9,12,2,0,4,3] [] [] t163762 = true := by
  decide +kernel
def t163761 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163761_ok : checkTreeNode 12 85 13 [1,5,10,11,8,9,0,2,0,4,3] [12] [] t163761 = true := by
  decide +kernel
def t163760 : CertTree := (.branch false t189869 [(2,t189870),(8,t189871)])
theorem t163760_ok : checkTreeNode 12 85 13 [1,5,0,9,8,11,10,2,0,4,3] [] [] t163760 = true := by
  dsimp only [t163760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189869_ok,t189870_ok,t189871_ok]
  decide +kernel
def t163759 : CertTree := (.conflictDup 5 7 7 11)
theorem t163759_ok : checkTreeNode 12 85 13 [1,5,0,9,8,10,11,2,12,4,3] [] [] t163759 = true := by
  decide +kernel
def t163758 : CertTree := (.conflictDup 2 4 5 7)
theorem t163758_ok : checkTreeNode 12 85 13 [1,5,12,9,8,10,11,2,0,4,3] [] [] t163758 = true := by
  decide +kernel
def t163757 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163757_ok : checkTreeNode 12 85 13 [1,5,0,9,8,10,11,2,0,4,3] [12] [] t163757 = true := by
  decide +kernel
def t163756 : CertTree := (.conflictDup 2 4 8 11)
theorem t163756_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,11,2,12,4,3] [] [] t163756 = true := by
  decide +kernel
def t163755 : CertTree := (.conflictDup 0 4 5 8)
theorem t163755_ok : checkTreeNode 12 85 13 [1,5,10,9,8,12,11,2,0,4,3] [] [] t163755 = true := by
  decide +kernel
def t163754 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163754_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,11,2,0,4,3] [12] [] t163754 = true := by
  decide +kernel
def t163753 : CertTree := (.branch false t189866 [(3,t189867),(8,t189868)])
theorem t163753_ok : checkTreeNode 12 85 13 [1,5,9,0,8,11,10,2,0,4,3] [] [] t163753 = true := by
  dsimp only [t163753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189866_ok,t189867_ok,t189868_ok]
  decide +kernel
def t163752 : CertTree := (.branch false t189863 [(5,t189864),(8,t189865)])
theorem t163752_ok : checkTreeNode 12 85 13 [1,5,9,11,8,0,10,2,0,4,3] [] [] t163752 = true := by
  dsimp only [t163752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189863_ok,t189864_ok,t189865_ok]
  decide +kernel
def t163751 : CertTree := (.conflictDup 5 7 7 11)
theorem t163751_ok : checkTreeNode 12 85 13 [1,5,9,0,8,10,11,2,12,4,3] [] [] t163751 = true := by
  decide +kernel
def t163750 : CertTree := (.conflictDup 2 4 5 7)
theorem t163750_ok : checkTreeNode 12 85 13 [1,5,9,12,8,10,11,2,0,4,3] [] [] t163750 = true := by
  decide +kernel
def t163749 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163749_ok : checkTreeNode 12 85 13 [1,5,9,0,8,10,11,2,0,4,3] [12] [] t163749 = true := by
  decide +kernel
def t163748 : CertTree := (.conflictDup 3 5 8 11)
theorem t163748_ok : checkTreeNode 12 85 13 [1,5,9,11,8,10,0,2,12,4,3] [] [] t163748 = true := by
  decide +kernel
def t163747 : CertTree := (.conflictDup 1 3 6 8)
theorem t163747_ok : checkTreeNode 12 85 13 [1,5,9,11,8,10,12,2,0,4,3] [] [] t163747 = true := by
  decide +kernel
def t163746 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163746_ok : checkTreeNode 12 85 13 [1,5,9,11,8,10,0,2,0,4,3] [12] [] t163746 = true := by
  decide +kernel
def t163745 : CertTree := (.conflictDup 2 4 8 11)
theorem t163745_ok : checkTreeNode 12 85 13 [1,5,9,10,8,0,11,2,12,4,3] [] [] t163745 = true := by
  decide +kernel
def t163744 : CertTree := (.conflictDup 0 4 5 8)
theorem t163744_ok : checkTreeNode 12 85 13 [1,5,9,10,8,12,11,2,0,4,3] [] [] t163744 = true := by
  decide +kernel
def t163743 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163743_ok : checkTreeNode 12 85 13 [1,5,9,10,8,0,11,2,0,4,3] [12] [] t163743 = true := by
  decide +kernel
def t126320 : CertTree := (.conflictDup 5 7 7 10)
theorem t126320_ok : checkTreeNode 12 85 12 [1,5,0,0,0,9,8,2,11,4,3] [] [] t126320 = true := by
  decide +kernel
def t126319 : CertTree := (.branch false t163846 [(2,t163847),(3,t163848),(8,t163849)])
theorem t126319_ok : checkTreeNode 12 85 12 [1,5,0,0,11,9,8,2,0,4,3] [] [] t126319 = true := by
  dsimp only [t126319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163846_ok,t163847_ok,t163848_ok,t163849_ok]
  decide +kernel
def t126318 : CertTree := (.branch false t163842 [(2,t163843),(4,t163844),(8,t163845)])
theorem t126318_ok : checkTreeNode 12 85 12 [1,5,0,11,0,9,8,2,0,4,3] [] [] t126318 = true := by
  dsimp only [t126318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163842_ok,t163843_ok,t163844_ok,t163845_ok]
  decide +kernel
def t126317 : CertTree := (.conflictDup 0 3 5 7)
theorem t126317_ok : checkTreeNode 12 85 12 [1,5,11,0,0,9,8,2,0,4,3] [] [] t126317 = true := by
  decide +kernel
def t126316 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t126316_ok : checkTreeNode 12 85 12 [1,5,0,0,0,9,8,2,0,4,3] [11] [] t126316 = true := by
  decide +kernel
def t126315 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t126315_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,8,2,11,4,3] [] [] t126315 = true := by
  decide +kernel
def t126314 : CertTree := (.branch false t163838 [(2,t163839),(3,t163840),(8,t163841)])
theorem t126314_ok : checkTreeNode 12 85 12 [1,5,0,0,9,11,8,2,0,4,3] [] [] t126314 = true := by
  dsimp only [t126314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163838_ok,t163839_ok,t163840_ok,t163841_ok]
  decide +kernel
def t126313 : CertTree := (.branch false t163834 [(2,t163835),(5,t163836),(8,t163837)])
theorem t126313_ok : checkTreeNode 12 85 12 [1,5,0,11,9,0,8,2,0,4,3] [] [] t126313 = true := by
  dsimp only [t126313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163834_ok,t163835_ok,t163836_ok,t163837_ok]
  decide +kernel
def t126312 : CertTree := (.branch false t163830 [(3,t163831),(5,t163832),(8,t163833)])
theorem t126312_ok : checkTreeNode 12 85 12 [1,5,11,0,9,0,8,2,0,4,3] [] [] t126312 = true := by
  dsimp only [t126312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163830_ok,t163831_ok,t163832_ok,t163833_ok]
  decide +kernel
def t126311 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t126311_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,8,2,0,4,3] [11] [] t126311 = true := by
  decide +kernel
def t126310 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t126310_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,8,2,11,4,3] [] [] t126310 = true := by
  decide +kernel
def t126309 : CertTree := (.branch false t163826 [(2,t163827),(4,t163828),(8,t163829)])
theorem t126309_ok : checkTreeNode 12 85 12 [1,5,0,9,0,11,8,2,0,4,3] [] [] t126309 = true := by
  dsimp only [t126309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163826_ok,t163827_ok,t163828_ok,t163829_ok]
  decide +kernel
def t126308 : CertTree := (.branch false t163822 [(2,t163823),(5,t163824),(8,t163825)])
theorem t126308_ok : checkTreeNode 12 85 12 [1,5,0,9,11,0,8,2,0,4,3] [] [] t126308 = true := by
  dsimp only [t126308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163822_ok,t163823_ok,t163824_ok,t163825_ok]
  decide +kernel
def t126307 : CertTree := (.branch false t163818 [(4,t163819),(5,t163820),(8,t163821)])
theorem t126307_ok : checkTreeNode 12 85 12 [1,5,11,9,0,0,8,2,0,4,3] [] [] t126307 = true := by
  dsimp only [t126307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163818_ok,t163819_ok,t163820_ok,t163821_ok]
  decide +kernel
def t126306 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t126306_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,8,2,0,4,3] [11] [] t126306 = true := by
  decide +kernel
def t126305 : CertTree := (.conflictDup 0 3 8 10)
theorem t126305_ok : checkTreeNode 12 85 12 [1,5,9,0,0,0,8,2,11,4,3] [] [] t126305 = true := by
  decide +kernel
def t126304 : CertTree := (.branch false t163814 [(3,t163815),(4,t163816),(8,t163817)])
theorem t126304_ok : checkTreeNode 12 85 12 [1,5,9,0,0,11,8,2,0,4,3] [] [] t126304 = true := by
  dsimp only [t126304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163814_ok,t163815_ok,t163816_ok,t163817_ok]
  decide +kernel
def t126303 : CertTree := (.branch false t163810 [(3,t163811),(5,t163812),(8,t163813)])
theorem t126303_ok : checkTreeNode 12 85 12 [1,5,9,0,11,0,8,2,0,4,3] [] [] t126303 = true := by
  dsimp only [t126303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163810_ok,t163811_ok,t163812_ok,t163813_ok]
  decide +kernel
def t126302 : CertTree := (.dual 8 [(1,p 0xb96940a49c89a2948),(4,p 0x1a294a)] [])
theorem t126302_ok : checkTreeNode 12 85 12 [1,5,9,11,0,0,8,2,0,4,3] [] [] t126302 = true := by
  decide +kernel
def t126301 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t126301_ok : checkTreeNode 12 85 12 [1,5,9,0,0,0,8,2,0,4,3] [11] [] t126301 = true := by
  decide +kernel
def t126300 : CertTree := (.branch false t163806 [(2,t163807),(3,t163808),(8,t163809)])
theorem t126300_ok : checkTreeNode 12 85 12 [1,5,0,0,10,8,9,2,0,4,3] [] [] t126300 = true := by
  dsimp only [t126300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163806_ok,t163807_ok,t163808_ok,t163809_ok]
  decide +kernel
def t126299 : CertTree := (.branch false t163802 [(2,t163803),(4,t163804),(8,t163805)])
theorem t126299_ok : checkTreeNode 12 85 12 [1,5,0,10,0,8,9,2,0,4,3] [] [] t126299 = true := by
  dsimp only [t126299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163802_ok,t163803_ok,t163804_ok,t163805_ok]
  decide +kernel
def t126298 : CertTree := (.branch false t163798 [(3,t163799),(4,t163800),(8,t163801)])
theorem t126298_ok : checkTreeNode 12 85 12 [1,5,10,0,0,8,9,2,0,4,3] [] [] t126298 = true := by
  dsimp only [t126298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163798_ok,t163799_ok,t163800_ok,t163801_ok]
  decide +kernel
def t126297 : CertTree := (.conflictDup 5 7 8 11)
theorem t126297_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,10,2,11,4,3] [] [] t126297 = true := by
  decide +kernel
def t126296 : CertTree := (.conflictDup 3 5 5 8)
theorem t126296_ok : checkTreeNode 12 85 12 [1,5,0,11,9,8,10,2,0,4,3] [] [] t126296 = true := by
  decide +kernel
def t126295 : CertTree := (.conflictDup 0 3 4 6)
theorem t126295_ok : checkTreeNode 12 85 12 [1,5,11,0,9,8,10,2,0,4,3] [] [] t126295 = true := by
  decide +kernel
def t126294 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126294_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,10,2,0,4,3] [11] [] t126294 = true := by
  decide +kernel
def t126293 : CertTree := (.conflictDup 4 6 7 10)
theorem t126293_ok : checkTreeNode 12 85 12 [1,5,0,10,9,8,0,2,11,4,3] [] [] t126293 = true := by
  decide +kernel
def t126292 : CertTree := (.conflictDup 3 5 5 7)
theorem t126292_ok : checkTreeNode 12 85 12 [1,5,0,10,9,8,11,2,0,4,3] [] [] t126292 = true := by
  decide +kernel
def t126291 : CertTree := (.conflictDup 0 3 4 6)
theorem t126291_ok : checkTreeNode 12 85 12 [1,5,11,10,9,8,0,2,0,4,3] [] [] t126291 = true := by
  decide +kernel
def t126290 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126290_ok : checkTreeNode 12 85 12 [1,5,0,10,9,8,0,2,0,4,3] [11] [] t126290 = true := by
  decide +kernel
def t126289 : CertTree := (.conflictDup 1 3 8 10)
theorem t126289_ok : checkTreeNode 12 85 12 [1,5,10,0,9,8,0,2,11,4,3] [] [] t126289 = true := by
  decide +kernel
def t126288 : CertTree := (.branch false t163795 [(3,t163796),(8,t163797)])
theorem t126288_ok : checkTreeNode 12 85 12 [1,5,10,0,9,8,11,2,0,4,3] [] [] t126288 = true := by
  dsimp only [t126288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163795_ok,t163796_ok,t163797_ok]
  decide +kernel
def t126287 : CertTree := (.branch false t163792 [(6,t163793),(8,t163794)])
theorem t126287_ok : checkTreeNode 12 85 12 [1,5,10,11,9,8,0,2,0,4,3] [] [] t126287 = true := by
  dsimp only [t126287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163792_ok,t163793_ok,t163794_ok]
  decide +kernel
def t126286 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126286_ok : checkTreeNode 12 85 12 [1,5,10,0,9,8,0,2,0,4,3] [11] [] t126286 = true := by
  decide +kernel
def t126285 : CertTree := (.conflictDup 5 7 8 11)
theorem t126285_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,10,2,11,4,3] [] [] t126285 = true := by
  decide +kernel
def t126284 : CertTree := (.conflictDup 3 5 5 8)
theorem t126284_ok : checkTreeNode 12 85 12 [1,5,0,9,11,8,10,2,0,4,3] [] [] t126284 = true := by
  decide +kernel
def t126283 : CertTree := (.conflictDup 2 4 5 8)
theorem t126283_ok : checkTreeNode 12 85 12 [1,5,11,9,0,8,10,2,0,4,3] [] [] t126283 = true := by
  decide +kernel
def t126282 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126282_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,10,2,0,4,3] [11] [] t126282 = true := by
  decide +kernel
def t126281 : CertTree := (.conflictDup 4 6 8 11)
theorem t126281_ok : checkTreeNode 12 85 12 [1,5,0,9,10,8,0,2,11,4,3] [] [] t126281 = true := by
  decide +kernel
def t126280 : CertTree := (.conflictDup 3 5 5 7)
theorem t126280_ok : checkTreeNode 12 85 12 [1,5,0,9,10,8,11,2,0,4,3] [] [] t126280 = true := by
  decide +kernel
def t126279 : CertTree := (.branch false t163789 [(6,t163790),(8,t163791)])
theorem t126279_ok : checkTreeNode 12 85 12 [1,5,11,9,10,8,0,2,0,4,3] [] [] t126279 = true := by
  dsimp only [t126279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163789_ok,t163790_ok,t163791_ok]
  decide +kernel
def t126278 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126278_ok : checkTreeNode 12 85 12 [1,5,0,9,10,8,0,2,0,4,3] [11] [] t126278 = true := by
  decide +kernel
def t126277 : CertTree := (.conflictDup 1 3 8 10)
theorem t126277_ok : checkTreeNode 12 85 12 [1,5,10,9,0,8,0,2,11,4,3] [] [] t126277 = true := by
  decide +kernel
def t126276 : CertTree := (.conflictDup 2 4 5 7)
theorem t126276_ok : checkTreeNode 12 85 12 [1,5,10,9,0,8,11,2,0,4,3] [] [] t126276 = true := by
  decide +kernel
def t126275 : CertTree := (.conflictDup 2 4 4 6)
theorem t126275_ok : checkTreeNode 12 85 12 [1,5,10,9,11,8,0,2,0,4,3] [] [] t126275 = true := by
  decide +kernel
def t126274 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126274_ok : checkTreeNode 12 85 12 [1,5,10,9,0,8,0,2,0,4,3] [11] [] t126274 = true := by
  decide +kernel
def t126273 : CertTree := (.conflictDup 5 7 8 11)
theorem t126273_ok : checkTreeNode 12 85 12 [1,5,9,0,0,8,10,2,11,4,3] [] [] t126273 = true := by
  decide +kernel
def t126272 : CertTree := (.advance 6 8 t163788)
theorem t126272_ok : checkTreeNode 12 85 12 [1,5,9,0,11,8,10,2,0,4,3] [] [] t126272 = true := by
  dsimp only [t126272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163788_ok]
  decide +kernel
def t126271 : CertTree := (.conflictDup 2 4 5 8)
theorem t126271_ok : checkTreeNode 12 85 12 [1,5,9,11,0,8,10,2,0,4,3] [] [] t126271 = true := by
  decide +kernel
def t126270 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t126270_ok : checkTreeNode 12 85 12 [1,5,9,0,0,8,10,2,0,4,3] [11] [] t126270 = true := by
  decide +kernel
def t126269 : CertTree := (.conflictDup 4 6 8 11)
theorem t126269_ok : checkTreeNode 12 85 12 [1,5,9,0,10,8,0,2,11,4,3] [] [] t126269 = true := by
  decide +kernel
def t126268 : CertTree := (.branch false t163785 [(3,t163786),(8,t163787)])
theorem t126268_ok : checkTreeNode 12 85 12 [1,5,9,0,10,8,11,2,0,4,3] [] [] t126268 = true := by
  dsimp only [t126268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163785_ok,t163786_ok,t163787_ok]
  decide +kernel
def t126267 : CertTree := (.branch false t163782 [(6,t163783),(8,t163784)])
theorem t126267_ok : checkTreeNode 12 85 12 [1,5,9,11,10,8,0,2,0,4,3] [] [] t126267 = true := by
  dsimp only [t126267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163782_ok,t163783_ok,t163784_ok]
  decide +kernel
def t126266 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126266_ok : checkTreeNode 12 85 12 [1,5,9,0,10,8,0,2,0,4,3] [11] [] t126266 = true := by
  decide +kernel
def t126265 : CertTree := (.conflictDup 0 3 8 10)
theorem t126265_ok : checkTreeNode 12 85 12 [1,5,9,10,0,8,0,2,11,4,3] [] [] t126265 = true := by
  decide +kernel
def t126264 : CertTree := (.conflictDup 2 4 5 7)
theorem t126264_ok : checkTreeNode 12 85 12 [1,5,9,10,0,8,11,2,0,4,3] [] [] t126264 = true := by
  decide +kernel
def t126263 : CertTree := (.conflictDup 2 4 4 6)
theorem t126263_ok : checkTreeNode 12 85 12 [1,5,9,10,11,8,0,2,0,4,3] [] [] t126263 = true := by
  decide +kernel
def t126262 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126262_ok : checkTreeNode 12 85 12 [1,5,9,10,0,8,0,2,0,4,3] [11] [] t126262 = true := by
  decide +kernel
def t126261 : CertTree := (.branch false t163778 [(2,t163779),(3,t163780),(8,t163781)])
theorem t126261_ok : checkTreeNode 12 85 12 [1,5,0,0,8,10,9,2,0,4,3] [] [] t126261 = true := by
  dsimp only [t126261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163778_ok,t163779_ok,t163780_ok,t163781_ok]
  decide +kernel
def t126260 : CertTree := (.branch false t163774 [(2,t163775),(5,t163776),(8,t163777)])
theorem t126260_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,9,2,0,4,3] [] [] t126260 = true := by
  dsimp only [t126260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163774_ok,t163775_ok,t163776_ok,t163777_ok]
  decide +kernel
def t126259 : CertTree := (.branch false t163770 [(3,t163771),(5,t163772),(8,t163773)])
theorem t126259_ok : checkTreeNode 12 85 12 [1,5,10,0,8,0,9,2,0,4,3] [] [] t126259 = true := by
  dsimp only [t126259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163770_ok,t163771_ok,t163772_ok,t163773_ok]
  decide +kernel
def t126258 : CertTree := (.conflictDup 4 6 7 10)
theorem t126258_ok : checkTreeNode 12 85 12 [1,5,0,0,8,9,10,2,11,4,3] [] [] t126258 = true := by
  decide +kernel
def t126257 : CertTree := (.conflictDup 3 5 5 7)
theorem t126257_ok : checkTreeNode 12 85 12 [1,5,0,11,8,9,10,2,0,4,3] [] [] t126257 = true := by
  decide +kernel
def t126256 : CertTree := (.conflictDup 0 3 4 6)
theorem t126256_ok : checkTreeNode 12 85 12 [1,5,11,0,8,9,10,2,0,4,3] [] [] t126256 = true := by
  decide +kernel
def t126255 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126255_ok : checkTreeNode 12 85 12 [1,5,0,0,8,9,10,2,0,4,3] [11] [] t126255 = true := by
  decide +kernel
def t126254 : CertTree := (.conflictDup 3 5 8 11)
theorem t126254_ok : checkTreeNode 12 85 12 [1,5,0,10,8,9,0,2,11,4,3] [] [] t126254 = true := by
  decide +kernel
def t126253 : CertTree := (.branch false t163767 [(2,t163768),(8,t163769)])
theorem t126253_ok : checkTreeNode 12 85 12 [1,5,0,10,8,9,11,2,0,4,3] [] [] t126253 = true := by
  dsimp only [t126253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163767_ok,t163768_ok,t163769_ok]
  decide +kernel
def t126252 : CertTree := (.conflictDup 0 3 4 6)
theorem t126252_ok : checkTreeNode 12 85 12 [1,5,11,10,8,9,0,2,0,4,3] [] [] t126252 = true := by
  decide +kernel
def t126251 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126251_ok : checkTreeNode 12 85 12 [1,5,0,10,8,9,0,2,0,4,3] [11] [] t126251 = true := by
  decide +kernel
def t126250 : CertTree := (.conflictDup 1 3 8 10)
theorem t126250_ok : checkTreeNode 12 85 12 [1,5,10,0,8,9,0,2,11,4,3] [] [] t126250 = true := by
  decide +kernel
def t126249 : CertTree := (.branch false t163764 [(3,t163765),(8,t163766)])
theorem t126249_ok : checkTreeNode 12 85 12 [1,5,10,0,8,9,11,2,0,4,3] [] [] t126249 = true := by
  dsimp only [t126249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163764_ok,t163765_ok,t163766_ok]
  decide +kernel
def t126248 : CertTree := (.branch false t163761 [(6,t163762),(8,t163763)])
theorem t126248_ok : checkTreeNode 12 85 12 [1,5,10,11,8,9,0,2,0,4,3] [] [] t126248 = true := by
  dsimp only [t126248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163761_ok,t163762_ok,t163763_ok]
  decide +kernel
def t126247 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126247_ok : checkTreeNode 12 85 12 [1,5,10,0,8,9,0,2,0,4,3] [11] [] t126247 = true := by
  decide +kernel
def t126246 : CertTree := (.conflictDup 3 5 7 10)
theorem t126246_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,10,2,11,4,3] [] [] t126246 = true := by
  decide +kernel
def t126245 : CertTree := (.advance 6 8 t163760)
theorem t126245_ok : checkTreeNode 12 85 12 [1,5,0,9,8,11,10,2,0,4,3] [] [] t126245 = true := by
  dsimp only [t126245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163760_ok]
  decide +kernel
def t126244 : CertTree := (.conflictDup 0 3 3 5)
theorem t126244_ok : checkTreeNode 12 85 12 [1,5,11,9,8,0,10,2,0,4,3] [] [] t126244 = true := by
  decide +kernel
def t126243 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126243_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,10,2,0,4,3] [11] [] t126243 = true := by
  decide +kernel
def t126242 : CertTree := (.conflictDup 4 6 8 11)
theorem t126242_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,0,2,11,4,3] [] [] t126242 = true := by
  decide +kernel
def t126241 : CertTree := (.branch false t163757 [(2,t163758),(8,t163759)])
theorem t126241_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,11,2,0,4,3] [] [] t126241 = true := by
  dsimp only [t126241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163757_ok,t163758_ok,t163759_ok]
  decide +kernel
def t126240 : CertTree := (.conflictDup 0 3 3 5)
theorem t126240_ok : checkTreeNode 12 85 12 [1,5,11,9,8,10,0,2,0,4,3] [] [] t126240 = true := by
  decide +kernel
def t126239 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126239_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,0,2,0,4,3] [11] [] t126239 = true := by
  decide +kernel
def t126238 : CertTree := (.conflictDup 1 3 8 10)
theorem t126238_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,0,2,11,4,3] [] [] t126238 = true := by
  decide +kernel
def t126237 : CertTree := (.branch false t163754 [(5,t163755),(8,t163756)])
theorem t126237_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,11,2,0,4,3] [] [] t126237 = true := by
  dsimp only [t126237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163754_ok,t163755_ok,t163756_ok]
  decide +kernel
def t126236 : CertTree := (.conflictDup 2 4 4 6)
theorem t126236_ok : checkTreeNode 12 85 12 [1,5,10,9,8,11,0,2,0,4,3] [] [] t126236 = true := by
  decide +kernel
def t126235 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t126235_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,0,2,0,4,3] [11] [] t126235 = true := by
  decide +kernel
def t126234 : CertTree := (.conflictDup 0 3 8 10)
theorem t126234_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,10,2,11,4,3] [] [] t126234 = true := by
  decide +kernel
def t126233 : CertTree := (.advance 6 8 t163753)
theorem t126233_ok : checkTreeNode 12 85 12 [1,5,9,0,8,11,10,2,0,4,3] [] [] t126233 = true := by
  dsimp only [t126233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163753_ok]
  decide +kernel
def t126232 : CertTree := (.advance 6 8 t163752)
theorem t126232_ok : checkTreeNode 12 85 12 [1,5,9,11,8,0,10,2,0,4,3] [] [] t126232 = true := by
  dsimp only [t126232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163752_ok]
  decide +kernel
def t126231 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t126231_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,10,2,0,4,3] [11] [] t126231 = true := by
  decide +kernel
def t126230 : CertTree := (.conflictDup 4 6 8 11)
theorem t126230_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,0,2,11,4,3] [] [] t126230 = true := by
  decide +kernel
def t126229 : CertTree := (.branch false t163749 [(3,t163750),(8,t163751)])
theorem t126229_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,11,2,0,4,3] [] [] t126229 = true := by
  dsimp only [t126229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163749_ok,t163750_ok,t163751_ok]
  decide +kernel
def t126228 : CertTree := (.branch false t163746 [(6,t163747),(8,t163748)])
theorem t126228_ok : checkTreeNode 12 85 12 [1,5,9,11,8,10,0,2,0,4,3] [] [] t126228 = true := by
  dsimp only [t126228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163746_ok,t163747_ok,t163748_ok]
  decide +kernel
def t126227 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126227_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,0,2,0,4,3] [11] [] t126227 = true := by
  decide +kernel
def t126226 : CertTree := (.conflictDup 3 5 8 11)
theorem t126226_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,0,2,11,4,3] [] [] t126226 = true := by
  decide +kernel
def t126225 : CertTree := (.branch false t163743 [(5,t163744),(8,t163745)])
theorem t126225_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,11,2,0,4,3] [] [] t126225 = true := by
  dsimp only [t126225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163743_ok,t163744_ok,t163745_ok]
  decide +kernel
def t126224 : CertTree := (.conflictDup 2 4 4 6)
theorem t126224_ok : checkTreeNode 12 85 12 [1,5,9,10,8,11,0,2,0,4,3] [] [] t126224 = true := by
  decide +kernel
def t126223 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t126223_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,0,2,0,4,3] [11] [] t126223 = true := by
  decide +kernel
def t89222 : CertTree := (.branch false t126316 [(2,t126317),(3,t126318),(4,t126319),(8,t126320)])
theorem t89222_ok : checkTreeNode 12 85 11 [1,5,0,0,0,9,8,2,0,4,3] [] [] t89222 = true := by
  dsimp only [t89222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126316_ok,t126317_ok,t126318_ok,t126319_ok,t126320_ok]
  decide +kernel
def t89221 : CertTree := (.branch false t126311 [(2,t126312),(3,t126313),(5,t126314),(8,t126315)])
theorem t89221_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,8,2,0,4,3] [] [] t89221 = true := by
  dsimp only [t89221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126311_ok,t126312_ok,t126313_ok,t126314_ok,t126315_ok]
  decide +kernel
def t89220 : CertTree := (.branch false t126306 [(2,t126307),(4,t126308),(5,t126309),(8,t126310)])
theorem t89220_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,8,2,0,4,3] [] [] t89220 = true := by
  dsimp only [t89220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126306_ok,t126307_ok,t126308_ok,t126309_ok,t126310_ok]
  decide +kernel
def t89219 : CertTree := (.branch false t126301 [(3,t126302),(4,t126303),(5,t126304),(8,t126305)])
theorem t89219_ok : checkTreeNode 12 85 11 [1,5,9,0,0,0,8,2,0,4,3] [] [] t89219 = true := by
  dsimp only [t89219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126301_ok,t126302_ok,t126303_ok,t126304_ok,t126305_ok]
  decide +kernel
def t89218 : CertTree := (.conflictDup 5 7 8 11)
theorem t89218_ok : checkTreeNode 12 85 11 [1,5,0,0,0,8,9,2,10,4,3] [] [] t89218 = true := by
  decide +kernel
def t89217 : CertTree := (.advance 6 8 t126300)
theorem t89217_ok : checkTreeNode 12 85 11 [1,5,0,0,10,8,9,2,0,4,3] [] [] t89217 = true := by
  dsimp only [t89217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126300_ok]
  decide +kernel
def t89216 : CertTree := (.advance 6 8 t126299)
theorem t89216_ok : checkTreeNode 12 85 11 [1,5,0,10,0,8,9,2,0,4,3] [] [] t89216 = true := by
  dsimp only [t89216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126299_ok]
  decide +kernel
def t89215 : CertTree := (.advance 6 8 t126298)
theorem t89215_ok : checkTreeNode 12 85 11 [1,5,10,0,0,8,9,2,0,4,3] [] [] t89215 = true := by
  dsimp only [t89215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126298_ok]
  decide +kernel
def t89214 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t89214_ok : checkTreeNode 12 85 11 [1,5,0,0,0,8,9,2,0,4,3] [10] [] t89214 = true := by
  decide +kernel
def t89213 : CertTree := (.conflictDup 4 6 8 11)
theorem t89213_ok : checkTreeNode 12 85 11 [1,5,0,0,9,8,0,2,10,4,3] [] [] t89213 = true := by
  decide +kernel
def t89212 : CertTree := (.branch false t126294 [(2,t126295),(3,t126296),(8,t126297)])
theorem t89212_ok : checkTreeNode 12 85 11 [1,5,0,0,9,8,10,2,0,4,3] [] [] t89212 = true := by
  dsimp only [t89212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126294_ok,t126295_ok,t126296_ok,t126297_ok]
  decide +kernel
def t89211 : CertTree := (.branch false t126290 [(2,t126291),(6,t126292),(8,t126293)])
theorem t89211_ok : checkTreeNode 12 85 11 [1,5,0,10,9,8,0,2,0,4,3] [] [] t89211 = true := by
  dsimp only [t89211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126290_ok,t126291_ok,t126292_ok,t126293_ok]
  decide +kernel
def t89210 : CertTree := (.branch false t126286 [(3,t126287),(6,t126288),(8,t126289)])
theorem t89210_ok : checkTreeNode 12 85 11 [1,5,10,0,9,8,0,2,0,4,3] [] [] t89210 = true := by
  dsimp only [t89210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126286_ok,t126287_ok,t126288_ok,t126289_ok]
  decide +kernel
def t89209 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t89209_ok : checkTreeNode 12 85 11 [1,5,0,0,9,8,0,2,0,4,3] [10] [] t89209 = true := by
  decide +kernel
def t89208 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89208_ok : checkTreeNode 12 85 11 [1,5,0,9,0,8,0,2,10,4,3] [] [] t89208 = true := by
  decide +kernel
def t89207 : CertTree := (.branch false t126282 [(2,t126283),(4,t126284),(8,t126285)])
theorem t89207_ok : checkTreeNode 12 85 11 [1,5,0,9,0,8,10,2,0,4,3] [] [] t89207 = true := by
  dsimp only [t89207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126282_ok,t126283_ok,t126284_ok,t126285_ok]
  decide +kernel
def t89206 : CertTree := (.branch false t126278 [(2,t126279),(6,t126280),(8,t126281)])
theorem t89206_ok : checkTreeNode 12 85 11 [1,5,0,9,10,8,0,2,0,4,3] [] [] t89206 = true := by
  dsimp only [t89206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126278_ok,t126279_ok,t126280_ok,t126281_ok]
  decide +kernel
def t89205 : CertTree := (.branch false t126274 [(4,t126275),(6,t126276),(8,t126277)])
theorem t89205_ok : checkTreeNode 12 85 11 [1,5,10,9,0,8,0,2,0,4,3] [] [] t89205 = true := by
  dsimp only [t89205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126274_ok,t126275_ok,t126276_ok,t126277_ok]
  decide +kernel
def t89204 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89204_ok : checkTreeNode 12 85 11 [1,5,0,9,0,8,0,2,0,4,3] [10] [] t89204 = true := by
  decide +kernel
def t89203 : CertTree := (.conflictDup 1 3 8 10)
theorem t89203_ok : checkTreeNode 12 85 11 [1,5,9,0,0,8,0,2,10,4,3] [] [] t89203 = true := by
  decide +kernel
def t89202 : CertTree := (.branch false t126270 [(3,t126271),(4,t126272),(8,t126273)])
theorem t89202_ok : checkTreeNode 12 85 11 [1,5,9,0,0,8,10,2,0,4,3] [] [] t89202 = true := by
  dsimp only [t89202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126270_ok,t126271_ok,t126272_ok,t126273_ok]
  decide +kernel
def t89201 : CertTree := (.branch false t126266 [(3,t126267),(6,t126268),(8,t126269)])
theorem t89201_ok : checkTreeNode 12 85 11 [1,5,9,0,10,8,0,2,0,4,3] [] [] t89201 = true := by
  dsimp only [t89201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126266_ok,t126267_ok,t126268_ok,t126269_ok]
  decide +kernel
def t89200 : CertTree := (.branch false t126262 [(4,t126263),(6,t126264),(8,t126265)])
theorem t89200_ok : checkTreeNode 12 85 11 [1,5,9,10,0,8,0,2,0,4,3] [] [] t89200 = true := by
  dsimp only [t89200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126262_ok,t126263_ok,t126264_ok,t126265_ok]
  decide +kernel
def t89199 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t89199_ok : checkTreeNode 12 85 11 [1,5,9,0,0,8,0,2,0,4,3] [10] [] t89199 = true := by
  decide +kernel
def t89198 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89198_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,9,2,10,4,3] [] [] t89198 = true := by
  decide +kernel
def t89197 : CertTree := (.advance 6 8 t126261)
theorem t89197_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,9,2,0,4,3] [] [] t89197 = true := by
  dsimp only [t89197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126261_ok]
  decide +kernel
def t89196 : CertTree := (.advance 6 8 t126260)
theorem t89196_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,9,2,0,4,3] [] [] t89196 = true := by
  dsimp only [t89196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126260_ok]
  decide +kernel
def t89195 : CertTree := (.advance 6 8 t126259)
theorem t89195_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,9,2,0,4,3] [] [] t89195 = true := by
  dsimp only [t89195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126259_ok]
  decide +kernel
def t89194 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89194_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,9,2,0,4,3] [10] [] t89194 = true := by
  decide +kernel
def t89193 : CertTree := (.conflictDup 4 6 8 11)
theorem t89193_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,0,2,10,4,3] [] [] t89193 = true := by
  decide +kernel
def t89192 : CertTree := (.branch false t126255 [(2,t126256),(3,t126257),(8,t126258)])
theorem t89192_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,10,2,0,4,3] [] [] t89192 = true := by
  dsimp only [t89192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126255_ok,t126256_ok,t126257_ok,t126258_ok]
  decide +kernel
def t89191 : CertTree := (.branch false t126251 [(2,t126252),(6,t126253),(8,t126254)])
theorem t89191_ok : checkTreeNode 12 85 11 [1,5,0,10,8,9,0,2,0,4,3] [] [] t89191 = true := by
  dsimp only [t89191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126251_ok,t126252_ok,t126253_ok,t126254_ok]
  decide +kernel
def t89190 : CertTree := (.branch false t126247 [(3,t126248),(6,t126249),(8,t126250)])
theorem t89190_ok : checkTreeNode 12 85 11 [1,5,10,0,8,9,0,2,0,4,3] [] [] t89190 = true := by
  dsimp only [t89190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126247_ok,t126248_ok,t126249_ok,t126250_ok]
  decide +kernel
def t89189 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t89189_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,0,2,0,4,3] [10] [] t89189 = true := by
  decide +kernel
def t89188 : CertTree := (.conflictDup 3 5 8 11)
theorem t89188_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,0,2,10,4,3] [] [] t89188 = true := by
  decide +kernel
def t89187 : CertTree := (.branch false t126243 [(2,t126244),(5,t126245),(8,t126246)])
theorem t89187_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,10,2,0,4,3] [] [] t89187 = true := by
  dsimp only [t89187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126243_ok,t126244_ok,t126245_ok,t126246_ok]
  decide +kernel
def t89186 : CertTree := (.branch false t126239 [(2,t126240),(6,t126241),(8,t126242)])
theorem t89186_ok : checkTreeNode 12 85 11 [1,5,0,9,8,10,0,2,0,4,3] [] [] t89186 = true := by
  dsimp only [t89186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126239_ok,t126240_ok,t126241_ok,t126242_ok]
  decide +kernel
def t89185 : CertTree := (.branch false t126235 [(5,t126236),(6,t126237),(8,t126238)])
theorem t89185_ok : checkTreeNode 12 85 11 [1,5,10,9,8,0,0,2,0,4,3] [] [] t89185 = true := by
  dsimp only [t89185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126235_ok,t126236_ok,t126237_ok,t126238_ok]
  decide +kernel
def t89184 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t89184_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,0,2,0,4,3] [10] [] t89184 = true := by
  decide +kernel
def t89183 : CertTree := (.conflictDup 1 3 8 10)
theorem t89183_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,0,2,10,4,3] [] [] t89183 = true := by
  decide +kernel
def t89182 : CertTree := (.branch false t126231 [(3,t126232),(5,t126233),(8,t126234)])
theorem t89182_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,10,2,0,4,3] [] [] t89182 = true := by
  dsimp only [t89182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126231_ok,t126232_ok,t126233_ok,t126234_ok]
  decide +kernel
def t89181 : CertTree := (.branch false t126227 [(3,t126228),(6,t126229),(8,t126230)])
theorem t89181_ok : checkTreeNode 12 85 11 [1,5,9,0,8,10,0,2,0,4,3] [] [] t89181 = true := by
  dsimp only [t89181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126227_ok,t126228_ok,t126229_ok,t126230_ok]
  decide +kernel
def t89180 : CertTree := (.branch false t126223 [(5,t126224),(6,t126225),(8,t126226)])
theorem t89180_ok : checkTreeNode 12 85 11 [1,5,9,10,8,0,0,2,0,4,3] [] [] t89180 = true := by
  dsimp only [t89180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126223_ok,t126224_ok,t126225_ok,t126226_ok]
  decide +kernel
def t89179 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t89179_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,0,2,0,4,3] [10] [] t89179 = true := by
  decide +kernel
def t53132 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t53132_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,8,2,9,4,3] [] [] t53132 = true := by
  decide +kernel
def t53131 : CertTree := (.advance 6 8 t89222)
theorem t53131_ok : checkTreeNode 12 85 10 [1,5,0,0,0,9,8,2,0,4,3] [] [] t53131 = true := by
  dsimp only [t53131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89222_ok]
  decide +kernel
def t53130 : CertTree := (.advance 6 8 t89221)
theorem t53130_ok : checkTreeNode 12 85 10 [1,5,0,0,9,0,8,2,0,4,3] [] [] t53130 = true := by
  dsimp only [t53130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89221_ok]
  decide +kernel
def t53129 : CertTree := (.advance 6 8 t89220)
theorem t53129_ok : checkTreeNode 12 85 10 [1,5,0,9,0,0,8,2,0,4,3] [] [] t53129 = true := by
  dsimp only [t53129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89220_ok]
  decide +kernel
def t53128 : CertTree := (.advance 6 8 t89219)
theorem t53128_ok : checkTreeNode 12 85 10 [1,5,9,0,0,0,8,2,0,4,3] [] [] t53128 = true := by
  dsimp only [t53128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89219_ok]
  decide +kernel
def t53127 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t53127_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,8,2,0,4,3] [9] [] t53127 = true := by
  decide +kernel
def t53126 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t53126_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,0,2,9,4,3] [] [] t53126 = true := by
  decide +kernel
def t53125 : CertTree := (.branch false t89214 [(2,t89215),(3,t89216),(4,t89217),(8,t89218)])
theorem t53125_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,9,2,0,4,3] [] [] t53125 = true := by
  dsimp only [t53125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89214_ok,t89215_ok,t89216_ok,t89217_ok,t89218_ok]
  decide +kernel
def t53124 : CertTree := (.branch false t89209 [(2,t89210),(3,t89211),(6,t89212),(8,t89213)])
theorem t53124_ok : checkTreeNode 12 85 10 [1,5,0,0,9,8,0,2,0,4,3] [] [] t53124 = true := by
  dsimp only [t53124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89209_ok,t89210_ok,t89211_ok,t89212_ok,t89213_ok]
  decide +kernel
def t53123 : CertTree := (.branch false t89204 [(2,t89205),(4,t89206),(6,t89207),(8,t89208)])
theorem t53123_ok : checkTreeNode 12 85 10 [1,5,0,9,0,8,0,2,0,4,3] [] [] t53123 = true := by
  dsimp only [t53123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89204_ok,t89205_ok,t89206_ok,t89207_ok,t89208_ok]
  decide +kernel
def t53122 : CertTree := (.branch false t89199 [(3,t89200),(4,t89201),(6,t89202),(8,t89203)])
theorem t53122_ok : checkTreeNode 12 85 10 [1,5,9,0,0,8,0,2,0,4,3] [] [] t53122 = true := by
  dsimp only [t53122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89199_ok,t89200_ok,t89201_ok,t89202_ok,t89203_ok]
  decide +kernel
def t53121 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t53121_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,0,2,0,4,3] [9] [] t53121 = true := by
  decide +kernel
def t53120 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t53120_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,0,2,9,4,3] [] [] t53120 = true := by
  decide +kernel
def t53119 : CertTree := (.branch false t89194 [(2,t89195),(3,t89196),(5,t89197),(8,t89198)])
theorem t53119_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,9,2,0,4,3] [] [] t53119 = true := by
  dsimp only [t53119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89194_ok,t89195_ok,t89196_ok,t89197_ok,t89198_ok]
  decide +kernel
def t53118 : CertTree := (.branch false t89189 [(2,t89190),(3,t89191),(6,t89192),(8,t89193)])
theorem t53118_ok : checkTreeNode 12 85 10 [1,5,0,0,8,9,0,2,0,4,3] [] [] t53118 = true := by
  dsimp only [t53118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89189_ok,t89190_ok,t89191_ok,t89192_ok,t89193_ok]
  decide +kernel
def t53117 : CertTree := (.branch false t89184 [(2,t89185),(5,t89186),(6,t89187),(8,t89188)])
theorem t53117_ok : checkTreeNode 12 85 10 [1,5,0,9,8,0,0,2,0,4,3] [] [] t53117 = true := by
  dsimp only [t53117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89184_ok,t89185_ok,t89186_ok,t89187_ok,t89188_ok]
  decide +kernel
def t53116 : CertTree := (.branch false t89179 [(3,t89180),(5,t89181),(6,t89182),(8,t89183)])
theorem t53116_ok : checkTreeNode 12 85 10 [1,5,9,0,8,0,0,2,0,4,3] [] [] t53116 = true := by
  dsimp only [t53116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89179_ok,t89180_ok,t89181_ok,t89182_ok,t89183_ok]
  decide +kernel
def t53115 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t53115_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,0,2,0,4,3] [9] [] t53115 = true := by
  decide +kernel
def t29047 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t29047_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,0,0,2,5] [8] [] t29047 = true := by
  decide +kernel
def t28172 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t28172_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,0,2,8,4,3] [] [] t28172 = true := by
  decide +kernel
def t28171 : CertTree := (.branch false t53127 [(2,t53128),(3,t53129),(4,t53130),(5,t53131),(8,t53132)])
theorem t28171_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,8,2,0,4,3] [] [] t28171 = true := by
  dsimp only [t28171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53127_ok,t53128_ok,t53129_ok,t53130_ok,t53131_ok,t53132_ok]
  decide +kernel
def t28170 : CertTree := (.branch false t53121 [(2,t53122),(3,t53123),(4,t53124),(6,t53125),(8,t53126)])
theorem t28170_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,0,2,0,4,3] [] [] t28170 = true := by
  dsimp only [t28170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53121_ok,t53122_ok,t53123_ok,t53124_ok,t53125_ok,t53126_ok]
  decide +kernel
def t28169 : CertTree := (.branch false t53115 [(2,t53116),(3,t53117),(5,t53118),(6,t53119),(8,t53120)])
theorem t28169_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,0,2,0,4,3] [] [] t28169 = true := by
  dsimp only [t28169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53115_ok,t53116_ok,t53117_ok,t53118_ok,t53119_ok,t53120_ok]
  decide +kernel
end Pure12L85
