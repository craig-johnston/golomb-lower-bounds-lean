import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229101 : CertTree := (.conflictDup 1 4 6 10)
theorem t229101_ok : checkTreeNode 11 72 17 [1,8,3,16,5,10,7,14,4,2] [13] [] t229101 = true := by
  decide +kernel
def t229100 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229100_ok : checkTreeNode 11 72 17 [1,8,3,0,5,10,7,14,4,2] [16,13] [] t229100 = true := by
  decide +kernel
def t226936 : CertTree := (.conflictDup 2 5 6 10)
theorem t226936_ok : checkTreeNode 11 72 16 [1,8,3,15,5,13,7,10,4,2] [] [] t226936 = true := by
  decide +kernel
def t226935 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226935_ok : checkTreeNode 11 72 16 [1,8,3,0,5,13,7,10,4,2] [15] [] t226935 = true := by
  decide +kernel
def t226934 : CertTree := (.branch false t229100 [(3,t229101)])
theorem t226934_ok : checkTreeNode 11 72 16 [1,8,3,0,5,10,7,14,4,2] [13] [] t226934 = true := by
  dsimp only [t226934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229100_ok,t229101_ok]
  decide +kernel
def t226933 : CertTree := (.conflictDup 2 4 7 10)
theorem t226933_ok : checkTreeNode 11 72 16 [1,7,3,15,5,9,13,12,4,2] [] [] t226933 = true := by
  decide +kernel
def t226932 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226932_ok : checkTreeNode 11 72 16 [1,7,3,0,5,9,13,12,4,2] [15] [] t226932 = true := by
  decide +kernel
def t226931 : CertTree := (.conflictDup 0 5 6 10)
theorem t226931_ok : checkTreeNode 11 72 16 [1,7,3,15,5,9,12,13,4,2] [] [] t226931 = true := by
  decide +kernel
def t226930 : CertTree := (.dual 1 [] [])
theorem t226930_ok : checkTreeNode 11 72 16 [1,7,3,0,5,9,12,13,4,2] [15] [] t226930 = true := by
  decide +kernel
def t226929 : CertTree := (.conflictDup 4 6 7 10)
theorem t226929_ok : checkTreeNode 11 72 16 [1,10,3,5,12,9,7,15,4,2] [] [] t226929 = true := by
  decide +kernel
def t226928 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226928_ok : checkTreeNode 11 72 16 [1,10,3,5,12,9,7,0,4,2] [15] [] t226928 = true := by
  decide +kernel
def t222774 : CertTree := (.branch false t226935 [(3,t226936)])
theorem t222774_ok : checkTreeNode 11 72 15 [1,8,3,0,5,13,7,10,4,2] [] [] t222774 = true := by
  dsimp only [t222774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226935_ok,t226936_ok]
  decide +kernel
def t222773 : CertTree := (.conflictDup 3 5 7 9)
theorem t222773_ok : checkTreeNode 11 72 15 [1,8,3,13,5,10,7,14,4,2] [] [] t222773 = true := by
  decide +kernel
def t222772 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222772_ok : checkTreeNode 11 72 15 [1,8,3,13,5,10,7,0,4,2] [14] [] t222772 = true := by
  decide +kernel
def t222771 : CertTree := (.advance 4 6 t226934)
theorem t222771_ok : checkTreeNode 11 72 15 [1,8,3,0,5,10,7,14,4,2] [13] [] t222771 = true := by
  dsimp only [t222771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226934_ok]
  decide +kernel
def t222770 : CertTree := (.conflictDup 2 4 5 7)
theorem t222770_ok : checkTreeNode 11 72 15 [1,8,3,14,5,10,7,0,4,2] [13] [] t222770 = true := by
  decide +kernel
def t222769 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222769_ok : checkTreeNode 11 72 15 [1,8,3,0,5,10,7,0,4,2] [14,13] [] t222769 = true := by
  decide +kernel
def t222768 : CertTree := (.conflictDup 2 5 7 9)
theorem t222768_ok : checkTreeNode 11 72 15 [1,8,3,10,5,0,7,14,4,2] [] [] t222768 = true := by
  decide +kernel
def t222767 : CertTree := (.conflictDup 1 4 5 7)
theorem t222767_ok : checkTreeNode 11 72 15 [1,8,3,10,5,14,7,0,4,2] [] [] t222767 = true := by
  decide +kernel
def t222766 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t222766_ok : checkTreeNode 11 72 15 [1,8,3,10,5,0,7,0,4,2] [14] [] t222766 = true := by
  decide +kernel
def t222765 : CertTree := (.branch false t226932 [(3,t226933)])
theorem t222765_ok : checkTreeNode 11 72 15 [1,7,3,0,5,9,13,12,4,2] [] [] t222765 = true := by
  dsimp only [t222765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226932_ok,t226933_ok]
  decide +kernel
def t222764 : CertTree := (.branch false t226930 [(3,t226931)])
theorem t222764_ok : checkTreeNode 11 72 15 [1,7,3,0,5,9,12,13,4,2] [] [] t222764 = true := by
  dsimp only [t222764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226930_ok,t226931_ok]
  decide +kernel
def t222763 : CertTree := (.branch false t226928 [(7,t226929)])
theorem t222763_ok : checkTreeNode 11 72 15 [1,10,3,5,12,9,7,0,4,2] [] [] t222763 = true := by
  dsimp only [t222763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226928_ok,t226929_ok]
  decide +kernel
def t213044 : CertTree := (.advance 7 9 t222774)
theorem t213044_ok : checkTreeNode 11 72 14 [1,8,3,0,5,13,7,10,4,2] [] [] t213044 = true := by
  dsimp only [t213044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222774_ok]
  decide +kernel
def t213043 : CertTree := (.conflictDup 2 4 7 10)
theorem t213043_ok : checkTreeNode 11 72 14 [1,8,3,13,5,0,7,10,4,2] [] [] t213043 = true := by
  decide +kernel
def t213042 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t213042_ok : checkTreeNode 11 72 14 [1,8,3,0,5,0,7,10,4,2] [13] [] t213042 = true := by
  decide +kernel
def t213041 : CertTree := (.conflictDup 5 7 7 9)
theorem t213041_ok : checkTreeNode 11 72 14 [1,8,3,0,5,10,7,13,4,2] [] [] t213041 = true := by
  decide +kernel
def t213040 : CertTree := (.branch false t222772 [(7,t222773)])
theorem t213040_ok : checkTreeNode 11 72 14 [1,8,3,13,5,10,7,0,4,2] [] [] t213040 = true := by
  dsimp only [t213040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222772_ok,t222773_ok]
  decide +kernel
def t213039 : CertTree := (.branch false t222769 [(3,t222770),(7,t222771)])
theorem t213039_ok : checkTreeNode 11 72 14 [1,8,3,0,5,10,7,0,4,2] [13] [] t213039 = true := by
  dsimp only [t213039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222769_ok,t222770_ok,t222771_ok]
  decide +kernel
def t213038 : CertTree := (.branch false t222766 [(5,t222767),(7,t222768)])
theorem t213038_ok : checkTreeNode 11 72 14 [1,8,3,10,5,0,7,0,4,2] [] [] t213038 = true := by
  dsimp only [t213038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222766_ok,t222767_ok,t222768_ok]
  decide +kernel
def t213037 : CertTree := (.conflictDup 4 6 7 10)
theorem t213037_ok : checkTreeNode 11 72 14 [1,7,3,0,5,13,9,12,4,2] [] [] t213037 = true := by
  decide +kernel
def t213036 : CertTree := (.conflictDup 3 5 7 10)
theorem t213036_ok : checkTreeNode 11 72 14 [1,7,3,13,5,0,9,12,4,2] [] [] t213036 = true := by
  decide +kernel
def t213035 : CertTree := (.dual 2 [(1,p 0x18c6122106)] [])
theorem t213035_ok : checkTreeNode 11 72 14 [1,7,3,0,5,0,9,12,4,2] [13] [] t213035 = true := by
  decide +kernel
def t213034 : CertTree := (.conflictDup 4 6 7 9)
theorem t213034_ok : checkTreeNode 11 72 14 [1,7,3,0,5,12,9,13,4,2] [] [] t213034 = true := by
  decide +kernel
def t213033 : CertTree := (.conflictDup 2 5 5 7)
theorem t213033_ok : checkTreeNode 11 72 14 [1,7,3,13,5,12,9,0,4,2] [] [] t213033 = true := by
  decide +kernel
def t213032 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t213032_ok : checkTreeNode 11 72 14 [1,7,3,0,5,12,9,0,4,2] [13] [] t213032 = true := by
  decide +kernel
def t213031 : CertTree := (.conflictDup 3 5 7 9)
theorem t213031_ok : checkTreeNode 11 72 14 [1,7,3,12,5,0,9,13,4,2] [] [] t213031 = true := by
  decide +kernel
def t213030 : CertTree := (.conflictDup 1 4 5 7)
theorem t213030_ok : checkTreeNode 11 72 14 [1,7,3,12,5,13,9,0,4,2] [] [] t213030 = true := by
  decide +kernel
def t213029 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t213029_ok : checkTreeNode 11 72 14 [1,7,3,12,5,0,9,0,4,2] [13] [] t213029 = true := by
  decide +kernel
def t213028 : CertTree := (.advance 4 6 t222765)
theorem t213028_ok : checkTreeNode 11 72 14 [1,7,3,0,5,9,13,12,4,2] [] [] t213028 = true := by
  dsimp only [t213028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222765_ok]
  decide +kernel
def t213027 : CertTree := (.conflictDup 3 5 7 10)
theorem t213027_ok : checkTreeNode 11 72 14 [1,7,3,13,5,9,0,12,4,2] [] [] t213027 = true := by
  decide +kernel
def t213026 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t213026_ok : checkTreeNode 11 72 14 [1,7,3,0,5,9,0,12,4,2] [13] [] t213026 = true := by
  decide +kernel
def t213025 : CertTree := (.advance 4 6 t222764)
theorem t213025_ok : checkTreeNode 11 72 14 [1,7,3,0,5,9,12,13,4,2] [] [] t213025 = true := by
  dsimp only [t213025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222764_ok]
  decide +kernel
def t213024 : CertTree := (.conflictDup 2 5 5 7)
theorem t213024_ok : checkTreeNode 11 72 14 [1,7,3,13,5,9,12,0,4,2] [] [] t213024 = true := by
  decide +kernel
def t213023 : CertTree := (.dual 4 [(1,p 0x2508162906),(2,p 0x4210)] [])
theorem t213023_ok : checkTreeNode 11 72 14 [1,7,3,0,5,9,12,0,4,2] [13] [] t213023 = true := by
  decide +kernel
def t213022 : CertTree := (.advance 0 3 t222763)
theorem t213022_ok : checkTreeNode 11 72 14 [1,10,3,5,12,9,7,0,4,2] [] [] t213022 = true := by
  dsimp only [t213022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222763_ok]
  decide +kernel
def t193907 : CertTree := (.branch false t213042 [(3,t213043),(5,t213044)])
theorem t193907_ok : checkTreeNode 11 72 13 [1,8,3,0,5,0,7,10,4,2] [] [] t193907 = true := by
  dsimp only [t193907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213042_ok,t213043_ok,t213044_ok]
  decide +kernel
def t193906 : CertTree := (.branch false t213039 [(3,t213040),(7,t213041)])
theorem t193906_ok : checkTreeNode 11 72 13 [1,8,3,0,5,10,7,0,4,2] [] [] t193906 = true := by
  dsimp only [t193906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213039_ok,t213040_ok,t213041_ok]
  decide +kernel
def t193905 : CertTree := (.advance 2 4 t213038)
theorem t193905_ok : checkTreeNode 11 72 13 [1,8,3,10,5,0,7,0,4,2] [] [] t193905 = true := by
  dsimp only [t193905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213038_ok]
  decide +kernel
def t193904 : CertTree := (.branch false t213035 [(3,t213036),(5,t213037)])
theorem t193904_ok : checkTreeNode 11 72 13 [1,7,3,0,5,0,9,12,4,2] [] [] t193904 = true := by
  dsimp only [t193904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213035_ok,t213036_ok,t213037_ok]
  decide +kernel
def t193903 : CertTree := (.branch false t213032 [(3,t213033),(7,t213034)])
theorem t193903_ok : checkTreeNode 11 72 13 [1,7,3,0,5,12,9,0,4,2] [] [] t193903 = true := by
  dsimp only [t193903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213032_ok,t213033_ok,t213034_ok]
  decide +kernel
def t193902 : CertTree := (.branch false t213029 [(5,t213030),(7,t213031)])
theorem t193902_ok : checkTreeNode 11 72 13 [1,7,3,12,5,0,9,0,4,2] [] [] t193902 = true := by
  dsimp only [t193902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213029_ok,t213030_ok,t213031_ok]
  decide +kernel
def t193901 : CertTree := (.dual 2 [(1,p 0x4a1018c6122106)] [])
theorem t193901_ok : checkTreeNode 11 72 13 [1,7,3,0,5,0,9,0,4,2] [12] [] t193901 = true := by
  decide +kernel
def t193900 : CertTree := (.branch false t213026 [(3,t213027),(6,t213028)])
theorem t193900_ok : checkTreeNode 11 72 13 [1,7,3,0,5,9,0,12,4,2] [] [] t193900 = true := by
  dsimp only [t193900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213026_ok,t213027_ok,t213028_ok]
  decide +kernel
def t193899 : CertTree := (.branch false t213023 [(3,t213024),(7,t213025)])
theorem t193899_ok : checkTreeNode 11 72 13 [1,7,3,0,5,9,12,0,4,2] [] [] t193899 = true := by
  dsimp only [t193899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213023_ok,t213024_ok,t213025_ok]
  decide +kernel
def t193898 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t193898_ok : checkTreeNode 11 72 13 [1,7,3,12,5,9,0,0,4,2] [] [] t193898 = true := by
  decide +kernel
def t193897 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t193897_ok : checkTreeNode 11 72 13 [1,7,3,0,5,9,0,0,4,2] [12] [] t193897 = true := by
  decide +kernel
def t193896 : CertTree := (.conflictDup 4 6 6 10)
theorem t193896_ok : checkTreeNode 11 72 13 [1,0,3,5,12,10,9,7,4,2] [] [] t193896 = true := by
  decide +kernel
def t193895 : CertTree := (.conflictDup 0 2 7 10)
theorem t193895_ok : checkTreeNode 11 72 13 [1,12,3,5,0,10,9,7,4,2] [] [] t193895 = true := by
  decide +kernel
def t193894 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193894_ok : checkTreeNode 11 72 13 [1,0,3,5,0,10,9,7,4,2] [12] [] t193894 = true := by
  decide +kernel
def t193893 : CertTree := (.conflictDup 4 6 6 10)
theorem t193893_ok : checkTreeNode 11 72 13 [1,0,3,5,10,12,9,7,4,2] [] [] t193893 = true := by
  decide +kernel
def t193892 : CertTree := (.conflictDup 0 2 7 10)
theorem t193892_ok : checkTreeNode 11 72 13 [1,12,3,5,10,0,9,7,4,2] [] [] t193892 = true := by
  decide +kernel
def t193891 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t193891_ok : checkTreeNode 11 72 13 [1,0,3,5,10,0,9,7,4,2] [12] [] t193891 = true := by
  decide +kernel
def t193890 : CertTree := (.conflictDup 4 6 6 9)
theorem t193890_ok : checkTreeNode 11 72 13 [1,0,3,5,12,9,10,7,4,2] [] [] t193890 = true := by
  decide +kernel
def t193889 : CertTree := (.conflictDup 0 2 7 10)
theorem t193889_ok : checkTreeNode 11 72 13 [1,12,3,5,0,9,10,7,4,2] [] [] t193889 = true := by
  decide +kernel
def t193888 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193888_ok : checkTreeNode 11 72 13 [1,0,3,5,0,9,10,7,4,2] [12] [] t193888 = true := by
  decide +kernel
def t193887 : CertTree := (.conflictDup 4 6 6 8)
theorem t193887_ok : checkTreeNode 11 72 13 [1,0,3,5,10,9,12,7,4,2] [] [] t193887 = true := by
  decide +kernel
def t193886 : CertTree := (.conflictDup 0 2 7 10)
theorem t193886_ok : checkTreeNode 11 72 13 [1,12,3,5,10,9,0,7,4,2] [] [] t193886 = true := by
  decide +kernel
def t193885 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t193885_ok : checkTreeNode 11 72 13 [1,0,3,5,10,9,0,7,4,2] [12] [] t193885 = true := by
  decide +kernel
def t193884 : CertTree := (.conflictDup 4 6 6 8)
theorem t193884_ok : checkTreeNode 11 72 13 [1,0,3,5,9,10,12,7,4,2] [] [] t193884 = true := by
  decide +kernel
def t193883 : CertTree := (.conflictDup 0 2 7 10)
theorem t193883_ok : checkTreeNode 11 72 13 [1,12,3,5,9,10,0,7,4,2] [] [] t193883 = true := by
  decide +kernel
def t193882 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t193882_ok : checkTreeNode 11 72 13 [1,0,3,5,9,10,0,7,4,2] [12] [] t193882 = true := by
  decide +kernel
def t193881 : CertTree := (.conflictDup 1 4 7 10)
theorem t193881_ok : checkTreeNode 11 72 13 [1,10,3,5,0,9,7,12,4,2] [] [] t193881 = true := by
  decide +kernel
def t193880 : CertTree := (.advance 1 3 t213022)
theorem t193880_ok : checkTreeNode 11 72 13 [1,10,3,5,12,9,7,0,4,2] [] [] t193880 = true := by
  dsimp only [t193880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213022_ok]
  decide +kernel
def t193879 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t193879_ok : checkTreeNode 11 72 13 [1,10,3,5,0,9,7,0,4,2] [12] [] t193879 = true := by
  decide +kernel
def t193878 : CertTree := (.conflictDup 1 4 7 10)
theorem t193878_ok : checkTreeNode 11 72 13 [1,10,3,5,0,7,9,12,4,2] [] [] t193878 = true := by
  decide +kernel
def t193877 : CertTree := (.conflictDup 0 4 4 6)
theorem t193877_ok : checkTreeNode 11 72 13 [1,10,3,5,12,7,9,0,4,2] [] [] t193877 = true := by
  decide +kernel
def t193876 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t193876_ok : checkTreeNode 11 72 13 [1,10,3,5,0,7,9,0,4,2] [12] [] t193876 = true := by
  decide +kernel
def t164907 : CertTree := (.advance 0 3 t193907)
theorem t164907_ok : checkTreeNode 11 72 12 [1,8,3,0,5,0,7,10,4,2] [] [] t164907 = true := by
  dsimp only [t164907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193907_ok]
  decide +kernel
def t164906 : CertTree := (.advance 0 3 t193906)
theorem t164906_ok : checkTreeNode 11 72 12 [1,8,3,0,5,10,7,0,4,2] [] [] t164906 = true := by
  dsimp only [t164906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193906_ok]
  decide +kernel
def t164905 : CertTree := (.advance 0 3 t193905)
theorem t164905_ok : checkTreeNode 11 72 12 [1,8,3,10,5,0,7,0,4,2] [] [] t164905 = true := by
  dsimp only [t164905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193905_ok]
  decide +kernel
def t164904 : CertTree := (.conflictDup 5 7 7 10)
theorem t164904_ok : checkTreeNode 11 72 12 [1,0,3,7,5,9,8,11,4,2] [] [] t164904 = true := by
  decide +kernel
def t164903 : CertTree := (.conflictDup 0 4 4 7)
theorem t164903_ok : checkTreeNode 11 72 12 [1,11,3,7,5,9,8,0,4,2] [] [] t164903 = true := by
  decide +kernel
def t164902 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164902_ok : checkTreeNode 11 72 12 [1,0,3,7,5,9,8,0,4,2] [11] [] t164902 = true := by
  decide +kernel
def t164901 : CertTree := (.conflictDup 5 7 7 10)
theorem t164901_ok : checkTreeNode 11 72 12 [1,0,3,7,5,8,9,11,4,2] [] [] t164901 = true := by
  decide +kernel
def t164900 : CertTree := (.conflictDup 0 4 4 7)
theorem t164900_ok : checkTreeNode 11 72 12 [1,11,3,7,5,8,9,0,4,2] [] [] t164900 = true := by
  decide +kernel
def t164899 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164899_ok : checkTreeNode 11 72 12 [1,0,3,7,5,8,9,0,4,2] [11] [] t164899 = true := by
  decide +kernel
def t164898 : CertTree := (.branch false t193901 [(3,t193902),(5,t193903),(7,t193904)])
theorem t164898_ok : checkTreeNode 11 72 12 [1,7,3,0,5,0,9,0,4,2] [] [] t164898 = true := by
  dsimp only [t164898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193901_ok,t193902_ok,t193903_ok,t193904_ok]
  decide +kernel
def t164897 : CertTree := (.branch false t193897 [(3,t193898),(6,t193899),(7,t193900)])
theorem t164897_ok : checkTreeNode 11 72 12 [1,7,3,0,5,9,0,0,4,2] [] [] t164897 = true := by
  dsimp only [t164897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193897_ok,t193898_ok,t193899_ok,t193900_ok]
  decide +kernel
def t164896 : CertTree := (.branch false t193894 [(1,t193895),(4,t193896)])
theorem t164896_ok : checkTreeNode 11 72 12 [1,0,3,5,0,10,9,7,4,2] [] [] t164896 = true := by
  dsimp only [t164896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193894_ok,t193895_ok,t193896_ok]
  decide +kernel
def t164895 : CertTree := (.branch false t193891 [(1,t193892),(5,t193893)])
theorem t164895_ok : checkTreeNode 11 72 12 [1,0,3,5,10,0,9,7,4,2] [] [] t164895 = true := by
  dsimp only [t164895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193891_ok,t193892_ok,t193893_ok]
  decide +kernel
def t164894 : CertTree := (.branch false t193888 [(1,t193889),(4,t193890)])
theorem t164894_ok : checkTreeNode 11 72 12 [1,0,3,5,0,9,10,7,4,2] [] [] t164894 = true := by
  dsimp only [t164894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193888_ok,t193889_ok,t193890_ok]
  decide +kernel
def t164893 : CertTree := (.branch false t193885 [(1,t193886),(6,t193887)])
theorem t164893_ok : checkTreeNode 11 72 12 [1,0,3,5,10,9,0,7,4,2] [] [] t164893 = true := by
  dsimp only [t164893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193885_ok,t193886_ok,t193887_ok]
  decide +kernel
def t164892 : CertTree := (.branch false t193882 [(1,t193883),(6,t193884)])
theorem t164892_ok : checkTreeNode 11 72 12 [1,0,3,5,9,10,0,7,4,2] [] [] t164892 = true := by
  dsimp only [t164892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193882_ok,t193883_ok,t193884_ok]
  decide +kernel
def t164891 : CertTree := (.conflictDup 3 5 6 8)
theorem t164891_ok : checkTreeNode 11 72 12 [1,0,3,5,11,10,7,9,4,2] [] [] t164891 = true := by
  decide +kernel
def t164890 : CertTree := (.conflictDup 0 3 7 10)
theorem t164890_ok : checkTreeNode 11 72 12 [1,11,3,5,0,10,7,9,4,2] [] [] t164890 = true := by
  decide +kernel
def t164889 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164889_ok : checkTreeNode 11 72 12 [1,0,3,5,0,10,7,9,4,2] [11] [] t164889 = true := by
  decide +kernel
def t164888 : CertTree := (.conflictDup 3 5 7 9)
theorem t164888_ok : checkTreeNode 11 72 12 [1,0,3,5,10,9,7,11,4,2] [] [] t164888 = true := by
  decide +kernel
def t164887 : CertTree := (.conflictDup 1 4 4 6)
theorem t164887_ok : checkTreeNode 11 72 12 [1,11,3,5,10,9,7,0,4,2] [] [] t164887 = true := by
  decide +kernel
def t164886 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164886_ok : checkTreeNode 11 72 12 [1,0,3,5,10,9,7,0,4,2] [11] [] t164886 = true := by
  decide +kernel
def t164885 : CertTree := (.branch false t193879 [(4,t193880),(7,t193881)])
theorem t164885_ok : checkTreeNode 11 72 12 [1,10,3,5,0,9,7,0,4,2] [] [] t164885 = true := by
  dsimp only [t164885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193879_ok,t193880_ok,t193881_ok]
  decide +kernel
def t164884 : CertTree := (.conflictDup 1 4 7 10)
theorem t164884_ok : checkTreeNode 11 72 12 [1,9,3,5,0,0,7,11,4,2] [] [] t164884 = true := by
  decide +kernel
def t164883 : CertTree := (.conflictDup 0 4 5 7)
theorem t164883_ok : checkTreeNode 11 72 12 [1,9,3,5,0,11,7,0,4,2] [] [] t164883 = true := by
  decide +kernel
def t164882 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t164882_ok : checkTreeNode 11 72 12 [1,9,3,5,11,0,7,0,4,2] [] [] t164882 = true := by
  decide +kernel
def t164881 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t164881_ok : checkTreeNode 11 72 12 [1,9,3,5,0,0,7,0,4,2] [11] [] t164881 = true := by
  decide +kernel
def t164880 : CertTree := (.conflictDup 3 6 6 9)
theorem t164880_ok : checkTreeNode 11 72 12 [1,0,3,5,11,7,10,9,4,2] [] [] t164880 = true := by
  decide +kernel
def t164879 : CertTree := (.conflictDup 0 3 7 10)
theorem t164879_ok : checkTreeNode 11 72 12 [1,11,3,5,0,7,10,9,4,2] [] [] t164879 = true := by
  decide +kernel
def t164878 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164878_ok : checkTreeNode 11 72 12 [1,0,3,5,0,7,10,9,4,2] [11] [] t164878 = true := by
  decide +kernel
def t164877 : CertTree := (.conflictDup 4 6 7 10)
theorem t164877_ok : checkTreeNode 11 72 12 [1,0,3,5,10,7,9,11,4,2] [] [] t164877 = true := by
  decide +kernel
def t164876 : CertTree := (.conflictDup 0 3 3 5)
theorem t164876_ok : checkTreeNode 11 72 12 [1,11,3,5,10,7,9,0,4,2] [] [] t164876 = true := by
  decide +kernel
def t164875 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164875_ok : checkTreeNode 11 72 12 [1,0,3,5,10,7,9,0,4,2] [11] [] t164875 = true := by
  decide +kernel
def t164874 : CertTree := (.branch false t193876 [(4,t193877),(7,t193878)])
theorem t164874_ok : checkTreeNode 11 72 12 [1,10,3,5,0,7,9,0,4,2] [] [] t164874 = true := by
  dsimp only [t164874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193876_ok,t193877_ok,t193878_ok]
  decide +kernel
def t164873 : CertTree := (.conflictDup 1 4 7 10)
theorem t164873_ok : checkTreeNode 11 72 12 [1,9,3,5,0,7,0,11,4,2] [] [] t164873 = true := by
  decide +kernel
def t164872 : CertTree := (.conflictDup 0 4 5 7)
theorem t164872_ok : checkTreeNode 11 72 12 [1,9,3,5,0,7,11,0,4,2] [] [] t164872 = true := by
  decide +kernel
def t164871 : CertTree := (.conflictDup 0 4 4 6)
theorem t164871_ok : checkTreeNode 11 72 12 [1,9,3,5,11,7,0,0,4,2] [] [] t164871 = true := by
  decide +kernel
def t164870 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t164870_ok : checkTreeNode 11 72 12 [1,9,3,5,0,7,0,0,4,2] [11] [] t164870 = true := by
  decide +kernel
def t164869 : CertTree := (.conflictDup 3 6 6 9)
theorem t164869_ok : checkTreeNode 11 72 12 [1,0,3,5,7,11,9,10,4,2] [] [] t164869 = true := by
  decide +kernel
def t164868 : CertTree := (.conflictDup 1 3 7 9)
theorem t164868_ok : checkTreeNode 11 72 12 [1,11,3,5,7,0,9,10,4,2] [] [] t164868 = true := by
  decide +kernel
def t164867 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t164867_ok : checkTreeNode 11 72 12 [1,0,3,5,7,0,9,10,4,2] [11] [] t164867 = true := by
  decide +kernel
def t164866 : CertTree := (.conflictDup 4 6 7 10)
theorem t164866_ok : checkTreeNode 11 72 12 [1,0,3,5,7,10,9,11,4,2] [] [] t164866 = true := by
  decide +kernel
def t164865 : CertTree := (.conflictDup 1 4 5 7)
theorem t164865_ok : checkTreeNode 11 72 12 [1,11,3,5,7,10,9,0,4,2] [] [] t164865 = true := by
  decide +kernel
def t164864 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164864_ok : checkTreeNode 11 72 12 [1,0,3,5,7,10,9,0,4,2] [11] [] t164864 = true := by
  decide +kernel
def t164863 : CertTree := (.conflictDup 2 5 7 9)
theorem t164863_ok : checkTreeNode 11 72 12 [1,0,3,5,7,9,10,11,4,2] [] [] t164863 = true := by
  decide +kernel
def t164862 : CertTree := (.conflictDup 1 4 5 7)
theorem t164862_ok : checkTreeNode 11 72 12 [1,11,3,5,7,9,10,0,4,2] [] [] t164862 = true := by
  decide +kernel
def t164861 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164861_ok : checkTreeNode 11 72 12 [1,0,3,5,7,9,10,0,4,2] [11] [] t164861 = true := by
  decide +kernel
def t128302 : CertTree := (.conflictDup 2 4 7 10)
theorem t128302_ok : checkTreeNode 11 72 11 [1,0,3,10,5,9,8,7,4,2] [] [] t128302 = true := by
  decide +kernel
def t128301 : CertTree := (.conflictDup 1 3 7 10)
theorem t128301_ok : checkTreeNode 11 72 11 [1,10,3,0,5,9,8,7,4,2] [] [] t128301 = true := by
  decide +kernel
def t128300 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t128300_ok : checkTreeNode 11 72 11 [1,0,3,0,5,9,8,7,4,2] [10] [] t128300 = true := by
  decide +kernel
def t128299 : CertTree := (.conflictDup 4 6 6 8)
theorem t128299_ok : checkTreeNode 11 72 11 [1,0,3,9,5,10,8,7,4,2] [] [] t128299 = true := by
  decide +kernel
def t128298 : CertTree := (.conflictDup 1 3 7 10)
theorem t128298_ok : checkTreeNode 11 72 11 [1,10,3,9,5,0,8,7,4,2] [] [] t128298 = true := by
  decide +kernel
def t128297 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128297_ok : checkTreeNode 11 72 11 [1,0,3,9,5,0,8,7,4,2] [10] [] t128297 = true := by
  decide +kernel
def t128296 : CertTree := (.conflictDup 3 5 7 9)
theorem t128296_ok : checkTreeNode 11 72 11 [1,0,3,9,5,8,7,10,4,2] [] [] t128296 = true := by
  decide +kernel
def t128295 : CertTree := (.conflictDup 1 3 4 6)
theorem t128295_ok : checkTreeNode 11 72 11 [1,10,3,9,5,8,7,0,4,2] [] [] t128295 = true := by
  decide +kernel
def t128294 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t128294_ok : checkTreeNode 11 72 11 [1,0,3,9,5,8,7,0,4,2] [10] [] t128294 = true := by
  decide +kernel
def t128293 : CertTree := (.advance 1 3 t164907)
theorem t128293_ok : checkTreeNode 11 72 11 [1,8,3,0,5,0,7,10,4,2] [] [] t128293 = true := by
  dsimp only [t128293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164907_ok]
  decide +kernel
def t128292 : CertTree := (.advance 1 3 t164906)
theorem t128292_ok : checkTreeNode 11 72 11 [1,8,3,0,5,10,7,0,4,2] [] [] t128292 = true := by
  dsimp only [t128292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164906_ok]
  decide +kernel
def t128291 : CertTree := (.advance 1 3 t164905)
theorem t128291_ok : checkTreeNode 11 72 11 [1,8,3,10,5,0,7,0,4,2] [] [] t128291 = true := by
  dsimp only [t128291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164905_ok]
  decide +kernel
def t128290 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t128290_ok : checkTreeNode 11 72 11 [1,8,3,0,5,0,7,0,4,2] [10] [] t128290 = true := by
  decide +kernel
def t128289 : CertTree := (.branch false t164902 [(1,t164903),(7,t164904)])
theorem t128289_ok : checkTreeNode 11 72 11 [1,0,3,7,5,9,8,0,4,2] [] [] t128289 = true := by
  dsimp only [t128289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164902_ok,t164903_ok,t164904_ok]
  decide +kernel
def t128288 : CertTree := (.branch false t164899 [(1,t164900),(7,t164901)])
theorem t128288_ok : checkTreeNode 11 72 11 [1,0,3,7,5,8,9,0,4,2] [] [] t128288 = true := by
  dsimp only [t128288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164899_ok,t164900_ok,t164901_ok]
  decide +kernel
def t128287 : CertTree := (.advance 0 3 t164898)
theorem t128287_ok : checkTreeNode 11 72 11 [1,7,3,0,5,0,9,0,4,2] [] [] t128287 = true := by
  dsimp only [t128287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164898_ok]
  decide +kernel
def t128286 : CertTree := (.advance 0 3 t164897)
theorem t128286_ok : checkTreeNode 11 72 11 [1,7,3,0,5,9,0,0,4,2] [] [] t128286 = true := by
  dsimp only [t128286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164897_ok]
  decide +kernel
def t128285 : CertTree := (.advance 7 9 t164896)
theorem t128285_ok : checkTreeNode 11 72 11 [1,0,3,5,0,10,9,7,4,2] [] [] t128285 = true := by
  dsimp only [t128285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164896_ok]
  decide +kernel
def t128284 : CertTree := (.advance 7 9 t164895)
theorem t128284_ok : checkTreeNode 11 72 11 [1,0,3,5,10,0,9,7,4,2] [] [] t128284 = true := by
  dsimp only [t128284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164895_ok]
  decide +kernel
def t128283 : CertTree := (.conflictDup 1 3 7 10)
theorem t128283_ok : checkTreeNode 11 72 11 [1,10,3,5,0,0,9,7,4,2] [] [] t128283 = true := by
  decide +kernel
def t128282 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128282_ok : checkTreeNode 11 72 11 [1,0,3,5,0,0,9,7,4,2] [10] [] t128282 = true := by
  decide +kernel
def t128281 : CertTree := (.advance 7 9 t164894)
theorem t128281_ok : checkTreeNode 11 72 11 [1,0,3,5,0,9,10,7,4,2] [] [] t128281 = true := by
  dsimp only [t128281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164894_ok]
  decide +kernel
def t128280 : CertTree := (.advance 7 9 t164893)
theorem t128280_ok : checkTreeNode 11 72 11 [1,0,3,5,10,9,0,7,4,2] [] [] t128280 = true := by
  dsimp only [t128280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164893_ok]
  decide +kernel
def t128279 : CertTree := (.conflictDup 1 3 7 10)
theorem t128279_ok : checkTreeNode 11 72 11 [1,10,3,5,0,9,0,7,4,2] [] [] t128279 = true := by
  decide +kernel
def t128278 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128278_ok : checkTreeNode 11 72 11 [1,0,3,5,0,9,0,7,4,2] [10] [] t128278 = true := by
  decide +kernel
def t128277 : CertTree := (.conflictDup 2 5 6 8)
theorem t128277_ok : checkTreeNode 11 72 11 [1,0,3,5,9,0,10,7,4,2] [] [] t128277 = true := by
  decide +kernel
def t128276 : CertTree := (.advance 7 9 t164892)
theorem t128276_ok : checkTreeNode 11 72 11 [1,0,3,5,9,10,0,7,4,2] [] [] t128276 = true := by
  dsimp only [t128276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164892_ok]
  decide +kernel
def t128275 : CertTree := (.conflictDup 1 3 7 10)
theorem t128275_ok : checkTreeNode 11 72 11 [1,10,3,5,9,0,0,7,4,2] [] [] t128275 = true := by
  decide +kernel
def t128274 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t128274_ok : checkTreeNode 11 72 11 [1,0,3,5,9,0,0,7,4,2] [10] [] t128274 = true := by
  decide +kernel
def t128273 : CertTree := (.branch false t164889 [(1,t164890),(4,t164891)])
theorem t128273_ok : checkTreeNode 11 72 11 [1,0,3,5,0,10,7,9,4,2] [] [] t128273 = true := by
  dsimp only [t128273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164889_ok,t164890_ok,t164891_ok]
  decide +kernel
def t128272 : CertTree := (.conflictDup 3 5 7 10)
theorem t128272_ok : checkTreeNode 11 72 11 [1,0,3,5,10,0,7,9,4,2] [] [] t128272 = true := by
  decide +kernel
def t128271 : CertTree := (.conflictDup 1 3 7 9)
theorem t128271_ok : checkTreeNode 11 72 11 [1,10,3,5,0,0,7,9,4,2] [] [] t128271 = true := by
  decide +kernel
def t128270 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128270_ok : checkTreeNode 11 72 11 [1,0,3,5,0,0,7,9,4,2] [10] [] t128270 = true := by
  decide +kernel
def t128269 : CertTree := (.conflictDup 5 7 7 10)
theorem t128269_ok : checkTreeNode 11 72 11 [1,0,3,5,0,9,7,10,4,2] [] [] t128269 = true := by
  decide +kernel
def t128268 : CertTree := (.branch false t164886 [(1,t164887),(7,t164888)])
theorem t128268_ok : checkTreeNode 11 72 11 [1,0,3,5,10,9,7,0,4,2] [] [] t128268 = true := by
  dsimp only [t128268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164886_ok,t164887_ok,t164888_ok]
  decide +kernel
def t128267 : CertTree := (.advance 0 2 t164885)
theorem t128267_ok : checkTreeNode 11 72 11 [1,10,3,5,0,9,7,0,4,2] [] [] t128267 = true := by
  dsimp only [t128267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164885_ok]
  decide +kernel
def t128266 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128266_ok : checkTreeNode 11 72 11 [1,0,3,5,0,9,7,0,4,2] [10] [] t128266 = true := by
  decide +kernel
def t128265 : CertTree := (.conflictDup 3 5 7 9)
theorem t128265_ok : checkTreeNode 11 72 11 [1,0,3,5,9,0,7,10,4,2] [] [] t128265 = true := by
  decide +kernel
def t128264 : CertTree := (.conflictDup 2 5 5 7)
theorem t128264_ok : checkTreeNode 11 72 11 [1,0,3,5,9,10,7,0,4,2] [] [] t128264 = true := by
  decide +kernel
def t128263 : CertTree := (.conflictDup 0 3 3 5)
theorem t128263_ok : checkTreeNode 11 72 11 [1,10,3,5,9,0,7,0,4,2] [] [] t128263 = true := by
  decide +kernel
def t128262 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128262_ok : checkTreeNode 11 72 11 [1,0,3,5,9,0,7,0,4,2] [10] [] t128262 = true := by
  decide +kernel
def t128261 : CertTree := (.branch false t164881 [(4,t164882),(5,t164883),(7,t164884)])
theorem t128261_ok : checkTreeNode 11 72 11 [1,9,3,5,0,0,7,0,4,2] [] [] t128261 = true := by
  dsimp only [t128261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164881_ok,t164882_ok,t164883_ok,t164884_ok]
  decide +kernel
def t128260 : CertTree := (.branch false t164878 [(1,t164879),(4,t164880)])
theorem t128260_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,10,9,4,2] [] [] t128260 = true := by
  dsimp only [t128260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164878_ok,t164879_ok,t164880_ok]
  decide +kernel
def t128259 : CertTree := (.conflictDup 3 5 7 10)
theorem t128259_ok : checkTreeNode 11 72 11 [1,0,3,5,10,7,0,9,4,2] [] [] t128259 = true := by
  decide +kernel
def t128258 : CertTree := (.conflictDup 1 3 7 9)
theorem t128258_ok : checkTreeNode 11 72 11 [1,10,3,5,0,7,0,9,4,2] [] [] t128258 = true := by
  decide +kernel
def t128257 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128257_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,0,9,4,2] [10] [] t128257 = true := by
  decide +kernel
def t128256 : CertTree := (.conflictDup 5 7 7 10)
theorem t128256_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,9,10,4,2] [] [] t128256 = true := by
  decide +kernel
def t128255 : CertTree := (.branch false t164875 [(1,t164876),(7,t164877)])
theorem t128255_ok : checkTreeNode 11 72 11 [1,0,3,5,10,7,9,0,4,2] [] [] t128255 = true := by
  dsimp only [t128255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164875_ok,t164876_ok,t164877_ok]
  decide +kernel
def t128254 : CertTree := (.advance 0 2 t164874)
theorem t128254_ok : checkTreeNode 11 72 11 [1,10,3,5,0,7,9,0,4,2] [] [] t128254 = true := by
  dsimp only [t128254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164874_ok]
  decide +kernel
def t128253 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128253_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,9,0,4,2] [10] [] t128253 = true := by
  decide +kernel
def t128252 : CertTree := (.conflictDup 4 6 7 10)
theorem t128252_ok : checkTreeNode 11 72 11 [1,0,3,5,9,7,0,10,4,2] [] [] t128252 = true := by
  decide +kernel
def t128251 : CertTree := (.conflictDup 2 5 5 7)
theorem t128251_ok : checkTreeNode 11 72 11 [1,0,3,5,9,7,10,0,4,2] [] [] t128251 = true := by
  decide +kernel
def t128250 : CertTree := (.conflictDup 0 3 3 5)
theorem t128250_ok : checkTreeNode 11 72 11 [1,10,3,5,9,7,0,0,4,2] [] [] t128250 = true := by
  decide +kernel
def t128249 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t128249_ok : checkTreeNode 11 72 11 [1,0,3,5,9,7,0,0,4,2] [10] [] t128249 = true := by
  decide +kernel
def t128248 : CertTree := (.branch false t164870 [(4,t164871),(6,t164872),(7,t164873)])
theorem t128248_ok : checkTreeNode 11 72 11 [1,9,3,5,0,7,0,0,4,2] [] [] t128248 = true := by
  dsimp only [t128248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164870_ok,t164871_ok,t164872_ok,t164873_ok]
  decide +kernel
def t128247 : CertTree := (.branch false t164867 [(1,t164868),(5,t164869)])
theorem t128247_ok : checkTreeNode 11 72 11 [1,0,3,5,7,0,9,10,4,2] [] [] t128247 = true := by
  dsimp only [t128247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164867_ok,t164868_ok,t164869_ok]
  decide +kernel
def t128246 : CertTree := (.branch false t164864 [(1,t164865),(7,t164866)])
theorem t128246_ok : checkTreeNode 11 72 11 [1,0,3,5,7,10,9,0,4,2] [] [] t128246 = true := by
  dsimp only [t128246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164864_ok,t164865_ok,t164866_ok]
  decide +kernel
def t128245 : CertTree := (.dual 4 [(1,p 0x1521071e318a),(1,p 0x318c)] [])
theorem t128245_ok : checkTreeNode 11 72 11 [1,10,3,5,7,0,9,0,4,2] [] [] t128245 = true := by
  decide +kernel
def t128244 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128244_ok : checkTreeNode 11 72 11 [1,0,3,5,7,0,9,0,4,2] [10] [] t128244 = true := by
  decide +kernel
def t128243 : CertTree := (.conflictDup 4 6 7 10)
theorem t128243_ok : checkTreeNode 11 72 11 [1,0,3,5,7,9,0,10,4,2] [] [] t128243 = true := by
  decide +kernel
def t128242 : CertTree := (.branch false t164861 [(1,t164862),(7,t164863)])
theorem t128242_ok : checkTreeNode 11 72 11 [1,0,3,5,7,9,10,0,4,2] [] [] t128242 = true := by
  dsimp only [t128242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164861_ok,t164862_ok,t164863_ok]
  decide +kernel
def t128241 : CertTree := (.dual 2 [(2,p 0x2239ce)] [])
theorem t128241_ok : checkTreeNode 11 72 11 [1,10,3,5,7,9,0,0,4,2] [] [] t128241 = true := by
  decide +kernel
def t128240 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t128240_ok : checkTreeNode 11 72 11 [1,0,3,5,7,9,0,0,4,2] [10] [] t128240 = true := by
  decide +kernel
def t88837 : CertTree := (.branch false t128300 [(1,t128301),(3,t128302)])
theorem t88837_ok : checkTreeNode 11 72 10 [1,0,3,0,5,9,8,7,4,2] [] [] t88837 = true := by
  dsimp only [t88837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128300_ok,t128301_ok,t128302_ok]
  decide +kernel
def t88836 : CertTree := (.branch false t128297 [(1,t128298),(5,t128299)])
theorem t88836_ok : checkTreeNode 11 72 10 [1,0,3,9,5,0,8,7,4,2] [] [] t88836 = true := by
  dsimp only [t88836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128297_ok,t128298_ok,t128299_ok]
  decide +kernel
def t88835 : CertTree := (.conflictDup 0 3 7 10)
theorem t88835_ok : checkTreeNode 11 72 10 [1,9,3,0,5,0,8,7,4,2] [] [] t88835 = true := by
  decide +kernel
def t88834 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88834_ok : checkTreeNode 11 72 10 [1,0,3,0,5,0,8,7,4,2] [9] [] t88834 = true := by
  decide +kernel
def t88833 : CertTree := (.conflictDup 4 6 7 10)
theorem t88833_ok : checkTreeNode 11 72 10 [1,0,3,0,5,9,7,8,4,2] [] [] t88833 = true := by
  decide +kernel
def t88832 : CertTree := (.conflictDup 3 5 7 10)
theorem t88832_ok : checkTreeNode 11 72 10 [1,0,3,9,5,0,7,8,4,2] [] [] t88832 = true := by
  decide +kernel
def t88831 : CertTree := (.conflictDup 1 3 7 9)
theorem t88831_ok : checkTreeNode 11 72 10 [1,9,3,0,5,0,7,8,4,2] [] [] t88831 = true := by
  decide +kernel
def t88830 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88830_ok : checkTreeNode 11 72 10 [1,0,3,0,5,0,7,8,4,2] [9] [] t88830 = true := by
  decide +kernel
def t88829 : CertTree := (.conflictDup 5 7 7 10)
theorem t88829_ok : checkTreeNode 11 72 10 [1,0,3,0,5,8,7,9,4,2] [] [] t88829 = true := by
  decide +kernel
def t88828 : CertTree := (.branch false t128294 [(1,t128295),(7,t128296)])
theorem t88828_ok : checkTreeNode 11 72 10 [1,0,3,9,5,8,7,0,4,2] [] [] t88828 = true := by
  dsimp only [t88828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128294_ok,t128295_ok,t128296_ok]
  decide +kernel
def t88827 : CertTree := (.conflictDup 0 3 4 6)
theorem t88827_ok : checkTreeNode 11 72 10 [1,9,3,0,5,8,7,0,4,2] [] [] t88827 = true := by
  decide +kernel
def t88826 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t88826_ok : checkTreeNode 11 72 10 [1,0,3,0,5,8,7,0,4,2] [9] [] t88826 = true := by
  decide +kernel
def t88825 : CertTree := (.conflictDup 3 5 7 9)
theorem t88825_ok : checkTreeNode 11 72 10 [1,0,3,8,5,0,7,9,4,2] [] [] t88825 = true := by
  decide +kernel
def t88824 : CertTree := (.conflictDup 2 5 5 7)
theorem t88824_ok : checkTreeNode 11 72 10 [1,0,3,8,5,9,7,0,4,2] [] [] t88824 = true := by
  decide +kernel
def t88823 : CertTree := (.conflictDup 0 3 3 5)
theorem t88823_ok : checkTreeNode 11 72 10 [1,9,3,8,5,0,7,0,4,2] [] [] t88823 = true := by
  decide +kernel
def t88822 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t88822_ok : checkTreeNode 11 72 10 [1,0,3,8,5,0,7,0,4,2] [9] [] t88822 = true := by
  decide +kernel
def t88821 : CertTree := (.branch false t128290 [(3,t128291),(5,t128292),(7,t128293)])
theorem t88821_ok : checkTreeNode 11 72 10 [1,8,3,0,5,0,7,0,4,2] [] [] t88821 = true := by
  dsimp only [t88821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128290_ok,t128291_ok,t128292_ok,t128293_ok]
  decide +kernel
def t88820 : CertTree := (.conflictDup 5 7 7 10)
theorem t88820_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,8,9,4,2] [] [] t88820 = true := by
  decide +kernel
def t88819 : CertTree := (.conflictDup 2 4 4 6)
theorem t88819_ok : checkTreeNode 11 72 10 [1,0,3,9,5,7,8,0,4,2] [] [] t88819 = true := by
  decide +kernel
def t88818 : CertTree := (.conflictDup 1 3 4 6)
theorem t88818_ok : checkTreeNode 11 72 10 [1,9,3,0,5,7,8,0,4,2] [] [] t88818 = true := by
  decide +kernel
def t88817 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t88817_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,8,0,4,2] [9] [] t88817 = true := by
  decide +kernel
def t88816 : CertTree := (.conflictDup 3 5 7 9)
theorem t88816_ok : checkTreeNode 11 72 10 [1,0,3,8,5,7,0,9,4,2] [] [] t88816 = true := by
  decide +kernel
def t88815 : CertTree := (.conflictDup 2 5 5 7)
theorem t88815_ok : checkTreeNode 11 72 10 [1,0,3,8,5,7,9,0,4,2] [] [] t88815 = true := by
  decide +kernel
def t88814 : CertTree := (.conflictDup 1 3 4 6)
theorem t88814_ok : checkTreeNode 11 72 10 [1,9,3,8,5,7,0,0,4,2] [] [] t88814 = true := by
  decide +kernel
def t88813 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t88813_ok : checkTreeNode 11 72 10 [1,0,3,8,5,7,0,0,4,2] [9] [] t88813 = true := by
  decide +kernel
def t88812 : CertTree := (.conflictDup 2 5 7 10)
theorem t88812_ok : checkTreeNode 11 72 10 [1,0,3,7,5,0,8,9,4,2] [] [] t88812 = true := by
  decide +kernel
def t88811 : CertTree := (.advance 2 4 t128289)
theorem t88811_ok : checkTreeNode 11 72 10 [1,0,3,7,5,9,8,0,4,2] [] [] t88811 = true := by
  dsimp only [t88811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128289_ok]
  decide +kernel
def t88810 : CertTree := (.conflictDup 1 3 3 5)
theorem t88810_ok : checkTreeNode 11 72 10 [1,9,3,7,5,0,8,0,4,2] [] [] t88810 = true := by
  decide +kernel
def t88809 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t88809_ok : checkTreeNode 11 72 10 [1,0,3,7,5,0,8,0,4,2] [9] [] t88809 = true := by
  decide +kernel
def t88808 : CertTree := (.conflictDup 2 5 7 10)
theorem t88808_ok : checkTreeNode 11 72 10 [1,0,3,7,5,8,0,9,4,2] [] [] t88808 = true := by
  decide +kernel
def t88807 : CertTree := (.advance 2 4 t128288)
theorem t88807_ok : checkTreeNode 11 72 10 [1,0,3,7,5,8,9,0,4,2] [] [] t88807 = true := by
  dsimp only [t88807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128288_ok]
  decide +kernel
def t88806 : CertTree := (.conflictDup 0 3 4 6)
theorem t88806_ok : checkTreeNode 11 72 10 [1,9,3,7,5,8,0,0,4,2] [] [] t88806 = true := by
  decide +kernel
def t88805 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t88805_ok : checkTreeNode 11 72 10 [1,0,3,7,5,8,0,0,4,2] [9] [] t88805 = true := by
  decide +kernel
def t88804 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t88804_ok : checkTreeNode 11 72 10 [1,7,3,0,5,0,0,9,4,2] [] [] t88804 = true := by
  decide +kernel
def t88803 : CertTree := (.advance 1 3 t128287)
theorem t88803_ok : checkTreeNode 11 72 10 [1,7,3,0,5,0,9,0,4,2] [] [] t88803 = true := by
  dsimp only [t88803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128287_ok]
  decide +kernel
def t88802 : CertTree := (.advance 1 3 t128286)
theorem t88802_ok : checkTreeNode 11 72 10 [1,7,3,0,5,9,0,0,4,2] [] [] t88802 = true := by
  dsimp only [t88802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128286_ok]
  decide +kernel
def t88801 : CertTree := (.dual 2 [(2,p 0x89e318c)] [])
theorem t88801_ok : checkTreeNode 11 72 10 [1,7,3,9,5,0,0,0,4,2] [] [] t88801 = true := by
  decide +kernel
def t88800 : CertTree := (.dual 2 [(1,p 0x44f18c6122106),(1,p 0x89e318c)] [])
theorem t88800_ok : checkTreeNode 11 72 10 [1,7,3,0,5,0,0,0,4,2] [9] [] t88800 = true := by
  decide +kernel
def t88799 : CertTree := (.branch false t128282 [(1,t128283),(4,t128284),(5,t128285)])
theorem t88799_ok : checkTreeNode 11 72 10 [1,0,3,5,0,0,9,7,4,2] [] [] t88799 = true := by
  dsimp only [t88799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128282_ok,t128283_ok,t128284_ok,t128285_ok]
  decide +kernel
def t88798 : CertTree := (.branch false t128278 [(1,t128279),(4,t128280),(6,t128281)])
theorem t88798_ok : checkTreeNode 11 72 10 [1,0,3,5,0,9,0,7,4,2] [] [] t88798 = true := by
  dsimp only [t88798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128278_ok,t128279_ok,t128280_ok,t128281_ok]
  decide +kernel
def t88797 : CertTree := (.branch false t128274 [(1,t128275),(5,t128276),(6,t128277)])
theorem t88797_ok : checkTreeNode 11 72 10 [1,0,3,5,9,0,0,7,4,2] [] [] t88797 = true := by
  dsimp only [t88797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128274_ok,t128275_ok,t128276_ok,t128277_ok]
  decide +kernel
def t88796 : CertTree := (.conflictDup 0 3 7 10)
theorem t88796_ok : checkTreeNode 11 72 10 [1,9,3,5,0,0,0,7,4,2] [] [] t88796 = true := by
  decide +kernel
def t88795 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t88795_ok : checkTreeNode 11 72 10 [1,0,3,5,0,0,0,7,4,2] [9] [] t88795 = true := by
  decide +kernel
def t88794 : CertTree := (.branch false t128270 [(1,t128271),(4,t128272),(5,t128273)])
theorem t88794_ok : checkTreeNode 11 72 10 [1,0,3,5,0,0,7,9,4,2] [] [] t88794 = true := by
  dsimp only [t88794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128270_ok,t128271_ok,t128272_ok,t128273_ok]
  decide +kernel
def t88793 : CertTree := (.branch false t128266 [(1,t128267),(4,t128268),(7,t128269)])
theorem t88793_ok : checkTreeNode 11 72 10 [1,0,3,5,0,9,7,0,4,2] [] [] t88793 = true := by
  dsimp only [t88793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128266_ok,t128267_ok,t128268_ok,t128269_ok]
  decide +kernel
def t88792 : CertTree := (.branch false t128262 [(1,t128263),(5,t128264),(7,t128265)])
theorem t88792_ok : checkTreeNode 11 72 10 [1,0,3,5,9,0,7,0,4,2] [] [] t88792 = true := by
  dsimp only [t88792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128262_ok,t128263_ok,t128264_ok,t128265_ok]
  decide +kernel
def t88791 : CertTree := (.advance 0 2 t128261)
theorem t88791_ok : checkTreeNode 11 72 10 [1,9,3,5,0,0,7,0,4,2] [] [] t88791 = true := by
  dsimp only [t88791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128261_ok]
  decide +kernel
def t88790 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t88790_ok : checkTreeNode 11 72 10 [1,0,3,5,0,0,7,0,4,2] [9] [] t88790 = true := by
  decide +kernel
def t88789 : CertTree := (.branch false t128257 [(1,t128258),(4,t128259),(6,t128260)])
theorem t88789_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,0,9,4,2] [] [] t88789 = true := by
  dsimp only [t88789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128257_ok,t128258_ok,t128259_ok,t128260_ok]
  decide +kernel
def t88788 : CertTree := (.branch false t128253 [(1,t128254),(4,t128255),(7,t128256)])
theorem t88788_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,9,0,4,2] [] [] t88788 = true := by
  dsimp only [t88788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128253_ok,t128254_ok,t128255_ok,t128256_ok]
  decide +kernel
def t88787 : CertTree := (.branch false t128249 [(1,t128250),(6,t128251),(7,t128252)])
theorem t88787_ok : checkTreeNode 11 72 10 [1,0,3,5,9,7,0,0,4,2] [] [] t88787 = true := by
  dsimp only [t88787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128249_ok,t128250_ok,t128251_ok,t128252_ok]
  decide +kernel
def t88786 : CertTree := (.advance 0 2 t128248)
theorem t88786_ok : checkTreeNode 11 72 10 [1,9,3,5,0,7,0,0,4,2] [] [] t88786 = true := by
  dsimp only [t88786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128248_ok]
  decide +kernel
def t88785 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t88785_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,0,0,4,2] [9] [] t88785 = true := by
  decide +kernel
def t88784 : CertTree := (.conflictDup 2 5 7 10)
theorem t88784_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,0,9,4,2] [] [] t88784 = true := by
  decide +kernel
def t88783 : CertTree := (.branch false t128244 [(1,t128245),(5,t128246),(7,t128247)])
theorem t88783_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,9,0,4,2] [] [] t88783 = true := by
  dsimp only [t88783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128244_ok,t128245_ok,t128246_ok,t128247_ok]
  decide +kernel
def t88782 : CertTree := (.branch false t128240 [(1,t128241),(6,t128242),(7,t128243)])
theorem t88782_ok : checkTreeNode 11 72 10 [1,0,3,5,7,9,0,0,4,2] [] [] t88782 = true := by
  dsimp only [t88782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128240_ok,t128241_ok,t128242_ok,t128243_ok]
  decide +kernel
def t88781 : CertTree := (.conflictDup 1 3 3 5)
theorem t88781_ok : checkTreeNode 11 72 10 [1,9,3,5,7,0,0,0,4,2] [] [] t88781 = true := by
  decide +kernel
def t88780 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t88780_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,0,0,4,2] [9] [] t88780 = true := by
  decide +kernel
def t53377 : CertTree := (.branch false t88834 [(1,t88835),(3,t88836),(5,t88837)])
theorem t53377_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,8,7,4,2] [] [] t53377 = true := by
  dsimp only [t53377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88834_ok,t88835_ok,t88836_ok,t88837_ok]
  decide +kernel
def t53376 : CertTree := (.conflictDup 4 6 7 10)
theorem t53376_ok : checkTreeNode 11 72 9 [1,0,3,0,5,8,0,7,4,2] [] [] t53376 = true := by
  decide +kernel
def t53375 : CertTree := (.conflictDup 3 5 7 10)
theorem t53375_ok : checkTreeNode 11 72 9 [1,0,3,8,5,0,0,7,4,2] [] [] t53375 = true := by
  decide +kernel
def t53374 : CertTree := (.conflictDup 1 3 7 9)
theorem t53374_ok : checkTreeNode 11 72 9 [1,8,3,0,5,0,0,7,4,2] [] [] t53374 = true := by
  decide +kernel
def t53373 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t53373_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,0,7,4,2] [8] [] t53373 = true := by
  decide +kernel
def t53372 : CertTree := (.branch false t88830 [(1,t88831),(3,t88832),(5,t88833)])
theorem t53372_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,7,8,4,2] [] [] t53372 = true := by
  dsimp only [t53372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88830_ok,t88831_ok,t88832_ok,t88833_ok]
  decide +kernel
def t53371 : CertTree := (.branch false t88826 [(1,t88827),(3,t88828),(7,t88829)])
theorem t53371_ok : checkTreeNode 11 72 9 [1,0,3,0,5,8,7,0,4,2] [] [] t53371 = true := by
  dsimp only [t53371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88826_ok,t88827_ok,t88828_ok,t88829_ok]
  decide +kernel
def t53370 : CertTree := (.branch false t88822 [(1,t88823),(5,t88824),(7,t88825)])
theorem t53370_ok : checkTreeNode 11 72 9 [1,0,3,8,5,0,7,0,4,2] [] [] t53370 = true := by
  dsimp only [t53370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88822_ok,t88823_ok,t88824_ok,t88825_ok]
  decide +kernel
def t53369 : CertTree := (.advance 0 2 t88821)
theorem t53369_ok : checkTreeNode 11 72 9 [1,8,3,0,5,0,7,0,4,2] [] [] t53369 = true := by
  dsimp only [t53369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88821_ok]
  decide +kernel
def t53368 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t53368_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,7,0,4,2] [8] [] t53368 = true := by
  decide +kernel
def t53367 : CertTree := (.conflictDup 4 6 7 9)
theorem t53367_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,0,8,4,2] [] [] t53367 = true := by
  decide +kernel
def t53366 : CertTree := (.branch false t88817 [(1,t88818),(3,t88819),(7,t88820)])
theorem t53366_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,8,0,4,2] [] [] t53366 = true := by
  dsimp only [t53366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88817_ok,t88818_ok,t88819_ok,t88820_ok]
  decide +kernel
def t53365 : CertTree := (.branch false t88813 [(1,t88814),(6,t88815),(7,t88816)])
theorem t53365_ok : checkTreeNode 11 72 9 [1,0,3,8,5,7,0,0,4,2] [] [] t53365 = true := by
  dsimp only [t53365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88813_ok,t88814_ok,t88815_ok,t88816_ok]
  decide +kernel
def t53364 : CertTree := (.conflictDup 0 3 4 6)
theorem t53364_ok : checkTreeNode 11 72 9 [1,8,3,0,5,7,0,0,4,2] [] [] t53364 = true := by
  decide +kernel
def t53363 : CertTree := (.dual 8 [(1,p 0x5531ce60e728b14830e1882),(1,p 0x54f1ce60e728b14830e1882)] [])
theorem t53363_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,0,0,4,2] [8] [] t53363 = true := by
  decide +kernel
def t53362 : CertTree := (.conflictDup 3 5 7 9)
theorem t53362_ok : checkTreeNode 11 72 9 [1,0,3,7,5,0,0,8,4,2] [] [] t53362 = true := by
  decide +kernel
def t53361 : CertTree := (.branch false t88809 [(1,t88810),(5,t88811),(7,t88812)])
theorem t53361_ok : checkTreeNode 11 72 9 [1,0,3,7,5,0,8,0,4,2] [] [] t53361 = true := by
  dsimp only [t53361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88809_ok,t88810_ok,t88811_ok,t88812_ok]
  decide +kernel
def t53360 : CertTree := (.branch false t88805 [(1,t88806),(6,t88807),(7,t88808)])
theorem t53360_ok : checkTreeNode 11 72 9 [1,0,3,7,5,8,0,0,4,2] [] [] t53360 = true := by
  dsimp only [t53360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88805_ok,t88806_ok,t88807_ok,t88808_ok]
  decide +kernel
def t53359 : CertTree := (.conflictDup 0 3 3 5)
theorem t53359_ok : checkTreeNode 11 72 9 [1,8,3,7,5,0,0,0,4,2] [] [] t53359 = true := by
  decide +kernel
def t53358 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t53358_ok : checkTreeNode 11 72 9 [1,0,3,7,5,0,0,0,4,2] [8] [] t53358 = true := by
  decide +kernel
def t53357 : CertTree := (.branch false t88800 [(3,t88801),(5,t88802),(6,t88803),(7,t88804)])
theorem t53357_ok : checkTreeNode 11 72 9 [1,7,3,0,5,0,0,0,4,2] [] [] t53357 = true := by
  dsimp only [t53357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88800_ok,t88801_ok,t88802_ok,t88803_ok,t88804_ok]
  decide +kernel
def t53356 : CertTree := (.branch false t88795 [(1,t88796),(4,t88797),(5,t88798),(6,t88799)])
theorem t53356_ok : checkTreeNode 11 72 9 [1,0,3,5,0,0,0,7,4,2] [] [] t53356 = true := by
  dsimp only [t53356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88795_ok,t88796_ok,t88797_ok,t88798_ok,t88799_ok]
  decide +kernel
def t53355 : CertTree := (.branch false t88790 [(1,t88791),(4,t88792),(5,t88793),(7,t88794)])
theorem t53355_ok : checkTreeNode 11 72 9 [1,0,3,5,0,0,7,0,4,2] [] [] t53355 = true := by
  dsimp only [t53355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88790_ok,t88791_ok,t88792_ok,t88793_ok,t88794_ok]
  decide +kernel
def t53354 : CertTree := (.branch false t88785 [(1,t88786),(4,t88787),(6,t88788),(7,t88789)])
theorem t53354_ok : checkTreeNode 11 72 9 [1,0,3,5,0,7,0,0,4,2] [] [] t53354 = true := by
  dsimp only [t53354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88785_ok,t88786_ok,t88787_ok,t88788_ok,t88789_ok]
  decide +kernel
def t53353 : CertTree := (.branch false t88780 [(1,t88781),(5,t88782),(6,t88783),(7,t88784)])
theorem t53353_ok : checkTreeNode 11 72 9 [1,0,3,5,7,0,0,0,4,2] [] [] t53353 = true := by
  dsimp only [t53353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88780_ok,t88781_ok,t88782_ok,t88783_ok,t88784_ok]
  decide +kernel
def t27382 : CertTree := (.branch false t53373 [(1,t53374),(3,t53375),(5,t53376),(6,t53377)])
theorem t27382_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,7,4,2] [] [] t27382 = true := by
  dsimp only [t27382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53373_ok,t53374_ok,t53375_ok,t53376_ok,t53377_ok]
  decide +kernel
def t27381 : CertTree := (.branch false t53368 [(1,t53369),(3,t53370),(5,t53371),(7,t53372)])
theorem t27381_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,7,0,4,2] [] [] t27381 = true := by
  dsimp only [t27381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53368_ok,t53369_ok,t53370_ok,t53371_ok,t53372_ok]
  decide +kernel
def t27380 : CertTree := (.branch false t53363 [(1,t53364),(3,t53365),(6,t53366),(7,t53367)])
theorem t27380_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,0,0,4,2] [] [] t27380 = true := by
  dsimp only [t27380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53363_ok,t53364_ok,t53365_ok,t53366_ok,t53367_ok]
  decide +kernel
def t27379 : CertTree := (.branch false t53358 [(1,t53359),(5,t53360),(6,t53361),(7,t53362)])
theorem t27379_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,0,0,4,2] [] [] t27379 = true := by
  dsimp only [t27379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53358_ok,t53359_ok,t53360_ok,t53361_ok,t53362_ok]
  decide +kernel
def t27378 : CertTree := (.advance 0 2 t53357)
theorem t27378_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,0,0,4,2] [] [] t27378 = true := by
  dsimp only [t27378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53357_ok]
  decide +kernel
def t27377 : CertTree := (.dual 8 [(1,p 0xaa678e628b14830e1882),(1,p 0xa9e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t27377_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,0,4,2] [7] [] t27377 = true := by
  decide +kernel
def t27376 : CertTree := (.advance 2 4 t53356)
theorem t27376_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,0,7,4,2] [] [] t27376 = true := by
  dsimp only [t27376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53356_ok]
  decide +kernel
def t27375 : CertTree := (.advance 2 4 t53355)
theorem t27375_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,7,0,4,2] [] [] t27375 = true := by
  dsimp only [t27375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53355_ok]
  decide +kernel
def t27374 : CertTree := (.advance 2 4 t53354)
theorem t27374_ok : checkTreeNode 11 72 8 [1,0,3,5,0,7,0,0,4,2] [] [] t27374 = true := by
  dsimp only [t27374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53354_ok]
  decide +kernel
def t27373 : CertTree := (.advance 2 4 t53353)
theorem t27373_ok : checkTreeNode 11 72 8 [1,0,3,5,7,0,0,0,4,2] [] [] t27373 = true := by
  dsimp only [t27373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53353_ok]
  decide +kernel
def t27372 : CertTree := (.conflictDup 0 2 2 4)
theorem t27372_ok : checkTreeNode 11 72 8 [1,7,3,5,0,0,0,0,4,2] [] [] t27372 = true := by
  decide +kernel
def t27371 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t27371_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,0,0,4,2] [7] [] t27371 = true := by
  decide +kernel
def t11264 : CertTree := (.branch false t27377 [(1,t27378),(3,t27379),(5,t27380),(6,t27381),(7,t27382)])
theorem t11264_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,0,0,4,2] [] [] t11264 = true := by
  dsimp only [t11264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27377_ok,t27378_ok,t27379_ok,t27380_ok,t27381_ok,t27382_ok]
  decide +kernel
def t11263 : CertTree := (.branch false t27371 [(1,t27372),(4,t27373),(5,t27374),(6,t27375),(7,t27376)])
theorem t11263_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,0,0,4,2] [] [] t11263 = true := by
  dsimp only [t11263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27371_ok,t27372_ok,t27373_ok,t27374_ok,t27375_ok,t27376_ok]
  decide +kernel
def t3577 : CertTree := (.advance 8 10 t11264)
theorem t3577_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,0,0,4,2] [] [] t3577 = true := by
  dsimp only [t3577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11264_ok]
  decide +kernel
def t3576 : CertTree := (.advance 8 10 t11263)
theorem t3576_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,0,0,4,2] [] [] t3576 = true := by
  dsimp only [t3576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11263_ok]
  decide +kernel
end Pure11L72
