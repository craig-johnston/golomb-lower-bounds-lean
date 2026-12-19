import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208259 : CertTree := (.conflictDup 6 8 8 10)
theorem t208259_ok : checkTreeNode 12 85 16 [1,9,2,0,8,6,13,5,15,3,4] [] [] t208259 = true := by
  decide +kernel
def t208258 : CertTree := (.conflictDup 0 4 4 7)
theorem t208258_ok : checkTreeNode 12 85 16 [1,9,2,15,8,6,13,5,0,3,4] [] [] t208258 = true := by
  decide +kernel
def t208257 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208257_ok : checkTreeNode 12 85 16 [1,9,2,0,8,6,13,5,0,3,4] [15] [] t208257 = true := by
  decide +kernel
def t208256 : CertTree := (.conflictDup 6 8 8 11)
theorem t208256_ok : checkTreeNode 12 85 16 [1,9,2,0,6,8,15,5,13,3,4] [] [] t208256 = true := by
  decide +kernel
def t208255 : CertTree := (.conflictDup 3 5 7 10)
theorem t208255_ok : checkTreeNode 12 85 16 [1,9,2,15,6,8,0,5,13,3,4] [] [] t208255 = true := by
  decide +kernel
def t208254 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208254_ok : checkTreeNode 12 85 16 [1,9,2,0,6,8,0,5,13,3,4] [15] [] t208254 = true := by
  decide +kernel
def t208253 : CertTree := (.conflictDup 6 8 8 10)
theorem t208253_ok : checkTreeNode 12 85 16 [1,9,2,0,6,8,13,5,15,3,4] [] [] t208253 = true := by
  decide +kernel
def t208252 : CertTree := (.conflictDup 1 4 5 8)
theorem t208252_ok : checkTreeNode 12 85 16 [1,9,2,15,6,8,13,5,0,3,4] [] [] t208252 = true := by
  decide +kernel
def t208251 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208251_ok : checkTreeNode 12 85 16 [1,9,2,0,6,8,13,5,0,3,4] [15] [] t208251 = true := by
  decide +kernel
def t201898 : CertTree := (.branch false t208257 [(3,t208258),(8,t208259)])
theorem t201898_ok : checkTreeNode 12 85 15 [1,9,2,0,8,6,13,5,0,3,4] [] [] t201898 = true := by
  dsimp only [t201898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208257_ok,t208258_ok,t208259_ok]
  decide +kernel
def t201897 : CertTree := (.branch false t208254 [(3,t208255),(6,t208256)])
theorem t201897_ok : checkTreeNode 12 85 15 [1,9,2,0,6,8,0,5,13,3,4] [] [] t201897 = true := by
  dsimp only [t201897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208254_ok,t208255_ok,t208256_ok]
  decide +kernel
def t201896 : CertTree := (.branch false t208251 [(3,t208252),(8,t208253)])
theorem t201896_ok : checkTreeNode 12 85 15 [1,9,2,0,6,8,13,5,0,3,4] [] [] t201896 = true := by
  dsimp only [t201896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208251_ok,t208252_ok,t208253_ok]
  decide +kernel
def t187410 : CertTree := (.dual 10000 [(769,p 0x44839868a41842082102),(2308,p 0x111ce6122106)] [])
theorem t187410_ok : checkTreeNode 12 85 14 [1,9,2,0,8,6,0,5,13,3,4] [] [] t187410 = true := by
  decide +kernel
def t187409 : CertTree := (.advance 4 6 t201898)
theorem t187409_ok : checkTreeNode 12 85 14 [1,9,2,0,8,6,13,5,0,3,4] [] [] t187409 = true := by
  dsimp only [t187409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201898_ok]
  decide +kernel
def t187408 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t187408_ok : checkTreeNode 12 85 14 [1,9,2,13,8,6,0,5,0,3,4] [] [] t187408 = true := by
  decide +kernel
def t187407 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187407_ok : checkTreeNode 12 85 14 [1,9,2,0,8,6,0,5,0,3,4] [13] [] t187407 = true := by
  decide +kernel
def t187406 : CertTree := (.advance 4 6 t201897)
theorem t187406_ok : checkTreeNode 12 85 14 [1,9,2,0,6,8,0,5,13,3,4] [] [] t187406 = true := by
  dsimp only [t187406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201897_ok]
  decide +kernel
def t187405 : CertTree := (.advance 4 6 t201896)
theorem t187405_ok : checkTreeNode 12 85 14 [1,9,2,0,6,8,13,5,0,3,4] [] [] t187405 = true := by
  dsimp only [t187405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201896_ok]
  decide +kernel
def t187404 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t187404_ok : checkTreeNode 12 85 14 [1,9,2,13,6,8,0,5,0,3,4] [] [] t187404 = true := by
  decide +kernel
def t187403 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187403_ok : checkTreeNode 12 85 14 [1,9,2,0,6,8,0,5,0,3,4] [13] [] t187403 = true := by
  decide +kernel
def t159807 : CertTree := (.branch false t187407 [(3,t187408),(6,t187409),(8,t187410)])
theorem t159807_ok : checkTreeNode 12 85 13 [1,9,2,0,8,6,0,5,0,3,4] [] [] t159807 = true := by
  dsimp only [t159807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187407_ok,t187408_ok,t187409_ok,t187410_ok]
  decide +kernel
def t159806 : CertTree := (.branch false t187403 [(3,t187404),(6,t187405),(8,t187406)])
theorem t159806_ok : checkTreeNode 12 85 13 [1,9,2,0,6,8,0,5,0,3,4] [] [] t159806 = true := by
  dsimp only [t159806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187403_ok,t187404_ok,t187405_ok,t187406_ok]
  decide +kernel
def t121130 : CertTree := (.advance 0 3 t159807)
theorem t121130_ok : checkTreeNode 12 85 12 [1,9,2,0,8,6,0,5,0,3,4] [] [] t121130 = true := by
  dsimp only [t121130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159807_ok]
  decide +kernel
def t121129 : CertTree := (.advance 0 3 t159806)
theorem t121129_ok : checkTreeNode 12 85 12 [1,9,2,0,6,8,0,5,0,3,4] [] [] t121129 = true := by
  dsimp only [t121129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159806_ok]
  decide +kernel
def t83880 : CertTree := (.conflictDup 4 6 8 11)
theorem t83880_ok : checkTreeNode 12 85 11 [1,0,2,0,9,8,6,5,10,3,4] [] [] t83880 = true := by
  decide +kernel
def t83879 : CertTree := (.conflictDup 3 5 5 8)
theorem t83879_ok : checkTreeNode 12 85 11 [1,0,2,10,9,8,6,5,0,3,4] [] [] t83879 = true := by
  decide +kernel
def t83878 : CertTree := (.conflictDup 0 2 6 8)
theorem t83878_ok : checkTreeNode 12 85 11 [1,10,2,0,9,8,6,5,0,3,4] [] [] t83878 = true := by
  decide +kernel
def t83877 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83877_ok : checkTreeNode 12 85 11 [1,0,2,0,9,8,6,5,0,3,4] [10] [] t83877 = true := by
  decide +kernel
def t83876 : CertTree := (.conflictDup 4 6 8 11)
theorem t83876_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,6,5,10,3,4] [] [] t83876 = true := by
  decide +kernel
def t83875 : CertTree := (.conflictDup 2 5 5 8)
theorem t83875_ok : checkTreeNode 12 85 11 [1,0,2,10,8,9,6,5,0,3,4] [] [] t83875 = true := by
  decide +kernel
def t83874 : CertTree := (.conflictDup 0 2 6 8)
theorem t83874_ok : checkTreeNode 12 85 11 [1,10,2,0,8,9,6,5,0,3,4] [] [] t83874 = true := by
  decide +kernel
def t83873 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83873_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,6,5,0,3,4] [10] [] t83873 = true := by
  decide +kernel
def t83872 : CertTree := (.conflictDup 6 8 8 10)
theorem t83872_ok : checkTreeNode 12 85 11 [1,0,2,0,9,6,8,5,10,3,4] [] [] t83872 = true := by
  decide +kernel
def t83871 : CertTree := (.conflictDup 3 5 5 8)
theorem t83871_ok : checkTreeNode 12 85 11 [1,0,2,10,9,6,8,5,0,3,4] [] [] t83871 = true := by
  decide +kernel
def t83870 : CertTree := (.conflictDup 0 3 6 8)
theorem t83870_ok : checkTreeNode 12 85 11 [1,10,2,0,9,6,8,5,0,3,4] [] [] t83870 = true := by
  decide +kernel
def t83869 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83869_ok : checkTreeNode 12 85 11 [1,0,2,0,9,6,8,5,0,3,4] [10] [] t83869 = true := by
  decide +kernel
def t83868 : CertTree := (.conflictDup 6 8 8 10)
theorem t83868_ok : checkTreeNode 12 85 11 [1,0,2,9,0,6,8,5,10,3,4] [] [] t83868 = true := by
  decide +kernel
def t83867 : CertTree := (.conflictDup 3 5 5 8)
theorem t83867_ok : checkTreeNode 12 85 11 [1,0,2,9,10,6,8,5,0,3,4] [] [] t83867 = true := by
  decide +kernel
def t83866 : CertTree := (.conflictDup 0 3 6 8)
theorem t83866_ok : checkTreeNode 12 85 11 [1,10,2,9,0,6,8,5,0,3,4] [] [] t83866 = true := by
  decide +kernel
def t83865 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t83865_ok : checkTreeNode 12 85 11 [1,0,2,9,0,6,8,5,0,3,4] [10] [] t83865 = true := by
  decide +kernel
def t83864 : CertTree := (.advance 1 3 t121130)
theorem t83864_ok : checkTreeNode 12 85 11 [1,9,2,0,8,6,0,5,0,3,4] [] [] t83864 = true := by
  dsimp only [t83864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121130_ok]
  decide +kernel
def t83863 : CertTree := (.conflictDup 5 7 8 11)
theorem t83863_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,8,5,10,3,4] [] [] t83863 = true := by
  decide +kernel
def t83862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83862_ok : checkTreeNode 12 85 11 [1,0,2,10,6,9,8,5,0,3,4] [] [] t83862 = true := by
  decide +kernel
def t83861 : CertTree := (.conflictDup 0 3 6 8)
theorem t83861_ok : checkTreeNode 12 85 11 [1,10,2,0,6,9,8,5,0,3,4] [] [] t83861 = true := by
  decide +kernel
def t83860 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83860_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,8,5,0,3,4] [10] [] t83860 = true := by
  decide +kernel
def t83859 : CertTree := (.advance 1 3 t121129)
theorem t83859_ok : checkTreeNode 12 85 11 [1,9,2,0,6,8,0,5,0,3,4] [] [] t83859 = true := by
  dsimp only [t83859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121129_ok]
  decide +kernel
def t47880 : CertTree := (.conflictDup 5 7 7 9)
theorem t47880_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,6,5,9,3,4] [] [] t47880 = true := by
  decide +kernel
def t47879 : CertTree := (.branch false t83877 [(1,t83878),(3,t83879),(8,t83880)])
theorem t47879_ok : checkTreeNode 12 85 10 [1,0,2,0,9,8,6,5,0,3,4] [] [] t47879 = true := by
  dsimp only [t47879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83877_ok,t83878_ok,t83879_ok,t83880_ok]
  decide +kernel
def t47878 : CertTree := (.conflictDup 2 4 6 8)
theorem t47878_ok : checkTreeNode 12 85 10 [1,0,2,9,0,8,6,5,0,3,4] [] [] t47878 = true := by
  decide +kernel
def t47877 : CertTree := (.conflictDup 1 3 6 8)
theorem t47877_ok : checkTreeNode 12 85 10 [1,9,2,0,0,8,6,5,0,3,4] [] [] t47877 = true := by
  decide +kernel
def t47876 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t47876_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,6,5,0,3,4] [9] [] t47876 = true := by
  decide +kernel
def t47875 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47875_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,6,5,9,3,4] [] [] t47875 = true := by
  decide +kernel
def t47874 : CertTree := (.branch false t83873 [(1,t83874),(3,t83875),(8,t83876)])
theorem t47874_ok : checkTreeNode 12 85 10 [1,0,2,0,8,9,6,5,0,3,4] [] [] t47874 = true := by
  dsimp only [t47874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83873_ok,t83874_ok,t83875_ok,t83876_ok]
  decide +kernel
def t47873 : CertTree := (.conflictDup 2 4 6 8)
theorem t47873_ok : checkTreeNode 12 85 10 [1,0,2,9,8,0,6,5,0,3,4] [] [] t47873 = true := by
  decide +kernel
def t47872 : CertTree := (.conflictDup 1 3 6 8)
theorem t47872_ok : checkTreeNode 12 85 10 [1,9,2,0,8,0,6,5,0,3,4] [] [] t47872 = true := by
  decide +kernel
def t47871 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47871_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,6,5,0,3,4] [9] [] t47871 = true := by
  decide +kernel
def t47870 : CertTree := (.conflictDup 5 7 7 9)
theorem t47870_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,8,5,9,3,4] [] [] t47870 = true := by
  decide +kernel
def t47869 : CertTree := (.branch false t83869 [(1,t83870),(3,t83871),(8,t83872)])
theorem t47869_ok : checkTreeNode 12 85 10 [1,0,2,0,9,6,8,5,0,3,4] [] [] t47869 = true := by
  dsimp only [t47869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83869_ok,t83870_ok,t83871_ok,t83872_ok]
  decide +kernel
def t47868 : CertTree := (.branch false t83865 [(1,t83866),(4,t83867),(8,t83868)])
theorem t47868_ok : checkTreeNode 12 85 10 [1,0,2,9,0,6,8,5,0,3,4] [] [] t47868 = true := by
  dsimp only [t47868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83865_ok,t83866_ok,t83867_ok,t83868_ok]
  decide +kernel
def t47867 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t47867_ok : checkTreeNode 12 85 10 [1,9,2,0,0,6,8,5,0,3,4] [] [] t47867 = true := by
  decide +kernel
def t47866 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t47866_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,8,5,0,3,4] [9] [] t47866 = true := by
  decide +kernel
def t47865 : CertTree := (.conflictDup 4 6 7 9)
theorem t47865_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,0,5,9,3,4] [] [] t47865 = true := by
  decide +kernel
def t47864 : CertTree := (.conflictDup 4 6 6 8)
theorem t47864_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,9,5,0,3,4] [] [] t47864 = true := by
  decide +kernel
def t47863 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47863_ok : checkTreeNode 12 85 10 [1,0,2,9,8,6,0,5,0,3,4] [] [] t47863 = true := by
  decide +kernel
def t47862 : CertTree := (.advance 0 2 t83864)
theorem t47862_ok : checkTreeNode 12 85 10 [1,9,2,0,8,6,0,5,0,3,4] [] [] t47862 = true := by
  dsimp only [t47862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83864_ok]
  decide +kernel
def t47861 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47861_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,0,5,0,3,4] [9] [] t47861 = true := by
  decide +kernel
def t47860 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47860_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,8,5,9,3,4] [] [] t47860 = true := by
  decide +kernel
def t47859 : CertTree := (.branch false t83860 [(1,t83861),(3,t83862),(8,t83863)])
theorem t47859_ok : checkTreeNode 12 85 10 [1,0,2,0,6,9,8,5,0,3,4] [] [] t47859 = true := by
  dsimp only [t47859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83860_ok,t83861_ok,t83862_ok,t83863_ok]
  decide +kernel
def t47858 : CertTree := (.dual 10000 [(588,p 0x5cb4a05a4e4c8314398818c3162882),(294,p 0x5cb4a0524e448314318818c3162882),(147,p 0x16948f1cc50e1882),(368,p 0x16948d18c50e1882),(221,p 0x12948d18c50e1882)] [])
theorem t47858_ok : checkTreeNode 12 85 10 [1,0,2,9,6,0,8,5,0,3,4] [] [] t47858 = true := by
  decide +kernel
def t47857 : CertTree := (.dual 10001 [(769,p 0x5cb4a05a4e44831468c41852082902),(385,p 0x5cb4a0524e44831458a41842082102),(1538,p 0x318c)] [])
theorem t47857_ok : checkTreeNode 12 85 10 [1,9,2,0,6,0,8,5,0,3,4] [] [] t47857 = true := by
  decide +kernel
def t47856 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47856_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,8,5,0,3,4] [9] [] t47856 = true := by
  decide +kernel
def t47855 : CertTree := (.conflictDup 4 6 7 9)
theorem t47855_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,0,5,9,3,4] [] [] t47855 = true := by
  decide +kernel
def t47854 : CertTree := (.conflictDup 4 6 6 8)
theorem t47854_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,9,5,0,3,4] [] [] t47854 = true := by
  decide +kernel
def t47853 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47853_ok : checkTreeNode 12 85 10 [1,0,2,9,6,8,0,5,0,3,4] [] [] t47853 = true := by
  decide +kernel
def t47852 : CertTree := (.advance 0 2 t83859)
theorem t47852_ok : checkTreeNode 12 85 10 [1,9,2,0,6,8,0,5,0,3,4] [] [] t47852 = true := by
  dsimp only [t47852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83859_ok]
  decide +kernel
def t47851 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47851_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,0,5,0,3,4] [9] [] t47851 = true := by
  decide +kernel
def t24457 : CertTree := (.conflictDup 6 8 8 10)
theorem t24457_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,6,5,8,3,4] [] [] t24457 = true := by
  decide +kernel
def t24456 : CertTree := (.branch false t47876 [(1,t47877),(3,t47878),(4,t47879),(8,t47880)])
theorem t24456_ok : checkTreeNode 12 85 9 [1,0,2,0,0,8,6,5,0,3,4] [] [] t24456 = true := by
  dsimp only [t24456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47876_ok,t47877_ok,t47878_ok,t47879_ok,t47880_ok]
  decide +kernel
def t24455 : CertTree := (.branch false t47871 [(1,t47872),(3,t47873),(5,t47874),(8,t47875)])
theorem t24455_ok : checkTreeNode 12 85 9 [1,0,2,0,8,0,6,5,0,3,4] [] [] t24455 = true := by
  dsimp only [t24455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47871_ok,t47872_ok,t47873_ok,t47874_ok,t47875_ok]
  decide +kernel
def t24454 : CertTree := (.dual 10002 [(556,p 0xb96940b49c9a2394818a3162882),(555,p 0xb96940a49c89e314814a3122082),(556,p 0xf14a50e1882)] [])
theorem t24454_ok : checkTreeNode 12 85 9 [1,0,2,8,0,0,6,5,0,3,4] [] [] t24454 = true := by
  decide +kernel
def t24453 : CertTree := (.conflictDup 0 3 6 8)
theorem t24453_ok : checkTreeNode 12 85 9 [1,8,2,0,0,0,6,5,0,3,4] [] [] t24453 = true := by
  decide +kernel
def t24452 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t24452_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,6,5,0,3,4] [8] [] t24452 = true := by
  decide +kernel
def t24451 : CertTree := (.dual 10001 [(196,p 0x2e49cc44f1883162882),(196,p 0x2641cc44d1483122082),(784,p 0x2641cc3cd1483122082),(197,p 0x2241cc3cb1483121882),(392,p 0x41ce18a50e1882)] [])
theorem t24451_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,0,5,8,3,4] [] [] t24451 = true := by
  decide +kernel
def t24450 : CertTree := (.branch false t47866 [(1,t47867),(3,t47868),(4,t47869),(8,t47870)])
theorem t24450_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,8,5,0,3,4] [] [] t24450 = true := by
  dsimp only [t24450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47866_ok,t47867_ok,t47868_ok,t47869_ok,t47870_ok]
  decide +kernel
def t24449 : CertTree := (.branch false t47861 [(1,t47862),(3,t47863),(6,t47864),(8,t47865)])
theorem t24449_ok : checkTreeNode 12 85 9 [1,0,2,0,8,6,0,5,0,3,4] [] [] t24449 = true := by
  dsimp only [t24449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47861_ok,t47862_ok,t47863_ok,t47864_ok,t47865_ok]
  decide +kernel
def t24448 : CertTree := (.dual 10003 [(469,p 0xb96941320e61e314818a3122082),(625,p 0xb96941320e61e314814a3122082),(469,p 0xb94941120e61e314814a3122082),(156,p 0x2239cc14a50e1882)] [])
theorem t24448_ok : checkTreeNode 12 85 9 [1,0,2,8,0,6,0,5,0,3,4] [] [] t24448 = true := by
  decide +kernel
def t24447 : CertTree := (.dual 10002 [(1667,p 0xb96941120e61a58a41842082102),(3333,p 0x739c294a)] [])
theorem t24447_ok : checkTreeNode 12 85 9 [1,8,2,0,0,6,0,5,0,3,4] [] [] t24447 = true := by
  decide +kernel
def t24446 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t24446_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,0,5,0,3,4] [8] [] t24446 = true := by
  decide +kernel
def t24445 : CertTree := (.dual 10001 [(263,p 0x2e990628f1883162882),(790,p 0x2688e628d1483122082),(789,p 0x89e318a14840e1882)] [])
theorem t24445_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,0,5,8,3,4] [] [] t24445 = true := by
  decide +kernel
def t24444 : CertTree := (.branch false t47856 [(1,t47857),(3,t47858),(5,t47859),(8,t47860)])
theorem t24444_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,8,5,0,3,4] [] [] t24444 = true := by
  dsimp only [t24444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47856_ok,t47857_ok,t47858_ok,t47859_ok,t47860_ok]
  decide +kernel
def t24443 : CertTree := (.branch false t47851 [(1,t47852),(3,t47853),(6,t47854),(8,t47855)])
theorem t24443_ok : checkTreeNode 12 85 9 [1,0,2,0,6,8,0,5,0,3,4] [] [] t24443 = true := by
  dsimp only [t24443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47851_ok,t47852_ok,t47853_ok,t47854_ok,t47855_ok]
  decide +kernel
def t24442 : CertTree := (.dual 10000 [(588,p 0xb9694174c8314398818c3162882),(294,p 0xb969415448314318818c3162882),(147,p 0x5a5244f1cc50e1882),(368,p 0x5a523cd18c50e1882),(221,p 0x4a523cd18c50e1882)] [])
theorem t24442_ok : checkTreeNode 12 85 9 [1,0,2,8,6,0,0,5,0,3,4] [] [] t24442 = true := by
  decide +kernel
def t24441 : CertTree := (.dual 10002 [(1667,p 0xb9694113c631458a41842082102),(5000,p 0x1e318c)] [])
theorem t24441_ok : checkTreeNode 12 85 9 [1,8,2,0,6,0,0,5,0,3,4] [] [] t24441 = true := by
  decide +kernel
def t24440 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t24440_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,0,5,0,3,4] [8] [] t24440 = true := by
  decide +kernel
def t11679 : CertTree := (.branch false t24452 [(1,t24453),(3,t24454),(4,t24455),(5,t24456),(8,t24457)])
theorem t11679_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,6,5,0,3,4] [] [] t11679 = true := by
  dsimp only [t11679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24452_ok,t24453_ok,t24454_ok,t24455_ok,t24456_ok,t24457_ok]
  decide +kernel
def t11678 : CertTree := (.branch false t24446 [(1,t24447),(3,t24448),(4,t24449),(6,t24450),(8,t24451)])
theorem t11678_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,5,0,3,4] [] [] t11678 = true := by
  dsimp only [t11678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24446_ok,t24447_ok,t24448_ok,t24449_ok,t24450_ok,t24451_ok]
  decide +kernel
def t11677 : CertTree := (.branch false t24440 [(1,t24441),(3,t24442),(5,t24443),(6,t24444),(8,t24445)])
theorem t11677_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,0,5,0,3,4] [] [] t11677 = true := by
  dsimp only [t11677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24440_ok,t24441_ok,t24442_ok,t24443_ok,t24444_ok,t24445_ok]
  decide +kernel
def t4771 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4771_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,5,6,3,4] [] [] t4771 = true := by
  decide +kernel
def t4770 : CertTree := (.advance 9 11 t11679)
theorem t4770_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,6,5,0,3,4] [] [] t4770 = true := by
  dsimp only [t4770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11679_ok]
  decide +kernel
def t4769 : CertTree := (.advance 9 11 t11678)
theorem t4769_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,0,5,0,3,4] [] [] t4769 = true := by
  dsimp only [t4769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11678_ok]
  decide +kernel
def t4768 : CertTree := (.advance 9 11 t11677)
theorem t4768_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,0,5,0,3,4] [] [] t4768 = true := by
  dsimp only [t4768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11677_ok]
  decide +kernel
def t4767 : CertTree := (.dual 10001 [(263,p 0x172d282e9a2394818a3162882),(1053,p 0x172d282689e314814a3122082),(789,p 0x3cd14a50a1082)] [])
theorem t4767_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,0,5,0,3,4] [] [] t4767 = true := by
  decide +kernel
def t4766 : CertTree := (.conflictDup 0 2 9 11)
theorem t4766_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,0,5,0,3,4] [] [] t4766 = true := by
  decide +kernel
def t4765 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4765_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,5,0,3,4] [6] [] t4765 = true := by
  decide +kernel
def t1728 : CertTree := (.conflictDup 2 4 9 11)
theorem t1728_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,0,0,0,4,3] [] [] t1728 = true := by
  decide +kernel
def t1727 : CertTree := (.conflictDup 1 3 9 11)
theorem t1727_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,0,0,0,4,3] [] [] t1727 = true := by
  decide +kernel
def t1726 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t1726_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,0,0,4,3] [5] [] t1726 = true := by
  decide +kernel
def t1685 : CertTree := (.dual 10002 [(152,p 0x175d33cd1883122082),(454,p 0x175513cd1883122082),(152,p 0x175513cb1483122082),(757,p 0x1544f3cb14830e1882),(606,p 0x113cf34910830e1882)] [])
theorem t1685_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,0,5,3,4] [] [] t1685 = true := by
  decide +kernel
def t1684 : CertTree := (.branch false t4765 [(1,t4766),(3,t4767),(4,t4768),(5,t4769),(6,t4770),(8,t4771)])
theorem t1684_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,5,0,3,4] [] [] t1684 = true := by
  dsimp only [t1684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4765_ok,t4766_ok,t4767_ok,t4768_ok,t4769_ok,t4770_ok,t4771_ok]
  decide +kernel
end Pure12L85
