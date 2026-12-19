import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230239 : CertTree := (.conflictDup 2 5 7 10)
theorem t230239_ok : checkTreeNode 11 72 18 [5,9,1,11,13,3,4,17,6,2] [] [] t230239 = true := by
  decide +kernel
def t230238 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230238_ok : checkTreeNode 11 72 18 [5,9,1,11,13,3,4,0,6,2] [17] [] t230238 = true := by
  decide +kernel
def t229620 : CertTree := (.branch false t230238 [(7,t230239)])
theorem t229620_ok : checkTreeNode 11 72 17 [5,9,1,11,13,3,4,0,6,2] [] [] t229620 = true := by
  dsimp only [t229620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230238_ok,t230239_ok]
  decide +kernel
def t228054 : CertTree := (.advance 4 6 t229620)
theorem t228054_ok : checkTreeNode 11 72 16 [5,9,1,11,13,3,4,0,6,2] [] [] t228054 = true := by
  dsimp only [t228054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229620_ok]
  decide +kernel
def t224964 : CertTree := (.advance 0 3 t228054)
theorem t224964_ok : checkTreeNode 11 72 15 [5,9,1,11,13,3,4,0,6,2] [] [] t224964 = true := by
  dsimp only [t224964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228054_ok]
  decide +kernel
def t218121 : CertTree := (.conflictDup 1 4 7 10)
theorem t218121_ok : checkTreeNode 11 72 14 [5,9,1,11,0,3,4,13,6,2] [] [] t218121 = true := by
  decide +kernel
def t218120 : CertTree := (.advance 0 2 t224964)
theorem t218120_ok : checkTreeNode 11 72 14 [5,9,1,11,13,3,4,0,6,2] [] [] t218120 = true := by
  dsimp only [t218120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224964_ok]
  decide +kernel
def t218119 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218119_ok : checkTreeNode 11 72 14 [5,9,1,11,0,3,4,0,6,2] [13] [] t218119 = true := by
  decide +kernel
def t203800 : CertTree := (.branch false t218119 [(4,t218120),(7,t218121)])
theorem t203800_ok : checkTreeNode 11 72 13 [5,9,1,11,0,3,4,0,6,2] [] [] t203800 = true := by
  dsimp only [t203800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218119_ok,t218120_ok,t218121_ok]
  decide +kernel
def t203799 : CertTree := (.conflictDup 4 7 7 10)
theorem t203799_ok : checkTreeNode 11 72 13 [5,9,1,0,4,3,12,11,6,2] [] [] t203799 = true := by
  decide +kernel
def t203798 : CertTree := (.conflictDup 3 6 7 10)
theorem t203798_ok : checkTreeNode 11 72 13 [5,9,1,12,4,3,0,11,6,2] [] [] t203798 = true := by
  decide +kernel
def t203797 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203797_ok : checkTreeNode 11 72 13 [5,9,1,0,4,3,0,11,6,2] [12] [] t203797 = true := by
  decide +kernel
def t177910 : CertTree := (.conflictDup 0 3 6 8)
theorem t177910_ok : checkTreeNode 11 72 12 [5,9,1,0,0,3,4,11,6,2] [] [] t177910 = true := by
  decide +kernel
def t177909 : CertTree := (.conflictDup 0 2 4 6)
theorem t177909_ok : checkTreeNode 11 72 12 [5,9,1,0,11,3,4,0,6,2] [] [] t177909 = true := by
  decide +kernel
def t177908 : CertTree := (.advance 2 4 t203800)
theorem t177908_ok : checkTreeNode 11 72 12 [5,9,1,11,0,3,4,0,6,2] [] [] t177908 = true := by
  dsimp only [t177908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203800_ok]
  decide +kernel
def t177907 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177907_ok : checkTreeNode 11 72 12 [5,9,1,0,0,3,4,0,6,2] [11] [] t177907 = true := by
  decide +kernel
def t177906 : CertTree := (.branch false t203797 [(3,t203798),(6,t203799)])
theorem t177906_ok : checkTreeNode 11 72 12 [5,9,1,0,4,3,0,11,6,2] [] [] t177906 = true := by
  dsimp only [t177906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203797_ok,t203798_ok,t203799_ok]
  decide +kernel
def t177905 : CertTree := (.conflictDup 0 2 5 7)
theorem t177905_ok : checkTreeNode 11 72 12 [5,9,1,0,4,3,11,0,6,2] [] [] t177905 = true := by
  decide +kernel
def t177904 : CertTree := (.conflictDup 0 3 3 5)
theorem t177904_ok : checkTreeNode 11 72 12 [5,9,1,11,4,3,0,0,6,2] [] [] t177904 = true := by
  decide +kernel
def t177903 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177903_ok : checkTreeNode 11 72 12 [5,9,1,0,4,3,0,0,6,2] [11] [] t177903 = true := by
  decide +kernel
def t177902 : CertTree := (.conflictDup 4 7 7 10)
theorem t177902_ok : checkTreeNode 11 72 12 [5,8,1,0,4,3,11,6,10,2] [] [] t177902 = true := by
  decide +kernel
def t177901 : CertTree := (.conflictDup 2 4 8 10)
theorem t177901_ok : checkTreeNode 11 72 12 [5,8,1,11,4,3,0,6,10,2] [] [] t177901 = true := by
  decide +kernel
def t177900 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t177900_ok : checkTreeNode 11 72 12 [5,8,1,0,4,3,0,6,10,2] [11] [] t177900 = true := by
  decide +kernel
def t143874 : CertTree := (.conflictDup 5 7 7 10)
theorem t143874_ok : checkTreeNode 11 72 11 [6,0,1,0,5,3,10,4,7,2] [] [] t143874 = true := by
  decide +kernel
def t143873 : CertTree := (.conflictDup 2 4 7 9)
theorem t143873_ok : checkTreeNode 11 72 11 [6,0,1,10,5,3,0,4,7,2] [] [] t143873 = true := by
  decide +kernel
def t143872 : CertTree := (.conflictDup 1 3 7 9)
theorem t143872_ok : checkTreeNode 11 72 11 [6,10,1,0,5,3,0,4,7,2] [] [] t143872 = true := by
  decide +kernel
def t143871 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143871_ok : checkTreeNode 11 72 11 [6,0,1,0,5,3,0,4,7,2] [10] [] t143871 = true := by
  decide +kernel
def t143870 : CertTree := (.conflictDup 0 2 8 10)
theorem t143870_ok : checkTreeNode 11 72 11 [5,7,1,0,6,3,0,4,10,2] [] [] t143870 = true := by
  decide +kernel
def t143869 : CertTree := (.conflictDup 0 3 5 7)
theorem t143869_ok : checkTreeNode 11 72 11 [5,7,1,0,6,3,10,4,0,2] [] [] t143869 = true := by
  decide +kernel
def t143868 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t143868_ok : checkTreeNode 11 72 11 [5,7,1,10,6,3,0,4,0,2] [] [] t143868 = true := by
  decide +kernel
def t143867 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143867_ok : checkTreeNode 11 72 11 [5,7,1,0,6,3,0,4,0,2] [10] [] t143867 = true := by
  decide +kernel
def t143866 : CertTree := (.conflictDup 4 7 7 9)
theorem t143866_ok : checkTreeNode 11 72 11 [5,0,1,0,9,3,4,10,6,2] [] [] t143866 = true := by
  decide +kernel
def t143865 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143865_ok : checkTreeNode 11 72 11 [5,0,1,10,9,3,4,0,6,2] [] [] t143865 = true := by
  decide +kernel
def t143864 : CertTree := (.conflictDup 0 3 4 7)
theorem t143864_ok : checkTreeNode 11 72 11 [5,10,1,0,9,3,4,0,6,2] [] [] t143864 = true := by
  decide +kernel
def t143863 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143863_ok : checkTreeNode 11 72 11 [5,0,1,0,9,3,4,0,6,2] [10] [] t143863 = true := by
  decide +kernel
def t143862 : CertTree := (.branch false t177907 [(3,t177908),(4,t177909),(7,t177910)])
theorem t143862_ok : checkTreeNode 11 72 11 [5,9,1,0,0,3,4,0,6,2] [] [] t143862 = true := by
  dsimp only [t143862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177907_ok,t177908_ok,t177909_ok,t177910_ok]
  decide +kernel
def t143861 : CertTree := (.conflictDup 0 3 7 9)
theorem t143861_ok : checkTreeNode 11 72 11 [6,8,1,0,4,3,0,5,10,2] [] [] t143861 = true := by
  decide +kernel
def t143860 : CertTree := (.conflictDup 0 3 6 8)
theorem t143860_ok : checkTreeNode 11 72 11 [6,8,1,0,4,3,10,5,0,2] [] [] t143860 = true := by
  decide +kernel
def t143859 : CertTree := (.conflictDup 0 2 3 5)
theorem t143859_ok : checkTreeNode 11 72 11 [6,8,1,10,4,3,0,5,0,2] [] [] t143859 = true := by
  decide +kernel
def t143858 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143858_ok : checkTreeNode 11 72 11 [6,8,1,0,4,3,0,5,0,2] [10] [] t143858 = true := by
  decide +kernel
def t143857 : CertTree := (.conflictDup 4 7 7 10)
theorem t143857_ok : checkTreeNode 11 72 11 [5,0,1,0,4,3,10,9,6,2] [] [] t143857 = true := by
  decide +kernel
def t143856 : CertTree := (.conflictDup 3 6 7 10)
theorem t143856_ok : checkTreeNode 11 72 11 [5,0,1,10,4,3,0,9,6,2] [] [] t143856 = true := by
  decide +kernel
def t143855 : CertTree := (.conflictDup 0 2 7 9)
theorem t143855_ok : checkTreeNode 11 72 11 [5,10,1,0,4,3,0,9,6,2] [] [] t143855 = true := by
  decide +kernel
def t143854 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143854_ok : checkTreeNode 11 72 11 [5,0,1,0,4,3,0,9,6,2] [10] [] t143854 = true := by
  decide +kernel
def t143853 : CertTree := (.conflictDup 4 7 7 9)
theorem t143853_ok : checkTreeNode 11 72 11 [5,0,1,0,4,3,9,10,6,2] [] [] t143853 = true := by
  decide +kernel
def t143852 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143852_ok : checkTreeNode 11 72 11 [5,0,1,10,4,3,9,0,6,2] [] [] t143852 = true := by
  decide +kernel
def t143851 : CertTree := (.conflictDup 0 3 4 7)
theorem t143851_ok : checkTreeNode 11 72 11 [5,10,1,0,4,3,9,0,6,2] [] [] t143851 = true := by
  decide +kernel
def t143850 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143850_ok : checkTreeNode 11 72 11 [5,0,1,0,4,3,9,0,6,2] [10] [] t143850 = true := by
  decide +kernel
def t143849 : CertTree := (.branch false t177903 [(3,t177904),(6,t177905),(7,t177906)])
theorem t143849_ok : checkTreeNode 11 72 11 [5,9,1,0,4,3,0,0,6,2] [] [] t143849 = true := by
  dsimp only [t143849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177903_ok,t177904_ok,t177905_ok,t177906_ok]
  decide +kernel
def t143848 : CertTree := (.branch false t177900 [(3,t177901),(6,t177902)])
theorem t143848_ok : checkTreeNode 11 72 11 [5,8,1,0,4,3,0,6,10,2] [] [] t143848 = true := by
  dsimp only [t143848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177900_ok,t177901_ok,t177902_ok]
  decide +kernel
def t143847 : CertTree := (.conflictDup 0 2 5 7)
theorem t143847_ok : checkTreeNode 11 72 11 [5,8,1,0,4,3,10,6,0,2] [] [] t143847 = true := by
  decide +kernel
def t143846 : CertTree := (.conflictDup 0 3 3 5)
theorem t143846_ok : checkTreeNode 11 72 11 [5,8,1,10,4,3,0,6,0,2] [] [] t143846 = true := by
  decide +kernel
def t143845 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143845_ok : checkTreeNode 11 72 11 [5,8,1,0,4,3,0,6,0,2] [10] [] t143845 = true := by
  decide +kernel
def t104469 : CertTree := (.branch false t143871 [(1,t143872),(3,t143873),(6,t143874)])
theorem t104469_ok : checkTreeNode 11 72 10 [6,0,1,0,5,3,0,4,7,2] [] [] t104469 = true := by
  dsimp only [t104469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143871_ok,t143872_ok,t143873_ok,t143874_ok]
  decide +kernel
def t104468 : CertTree := (.conflictDup 4 6 8 10)
theorem t104468_ok : checkTreeNode 11 72 10 [7,5,1,0,8,3,0,4,9,2] [] [] t104468 = true := by
  decide +kernel
def t104467 : CertTree := (.conflictDup 0 3 6 8)
theorem t104467_ok : checkTreeNode 11 72 10 [7,5,1,0,8,3,9,4,0,2] [] [] t104467 = true := by
  decide +kernel
def t104466 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t104466_ok : checkTreeNode 11 72 10 [7,5,1,9,8,3,0,4,0,2] [] [] t104466 = true := by
  decide +kernel
def t104465 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104465_ok : checkTreeNode 11 72 10 [7,5,1,0,8,3,0,4,0,2] [9] [] t104465 = true := by
  decide +kernel
def t104464 : CertTree := (.branch false t143867 [(3,t143868),(6,t143869),(8,t143870)])
theorem t104464_ok : checkTreeNode 11 72 10 [5,7,1,0,6,3,0,4,0,2] [] [] t104464 = true := by
  dsimp only [t104464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143867_ok,t143868_ok,t143869_ok,t143870_ok]
  decide +kernel
def t104463 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t104463_ok : checkTreeNode 11 72 10 [5,0,1,0,0,3,4,9,6,2] [] [] t104463 = true := by
  decide +kernel
def t104462 : CertTree := (.branch false t143863 [(1,t143864),(3,t143865),(7,t143866)])
theorem t104462_ok : checkTreeNode 11 72 10 [5,0,1,0,9,3,4,0,6,2] [] [] t104462 = true := by
  dsimp only [t104462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143863_ok,t143864_ok,t143865_ok,t143866_ok]
  decide +kernel
def t104461 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0x1884)] [])
theorem t104461_ok : checkTreeNode 11 72 10 [5,0,1,9,0,3,4,0,6,2] [] [] t104461 = true := by
  decide +kernel
def t104460 : CertTree := (.advance 1 3 t143862)
theorem t104460_ok : checkTreeNode 11 72 10 [5,9,1,0,0,3,4,0,6,2] [] [] t104460 = true := by
  dsimp only [t104460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143862_ok]
  decide +kernel
def t104459 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t104459_ok : checkTreeNode 11 72 10 [5,0,1,0,0,3,4,0,6,2] [9] [] t104459 = true := by
  decide +kernel
def t104458 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104458_ok : checkTreeNode 11 72 10 [6,0,1,0,4,3,9,5,8,2] [] [] t104458 = true := by
  decide +kernel
def t104457 : CertTree := (.conflictDup 2 4 8 10)
theorem t104457_ok : checkTreeNode 11 72 10 [6,0,1,9,4,3,0,5,8,2] [] [] t104457 = true := by
  decide +kernel
def t104456 : CertTree := (.conflictDup 1 3 8 10)
theorem t104456_ok : checkTreeNode 11 72 10 [6,9,1,0,4,3,0,5,8,2] [] [] t104456 = true := by
  decide +kernel
def t104455 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104455_ok : checkTreeNode 11 72 10 [6,0,1,0,4,3,0,5,8,2] [9] [] t104455 = true := by
  decide +kernel
def t104454 : CertTree := (.branch false t143858 [(3,t143859),(6,t143860),(8,t143861)])
theorem t104454_ok : checkTreeNode 11 72 10 [6,8,1,0,4,3,0,5,0,2] [] [] t104454 = true := by
  dsimp only [t104454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143858_ok,t143859_ok,t143860_ok,t143861_ok]
  decide +kernel
def t104453 : CertTree := (.branch false t143854 [(1,t143855),(3,t143856),(6,t143857)])
theorem t104453_ok : checkTreeNode 11 72 10 [5,0,1,0,4,3,0,9,6,2] [] [] t104453 = true := by
  dsimp only [t104453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143854_ok,t143855_ok,t143856_ok,t143857_ok]
  decide +kernel
def t104452 : CertTree := (.branch false t143850 [(1,t143851),(3,t143852),(7,t143853)])
theorem t104452_ok : checkTreeNode 11 72 10 [5,0,1,0,4,3,9,0,6,2] [] [] t104452 = true := by
  dsimp only [t104452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143850_ok,t143851_ok,t143852_ok,t143853_ok]
  decide +kernel
def t104451 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t104451_ok : checkTreeNode 11 72 10 [5,0,1,9,4,3,0,0,6,2] [] [] t104451 = true := by
  decide +kernel
def t104450 : CertTree := (.advance 1 3 t143849)
theorem t104450_ok : checkTreeNode 11 72 10 [5,9,1,0,4,3,0,0,6,2] [] [] t104450 = true := by
  dsimp only [t104450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143849_ok]
  decide +kernel
def t104449 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104449_ok : checkTreeNode 11 72 10 [5,0,1,0,4,3,0,0,6,2] [9] [] t104449 = true := by
  decide +kernel
def t104448 : CertTree := (.conflictDup 4 7 7 10)
theorem t104448_ok : checkTreeNode 11 72 10 [5,0,1,0,4,3,9,6,8,2] [] [] t104448 = true := by
  decide +kernel
def t104447 : CertTree := (.conflictDup 2 4 8 10)
theorem t104447_ok : checkTreeNode 11 72 10 [5,0,1,9,4,3,0,6,8,2] [] [] t104447 = true := by
  decide +kernel
def t104446 : CertTree := (.conflictDup 1 3 8 10)
theorem t104446_ok : checkTreeNode 11 72 10 [5,9,1,0,4,3,0,6,8,2] [] [] t104446 = true := by
  decide +kernel
def t104445 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104445_ok : checkTreeNode 11 72 10 [5,0,1,0,4,3,0,6,8,2] [9] [] t104445 = true := by
  decide +kernel
def t104444 : CertTree := (.branch false t143845 [(3,t143846),(6,t143847),(8,t143848)])
theorem t104444_ok : checkTreeNode 11 72 10 [5,8,1,0,4,3,0,6,0,2] [] [] t104444 = true := by
  dsimp only [t104444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143845_ok,t143846_ok,t143847_ok,t143848_ok]
  decide +kernel
def t65576 : CertTree := (.conflictDup 5 7 7 10)
theorem t65576_ok : checkTreeNode 11 72 9 [6,0,1,0,0,3,8,4,5,2] [] [] t65576 = true := by
  decide +kernel
def t65575 : CertTree := (.conflictDup 4 6 7 10)
theorem t65575_ok : checkTreeNode 11 72 9 [6,0,1,0,8,3,0,4,5,2] [] [] t65575 = true := by
  decide +kernel
def t65574 : CertTree := (.conflictDup 2 4 7 9)
theorem t65574_ok : checkTreeNode 11 72 9 [6,0,1,8,0,3,0,4,5,2] [] [] t65574 = true := by
  decide +kernel
def t65573 : CertTree := (.conflictDup 1 3 7 9)
theorem t65573_ok : checkTreeNode 11 72 9 [6,8,1,0,0,3,0,4,5,2] [] [] t65573 = true := by
  decide +kernel
def t65572 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65572_ok : checkTreeNode 11 72 9 [6,0,1,0,0,3,0,4,5,2] [8] [] t65572 = true := by
  decide +kernel
def t65571 : CertTree := (.advance 8 10 t104469)
theorem t65571_ok : checkTreeNode 11 72 9 [6,0,1,0,5,3,0,4,7,2] [] [] t65571 = true := by
  dsimp only [t65571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104469_ok]
  decide +kernel
def t65570 : CertTree := (.conflictDup 0 2 7 9)
theorem t65570_ok : checkTreeNode 11 72 9 [7,5,1,0,0,3,0,4,8,2] [] [] t65570 = true := by
  decide +kernel
def t65569 : CertTree := (.conflictDup 0 2 6 8)
theorem t65569_ok : checkTreeNode 11 72 9 [7,5,1,0,0,3,8,4,0,2] [] [] t65569 = true := by
  decide +kernel
def t65568 : CertTree := (.branch false t104465 [(3,t104466),(6,t104467),(8,t104468)])
theorem t65568_ok : checkTreeNode 11 72 9 [7,5,1,0,8,3,0,4,0,2] [] [] t65568 = true := by
  dsimp only [t65568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104465_ok,t104466_ok,t104467_ok,t104468_ok]
  decide +kernel
def t65567 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65567_ok : checkTreeNode 11 72 9 [7,5,1,8,0,3,0,4,0,2] [] [] t65567 = true := by
  decide +kernel
def t65566 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65566_ok : checkTreeNode 11 72 9 [7,5,1,0,0,3,0,4,0,2] [8] [] t65566 = true := by
  decide +kernel
def t65565 : CertTree := (.advance 4 6 t104464)
theorem t65565_ok : checkTreeNode 11 72 9 [5,7,1,0,6,3,0,4,0,2] [] [] t65565 = true := by
  dsimp only [t65565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104464_ok]
  decide +kernel
def t65564 : CertTree := (.conflictDup 0 3 7 9)
theorem t65564_ok : checkTreeNode 11 72 9 [5,6,1,0,0,3,0,4,8,2] [] [] t65564 = true := by
  decide +kernel
def t65563 : CertTree := (.conflictDup 0 3 6 8)
theorem t65563_ok : checkTreeNode 11 72 9 [5,6,1,0,0,3,8,4,0,2] [] [] t65563 = true := by
  decide +kernel
def t65562 : CertTree := (.conflictDup 0 2 4 6)
theorem t65562_ok : checkTreeNode 11 72 9 [5,6,1,0,8,3,0,4,0,2] [] [] t65562 = true := by
  decide +kernel
def t65561 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65561_ok : checkTreeNode 11 72 9 [5,6,1,8,0,3,0,4,0,2] [] [] t65561 = true := by
  decide +kernel
def t65560 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65560_ok : checkTreeNode 11 72 9 [5,6,1,0,0,3,0,4,0,2] [8] [] t65560 = true := by
  decide +kernel
def t65559 : CertTree := (.branch false t104459 [(1,t104460),(3,t104461),(4,t104462),(7,t104463)])
theorem t65559_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,4,0,6,2] [] [] t65559 = true := by
  dsimp only [t65559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104459_ok,t104460_ok,t104461_ok,t104462_ok,t104463_ok]
  decide +kernel
def t65558 : CertTree := (.branch false t104455 [(1,t104456),(3,t104457),(6,t104458)])
theorem t65558_ok : checkTreeNode 11 72 9 [6,0,1,0,4,3,0,5,8,2] [] [] t65558 = true := by
  dsimp only [t65558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104455_ok,t104456_ok,t104457_ok,t104458_ok]
  decide +kernel
def t65557 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t65557_ok : checkTreeNode 11 72 9 [6,0,1,0,4,3,8,5,0,2] [] [] t65557 = true := by
  decide +kernel
def t65556 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t65556_ok : checkTreeNode 11 72 9 [6,0,1,8,4,3,0,5,0,2] [] [] t65556 = true := by
  decide +kernel
def t65555 : CertTree := (.advance 1 3 t104454)
theorem t65555_ok : checkTreeNode 11 72 9 [6,8,1,0,4,3,0,5,0,2] [] [] t65555 = true := by
  dsimp only [t65555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104454_ok]
  decide +kernel
def t65554 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t65554_ok : checkTreeNode 11 72 9 [6,0,1,0,4,3,0,5,0,2] [8] [] t65554 = true := by
  decide +kernel
def t65553 : CertTree := (.branch false t104449 [(1,t104450),(3,t104451),(6,t104452),(7,t104453)])
theorem t65553_ok : checkTreeNode 11 72 9 [5,0,1,0,4,3,0,0,6,2] [] [] t65553 = true := by
  dsimp only [t65553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104449_ok,t104450_ok,t104451_ok,t104452_ok,t104453_ok]
  decide +kernel
def t65552 : CertTree := (.branch false t104445 [(1,t104446),(3,t104447),(6,t104448)])
theorem t65552_ok : checkTreeNode 11 72 9 [5,0,1,0,4,3,0,6,8,2] [] [] t65552 = true := by
  dsimp only [t65552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104445_ok,t104446_ok,t104447_ok,t104448_ok]
  decide +kernel
def t65551 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t65551_ok : checkTreeNode 11 72 9 [5,0,1,0,4,3,8,6,0,2] [] [] t65551 = true := by
  decide +kernel
def t65550 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t65550_ok : checkTreeNode 11 72 9 [5,0,1,8,4,3,0,6,0,2] [] [] t65550 = true := by
  decide +kernel
def t65549 : CertTree := (.advance 1 3 t104444)
theorem t65549_ok : checkTreeNode 11 72 9 [5,8,1,0,4,3,0,6,0,2] [] [] t65549 = true := by
  dsimp only [t65549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104444_ok]
  decide +kernel
def t65548 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t65548_ok : checkTreeNode 11 72 9 [5,0,1,0,4,3,0,6,0,2] [8] [] t65548 = true := by
  decide +kernel
def t34597 : CertTree := (.branch false t65572 [(1,t65573),(3,t65574),(4,t65575),(6,t65576)])
theorem t34597_ok : checkTreeNode 11 72 8 [6,0,1,0,0,3,0,4,5,2] [] [] t34597 = true := by
  dsimp only [t34597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65572_ok,t65573_ok,t65574_ok,t65575_ok,t65576_ok]
  decide +kernel
def t34596 : CertTree := (.advance 4 6 t65571)
theorem t34596_ok : checkTreeNode 11 72 8 [6,0,1,0,5,3,0,4,7,2] [] [] t34596 = true := by
  dsimp only [t34596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65571_ok]
  decide +kernel
def t34595 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t34595_ok : checkTreeNode 11 72 8 [6,0,1,0,5,3,7,4,0,2] [] [] t34595 = true := by
  decide +kernel
def t34594 : CertTree := (.conflictDup 2 4 4 6)
theorem t34594_ok : checkTreeNode 11 72 8 [6,0,1,7,5,3,0,4,0,2] [] [] t34594 = true := by
  decide +kernel
def t34593 : CertTree := (.conflictDup 1 3 4 6)
theorem t34593_ok : checkTreeNode 11 72 8 [6,7,1,0,5,3,0,4,0,2] [] [] t34593 = true := by
  decide +kernel
def t34592 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34592_ok : checkTreeNode 11 72 8 [6,0,1,0,5,3,0,4,0,2] [7] [] t34592 = true := by
  decide +kernel
def t34591 : CertTree := (.dual 9 [(1,p 0x2239cc34b1483084107),(2,p 0x111ce61a4884187)] [])
theorem t34591_ok : checkTreeNode 11 72 8 [0,5,1,0,0,3,0,4,7,2] [] [] t34591 = true := by
  decide +kernel
def t34590 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c44f18830a410b),(3,p 0x2a52503c91083084107)] [])
theorem t34590_ok : checkTreeNode 11 72 8 [0,5,1,0,0,3,7,4,0,2] [] [] t34590 = true := by
  decide +kernel
def t34589 : CertTree := (.dual 10002 [(667,p 0xa94941524e610728d18830c4109),(666,p 0x54a4a088e73091083084107),(667,p 0x2a52504473984884187)] [])
theorem t34589_ok : checkTreeNode 11 72 8 [0,5,1,0,7,3,0,4,0,2] [] [] t34589 = true := by
  decide +kernel
def t34588 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t34588_ok : checkTreeNode 11 72 8 [0,5,1,7,0,3,0,4,0,2] [] [] t34588 = true := by
  decide +kernel
def t34587 : CertTree := (.branch false t65566 [(3,t65567),(4,t65568),(6,t65569),(8,t65570)])
theorem t34587_ok : checkTreeNode 11 72 8 [7,5,1,0,0,3,0,4,0,2] [] [] t34587 = true := by
  dsimp only [t34587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65566_ok,t65567_ok,t65568_ok,t65569_ok,t65570_ok]
  decide +kernel
def t34586 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t34586_ok : checkTreeNode 11 72 8 [0,5,1,0,0,3,0,4,0,2] [7] [] t34586 = true := by
  decide +kernel
def t34585 : CertTree := (.conflictDup 5 7 7 9)
theorem t34585_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,7,4,6,2] [] [] t34585 = true := by
  decide +kernel
def t34584 : CertTree := (.conflictDup 4 6 7 9)
theorem t34584_ok : checkTreeNode 11 72 8 [5,0,1,0,7,3,0,4,6,2] [] [] t34584 = true := by
  decide +kernel
def t34583 : CertTree := (.conflictDup 2 4 8 10)
theorem t34583_ok : checkTreeNode 11 72 8 [5,0,1,7,0,3,0,4,6,2] [] [] t34583 = true := by
  decide +kernel
def t34582 : CertTree := (.conflictDup 1 3 8 10)
theorem t34582_ok : checkTreeNode 11 72 8 [5,7,1,0,0,3,0,4,6,2] [] [] t34582 = true := by
  decide +kernel
def t34581 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34581_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,0,4,6,2] [7] [] t34581 = true := by
  decide +kernel
def t34580 : CertTree := (.conflictDup 4 6 8 10)
theorem t34580_ok : checkTreeNode 11 72 8 [5,0,1,0,6,3,0,4,7,2] [] [] t34580 = true := by
  decide +kernel
def t34579 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t34579_ok : checkTreeNode 11 72 8 [5,0,1,0,6,3,7,4,0,2] [] [] t34579 = true := by
  decide +kernel
def t34578 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34578_ok : checkTreeNode 11 72 8 [5,0,1,7,6,3,0,4,0,2] [] [] t34578 = true := by
  decide +kernel
def t34577 : CertTree := (.advance 1 3 t65565)
theorem t34577_ok : checkTreeNode 11 72 8 [5,7,1,0,6,3,0,4,0,2] [] [] t34577 = true := by
  dsimp only [t34577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65565_ok]
  decide +kernel
def t34576 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34576_ok : checkTreeNode 11 72 8 [5,0,1,0,6,3,0,4,0,2] [7] [] t34576 = true := by
  decide +kernel
def t34575 : CertTree := (.branch false t65560 [(3,t65561),(4,t65562),(6,t65563),(8,t65564)])
theorem t34575_ok : checkTreeNode 11 72 8 [5,6,1,0,0,3,0,4,0,2] [] [] t34575 = true := by
  dsimp only [t34575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65560_ok,t65561_ok,t65562_ok,t65563_ok,t65564_ok]
  decide +kernel
def t34574 : CertTree := (.advance 8 10 t65559)
theorem t34574_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,4,0,6,2] [] [] t34574 = true := by
  dsimp only [t34574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65559_ok]
  decide +kernel
def t34573 : CertTree := (.branch false t65554 [(1,t65555),(3,t65556),(6,t65557),(8,t65558)])
theorem t34573_ok : checkTreeNode 11 72 8 [6,0,1,0,4,3,0,5,0,2] [] [] t34573 = true := by
  dsimp only [t34573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65554_ok,t65555_ok,t65556_ok,t65557_ok,t65558_ok]
  decide +kernel
def t34572 : CertTree := (.advance 8 10 t65553)
theorem t34572_ok : checkTreeNode 11 72 8 [5,0,1,0,4,3,0,0,6,2] [] [] t34572 = true := by
  dsimp only [t34572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65553_ok]
  decide +kernel
def t34571 : CertTree := (.branch false t65548 [(1,t65549),(3,t65550),(6,t65551),(8,t65552)])
theorem t34571_ok : checkTreeNode 11 72 8 [5,0,1,0,4,3,0,6,0,2] [] [] t34571 = true := by
  dsimp only [t34571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65548_ok,t65549_ok,t65550_ok,t65551_ok,t65552_ok]
  decide +kernel
def t15384 : CertTree := (.conflictDup 5 7 7 9)
theorem t15384_ok : checkTreeNode 11 72 7 [0,0,1,0,0,3,6,4,5,2] [] [] t15384 = true := by
  decide +kernel
def t15383 : CertTree := (.conflictDup 4 6 7 9)
theorem t15383_ok : checkTreeNode 11 72 7 [0,0,1,0,6,3,0,4,5,2] [] [] t15383 = true := by
  decide +kernel
def t15382 : CertTree := (.conflictDup 2 4 8 10)
theorem t15382_ok : checkTreeNode 11 72 7 [0,0,1,6,0,3,0,4,5,2] [] [] t15382 = true := by
  decide +kernel
def t15381 : CertTree := (.conflictDup 1 3 8 10)
theorem t15381_ok : checkTreeNode 11 72 7 [0,6,1,0,0,3,0,4,5,2] [] [] t15381 = true := by
  decide +kernel
def t15380 : CertTree := (.advance 8 10 t34597)
theorem t15380_ok : checkTreeNode 11 72 7 [6,0,1,0,0,3,0,4,5,2] [] [] t15380 = true := by
  dsimp only [t15380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34597_ok]
  decide +kernel
def t15379 : CertTree := (.dual 30 [(1,p 0x54a39889e31062cb),(2,p 0x54839879a2906249),(2,p 0xf1ce61a29081c7),(1,p 0x1ce7162108145),(9,p 0x3)] [])
theorem t15379_ok : checkTreeNode 11 72 7 [0,0,1,0,0,3,0,4,5,2] [6] [] t15379 = true := by
  decide +kernel
def t15378 : CertTree := (.conflictDup 4 6 8 10)
theorem t15378_ok : checkTreeNode 11 72 7 [0,0,1,0,5,3,0,4,6,2] [] [] t15378 = true := by
  decide +kernel
def t15377 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e31062cb),(2,p 0x2a525029271a2906249),(2,p 0x54a4a029081c7),(1,p 0xa4a42108145),(9,p 0x3)] [])
theorem t15377_ok : checkTreeNode 11 72 7 [0,0,1,0,5,3,6,4,0,2] [] [] t15377 = true := by
  decide +kernel
def t15376 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c82cb),(2,p 0x2a525054839839ca249),(2,p 0x1529281e39cc1c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t15376_ok : checkTreeNode 11 72 7 [0,0,1,6,5,3,0,4,0,2] [] [] t15376 = true := by
  decide +kernel
def t15375 : CertTree := (.dual 10000 [(638,p 0xa94941528e614728f18830c410b),(213,p 0xa94941520e610728d18830c410b),(1170,p 0x149485),(3405,p 0x3)] [])
theorem t15375_ok : checkTreeNode 11 72 7 [0,6,1,0,5,3,0,4,0,2] [] [] t15375 = true := by
  decide +kernel
def t15374 : CertTree := (.branch false t34592 [(1,t34593),(3,t34594),(6,t34595),(8,t34596)])
theorem t15374_ok : checkTreeNode 11 72 7 [6,0,1,0,5,3,0,4,0,2] [] [] t15374 = true := by
  dsimp only [t15374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34592_ok,t34593_ok,t34594_ok,t34595_ok,t34596_ok]
  decide +kernel
def t15373 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e31062cb),(2,p 0x1529282a41cc1ce51a2906249),(2,p 0x2a52503c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t15373_ok : checkTreeNode 11 72 7 [0,0,1,0,5,3,0,4,0,2] [6] [] t15373 = true := by
  decide +kernel
def t15372 : CertTree := (.branch false t34586 [(0,t34587),(3,t34588),(4,t34589),(6,t34590),(8,t34591)])
theorem t15372_ok : checkTreeNode 11 72 7 [0,5,1,0,0,3,0,4,0,2] [] [] t15372 = true := by
  dsimp only [t15372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34586_ok,t34587_ok,t34588_ok,t34589_ok,t34590_ok,t34591_ok]
  decide +kernel
def t15371 : CertTree := (.branch false t34581 [(1,t34582),(3,t34583),(4,t34584),(6,t34585)])
theorem t15371_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,0,4,6,2] [] [] t15371 = true := by
  dsimp only [t15371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34581_ok,t34582_ok,t34583_ok,t34584_ok,t34585_ok]
  decide +kernel
def t15370 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44d1883122082)] [])
theorem t15370_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,6,4,0,2] [] [] t15370 = true := by
  decide +kernel
def t15369 : CertTree := (.branch false t34576 [(1,t34577),(3,t34578),(6,t34579),(8,t34580)])
theorem t15369_ok : checkTreeNode 11 72 7 [5,0,1,0,6,3,0,4,0,2] [] [] t15369 = true := by
  dsimp only [t15369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34576_ok,t34577_ok,t34578_ok,t34579_ok,t34580_ok]
  decide +kernel
def t15368 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15368_ok : checkTreeNode 11 72 7 [5,0,1,6,0,3,0,4,0,2] [] [] t15368 = true := by
  decide +kernel
def t15367 : CertTree := (.advance 1 3 t34575)
theorem t15367_ok : checkTreeNode 11 72 7 [5,6,1,0,0,3,0,4,0,2] [] [] t15367 = true := by
  dsimp only [t15367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34575_ok]
  decide +kernel
def t15366 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t15366_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,0,4,0,2] [6] [] t15366 = true := by
  decide +kernel
def t15365 : CertTree := (.advance 5 7 t34574)
theorem t15365_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,4,0,6,2] [] [] t15365 = true := by
  dsimp only [t15365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34574_ok]
  decide +kernel
def t15364 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44d1883122082)] [])
theorem t15364_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,4,6,0,2] [] [] t15364 = true := by
  decide +kernel
def t15363 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t15363_ok : checkTreeNode 11 72 7 [5,0,1,0,6,3,4,0,0,2] [] [] t15363 = true := by
  decide +kernel
def t15362 : CertTree := (.conflictDup 2 4 5 7)
theorem t15362_ok : checkTreeNode 11 72 7 [5,0,1,6,0,3,4,0,0,2] [] [] t15362 = true := by
  decide +kernel
def t15361 : CertTree := (.conflictDup 1 3 5 7)
theorem t15361_ok : checkTreeNode 11 72 7 [5,6,1,0,0,3,4,0,0,2] [] [] t15361 = true := by
  decide +kernel
def t15360 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t15360_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,4,0,0,2] [6] [] t15360 = true := by
  decide +kernel
def t15359 : CertTree := (.dual 10000 [(714,p 0x2a51cc28e51e390634d),(715,p 0x1c7),(3571,p 0x3)] [])
theorem t15359_ok : checkTreeNode 11 72 7 [0,0,1,0,4,3,0,5,6,2] [] [] t15359 = true := by
  decide +kernel
def t15358 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e31062cb),(2,p 0x2a525029271a2906249),(2,p 0x54a4a029081c7),(1,p 0xa4a42108145),(9,p 0x3)] [])
theorem t15358_ok : checkTreeNode 11 72 7 [0,0,1,0,4,3,6,5,0,2] [] [] t15358 = true := by
  decide +kernel
def t15357 : CertTree := (.conflictDup 2 4 4 6)
theorem t15357_ok : checkTreeNode 11 72 7 [0,0,1,6,4,3,0,5,0,2] [] [] t15357 = true := by
  decide +kernel
def t15356 : CertTree := (.conflictDup 1 3 4 6)
theorem t15356_ok : checkTreeNode 11 72 7 [0,6,1,0,4,3,0,5,0,2] [] [] t15356 = true := by
  decide +kernel
def t15355 : CertTree := (.advance 4 6 t34573)
theorem t15355_ok : checkTreeNode 11 72 7 [6,0,1,0,4,3,0,5,0,2] [] [] t15355 = true := by
  dsimp only [t15355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34573_ok]
  decide +kernel
def t15354 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e31062cb),(2,p 0x1529282a41cc1ce51a2906249),(2,p 0x2a52503c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t15354_ok : checkTreeNode 11 72 7 [0,0,1,0,4,3,0,5,0,2] [6] [] t15354 = true := by
  decide +kernel
def t15353 : CertTree := (.advance 4 6 t34572)
theorem t15353_ok : checkTreeNode 11 72 7 [5,0,1,0,4,3,0,0,6,2] [] [] t15353 = true := by
  dsimp only [t15353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34572_ok]
  decide +kernel
def t15352 : CertTree := (.advance 4 6 t34571)
theorem t15352_ok : checkTreeNode 11 72 7 [5,0,1,0,4,3,0,6,0,2] [] [] t15352 = true := by
  dsimp only [t15352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34571_ok]
  decide +kernel
def t15351 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t15351_ok : checkTreeNode 11 72 7 [5,0,1,0,4,3,6,0,0,2] [] [] t15351 = true := by
  decide +kernel
def t15350 : CertTree := (.conflictDup 2 4 4 6)
theorem t15350_ok : checkTreeNode 11 72 7 [5,0,1,6,4,3,0,0,0,2] [] [] t15350 = true := by
  decide +kernel
def t15349 : CertTree := (.conflictDup 1 3 4 6)
theorem t15349_ok : checkTreeNode 11 72 7 [5,6,1,0,4,3,0,0,0,2] [] [] t15349 = true := by
  decide +kernel
def t15348 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t15348_ok : checkTreeNode 11 72 7 [5,0,1,0,4,3,0,0,0,2] [6] [] t15348 = true := by
  decide +kernel
def t5244 : CertTree := (.branch false t15379 [(0,t15380),(1,t15381),(3,t15382),(4,t15383),(6,t15384)])
theorem t5244_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,0,4,5,2] [] [] t5244 = true := by
  dsimp only [t5244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15379_ok,t15380_ok,t15381_ok,t15382_ok,t15383_ok,t15384_ok]
  decide +kernel
def t5243 : CertTree := (.dual 10001 [(435,p 0x15292814938a49889e31062cb),(326,p 0x15292814938a49889a2906249),(326,p 0xa94940a49c79a2906249),(326,p 0xa94940a49c79221061c7)] [])
theorem t5243_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,5,4,0,2] [] [] t5243 = true := by
  decide +kernel
def t5242 : CertTree := (.branch false t15373 [(0,t15374),(1,t15375),(3,t15376),(6,t15377),(8,t15378)])
theorem t5242_ok : checkTreeNode 11 72 6 [0,0,1,0,5,3,0,4,0,2] [] [] t5242 = true := by
  dsimp only [t5242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15373_ok,t15374_ok,t15375_ok,t15376_ok,t15377_ok,t15378_ok]
  decide +kernel
def t5241 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5241_ok : checkTreeNode 11 72 6 [0,0,1,5,0,3,0,4,0,2] [] [] t5241 = true := by
  decide +kernel
def t5240 : CertTree := (.advance 1 3 t15372)
theorem t5240_ok : checkTreeNode 11 72 6 [0,5,1,0,0,3,0,4,0,2] [] [] t5240 = true := by
  dsimp only [t5240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15372_ok]
  decide +kernel
def t5239 : CertTree := (.branch false t15366 [(1,t15367),(3,t15368),(4,t15369),(6,t15370),(8,t15371)])
theorem t5239_ok : checkTreeNode 11 72 6 [5,0,1,0,0,3,0,4,0,2] [] [] t5239 = true := by
  dsimp only [t5239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15366_ok,t15367_ok,t15368_ok,t15369_ok,t15370_ok,t15371_ok]
  decide +kernel
def t5238 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e31062cb),(2,p 0x2a525054839879a2906249),(2,p 0xa94940f1ce61a29081c7),(1,p 0x52521ce7162108145),(9,p 0x3)] [])
theorem t5238_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,0,4,0,2] [5] [] t5238 = true := by
  decide +kernel
def t5237 : CertTree := (.conflictDup 5 7 8 10)
theorem t5237_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,4,0,5,2] [] [] t5237 = true := by
  decide +kernel
def t5236 : CertTree := (.dual 10001 [(435,p 0x15292814938a49889e31062cb),(326,p 0x15292814938a49889a2906249),(326,p 0xa94940a49c79a2906249),(326,p 0xa94940a49c79221061c7)] [])
theorem t5236_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,4,5,0,2] [] [] t5236 = true := by
  decide +kernel
def t5235 : CertTree := (.dual 10000 [(714,p 0x1554a41c520c29051e390634d),(715,p 0x2a4a101c7),(3571,p 0x3)] [])
theorem t5235_ok : checkTreeNode 11 72 6 [0,0,1,0,5,3,4,0,0,2] [] [] t5235 = true := by
  decide +kernel
def t5234 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729039463cf),(952,p 0x1554a41c520c3c72903146249),(1111,p 0x4a52145),(2857,p 0x3)] [])
theorem t5234_ok : checkTreeNode 11 72 6 [0,0,1,5,0,3,4,0,0,2] [] [] t5234 = true := by
  decide +kernel
def t5233 : CertTree := (.dual 10001 [(141,p 0x1554a41c520c44f1c830e410b),(915,p 0x1554841c420c3c91083084107),(1338,p 0x1544841c420c3c91083084107),(1268,p 0xa4a45884205)] [])
theorem t5233_ok : checkTreeNode 11 72 6 [0,5,1,0,0,3,4,0,0,2] [] [] t5233 = true := by
  decide +kernel
def t5232 : CertTree := (.branch false t15360 [(1,t15361),(3,t15362),(4,t15363),(7,t15364),(8,t15365)])
theorem t5232_ok : checkTreeNode 11 72 6 [5,0,1,0,0,3,4,0,0,2] [] [] t5232 = true := by
  dsimp only [t5232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15360_ok,t15361_ok,t15362_ok,t15363_ok,t15364_ok,t15365_ok]
  decide +kernel
def t5231 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e31062cb),(2,p 0x2aa94838841879a2906249),(2,p 0x1529081a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t5231_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,4,0,0,2] [5] [] t5231 = true := by
  decide +kernel
def t5230 : CertTree := (.conflictDup 4 6 8 10)
theorem t5230_ok : checkTreeNode 11 72 6 [0,0,1,0,4,3,0,0,5,2] [] [] t5230 = true := by
  decide +kernel
def t5229 : CertTree := (.branch false t15354 [(0,t15355),(1,t15356),(3,t15357),(6,t15358),(8,t15359)])
theorem t5229_ok : checkTreeNode 11 72 6 [0,0,1,0,4,3,0,5,0,2] [] [] t5229 = true := by
  dsimp only [t5229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15354_ok,t15355_ok,t15356_ok,t15357_ok,t15358_ok,t15359_ok]
  decide +kernel
def t5228 : CertTree := (.dual 10000 [(714,p 0x1554a41c520c29051e390634d),(715,p 0x2a4a101c7),(3571,p 0x3)] [])
theorem t5228_ok : checkTreeNode 11 72 6 [0,0,1,0,4,3,5,0,0,2] [] [] t5228 = true := by
  decide +kernel
def t5227 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c82cb),(2,p 0x55554839839ca249),(2,p 0x2aa9e39cc1c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t5227_ok : checkTreeNode 11 72 6 [0,0,1,5,4,3,0,0,0,2] [] [] t5227 = true := by
  decide +kernel
def t5226 : CertTree := (.dual 9999 [(714,p 0x1555528e612728f1c830c410d),(1786,p 0xa908403),(3929,p 0x3)] [])
theorem t5226_ok : checkTreeNode 11 72 6 [0,5,1,0,4,3,0,0,0,2] [] [] t5226 = true := by
  decide +kernel
def t5225 : CertTree := (.branch false t15348 [(1,t15349),(3,t15350),(6,t15351),(7,t15352),(8,t15353)])
theorem t5225_ok : checkTreeNode 11 72 6 [5,0,1,0,4,3,0,0,0,2] [] [] t5225 = true := by
  dsimp only [t5225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15348_ok,t15349_ok,t15350_ok,t15351_ok,t15352_ok,t15353_ok]
  decide +kernel
def t5224 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e31062cb),(2,p 0x2aaaa41cc1ce51a2906249),(2,p 0x5553c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t5224_ok : checkTreeNode 11 72 6 [0,0,1,0,4,3,0,0,0,2] [5] [] t5224 = true := by
  decide +kernel
def t1383 : CertTree := (.branch false t5238 [(0,t5239),(1,t5240),(3,t5241),(4,t5242),(6,t5243),(8,t5244)])
theorem t1383_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,4,0,2] [] [] t1383 = true := by
  dsimp only [t1383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5238_ok,t5239_ok,t5240_ok,t5241_ok,t5242_ok,t5243_ok,t5244_ok]
  decide +kernel
def t1382 : CertTree := (.branch false t5231 [(0,t5232),(1,t5233),(3,t5234),(4,t5235),(7,t5236),(8,t5237)])
theorem t1382_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,4,0,0,2] [] [] t1382 = true := by
  dsimp only [t1382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5231_ok,t5232_ok,t5233_ok,t5234_ok,t5235_ok,t5236_ok,t5237_ok]
  decide +kernel
def t1381 : CertTree := (.branch false t5224 [(0,t5225),(1,t5226),(3,t5227),(6,t5228),(7,t5229),(8,t5230)])
theorem t1381_ok : checkTreeNode 11 72 5 [0,0,1,0,4,3,0,0,0,2] [] [] t1381 = true := by
  dsimp only [t1381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5224_ok,t5225_ok,t5226_ok,t5227_ok,t5228_ok,t5229_ok,t5230_ok]
  decide +kernel
end Pure11L72
