import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230405 : CertTree := (.conflictDup 2 6 6 10)
theorem t230405_ok : checkTreeNode 11 72 19 [1,10,3,18,4,5,7,15,2,6] [] [] t230405 = true := by
  decide +kernel
def t230404 : CertTree := (.dual 1 [] [])
theorem t230404_ok : checkTreeNode 11 72 19 [1,10,3,0,4,5,7,15,2,6] [18] [] t230404 = true := by
  decide +kernel
def t229955 : CertTree := (.branch false t230404 [(3,t230405)])
theorem t229955_ok : checkTreeNode 11 72 18 [1,10,3,0,4,5,7,15,2,6] [] [] t229955 = true := by
  dsimp only [t229955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230404_ok,t230405_ok]
  decide +kernel
def t229954 : CertTree := (.conflictDup 3 5 7 9)
theorem t229954_ok : checkTreeNode 11 72 18 [1,10,3,15,4,5,7,17,2,6] [] [] t229954 = true := by
  decide +kernel
def t229953 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229953_ok : checkTreeNode 11 72 18 [1,10,3,15,4,5,7,0,2,6] [17] [] t229953 = true := by
  decide +kernel
def t228877 : CertTree := (.advance 7 9 t229955)
theorem t228877_ok : checkTreeNode 11 72 17 [1,10,3,0,4,5,7,15,2,6] [] [] t228877 = true := by
  dsimp only [t228877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229955_ok]
  decide +kernel
def t228876 : CertTree := (.branch false t229953 [(7,t229954)])
theorem t228876_ok : checkTreeNode 11 72 17 [1,10,3,15,4,5,7,0,2,6] [] [] t228876 = true := by
  dsimp only [t228876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229953_ok,t229954_ok]
  decide +kernel
def t226520 : CertTree := (.conflictDup 0 4 6 8)
theorem t226520_ok : checkTreeNode 11 72 16 [1,8,3,15,4,6,13,14,2,5] [] [] t226520 = true := by
  decide +kernel
def t226519 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226519_ok : checkTreeNode 11 72 16 [1,8,3,0,4,6,13,14,2,5] [15] [] t226519 = true := by
  decide +kernel
def t226518 : CertTree := (.conflictDup 2 4 7 9)
theorem t226518_ok : checkTreeNode 11 72 16 [1,8,3,14,4,6,13,15,2,5] [] [] t226518 = true := by
  decide +kernel
def t226517 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226517_ok : checkTreeNode 11 72 16 [1,8,3,14,4,6,13,0,2,5] [15] [] t226517 = true := by
  decide +kernel
def t226516 : CertTree := (.advance 4 7 t228877)
theorem t226516_ok : checkTreeNode 11 72 16 [1,10,3,0,4,5,7,15,2,6] [] [] t226516 = true := by
  dsimp only [t226516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228877_ok]
  decide +kernel
def t226515 : CertTree := (.advance 4 7 t228876)
theorem t226515_ok : checkTreeNode 11 72 16 [1,10,3,15,4,5,7,0,2,6] [] [] t226515 = true := by
  dsimp only [t226515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228876_ok]
  decide +kernel
def t226514 : CertTree := (.dual 4 [(1,p 0x152107162906)] [])
theorem t226514_ok : checkTreeNode 11 72 16 [1,10,3,0,4,5,7,0,2,6] [15] [] t226514 = true := by
  decide +kernel
def t221894 : CertTree := (.branch false t226519 [(3,t226520)])
theorem t221894_ok : checkTreeNode 11 72 15 [1,8,3,0,4,6,13,14,2,5] [] [] t221894 = true := by
  dsimp only [t221894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226519_ok,t226520_ok]
  decide +kernel
def t221893 : CertTree := (.branch false t226517 [(7,t226518)])
theorem t221893_ok : checkTreeNode 11 72 15 [1,8,3,14,4,6,13,0,2,5] [] [] t221893 = true := by
  dsimp only [t221893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226517_ok,t226518_ok]
  decide +kernel
def t221892 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t221892_ok : checkTreeNode 11 72 15 [1,8,3,0,4,6,13,0,2,5] [14] [] t221892 = true := by
  decide +kernel
def t221891 : CertTree := (.branch false t226514 [(3,t226515),(7,t226516)])
theorem t221891_ok : checkTreeNode 11 72 15 [1,10,3,0,4,5,7,0,2,6] [] [] t221891 = true := by
  dsimp only [t221891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226514_ok,t226515_ok,t226516_ok]
  decide +kernel
def t211109 : CertTree := (.conflictDup 4 7 7 10)
theorem t211109_ok : checkTreeNode 11 72 14 [1,8,3,0,4,10,6,13,2,5] [] [] t211109 = true := by
  decide +kernel
def t211108 : CertTree := (.conflictDup 2 4 5 7)
theorem t211108_ok : checkTreeNode 11 72 14 [1,8,3,13,4,10,6,0,2,5] [] [] t211108 = true := by
  decide +kernel
def t211107 : CertTree := (.dual 10001 [(1429,p 0x152507162906),(1428,p 0x2508162106)] [])
theorem t211107_ok : checkTreeNode 11 72 14 [1,8,3,0,4,10,6,0,2,5] [13] [] t211107 = true := by
  decide +kernel
def t211106 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t211106_ok : checkTreeNode 11 72 14 [1,8,3,0,4,6,0,13,2,5] [] [] t211106 = true := by
  decide +kernel
def t211105 : CertTree := (.branch false t221892 [(3,t221893),(7,t221894)])
theorem t211105_ok : checkTreeNode 11 72 14 [1,8,3,0,4,6,13,0,2,5] [] [] t211105 = true := by
  dsimp only [t211105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221892_ok,t221893_ok,t221894_ok]
  decide +kernel
def t211104 : CertTree := (.dual 2 [(1,p 0x2639ce)] [])
theorem t211104_ok : checkTreeNode 11 72 14 [1,8,3,13,4,6,0,0,2,5] [] [] t211104 = true := by
  decide +kernel
def t211103 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211103_ok : checkTreeNode 11 72 14 [1,8,3,0,4,6,0,0,2,5] [13] [] t211103 = true := by
  decide +kernel
def t211102 : CertTree := (.advance 0 3 t221891)
theorem t211102_ok : checkTreeNode 11 72 14 [1,10,3,0,4,5,7,0,2,6] [] [] t211102 = true := by
  dsimp only [t211102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221891_ok]
  decide +kernel
def t190063 : CertTree := (.branch false t211107 [(3,t211108),(7,t211109)])
theorem t190063_ok : checkTreeNode 11 72 13 [1,8,3,0,4,10,6,0,2,5] [] [] t190063 = true := by
  dsimp only [t190063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211107_ok,t211108_ok,t211109_ok]
  decide +kernel
def t190062 : CertTree := (.branch false t211103 [(3,t211104),(6,t211105),(7,t211106)])
theorem t190062_ok : checkTreeNode 11 72 13 [1,8,3,0,4,6,0,0,2,5] [] [] t190062 = true := by
  dsimp only [t190062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211103_ok,t211104_ok,t211105_ok,t211106_ok]
  decide +kernel
def t190061 : CertTree := (.advance 1 3 t211102)
theorem t190061_ok : checkTreeNode 11 72 13 [1,10,3,0,4,5,7,0,2,6] [] [] t190061 = true := by
  dsimp only [t190061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211102_ok]
  decide +kernel
def t160247 : CertTree := (.advance 0 3 t190063)
theorem t160247_ok : checkTreeNode 11 72 12 [1,8,3,0,4,10,6,0,2,5] [] [] t160247 = true := by
  dsimp only [t160247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190063_ok]
  decide +kernel
def t160246 : CertTree := (.advance 0 3 t190062)
theorem t160246_ok : checkTreeNode 11 72 12 [1,8,3,0,4,6,0,0,2,5] [] [] t160246 = true := by
  dsimp only [t160246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190062_ok]
  decide +kernel
def t160245 : CertTree := (.conflictDup 2 5 7 9)
theorem t160245_ok : checkTreeNode 11 72 12 [1,0,3,6,4,0,8,11,2,5] [] [] t160245 = true := by
  decide +kernel
def t160244 : CertTree := (.dual 16 [(1,p 0x54a41c520c2105162882),(1,p 0x152907162882)] [])
theorem t160244_ok : checkTreeNode 11 72 12 [1,0,3,6,4,11,8,0,2,5] [] [] t160244 = true := by
  decide +kernel
def t160243 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160243_ok : checkTreeNode 11 72 12 [1,11,3,6,4,0,8,0,2,5] [] [] t160243 = true := by
  decide +kernel
def t160242 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t160242_ok : checkTreeNode 11 72 12 [1,0,3,6,4,0,8,0,2,5] [11] [] t160242 = true := by
  decide +kernel
def t160241 : CertTree := (.advance 5 7 t190061)
theorem t160241_ok : checkTreeNode 11 72 12 [1,10,3,0,4,5,7,0,2,6] [] [] t160241 = true := by
  dsimp only [t160241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190061_ok]
  decide +kernel
def t123902 : CertTree := (.conflictDup 0 3 7 9)
theorem t123902_ok : checkTreeNode 11 72 11 [1,8,3,0,4,0,6,10,2,5] [] [] t123902 = true := by
  decide +kernel
def t123901 : CertTree := (.advance 1 3 t160247)
theorem t123901_ok : checkTreeNode 11 72 11 [1,8,3,0,4,10,6,0,2,5] [] [] t123901 = true := by
  dsimp only [t123901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160247_ok]
  decide +kernel
def t123900 : CertTree := (.dual 11 [(1,p 0x1529071e398a),(1,p 0x1525071e398a),(3,p 0x318c)] [])
theorem t123900_ok : checkTreeNode 11 72 11 [1,8,3,10,4,0,6,0,2,5] [] [] t123900 = true := by
  decide +kernel
def t123899 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t123899_ok : checkTreeNode 11 72 11 [1,8,3,0,4,0,6,0,2,5] [10] [] t123899 = true := by
  decide +kernel
def t123898 : CertTree := (.advance 1 3 t160246)
theorem t123898_ok : checkTreeNode 11 72 11 [1,8,3,0,4,6,0,0,2,5] [] [] t123898 = true := by
  dsimp only [t123898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160246_ok]
  decide +kernel
def t123897 : CertTree := (.branch false t160242 [(1,t160243),(5,t160244),(7,t160245)])
theorem t123897_ok : checkTreeNode 11 72 11 [1,0,3,6,4,0,8,0,2,5] [] [] t123897 = true := by
  dsimp only [t123897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160242_ok,t160243_ok,t160244_ok,t160245_ok]
  decide +kernel
def t123896 : CertTree := (.conflictDup 5 7 7 9)
theorem t123896_ok : checkTreeNode 11 72 11 [1,0,3,0,4,5,7,10,2,6] [] [] t123896 = true := by
  decide +kernel
def t123895 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t123895_ok : checkTreeNode 11 72 11 [1,0,3,10,4,5,7,0,2,6] [] [] t123895 = true := by
  decide +kernel
def t123894 : CertTree := (.advance 0 2 t160241)
theorem t123894_ok : checkTreeNode 11 72 11 [1,10,3,0,4,5,7,0,2,6] [] [] t123894 = true := by
  dsimp only [t123894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160241_ok]
  decide +kernel
def t123893 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t123893_ok : checkTreeNode 11 72 11 [1,0,3,0,4,5,7,0,2,6] [10] [] t123893 = true := by
  decide +kernel
def t85034 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t85034_ok : checkTreeNode 11 72 10 [1,0,3,0,4,0,9,6,2,5] [] [] t85034 = true := by
  decide +kernel
def t85033 : CertTree := (.conflictDup 4 6 7 10)
theorem t85033_ok : checkTreeNode 11 72 10 [1,0,3,0,4,9,0,6,2,5] [] [] t85033 = true := by
  decide +kernel
def t85032 : CertTree := (.conflictDup 3 5 7 10)
theorem t85032_ok : checkTreeNode 11 72 10 [1,0,3,9,4,0,0,6,2,5] [] [] t85032 = true := by
  decide +kernel
def t85031 : CertTree := (.conflictDup 0 3 7 10)
theorem t85031_ok : checkTreeNode 11 72 10 [1,9,3,0,4,0,0,6,2,5] [] [] t85031 = true := by
  decide +kernel
def t85030 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t85030_ok : checkTreeNode 11 72 10 [1,0,3,0,4,0,0,6,2,5] [9] [] t85030 = true := by
  decide +kernel
def t85029 : CertTree := (.dual 10000 [(2500,p 0xb14830e1882)] [])
theorem t85029_ok : checkTreeNode 11 72 10 [1,0,3,0,4,8,6,9,2,5] [] [] t85029 = true := by
  decide +kernel
def t85028 : CertTree := (.conflictDup 2 4 4 6)
theorem t85028_ok : checkTreeNode 11 72 10 [1,0,3,9,4,8,6,0,2,5] [] [] t85028 = true := by
  decide +kernel
def t85027 : CertTree := (.conflictDup 1 3 4 6)
theorem t85027_ok : checkTreeNode 11 72 10 [1,9,3,0,4,8,6,0,2,5] [] [] t85027 = true := by
  decide +kernel
def t85026 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85026_ok : checkTreeNode 11 72 10 [1,0,3,0,4,8,6,0,2,5] [9] [] t85026 = true := by
  decide +kernel
def t85025 : CertTree := (.conflictDup 2 4 7 9)
theorem t85025_ok : checkTreeNode 11 72 10 [1,0,3,8,4,0,6,9,2,5] [] [] t85025 = true := by
  decide +kernel
def t85024 : CertTree := (.conflictDup 2 5 5 7)
theorem t85024_ok : checkTreeNode 11 72 10 [1,0,3,8,4,9,6,0,2,5] [] [] t85024 = true := by
  decide +kernel
def t85023 : CertTree := (.conflictDup 1 3 3 5)
theorem t85023_ok : checkTreeNode 11 72 10 [1,9,3,8,4,0,6,0,2,5] [] [] t85023 = true := by
  decide +kernel
def t85022 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85022_ok : checkTreeNode 11 72 10 [1,0,3,8,4,0,6,0,2,5] [9] [] t85022 = true := by
  decide +kernel
def t85021 : CertTree := (.branch false t123899 [(3,t123900),(5,t123901),(7,t123902)])
theorem t85021_ok : checkTreeNode 11 72 10 [1,8,3,0,4,0,6,0,2,5] [] [] t85021 = true := by
  dsimp only [t85021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123899_ok,t123900_ok,t123901_ok,t123902_ok]
  decide +kernel
def t85020 : CertTree := (.dual 10000 [(2500,p 0xb14830e1882)] [])
theorem t85020_ok : checkTreeNode 11 72 10 [1,0,3,0,4,6,8,9,2,5] [] [] t85020 = true := by
  decide +kernel
def t85019 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051a3082),(715,p 0x25080e1882)] [])
theorem t85019_ok : checkTreeNode 11 72 10 [1,0,3,9,4,6,8,0,2,5] [] [] t85019 = true := by
  decide +kernel
def t85018 : CertTree := (.conflictDup 0 2 4 6)
theorem t85018_ok : checkTreeNode 11 72 10 [1,9,3,0,4,6,8,0,2,5] [] [] t85018 = true := by
  decide +kernel
def t85017 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85017_ok : checkTreeNode 11 72 10 [1,0,3,0,4,6,8,0,2,5] [9] [] t85017 = true := by
  decide +kernel
def t85016 : CertTree := (.advance 4 6 t123898)
theorem t85016_ok : checkTreeNode 11 72 10 [1,8,3,0,4,6,0,0,2,5] [] [] t85016 = true := by
  dsimp only [t85016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123898_ok]
  decide +kernel
def t85015 : CertTree := (.advance 3 5 t123897)
theorem t85015_ok : checkTreeNode 11 72 10 [1,0,3,6,4,0,8,0,2,5] [] [] t85015 = true := by
  dsimp only [t85015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123897_ok]
  decide +kernel
def t85014 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0x68c628b14830e1882)] [])
theorem t85014_ok : checkTreeNode 11 72 10 [1,0,3,0,4,0,9,5,2,6] [] [] t85014 = true := by
  decide +kernel
def t85013 : CertTree := (.conflictDup 4 6 7 10)
theorem t85013_ok : checkTreeNode 11 72 10 [1,0,3,0,4,9,0,5,2,6] [] [] t85013 = true := by
  decide +kernel
def t85012 : CertTree := (.conflictDup 3 5 7 10)
theorem t85012_ok : checkTreeNode 11 72 10 [1,0,3,9,4,0,0,5,2,6] [] [] t85012 = true := by
  decide +kernel
def t85011 : CertTree := (.conflictDup 0 3 7 10)
theorem t85011_ok : checkTreeNode 11 72 10 [1,9,3,0,4,0,0,5,2,6] [] [] t85011 = true := by
  decide +kernel
def t85010 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t85010_ok : checkTreeNode 11 72 10 [1,0,3,0,4,0,0,5,2,6] [9] [] t85010 = true := by
  decide +kernel
def t85009 : CertTree := (.conflictDup 4 6 7 9)
theorem t85009_ok : checkTreeNode 11 72 10 [1,0,3,0,4,7,5,9,2,6] [] [] t85009 = true := by
  decide +kernel
def t85008 : CertTree := (.conflictDup 2 4 5 7)
theorem t85008_ok : checkTreeNode 11 72 10 [1,0,3,9,4,7,5,0,2,6] [] [] t85008 = true := by
  decide +kernel
def t85007 : CertTree := (.conflictDup 1 3 5 7)
theorem t85007_ok : checkTreeNode 11 72 10 [1,9,3,0,4,7,5,0,2,6] [] [] t85007 = true := by
  decide +kernel
def t85006 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85006_ok : checkTreeNode 11 72 10 [1,0,3,0,4,7,5,0,2,6] [9] [] t85006 = true := by
  decide +kernel
def t85005 : CertTree := (.conflictDup 3 5 7 9)
theorem t85005_ok : checkTreeNode 11 72 10 [1,0,3,7,4,0,5,9,2,6] [] [] t85005 = true := by
  decide +kernel
def t85004 : CertTree := (.conflictDup 2 5 5 7)
theorem t85004_ok : checkTreeNode 11 72 10 [1,0,3,7,4,9,5,0,2,6] [] [] t85004 = true := by
  decide +kernel
def t85003 : CertTree := (.conflictDup 0 2 2 4)
theorem t85003_ok : checkTreeNode 11 72 10 [1,9,3,7,4,0,5,0,2,6] [] [] t85003 = true := by
  decide +kernel
def t85002 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85002_ok : checkTreeNode 11 72 10 [1,0,3,7,4,0,5,0,2,6] [9] [] t85002 = true := by
  decide +kernel
def t85001 : CertTree := (.branch false t123893 [(1,t123894),(3,t123895),(7,t123896)])
theorem t85001_ok : checkTreeNode 11 72 10 [1,0,3,0,4,5,7,0,2,6] [] [] t85001 = true := by
  dsimp only [t85001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123893_ok,t123894_ok,t123895_ok,t123896_ok]
  decide +kernel
def t50824 : CertTree := (.branch false t85030 [(1,t85031),(3,t85032),(5,t85033),(6,t85034)])
theorem t50824_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,0,6,2,5] [] [] t50824 = true := by
  dsimp only [t50824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85030_ok,t85031_ok,t85032_ok,t85033_ok,t85034_ok]
  decide +kernel
def t50823 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t50823_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,6,8,2,5] [] [] t50823 = true := by
  decide +kernel
def t50822 : CertTree := (.branch false t85026 [(1,t85027),(3,t85028),(7,t85029)])
theorem t50822_ok : checkTreeNode 11 72 9 [1,0,3,0,4,8,6,0,2,5] [] [] t50822 = true := by
  dsimp only [t50822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85026_ok,t85027_ok,t85028_ok,t85029_ok]
  decide +kernel
def t50821 : CertTree := (.branch false t85022 [(1,t85023),(5,t85024),(7,t85025)])
theorem t50821_ok : checkTreeNode 11 72 9 [1,0,3,8,4,0,6,0,2,5] [] [] t50821 = true := by
  dsimp only [t50821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85022_ok,t85023_ok,t85024_ok,t85025_ok]
  decide +kernel
def t50820 : CertTree := (.advance 0 2 t85021)
theorem t50820_ok : checkTreeNode 11 72 9 [1,8,3,0,4,0,6,0,2,5] [] [] t50820 = true := by
  dsimp only [t50820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85021_ok]
  decide +kernel
def t50819 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50819_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,6,0,2,5] [8] [] t50819 = true := by
  decide +kernel
def t50818 : CertTree := (.conflictDup 4 6 7 9)
theorem t50818_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,8,2,5] [] [] t50818 = true := by
  decide +kernel
def t50817 : CertTree := (.branch false t85017 [(1,t85018),(3,t85019),(7,t85020)])
theorem t50817_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,8,0,2,5] [] [] t50817 = true := by
  dsimp only [t50817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85017_ok,t85018_ok,t85019_ok,t85020_ok]
  decide +kernel
def t50816 : CertTree := (.dual 8 [(1,p 0xaa639cc1ce50e1882),(1,p 0xa9e39cc1ce50e1882)] [])
theorem t50816_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,0,0,2,5] [] [] t50816 = true := by
  decide +kernel
def t50815 : CertTree := (.advance 0 2 t85016)
theorem t50815_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,0,0,2,5] [] [] t50815 = true := by
  dsimp only [t50815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85016_ok]
  decide +kernel
def t50814 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50814_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,0,2,5] [8] [] t50814 = true := by
  decide +kernel
def t50813 : CertTree := (.conflictDup 3 5 7 9)
theorem t50813_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,0,8,2,5] [] [] t50813 = true := by
  decide +kernel
def t50812 : CertTree := (.advance 2 4 t85015)
theorem t50812_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,8,0,2,5] [] [] t50812 = true := by
  dsimp only [t50812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85015_ok]
  decide +kernel
def t50811 : CertTree := (.dual 10000 [(833,p 0x2aa90730739439c81ce3162882),(834,p 0x54f1ce60e1882),(833,p 0x2639ce)] [])
theorem t50811_ok : checkTreeNode 11 72 9 [1,0,3,6,4,8,0,0,2,5] [] [] t50811 = true := by
  decide +kernel
def t50810 : CertTree := (.conflictDup 0 2 2 4)
theorem t50810_ok : checkTreeNode 11 72 9 [1,8,3,6,4,0,0,0,2,5] [] [] t50810 = true := by
  decide +kernel
def t50809 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t50809_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,0,0,2,5] [8] [] t50809 = true := by
  decide +kernel
def t50808 : CertTree := (.branch false t85010 [(1,t85011),(3,t85012),(5,t85013),(6,t85014)])
theorem t50808_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,0,5,2,6] [] [] t50808 = true := by
  dsimp only [t50808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85010_ok,t85011_ok,t85012_ok,t85013_ok,t85014_ok]
  decide +kernel
def t50807 : CertTree := (.conflictDup 4 6 8 10)
theorem t50807_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,5,2,8] [] [] t50807 = true := by
  decide +kernel
def t50806 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t50806_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,8,5,2,0] [] [] t50806 = true := by
  decide +kernel
def t50805 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t50805_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,0,5,2,0] [] [] t50805 = true := by
  decide +kernel
def t50804 : CertTree := (.dual 11 [(1,p 0x54a52452904c939868a41842082102),(4,p 0xa94a48739c2108)] [])
theorem t50804_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,0,5,2,0] [] [] t50804 = true := by
  decide +kernel
def t50803 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t50803_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,5,2,0] [8] [] t50803 = true := by
  decide +kernel
def t50802 : CertTree := (.branch false t85006 [(1,t85007),(3,t85008),(7,t85009)])
theorem t50802_ok : checkTreeNode 11 72 9 [1,0,3,0,4,7,5,0,2,6] [] [] t50802 = true := by
  dsimp only [t50802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85006_ok,t85007_ok,t85008_ok,t85009_ok]
  decide +kernel
def t50801 : CertTree := (.branch false t85002 [(1,t85003),(5,t85004),(7,t85005)])
theorem t50801_ok : checkTreeNode 11 72 9 [1,0,3,7,4,0,5,0,2,6] [] [] t50801 = true := by
  dsimp only [t50801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85002_ok,t85003_ok,t85004_ok,t85005_ok]
  decide +kernel
def t50800 : CertTree := (.conflictDup 4 6 7 9)
theorem t50800_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,5,8,2,7] [] [] t50800 = true := by
  decide +kernel
def t50799 : CertTree := (.conflictDup 2 4 5 7)
theorem t50799_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,5,0,2,7] [] [] t50799 = true := by
  decide +kernel
def t50798 : CertTree := (.conflictDup 0 2 8 10)
theorem t50798_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,5,0,2,7] [] [] t50798 = true := by
  decide +kernel
def t50797 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t50797_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,5,0,2,7] [8] [] t50797 = true := by
  decide +kernel
def t50796 : CertTree := (.conflictDup 0 3 8 10)
theorem t50796_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,5,0,2,8] [] [] t50796 = true := by
  decide +kernel
def t50795 : CertTree := (.conflictDup 0 3 7 9)
theorem t50795_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,5,8,2,0] [] [] t50795 = true := by
  decide +kernel
def t50794 : CertTree := (.dual 10004 [(417,p 0xa94a495290712830941478e41862083102),(1666,p 0xa94a4894202108),(2500,p 0xa94a4884202108)] [])
theorem t50794_ok : checkTreeNode 11 72 9 [1,6,3,0,4,8,5,0,2,0] [] [] t50794 = true := by
  decide +kernel
def t50793 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50793_ok : checkTreeNode 11 72 9 [1,6,3,8,4,0,5,0,2,0] [] [] t50793 = true := by
  decide +kernel
def t50792 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t50792_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,5,0,2,0] [8] [] t50792 = true := by
  decide +kernel
def t50791 : CertTree := (.advance 4 6 t85001)
theorem t50791_ok : checkTreeNode 11 72 9 [1,0,3,0,4,5,7,0,2,6] [] [] t50791 = true := by
  dsimp only [t50791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85001_ok]
  decide +kernel
def t26035 : CertTree := (.advance 7 9 t50824)
theorem t26035_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,0,6,2,5] [] [] t26035 = true := by
  dsimp only [t26035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50824_ok]
  decide +kernel
def t26034 : CertTree := (.branch false t50819 [(1,t50820),(3,t50821),(5,t50822),(7,t50823)])
theorem t26034_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,6,0,2,5] [] [] t26034 = true := by
  dsimp only [t26034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50819_ok,t50820_ok,t50821_ok,t50822_ok,t50823_ok]
  decide +kernel
def t26033 : CertTree := (.branch false t50814 [(1,t50815),(3,t50816),(6,t50817),(7,t50818)])
theorem t26033_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,0,0,2,5] [] [] t26033 = true := by
  dsimp only [t26033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50814_ok,t50815_ok,t50816_ok,t50817_ok,t50818_ok]
  decide +kernel
def t26032 : CertTree := (.branch false t50809 [(1,t50810),(5,t50811),(6,t50812),(7,t50813)])
theorem t26032_ok : checkTreeNode 11 72 8 [1,0,3,6,4,0,0,0,2,5] [] [] t26032 = true := by
  dsimp only [t26032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50809_ok,t50810_ok,t50811_ok,t50812_ok,t50813_ok]
  decide +kernel
def t26031 : CertTree := (.advance 8 10 t50808)
theorem t26031_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,0,5,2,6] [] [] t26031 = true := by
  dsimp only [t26031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50808_ok]
  decide +kernel
def t26030 : CertTree := (.branch false t50803 [(1,t50804),(3,t50805),(6,t50806),(9,t50807)])
theorem t26030_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,0,5,2,0] [] [] t26030 = true := by
  dsimp only [t26030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50803_ok,t50804_ok,t50805_ok,t50806_ok,t50807_ok]
  decide +kernel
def t26029 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t26029_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,5,7,2,6] [] [] t26029 = true := by
  decide +kernel
def t26028 : CertTree := (.advance 8 10 t50802)
theorem t26028_ok : checkTreeNode 11 72 8 [1,0,3,0,4,7,5,0,2,6] [] [] t26028 = true := by
  dsimp only [t26028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50802_ok]
  decide +kernel
def t26027 : CertTree := (.advance 8 10 t50801)
theorem t26027_ok : checkTreeNode 11 72 8 [1,0,3,7,4,0,5,0,2,6] [] [] t26027 = true := by
  dsimp only [t26027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50801_ok]
  decide +kernel
def t26026 : CertTree := (.conflictDup 0 2 8 10)
theorem t26026_ok : checkTreeNode 11 72 8 [1,7,3,0,4,0,5,0,2,6] [] [] t26026 = true := by
  decide +kernel
def t26025 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t26025_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,5,0,2,6] [7] [] t26025 = true := by
  decide +kernel
def t26024 : CertTree := (.branch false t50797 [(1,t50798),(3,t50799),(7,t50800)])
theorem t26024_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,5,0,2,7] [] [] t26024 = true := by
  dsimp only [t26024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50797_ok,t50798_ok,t50799_ok,t50800_ok]
  decide +kernel
def t26023 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26023_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,5,7,2,0] [] [] t26023 = true := by
  decide +kernel
def t26022 : CertTree := (.conflictDup 3 5 5 7)
theorem t26022_ok : checkTreeNode 11 72 8 [1,0,3,7,4,6,5,0,2,0] [] [] t26022 = true := by
  decide +kernel
def t26021 : CertTree := (.conflictDup 0 3 5 7)
theorem t26021_ok : checkTreeNode 11 72 8 [1,7,3,0,4,6,5,0,2,0] [] [] t26021 = true := by
  decide +kernel
def t26020 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26020_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,5,0,2,0] [7] [] t26020 = true := by
  decide +kernel
def t26019 : CertTree := (.branch false t50792 [(3,t50793),(5,t50794),(7,t50795),(9,t50796)])
theorem t26019_ok : checkTreeNode 11 72 8 [1,6,3,0,4,0,5,0,2,0] [] [] t26019 = true := by
  dsimp only [t26019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50792_ok,t50793_ok,t50794_ok,t50795_ok,t50796_ok]
  decide +kernel
def t26018 : CertTree := (.conflictDup 4 6 7 9)
theorem t26018_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,7,2,6] [] [] t26018 = true := by
  decide +kernel
def t26017 : CertTree := (.advance 8 10 t50791)
theorem t26017_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,7,0,2,6] [] [] t26017 = true := by
  dsimp only [t26017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50791_ok]
  decide +kernel
def t26016 : CertTree := (.dual 10004 [(385,p 0x2aa94730939441c81ce31a3082),(1538,p 0xa9e39cc1ce50e1882),(769,p 0x4210)] [])
theorem t26016_ok : checkTreeNode 11 72 8 [1,0,3,7,4,5,0,0,2,6] [] [] t26016 = true := by
  decide +kernel
def t26015 : CertTree := (.conflictDup 0 2 8 10)
theorem t26015_ok : checkTreeNode 11 72 8 [1,7,3,0,4,5,0,0,2,6] [] [] t26015 = true := by
  decide +kernel
def t26014 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t26014_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,0,2,6] [7] [] t26014 = true := by
  decide +kernel
def t26013 : CertTree := (.conflictDup 4 6 8 10)
theorem t26013_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,6,2,7] [] [] t26013 = true := by
  decide +kernel
def t26012 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26012_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,7,6,2,0] [] [] t26012 = true := by
  decide +kernel
def t26011 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t26011_ok : checkTreeNode 11 72 8 [1,0,3,7,4,5,0,6,2,0] [] [] t26011 = true := by
  decide +kernel
def t26010 : CertTree := (.conflictDup 0 2 7 9)
theorem t26010_ok : checkTreeNode 11 72 8 [1,7,3,0,4,5,0,6,2,0] [] [] t26010 = true := by
  decide +kernel
def t26009 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t26009_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,6,2,0] [7] [] t26009 = true := by
  decide +kernel
def t26008 : CertTree := (.conflictDup 4 6 8 10)
theorem t26008_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,6,0,2,7] [] [] t26008 = true := by
  decide +kernel
def t26007 : CertTree := (.conflictDup 4 6 7 9)
theorem t26007_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,6,7,2,0] [] [] t26007 = true := by
  decide +kernel
def t26006 : CertTree := (.conflictDup 3 5 5 7)
theorem t26006_ok : checkTreeNode 11 72 8 [1,0,3,7,4,5,6,0,2,0] [] [] t26006 = true := by
  decide +kernel
def t26005 : CertTree := (.conflictDup 0 3 5 7)
theorem t26005_ok : checkTreeNode 11 72 8 [1,7,3,0,4,5,6,0,2,0] [] [] t26005 = true := by
  decide +kernel
def t26004 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26004_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,6,0,2,0] [7] [] t26004 = true := by
  decide +kernel
def t10582 : CertTree := (.advance 8 10 t26035)
theorem t10582_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,6,2,5] [] [] t10582 = true := by
  dsimp only [t10582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26035_ok]
  decide +kernel
def t10581 : CertTree := (.advance 8 10 t26034)
theorem t10581_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,6,0,2,5] [] [] t10581 = true := by
  dsimp only [t10581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26034_ok]
  decide +kernel
def t10580 : CertTree := (.advance 8 10 t26033)
theorem t10580_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,0,0,2,5] [] [] t10580 = true := by
  dsimp only [t10580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26033_ok]
  decide +kernel
def t10579 : CertTree := (.advance 8 10 t26032)
theorem t10579_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,0,0,2,5] [] [] t10579 = true := by
  dsimp only [t10579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26032_ok]
  decide +kernel
def t10578 : CertTree := (.conflictDup 0 2 8 10)
theorem t10578_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,0,0,2,5] [] [] t10578 = true := by
  decide +kernel
def t10577 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t10577_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,0,2,5] [6] [] t10577 = true := by
  decide +kernel
def t10576 : CertTree := (.advance 7 9 t26031)
theorem t10576_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,5,2,6] [] [] t10576 = true := by
  dsimp only [t10576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26031_ok]
  decide +kernel
def t10575 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t10575_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,6,5,2,0] [] [] t10575 = true := by
  decide +kernel
def t10574 : CertTree := (.advance 7 9 t26030)
theorem t10574_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,0,5,2,0] [] [] t10574 = true := by
  dsimp only [t10574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26030_ok]
  decide +kernel
def t10573 : CertTree := (.dual 10000 [(385,p 0x15294914a4154c731439881cc3162882),(1153,p 0xa94a48a5209a2318a18c4122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t10573_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,0,5,2,0] [] [] t10573 = true := by
  decide +kernel
def t10572 : CertTree := (.conflictDup 0 2 7 9)
theorem t10572_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,0,5,2,0] [] [] t10572 = true := by
  decide +kernel
def t10571 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t10571_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,5,2,0] [6] [] t10571 = true := by
  decide +kernel
def t10570 : CertTree := (.branch false t26025 [(1,t26026),(3,t26027),(5,t26028),(7,t26029)])
theorem t10570_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,5,0,2,6] [] [] t10570 = true := by
  dsimp only [t10570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26025_ok,t26026_ok,t26027_ok,t26028_ok,t26029_ok]
  decide +kernel
def t10569 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t10569_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,5,6,2,0] [] [] t10569 = true := by
  decide +kernel
def t10568 : CertTree := (.branch false t26020 [(1,t26021),(3,t26022),(7,t26023),(9,t26024)])
theorem t10568_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,5,0,2,0] [] [] t10568 = true := by
  dsimp only [t10568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26020_ok,t26021_ok,t26022_ok,t26023_ok,t26024_ok]
  decide +kernel
def t10567 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10567_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,5,0,2,0] [] [] t10567 = true := by
  decide +kernel
def t10566 : CertTree := (.advance 0 2 t26019)
theorem t10566_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,5,0,2,0] [] [] t10566 = true := by
  dsimp only [t10566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26019_ok]
  decide +kernel
def t10565 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t10565_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,5,0,2,0] [6] [] t10565 = true := by
  decide +kernel
def t10564 : CertTree := (.branch false t26014 [(1,t26015),(3,t26016),(6,t26017),(7,t26018)])
theorem t10564_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,0,2,6] [] [] t10564 = true := by
  dsimp only [t10564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26014_ok,t26015_ok,t26016_ok,t26017_ok,t26018_ok]
  decide +kernel
def t10563 : CertTree := (.branch false t26009 [(1,t26010),(3,t26011),(6,t26012),(9,t26013)])
theorem t10563_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,6,2,0] [] [] t10563 = true := by
  dsimp only [t10563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26009_ok,t26010_ok,t26011_ok,t26012_ok,t26013_ok]
  decide +kernel
def t10562 : CertTree := (.branch false t26004 [(1,t26005),(3,t26006),(7,t26007),(9,t26008)])
theorem t10562_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,6,0,2,0] [] [] t10562 = true := by
  dsimp only [t10562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26004_ok,t26005_ok,t26006_ok,t26007_ok,t26008_ok]
  decide +kernel
def t10561 : CertTree := (.conflictDup 2 4 4 6)
theorem t10561_ok : checkTreeNode 11 72 7 [1,0,3,6,4,5,0,0,2,0] [] [] t10561 = true := by
  decide +kernel
def t10560 : CertTree := (.conflictDup 1 3 4 6)
theorem t10560_ok : checkTreeNode 11 72 7 [1,6,3,0,4,5,0,0,2,0] [] [] t10560 = true := by
  decide +kernel
def t10559 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t10559_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,0,2,0] [6] [] t10559 = true := by
  decide +kernel
def t3325 : CertTree := (.branch false t10577 [(1,t10578),(3,t10579),(5,t10580),(6,t10581),(7,t10582)])
theorem t3325_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,0,2,5] [] [] t3325 = true := by
  dsimp only [t3325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10577_ok,t10578_ok,t10579_ok,t10580_ok,t10581_ok,t10582_ok]
  decide +kernel
def t3324 : CertTree := (.branch false t10571 [(1,t10572),(3,t10573),(5,t10574),(6,t10575),(9,t10576)])
theorem t3324_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,5,2,0] [] [] t3324 = true := by
  dsimp only [t3324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10571_ok,t10572_ok,t10573_ok,t10574_ok,t10575_ok,t10576_ok]
  decide +kernel
def t3323 : CertTree := (.branch false t10565 [(1,t10566),(3,t10567),(5,t10568),(7,t10569),(9,t10570)])
theorem t3323_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,5,0,2,0] [] [] t3323 = true := by
  dsimp only [t3323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10565_ok,t10566_ok,t10567_ok,t10568_ok,t10569_ok,t10570_ok]
  decide +kernel
def t3322 : CertTree := (.branch false t10559 [(1,t10560),(3,t10561),(6,t10562),(7,t10563),(9,t10564)])
theorem t3322_ok : checkTreeNode 11 72 6 [1,0,3,0,4,5,0,0,2,0] [] [] t3322 = true := by
  dsimp only [t3322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10559_ok,t10560_ok,t10561_ok,t10562_ok,t10563_ok,t10564_ok]
  decide +kernel
def t3321 : CertTree := (.dual 10001 [(313,p 0x2a52925554c7314398818c3162882),(937,p 0x2a52925553c7314398818c3162882),(625,p 0x54a524a9e318c)] [])
theorem t3321_ok : checkTreeNode 11 72 6 [1,0,3,5,4,0,0,0,2,0] [] [] t3321 = true := by
  decide +kernel
def t3320 : CertTree := (.dual 10002 [(476,p 0x2a52925533c731458a41852082902),(953,p 0x1529492a99e398a2c520c2104),(1428,p 0x2a52924cf3463142108),(1429,p 0x1529491e318c)] [])
theorem t3320_ok : checkTreeNode 11 72 6 [1,5,3,0,4,0,0,0,2,0] [] [] t3320 = true := by
  decide +kernel
def t3319 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t3319_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,0,2,0] [5] [] t3319 = true := by
  decide +kernel
def t737 : CertTree := (.branch false t3319 [(1,t3320),(3,t3321),(5,t3322),(6,t3323),(7,t3324),(9,t3325)])
theorem t737_ok : checkTreeNode 11 72 5 [1,0,3,0,4,0,0,0,2,0] [] [] t737 = true := by
  dsimp only [t737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3319_ok,t3320_ok,t3321_ok,t3322_ok,t3323_ok,t3324_ok,t3325_ok]
  decide +kernel
end Pure11L72
