import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228380 : CertTree := (.conflictDup 3 5 7 9)
theorem t228380_ok : checkTreeNode 11 72 16 [4,6,3,15,1,11,8,14,2,5] [] [] t228380 = true := by
  decide +kernel
def t228379 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228379_ok : checkTreeNode 11 72 16 [4,6,3,0,1,11,8,14,2,5] [15] [] t228379 = true := by
  decide +kernel
def t225568 : CertTree := (.branch false t228379 [(3,t228380)])
theorem t225568_ok : checkTreeNode 11 72 15 [4,6,3,0,1,11,8,14,2,5] [] [] t225568 = true := by
  dsimp only [t225568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228379_ok,t228380_ok]
  decide +kernel
def t225567 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t225567_ok : checkTreeNode 11 72 15 [4,6,3,14,1,11,8,0,2,5] [] [] t225567 = true := by
  decide +kernel
def t225566 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t225566_ok : checkTreeNode 11 72 15 [4,6,3,0,1,11,8,0,2,5] [14] [] t225566 = true := by
  decide +kernel
def t219820 : CertTree := (.conflictDup 5 7 7 10)
theorem t219820_ok : checkTreeNode 11 72 14 [7,5,3,0,1,10,9,13,2,4] [] [] t219820 = true := by
  decide +kernel
def t219819 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t219819_ok : checkTreeNode 11 72 14 [7,5,3,13,1,10,9,0,2,4] [] [] t219819 = true := by
  decide +kernel
def t219818 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219818_ok : checkTreeNode 11 72 14 [7,5,3,0,1,10,9,0,2,4] [13] [] t219818 = true := by
  decide +kernel
def t219817 : CertTree := (.conflictDup 0 3 7 9)
theorem t219817_ok : checkTreeNode 11 72 14 [7,5,3,0,1,9,11,13,2,4] [] [] t219817 = true := by
  decide +kernel
def t219816 : CertTree := (.conflictDup 1 4 4 7)
theorem t219816_ok : checkTreeNode 11 72 14 [7,5,3,13,1,9,11,0,2,4] [] [] t219816 = true := by
  decide +kernel
def t219815 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219815_ok : checkTreeNode 11 72 14 [7,5,3,0,1,9,11,0,2,4] [13] [] t219815 = true := by
  decide +kernel
def t219814 : CertTree := (.conflictDup 5 7 7 10)
theorem t219814_ok : checkTreeNode 11 72 14 [5,7,3,0,1,8,11,13,2,4] [] [] t219814 = true := by
  decide +kernel
def t219813 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t219813_ok : checkTreeNode 11 72 14 [5,7,3,13,1,8,11,0,2,4] [] [] t219813 = true := by
  decide +kernel
def t219812 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219812_ok : checkTreeNode 11 72 14 [5,7,3,0,1,8,11,0,2,4] [13] [] t219812 = true := by
  decide +kernel
def t219811 : CertTree := (.branch false t225566 [(3,t225567),(7,t225568)])
theorem t219811_ok : checkTreeNode 11 72 14 [4,6,3,0,1,11,8,0,2,5] [] [] t219811 = true := by
  dsimp only [t219811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225566_ok,t225567_ok,t225568_ok]
  decide +kernel
def t206811 : CertTree := (.branch false t219818 [(3,t219819),(7,t219820)])
theorem t206811_ok : checkTreeNode 11 72 13 [7,5,3,0,1,10,9,0,2,4] [] [] t206811 = true := by
  dsimp only [t206811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219818_ok,t219819_ok,t219820_ok]
  decide +kernel
def t206810 : CertTree := (.branch false t219815 [(3,t219816),(7,t219817)])
theorem t206810_ok : checkTreeNode 11 72 13 [7,5,3,0,1,9,11,0,2,4] [] [] t206810 = true := by
  dsimp only [t206810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219815_ok,t219816_ok,t219817_ok]
  decide +kernel
def t206809 : CertTree := (.branch false t219812 [(3,t219813),(7,t219814)])
theorem t206809_ok : checkTreeNode 11 72 13 [5,7,3,0,1,8,11,0,2,4] [] [] t206809 = true := by
  dsimp only [t206809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219812_ok,t219813_ok,t219814_ok]
  decide +kernel
def t206808 : CertTree := (.conflictDup 0 3 6 8)
theorem t206808_ok : checkTreeNode 11 72 13 [4,11,3,0,1,9,12,6,2,5] [] [] t206808 = true := by
  decide +kernel
def t206807 : CertTree := (.conflictDup 3 5 7 10)
theorem t206807_ok : checkTreeNode 11 72 13 [4,11,3,12,1,9,0,6,2,5] [] [] t206807 = true := by
  decide +kernel
def t206806 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206806_ok : checkTreeNode 11 72 13 [4,11,3,0,1,9,0,6,2,5] [12] [] t206806 = true := by
  decide +kernel
def t206805 : CertTree := (.advance 0 3 t219811)
theorem t206805_ok : checkTreeNode 11 72 13 [4,6,3,0,1,11,8,0,2,5] [] [] t206805 = true := by
  dsimp only [t206805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219811_ok]
  decide +kernel
def t182205 : CertTree := (.advance 0 2 t206811)
theorem t182205_ok : checkTreeNode 11 72 12 [7,5,3,0,1,10,9,0,2,4] [] [] t182205 = true := by
  dsimp only [t182205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206811_ok]
  decide +kernel
def t182204 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t182204_ok : checkTreeNode 11 72 12 [7,5,3,0,1,9,0,11,2,4] [] [] t182204 = true := by
  decide +kernel
def t182203 : CertTree := (.advance 0 2 t206810)
theorem t182203_ok : checkTreeNode 11 72 12 [7,5,3,0,1,9,11,0,2,4] [] [] t182203 = true := by
  dsimp only [t182203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206810_ok]
  decide +kernel
def t182202 : CertTree := (.conflictDup 0 2 3 5)
theorem t182202_ok : checkTreeNode 11 72 12 [7,5,3,11,1,9,0,0,2,4] [] [] t182202 = true := by
  decide +kernel
def t182201 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t182201_ok : checkTreeNode 11 72 12 [7,5,3,0,1,9,0,0,2,4] [11] [] t182201 = true := by
  decide +kernel
def t182200 : CertTree := (.conflictDup 4 7 7 10)
theorem t182200_ok : checkTreeNode 11 72 12 [5,10,3,0,1,7,9,11,2,4] [] [] t182200 = true := by
  decide +kernel
def t182199 : CertTree := (.conflictDup 0 2 2 5)
theorem t182199_ok : checkTreeNode 11 72 12 [5,10,3,11,1,7,9,0,2,4] [] [] t182199 = true := by
  decide +kernel
def t182198 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182198_ok : checkTreeNode 11 72 12 [5,10,3,0,1,7,9,0,2,4] [11] [] t182198 = true := by
  decide +kernel
def t182197 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t182197_ok : checkTreeNode 11 72 12 [5,7,3,0,1,8,0,11,2,4] [] [] t182197 = true := by
  decide +kernel
def t182196 : CertTree := (.advance 0 2 t206809)
theorem t182196_ok : checkTreeNode 11 72 12 [5,7,3,0,1,8,11,0,2,4] [] [] t182196 = true := by
  dsimp only [t182196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206809_ok]
  decide +kernel
def t182195 : CertTree := (.conflictDup 0 2 3 5)
theorem t182195_ok : checkTreeNode 11 72 12 [5,7,3,11,1,8,0,0,2,4] [] [] t182195 = true := by
  decide +kernel
def t182194 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t182194_ok : checkTreeNode 11 72 12 [5,7,3,0,1,8,0,0,2,4] [11] [] t182194 = true := by
  decide +kernel
def t182193 : CertTree := (.dual 5 [(1,p 0xd14830e1882)] [])
theorem t182193_ok : checkTreeNode 11 72 12 [4,0,3,0,1,9,11,6,2,5] [] [] t182193 = true := by
  decide +kernel
def t182192 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t182192_ok : checkTreeNode 11 72 12 [4,0,3,11,1,9,0,6,2,5] [] [] t182192 = true := by
  decide +kernel
def t182191 : CertTree := (.branch false t206806 [(3,t206807),(6,t206808)])
theorem t182191_ok : checkTreeNode 11 72 12 [4,11,3,0,1,9,0,6,2,5] [] [] t182191 = true := by
  dsimp only [t182191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206806_ok,t206807_ok,t206808_ok]
  decide +kernel
def t182190 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t182190_ok : checkTreeNode 11 72 12 [4,0,3,0,1,9,0,6,2,5] [11] [] t182190 = true := by
  decide +kernel
def t182189 : CertTree := (.conflictDup 0 3 7 9)
theorem t182189_ok : checkTreeNode 11 72 12 [4,6,3,0,1,0,8,11,2,5] [] [] t182189 = true := by
  decide +kernel
def t182188 : CertTree := (.advance 4 6 t206805)
theorem t182188_ok : checkTreeNode 11 72 12 [4,6,3,0,1,11,8,0,2,5] [] [] t182188 = true := by
  dsimp only [t182188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206805_ok]
  decide +kernel
def t182187 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t182187_ok : checkTreeNode 11 72 12 [4,6,3,11,1,0,8,0,2,5] [] [] t182187 = true := by
  decide +kernel
def t182186 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182186_ok : checkTreeNode 11 72 12 [4,6,3,0,1,0,8,0,2,5] [11] [] t182186 = true := by
  decide +kernel
def t149056 : CertTree := (.conflictDup 0 2 7 9)
theorem t149056_ok : checkTreeNode 11 72 11 [7,5,3,0,1,0,9,10,2,4] [] [] t149056 = true := by
  decide +kernel
def t149055 : CertTree := (.advance 4 6 t182205)
theorem t149055_ok : checkTreeNode 11 72 11 [7,5,3,0,1,10,9,0,2,4] [] [] t149055 = true := by
  dsimp only [t149055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182205_ok]
  decide +kernel
def t149054 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t149054_ok : checkTreeNode 11 72 11 [7,5,3,10,1,0,9,0,2,4] [] [] t149054 = true := by
  decide +kernel
def t149053 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149053_ok : checkTreeNode 11 72 11 [7,5,3,0,1,0,9,0,2,4] [10] [] t149053 = true := by
  decide +kernel
def t149052 : CertTree := (.branch false t182201 [(3,t182202),(6,t182203),(7,t182204)])
theorem t149052_ok : checkTreeNode 11 72 11 [7,5,3,0,1,9,0,0,2,4] [] [] t149052 = true := by
  dsimp only [t149052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182201_ok,t182202_ok,t182203_ok,t182204_ok]
  decide +kernel
def t149051 : CertTree := (.dual 7 [(1,p 0xf18830e1882)] [])
theorem t149051_ok : checkTreeNode 11 72 11 [5,0,3,0,1,7,10,9,2,4] [] [] t149051 = true := by
  decide +kernel
def t149050 : CertTree := (.conflictDup 3 5 7 9)
theorem t149050_ok : checkTreeNode 11 72 11 [5,0,3,10,1,7,0,9,2,4] [] [] t149050 = true := by
  decide +kernel
def t149049 : CertTree := (.conflictDup 0 2 7 10)
theorem t149049_ok : checkTreeNode 11 72 11 [5,10,3,0,1,7,0,9,2,4] [] [] t149049 = true := by
  decide +kernel
def t149048 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149048_ok : checkTreeNode 11 72 11 [5,0,3,0,1,7,0,9,2,4] [10] [] t149048 = true := by
  decide +kernel
def t149047 : CertTree := (.conflictDup 5 7 7 10)
theorem t149047_ok : checkTreeNode 11 72 11 [5,0,3,0,1,7,9,10,2,4] [] [] t149047 = true := by
  decide +kernel
def t149046 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t149046_ok : checkTreeNode 11 72 11 [5,0,3,10,1,7,9,0,2,4] [] [] t149046 = true := by
  decide +kernel
def t149045 : CertTree := (.branch false t182198 [(3,t182199),(7,t182200)])
theorem t149045_ok : checkTreeNode 11 72 11 [5,10,3,0,1,7,9,0,2,4] [] [] t149045 = true := by
  dsimp only [t149045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182198_ok,t182199_ok,t182200_ok]
  decide +kernel
def t149044 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149044_ok : checkTreeNode 11 72 11 [5,0,3,0,1,7,9,0,2,4] [10] [] t149044 = true := by
  decide +kernel
def t149043 : CertTree := (.conflictDup 1 3 7 9)
theorem t149043_ok : checkTreeNode 11 72 11 [5,9,3,0,1,7,0,10,2,4] [] [] t149043 = true := by
  decide +kernel
def t149042 : CertTree := (.conflictDup 0 3 5 7)
theorem t149042_ok : checkTreeNode 11 72 11 [5,9,3,0,1,7,10,0,2,4] [] [] t149042 = true := by
  decide +kernel
def t149041 : CertTree := (.conflictDup 0 2 2 5)
theorem t149041_ok : checkTreeNode 11 72 11 [5,9,3,10,1,7,0,0,2,4] [] [] t149041 = true := by
  decide +kernel
def t149040 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149040_ok : checkTreeNode 11 72 11 [5,9,3,0,1,7,0,0,2,4] [10] [] t149040 = true := by
  decide +kernel
def t149039 : CertTree := (.branch false t182194 [(3,t182195),(6,t182196),(7,t182197)])
theorem t149039_ok : checkTreeNode 11 72 11 [5,7,3,0,1,8,0,0,2,4] [] [] t149039 = true := by
  dsimp only [t149039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182194_ok,t182195_ok,t182196_ok,t182197_ok]
  decide +kernel
def t149038 : CertTree := (.branch false t182190 [(1,t182191),(3,t182192),(6,t182193)])
theorem t149038_ok : checkTreeNode 11 72 11 [4,0,3,0,1,9,0,6,2,5] [] [] t149038 = true := by
  dsimp only [t149038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182190_ok,t182191_ok,t182192_ok,t182193_ok]
  decide +kernel
def t149037 : CertTree := (.branch false t182186 [(3,t182187),(5,t182188),(7,t182189)])
theorem t149037_ok : checkTreeNode 11 72 11 [4,6,3,0,1,0,8,0,2,5] [] [] t149037 = true := by
  dsimp only [t149037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182186_ok,t182187_ok,t182188_ok,t182189_ok]
  decide +kernel
def t109862 : CertTree := (.conflictDup 0 3 7 10)
theorem t109862_ok : checkTreeNode 11 72 10 [7,5,3,0,1,0,0,9,2,4] [] [] t109862 = true := by
  decide +kernel
def t109861 : CertTree := (.branch false t149053 [(3,t149054),(5,t149055),(7,t149056)])
theorem t109861_ok : checkTreeNode 11 72 10 [7,5,3,0,1,0,9,0,2,4] [] [] t109861 = true := by
  dsimp only [t109861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149053_ok,t149054_ok,t149055_ok,t149056_ok]
  decide +kernel
def t109860 : CertTree := (.advance 4 6 t149052)
theorem t109860_ok : checkTreeNode 11 72 10 [7,5,3,0,1,9,0,0,2,4] [] [] t109860 = true := by
  dsimp only [t109860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149052_ok]
  decide +kernel
def t109859 : CertTree := (.conflictDup 0 2 2 4)
theorem t109859_ok : checkTreeNode 11 72 10 [7,5,3,9,1,0,0,0,2,4] [] [] t109859 = true := by
  decide +kernel
def t109858 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t109858_ok : checkTreeNode 11 72 10 [7,5,3,0,1,0,0,0,2,4] [9] [] t109858 = true := by
  decide +kernel
def t109857 : CertTree := (.conflictDup 1 3 7 9)
theorem t109857_ok : checkTreeNode 11 72 10 [5,8,3,0,1,0,7,9,2,4] [] [] t109857 = true := by
  decide +kernel
def t109856 : CertTree := (.conflictDup 0 3 5 7)
theorem t109856_ok : checkTreeNode 11 72 10 [5,8,3,0,1,9,7,0,2,4] [] [] t109856 = true := by
  decide +kernel
def t109855 : CertTree := (.conflictDup 0 2 2 5)
theorem t109855_ok : checkTreeNode 11 72 10 [5,8,3,9,1,0,7,0,2,4] [] [] t109855 = true := by
  decide +kernel
def t109854 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109854_ok : checkTreeNode 11 72 10 [5,8,3,0,1,0,7,0,2,4] [9] [] t109854 = true := by
  decide +kernel
def t109853 : CertTree := (.branch false t149048 [(1,t149049),(3,t149050),(6,t149051)])
theorem t109853_ok : checkTreeNode 11 72 10 [5,0,3,0,1,7,0,9,2,4] [] [] t109853 = true := by
  dsimp only [t109853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149048_ok,t149049_ok,t149050_ok,t149051_ok]
  decide +kernel
def t109852 : CertTree := (.branch false t149044 [(1,t149045),(3,t149046),(7,t149047)])
theorem t109852_ok : checkTreeNode 11 72 10 [5,0,3,0,1,7,9,0,2,4] [] [] t109852 = true := by
  dsimp only [t109852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149044_ok,t149045_ok,t149046_ok,t149047_ok]
  decide +kernel
def t109851 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t109851_ok : checkTreeNode 11 72 10 [5,0,3,9,1,7,0,0,2,4] [] [] t109851 = true := by
  decide +kernel
def t109850 : CertTree := (.branch false t149040 [(3,t149041),(6,t149042),(7,t149043)])
theorem t109850_ok : checkTreeNode 11 72 10 [5,9,3,0,1,7,0,0,2,4] [] [] t109850 = true := by
  dsimp only [t109850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149040_ok,t149041_ok,t149042_ok,t149043_ok]
  decide +kernel
def t109849 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109849_ok : checkTreeNode 11 72 10 [5,0,3,0,1,7,0,0,2,4] [9] [] t109849 = true := by
  decide +kernel
def t109848 : CertTree := (.conflictDup 0 3 7 10)
theorem t109848_ok : checkTreeNode 11 72 10 [5,7,3,0,1,0,8,9,2,4] [] [] t109848 = true := by
  decide +kernel
def t109847 : CertTree := (.conflictDup 1 3 4 6)
theorem t109847_ok : checkTreeNode 11 72 10 [5,7,3,0,1,9,8,0,2,4] [] [] t109847 = true := by
  decide +kernel
def t109846 : CertTree := (.conflictDup 1 3 3 5)
theorem t109846_ok : checkTreeNode 11 72 10 [5,7,3,9,1,0,8,0,2,4] [] [] t109846 = true := by
  decide +kernel
def t109845 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109845_ok : checkTreeNode 11 72 10 [5,7,3,0,1,0,8,0,2,4] [9] [] t109845 = true := by
  decide +kernel
def t109844 : CertTree := (.advance 1 3 t149039)
theorem t109844_ok : checkTreeNode 11 72 10 [5,7,3,0,1,8,0,0,2,4] [] [] t109844 = true := by
  dsimp only [t109844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149039_ok]
  decide +kernel
def t109843 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t109843_ok : checkTreeNode 11 72 10 [4,0,3,0,1,0,9,6,2,5] [] [] t109843 = true := by
  decide +kernel
def t109842 : CertTree := (.advance 4 6 t149038)
theorem t109842_ok : checkTreeNode 11 72 10 [4,0,3,0,1,9,0,6,2,5] [] [] t109842 = true := by
  dsimp only [t109842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149038_ok]
  decide +kernel
def t109841 : CertTree := (.conflictDup 2 5 7 10)
theorem t109841_ok : checkTreeNode 11 72 10 [4,0,3,9,1,0,0,6,2,5] [] [] t109841 = true := by
  decide +kernel
def t109840 : CertTree := (.conflictDup 0 2 7 10)
theorem t109840_ok : checkTreeNode 11 72 10 [4,9,3,0,1,0,0,6,2,5] [] [] t109840 = true := by
  decide +kernel
def t109839 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t109839_ok : checkTreeNode 11 72 10 [4,0,3,0,1,0,0,6,2,5] [9] [] t109839 = true := by
  decide +kernel
def t109838 : CertTree := (.conflictDup 1 3 7 9)
theorem t109838_ok : checkTreeNode 11 72 10 [4,8,3,0,1,0,6,9,2,5] [] [] t109838 = true := by
  decide +kernel
def t109837 : CertTree := (.conflictDup 0 3 5 7)
theorem t109837_ok : checkTreeNode 11 72 10 [4,8,3,0,1,9,6,0,2,5] [] [] t109837 = true := by
  decide +kernel
def t109836 : CertTree := (.conflictDup 0 2 2 4)
theorem t109836_ok : checkTreeNode 11 72 10 [4,8,3,9,1,0,6,0,2,5] [] [] t109836 = true := by
  decide +kernel
def t109835 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109835_ok : checkTreeNode 11 72 10 [4,8,3,0,1,0,6,0,2,5] [9] [] t109835 = true := by
  decide +kernel
def t109834 : CertTree := (.advance 0 2 t149037)
theorem t109834_ok : checkTreeNode 11 72 10 [4,6,3,0,1,0,8,0,2,5] [] [] t109834 = true := by
  dsimp only [t109834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149037_ok]
  decide +kernel
def t109833 : CertTree := (.conflictDup 0 2 7 9)
theorem t109833_ok : checkTreeNode 11 72 10 [4,7,3,0,1,0,5,9,2,6] [] [] t109833 = true := by
  decide +kernel
def t109832 : CertTree := (.conflictDup 0 3 5 7)
theorem t109832_ok : checkTreeNode 11 72 10 [4,7,3,0,1,9,5,0,2,6] [] [] t109832 = true := by
  decide +kernel
def t109831 : CertTree := (.conflictDup 1 3 3 5)
theorem t109831_ok : checkTreeNode 11 72 10 [4,7,3,9,1,0,5,0,2,6] [] [] t109831 = true := by
  decide +kernel
def t109830 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109830_ok : checkTreeNode 11 72 10 [4,7,3,0,1,0,5,0,2,6] [9] [] t109830 = true := by
  decide +kernel
def t70264 : CertTree := (.branch false t109858 [(3,t109859),(5,t109860),(6,t109861),(7,t109862)])
theorem t70264_ok : checkTreeNode 11 72 9 [7,5,3,0,1,0,0,0,2,4] [] [] t70264 = true := by
  dsimp only [t70264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109858_ok,t109859_ok,t109860_ok,t109861_ok,t109862_ok]
  decide +kernel
def t70263 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70263_ok : checkTreeNode 11 72 9 [5,0,3,0,1,0,8,7,2,4] [] [] t70263 = true := by
  decide +kernel
def t70262 : CertTree := (.conflictDup 4 6 7 9)
theorem t70262_ok : checkTreeNode 11 72 9 [5,0,3,0,1,8,0,7,2,4] [] [] t70262 = true := by
  decide +kernel
def t70261 : CertTree := (.conflictDup 3 5 7 9)
theorem t70261_ok : checkTreeNode 11 72 9 [5,0,3,8,1,0,0,7,2,4] [] [] t70261 = true := by
  decide +kernel
def t70260 : CertTree := (.conflictDup 0 2 7 10)
theorem t70260_ok : checkTreeNode 11 72 9 [5,8,3,0,1,0,0,7,2,4] [] [] t70260 = true := by
  decide +kernel
def t70259 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70259_ok : checkTreeNode 11 72 9 [5,0,3,0,1,0,0,7,2,4] [8] [] t70259 = true := by
  decide +kernel
def t70258 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70258_ok : checkTreeNode 11 72 9 [5,0,3,0,1,0,7,8,2,4] [] [] t70258 = true := by
  decide +kernel
def t70257 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70257_ok : checkTreeNode 11 72 9 [5,0,3,0,1,8,7,0,2,4] [] [] t70257 = true := by
  decide +kernel
def t70256 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t70256_ok : checkTreeNode 11 72 9 [5,0,3,8,1,0,7,0,2,4] [] [] t70256 = true := by
  decide +kernel
def t70255 : CertTree := (.branch false t109854 [(3,t109855),(5,t109856),(7,t109857)])
theorem t70255_ok : checkTreeNode 11 72 9 [5,8,3,0,1,0,7,0,2,4] [] [] t70255 = true := by
  dsimp only [t70255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109854_ok,t109855_ok,t109856_ok,t109857_ok]
  decide +kernel
def t70254 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70254_ok : checkTreeNode 11 72 9 [5,0,3,0,1,0,7,0,2,4] [8] [] t70254 = true := by
  decide +kernel
def t70253 : CertTree := (.branch false t109849 [(1,t109850),(3,t109851),(6,t109852),(7,t109853)])
theorem t70253_ok : checkTreeNode 11 72 9 [5,0,3,0,1,7,0,0,2,4] [] [] t70253 = true := by
  dsimp only [t70253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109849_ok,t109850_ok,t109851_ok,t109852_ok,t109853_ok]
  decide +kernel
def t70252 : CertTree := (.conflictDup 1 3 7 9)
theorem t70252_ok : checkTreeNode 11 72 9 [5,7,3,0,1,0,0,8,2,4] [] [] t70252 = true := by
  decide +kernel
def t70251 : CertTree := (.branch false t109845 [(3,t109846),(5,t109847),(7,t109848)])
theorem t70251_ok : checkTreeNode 11 72 9 [5,7,3,0,1,0,8,0,2,4] [] [] t70251 = true := by
  dsimp only [t70251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109845_ok,t109846_ok,t109847_ok,t109848_ok]
  decide +kernel
def t70250 : CertTree := (.advance 4 6 t109844)
theorem t70250_ok : checkTreeNode 11 72 9 [5,7,3,0,1,8,0,0,2,4] [] [] t70250 = true := by
  dsimp only [t70250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109844_ok]
  decide +kernel
def t70249 : CertTree := (.conflictDup 0 2 2 5)
theorem t70249_ok : checkTreeNode 11 72 9 [5,7,3,8,1,0,0,0,2,4] [] [] t70249 = true := by
  decide +kernel
def t70248 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70248_ok : checkTreeNode 11 72 9 [5,7,3,0,1,0,0,0,2,4] [8] [] t70248 = true := by
  decide +kernel
def t70247 : CertTree := (.branch false t109839 [(1,t109840),(3,t109841),(5,t109842),(6,t109843)])
theorem t70247_ok : checkTreeNode 11 72 9 [4,0,3,0,1,0,0,6,2,5] [] [] t70247 = true := by
  dsimp only [t70247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109839_ok,t109840_ok,t109841_ok,t109842_ok,t109843_ok]
  decide +kernel
def t70246 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70246_ok : checkTreeNode 11 72 9 [4,0,3,0,1,0,6,8,2,5] [] [] t70246 = true := by
  decide +kernel
def t70245 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70245_ok : checkTreeNode 11 72 9 [4,0,3,0,1,8,6,0,2,5] [] [] t70245 = true := by
  decide +kernel
def t70244 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t70244_ok : checkTreeNode 11 72 9 [4,0,3,8,1,0,6,0,2,5] [] [] t70244 = true := by
  decide +kernel
def t70243 : CertTree := (.branch false t109835 [(3,t109836),(5,t109837),(7,t109838)])
theorem t70243_ok : checkTreeNode 11 72 9 [4,8,3,0,1,0,6,0,2,5] [] [] t70243 = true := by
  dsimp only [t70243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109835_ok,t109836_ok,t109837_ok,t109838_ok]
  decide +kernel
def t70242 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70242_ok : checkTreeNode 11 72 9 [4,0,3,0,1,0,6,0,2,5] [8] [] t70242 = true := by
  decide +kernel
def t70241 : CertTree := (.conflictDup 0 2 7 9)
theorem t70241_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,0,8,2,5] [] [] t70241 = true := by
  decide +kernel
def t70240 : CertTree := (.advance 1 3 t109834)
theorem t70240_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,8,0,2,5] [] [] t70240 = true := by
  dsimp only [t70240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109834_ok]
  decide +kernel
def t70239 : CertTree := (.conflictDup 1 3 4 6)
theorem t70239_ok : checkTreeNode 11 72 9 [4,6,3,0,1,8,0,0,2,5] [] [] t70239 = true := by
  decide +kernel
def t70238 : CertTree := (.conflictDup 1 3 3 5)
theorem t70238_ok : checkTreeNode 11 72 9 [4,6,3,8,1,0,0,0,2,5] [] [] t70238 = true := by
  decide +kernel
def t70237 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70237_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,0,0,2,5] [8] [] t70237 = true := by
  decide +kernel
def t70236 : CertTree := (.branch false t109830 [(3,t109831),(5,t109832),(7,t109833)])
theorem t70236_ok : checkTreeNode 11 72 9 [4,7,3,0,1,0,5,0,2,6] [] [] t70236 = true := by
  dsimp only [t70236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109830_ok,t109831_ok,t109832_ok,t109833_ok]
  decide +kernel
def t38484 : CertTree := (.dual 10001 [(667,p 0x2a890628d14830a410b),(666,p 0x2678e628b14830a4107),(1334,p 0x1e68c6287),(666,p 0x3)] [])
theorem t38484_ok : checkTreeNode 11 72 8 [0,5,3,0,1,0,0,7,2,4] [] [] t38484 = true := by
  decide +kernel
def t38483 : CertTree := (.dual 10003 [(417,p 0x54a41ca94628f1c830c410b),(416,p 0x54a41c78e628d14830a4107),(417,p 0x2a520e3c731458a4187),(5417,p 0x3)] [])
theorem t38483_ok : checkTreeNode 11 72 8 [0,5,3,0,1,0,7,0,2,4] [] [] t38483 = true := by
  decide +kernel
def t38482 : CertTree := (.conflictDup 1 3 4 6)
theorem t38482_ok : checkTreeNode 11 72 8 [0,5,3,0,1,7,0,0,2,4] [] [] t38482 = true := by
  decide +kernel
def t38481 : CertTree := (.conflictDup 1 3 3 5)
theorem t38481_ok : checkTreeNode 11 72 8 [0,5,3,7,1,0,0,0,2,4] [] [] t38481 = true := by
  decide +kernel
def t38480 : CertTree := (.advance 1 3 t70264)
theorem t38480_ok : checkTreeNode 11 72 8 [7,5,3,0,1,0,0,0,2,4] [] [] t38480 = true := by
  dsimp only [t38480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70264_ok]
  decide +kernel
def t38479 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t38479_ok : checkTreeNode 11 72 8 [0,5,3,0,1,0,0,0,2,4] [7] [] t38479 = true := by
  decide +kernel
def t38478 : CertTree := (.branch false t70259 [(1,t70260),(3,t70261),(5,t70262),(6,t70263)])
theorem t38478_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,0,7,2,4] [] [] t38478 = true := by
  dsimp only [t38478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70259_ok,t70260_ok,t70261_ok,t70262_ok,t70263_ok]
  decide +kernel
def t38477 : CertTree := (.branch false t70254 [(1,t70255),(3,t70256),(5,t70257),(7,t70258)])
theorem t38477_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,7,0,2,4] [] [] t38477 = true := by
  dsimp only [t38477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70254_ok,t70255_ok,t70256_ok,t70257_ok,t70258_ok]
  decide +kernel
def t38476 : CertTree := (.advance 4 6 t70253)
theorem t38476_ok : checkTreeNode 11 72 8 [5,0,3,0,1,7,0,0,2,4] [] [] t38476 = true := by
  dsimp only [t38476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70253_ok]
  decide +kernel
def t38475 : CertTree := (.dual 10002 [(313,p 0x555548314398818c3162882),(937,p 0x5553c7314398818c3162882)] [])
theorem t38475_ok : checkTreeNode 11 72 8 [5,0,3,7,1,0,0,0,2,4] [] [] t38475 = true := by
  decide +kernel
def t38474 : CertTree := (.branch false t70248 [(3,t70249),(5,t70250),(6,t70251),(7,t70252)])
theorem t38474_ok : checkTreeNode 11 72 8 [5,7,3,0,1,0,0,0,2,4] [] [] t38474 = true := by
  dsimp only [t38474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70248_ok,t70249_ok,t70250_ok,t70251_ok,t70252_ok]
  decide +kernel
def t38473 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38473_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,0,0,2,4] [7] [] t38473 = true := by
  decide +kernel
def t38472 : CertTree := (.advance 7 9 t70247)
theorem t38472_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,0,6,2,5] [] [] t38472 = true := by
  dsimp only [t38472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70247_ok]
  decide +kernel
def t38471 : CertTree := (.branch false t70242 [(1,t70243),(3,t70244),(5,t70245),(7,t70246)])
theorem t38471_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,6,0,2,5] [] [] t38471 = true := by
  dsimp only [t38471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70242_ok,t70243_ok,t70244_ok,t70245_ok,t70246_ok]
  decide +kernel
def t38470 : CertTree := (.branch false t70237 [(3,t70238),(5,t70239),(6,t70240),(7,t70241)])
theorem t38470_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,0,0,2,5] [] [] t38470 = true := by
  dsimp only [t38470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70237_ok,t70238_ok,t70239_ok,t70240_ok,t70241_ok]
  decide +kernel
def t38469 : CertTree := (.dual 10001 [(741,p 0x78e628b14830e1882),(1111,p 0x78e628b14830e1082),(741,p 0x1e318a14840e1082),(370,p 0x318c14840a1082),(370,p 0x10840a1082)] [])
theorem t38469_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,5,7,2,6] [] [] t38469 = true := by
  decide +kernel
def t38468 : CertTree := (.conflictDup 4 6 8 10)
theorem t38468_ok : checkTreeNode 11 72 8 [4,0,3,0,1,7,5,0,2,6] [] [] t38468 = true := by
  decide +kernel
def t38467 : CertTree := (.conflictDup 3 5 8 10)
theorem t38467_ok : checkTreeNode 11 72 8 [4,0,3,7,1,0,5,0,2,6] [] [] t38467 = true := by
  decide +kernel
def t38466 : CertTree := (.advance 8 10 t70236)
theorem t38466_ok : checkTreeNode 11 72 8 [4,7,3,0,1,0,5,0,2,6] [] [] t38466 = true := by
  dsimp only [t38466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70236_ok]
  decide +kernel
def t38465 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38465_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,5,0,2,6] [7] [] t38465 = true := by
  decide +kernel
def t18448 : CertTree := (.branch false t38479 [(0,t38480),(3,t38481),(5,t38482),(6,t38483),(7,t38484)])
theorem t18448_ok : checkTreeNode 11 72 7 [0,5,3,0,1,0,0,0,2,4] [] [] t18448 = true := by
  dsimp only [t18448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38479_ok,t38480_ok,t38481_ok,t38482_ok,t38483_ok,t38484_ok]
  decide +kernel
def t18447 : CertTree := (.branch false t38473 [(1,t38474),(3,t38475),(5,t38476),(6,t38477),(7,t38478)])
theorem t18447_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,0,0,2,4] [] [] t18447 = true := by
  dsimp only [t18447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38473_ok,t38474_ok,t38475_ok,t38476_ok,t38477_ok,t38478_ok]
  decide +kernel
def t18446 : CertTree := (.advance 8 10 t38472)
theorem t18446_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,0,6,2,5] [] [] t18446 = true := by
  dsimp only [t18446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38472_ok]
  decide +kernel
def t18445 : CertTree := (.advance 8 10 t38471)
theorem t18445_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,6,0,2,5] [] [] t18445 = true := by
  dsimp only [t18445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38471_ok]
  decide +kernel
def t18444 : CertTree := (.conflictDup 4 6 8 10)
theorem t18444_ok : checkTreeNode 11 72 7 [4,0,3,0,1,6,0,0,2,5] [] [] t18444 = true := by
  decide +kernel
def t18443 : CertTree := (.conflictDup 3 5 8 10)
theorem t18443_ok : checkTreeNode 11 72 7 [4,0,3,6,1,0,0,0,2,5] [] [] t18443 = true := by
  decide +kernel
def t18442 : CertTree := (.advance 8 10 t38470)
theorem t18442_ok : checkTreeNode 11 72 7 [4,6,3,0,1,0,0,0,2,5] [] [] t18442 = true := by
  dsimp only [t18442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38470_ok]
  decide +kernel
def t18441 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18441_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,0,0,2,5] [6] [] t18441 = true := by
  decide +kernel
def t18440 : CertTree := (.branch false t38465 [(1,t38466),(3,t38467),(5,t38468),(7,t38469)])
theorem t18440_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,5,0,2,6] [] [] t18440 = true := by
  dsimp only [t18440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38465_ok,t38466_ok,t38467_ok,t38468_ok,t38469_ok]
  decide +kernel
def t18439 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t18439_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,5,6,2,0] [] [] t18439 = true := by
  decide +kernel
def t18438 : CertTree := (.dual 10003 [(270,p 0x1529492a520e290614828f18831a3082),(271,p 0x1529492a520e290614828f18831a2882),(270,p 0x1529492a520e250612828f18831a2882),(811,p 0x2a529221080a1082),(810,p 0xa5281084)] [])
theorem t18438_ok : checkTreeNode 11 72 7 [4,0,3,0,1,6,5,0,2,0] [] [] t18438 = true := by
  decide +kernel
def t18437 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t18437_ok : checkTreeNode 11 72 7 [4,0,3,6,1,0,5,0,2,0] [] [] t18437 = true := by
  decide +kernel
def t18436 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906)] [])
theorem t18436_ok : checkTreeNode 11 72 7 [4,6,3,0,1,0,5,0,2,0] [] [] t18436 = true := by
  decide +kernel
def t18435 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t18435_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,5,0,2,0] [6] [] t18435 = true := by
  decide +kernel
def t18434 : CertTree := (.conflictDup 1 3 8 10)
theorem t18434_ok : checkTreeNode 11 72 7 [4,5,3,0,1,0,0,0,2,6] [] [] t18434 = true := by
  decide +kernel
def t18433 : CertTree := (.conflictDup 1 3 7 9)
theorem t18433_ok : checkTreeNode 11 72 7 [4,5,3,0,1,0,0,6,2,0] [] [] t18433 = true := by
  decide +kernel
def t18432 : CertTree := (.dual 10 [(1,p 0xa94a49525071e398a2c520c2904),(1,p 0x54a524a92838f1cc5162906),(1,p 0x1529491a318a),(1,p 0x2a5292)] [])
theorem t18432_ok : checkTreeNode 11 72 7 [4,5,3,0,1,0,6,0,2,0] [] [] t18432 = true := by
  decide +kernel
def t18431 : CertTree := (.dual 10003 [(270,p 0x1529492aa94730a39478c41862083102),(271,p 0x1529492aa94730a39478c41862082902),(270,p 0x1529492aa92730939478c41862082902),(811,p 0x54a5244210),(810,p 0x5294)] [])
theorem t18431_ok : checkTreeNode 11 72 7 [4,5,3,0,1,6,0,0,2,0] [] [] t18431 = true := by
  decide +kernel
def t18430 : CertTree := (.conflictDup 0 2 2 4)
theorem t18430_ok : checkTreeNode 11 72 7 [4,5,3,6,1,0,0,0,2,0] [] [] t18430 = true := by
  decide +kernel
def t18429 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t18429_ok : checkTreeNode 11 72 7 [4,5,3,0,1,0,0,0,2,0] [6] [] t18429 = true := by
  decide +kernel
def t6715 : CertTree := (.dual 10000 [(392,p 0x55528c51a31062c9),(196,p 0x55320c51a31062c9),(1177,p 0x4cd18c51629061c7),(588,p 0x1a318a1c3)] [])
theorem t6715_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,0,5,2,4] [] [] t6715 = true := by
  decide +kernel
def t6714 : CertTree := (.dual 10003 [(417,p 0xa94839528c51e390634b),(416,p 0xa94838f1cc51a29062c7),(417,p 0xa94838f1cc51629061c7),(2083,p 0x143),(3334,p 0x3)] [])
theorem t6714_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,5,0,2,4] [] [] t6714 = true := by
  decide +kernel
def t6713 : CertTree := (.conflictDup 4 6 8 10)
theorem t6713_ok : checkTreeNode 11 72 6 [0,0,3,0,1,5,0,0,2,4] [] [] t6713 = true := by
  decide +kernel
def t6712 : CertTree := (.conflictDup 3 5 8 10)
theorem t6712_ok : checkTreeNode 11 72 6 [0,0,3,5,1,0,0,0,2,4] [] [] t6712 = true := by
  decide +kernel
def t6711 : CertTree := (.advance 8 10 t18448)
theorem t6711_ok : checkTreeNode 11 72 6 [0,5,3,0,1,0,0,0,2,4] [] [] t6711 = true := by
  dsimp only [t6711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18448_ok]
  decide +kernel
def t6710 : CertTree := (.advance 8 10 t18447)
theorem t6710_ok : checkTreeNode 11 72 6 [5,0,3,0,1,0,0,0,2,4] [] [] t6710 = true := by
  dsimp only [t6710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18447_ok]
  decide +kernel
def t6709 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t6709_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,0,0,2,4] [5] [] t6709 = true := by
  decide +kernel
def t6708 : CertTree := (.branch false t18441 [(1,t18442),(3,t18443),(5,t18444),(6,t18445),(7,t18446)])
theorem t6708_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,0,2,5] [] [] t6708 = true := by
  dsimp only [t6708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18441_ok,t18442_ok,t18443_ok,t18444_ok,t18445_ok,t18446_ok]
  decide +kernel
def t6707 : CertTree := (.dual 50 [(1,p 0x2a529229482aa94628d1883162882),(7,p 0x2a529229482678e628b14830e1882),(3,p 0x2a529229481e68c628b14830e1882),(2,p 0x2a52923463141084)] [])
theorem t6707_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,5,2,0] [] [] t6707 = true := by
  decide +kernel
def t6706 : CertTree := (.branch false t18435 [(1,t18436),(3,t18437),(5,t18438),(7,t18439),(9,t18440)])
theorem t6706_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,5,0,2,0] [] [] t6706 = true := by
  dsimp only [t6706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18435_ok,t18436_ok,t18437_ok,t18438_ok,t18439_ok,t18440_ok]
  decide +kernel
def t6705 : CertTree := (.dual 10000 [(714,p 0x2a529255528e614728f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t6705_ok : checkTreeNode 11 72 6 [4,0,3,0,1,5,0,0,2,0] [] [] t6705 = true := by
  decide +kernel
def t6704 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t6704_ok : checkTreeNode 11 72 6 [4,0,3,5,1,0,0,0,2,0] [] [] t6704 = true := by
  decide +kernel
def t6703 : CertTree := (.branch false t18429 [(3,t18430),(5,t18431),(6,t18432),(7,t18433),(9,t18434)])
theorem t6703_ok : checkTreeNode 11 72 6 [4,5,3,0,1,0,0,0,2,0] [] [] t6703 = true := by
  dsimp only [t6703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18429_ok,t18430_ok,t18431_ok,t18432_ok,t18433_ok,t18434_ok]
  decide +kernel
def t6702 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6702_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,0,2,0] [5] [] t6702 = true := by
  decide +kernel
def t1908 : CertTree := (.branch false t6709 [(0,t6710),(1,t6711),(3,t6712),(5,t6713),(6,t6714),(7,t6715)])
theorem t1908_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,0,2,4] [] [] t1908 = true := by
  dsimp only [t1908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6709_ok,t6710_ok,t6711_ok,t6712_ok,t6713_ok,t6714_ok,t6715_ok]
  decide +kernel
def t1907 : CertTree := (.dual 10000 [(652,p 0x54a524529055524c51a31062cb),(435,p 0x54a52452904cf18c51629061c7),(326,p 0x54a524529044d18c51629061c7),(109,p 0x54a52452903cd18c51629061c7),(326,p 0xa94a48a52079a318a1c7),(3152,p 0x14a503)] [])
theorem t1907_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,4,2,0] [] [] t1907 = true := by
  decide +kernel
def t1906 : CertTree := (.dual 10000 [(769,p 0x54a524a94839324c51e31062cb),(385,p 0x54a524a94838f1cc51629061c7),(2308,p 0x5294143),(2692,p 0x14a503)] [])
theorem t1906_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,4,0,2,0] [] [] t1906 = true := by
  decide +kernel
def t1905 : CertTree := (.dual 10000 [(714,p 0x54a524aaa51cc28e51e390634d),(715,p 0x54a5244a101c7),(3571,p 0x14a503)] [])
theorem t1905_ok : checkTreeNode 11 72 5 [0,0,3,0,1,4,0,0,2,0] [] [] t1905 = true := by
  decide +kernel
def t1904 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628731031862cb),(2,p 0x2a52925554473143188249),(2,p 0x1529492a79e318a1c7),(1,p 0x1529491e318c145),(9,p 0x14a503)] [])
theorem t1904_ok : checkTreeNode 11 72 5 [0,0,3,4,1,0,0,0,2,0] [] [] t1904 = true := by
  decide +kernel
def t1903 : CertTree := (.dual 10002 [(1667,p 0x54a524aa678e628b14830a4107),(833,p 0x54a52499e68c6287),(833,p 0x1529491e68c6285),(834,p 0x14a503)] [])
theorem t1903_ok : checkTreeNode 11 72 5 [0,4,3,0,1,0,0,0,2,0] [] [] t1903 = true := by
  decide +kernel
def t1902 : CertTree := (.branch false t6702 [(1,t6703),(3,t6704),(5,t6705),(6,t6706),(7,t6707),(9,t6708)])
theorem t1902_ok : checkTreeNode 11 72 5 [4,0,3,0,1,0,0,0,2,0] [] [] t1902 = true := by
  dsimp only [t1902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6702_ok,t6703_ok,t6704_ok,t6705_ok,t6706_ok,t6707_ok,t6708_ok]
  decide +kernel
def t1901 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e31062cb),(2,p 0xa94a4955511cc51a2906249),(2,p 0x2a529254f3c631429081c7),(1,p 0x2a52923c63182108145),(9,p 0x14a503)] [])
theorem t1901_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,0,2,0] [4] [] t1901 = true := by
  decide +kernel
def t370 : CertTree := (.dual 10005 [(556,p 0xa94a49554a39851ca3cd34d),(555,p 0xa94a4953c739839ca3471c7),(556,p 0x54a524a9e39cc2c71c7),(3333,p 0x14a503)] [])
theorem t370_ok : checkTreeNode 11 72 4 [0,0,0,0,1,3,0,0,2,0] [] [] t370 = true := by
  decide +kernel
def t369 : CertTree := (.dual 50 [(2,p 0xa94a49555524c512620d34b),(1,p 0xa94a4955511cc50e620d2cb),(2,p 0xa94a49554f1cc50e620b2cb),(3,p 0x54a5244210143),(2,p 0xa5284210143),(3,p 0x5294143),(17,p 0x14a503)] [])
theorem t369_ok : checkTreeNode 11 72 4 [0,0,0,3,1,0,0,0,2,0] [] [] t369 = true := by
  decide +kernel
def t368 : CertTree := (.branch false t1901 [(0,t1902),(1,t1903),(3,t1904),(5,t1905),(6,t1906),(7,t1907),(9,t1908)])
theorem t368_ok : checkTreeNode 11 72 4 [0,0,3,0,1,0,0,0,2,0] [] [] t368 = true := by
  dsimp only [t368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1901_ok,t1902_ok,t1903_ok,t1904_ok,t1905_ok,t1906_ok,t1907_ok,t1908_ok]
  decide +kernel
end Pure11L72
