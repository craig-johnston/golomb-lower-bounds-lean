import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230609 : CertTree := (.conflictDup 0 3 6 10)
theorem t230609_ok : checkTreeNode 11 72 21 [1,5,20,3,10,4,8,7,9,2] [] [] t230609 = true := by
  decide +kernel
def t230608 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t230608_ok : checkTreeNode 11 72 21 [1,5,0,3,10,4,8,7,9,2] [20] [] t230608 = true := by
  decide +kernel
def t230582 : CertTree := (.branch false t230608 [(2,t230609)])
theorem t230582_ok : checkTreeNode 11 72 20 [1,5,0,3,10,4,8,7,9,2] [] [] t230582 = true := by
  dsimp only [t230582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230608_ok,t230609_ok]
  decide +kernel
def t230434 : CertTree := (.advance 5 8 t230582)
theorem t230434_ok : checkTreeNode 11 72 19 [1,5,0,3,10,4,8,7,9,2] [] [] t230434 = true := by
  dsimp only [t230434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230582_ok]
  decide +kernel
def t230057 : CertTree := (.advance 7 10 t230434)
theorem t230057_ok : checkTreeNode 11 72 18 [1,5,0,3,10,4,8,7,9,2] [] [] t230057 = true := by
  dsimp only [t230057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230434_ok]
  decide +kernel
def t230056 : CertTree := (.conflictDup 1 3 7 9)
theorem t230056_ok : checkTreeNode 11 72 18 [1,5,17,3,9,4,7,14,8,2] [15] [] t230056 = true := by
  decide +kernel
def t230055 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230055_ok : checkTreeNode 11 72 18 [1,5,0,3,9,4,7,14,8,2] [17,15] [] t230055 = true := by
  decide +kernel
def t229132 : CertTree := (.conflictDup 2 4 6 8)
theorem t229132_ok : checkTreeNode 11 72 17 [1,5,16,3,10,4,8,11,7,2] [15] [] t229132 = true := by
  decide +kernel
def t229131 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229131_ok : checkTreeNode 11 72 17 [1,5,0,3,10,4,8,11,7,2] [16,15] [] t229131 = true := by
  decide +kernel
def t229130 : CertTree := (.conflictDup 0 3 7 10)
theorem t229130_ok : checkTreeNode 11 72 17 [1,5,16,3,11,4,8,13,7,2] [10] [] t229130 = true := by
  decide +kernel
def t229129 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229129_ok : checkTreeNode 11 72 17 [1,5,0,3,11,4,8,13,7,2] [16,10] [] t229129 = true := by
  decide +kernel
def t229128 : CertTree := (.conflictDup 2 4 7 10)
theorem t229128_ok : checkTreeNode 11 72 17 [1,5,16,3,8,4,14,10,7,2] [13] [] t229128 = true := by
  decide +kernel
def t229127 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229127_ok : checkTreeNode 11 72 17 [1,5,0,3,8,4,14,10,7,2] [16,13] [] t229127 = true := by
  decide +kernel
def t229126 : CertTree := (.conflictDup 1 3 7 10)
theorem t229126_ok : checkTreeNode 11 72 17 [1,5,16,3,10,4,11,12,7,2] [8] [] t229126 = true := by
  decide +kernel
def t229125 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229125_ok : checkTreeNode 11 72 17 [1,5,0,3,10,4,11,12,7,2] [16,8] [] t229125 = true := by
  decide +kernel
def t229124 : CertTree := (.advance 3 6 t230057)
theorem t229124_ok : checkTreeNode 11 72 17 [1,5,0,3,10,4,8,7,9,2] [] [] t229124 = true := by
  dsimp only [t229124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230057_ok]
  decide +kernel
def t229123 : CertTree := (.branch false t230055 [(2,t230056)])
theorem t229123_ok : checkTreeNode 11 72 17 [1,5,0,3,9,4,7,14,8,2] [15] [] t229123 = true := by
  dsimp only [t229123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230055_ok,t230056_ok]
  decide +kernel
def t229122 : CertTree := (.conflictDup 3 6 7 10)
theorem t229122_ok : checkTreeNode 11 72 17 [1,5,9,3,16,4,7,13,8,2] [] [] t229122 = true := by
  decide +kernel
def t229121 : CertTree := (.dual 10000 [(1429,p 0x1a3148),(1428,p 0x1a2948)] [])
theorem t229121_ok : checkTreeNode 11 72 17 [1,5,9,3,0,4,7,13,8,2] [16] [] t229121 = true := by
  decide +kernel
def t226989 : CertTree := (.conflictDup 1 3 7 10)
theorem t226989_ok : checkTreeNode 11 72 16 [1,5,15,3,10,4,8,11,7,2] [] [] t226989 = true := by
  decide +kernel
def t226988 : CertTree := (.branch false t229131 [(2,t229132)])
theorem t226988_ok : checkTreeNode 11 72 16 [1,5,0,3,10,4,8,11,7,2] [15] [] t226988 = true := by
  dsimp only [t226988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229131_ok,t229132_ok]
  decide +kernel
def t226987 : CertTree := (.conflictDup 4 7 7 9)
theorem t226987_ok : checkTreeNode 11 72 16 [1,5,0,3,10,4,8,15,7,2] [11] [] t226987 = true := by
  decide +kernel
def t226986 : CertTree := (.dual 5 [(1,p 0x54841c420c)] [])
theorem t226986_ok : checkTreeNode 11 72 16 [1,5,15,3,10,4,8,0,7,2] [11] [] t226986 = true := by
  decide +kernel
def t226985 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t226985_ok : checkTreeNode 11 72 16 [1,5,0,3,10,4,8,0,7,2] [15,11] [] t226985 = true := by
  decide +kernel
def t226984 : CertTree := (.branch false t229129 [(2,t229130)])
theorem t226984_ok : checkTreeNode 11 72 16 [1,5,0,3,11,4,8,13,7,2] [10] [] t226984 = true := by
  dsimp only [t226984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229129_ok,t229130_ok]
  decide +kernel
def t226983 : CertTree := (.branch false t229127 [(2,t229128)])
theorem t226983_ok : checkTreeNode 11 72 16 [1,5,0,3,8,4,14,10,7,2] [13] [] t226983 = true := by
  dsimp only [t226983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229127_ok,t229128_ok]
  decide +kernel
def t226982 : CertTree := (.conflictDup 1 3 7 10)
theorem t226982_ok : checkTreeNode 11 72 16 [1,5,15,3,10,4,12,11,7,2] [8] [] t226982 = true := by
  decide +kernel
def t226981 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226981_ok : checkTreeNode 11 72 16 [1,5,0,3,10,4,12,11,7,2] [15,8] [] t226981 = true := by
  decide +kernel
def t226980 : CertTree := (.branch false t229125 [(2,t229126)])
theorem t226980_ok : checkTreeNode 11 72 16 [1,5,0,3,10,4,11,12,7,2] [8] [] t226980 = true := by
  dsimp only [t226980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229125_ok,t229126_ok]
  decide +kernel
def t226979 : CertTree := (.advance 7 9 t229124)
theorem t226979_ok : checkTreeNode 11 72 16 [1,5,0,3,10,4,8,7,9,2] [] [] t226979 = true := by
  dsimp only [t226979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229124_ok]
  decide +kernel
def t226978 : CertTree := (.conflictDup 0 4 7 10)
theorem t226978_ok : checkTreeNode 11 72 16 [1,5,15,3,9,4,7,14,8,2] [] [] t226978 = true := by
  decide +kernel
def t226977 : CertTree := (.advance 3 6 t229123)
theorem t226977_ok : checkTreeNode 11 72 16 [1,5,0,3,9,4,7,14,8,2] [15] [] t226977 = true := by
  dsimp only [t226977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229123_ok]
  decide +kernel
def t226976 : CertTree := (.conflictDup 3 7 7 9)
theorem t226976_ok : checkTreeNode 11 72 16 [1,5,0,3,9,4,7,15,8,2] [14] [] t226976 = true := by
  decide +kernel
def t226975 : CertTree := (.conflictDup 1 3 4 7)
theorem t226975_ok : checkTreeNode 11 72 16 [1,5,15,3,9,4,7,0,8,2] [14] [] t226975 = true := by
  decide +kernel
def t226974 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t226974_ok : checkTreeNode 11 72 16 [1,5,0,3,9,4,7,0,8,2] [15,14] [] t226974 = true := by
  decide +kernel
def t226973 : CertTree := (.branch false t229121 [(4,t229122)])
theorem t226973_ok : checkTreeNode 11 72 16 [1,5,9,3,0,4,7,13,8,2] [] [] t226973 = true := by
  dsimp only [t226973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229121_ok,t229122_ok]
  decide +kernel
def t226972 : CertTree := (.conflictDup 0 3 6 10)
theorem t226972_ok : checkTreeNode 11 72 16 [1,9,15,3,4,14,12,5,6,2] [] [] t226972 = true := by
  decide +kernel
def t226971 : CertTree := (.dual 1 [] [])
theorem t226971_ok : checkTreeNode 11 72 16 [1,9,0,3,4,14,12,5,6,2] [15] [] t226971 = true := by
  decide +kernel
def t226970 : CertTree := (.conflictDup 1 4 6 9)
theorem t226970_ok : checkTreeNode 11 72 16 [1,9,14,3,4,12,15,5,6,2] [] [] t226970 = true := by
  decide +kernel
def t226969 : CertTree := (.dual 1 [] [])
theorem t226969_ok : checkTreeNode 11 72 16 [1,9,14,3,4,12,0,5,6,2] [15] [] t226969 = true := by
  decide +kernel
def t222863 : CertTree := (.branch false t226988 [(2,t226989)])
theorem t222863_ok : checkTreeNode 11 72 15 [1,5,0,3,10,4,8,11,7,2] [] [] t222863 = true := by
  dsimp only [t222863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226988_ok,t226989_ok]
  decide +kernel
def t222862 : CertTree := (.branch false t226985 [(2,t226986),(7,t226987)])
theorem t222862_ok : checkTreeNode 11 72 15 [1,5,0,3,10,4,8,0,7,2] [11] [] t222862 = true := by
  dsimp only [t222862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226985_ok,t226986_ok,t226987_ok]
  decide +kernel
def t222861 : CertTree := (.advance 4 6 t226984)
theorem t222861_ok : checkTreeNode 11 72 15 [1,5,0,3,11,4,8,13,7,2] [10] [] t222861 = true := by
  dsimp only [t222861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226984_ok]
  decide +kernel
def t222860 : CertTree := (.advance 3 6 t226983)
theorem t222860_ok : checkTreeNode 11 72 15 [1,5,0,3,8,4,14,10,7,2] [13] [] t222860 = true := by
  dsimp only [t222860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226983_ok]
  decide +kernel
def t222859 : CertTree := (.conflictDup 1 3 7 10)
theorem t222859_ok : checkTreeNode 11 72 15 [1,5,14,3,8,4,0,10,7,2] [13] [] t222859 = true := by
  decide +kernel
def t222858 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222858_ok : checkTreeNode 11 72 15 [1,5,0,3,8,4,0,10,7,2] [14,13] [] t222858 = true := by
  decide +kernel
def t222857 : CertTree := (.branch false t226981 [(2,t226982)])
theorem t222857_ok : checkTreeNode 11 72 15 [1,5,0,3,10,4,12,11,7,2] [8] [] t222857 = true := by
  dsimp only [t222857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226981_ok,t226982_ok]
  decide +kernel
def t222856 : CertTree := (.advance 5 7 t226980)
theorem t222856_ok : checkTreeNode 11 72 15 [1,5,0,3,10,4,11,12,7,2] [8] [] t222856 = true := by
  dsimp only [t222856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226980_ok]
  decide +kernel
def t222855 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222855_ok : checkTreeNode 11 72 15 [1,5,0,3,9,4,14,7,8,2] [11] [] t222855 = true := by
  decide +kernel
def t222854 : CertTree := (.conflictDup 2 4 7 10)
theorem t222854_ok : checkTreeNode 11 72 15 [1,5,14,3,9,4,0,7,8,2] [11] [] t222854 = true := by
  decide +kernel
def t222853 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222853_ok : checkTreeNode 11 72 15 [1,5,0,3,9,4,0,7,8,2] [14,11] [] t222853 = true := by
  decide +kernel
def t222852 : CertTree := (.advance 6 8 t226979)
theorem t222852_ok : checkTreeNode 11 72 15 [1,5,0,3,10,4,8,7,9,2] [] [] t222852 = true := by
  dsimp only [t222852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226979_ok]
  decide +kernel
def t222851 : CertTree := (.branch false t226977 [(2,t226978)])
theorem t222851_ok : checkTreeNode 11 72 15 [1,5,0,3,9,4,7,14,8,2] [] [] t222851 = true := by
  dsimp only [t222851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226977_ok,t226978_ok]
  decide +kernel
def t222850 : CertTree := (.conflictDup 0 3 4 7)
theorem t222850_ok : checkTreeNode 11 72 15 [1,5,14,3,9,4,7,0,8,2] [] [] t222850 = true := by
  decide +kernel
def t222849 : CertTree := (.branch false t226974 [(2,t226975),(7,t226976)])
theorem t222849_ok : checkTreeNode 11 72 15 [1,5,0,3,9,4,7,0,8,2] [14] [] t222849 = true := by
  dsimp only [t222849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226974_ok,t226975_ok,t226976_ok]
  decide +kernel
def t222848 : CertTree := (.advance 0 3 t226973)
theorem t222848_ok : checkTreeNode 11 72 15 [1,5,9,3,0,4,7,13,8,2] [] [] t222848 = true := by
  dsimp only [t222848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226973_ok]
  decide +kernel
def t222847 : CertTree := (.branch false t226971 [(2,t226972)])
theorem t222847_ok : checkTreeNode 11 72 15 [1,9,0,3,4,14,12,5,6,2] [] [] t222847 = true := by
  dsimp only [t222847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226971_ok,t226972_ok]
  decide +kernel
def t222846 : CertTree := (.conflictDup 1 3 6 9)
theorem t222846_ok : checkTreeNode 11 72 15 [1,9,14,3,4,0,12,5,6,2] [] [] t222846 = true := by
  decide +kernel
def t222845 : CertTree := (.dual 1 [] [])
theorem t222845_ok : checkTreeNode 11 72 15 [1,9,0,3,4,0,12,5,6,2] [14] [] t222845 = true := by
  decide +kernel
def t222844 : CertTree := (.conflictDup 3 6 6 8)
theorem t222844_ok : checkTreeNode 11 72 15 [1,9,0,3,4,12,14,5,6,2] [] [] t222844 = true := by
  decide +kernel
def t222843 : CertTree := (.branch false t226969 [(6,t226970)])
theorem t222843_ok : checkTreeNode 11 72 15 [1,9,14,3,4,12,0,5,6,2] [] [] t222843 = true := by
  dsimp only [t222843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226969_ok,t226970_ok]
  decide +kernel
def t222842 : CertTree := (.dual 1 [] [])
theorem t222842_ok : checkTreeNode 11 72 15 [1,9,0,3,4,12,0,5,6,2] [14] [] t222842 = true := by
  decide +kernel
def t222841 : CertTree := (.conflictDup 3 6 6 10)
theorem t222841_ok : checkTreeNode 11 72 15 [1,0,9,3,4,14,6,5,8,2] [] [] t222841 = true := by
  decide +kernel
def t222840 : CertTree := (.conflictDup 0 2 7 10)
theorem t222840_ok : checkTreeNode 11 72 15 [1,14,9,3,4,0,6,5,8,2] [] [] t222840 = true := by
  decide +kernel
def t222839 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t222839_ok : checkTreeNode 11 72 15 [1,0,9,3,4,0,6,5,8,2] [14] [] t222839 = true := by
  decide +kernel
def t213211 : CertTree := (.advance 4 6 t222863)
theorem t213211_ok : checkTreeNode 11 72 14 [1,5,0,3,10,4,8,11,7,2] [] [] t213211 = true := by
  dsimp only [t213211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222863_ok]
  decide +kernel
def t213210 : CertTree := (.advance 4 6 t222862)
theorem t213210_ok : checkTreeNode 11 72 14 [1,5,0,3,10,4,8,0,7,2] [11] [] t213210 = true := by
  dsimp only [t213210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222862_ok]
  decide +kernel
def t213209 : CertTree := (.advance 3 5 t222861)
theorem t213209_ok : checkTreeNode 11 72 14 [1,5,0,3,11,4,8,13,7,2] [10] [] t213209 = true := by
  dsimp only [t213209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222861_ok]
  decide +kernel
def t213208 : CertTree := (.conflictDup 1 3 3 6)
theorem t213208_ok : checkTreeNode 11 72 14 [1,5,13,3,11,4,8,0,7,2] [10] [] t213208 = true := by
  decide +kernel
def t213207 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213207_ok : checkTreeNode 11 72 14 [1,5,0,3,11,4,8,0,7,2] [13,10] [] t213207 = true := by
  decide +kernel
def t213206 : CertTree := (.conflictDup 5 7 7 9)
theorem t213206_ok : checkTreeNode 11 72 14 [1,5,0,3,8,4,13,10,7,2] [] [] t213206 = true := by
  decide +kernel
def t213205 : CertTree := (.conflictDup 0 3 7 10)
theorem t213205_ok : checkTreeNode 11 72 14 [1,5,13,3,8,4,0,10,7,2] [] [] t213205 = true := by
  decide +kernel
def t213204 : CertTree := (.branch false t222858 [(2,t222859),(6,t222860)])
theorem t213204_ok : checkTreeNode 11 72 14 [1,5,0,3,8,4,0,10,7,2] [13] [] t213204 = true := by
  dsimp only [t213204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222858_ok,t222859_ok,t222860_ok]
  decide +kernel
def t213203 : CertTree := (.conflictDup 4 7 7 10)
theorem t213203_ok : checkTreeNode 11 72 14 [1,5,0,3,8,4,10,13,7,2] [] [] t213203 = true := by
  decide +kernel
def t213202 : CertTree := (.conflictDup 0 4 4 7)
theorem t213202_ok : checkTreeNode 11 72 14 [1,5,13,3,8,4,10,0,7,2] [] [] t213202 = true := by
  decide +kernel
def t213201 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t213201_ok : checkTreeNode 11 72 14 [1,5,0,3,8,4,10,0,7,2] [13] [] t213201 = true := by
  decide +kernel
def t213200 : CertTree := (.conflictDup 0 3 7 10)
theorem t213200_ok : checkTreeNode 11 72 14 [1,5,13,3,11,4,12,10,7,2] [8] [] t213200 = true := by
  decide +kernel
def t213199 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t213199_ok : checkTreeNode 11 72 14 [1,5,0,3,11,4,12,10,7,2] [13,8] [] t213199 = true := by
  decide +kernel
def t213198 : CertTree := (.conflictDup 1 3 7 9)
theorem t213198_ok : checkTreeNode 11 72 14 [1,5,13,3,12,4,10,11,7,2] [8] [] t213198 = true := by
  decide +kernel
def t213197 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t213197_ok : checkTreeNode 11 72 14 [1,5,0,3,12,4,10,11,7,2] [13,8] [] t213197 = true := by
  decide +kernel
def t213196 : CertTree := (.advance 4 6 t222857)
theorem t213196_ok : checkTreeNode 11 72 14 [1,5,0,3,10,4,12,11,7,2] [8] [] t213196 = true := by
  dsimp only [t213196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222857_ok]
  decide +kernel
def t213195 : CertTree := (.advance 4 6 t222856)
theorem t213195_ok : checkTreeNode 11 72 14 [1,5,0,3,10,4,11,12,7,2] [8] [] t213195 = true := by
  dsimp only [t213195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222856_ok]
  decide +kernel
def t213194 : CertTree := (.branch false t222853 [(2,t222854),(6,t222855)])
theorem t213194_ok : checkTreeNode 11 72 14 [1,5,0,3,9,4,0,7,8,2] [11] [] t213194 = true := by
  dsimp only [t213194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222853_ok,t222854_ok,t222855_ok]
  decide +kernel
def t213193 : CertTree := (.advance 4 6 t222852)
theorem t213193_ok : checkTreeNode 11 72 14 [1,5,0,3,10,4,8,7,9,2] [] [] t213193 = true := by
  dsimp only [t213193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222852_ok]
  decide +kernel
def t213192 : CertTree := (.branch false t222849 [(2,t222850),(7,t222851)])
theorem t213192_ok : checkTreeNode 11 72 14 [1,5,0,3,9,4,7,0,8,2] [] [] t213192 = true := by
  dsimp only [t213192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222849_ok,t222850_ok,t222851_ok]
  decide +kernel
def t213191 : CertTree := (.advance 1 3 t222848)
theorem t213191_ok : checkTreeNode 11 72 14 [1,5,9,3,0,4,7,13,8,2] [] [] t213191 = true := by
  dsimp only [t213191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222848_ok]
  decide +kernel
def t213190 : CertTree := (.conflictDup 1 4 4 6)
theorem t213190_ok : checkTreeNode 11 72 14 [1,5,9,3,13,4,7,0,8,2] [] [] t213190 = true := by
  decide +kernel
def t213189 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t213189_ok : checkTreeNode 11 72 14 [1,5,9,3,0,4,7,0,8,2] [13] [] t213189 = true := by
  decide +kernel
def t213188 : CertTree := (.conflictDup 3 7 7 9)
theorem t213188_ok : checkTreeNode 11 72 14 [1,5,0,3,7,4,8,9,13,2] [] [] t213188 = true := by
  decide +kernel
def t213187 : CertTree := (.conflictDup 1 4 5 8)
theorem t213187_ok : checkTreeNode 11 72 14 [1,5,13,3,7,4,8,9,0,2] [] [] t213187 = true := by
  decide +kernel
def t213186 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t213186_ok : checkTreeNode 11 72 14 [1,5,0,3,7,4,8,9,0,2] [13] [] t213186 = true := by
  decide +kernel
def t213185 : CertTree := (.branch false t222845 [(2,t222846),(5,t222847)])
theorem t213185_ok : checkTreeNode 11 72 14 [1,9,0,3,4,0,12,5,6,2] [] [] t213185 = true := by
  dsimp only [t213185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222845_ok,t222846_ok,t222847_ok]
  decide +kernel
def t213184 : CertTree := (.branch false t222842 [(2,t222843),(6,t222844)])
theorem t213184_ok : checkTreeNode 11 72 14 [1,9,0,3,4,12,0,5,6,2] [] [] t213184 = true := by
  dsimp only [t213184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222842_ok,t222843_ok,t222844_ok]
  decide +kernel
def t213183 : CertTree := (.branch false t222839 [(1,t222840),(5,t222841)])
theorem t213183_ok : checkTreeNode 11 72 14 [1,0,9,3,4,0,6,5,8,2] [] [] t213183 = true := by
  dsimp only [t213183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222839_ok,t222840_ok,t222841_ok]
  decide +kernel
def t213182 : CertTree := (.conflictDup 4 6 7 10)
theorem t213182_ok : checkTreeNode 11 72 14 [1,8,0,3,4,13,6,5,10,2] [] [] t213182 = true := by
  decide +kernel
def t213181 : CertTree := (.conflictDup 1 3 6 9)
theorem t213181_ok : checkTreeNode 11 72 14 [1,8,13,3,4,0,6,5,10,2] [] [] t213181 = true := by
  decide +kernel
def t213180 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t213180_ok : checkTreeNode 11 72 14 [1,8,0,3,4,0,6,5,10,2] [13] [] t213180 = true := by
  decide +kernel
def t194199 : CertTree := (.advance 3 5 t213211)
theorem t194199_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,8,11,7,2] [] [] t194199 = true := by
  dsimp only [t194199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213211_ok]
  decide +kernel
def t194198 : CertTree := (.advance 3 5 t213210)
theorem t194198_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,8,0,7,2] [11] [] t194198 = true := by
  dsimp only [t194198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213210_ok]
  decide +kernel
def t194197 : CertTree := (.branch false t213207 [(2,t213208),(7,t213209)])
theorem t194197_ok : checkTreeNode 11 72 13 [1,5,0,3,11,4,8,0,7,2] [10] [] t194197 = true := by
  dsimp only [t194197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213207_ok,t213208_ok,t213209_ok]
  decide +kernel
def t194196 : CertTree := (.branch false t213204 [(2,t213205),(6,t213206)])
theorem t194196_ok : checkTreeNode 11 72 13 [1,5,0,3,8,4,0,10,7,2] [] [] t194196 = true := by
  dsimp only [t194196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213204_ok,t213205_ok,t213206_ok]
  decide +kernel
def t194195 : CertTree := (.branch false t213201 [(2,t213202),(7,t213203)])
theorem t194195_ok : checkTreeNode 11 72 13 [1,5,0,3,8,4,10,0,7,2] [] [] t194195 = true := by
  dsimp only [t194195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213201_ok,t213202_ok,t213203_ok]
  decide +kernel
def t194194 : CertTree := (.conflictDup 3 6 7 10)
theorem t194194_ok : checkTreeNode 11 72 13 [1,5,0,3,12,4,11,10,7,2] [8] [] t194194 = true := by
  decide +kernel
def t194193 : CertTree := (.conflictDup 1 3 7 9)
theorem t194193_ok : checkTreeNode 11 72 13 [1,5,12,3,0,4,11,10,7,2] [8] [] t194193 = true := by
  decide +kernel
def t194192 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194192_ok : checkTreeNode 11 72 13 [1,5,0,3,0,4,11,10,7,2] [12,8] [] t194192 = true := by
  decide +kernel
def t194191 : CertTree := (.branch false t213199 [(2,t213200)])
theorem t194191_ok : checkTreeNode 11 72 13 [1,5,0,3,11,4,12,10,7,2] [8] [] t194191 = true := by
  dsimp only [t194191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213199_ok,t213200_ok]
  decide +kernel
def t194190 : CertTree := (.conflictDup 1 3 7 9)
theorem t194190_ok : checkTreeNode 11 72 13 [1,5,12,3,11,4,0,10,7,2] [8] [] t194190 = true := by
  decide +kernel
def t194189 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t194189_ok : checkTreeNode 11 72 13 [1,5,0,3,11,4,0,10,7,2] [12,8] [] t194189 = true := by
  decide +kernel
def t194188 : CertTree := (.branch false t213197 [(2,t213198)])
theorem t194188_ok : checkTreeNode 11 72 13 [1,5,0,3,12,4,10,11,7,2] [8] [] t194188 = true := by
  dsimp only [t194188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213197_ok,t213198_ok]
  decide +kernel
def t194187 : CertTree := (.conflictDup 1 4 7 10)
theorem t194187_ok : checkTreeNode 11 72 13 [1,5,12,3,0,4,10,11,7,2] [8] [] t194187 = true := by
  decide +kernel
def t194186 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194186_ok : checkTreeNode 11 72 13 [1,5,0,3,0,4,10,11,7,2] [12,8] [] t194186 = true := by
  decide +kernel
def t194185 : CertTree := (.advance 3 5 t213196)
theorem t194185_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,12,11,7,2] [8] [] t194185 = true := by
  dsimp only [t194185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213196_ok]
  decide +kernel
def t194184 : CertTree := (.conflictDup 1 4 7 10)
theorem t194184_ok : checkTreeNode 11 72 13 [1,5,12,3,10,4,0,11,7,2] [8] [] t194184 = true := by
  decide +kernel
def t194183 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t194183_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,0,11,7,2] [12,8] [] t194183 = true := by
  decide +kernel
def t194182 : CertTree := (.advance 3 5 t213195)
theorem t194182_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,11,12,7,2] [8] [] t194182 = true := by
  dsimp only [t194182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213195_ok]
  decide +kernel
def t194181 : CertTree := (.conflictDup 2 4 5 7)
theorem t194181_ok : checkTreeNode 11 72 13 [1,5,12,3,10,4,11,0,7,2] [8] [] t194181 = true := by
  decide +kernel
def t194180 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194180_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,11,0,7,2] [12,8] [] t194180 = true := by
  decide +kernel
def t194179 : CertTree := (.advance 4 6 t213194)
theorem t194179_ok : checkTreeNode 11 72 13 [1,5,0,3,9,4,0,7,8,2] [11] [] t194179 = true := by
  dsimp only [t194179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213194_ok]
  decide +kernel
def t194178 : CertTree := (.advance 3 5 t213193)
theorem t194178_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,8,7,9,2] [] [] t194178 = true := by
  dsimp only [t194178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213193_ok]
  decide +kernel
def t194177 : CertTree := (.conflictDup 5 7 7 9)
theorem t194177_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,12,7,9,2] [8] [] t194177 = true := by
  decide +kernel
def t194176 : CertTree := (.conflictDup 0 3 7 10)
theorem t194176_ok : checkTreeNode 11 72 13 [1,5,12,3,10,4,0,7,9,2] [8] [] t194176 = true := by
  decide +kernel
def t194175 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t194175_ok : checkTreeNode 11 72 13 [1,5,0,3,10,4,0,7,9,2] [12,8] [] t194175 = true := by
  decide +kernel
def t194174 : CertTree := (.conflictDup 3 6 7 10)
theorem t194174_ok : checkTreeNode 11 72 13 [1,5,0,3,12,4,7,9,8,2] [] [] t194174 = true := by
  decide +kernel
def t194173 : CertTree := (.conflictDup 1 3 7 9)
theorem t194173_ok : checkTreeNode 11 72 13 [1,5,12,3,0,4,7,9,8,2] [] [] t194173 = true := by
  decide +kernel
def t194172 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t194172_ok : checkTreeNode 11 72 13 [1,5,0,3,0,4,7,9,8,2] [12] [] t194172 = true := by
  decide +kernel
def t194171 : CertTree := (.advance 4 6 t213192)
theorem t194171_ok : checkTreeNode 11 72 13 [1,5,0,3,9,4,7,0,8,2] [] [] t194171 = true := by
  dsimp only [t194171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213192_ok]
  decide +kernel
def t194170 : CertTree := (.branch false t213189 [(4,t213190),(7,t213191)])
theorem t194170_ok : checkTreeNode 11 72 13 [1,5,9,3,0,4,7,0,8,2] [] [] t194170 = true := by
  dsimp only [t194170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213189_ok,t213190_ok,t213191_ok]
  decide +kernel
def t194169 : CertTree := (.conflictDup 3 6 8 10)
theorem t194169_ok : checkTreeNode 11 72 13 [1,5,0,3,7,4,9,8,12,2] [] [] t194169 = true := by
  decide +kernel
def t194168 : CertTree := (.conflictDup 1 3 6 8)
theorem t194168_ok : checkTreeNode 11 72 13 [1,5,12,3,7,4,9,8,0,2] [] [] t194168 = true := by
  decide +kernel
def t194167 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194167_ok : checkTreeNode 11 72 13 [1,5,0,3,7,4,9,8,0,2] [12] [] t194167 = true := by
  decide +kernel
def t194166 : CertTree := (.branch false t213186 [(2,t213187),(8,t213188)])
theorem t194166_ok : checkTreeNode 11 72 13 [1,5,0,3,7,4,8,9,0,2] [] [] t194166 = true := by
  dsimp only [t194166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213186_ok,t213187_ok,t213188_ok]
  decide +kernel
def t194165 : CertTree := (.advance 7 10 t213185)
theorem t194165_ok : checkTreeNode 11 72 13 [1,9,0,3,4,0,12,5,6,2] [] [] t194165 = true := by
  dsimp only [t194165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213185_ok]
  decide +kernel
def t194164 : CertTree := (.advance 7 10 t213184)
theorem t194164_ok : checkTreeNode 11 72 13 [1,9,0,3,4,12,0,5,6,2] [] [] t194164 = true := by
  dsimp only [t194164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213184_ok]
  decide +kernel
def t194163 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t194163_ok : checkTreeNode 11 72 13 [1,9,12,3,4,0,0,5,6,2] [] [] t194163 = true := by
  decide +kernel
def t194162 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194162_ok : checkTreeNode 11 72 13 [1,9,0,3,4,0,0,5,6,2] [12] [] t194162 = true := by
  decide +kernel
def t194161 : CertTree := (.advance 7 9 t213183)
theorem t194161_ok : checkTreeNode 11 72 13 [1,0,9,3,4,0,6,5,8,2] [] [] t194161 = true := by
  dsimp only [t194161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213183_ok]
  decide +kernel
def t194160 : CertTree := (.branch false t213180 [(2,t213181),(5,t213182)])
theorem t194160_ok : checkTreeNode 11 72 13 [1,8,0,3,4,0,6,5,10,2] [] [] t194160 = true := by
  dsimp only [t194160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213180_ok,t213181_ok,t213182_ok]
  decide +kernel
def t194159 : CertTree := (.conflictDup 4 6 8 10)
theorem t194159_ok : checkTreeNode 11 72 13 [1,8,0,3,4,10,6,5,12,2] [] [] t194159 = true := by
  decide +kernel
def t194158 : CertTree := (.conflictDup 0 3 5 8)
theorem t194158_ok : checkTreeNode 11 72 13 [1,8,12,3,4,10,6,5,0,2] [] [] t194158 = true := by
  decide +kernel
def t194157 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194157_ok : checkTreeNode 11 72 13 [1,8,0,3,4,10,6,5,0,2] [12] [] t194157 = true := by
  decide +kernel
def t194156 : CertTree := (.conflictDup 5 7 7 9)
theorem t194156_ok : checkTreeNode 11 72 13 [1,8,0,3,4,6,11,5,12,2] [] [] t194156 = true := by
  decide +kernel
def t194155 : CertTree := (.conflictDup 0 3 4 7)
theorem t194155_ok : checkTreeNode 11 72 13 [1,8,12,3,4,6,11,5,0,2] [] [] t194155 = true := by
  decide +kernel
def t194154 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194154_ok : checkTreeNode 11 72 13 [1,8,0,3,4,6,11,5,0,2] [12] [] t194154 = true := by
  decide +kernel
def t165309 : CertTree := (.conflictDup 4 6 7 9)
theorem t165309_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,10,8,7,2] [] [] t165309 = true := by
  decide +kernel
def t165308 : CertTree := (.conflictDup 0 3 7 10)
theorem t165308_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,10,8,7,2] [] [] t165308 = true := by
  decide +kernel
def t165307 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t165307_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,10,8,7,2] [11] [] t165307 = true := by
  decide +kernel
def t165306 : CertTree := (.conflictDup 5 7 7 9)
theorem t165306_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,11,8,7,2] [10] [] t165306 = true := by
  decide +kernel
def t165305 : CertTree := (.conflictDup 4 6 7 9)
theorem t165305_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,0,8,7,2] [10] [] t165305 = true := by
  decide +kernel
def t165304 : CertTree := (.conflictDup 0 3 7 10)
theorem t165304_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,0,8,7,2] [10] [] t165304 = true := by
  decide +kernel
def t165303 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165303_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,0,8,7,2] [11,10] [] t165303 = true := by
  decide +kernel
def t165302 : CertTree := (.conflictDup 3 6 6 8)
theorem t165302_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,8,10,7,2] [] [] t165302 = true := by
  decide +kernel
def t165301 : CertTree := (.conflictDup 1 4 7 10)
theorem t165301_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,8,10,7,2] [] [] t165301 = true := by
  decide +kernel
def t165300 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t165300_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,8,10,7,2] [11] [] t165300 = true := by
  decide +kernel
def t165299 : CertTree := (.advance 5 7 t194199)
theorem t165299_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,8,11,7,2] [] [] t165299 = true := by
  dsimp only [t165299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194199_ok]
  decide +kernel
def t165298 : CertTree := (.conflictDup 2 4 4 6)
theorem t165298_ok : checkTreeNode 11 72 12 [1,5,11,3,10,4,8,0,7,2] [] [] t165298 = true := by
  decide +kernel
def t165297 : CertTree := (.advance 5 7 t194198)
theorem t165297_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,8,0,7,2] [11] [] t165297 = true := by
  dsimp only [t165297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194198_ok]
  decide +kernel
def t165296 : CertTree := (.conflictDup 1 4 7 9)
theorem t165296_ok : checkTreeNode 11 72 12 [1,5,10,3,0,4,8,11,7,2] [] [] t165296 = true := by
  decide +kernel
def t165295 : CertTree := (.conflictDup 1 3 4 6)
theorem t165295_ok : checkTreeNode 11 72 12 [1,5,10,3,11,4,8,0,7,2] [] [] t165295 = true := by
  decide +kernel
def t165294 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t165294_ok : checkTreeNode 11 72 12 [1,5,10,3,0,4,8,0,7,2] [11] [] t165294 = true := by
  decide +kernel
def t165293 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t165293_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,8,11,7,2] [10] [] t165293 = true := by
  decide +kernel
def t165292 : CertTree := (.advance 5 7 t194197)
theorem t165292_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,8,0,7,2] [10] [] t165292 = true := by
  dsimp only [t165292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194197_ok]
  decide +kernel
def t165291 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t165291_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,8,0,7,2] [10] [] t165291 = true := by
  decide +kernel
def t165290 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165290_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,8,0,7,2] [11,10] [] t165290 = true := by
  decide +kernel
def t165289 : CertTree := (.advance 4 6 t194196)
theorem t165289_ok : checkTreeNode 11 72 12 [1,5,0,3,8,4,0,10,7,2] [] [] t165289 = true := by
  dsimp only [t165289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194196_ok]
  decide +kernel
def t165288 : CertTree := (.advance 4 6 t194195)
theorem t165288_ok : checkTreeNode 11 72 12 [1,5,0,3,8,4,10,0,7,2] [] [] t165288 = true := by
  dsimp only [t165288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194195_ok]
  decide +kernel
def t165287 : CertTree := (.branch false t194192 [(2,t194193),(4,t194194)])
theorem t165287_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,11,10,7,2] [8] [] t165287 = true := by
  dsimp only [t165287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194192_ok,t194193_ok,t194194_ok]
  decide +kernel
def t165286 : CertTree := (.branch false t194189 [(2,t194190),(6,t194191)])
theorem t165286_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,0,10,7,2] [8] [] t165286 = true := by
  dsimp only [t165286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194189_ok,t194190_ok,t194191_ok]
  decide +kernel
def t165285 : CertTree := (.conflictDup 1 4 7 10)
theorem t165285_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,0,10,7,2] [8] [] t165285 = true := by
  decide +kernel
def t165284 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165284_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,0,10,7,2] [11,8] [] t165284 = true := by
  decide +kernel
def t165283 : CertTree := (.branch false t194186 [(2,t194187),(4,t194188)])
theorem t165283_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,10,11,7,2] [8] [] t165283 = true := by
  dsimp only [t165283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194186_ok,t194187_ok,t194188_ok]
  decide +kernel
def t165282 : CertTree := (.conflictDup 3 5 5 7)
theorem t165282_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,10,0,7,2] [8] [] t165282 = true := by
  decide +kernel
def t165281 : CertTree := (.conflictDup 2 4 5 7)
theorem t165281_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,10,0,7,2] [8] [] t165281 = true := by
  decide +kernel
def t165280 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165280_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,10,0,7,2] [11,8] [] t165280 = true := by
  decide +kernel
def t165279 : CertTree := (.branch false t194183 [(2,t194184),(6,t194185)])
theorem t165279_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,0,11,7,2] [8] [] t165279 = true := by
  dsimp only [t165279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194183_ok,t194184_ok,t194185_ok]
  decide +kernel
def t165278 : CertTree := (.branch false t194180 [(2,t194181),(7,t194182)])
theorem t165278_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,11,0,7,2] [8] [] t165278 = true := by
  dsimp only [t165278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194180_ok,t194181_ok,t194182_ok]
  decide +kernel
def t165277 : CertTree := (.conflictDup 2 4 4 6)
theorem t165277_ok : checkTreeNode 11 72 12 [1,5,11,3,10,4,0,0,7,2] [8] [] t165277 = true := by
  decide +kernel
def t165276 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t165276_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,0,0,7,2] [11,8] [] t165276 = true := by
  decide +kernel
def t165275 : CertTree := (.conflictDup 4 6 7 9)
theorem t165275_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,9,7,8,2] [] [] t165275 = true := by
  decide +kernel
def t165274 : CertTree := (.conflictDup 0 3 7 10)
theorem t165274_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,9,7,8,2] [] [] t165274 = true := by
  decide +kernel
def t165273 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t165273_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,9,7,8,2] [11] [] t165273 = true := by
  decide +kernel
def t165272 : CertTree := (.conflictDup 5 7 7 9)
theorem t165272_ok : checkTreeNode 11 72 12 [1,5,0,3,9,4,11,7,8,2] [] [] t165272 = true := by
  decide +kernel
def t165271 : CertTree := (.conflictDup 0 3 7 10)
theorem t165271_ok : checkTreeNode 11 72 12 [1,5,11,3,9,4,0,7,8,2] [] [] t165271 = true := by
  decide +kernel
def t165270 : CertTree := (.advance 3 5 t194179)
theorem t165270_ok : checkTreeNode 11 72 12 [1,5,0,3,9,4,0,7,8,2] [11] [] t165270 = true := by
  dsimp only [t165270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194179_ok]
  decide +kernel
def t165269 : CertTree := (.conflictDup 5 7 7 9)
theorem t165269_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,11,7,8,2] [9] [] t165269 = true := by
  decide +kernel
def t165268 : CertTree := (.conflictDup 4 6 7 9)
theorem t165268_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,0,7,8,2] [9] [] t165268 = true := by
  decide +kernel
def t165267 : CertTree := (.conflictDup 0 3 7 10)
theorem t165267_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,0,7,8,2] [9] [] t165267 = true := by
  decide +kernel
def t165266 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165266_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,0,7,8,2] [11,9] [] t165266 = true := by
  decide +kernel
def t165265 : CertTree := (.advance 5 7 t194178)
theorem t165265_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,8,7,9,2] [] [] t165265 = true := by
  dsimp only [t165265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194178_ok]
  decide +kernel
def t165264 : CertTree := (.branch false t194175 [(2,t194176),(6,t194177)])
theorem t165264_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,0,7,9,2] [8] [] t165264 = true := by
  dsimp only [t165264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194175_ok,t194176_ok,t194177_ok]
  decide +kernel
def t165263 : CertTree := (.branch false t194172 [(2,t194173),(4,t194174)])
theorem t165263_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,7,9,8,2] [] [] t165263 = true := by
  dsimp only [t165263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194172_ok,t194173_ok,t194174_ok]
  decide +kernel
def t165262 : CertTree := (.advance 3 5 t194171)
theorem t165262_ok : checkTreeNode 11 72 12 [1,5,0,3,9,4,7,0,8,2] [] [] t165262 = true := by
  dsimp only [t165262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194171_ok]
  decide +kernel
def t165261 : CertTree := (.advance 2 4 t194170)
theorem t165261_ok : checkTreeNode 11 72 12 [1,5,9,3,0,4,7,0,8,2] [] [] t165261 = true := by
  dsimp only [t165261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194170_ok]
  decide +kernel
def t165260 : CertTree := (.branch false t194167 [(2,t194168),(8,t194169)])
theorem t165260_ok : checkTreeNode 11 72 12 [1,5,0,3,7,4,9,8,0,2] [] [] t165260 = true := by
  dsimp only [t165260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194167_ok,t194168_ok,t194169_ok]
  decide +kernel
def t165259 : CertTree := (.advance 5 7 t194166)
theorem t165259_ok : checkTreeNode 11 72 12 [1,5,0,3,7,4,8,9,0,2] [] [] t165259 = true := by
  dsimp only [t165259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194166_ok]
  decide +kernel
def t165258 : CertTree := (.branch false t194162 [(2,t194163),(5,t194164),(6,t194165)])
theorem t165258_ok : checkTreeNode 11 72 12 [1,9,0,3,4,0,0,5,6,2] [] [] t165258 = true := by
  dsimp only [t165258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194162_ok,t194163_ok,t194164_ok,t194165_ok]
  decide +kernel
def t165257 : CertTree := (.advance 2 4 t194161)
theorem t165257_ok : checkTreeNode 11 72 12 [1,0,9,3,4,0,6,5,8,2] [] [] t165257 = true := by
  dsimp only [t165257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194161_ok]
  decide +kernel
def t165256 : CertTree := (.advance 8 10 t194160)
theorem t165256_ok : checkTreeNode 11 72 12 [1,8,0,3,4,0,6,5,10,2] [] [] t165256 = true := by
  dsimp only [t165256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194160_ok]
  decide +kernel
def t165255 : CertTree := (.branch false t194157 [(2,t194158),(8,t194159)])
theorem t165255_ok : checkTreeNode 11 72 12 [1,8,0,3,4,10,6,5,0,2] [] [] t165255 = true := by
  dsimp only [t165255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194157_ok,t194158_ok,t194159_ok]
  decide +kernel
def t165254 : CertTree := (.conflictDup 3 6 8 10)
theorem t165254_ok : checkTreeNode 11 72 12 [1,8,0,3,4,6,0,5,11,2] [] [] t165254 = true := by
  decide +kernel
def t165253 : CertTree := (.branch false t194154 [(2,t194155),(8,t194156)])
theorem t165253_ok : checkTreeNode 11 72 12 [1,8,0,3,4,6,11,5,0,2] [] [] t165253 = true := by
  dsimp only [t165253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194154_ok,t194155_ok,t194156_ok]
  decide +kernel
def t165252 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t165252_ok : checkTreeNode 11 72 12 [1,8,11,3,4,6,0,5,0,2] [] [] t165252 = true := by
  decide +kernel
def t165251 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t165251_ok : checkTreeNode 11 72 12 [1,8,0,3,4,6,0,5,0,2] [11] [] t165251 = true := by
  decide +kernel
def t128722 : CertTree := (.branch false t165307 [(2,t165308),(4,t165309)])
theorem t128722_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,10,8,7,2] [] [] t128722 = true := by
  dsimp only [t128722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165307_ok,t165308_ok,t165309_ok]
  decide +kernel
def t128721 : CertTree := (.conflictDup 3 6 7 10)
theorem t128721_ok : checkTreeNode 11 72 11 [1,5,0,3,10,4,0,8,7,2] [] [] t128721 = true := by
  decide +kernel
def t128720 : CertTree := (.conflictDup 1 3 7 9)
theorem t128720_ok : checkTreeNode 11 72 11 [1,5,10,3,0,4,0,8,7,2] [] [] t128720 = true := by
  decide +kernel
def t128719 : CertTree := (.branch false t165303 [(2,t165304),(4,t165305),(6,t165306)])
theorem t128719_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,0,8,7,2] [10] [] t128719 = true := by
  dsimp only [t128719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165303_ok,t165304_ok,t165305_ok,t165306_ok]
  decide +kernel
def t128718 : CertTree := (.branch false t165300 [(2,t165301),(4,t165302)])
theorem t128718_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,8,10,7,2] [] [] t128718 = true := by
  dsimp only [t128718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165300_ok,t165301_ok,t165302_ok]
  decide +kernel
def t128717 : CertTree := (.branch false t165297 [(2,t165298),(7,t165299)])
theorem t128717_ok : checkTreeNode 11 72 11 [1,5,0,3,10,4,8,0,7,2] [] [] t128717 = true := by
  dsimp only [t128717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165297_ok,t165298_ok,t165299_ok]
  decide +kernel
def t128716 : CertTree := (.branch false t165294 [(4,t165295),(7,t165296)])
theorem t128716_ok : checkTreeNode 11 72 11 [1,5,10,3,0,4,8,0,7,2] [] [] t128716 = true := by
  dsimp only [t128716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165294_ok,t165295_ok,t165296_ok]
  decide +kernel
def t128715 : CertTree := (.branch false t165290 [(2,t165291),(4,t165292),(7,t165293)])
theorem t128715_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,8,0,7,2] [10] [] t128715 = true := by
  dsimp only [t128715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165290_ok,t165291_ok,t165292_ok,t165293_ok]
  decide +kernel
def t128714 : CertTree := (.advance 3 5 t165289)
theorem t128714_ok : checkTreeNode 11 72 11 [1,5,0,3,8,4,0,10,7,2] [] [] t128714 = true := by
  dsimp only [t128714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165289_ok]
  decide +kernel
def t128713 : CertTree := (.advance 3 5 t165288)
theorem t128713_ok : checkTreeNode 11 72 11 [1,5,0,3,8,4,10,0,7,2] [] [] t128713 = true := by
  dsimp only [t128713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165288_ok]
  decide +kernel
def t128712 : CertTree := (.conflictDup 1 3 3 6)
theorem t128712_ok : checkTreeNode 11 72 11 [1,5,10,3,8,4,0,0,7,2] [] [] t128712 = true := by
  decide +kernel
def t128711 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t128711_ok : checkTreeNode 11 72 11 [1,5,0,3,8,4,0,0,7,2] [10] [] t128711 = true := by
  decide +kernel
def t128710 : CertTree := (.conflictDup 0 4 7 9)
theorem t128710_ok : checkTreeNode 11 72 11 [1,5,8,3,0,4,0,10,7,2] [] [] t128710 = true := by
  decide +kernel
def t128709 : CertTree := (.conflictDup 0 3 5 7)
theorem t128709_ok : checkTreeNode 11 72 11 [1,5,8,3,0,4,10,0,7,2] [] [] t128709 = true := by
  decide +kernel
def t128708 : CertTree := (.conflictDup 0 3 4 6)
theorem t128708_ok : checkTreeNode 11 72 11 [1,5,8,3,10,4,0,0,7,2] [] [] t128708 = true := by
  decide +kernel
def t128707 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t128707_ok : checkTreeNode 11 72 11 [1,5,8,3,0,4,0,0,7,2] [10] [] t128707 = true := by
  decide +kernel
def t128706 : CertTree := (.branch false t165284 [(2,t165285),(4,t165286),(6,t165287)])
theorem t128706_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,0,10,7,2] [8] [] t128706 = true := by
  dsimp only [t128706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165284_ok,t165285_ok,t165286_ok,t165287_ok]
  decide +kernel
def t128705 : CertTree := (.branch false t165280 [(2,t165281),(4,t165282),(7,t165283)])
theorem t128705_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,10,0,7,2] [8] [] t128705 = true := by
  dsimp only [t128705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165280_ok,t165281_ok,t165282_ok,t165283_ok]
  decide +kernel
def t128704 : CertTree := (.branch false t165276 [(2,t165277),(6,t165278),(7,t165279)])
theorem t128704_ok : checkTreeNode 11 72 11 [1,5,0,3,10,4,0,0,7,2] [8] [] t128704 = true := by
  dsimp only [t128704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165276_ok,t165277_ok,t165278_ok,t165279_ok]
  decide +kernel
def t128703 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t128703_ok : checkTreeNode 11 72 11 [1,5,10,3,0,4,0,0,7,2] [8] [] t128703 = true := by
  decide +kernel
def t128702 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128702_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,0,0,7,2] [10,8] [] t128702 = true := by
  decide +kernel
def t128701 : CertTree := (.branch false t165273 [(2,t165274),(4,t165275)])
theorem t128701_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,9,7,8,2] [] [] t128701 = true := by
  dsimp only [t128701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165273_ok,t165274_ok,t165275_ok]
  decide +kernel
def t128700 : CertTree := (.branch false t165270 [(2,t165271),(6,t165272)])
theorem t128700_ok : checkTreeNode 11 72 11 [1,5,0,3,9,4,0,7,8,2] [] [] t128700 = true := by
  dsimp only [t128700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165270_ok,t165271_ok,t165272_ok]
  decide +kernel
def t128699 : CertTree := (.branch false t165266 [(2,t165267),(4,t165268),(6,t165269)])
theorem t128699_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,0,7,8,2] [9] [] t128699 = true := by
  dsimp only [t128699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165266_ok,t165267_ok,t165268_ok,t165269_ok]
  decide +kernel
def t128698 : CertTree := (.advance 8 10 t165265)
theorem t128698_ok : checkTreeNode 11 72 11 [1,5,0,3,10,4,8,7,9,2] [] [] t128698 = true := by
  dsimp only [t128698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165265_ok]
  decide +kernel
def t128697 : CertTree := (.conflictDup 1 4 7 10)
theorem t128697_ok : checkTreeNode 11 72 11 [1,5,10,3,0,4,8,7,9,2] [] [] t128697 = true := by
  decide +kernel
def t128696 : CertTree := (.dual 8 [(1,p 0x1e39482c418820c2),(1,p 0x529418c6)] [])
theorem t128696_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,8,7,9,2] [10] [] t128696 = true := by
  decide +kernel
def t128695 : CertTree := (.conflictDup 4 6 8 10)
theorem t128695_ok : checkTreeNode 11 72 11 [1,5,0,3,8,4,9,7,10,2] [] [] t128695 = true := by
  decide +kernel
def t128694 : CertTree := (.conflictDup 0 3 6 8)
theorem t128694_ok : checkTreeNode 11 72 11 [1,5,10,3,8,4,9,7,0,2] [] [] t128694 = true := by
  decide +kernel
def t128693 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128693_ok : checkTreeNode 11 72 11 [1,5,0,3,8,4,9,7,0,2] [10] [] t128693 = true := by
  decide +kernel
def t128692 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t128692_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,10,7,9,2] [8] [] t128692 = true := by
  decide +kernel
def t128691 : CertTree := (.advance 8 10 t165264)
theorem t128691_ok : checkTreeNode 11 72 11 [1,5,0,3,10,4,0,7,9,2] [8] [] t128691 = true := by
  dsimp only [t128691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165264_ok]
  decide +kernel
def t128690 : CertTree := (.conflictDup 1 4 7 10)
theorem t128690_ok : checkTreeNode 11 72 11 [1,5,10,3,0,4,0,7,9,2] [8] [] t128690 = true := by
  decide +kernel
def t128689 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128689_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,0,7,9,2] [10,8] [] t128689 = true := by
  decide +kernel
def t128688 : CertTree := (.advance 5 7 t165263)
theorem t128688_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,7,9,8,2] [] [] t128688 = true := by
  dsimp only [t128688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165263_ok]
  decide +kernel
def t128687 : CertTree := (.advance 5 7 t165262)
theorem t128687_ok : checkTreeNode 11 72 11 [1,5,0,3,9,4,7,0,8,2] [] [] t128687 = true := by
  dsimp only [t128687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165262_ok]
  decide +kernel
def t128686 : CertTree := (.advance 5 7 t165261)
theorem t128686_ok : checkTreeNode 11 72 11 [1,5,9,3,0,4,7,0,8,2] [] [] t128686 = true := by
  dsimp only [t128686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165261_ok]
  decide +kernel
def t128685 : CertTree := (.conflictDup 3 5 8 10)
theorem t128685_ok : checkTreeNode 11 72 11 [1,5,0,3,9,4,7,8,10,2] [] [] t128685 = true := by
  decide +kernel
def t128684 : CertTree := (.conflictDup 1 3 6 8)
theorem t128684_ok : checkTreeNode 11 72 11 [1,5,10,3,9,4,7,8,0,2] [] [] t128684 = true := by
  decide +kernel
def t128683 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128683_ok : checkTreeNode 11 72 11 [1,5,0,3,9,4,7,8,0,2] [10] [] t128683 = true := by
  decide +kernel
def t128682 : CertTree := (.advance 4 6 t165260)
theorem t128682_ok : checkTreeNode 11 72 11 [1,5,0,3,7,4,9,8,0,2] [] [] t128682 = true := by
  dsimp only [t128682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165260_ok]
  decide +kernel
def t128681 : CertTree := (.advance 4 6 t165259)
theorem t128681_ok : checkTreeNode 11 72 11 [1,5,0,3,7,4,8,9,0,2] [] [] t128681 = true := by
  dsimp only [t128681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165259_ok]
  decide +kernel
def t128680 : CertTree := (.conflictDup 4 6 6 8)
theorem t128680_ok : checkTreeNode 11 72 11 [1,0,0,3,4,10,9,5,6,2] [] [] t128680 = true := by
  decide +kernel
def t128679 : CertTree := (.conflictDup 2 4 7 10)
theorem t128679_ok : checkTreeNode 11 72 11 [1,0,10,3,4,0,9,5,6,2] [] [] t128679 = true := by
  decide +kernel
def t128678 : CertTree := (.conflictDup 0 2 7 9)
theorem t128678_ok : checkTreeNode 11 72 11 [1,10,0,3,4,0,9,5,6,2] [] [] t128678 = true := by
  decide +kernel
def t128677 : CertTree := (.dual 10004 [(78,p 0xa92628931069a2882),(310,p 0x98e62863105922082),(620,p 0x98c62863105922082),(310,p 0x88c62863105922082),(232,p 0x68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t128677_ok : checkTreeNode 11 72 11 [1,0,0,3,4,0,9,5,6,2] [10] [] t128677 = true := by
  decide +kernel
def t128676 : CertTree := (.advance 7 9 t165258)
theorem t128676_ok : checkTreeNode 11 72 11 [1,9,0,3,4,0,0,5,6,2] [] [] t128676 = true := by
  dsimp only [t128676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165258_ok]
  decide +kernel
def t128675 : CertTree := (.advance 6 8 t165257)
theorem t128675_ok : checkTreeNode 11 72 11 [1,0,9,3,4,0,6,5,8,2] [] [] t128675 = true := by
  dsimp only [t128675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165257_ok]
  decide +kernel
def t128674 : CertTree := (.advance 6 8 t165256)
theorem t128674_ok : checkTreeNode 11 72 11 [1,8,0,3,4,0,6,5,10,2] [] [] t128674 = true := by
  dsimp only [t128674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165256_ok]
  decide +kernel
def t128673 : CertTree := (.advance 6 8 t165255)
theorem t128673_ok : checkTreeNode 11 72 11 [1,8,0,3,4,10,6,5,0,2] [] [] t128673 = true := by
  dsimp only [t128673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165255_ok]
  decide +kernel
def t128672 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t128672_ok : checkTreeNode 11 72 11 [1,8,10,3,4,0,6,5,0,2] [] [] t128672 = true := by
  decide +kernel
def t128671 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t128671_ok : checkTreeNode 11 72 11 [1,8,0,3,4,0,6,5,0,2] [10] [] t128671 = true := by
  decide +kernel
def t128670 : CertTree := (.branch false t165251 [(2,t165252),(6,t165253),(8,t165254)])
theorem t128670_ok : checkTreeNode 11 72 11 [1,8,0,3,4,6,0,5,0,2] [] [] t128670 = true := by
  dsimp only [t128670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165251_ok,t165252_ok,t165253_ok,t165254_ok]
  decide +kernel
def t89225 : CertTree := (.branch false t128719 [(2,t128720),(4,t128721),(6,t128722)])
theorem t89225_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,8,7,2] [] [] t89225 = true := by
  dsimp only [t89225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128719_ok,t128720_ok,t128721_ok,t128722_ok]
  decide +kernel
def t89224 : CertTree := (.branch false t128715 [(2,t128716),(4,t128717),(7,t128718)])
theorem t89224_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,8,0,7,2] [] [] t89224 = true := by
  dsimp only [t89224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128715_ok,t128716_ok,t128717_ok,t128718_ok]
  decide +kernel
def t89223 : CertTree := (.branch false t128711 [(2,t128712),(6,t128713),(7,t128714)])
theorem t89223_ok : checkTreeNode 11 72 10 [1,5,0,3,8,4,0,0,7,2] [] [] t89223 = true := by
  dsimp only [t89223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128711_ok,t128712_ok,t128713_ok,t128714_ok]
  decide +kernel
def t89222 : CertTree := (.branch false t128707 [(4,t128708),(6,t128709),(7,t128710)])
theorem t89222_ok : checkTreeNode 11 72 10 [1,5,8,3,0,4,0,0,7,2] [] [] t89222 = true := by
  dsimp only [t89222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128707_ok,t128708_ok,t128709_ok,t128710_ok]
  decide +kernel
def t89221 : CertTree := (.branch false t128702 [(2,t128703),(4,t128704),(6,t128705),(7,t128706)])
theorem t89221_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,0,7,2] [8] [] t89221 = true := by
  dsimp only [t89221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128702_ok,t128703_ok,t128704_ok,t128705_ok,t128706_ok]
  decide +kernel
def t89220 : CertTree := (.advance 8 10 t128701)
theorem t89220_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,9,7,8,2] [] [] t89220 = true := by
  dsimp only [t89220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128701_ok]
  decide +kernel
def t89219 : CertTree := (.advance 8 10 t128700)
theorem t89219_ok : checkTreeNode 11 72 10 [1,5,0,3,9,4,0,7,8,2] [] [] t89219 = true := by
  dsimp only [t89219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128700_ok]
  decide +kernel
def t89218 : CertTree := (.conflictDup 1 4 7 10)
theorem t89218_ok : checkTreeNode 11 72 10 [1,5,9,3,0,4,0,7,8,2] [] [] t89218 = true := by
  decide +kernel
def t89217 : CertTree := (.advance 8 10 t128699)
theorem t89217_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,7,8,2] [9] [] t89217 = true := by
  dsimp only [t89217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128699_ok]
  decide +kernel
def t89216 : CertTree := (.branch false t128696 [(2,t128697),(4,t128698)])
theorem t89216_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,8,7,9,2] [] [] t89216 = true := by
  dsimp only [t89216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128696_ok,t128697_ok,t128698_ok]
  decide +kernel
def t89215 : CertTree := (.conflictDup 3 5 5 7)
theorem t89215_ok : checkTreeNode 11 72 10 [1,5,0,3,9,4,8,7,0,2] [] [] t89215 = true := by
  decide +kernel
def t89214 : CertTree := (.conflictDup 0 3 6 8)
theorem t89214_ok : checkTreeNode 11 72 10 [1,5,9,3,0,4,8,7,0,2] [] [] t89214 = true := by
  decide +kernel
def t89213 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29262239482c418820c2)] [])
theorem t89213_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,8,7,0,2] [9] [] t89213 = true := by
  decide +kernel
def t89212 : CertTree := (.conflictDup 3 5 8 10)
theorem t89212_ok : checkTreeNode 11 72 10 [1,5,0,3,8,4,0,7,9,2] [] [] t89212 = true := by
  decide +kernel
def t89211 : CertTree := (.branch false t128693 [(2,t128694),(8,t128695)])
theorem t89211_ok : checkTreeNode 11 72 10 [1,5,0,3,8,4,9,7,0,2] [] [] t89211 = true := by
  dsimp only [t89211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128693_ok,t128694_ok,t128695_ok]
  decide +kernel
def t89210 : CertTree := (.conflictDup 2 4 4 6)
theorem t89210_ok : checkTreeNode 11 72 10 [1,5,9,3,8,4,0,7,0,2] [] [] t89210 = true := by
  decide +kernel
def t89209 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(1667,p 0x5252)] [])
theorem t89209_ok : checkTreeNode 11 72 10 [1,5,0,3,8,4,0,7,0,2] [9] [] t89209 = true := by
  decide +kernel
def t89208 : CertTree := (.conflictDup 2 4 8 10)
theorem t89208_ok : checkTreeNode 11 72 10 [1,5,8,3,0,4,0,7,9,2] [] [] t89208 = true := by
  decide +kernel
def t89207 : CertTree := (.conflictDup 1 4 6 8)
theorem t89207_ok : checkTreeNode 11 72 10 [1,5,8,3,0,4,9,7,0,2] [] [] t89207 = true := by
  decide +kernel
def t89206 : CertTree := (.conflictDup 1 3 4 6)
theorem t89206_ok : checkTreeNode 11 72 10 [1,5,8,3,9,4,0,7,0,2] [] [] t89206 = true := by
  decide +kernel
def t89205 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t89205_ok : checkTreeNode 11 72 10 [1,5,8,3,0,4,0,7,0,2] [9] [] t89205 = true := by
  decide +kernel
def t89204 : CertTree := (.branch false t128689 [(2,t128690),(4,t128691),(6,t128692)])
theorem t89204_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,7,9,2] [8] [] t89204 = true := by
  dsimp only [t89204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128689_ok,t128690_ok,t128691_ok,t128692_ok]
  decide +kernel
def t89203 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e25261e39482c518820c2),(666,p 0x2a525029271e39482c418820c2),(1334,p 0x4a52)] [])
theorem t89203_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,9,7,0,2] [8] [] t89203 = true := by
  decide +kernel
def t89202 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t89202_ok : checkTreeNode 11 72 10 [1,5,0,3,9,4,0,7,0,2] [8] [] t89202 = true := by
  decide +kernel
def t89201 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t89201_ok : checkTreeNode 11 72 10 [1,5,9,3,0,4,0,7,0,2] [8] [] t89201 = true := by
  decide +kernel
def t89200 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t89200_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,7,0,2] [9,8] [] t89200 = true := by
  decide +kernel
def t89199 : CertTree := (.advance 8 10 t128688)
theorem t89199_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,7,9,8,2] [] [] t89199 = true := by
  dsimp only [t89199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128688_ok]
  decide +kernel
def t89198 : CertTree := (.advance 8 10 t128687)
theorem t89198_ok : checkTreeNode 11 72 10 [1,5,0,3,9,4,7,0,8,2] [] [] t89198 = true := by
  dsimp only [t89198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128687_ok]
  decide +kernel
def t89197 : CertTree := (.advance 8 10 t128686)
theorem t89197_ok : checkTreeNode 11 72 10 [1,5,9,3,0,4,7,0,8,2] [] [] t89197 = true := by
  dsimp only [t89197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128686_ok]
  decide +kernel
def t89196 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t89196_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,7,0,8,2] [9] [] t89196 = true := by
  decide +kernel
def t89195 : CertTree := (.conflictDup 5 7 8 10)
theorem t89195_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,7,8,9,2] [] [] t89195 = true := by
  decide +kernel
def t89194 : CertTree := (.branch false t128683 [(2,t128684),(8,t128685)])
theorem t89194_ok : checkTreeNode 11 72 10 [1,5,0,3,9,4,7,8,0,2] [] [] t89194 = true := by
  dsimp only [t89194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128683_ok,t128684_ok,t128685_ok]
  decide +kernel
def t89193 : CertTree := (.conflictDup 0 3 6 8)
theorem t89193_ok : checkTreeNode 11 72 10 [1,5,9,3,0,4,7,8,0,2] [] [] t89193 = true := by
  decide +kernel
def t89192 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t89192_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,7,8,0,2] [9] [] t89192 = true := by
  decide +kernel
def t89191 : CertTree := (.conflictDup 4 6 8 10)
theorem t89191_ok : checkTreeNode 11 72 10 [1,5,0,3,7,4,0,8,9,2] [] [] t89191 = true := by
  decide +kernel
def t89190 : CertTree := (.advance 3 5 t128682)
theorem t89190_ok : checkTreeNode 11 72 10 [1,5,0,3,7,4,9,8,0,2] [] [] t89190 = true := by
  dsimp only [t89190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128682_ok]
  decide +kernel
def t89189 : CertTree := (.conflictDup 1 3 3 6)
theorem t89189_ok : checkTreeNode 11 72 10 [1,5,9,3,7,4,0,8,0,2] [] [] t89189 = true := by
  decide +kernel
def t89188 : CertTree := (.dual 9998 [(833,p 0x54a4a0a90730839439c834618830c2),(2500,p 0xa4a439ce)] [])
theorem t89188_ok : checkTreeNode 11 72 10 [1,5,0,3,7,4,0,8,0,2] [9] [] t89188 = true := by
  decide +kernel
def t89187 : CertTree := (.conflictDup 4 6 8 10)
theorem t89187_ok : checkTreeNode 11 72 10 [1,5,0,3,7,4,8,0,9,2] [] [] t89187 = true := by
  decide +kernel
def t89186 : CertTree := (.advance 3 5 t128681)
theorem t89186_ok : checkTreeNode 11 72 10 [1,5,0,3,7,4,8,9,0,2] [] [] t89186 = true := by
  dsimp only [t89186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128681_ok]
  decide +kernel
def t89185 : CertTree := (.conflictDup 2 4 5 7)
theorem t89185_ok : checkTreeNode 11 72 10 [1,5,9,3,7,4,8,0,0,2] [] [] t89185 = true := by
  decide +kernel
def t89184 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t89184_ok : checkTreeNode 11 72 10 [1,5,0,3,7,4,8,0,0,2] [9] [] t89184 = true := by
  decide +kernel
def t89183 : CertTree := (.branch false t128677 [(1,t128678),(2,t128679),(5,t128680)])
theorem t89183_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,9,5,6,2] [] [] t89183 = true := by
  dsimp only [t89183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128677_ok,t128678_ok,t128679_ok,t128680_ok]
  decide +kernel
def t89182 : CertTree := (.conflictDup 4 6 7 10)
theorem t89182_ok : checkTreeNode 11 72 10 [1,0,0,3,4,9,0,5,6,2] [] [] t89182 = true := by
  decide +kernel
def t89181 : CertTree := (.dual 2 [(1,p 0x44d18c50a1082)] [])
theorem t89181_ok : checkTreeNode 11 72 10 [1,0,9,3,4,0,0,5,6,2] [] [] t89181 = true := by
  decide +kernel
def t89180 : CertTree := (.advance 0 2 t128676)
theorem t89180_ok : checkTreeNode 11 72 10 [1,9,0,3,4,0,0,5,6,2] [] [] t89180 = true := by
  dsimp only [t89180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128676_ok]
  decide +kernel
def t89179 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t89179_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,0,5,6,2] [9] [] t89179 = true := by
  decide +kernel
def t89178 : CertTree := (.conflictDup 5 7 7 10)
theorem t89178_ok : checkTreeNode 11 72 10 [1,0,0,3,4,9,6,5,8,2] [] [] t89178 = true := by
  decide +kernel
def t89177 : CertTree := (.advance 8 10 t128675)
theorem t89177_ok : checkTreeNode 11 72 10 [1,0,9,3,4,0,6,5,8,2] [] [] t89177 = true := by
  dsimp only [t89177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128675_ok]
  decide +kernel
def t89176 : CertTree := (.conflictDup 0 2 8 10)
theorem t89176_ok : checkTreeNode 11 72 10 [1,9,0,3,4,0,6,5,8,2] [] [] t89176 = true := by
  decide +kernel
def t89175 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t89175_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,6,5,8,2] [9] [] t89175 = true := by
  decide +kernel
def t89174 : CertTree := (.branch false t128671 [(2,t128672),(5,t128673),(8,t128674)])
theorem t89174_ok : checkTreeNode 11 72 10 [1,8,0,3,4,0,6,5,0,2] [] [] t89174 = true := by
  dsimp only [t89174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128671_ok,t128672_ok,t128673_ok,t128674_ok]
  decide +kernel
def t89173 : CertTree := (.advance 4 6 t128670)
theorem t89173_ok : checkTreeNode 11 72 10 [1,8,0,3,4,6,0,5,0,2] [] [] t89173 = true := by
  dsimp only [t89173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128670_ok]
  decide +kernel
def t53610 : CertTree := (.advance 8 10 t89225)
theorem t53610_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,8,7,2] [] [] t53610 = true := by
  dsimp only [t53610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89225_ok]
  decide +kernel
def t53609 : CertTree := (.advance 8 10 t89224)
theorem t53609_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,8,0,7,2] [] [] t53609 = true := by
  dsimp only [t53609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89224_ok]
  decide +kernel
def t53608 : CertTree := (.advance 8 10 t89223)
theorem t53608_ok : checkTreeNode 11 72 9 [1,5,0,3,8,4,0,0,7,2] [] [] t53608 = true := by
  dsimp only [t53608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89223_ok]
  decide +kernel
def t53607 : CertTree := (.advance 8 10 t89222)
theorem t53607_ok : checkTreeNode 11 72 9 [1,5,8,3,0,4,0,0,7,2] [] [] t53607 = true := by
  dsimp only [t53607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89222_ok]
  decide +kernel
def t53606 : CertTree := (.advance 8 10 t89221)
theorem t53606_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,0,7,2] [8] [] t53606 = true := by
  dsimp only [t53606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89221_ok]
  decide +kernel
def t53605 : CertTree := (.branch false t89217 [(2,t89218),(4,t89219),(6,t89220)])
theorem t53605_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,7,8,2] [] [] t53605 = true := by
  dsimp only [t53605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89217_ok,t89218_ok,t89219_ok,t89220_ok]
  decide +kernel
def t53604 : CertTree := (.branch false t89213 [(2,t89214),(4,t89215),(8,t89216)])
theorem t53604_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,8,7,0,2] [] [] t53604 = true := by
  dsimp only [t53604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89213_ok,t89214_ok,t89215_ok,t89216_ok]
  decide +kernel
def t53603 : CertTree := (.branch false t89209 [(2,t89210),(6,t89211),(8,t89212)])
theorem t53603_ok : checkTreeNode 11 72 9 [1,5,0,3,8,4,0,7,0,2] [] [] t53603 = true := by
  dsimp only [t53603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89209_ok,t89210_ok,t89211_ok,t89212_ok]
  decide +kernel
def t53602 : CertTree := (.branch false t89205 [(4,t89206),(6,t89207),(8,t89208)])
theorem t53602_ok : checkTreeNode 11 72 9 [1,5,8,3,0,4,0,7,0,2] [] [] t53602 = true := by
  dsimp only [t53602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89205_ok,t89206_ok,t89207_ok,t89208_ok]
  decide +kernel
def t53601 : CertTree := (.branch false t89200 [(2,t89201),(4,t89202),(6,t89203),(8,t89204)])
theorem t53601_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,7,0,2] [8] [] t53601 = true := by
  dsimp only [t53601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89200_ok,t89201_ok,t89202_ok,t89203_ok,t89204_ok]
  decide +kernel
def t53600 : CertTree := (.branch false t89196 [(2,t89197),(4,t89198),(7,t89199)])
theorem t53600_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,7,0,8,2] [] [] t53600 = true := by
  dsimp only [t53600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89196_ok,t89197_ok,t89198_ok,t89199_ok]
  decide +kernel
def t53599 : CertTree := (.branch false t89192 [(2,t89193),(4,t89194),(8,t89195)])
theorem t53599_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,7,8,0,2] [] [] t53599 = true := by
  dsimp only [t53599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89192_ok,t89193_ok,t89194_ok,t89195_ok]
  decide +kernel
def t53598 : CertTree := (.conflictDup 3 5 5 7)
theorem t53598_ok : checkTreeNode 11 72 9 [1,5,0,3,8,4,7,0,0,2] [] [] t53598 = true := by
  decide +kernel
def t53597 : CertTree := (.conflictDup 2 4 5 7)
theorem t53597_ok : checkTreeNode 11 72 9 [1,5,8,3,0,4,7,0,0,2] [] [] t53597 = true := by
  decide +kernel
def t53596 : CertTree := (.dual 7 [(1,p 0xaaa520e21061e39482c418820c2)] [])
theorem t53596_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,7,0,0,2] [8] [] t53596 = true := by
  decide +kernel
def t53595 : CertTree := (.conflictDup 3 5 8 10)
theorem t53595_ok : checkTreeNode 11 72 9 [1,5,0,3,7,4,0,0,8,2] [] [] t53595 = true := by
  decide +kernel
def t53594 : CertTree := (.branch false t89188 [(2,t89189),(6,t89190),(8,t89191)])
theorem t53594_ok : checkTreeNode 11 72 9 [1,5,0,3,7,4,0,8,0,2] [] [] t53594 = true := by
  dsimp only [t53594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89188_ok,t89189_ok,t89190_ok,t89191_ok]
  decide +kernel
def t53593 : CertTree := (.branch false t89184 [(2,t89185),(7,t89186),(8,t89187)])
theorem t53593_ok : checkTreeNode 11 72 9 [1,5,0,3,7,4,8,0,0,2] [] [] t53593 = true := by
  dsimp only [t53593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89184_ok,t89185_ok,t89186_ok,t89187_ok]
  decide +kernel
def t53592 : CertTree := (.conflictDup 2 4 4 6)
theorem t53592_ok : checkTreeNode 11 72 9 [1,5,8,3,7,4,0,0,0,2] [] [] t53592 = true := by
  decide +kernel
def t53591 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t53591_ok : checkTreeNode 11 72 9 [1,5,0,3,7,4,0,0,0,2] [8] [] t53591 = true := by
  decide +kernel
def t53590 : CertTree := (.conflictDup 2 4 8 10)
theorem t53590_ok : checkTreeNode 11 72 9 [1,5,7,3,0,4,0,0,8,2] [] [] t53590 = true := by
  decide +kernel
def t53589 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t53589_ok : checkTreeNode 11 72 9 [1,5,7,3,0,4,0,8,0,2] [] [] t53589 = true := by
  decide +kernel
def t53588 : CertTree := (.conflictDup 1 3 5 7)
theorem t53588_ok : checkTreeNode 11 72 9 [1,5,7,3,0,4,8,0,0,2] [] [] t53588 = true := by
  decide +kernel
def t53587 : CertTree := (.conflictDup 1 3 4 6)
theorem t53587_ok : checkTreeNode 11 72 9 [1,5,7,3,8,4,0,0,0,2] [] [] t53587 = true := by
  decide +kernel
def t53586 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t53586_ok : checkTreeNode 11 72 9 [1,5,7,3,0,4,0,0,0,2] [8] [] t53586 = true := by
  decide +kernel
def t53585 : CertTree := (.branch false t89179 [(1,t89180),(2,t89181),(5,t89182),(6,t89183)])
theorem t53585_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,0,5,6,2] [] [] t53585 = true := by
  dsimp only [t53585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89179_ok,t89180_ok,t89181_ok,t89182_ok,t89183_ok]
  decide +kernel
def t53584 : CertTree := (.branch false t89175 [(1,t89176),(2,t89177),(5,t89178)])
theorem t53584_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,6,5,8,2] [] [] t53584 = true := by
  dsimp only [t53584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89175_ok,t89176_ok,t89177_ok,t89178_ok]
  decide +kernel
def t53583 : CertTree := (.dual 10002 [(1333,p 0xa94940a49c5922082),(334,p 0xa94940a49c38e1082)] [])
theorem t53583_ok : checkTreeNode 11 72 9 [1,0,0,3,4,8,6,5,0,2] [] [] t53583 = true := by
  decide +kernel
def t53582 : CertTree := (.conflictDup 2 4 6 8)
theorem t53582_ok : checkTreeNode 11 72 9 [1,0,8,3,4,0,6,5,0,2] [] [] t53582 = true := by
  decide +kernel
def t53581 : CertTree := (.advance 0 2 t89174)
theorem t53581_ok : checkTreeNode 11 72 9 [1,8,0,3,4,0,6,5,0,2] [] [] t53581 = true := by
  dsimp only [t53581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89174_ok]
  decide +kernel
def t53580 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t53580_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,6,5,0,2] [8] [] t53580 = true := by
  decide +kernel
def t53579 : CertTree := (.conflictDup 4 6 8 10)
theorem t53579_ok : checkTreeNode 11 72 9 [1,0,0,3,4,6,0,5,8,2] [] [] t53579 = true := by
  decide +kernel
def t53578 : CertTree := (.conflictDup 3 6 6 8)
theorem t53578_ok : checkTreeNode 11 72 9 [1,0,0,3,4,6,8,5,0,2] [] [] t53578 = true := by
  decide +kernel
def t53577 : CertTree := (.dual 10 [(1,p 0x2a525054839841ca1ce4162882),(1,p 0x2a52501ce70a1082)] [])
theorem t53577_ok : checkTreeNode 11 72 9 [1,0,8,3,4,6,0,5,0,2] [] [] t53577 = true := by
  decide +kernel
def t53576 : CertTree := (.advance 0 2 t89173)
theorem t53576_ok : checkTreeNode 11 72 9 [1,8,0,3,4,6,0,5,0,2] [] [] t53576 = true := by
  dsimp only [t53576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89173_ok]
  decide +kernel
def t53575 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t53575_ok : checkTreeNode 11 72 9 [1,0,0,3,4,6,0,5,0,2] [8] [] t53575 = true := by
  decide +kernel
def t53574 : CertTree := (.conflictDup 2 5 7 9)
theorem t53574_ok : checkTreeNode 11 72 9 [1,0,6,3,4,0,0,5,8,2] [] [] t53574 = true := by
  decide +kernel
def t53573 : CertTree := (.conflictDup 2 5 6 8)
theorem t53573_ok : checkTreeNode 11 72 9 [1,0,6,3,4,0,8,5,0,2] [] [] t53573 = true := by
  decide +kernel
def t53572 : CertTree := (.dual 10 [(1,p 0x2a525054839841ca1ce4162882),(1,p 0x2a52501ce70a1082)] [])
theorem t53572_ok : checkTreeNode 11 72 9 [1,0,6,3,4,8,0,5,0,2] [] [] t53572 = true := by
  decide +kernel
def t53571 : CertTree := (.conflictDup 0 2 2 4)
theorem t53571_ok : checkTreeNode 11 72 9 [1,8,6,3,4,0,0,5,0,2] [] [] t53571 = true := by
  decide +kernel
def t53570 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t53570_ok : checkTreeNode 11 72 9 [1,0,6,3,4,0,0,5,0,2] [8] [] t53570 = true := by
  decide +kernel
def t27455 : CertTree := (.branch false t53606 [(2,t53607),(4,t53608),(6,t53609),(7,t53610)])
theorem t27455_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,0,7,2] [] [] t27455 = true := by
  dsimp only [t27455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53606_ok,t53607_ok,t53608_ok,t53609_ok,t53610_ok]
  decide +kernel
def t27454 : CertTree := (.branch false t53601 [(2,t53602),(4,t53603),(6,t53604),(8,t53605)])
theorem t27454_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,7,0,2] [] [] t27454 = true := by
  dsimp only [t27454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53601_ok,t53602_ok,t53603_ok,t53604_ok,t53605_ok]
  decide +kernel
def t27453 : CertTree := (.branch false t53596 [(2,t53597),(4,t53598),(7,t53599),(8,t53600)])
theorem t27453_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,7,0,0,2] [] [] t27453 = true := by
  dsimp only [t27453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53596_ok,t53597_ok,t53598_ok,t53599_ok,t53600_ok]
  decide +kernel
def t27452 : CertTree := (.branch false t53591 [(2,t53592),(6,t53593),(7,t53594),(8,t53595)])
theorem t27452_ok : checkTreeNode 11 72 8 [1,5,0,3,7,4,0,0,0,2] [] [] t27452 = true := by
  dsimp only [t27452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53591_ok,t53592_ok,t53593_ok,t53594_ok,t53595_ok]
  decide +kernel
def t27451 : CertTree := (.branch false t53586 [(4,t53587),(6,t53588),(7,t53589),(8,t53590)])
theorem t27451_ok : checkTreeNode 11 72 8 [1,5,7,3,0,4,0,0,0,2] [] [] t27451 = true := by
  dsimp only [t27451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53586_ok,t53587_ok,t53588_ok,t53589_ok,t53590_ok]
  decide +kernel
def t27450 : CertTree := (.dual 10002 [(1667,p 0x1555120e61e314824418820c2),(1666,p 0x1544739c294a)] [])
theorem t27450_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,0,0,2] [7] [] t27450 = true := by
  decide +kernel
def t27449 : CertTree := (.advance 8 10 t53585)
theorem t27449_ok : checkTreeNode 11 72 8 [1,0,0,3,4,0,0,5,6,2] [] [] t27449 = true := by
  dsimp only [t27449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53585_ok]
  decide +kernel
def t27448 : CertTree := (.branch false t53580 [(1,t53581),(2,t53582),(5,t53583),(8,t53584)])
theorem t27448_ok : checkTreeNode 11 72 8 [1,0,0,3,4,0,6,5,0,2] [] [] t27448 = true := by
  dsimp only [t27448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53580_ok,t53581_ok,t53582_ok,t53583_ok,t53584_ok]
  decide +kernel
def t27447 : CertTree := (.branch false t53575 [(1,t53576),(2,t53577),(6,t53578),(8,t53579)])
theorem t27447_ok : checkTreeNode 11 72 8 [1,0,0,3,4,6,0,5,0,2] [] [] t27447 = true := by
  dsimp only [t27447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53575_ok,t53576_ok,t53577_ok,t53578_ok,t53579_ok]
  decide +kernel
def t27446 : CertTree := (.branch false t53570 [(1,t53571),(5,t53572),(6,t53573),(8,t53574)])
theorem t27446_ok : checkTreeNode 11 72 8 [1,0,6,3,4,0,0,5,0,2] [] [] t27446 = true := by
  dsimp only [t27446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53570_ok,t53571_ok,t53572_ok,t53573_ok,t53574_ok]
  decide +kernel
def t11324 : CertTree := (.branch false t27450 [(2,t27451),(4,t27452),(6,t27453),(7,t27454),(8,t27455)])
theorem t11324_ok : checkTreeNode 11 72 7 [1,5,0,3,0,4,0,0,0,2] [] [] t11324 = true := by
  dsimp only [t11324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27450_ok,t27451_ok,t27452_ok,t27453_ok,t27454_ok,t27455_ok]
  decide +kernel
def t11323 : CertTree := (.advance 3 5 t27449)
theorem t11323_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,0,5,6,2] [] [] t11323 = true := by
  dsimp only [t11323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27449_ok]
  decide +kernel
def t11322 : CertTree := (.advance 3 5 t27448)
theorem t11322_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,6,5,0,2] [] [] t11322 = true := by
  dsimp only [t11322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27448_ok]
  decide +kernel
def t11321 : CertTree := (.advance 3 5 t27447)
theorem t11321_ok : checkTreeNode 11 72 7 [1,0,0,3,4,6,0,5,0,2] [] [] t11321 = true := by
  dsimp only [t11321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27447_ok]
  decide +kernel
def t11320 : CertTree := (.advance 3 5 t27446)
theorem t11320_ok : checkTreeNode 11 72 7 [1,0,6,3,4,0,0,5,0,2] [] [] t11320 = true := by
  dsimp only [t11320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27446_ok]
  decide +kernel
def t11319 : CertTree := (.conflictDup 0 2 3 5)
theorem t11319_ok : checkTreeNode 11 72 7 [1,6,0,3,4,0,0,5,0,2] [] [] t11319 = true := by
  decide +kernel
def t11318 : CertTree := (.dual 8 [(1,p 0x1529282a88e62863105922082),(1,p 0x14948f34631438a1082)] [])
theorem t11318_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,0,5,0,2] [6] [] t11318 = true := by
  decide +kernel
def t3597 : CertTree := (.advance 0 2 t11324)
theorem t3597_ok : checkTreeNode 11 72 6 [1,5,0,3,0,4,0,0,0,2] [] [] t3597 = true := by
  dsimp only [t3597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11324_ok]
  decide +kernel
def t3596 : CertTree := (.dual 10000 [(909,p 0x2aaaa41cc3c72905922082),(909,p 0x2aaa239cc34629048e1882),(455,p 0x29290a1082)] [])
theorem t3596_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,0,0,2] [5] [] t3596 = true := by
  decide +kernel
def t3595 : CertTree := (.conflictDup 3 5 8 10)
theorem t3595_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,0,5,2] [] [] t3595 = true := by
  decide +kernel
def t3594 : CertTree := (.branch false t11318 [(1,t11319),(2,t11320),(5,t11321),(6,t11322),(8,t11323)])
theorem t3594_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,5,0,2] [] [] t3594 = true := by
  dsimp only [t3594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11318_ok,t11319_ok,t11320_ok,t11321_ok,t11322_ok,t11323_ok]
  decide +kernel
end Pure11L72
