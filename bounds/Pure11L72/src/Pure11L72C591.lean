import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229672 : CertTree := (.conflictDup 2 5 7 9)
theorem t229672_ok : checkTreeNode 11 72 17 [3,4,16,1,8,5,6,15,10,2] [] [] t229672 = true := by
  decide +kernel
def t229671 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229671_ok : checkTreeNode 11 72 17 [3,4,0,1,8,5,6,15,10,2] [16] [] t229671 = true := by
  decide +kernel
def t228191 : CertTree := (.branch false t229671 [(2,t229672)])
theorem t228191_ok : checkTreeNode 11 72 16 [3,4,0,1,8,5,6,15,10,2] [] [] t228191 = true := by
  dsimp only [t228191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229671_ok,t229672_ok]
  decide +kernel
def t228190 : CertTree := (.conflictDup 1 3 4 7)
theorem t228190_ok : checkTreeNode 11 72 16 [3,4,15,1,8,5,6,0,10,2] [] [] t228190 = true := by
  decide +kernel
def t228189 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c518828c2)] [])
theorem t228189_ok : checkTreeNode 11 72 16 [3,4,0,1,8,5,6,0,10,2] [15] [] t228189 = true := by
  decide +kernel
def t228188 : CertTree := (.conflictDup 2 5 7 10)
theorem t228188_ok : checkTreeNode 11 72 16 [3,4,15,1,5,8,12,10,9,2] [] [] t228188 = true := by
  decide +kernel
def t228187 : CertTree := (.dual 7 [(1,p 0x2c518818c2)] [])
theorem t228187_ok : checkTreeNode 11 72 16 [3,4,0,1,5,8,12,10,9,2] [15] [] t228187 = true := by
  decide +kernel
def t225200 : CertTree := (.branch false t228189 [(2,t228190),(7,t228191)])
theorem t225200_ok : checkTreeNode 11 72 15 [3,4,0,1,8,5,6,0,10,2] [] [] t225200 = true := by
  dsimp only [t225200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228189_ok,t228190_ok,t228191_ok]
  decide +kernel
def t225199 : CertTree := (.branch false t228187 [(2,t228188)])
theorem t225199_ok : checkTreeNode 11 72 15 [3,4,0,1,5,8,12,10,9,2] [] [] t225199 = true := by
  dsimp only [t225199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228187_ok,t228188_ok]
  decide +kernel
def t218874 : CertTree := (.conflictDup 0 3 7 10)
theorem t218874_ok : checkTreeNode 11 72 14 [3,4,13,1,10,5,9,12,6,2] [] [] t218874 = true := by
  decide +kernel
def t218873 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t218873_ok : checkTreeNode 11 72 14 [3,4,0,1,10,5,9,12,6,2] [13] [] t218873 = true := by
  decide +kernel
def t218872 : CertTree := (.conflictDup 0 3 7 10)
theorem t218872_ok : checkTreeNode 11 72 14 [3,4,13,1,9,5,11,12,6,2] [] [] t218872 = true := by
  decide +kernel
def t218871 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t218871_ok : checkTreeNode 11 72 14 [3,4,0,1,9,5,11,12,6,2] [13] [] t218871 = true := by
  decide +kernel
def t218870 : CertTree := (.advance 3 6 t225200)
theorem t218870_ok : checkTreeNode 11 72 14 [3,4,0,1,8,5,6,0,10,2] [] [] t218870 = true := by
  dsimp only [t218870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225200_ok]
  decide +kernel
def t218869 : CertTree := (.conflictDup 2 5 7 10)
theorem t218869_ok : checkTreeNode 11 72 14 [3,4,13,1,5,10,12,8,9,2] [] [] t218869 = true := by
  decide +kernel
def t218868 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218868_ok : checkTreeNode 11 72 14 [3,4,0,1,5,10,12,8,9,2] [13] [] t218868 = true := by
  decide +kernel
def t218867 : CertTree := (.advance 3 6 t225199)
theorem t218867_ok : checkTreeNode 11 72 14 [3,4,0,1,5,8,12,10,9,2] [] [] t218867 = true := by
  dsimp only [t218867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225199_ok]
  decide +kernel
def t205070 : CertTree := (.branch false t218873 [(2,t218874)])
theorem t205070_ok : checkTreeNode 11 72 13 [3,4,0,1,10,5,9,12,6,2] [] [] t205070 = true := by
  dsimp only [t205070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218873_ok,t218874_ok]
  decide +kernel
def t205069 : CertTree := (.conflictDup 1 3 3 6)
theorem t205069_ok : checkTreeNode 11 72 13 [3,4,12,1,10,5,9,0,6,2] [] [] t205069 = true := by
  decide +kernel
def t205068 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205068_ok : checkTreeNode 11 72 13 [3,4,0,1,10,5,9,0,6,2] [12] [] t205068 = true := by
  decide +kernel
def t205067 : CertTree := (.conflictDup 5 7 7 9)
theorem t205067_ok : checkTreeNode 11 72 13 [3,4,0,1,9,5,12,11,6,2] [] [] t205067 = true := by
  decide +kernel
def t205066 : CertTree := (.conflictDup 0 3 7 10)
theorem t205066_ok : checkTreeNode 11 72 13 [3,4,12,1,9,5,0,11,6,2] [] [] t205066 = true := by
  decide +kernel
def t205065 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t205065_ok : checkTreeNode 11 72 13 [3,4,0,1,9,5,0,11,6,2] [12] [] t205065 = true := by
  decide +kernel
def t205064 : CertTree := (.branch false t218871 [(2,t218872)])
theorem t205064_ok : checkTreeNode 11 72 13 [3,4,0,1,9,5,11,12,6,2] [] [] t205064 = true := by
  dsimp only [t205064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218871_ok,t218872_ok]
  decide +kernel
def t205063 : CertTree := (.conflictDup 1 3 5 7)
theorem t205063_ok : checkTreeNode 11 72 13 [3,4,12,1,9,5,11,0,6,2] [] [] t205063 = true := by
  decide +kernel
def t205062 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205062_ok : checkTreeNode 11 72 13 [3,4,0,1,9,5,11,0,6,2] [12] [] t205062 = true := by
  decide +kernel
def t205061 : CertTree := (.conflictDup 4 6 7 9)
theorem t205061_ok : checkTreeNode 11 72 13 [3,4,0,1,12,5,6,9,8,2] [] [] t205061 = true := by
  decide +kernel
def t205060 : CertTree := (.conflictDup 0 3 7 10)
theorem t205060_ok : checkTreeNode 11 72 13 [3,4,12,1,0,5,6,9,8,2] [] [] t205060 = true := by
  decide +kernel
def t205059 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t205059_ok : checkTreeNode 11 72 13 [3,4,0,1,0,5,6,9,8,2] [12] [] t205059 = true := by
  decide +kernel
def t205058 : CertTree := (.advance 4 6 t218870)
theorem t205058_ok : checkTreeNode 11 72 13 [3,4,0,1,8,5,6,0,10,2] [] [] t205058 = true := by
  dsimp only [t205058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218870_ok]
  decide +kernel
def t205057 : CertTree := (.conflictDup 4 6 7 9)
theorem t205057_ok : checkTreeNode 11 72 13 [3,4,0,1,5,12,11,9,8,2] [] [] t205057 = true := by
  decide +kernel
def t205056 : CertTree := (.conflictDup 0 3 7 10)
theorem t205056_ok : checkTreeNode 11 72 13 [3,4,12,1,5,0,11,9,8,2] [] [] t205056 = true := by
  decide +kernel
def t205055 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205055_ok : checkTreeNode 11 72 13 [3,4,0,1,5,0,11,9,8,2] [12] [] t205055 = true := by
  decide +kernel
def t205054 : CertTree := (.conflictDup 5 7 7 10)
theorem t205054_ok : checkTreeNode 11 72 13 [3,4,0,1,5,12,9,11,8,2] [] [] t205054 = true := by
  decide +kernel
def t205053 : CertTree := (.conflictDup 0 3 7 9)
theorem t205053_ok : checkTreeNode 11 72 13 [3,4,12,1,5,0,9,11,8,2] [] [] t205053 = true := by
  decide +kernel
def t205052 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205052_ok : checkTreeNode 11 72 13 [3,4,0,1,5,0,9,11,8,2] [12] [] t205052 = true := by
  decide +kernel
def t205051 : CertTree := (.conflictDup 5 7 7 9)
theorem t205051_ok : checkTreeNode 11 72 13 [3,4,0,1,5,11,9,12,8,2] [] [] t205051 = true := by
  decide +kernel
def t205050 : CertTree := (.conflictDup 0 4 5 7)
theorem t205050_ok : checkTreeNode 11 72 13 [3,4,12,1,5,11,9,0,8,2] [] [] t205050 = true := by
  decide +kernel
def t205049 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205049_ok : checkTreeNode 11 72 13 [3,4,0,1,5,11,9,0,8,2] [12] [] t205049 = true := by
  decide +kernel
def t205048 : CertTree := (.conflictDup 5 7 7 10)
theorem t205048_ok : checkTreeNode 11 72 13 [3,4,0,1,5,9,12,11,8,2] [] [] t205048 = true := by
  decide +kernel
def t205047 : CertTree := (.conflictDup 0 3 7 9)
theorem t205047_ok : checkTreeNode 11 72 13 [3,4,12,1,5,9,0,11,8,2] [] [] t205047 = true := by
  decide +kernel
def t205046 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t205046_ok : checkTreeNode 11 72 13 [3,4,0,1,5,9,0,11,8,2] [12] [] t205046 = true := by
  decide +kernel
def t205045 : CertTree := (.conflictDup 5 7 7 9)
theorem t205045_ok : checkTreeNode 11 72 13 [3,4,0,1,5,9,11,12,8,2] [] [] t205045 = true := by
  decide +kernel
def t205044 : CertTree := (.conflictDup 0 4 5 7)
theorem t205044_ok : checkTreeNode 11 72 13 [3,4,12,1,5,9,11,0,8,2] [] [] t205044 = true := by
  decide +kernel
def t205043 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205043_ok : checkTreeNode 11 72 13 [3,4,0,1,5,9,11,0,8,2] [12] [] t205043 = true := by
  decide +kernel
def t205042 : CertTree := (.conflictDup 4 6 7 9)
theorem t205042_ok : checkTreeNode 11 72 13 [3,4,0,1,5,12,10,8,9,2] [] [] t205042 = true := by
  decide +kernel
def t205041 : CertTree := (.conflictDup 0 3 7 10)
theorem t205041_ok : checkTreeNode 11 72 13 [3,4,12,1,5,0,10,8,9,2] [] [] t205041 = true := by
  decide +kernel
def t205040 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205040_ok : checkTreeNode 11 72 13 [3,4,0,1,5,0,10,8,9,2] [12] [] t205040 = true := by
  decide +kernel
def t205039 : CertTree := (.branch false t218868 [(2,t218869)])
theorem t205039_ok : checkTreeNode 11 72 13 [3,4,0,1,5,10,12,8,9,2] [] [] t205039 = true := by
  dsimp only [t205039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218868_ok,t218869_ok]
  decide +kernel
def t205038 : CertTree := (.conflictDup 0 3 7 10)
theorem t205038_ok : checkTreeNode 11 72 13 [3,4,12,1,5,10,0,8,9,2] [] [] t205038 = true := by
  decide +kernel
def t205037 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t205037_ok : checkTreeNode 11 72 13 [3,4,0,1,5,10,0,8,9,2] [12] [] t205037 = true := by
  decide +kernel
def t205036 : CertTree := (.conflictDup 3 6 6 8)
theorem t205036_ok : checkTreeNode 11 72 13 [3,4,0,1,5,12,8,10,9,2] [] [] t205036 = true := by
  decide +kernel
def t205035 : CertTree := (.conflictDup 0 3 7 9)
theorem t205035_ok : checkTreeNode 11 72 13 [3,4,12,1,5,0,8,10,9,2] [] [] t205035 = true := by
  decide +kernel
def t205034 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205034_ok : checkTreeNode 11 72 13 [3,4,0,1,5,0,8,10,9,2] [12] [] t205034 = true := by
  decide +kernel
def t205033 : CertTree := (.conflictDup 4 7 7 10)
theorem t205033_ok : checkTreeNode 11 72 13 [3,4,0,1,5,10,8,12,9,2] [] [] t205033 = true := by
  decide +kernel
def t205032 : CertTree := (.conflictDup 2 5 5 7)
theorem t205032_ok : checkTreeNode 11 72 13 [3,4,12,1,5,10,8,0,9,2] [] [] t205032 = true := by
  decide +kernel
def t205031 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205031_ok : checkTreeNode 11 72 13 [3,4,0,1,5,10,8,0,9,2] [12] [] t205031 = true := by
  decide +kernel
def t205030 : CertTree := (.conflictDup 2 4 8 10)
theorem t205030_ok : checkTreeNode 11 72 13 [3,4,12,1,5,10,8,9,11,2] [] [] t205030 = true := by
  decide +kernel
def t205029 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t205029_ok : checkTreeNode 11 72 13 [3,4,0,1,5,10,8,9,11,2] [12] [] t205029 = true := by
  decide +kernel
def t205028 : CertTree := (.advance 4 6 t218867)
theorem t205028_ok : checkTreeNode 11 72 13 [3,4,0,1,5,8,12,10,9,2] [] [] t205028 = true := by
  dsimp only [t205028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218867_ok]
  decide +kernel
def t205027 : CertTree := (.conflictDup 0 3 7 9)
theorem t205027_ok : checkTreeNode 11 72 13 [3,4,12,1,5,8,0,10,9,2] [] [] t205027 = true := by
  decide +kernel
def t205026 : CertTree := (.dual 1 [(1,p 0x739c2106)] [])
theorem t205026_ok : checkTreeNode 11 72 13 [3,4,0,1,5,8,0,10,9,2] [12] [] t205026 = true := by
  decide +kernel
def t205025 : CertTree := (.conflictDup 4 7 7 10)
theorem t205025_ok : checkTreeNode 11 72 13 [3,4,0,1,5,8,10,12,9,2] [] [] t205025 = true := by
  decide +kernel
def t205024 : CertTree := (.conflictDup 2 5 5 7)
theorem t205024_ok : checkTreeNode 11 72 13 [3,4,12,1,5,8,10,0,9,2] [] [] t205024 = true := by
  decide +kernel
def t205023 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205023_ok : checkTreeNode 11 72 13 [3,4,0,1,5,8,10,0,9,2] [12] [] t205023 = true := by
  decide +kernel
def t179980 : CertTree := (.conflictDup 4 6 7 9)
theorem t179980_ok : checkTreeNode 11 72 12 [3,4,0,1,11,5,9,10,6,2] [] [] t179980 = true := by
  decide +kernel
def t179979 : CertTree := (.conflictDup 0 3 7 10)
theorem t179979_ok : checkTreeNode 11 72 12 [3,4,11,1,0,5,9,10,6,2] [] [] t179979 = true := by
  decide +kernel
def t179978 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179978_ok : checkTreeNode 11 72 12 [3,4,0,1,0,5,9,10,6,2] [11] [] t179978 = true := by
  decide +kernel
def t179977 : CertTree := (.branch false t205068 [(2,t205069),(7,t205070)])
theorem t179977_ok : checkTreeNode 11 72 12 [3,4,0,1,10,5,9,0,6,2] [] [] t179977 = true := by
  dsimp only [t179977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205068_ok,t205069_ok,t205070_ok]
  decide +kernel
def t179976 : CertTree := (.branch false t205065 [(2,t205066),(6,t205067)])
theorem t179976_ok : checkTreeNode 11 72 12 [3,4,0,1,9,5,0,11,6,2] [] [] t179976 = true := by
  dsimp only [t179976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205065_ok,t205066_ok,t205067_ok]
  decide +kernel
def t179975 : CertTree := (.branch false t205062 [(2,t205063),(7,t205064)])
theorem t179975_ok : checkTreeNode 11 72 12 [3,4,0,1,9,5,11,0,6,2] [] [] t179975 = true := by
  dsimp only [t179975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205062_ok,t205063_ok,t205064_ok]
  decide +kernel
def t179974 : CertTree := (.conflictDup 1 3 3 6)
theorem t179974_ok : checkTreeNode 11 72 12 [3,4,11,1,9,5,0,0,6,2] [] [] t179974 = true := by
  decide +kernel
def t179973 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t179973_ok : checkTreeNode 11 72 12 [3,4,0,1,9,5,0,0,6,2] [11] [] t179973 = true := by
  decide +kernel
def t179972 : CertTree := (.conflictDup 5 7 7 9)
theorem t179972_ok : checkTreeNode 11 72 12 [3,4,0,1,8,5,11,6,10,2] [] [] t179972 = true := by
  decide +kernel
def t179971 : CertTree := (.conflictDup 2 4 8 10)
theorem t179971_ok : checkTreeNode 11 72 12 [3,4,11,1,8,5,0,6,10,2] [] [] t179971 = true := by
  decide +kernel
def t179970 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t179970_ok : checkTreeNode 11 72 12 [3,4,0,1,8,5,0,6,10,2] [11] [] t179970 = true := by
  decide +kernel
def t179969 : CertTree := (.conflictDup 4 6 8 10)
theorem t179969_ok : checkTreeNode 11 72 12 [3,4,0,1,8,5,10,6,11,2] [] [] t179969 = true := by
  decide +kernel
def t179968 : CertTree := (.conflictDup 1 4 6 8)
theorem t179968_ok : checkTreeNode 11 72 12 [3,4,11,1,8,5,10,6,0,2] [] [] t179968 = true := by
  decide +kernel
def t179967 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179967_ok : checkTreeNode 11 72 12 [3,4,0,1,8,5,10,6,0,2] [11] [] t179967 = true := by
  decide +kernel
def t179966 : CertTree := (.branch false t205059 [(2,t205060),(4,t205061)])
theorem t179966_ok : checkTreeNode 11 72 12 [3,4,0,1,0,5,6,9,8,2] [] [] t179966 = true := by
  dsimp only [t179966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205059_ok,t205060_ok,t205061_ok]
  decide +kernel
def t179965 : CertTree := (.advance 8 10 t205058)
theorem t179965_ok : checkTreeNode 11 72 12 [3,4,0,1,8,5,6,0,10,2] [] [] t179965 = true := by
  dsimp only [t179965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205058_ok]
  decide +kernel
def t179964 : CertTree := (.branch false t205055 [(2,t205056),(5,t205057)])
theorem t179964_ok : checkTreeNode 11 72 12 [3,4,0,1,5,0,11,9,8,2] [] [] t179964 = true := by
  dsimp only [t179964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205055_ok,t205056_ok,t205057_ok]
  decide +kernel
def t179963 : CertTree := (.conflictDup 3 6 7 9)
theorem t179963_ok : checkTreeNode 11 72 12 [3,4,0,1,5,11,0,9,8,2] [] [] t179963 = true := by
  decide +kernel
def t179962 : CertTree := (.conflictDup 0 4 7 10)
theorem t179962_ok : checkTreeNode 11 72 12 [3,4,11,1,5,0,0,9,8,2] [] [] t179962 = true := by
  decide +kernel
def t179961 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t179961_ok : checkTreeNode 11 72 12 [3,4,0,1,5,0,0,9,8,2] [11] [] t179961 = true := by
  decide +kernel
def t179960 : CertTree := (.branch false t205052 [(2,t205053),(5,t205054)])
theorem t179960_ok : checkTreeNode 11 72 12 [3,4,0,1,5,0,9,11,8,2] [] [] t179960 = true := by
  dsimp only [t179960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205052_ok,t205053_ok,t205054_ok]
  decide +kernel
def t179959 : CertTree := (.branch false t205049 [(2,t205050),(7,t205051)])
theorem t179959_ok : checkTreeNode 11 72 12 [3,4,0,1,5,11,9,0,8,2] [] [] t179959 = true := by
  dsimp only [t179959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205049_ok,t205050_ok,t205051_ok]
  decide +kernel
def t179958 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t179958_ok : checkTreeNode 11 72 12 [3,4,11,1,5,0,9,0,8,2] [] [] t179958 = true := by
  decide +kernel
def t179957 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t179957_ok : checkTreeNode 11 72 12 [3,4,0,1,5,0,9,0,8,2] [11] [] t179957 = true := by
  decide +kernel
def t179956 : CertTree := (.branch false t205046 [(2,t205047),(6,t205048)])
theorem t179956_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,0,11,8,2] [] [] t179956 = true := by
  dsimp only [t179956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205046_ok,t205047_ok,t205048_ok]
  decide +kernel
def t179955 : CertTree := (.branch false t205043 [(2,t205044),(7,t205045)])
theorem t179955_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,11,0,8,2] [] [] t179955 = true := by
  dsimp only [t179955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205043_ok,t205044_ok,t205045_ok]
  decide +kernel
def t179954 : CertTree := (.conflictDup 1 3 3 6)
theorem t179954_ok : checkTreeNode 11 72 12 [3,4,11,1,5,9,0,0,8,2] [] [] t179954 = true := by
  decide +kernel
def t179953 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t179953_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,0,0,8,2] [11] [] t179953 = true := by
  decide +kernel
def t179952 : CertTree := (.branch false t205040 [(2,t205041),(5,t205042)])
theorem t179952_ok : checkTreeNode 11 72 12 [3,4,0,1,5,0,10,8,9,2] [] [] t179952 = true := by
  dsimp only [t179952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205040_ok,t205041_ok,t205042_ok]
  decide +kernel
def t179951 : CertTree := (.branch false t205037 [(2,t205038),(6,t205039)])
theorem t179951_ok : checkTreeNode 11 72 12 [3,4,0,1,5,10,0,8,9,2] [] [] t179951 = true := by
  dsimp only [t179951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205037_ok,t205038_ok,t205039_ok]
  decide +kernel
def t179950 : CertTree := (.conflictDup 5 7 7 10)
theorem t179950_ok : checkTreeNode 11 72 12 [3,4,0,1,5,11,9,8,10,2] [] [] t179950 = true := by
  decide +kernel
def t179949 : CertTree := (.conflictDup 2 4 8 10)
theorem t179949_ok : checkTreeNode 11 72 12 [3,4,11,1,5,0,9,8,10,2] [] [] t179949 = true := by
  decide +kernel
def t179948 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t179948_ok : checkTreeNode 11 72 12 [3,4,0,1,5,0,9,8,10,2] [11] [] t179948 = true := by
  decide +kernel
def t179947 : CertTree := (.conflictDup 5 7 7 9)
theorem t179947_ok : checkTreeNode 11 72 12 [3,4,0,1,5,10,9,8,11,2] [] [] t179947 = true := by
  decide +kernel
def t179946 : CertTree := (.conflictDup 2 5 6 8)
theorem t179946_ok : checkTreeNode 11 72 12 [3,4,11,1,5,10,9,8,0,2] [] [] t179946 = true := by
  decide +kernel
def t179945 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179945_ok : checkTreeNode 11 72 12 [3,4,0,1,5,10,9,8,0,2] [11] [] t179945 = true := by
  decide +kernel
def t179944 : CertTree := (.conflictDup 5 7 7 10)
theorem t179944_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,11,8,10,2] [] [] t179944 = true := by
  decide +kernel
def t179943 : CertTree := (.conflictDup 2 4 8 10)
theorem t179943_ok : checkTreeNode 11 72 12 [3,4,11,1,5,9,0,8,10,2] [] [] t179943 = true := by
  decide +kernel
def t179942 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t179942_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,0,8,10,2] [11] [] t179942 = true := by
  decide +kernel
def t179941 : CertTree := (.conflictDup 5 7 7 9)
theorem t179941_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,10,8,11,2] [] [] t179941 = true := by
  decide +kernel
def t179940 : CertTree := (.conflictDup 0 3 6 8)
theorem t179940_ok : checkTreeNode 11 72 12 [3,4,11,1,5,9,10,8,0,2] [] [] t179940 = true := by
  decide +kernel
def t179939 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179939_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,10,8,0,2] [11] [] t179939 = true := by
  decide +kernel
def t179938 : CertTree := (.branch false t205034 [(2,t205035),(5,t205036)])
theorem t179938_ok : checkTreeNode 11 72 12 [3,4,0,1,5,0,8,10,9,2] [] [] t179938 = true := by
  dsimp only [t179938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205034_ok,t205035_ok,t205036_ok]
  decide +kernel
def t179937 : CertTree := (.branch false t205031 [(2,t205032),(7,t205033)])
theorem t179937_ok : checkTreeNode 11 72 12 [3,4,0,1,5,10,8,0,9,2] [] [] t179937 = true := by
  dsimp only [t179937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205031_ok,t205032_ok,t205033_ok]
  decide +kernel
def t179936 : CertTree := (.conflictDup 5 7 7 9)
theorem t179936_ok : checkTreeNode 11 72 12 [3,4,0,1,5,11,8,9,10,2] [] [] t179936 = true := by
  decide +kernel
def t179935 : CertTree := (.conflictDup 2 4 8 10)
theorem t179935_ok : checkTreeNode 11 72 12 [3,4,11,1,5,0,8,9,10,2] [] [] t179935 = true := by
  decide +kernel
def t179934 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t179934_ok : checkTreeNode 11 72 12 [3,4,0,1,5,0,8,9,10,2] [11] [] t179934 = true := by
  decide +kernel
def t179933 : CertTree := (.branch false t205029 [(2,t205030)])
theorem t179933_ok : checkTreeNode 11 72 12 [3,4,0,1,5,10,8,9,11,2] [] [] t179933 = true := by
  dsimp only [t179933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205029_ok,t205030_ok]
  decide +kernel
def t179932 : CertTree := (.conflictDup 2 5 6 8)
theorem t179932_ok : checkTreeNode 11 72 12 [3,4,11,1,5,10,8,9,0,2] [] [] t179932 = true := by
  decide +kernel
def t179931 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179931_ok : checkTreeNode 11 72 12 [3,4,0,1,5,10,8,9,0,2] [11] [] t179931 = true := by
  decide +kernel
def t179930 : CertTree := (.conflictDup 3 7 7 10)
theorem t179930_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,8,11,10,2] [] [] t179930 = true := by
  decide +kernel
def t179929 : CertTree := (.conflictDup 2 4 8 10)
theorem t179929_ok : checkTreeNode 11 72 12 [3,4,11,1,5,9,8,0,10,2] [] [] t179929 = true := by
  decide +kernel
def t179928 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179928_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,8,0,10,2] [11] [] t179928 = true := by
  decide +kernel
def t179927 : CertTree := (.conflictDup 3 7 7 10)
theorem t179927_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,8,10,11,2] [] [] t179927 = true := by
  decide +kernel
def t179926 : CertTree := (.conflictDup 0 3 6 8)
theorem t179926_ok : checkTreeNode 11 72 12 [3,4,11,1,5,9,8,10,0,2] [] [] t179926 = true := by
  decide +kernel
def t179925 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179925_ok : checkTreeNode 11 72 12 [3,4,0,1,5,9,8,10,0,2] [11] [] t179925 = true := by
  decide +kernel
def t179924 : CertTree := (.branch false t205026 [(2,t205027),(6,t205028)])
theorem t179924_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,0,10,9,2] [] [] t179924 = true := by
  dsimp only [t179924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205026_ok,t205027_ok,t205028_ok]
  decide +kernel
def t179923 : CertTree := (.branch false t205023 [(2,t205024),(7,t205025)])
theorem t179923_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,10,0,9,2] [] [] t179923 = true := by
  dsimp only [t179923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205023_ok,t205024_ok,t205025_ok]
  decide +kernel
def t179922 : CertTree := (.conflictDup 5 7 7 9)
theorem t179922_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,11,9,10,2] [] [] t179922 = true := by
  decide +kernel
def t179921 : CertTree := (.conflictDup 2 4 8 10)
theorem t179921_ok : checkTreeNode 11 72 12 [3,4,11,1,5,8,0,9,10,2] [] [] t179921 = true := by
  decide +kernel
def t179920 : CertTree := (.dual 4 [(1,p 0x1ce71220c4),(3,p 0x39ce)] [])
theorem t179920_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,0,9,10,2] [11] [] t179920 = true := by
  decide +kernel
def t179919 : CertTree := (.conflictDup 4 6 8 10)
theorem t179919_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,10,9,11,2] [] [] t179919 = true := by
  decide +kernel
def t179918 : CertTree := (.conflictDup 0 4 6 8)
theorem t179918_ok : checkTreeNode 11 72 12 [3,4,11,1,5,8,10,9,0,2] [] [] t179918 = true := by
  decide +kernel
def t179917 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179917_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,10,9,0,2] [11] [] t179917 = true := by
  decide +kernel
def t179916 : CertTree := (.conflictDup 3 7 7 10)
theorem t179916_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,9,11,10,2] [] [] t179916 = true := by
  decide +kernel
def t179915 : CertTree := (.conflictDup 2 4 8 10)
theorem t179915_ok : checkTreeNode 11 72 12 [3,4,11,1,5,8,9,0,10,2] [] [] t179915 = true := by
  decide +kernel
def t179914 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179914_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,9,0,10,2] [11] [] t179914 = true := by
  decide +kernel
def t179913 : CertTree := (.conflictDup 4 6 8 10)
theorem t179913_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,9,10,11,2] [] [] t179913 = true := by
  decide +kernel
def t179912 : CertTree := (.conflictDup 0 4 6 8)
theorem t179912_ok : checkTreeNode 11 72 12 [3,4,11,1,5,8,9,10,0,2] [] [] t179912 = true := by
  decide +kernel
def t179911 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179911_ok : checkTreeNode 11 72 12 [3,4,0,1,5,8,9,10,0,2] [11] [] t179911 = true := by
  decide +kernel
def t146255 : CertTree := (.conflictDup 5 7 7 9)
theorem t146255_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,10,9,6,2] [] [] t146255 = true := by
  decide +kernel
def t146254 : CertTree := (.conflictDup 4 6 7 9)
theorem t146254_ok : checkTreeNode 11 72 11 [3,4,0,1,10,5,0,9,6,2] [] [] t146254 = true := by
  decide +kernel
def t146253 : CertTree := (.conflictDup 0 3 7 10)
theorem t146253_ok : checkTreeNode 11 72 11 [3,4,10,1,0,5,0,9,6,2] [] [] t146253 = true := by
  decide +kernel
def t146252 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146252_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,0,9,6,2] [10] [] t146252 = true := by
  decide +kernel
def t146251 : CertTree := (.branch false t179978 [(2,t179979),(4,t179980)])
theorem t146251_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,9,10,6,2] [] [] t146251 = true := by
  dsimp only [t146251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179978_ok,t179979_ok,t179980_ok]
  decide +kernel
def t146250 : CertTree := (.advance 3 5 t179977)
theorem t146250_ok : checkTreeNode 11 72 11 [3,4,0,1,10,5,9,0,6,2] [] [] t146250 = true := by
  dsimp only [t146250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179977_ok]
  decide +kernel
def t146249 : CertTree := (.conflictDup 1 3 5 7)
theorem t146249_ok : checkTreeNode 11 72 11 [3,4,10,1,0,5,9,0,6,2] [] [] t146249 = true := by
  decide +kernel
def t146248 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t146248_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,9,0,6,2] [10] [] t146248 = true := by
  decide +kernel
def t146247 : CertTree := (.branch false t179973 [(2,t179974),(6,t179975),(7,t179976)])
theorem t146247_ok : checkTreeNode 11 72 11 [3,4,0,1,9,5,0,0,6,2] [] [] t146247 = true := by
  dsimp only [t146247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179973_ok,t179974_ok,t179975_ok,t179976_ok]
  decide +kernel
def t146246 : CertTree := (.conflictDup 3 5 8 10)
theorem t146246_ok : checkTreeNode 11 72 11 [3,4,0,1,10,5,8,6,9,2] [] [] t146246 = true := by
  decide +kernel
def t146245 : CertTree := (.conflictDup 2 4 8 10)
theorem t146245_ok : checkTreeNode 11 72 11 [3,4,10,1,0,5,8,6,9,2] [] [] t146245 = true := by
  decide +kernel
def t146244 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t146244_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,8,6,9,2] [10] [] t146244 = true := by
  decide +kernel
def t146243 : CertTree := (.branch false t179970 [(2,t179971),(6,t179972)])
theorem t146243_ok : checkTreeNode 11 72 11 [3,4,0,1,8,5,0,6,10,2] [] [] t146243 = true := by
  dsimp only [t146243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179970_ok,t179971_ok,t179972_ok]
  decide +kernel
def t146242 : CertTree := (.branch false t179967 [(2,t179968),(8,t179969)])
theorem t146242_ok : checkTreeNode 11 72 11 [3,4,0,1,8,5,10,6,0,2] [] [] t146242 = true := by
  dsimp only [t146242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179967_ok,t179968_ok,t179969_ok]
  decide +kernel
def t146241 : CertTree := (.conflictDup 1 3 3 6)
theorem t146241_ok : checkTreeNode 11 72 11 [3,4,10,1,8,5,0,6,0,2] [] [] t146241 = true := by
  decide +kernel
def t146240 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t146240_ok : checkTreeNode 11 72 11 [3,4,0,1,8,5,0,6,0,2] [10] [] t146240 = true := by
  decide +kernel
def t146239 : CertTree := (.advance 5 7 t179966)
theorem t146239_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,6,9,8,2] [] [] t146239 = true := by
  dsimp only [t146239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179966_ok]
  decide +kernel
def t146238 : CertTree := (.advance 5 7 t179965)
theorem t146238_ok : checkTreeNode 11 72 11 [3,4,0,1,8,5,6,0,10,2] [] [] t146238 = true := by
  dsimp only [t146238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179965_ok]
  decide +kernel
def t146237 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2),(1,p 0x5252)] [])
theorem t146237_ok : checkTreeNode 11 72 11 [3,4,0,1,8,5,6,10,0,2] [] [] t146237 = true := by
  decide +kernel
def t146236 : CertTree := (.conflictDup 2 4 5 7)
theorem t146236_ok : checkTreeNode 11 72 11 [3,4,10,1,8,5,6,0,0,2] [] [] t146236 = true := by
  decide +kernel
def t146235 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t146235_ok : checkTreeNode 11 72 11 [3,4,0,1,8,5,6,0,0,2] [10] [] t146235 = true := by
  decide +kernel
def t146234 : CertTree := (.branch false t179961 [(2,t179962),(5,t179963),(6,t179964)])
theorem t146234_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,0,9,8,2] [] [] t146234 = true := by
  dsimp only [t146234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179961_ok,t179962_ok,t179963_ok,t179964_ok]
  decide +kernel
def t146233 : CertTree := (.branch false t179957 [(2,t179958),(5,t179959),(7,t179960)])
theorem t146233_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,9,0,8,2] [] [] t146233 = true := by
  dsimp only [t146233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179957_ok,t179958_ok,t179959_ok,t179960_ok]
  decide +kernel
def t146232 : CertTree := (.branch false t179953 [(2,t179954),(6,t179955),(7,t179956)])
theorem t146232_ok : checkTreeNode 11 72 11 [3,4,0,1,5,9,0,0,8,2] [] [] t146232 = true := by
  dsimp only [t146232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179953_ok,t179954_ok,t179955_ok,t179956_ok]
  decide +kernel
def t146231 : CertTree := (.advance 8 10 t179952)
theorem t146231_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,10,8,9,2] [] [] t146231 = true := by
  dsimp only [t146231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179952_ok]
  decide +kernel
def t146230 : CertTree := (.advance 8 10 t179951)
theorem t146230_ok : checkTreeNode 11 72 11 [3,4,0,1,5,10,0,8,9,2] [] [] t146230 = true := by
  dsimp only [t146230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179951_ok]
  decide +kernel
def t146229 : CertTree := (.conflictDup 2 4 8 10)
theorem t146229_ok : checkTreeNode 11 72 11 [3,4,10,1,5,0,0,8,9,2] [] [] t146229 = true := by
  decide +kernel
def t146228 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t146228_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,0,8,9,2] [10] [] t146228 = true := by
  decide +kernel
def t146227 : CertTree := (.branch false t179948 [(2,t179949),(5,t179950)])
theorem t146227_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,9,8,10,2] [] [] t146227 = true := by
  dsimp only [t146227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179948_ok,t179949_ok,t179950_ok]
  decide +kernel
def t146226 : CertTree := (.branch false t179945 [(2,t179946),(8,t179947)])
theorem t146226_ok : checkTreeNode 11 72 11 [3,4,0,1,5,10,9,8,0,2] [] [] t146226 = true := by
  dsimp only [t146226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179945_ok,t179946_ok,t179947_ok]
  decide +kernel
def t146225 : CertTree := (.conflictDup 0 3 6 8)
theorem t146225_ok : checkTreeNode 11 72 11 [3,4,10,1,5,0,9,8,0,2] [] [] t146225 = true := by
  decide +kernel
def t146224 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t146224_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,9,8,0,2] [10] [] t146224 = true := by
  decide +kernel
def t146223 : CertTree := (.branch false t179942 [(2,t179943),(6,t179944)])
theorem t146223_ok : checkTreeNode 11 72 11 [3,4,0,1,5,9,0,8,10,2] [] [] t146223 = true := by
  dsimp only [t146223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179942_ok,t179943_ok,t179944_ok]
  decide +kernel
def t146222 : CertTree := (.branch false t179939 [(2,t179940),(8,t179941)])
theorem t146222_ok : checkTreeNode 11 72 11 [3,4,0,1,5,9,10,8,0,2] [] [] t146222 = true := by
  dsimp only [t146222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179939_ok,t179940_ok,t179941_ok]
  decide +kernel
def t146221 : CertTree := (.conflictDup 1 3 4 6)
theorem t146221_ok : checkTreeNode 11 72 11 [3,4,10,1,5,9,0,8,0,2] [] [] t146221 = true := by
  decide +kernel
def t146220 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t146220_ok : checkTreeNode 11 72 11 [3,4,0,1,5,9,0,8,0,2] [10] [] t146220 = true := by
  decide +kernel
def t146219 : CertTree := (.advance 8 10 t179938)
theorem t146219_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,8,10,9,2] [] [] t146219 = true := by
  dsimp only [t146219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179938_ok]
  decide +kernel
def t146218 : CertTree := (.advance 8 10 t179937)
theorem t146218_ok : checkTreeNode 11 72 11 [3,4,0,1,5,10,8,0,9,2] [] [] t146218 = true := by
  dsimp only [t146218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179937_ok]
  decide +kernel
def t146217 : CertTree := (.conflictDup 2 4 8 10)
theorem t146217_ok : checkTreeNode 11 72 11 [3,4,10,1,5,0,8,0,9,2] [] [] t146217 = true := by
  decide +kernel
def t146216 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146216_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,8,0,9,2] [10] [] t146216 = true := by
  decide +kernel
def t146215 : CertTree := (.branch false t179934 [(2,t179935),(5,t179936)])
theorem t146215_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,8,9,10,2] [] [] t146215 = true := by
  dsimp only [t146215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179934_ok,t179935_ok,t179936_ok]
  decide +kernel
def t146214 : CertTree := (.branch false t179931 [(2,t179932),(8,t179933)])
theorem t146214_ok : checkTreeNode 11 72 11 [3,4,0,1,5,10,8,9,0,2] [] [] t146214 = true := by
  dsimp only [t146214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179931_ok,t179932_ok,t179933_ok]
  decide +kernel
def t146213 : CertTree := (.conflictDup 0 3 6 8)
theorem t146213_ok : checkTreeNode 11 72 11 [3,4,10,1,5,0,8,9,0,2] [] [] t146213 = true := by
  decide +kernel
def t146212 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t146212_ok : checkTreeNode 11 72 11 [3,4,0,1,5,0,8,9,0,2] [10] [] t146212 = true := by
  decide +kernel
def t146211 : CertTree := (.branch false t179928 [(2,t179929),(7,t179930)])
theorem t146211_ok : checkTreeNode 11 72 11 [3,4,0,1,5,9,8,0,10,2] [] [] t146211 = true := by
  dsimp only [t146211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179928_ok,t179929_ok,t179930_ok]
  decide +kernel
def t146210 : CertTree := (.branch false t179925 [(2,t179926),(8,t179927)])
theorem t146210_ok : checkTreeNode 11 72 11 [3,4,0,1,5,9,8,10,0,2] [] [] t146210 = true := by
  dsimp only [t146210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179925_ok,t179926_ok,t179927_ok]
  decide +kernel
def t146209 : CertTree := (.conflictDup 0 3 5 7)
theorem t146209_ok : checkTreeNode 11 72 11 [3,4,10,1,5,9,8,0,0,2] [] [] t146209 = true := by
  decide +kernel
def t146208 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t146208_ok : checkTreeNode 11 72 11 [3,4,0,1,5,9,8,0,0,2] [10] [] t146208 = true := by
  decide +kernel
def t146207 : CertTree := (.advance 8 10 t179924)
theorem t146207_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,0,10,9,2] [] [] t146207 = true := by
  dsimp only [t146207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179924_ok]
  decide +kernel
def t146206 : CertTree := (.advance 8 10 t179923)
theorem t146206_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,10,0,9,2] [] [] t146206 = true := by
  dsimp only [t146206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179923_ok]
  decide +kernel
def t146205 : CertTree := (.conflictDup 2 4 8 10)
theorem t146205_ok : checkTreeNode 11 72 11 [3,4,10,1,5,8,0,0,9,2] [] [] t146205 = true := by
  decide +kernel
def t146204 : CertTree := (.dual 5 [(1,p 0x1544739839ca24418818c2),(1,p 0x2239ce)] [])
theorem t146204_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,0,0,9,2] [10] [] t146204 = true := by
  decide +kernel
def t146203 : CertTree := (.branch false t179920 [(2,t179921),(6,t179922)])
theorem t146203_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,0,9,10,2] [] [] t146203 = true := by
  dsimp only [t146203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179920_ok,t179921_ok,t179922_ok]
  decide +kernel
def t146202 : CertTree := (.branch false t179917 [(2,t179918),(8,t179919)])
theorem t146202_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,10,9,0,2] [] [] t146202 = true := by
  dsimp only [t146202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179917_ok,t179918_ok,t179919_ok]
  decide +kernel
def t146201 : CertTree := (.conflictDup 1 3 3 6)
theorem t146201_ok : checkTreeNode 11 72 11 [3,4,10,1,5,8,0,9,0,2] [] [] t146201 = true := by
  decide +kernel
def t146200 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t146200_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,0,9,0,2] [10] [] t146200 = true := by
  decide +kernel
def t146199 : CertTree := (.branch false t179914 [(2,t179915),(7,t179916)])
theorem t146199_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,9,0,10,2] [] [] t146199 = true := by
  dsimp only [t146199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179914_ok,t179915_ok,t179916_ok]
  decide +kernel
def t146198 : CertTree := (.branch false t179911 [(2,t179912),(8,t179913)])
theorem t146198_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,9,10,0,2] [] [] t146198 = true := by
  dsimp only [t146198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179911_ok,t179912_ok,t179913_ok]
  decide +kernel
def t146197 : CertTree := (.conflictDup 0 3 5 7)
theorem t146197_ok : checkTreeNode 11 72 11 [3,4,10,1,5,8,9,0,0,2] [] [] t146197 = true := by
  decide +kernel
def t146196 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t146196_ok : checkTreeNode 11 72 11 [3,4,0,1,5,8,9,0,0,2] [10] [] t146196 = true := by
  decide +kernel
def t107081 : CertTree := (.branch false t146252 [(2,t146253),(4,t146254),(6,t146255)])
theorem t107081_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,0,9,6,2] [] [] t107081 = true := by
  dsimp only [t107081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146252_ok,t146253_ok,t146254_ok,t146255_ok]
  decide +kernel
def t107080 : CertTree := (.branch false t146248 [(2,t146249),(4,t146250),(7,t146251)])
theorem t107080_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,9,0,6,2] [] [] t107080 = true := by
  dsimp only [t107080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146248_ok,t146249_ok,t146250_ok,t146251_ok]
  decide +kernel
def t107079 : CertTree := (.advance 3 5 t146247)
theorem t107079_ok : checkTreeNode 11 72 10 [3,4,0,1,9,5,0,0,6,2] [] [] t107079 = true := by
  dsimp only [t107079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146247_ok]
  decide +kernel
def t107078 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t107078_ok : checkTreeNode 11 72 10 [3,4,9,1,0,5,0,0,6,2] [] [] t107078 = true := by
  decide +kernel
def t107077 : CertTree := (.dual 9998 [(1034,p 0x55520e61e39482c418820c2),(345,p 0x5511ce61a314824418820c2),(345,p 0xa9e39cc34629020c6)] [])
theorem t107077_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,0,0,6,2] [9] [] t107077 = true := by
  decide +kernel
def t107076 : CertTree := (.conflictDup 5 7 7 9)
theorem t107076_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,9,6,8,2] [] [] t107076 = true := by
  decide +kernel
def t107075 : CertTree := (.conflictDup 3 5 8 10)
theorem t107075_ok : checkTreeNode 11 72 10 [3,4,0,1,9,5,0,6,8,2] [] [] t107075 = true := by
  decide +kernel
def t107074 : CertTree := (.conflictDup 2 4 8 10)
theorem t107074_ok : checkTreeNode 11 72 10 [3,4,9,1,0,5,0,6,8,2] [] [] t107074 = true := by
  decide +kernel
def t107073 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107073_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,0,6,8,2] [9] [] t107073 = true := by
  decide +kernel
def t107072 : CertTree := (.branch false t146244 [(2,t146245),(4,t146246)])
theorem t107072_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,8,6,9,2] [] [] t107072 = true := by
  dsimp only [t107072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146244_ok,t146245_ok,t146246_ok]
  decide +kernel
def t107071 : CertTree := (.conflictDup 4 6 6 8)
theorem t107071_ok : checkTreeNode 11 72 10 [3,4,0,1,9,5,8,6,0,2] [] [] t107071 = true := by
  decide +kernel
def t107070 : CertTree := (.conflictDup 1 4 6 8)
theorem t107070_ok : checkTreeNode 11 72 10 [3,4,9,1,0,5,8,6,0,2] [] [] t107070 = true := by
  decide +kernel
def t107069 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107069_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,8,6,0,2] [9] [] t107069 = true := by
  decide +kernel
def t107068 : CertTree := (.branch false t146240 [(2,t146241),(6,t146242),(8,t146243)])
theorem t107068_ok : checkTreeNode 11 72 10 [3,4,0,1,8,5,0,6,0,2] [] [] t107068 = true := by
  dsimp only [t107068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146240_ok,t146241_ok,t146242_ok,t146243_ok]
  decide +kernel
def t107067 : CertTree := (.advance 8 10 t146239)
theorem t107067_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,6,9,8,2] [] [] t107067 = true := by
  dsimp only [t107067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146239_ok]
  decide +kernel
def t107066 : CertTree := (.conflictDup 3 5 8 10)
theorem t107066_ok : checkTreeNode 11 72 10 [3,4,0,1,9,5,6,0,8,2] [] [] t107066 = true := by
  decide +kernel
def t107065 : CertTree := (.conflictDup 2 4 8 10)
theorem t107065_ok : checkTreeNode 11 72 10 [3,4,9,1,0,5,6,0,8,2] [] [] t107065 = true := by
  decide +kernel
def t107064 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107064_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,6,0,8,2] [9] [] t107064 = true := by
  decide +kernel
def t107063 : CertTree := (.conflictDup 5 7 8 10)
theorem t107063_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,6,8,9,2] [] [] t107063 = true := by
  decide +kernel
def t107062 : CertTree := (.conflictDup 4 6 6 8)
theorem t107062_ok : checkTreeNode 11 72 10 [3,4,0,1,9,5,6,8,0,2] [] [] t107062 = true := by
  decide +kernel
def t107061 : CertTree := (.conflictDup 1 4 6 8)
theorem t107061_ok : checkTreeNode 11 72 10 [3,4,9,1,0,5,6,8,0,2] [] [] t107061 = true := by
  decide +kernel
def t107060 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107060_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,6,8,0,2] [9] [] t107060 = true := by
  decide +kernel
def t107059 : CertTree := (.branch false t146235 [(2,t146236),(7,t146237),(8,t146238)])
theorem t107059_ok : checkTreeNode 11 72 10 [3,4,0,1,8,5,6,0,0,2] [] [] t107059 = true := by
  dsimp only [t107059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146235_ok,t146236_ok,t146237_ok,t146238_ok]
  decide +kernel
def t107058 : CertTree := (.advance 8 10 t146234)
theorem t107058_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,0,9,8,2] [] [] t107058 = true := by
  dsimp only [t107058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146234_ok]
  decide +kernel
def t107057 : CertTree := (.advance 8 10 t146233)
theorem t107057_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,9,0,8,2] [] [] t107057 = true := by
  dsimp only [t107057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146233_ok]
  decide +kernel
def t107056 : CertTree := (.advance 8 10 t146232)
theorem t107056_ok : checkTreeNode 11 72 10 [3,4,0,1,5,9,0,0,8,2] [] [] t107056 = true := by
  dsimp only [t107056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146232_ok]
  decide +kernel
def t107055 : CertTree := (.conflictDup 2 4 8 10)
theorem t107055_ok : checkTreeNode 11 72 10 [3,4,9,1,5,0,0,0,8,2] [] [] t107055 = true := by
  decide +kernel
def t107054 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t107054_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,0,0,8,2] [9] [] t107054 = true := by
  decide +kernel
def t107053 : CertTree := (.branch false t146228 [(2,t146229),(5,t146230),(6,t146231)])
theorem t107053_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,0,8,9,2] [] [] t107053 = true := by
  dsimp only [t107053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146228_ok,t146229_ok,t146230_ok,t146231_ok]
  decide +kernel
def t107052 : CertTree := (.branch false t146224 [(2,t146225),(5,t146226),(8,t146227)])
theorem t107052_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,9,8,0,2] [] [] t107052 = true := by
  dsimp only [t107052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146224_ok,t146225_ok,t146226_ok,t146227_ok]
  decide +kernel
def t107051 : CertTree := (.branch false t146220 [(2,t146221),(6,t146222),(8,t146223)])
theorem t107051_ok : checkTreeNode 11 72 10 [3,4,0,1,5,9,0,8,0,2] [] [] t107051 = true := by
  dsimp only [t107051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146220_ok,t146221_ok,t146222_ok,t146223_ok]
  decide +kernel
def t107050 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t107050_ok : checkTreeNode 11 72 10 [3,4,9,1,5,0,0,8,0,2] [] [] t107050 = true := by
  decide +kernel
def t107049 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t107049_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,0,8,0,2] [9] [] t107049 = true := by
  decide +kernel
def t107048 : CertTree := (.branch false t146216 [(2,t146217),(5,t146218),(7,t146219)])
theorem t107048_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,8,0,9,2] [] [] t107048 = true := by
  dsimp only [t107048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146216_ok,t146217_ok,t146218_ok,t146219_ok]
  decide +kernel
def t107047 : CertTree := (.branch false t146212 [(2,t146213),(5,t146214),(8,t146215)])
theorem t107047_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,8,9,0,2] [] [] t107047 = true := by
  dsimp only [t107047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146212_ok,t146213_ok,t146214_ok,t146215_ok]
  decide +kernel
def t107046 : CertTree := (.branch false t146208 [(2,t146209),(7,t146210),(8,t146211)])
theorem t107046_ok : checkTreeNode 11 72 10 [3,4,0,1,5,9,8,0,0,2] [] [] t107046 = true := by
  dsimp only [t107046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146208_ok,t146209_ok,t146210_ok,t146211_ok]
  decide +kernel
def t107045 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t107045_ok : checkTreeNode 11 72 10 [3,4,9,1,5,0,8,0,0,2] [] [] t107045 = true := by
  decide +kernel
def t107044 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t107044_ok : checkTreeNode 11 72 10 [3,4,0,1,5,0,8,0,0,2] [9] [] t107044 = true := by
  decide +kernel
def t107043 : CertTree := (.branch false t146204 [(2,t146205),(6,t146206),(7,t146207)])
theorem t107043_ok : checkTreeNode 11 72 10 [3,4,0,1,5,8,0,0,9,2] [] [] t107043 = true := by
  dsimp only [t107043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146204_ok,t146205_ok,t146206_ok,t146207_ok]
  decide +kernel
def t107042 : CertTree := (.branch false t146200 [(2,t146201),(6,t146202),(8,t146203)])
theorem t107042_ok : checkTreeNode 11 72 10 [3,4,0,1,5,8,0,9,0,2] [] [] t107042 = true := by
  dsimp only [t107042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146200_ok,t146201_ok,t146202_ok,t146203_ok]
  decide +kernel
def t107041 : CertTree := (.branch false t146196 [(2,t146197),(7,t146198),(8,t146199)])
theorem t107041_ok : checkTreeNode 11 72 10 [3,4,0,1,5,8,9,0,0,2] [] [] t107041 = true := by
  dsimp only [t107041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146196_ok,t146197_ok,t146198_ok,t146199_ok]
  decide +kernel
def t107040 : CertTree := (.conflictDup 1 3 4 6)
theorem t107040_ok : checkTreeNode 11 72 10 [3,4,9,1,5,8,0,0,0,2] [] [] t107040 = true := by
  decide +kernel
def t107039 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t107039_ok : checkTreeNode 11 72 10 [3,4,0,1,5,8,0,0,0,2] [9] [] t107039 = true := by
  decide +kernel
def t67699 : CertTree := (.branch false t107077 [(2,t107078),(4,t107079),(6,t107080),(7,t107081)])
theorem t67699_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,0,0,6,2] [] [] t67699 = true := by
  dsimp only [t67699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107077_ok,t107078_ok,t107079_ok,t107080_ok,t107081_ok]
  decide +kernel
def t67698 : CertTree := (.branch false t107073 [(2,t107074),(4,t107075),(6,t107076)])
theorem t67698_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,0,6,8,2] [] [] t67698 = true := by
  dsimp only [t67698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107073_ok,t107074_ok,t107075_ok,t107076_ok]
  decide +kernel
def t67697 : CertTree := (.branch false t107069 [(2,t107070),(4,t107071),(8,t107072)])
theorem t67697_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,8,6,0,2] [] [] t67697 = true := by
  dsimp only [t67697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107069_ok,t107070_ok,t107071_ok,t107072_ok]
  decide +kernel
def t67696 : CertTree := (.advance 3 5 t107068)
theorem t67696_ok : checkTreeNode 11 72 9 [3,4,0,1,8,5,0,6,0,2] [] [] t67696 = true := by
  dsimp only [t67696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107068_ok]
  decide +kernel
def t67695 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t67695_ok : checkTreeNode 11 72 9 [3,4,8,1,0,5,0,6,0,2] [] [] t67695 = true := by
  decide +kernel
def t67694 : CertTree := (.dual 7 [(1,p 0xa94941520e61e31482c418820c2)] [])
theorem t67694_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,0,6,0,2] [8] [] t67694 = true := by
  decide +kernel
def t67693 : CertTree := (.branch false t107064 [(2,t107065),(4,t107066),(7,t107067)])
theorem t67693_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,6,0,8,2] [] [] t67693 = true := by
  dsimp only [t67693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107064_ok,t107065_ok,t107066_ok,t107067_ok]
  decide +kernel
def t67692 : CertTree := (.branch false t107060 [(2,t107061),(4,t107062),(8,t107063)])
theorem t67692_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,6,8,0,2] [] [] t67692 = true := by
  dsimp only [t67692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107060_ok,t107061_ok,t107062_ok,t107063_ok]
  decide +kernel
def t67691 : CertTree := (.advance 3 5 t107059)
theorem t67691_ok : checkTreeNode 11 72 9 [3,4,0,1,8,5,6,0,0,2] [] [] t67691 = true := by
  dsimp only [t67691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107059_ok]
  decide +kernel
def t67690 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t67690_ok : checkTreeNode 11 72 9 [3,4,8,1,0,5,6,0,0,2] [] [] t67690 = true := by
  decide +kernel
def t67689 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t67689_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,6,0,0,2] [8] [] t67689 = true := by
  decide +kernel
def t67688 : CertTree := (.branch false t107054 [(2,t107055),(5,t107056),(6,t107057),(7,t107058)])
theorem t67688_ok : checkTreeNode 11 72 9 [3,4,0,1,5,0,0,0,8,2] [] [] t67688 = true := by
  dsimp only [t67688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107054_ok,t107055_ok,t107056_ok,t107057_ok,t107058_ok]
  decide +kernel
def t67687 : CertTree := (.branch false t107049 [(2,t107050),(5,t107051),(6,t107052),(8,t107053)])
theorem t67687_ok : checkTreeNode 11 72 9 [3,4,0,1,5,0,0,8,0,2] [] [] t67687 = true := by
  dsimp only [t67687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107049_ok,t107050_ok,t107051_ok,t107052_ok,t107053_ok]
  decide +kernel
def t67686 : CertTree := (.branch false t107044 [(2,t107045),(5,t107046),(7,t107047),(8,t107048)])
theorem t67686_ok : checkTreeNode 11 72 9 [3,4,0,1,5,0,8,0,0,2] [] [] t67686 = true := by
  dsimp only [t67686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107044_ok,t107045_ok,t107046_ok,t107047_ok,t107048_ok]
  decide +kernel
def t67685 : CertTree := (.branch false t107039 [(2,t107040),(6,t107041),(7,t107042),(8,t107043)])
theorem t67685_ok : checkTreeNode 11 72 9 [3,4,0,1,5,8,0,0,0,2] [] [] t67685 = true := by
  dsimp only [t67685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107039_ok,t107040_ok,t107041_ok,t107042_ok,t107043_ok]
  decide +kernel
def t67684 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t67684_ok : checkTreeNode 11 72 9 [3,4,8,1,5,0,0,0,0,2] [] [] t67684 = true := by
  decide +kernel
def t67683 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t67683_ok : checkTreeNode 11 72 9 [3,4,0,1,5,0,0,0,0,2] [8] [] t67683 = true := by
  decide +kernel
def t36204 : CertTree := (.advance 8 10 t67699)
theorem t36204_ok : checkTreeNode 11 72 8 [3,4,0,1,0,5,0,0,6,2] [] [] t36204 = true := by
  dsimp only [t36204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67699_ok]
  decide +kernel
def t36203 : CertTree := (.branch false t67694 [(2,t67695),(4,t67696),(6,t67697),(8,t67698)])
theorem t36203_ok : checkTreeNode 11 72 8 [3,4,0,1,0,5,0,6,0,2] [] [] t36203 = true := by
  dsimp only [t36203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67694_ok,t67695_ok,t67696_ok,t67697_ok,t67698_ok]
  decide +kernel
def t36202 : CertTree := (.branch false t67689 [(2,t67690),(4,t67691),(7,t67692),(8,t67693)])
theorem t36202_ok : checkTreeNode 11 72 8 [3,4,0,1,0,5,6,0,0,2] [] [] t36202 = true := by
  dsimp only [t36202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67689_ok,t67690_ok,t67691_ok,t67692_ok,t67693_ok]
  decide +kernel
def t36201 : CertTree := (.branch false t67683 [(2,t67684),(5,t67685),(6,t67686),(7,t67687),(8,t67688)])
theorem t36201_ok : checkTreeNode 11 72 8 [3,4,0,1,5,0,0,0,0,2] [] [] t36201 = true := by
  dsimp only [t36201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67683_ok,t67684_ok,t67685_ok,t67686_ok,t67687_ok,t67688_ok]
  decide +kernel
def t16722 : CertTree := (.advance 0 2 t36204)
theorem t16722_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,0,6,2] [] [] t16722 = true := by
  dsimp only [t16722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36204_ok]
  decide +kernel
def t16721 : CertTree := (.advance 0 2 t36203)
theorem t16721_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,6,0,2] [] [] t16721 = true := by
  dsimp only [t16721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36203_ok]
  decide +kernel
def t16720 : CertTree := (.advance 0 2 t36202)
theorem t16720_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,6,0,0,2] [] [] t16720 = true := by
  dsimp only [t16720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36202_ok]
  decide +kernel
def t16719 : CertTree := (.conflictDup 0 2 3 5)
theorem t16719_ok : checkTreeNode 11 72 7 [3,4,0,1,6,5,0,0,0,2] [] [] t16719 = true := by
  decide +kernel
def t16718 : CertTree := (.conflictDup 0 2 2 4)
theorem t16718_ok : checkTreeNode 11 72 7 [3,4,6,1,0,5,0,0,0,2] [] [] t16718 = true := by
  decide +kernel
def t16717 : CertTree := (.dual 20 [(1,p 0x1555528e622394834518828c2),(1,p 0x1555520e61e31482c418820c2),(1,p 0x1554f1ce61a29481c318818c2)] [])
theorem t16717_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,0,0,2] [6] [] t16717 = true := by
  decide +kernel
def t16716 : CertTree := (.advance 0 2 t36201)
theorem t16716_ok : checkTreeNode 11 72 7 [3,4,0,1,5,0,0,0,0,2] [] [] t16716 = true := by
  dsimp only [t16716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36201_ok]
  decide +kernel
def t5910 : CertTree := (.branch false t16717 [(2,t16718),(4,t16719),(6,t16720),(7,t16721),(8,t16722)])
theorem t5910_ok : checkTreeNode 11 72 6 [3,4,0,1,0,5,0,0,0,2] [] [] t5910 = true := by
  dsimp only [t5910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16717_ok,t16718_ok,t16719_ok,t16720_ok,t16721_ok,t16722_ok]
  decide +kernel
def t5909 : CertTree := (.advance 3 5 t16716)
theorem t5909_ok : checkTreeNode 11 72 6 [3,4,0,1,5,0,0,0,0,2] [] [] t5909 = true := by
  dsimp only [t5909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16716_ok]
  decide +kernel
end Pure11L72
