import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227495 : CertTree := (.conflictDup 2 5 6 10)
theorem t227495_ok : checkTreeNode 11 72 16 [2,1,8,15,6,10,4,13,5,7] [] [] t227495 = true := by
  decide +kernel
def t227494 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227494_ok : checkTreeNode 11 72 16 [2,1,8,0,6,10,4,13,5,7] [15] [] t227494 = true := by
  decide +kernel
def t227493 : CertTree := (.conflictDup 2 5 7 10)
theorem t227493_ok : checkTreeNode 11 72 16 [2,1,8,13,6,10,4,15,5,7] [] [] t227493 = true := by
  decide +kernel
def t227492 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227492_ok : checkTreeNode 11 72 16 [2,1,8,13,6,10,4,0,5,7] [15] [] t227492 = true := by
  decide +kernel
def t223914 : CertTree := (.branch false t227494 [(3,t227495)])
theorem t223914_ok : checkTreeNode 11 72 15 [2,1,8,0,6,10,4,13,5,7] [] [] t223914 = true := by
  dsimp only [t223914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227494_ok,t227495_ok]
  decide +kernel
def t223913 : CertTree := (.branch false t227492 [(7,t227493)])
theorem t223913_ok : checkTreeNode 11 72 15 [2,1,8,13,6,10,4,0,5,7] [] [] t223913 = true := by
  dsimp only [t223913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227492_ok,t227493_ok]
  decide +kernel
def t215427 : CertTree := (.conflictDup 3 5 5 7)
theorem t215427_ok : checkTreeNode 11 72 14 [2,1,0,9,8,13,4,6,5,7] [] [] t215427 = true := by
  decide +kernel
def t215426 : CertTree := (.conflictDup 2 4 6 10)
theorem t215426_ok : checkTreeNode 11 72 14 [2,1,13,9,8,0,4,6,5,7] [] [] t215426 = true := by
  decide +kernel
def t215425 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215425_ok : checkTreeNode 11 72 14 [2,1,0,9,8,0,4,6,5,7] [13] [] t215425 = true := by
  decide +kernel
def t215424 : CertTree := (.conflictDup 4 6 6 10)
theorem t215424_ok : checkTreeNode 11 72 14 [2,1,0,8,9,13,4,6,5,7] [] [] t215424 = true := by
  decide +kernel
def t215423 : CertTree := (.conflictDup 1 4 6 10)
theorem t215423_ok : checkTreeNode 11 72 14 [2,1,13,8,9,0,4,6,5,7] [] [] t215423 = true := by
  decide +kernel
def t215422 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215422_ok : checkTreeNode 11 72 14 [2,1,0,8,9,0,4,6,5,7] [13] [] t215422 = true := by
  decide +kernel
def t215421 : CertTree := (.advance 5 7 t223914)
theorem t215421_ok : checkTreeNode 11 72 14 [2,1,8,0,6,10,4,13,5,7] [] [] t215421 = true := by
  dsimp only [t215421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223914_ok]
  decide +kernel
def t215420 : CertTree := (.advance 5 7 t223913)
theorem t215420_ok : checkTreeNode 11 72 14 [2,1,8,13,6,10,4,0,5,7] [] [] t215420 = true := by
  dsimp only [t215420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223913_ok]
  decide +kernel
def t215419 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215419_ok : checkTreeNode 11 72 14 [2,1,8,0,6,10,4,0,5,7] [13] [] t215419 = true := by
  decide +kernel
def t198068 : CertTree := (.branch false t215425 [(2,t215426),(5,t215427)])
theorem t198068_ok : checkTreeNode 11 72 13 [2,1,0,9,8,0,4,6,5,7] [] [] t198068 = true := by
  dsimp only [t198068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215425_ok,t215426_ok,t215427_ok]
  decide +kernel
def t198067 : CertTree := (.branch false t215422 [(2,t215423),(5,t215424)])
theorem t198067_ok : checkTreeNode 11 72 13 [2,1,0,8,9,0,4,6,5,7] [] [] t198067 = true := by
  dsimp only [t198067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215422_ok,t215423_ok,t215424_ok]
  decide +kernel
def t198066 : CertTree := (.conflictDup 4 6 7 10)
theorem t198066_ok : checkTreeNode 11 72 13 [2,1,0,9,7,12,4,6,5,8] [] [] t198066 = true := by
  decide +kernel
def t198065 : CertTree := (.conflictDup 1 3 8 10)
theorem t198065_ok : checkTreeNode 11 72 13 [2,1,12,9,7,0,4,6,5,8] [] [] t198065 = true := by
  decide +kernel
def t198064 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198064_ok : checkTreeNode 11 72 13 [2,1,0,9,7,0,4,6,5,8] [12] [] t198064 = true := by
  decide +kernel
def t198063 : CertTree := (.conflictDup 3 5 5 7)
theorem t198063_ok : checkTreeNode 11 72 13 [2,1,0,7,9,12,4,6,5,8] [] [] t198063 = true := by
  decide +kernel
def t198062 : CertTree := (.conflictDup 1 3 8 10)
theorem t198062_ok : checkTreeNode 11 72 13 [2,1,12,7,9,0,4,6,5,8] [] [] t198062 = true := by
  decide +kernel
def t198061 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198061_ok : checkTreeNode 11 72 13 [2,1,0,7,9,0,4,6,5,8] [12] [] t198061 = true := by
  decide +kernel
def t198060 : CertTree := (.branch false t215419 [(3,t215420),(7,t215421)])
theorem t198060_ok : checkTreeNode 11 72 13 [2,1,8,0,6,10,4,0,5,7] [] [] t198060 = true := by
  dsimp only [t198060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215419_ok,t215420_ok,t215421_ok]
  decide +kernel
def t198059 : CertTree := (.conflictDup 5 7 7 9)
theorem t198059_ok : checkTreeNode 11 72 13 [2,1,7,0,6,12,4,11,5,9] [] [] t198059 = true := by
  decide +kernel
def t198058 : CertTree := (.conflictDup 2 5 7 10)
theorem t198058_ok : checkTreeNode 11 72 13 [2,1,7,12,6,0,4,11,5,9] [] [] t198058 = true := by
  decide +kernel
def t198057 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198057_ok : checkTreeNode 11 72 13 [2,1,7,0,6,0,4,11,5,9] [12] [] t198057 = true := by
  decide +kernel
def t198056 : CertTree := (.conflictDup 4 6 7 9)
theorem t198056_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,4,12,5,9] [] [] t198056 = true := by
  decide +kernel
def t198055 : CertTree := (.dual 5 [(1,p 0x2a4a0e)] [])
theorem t198055_ok : checkTreeNode 11 72 13 [2,1,7,12,6,11,4,0,5,9] [] [] t198055 = true := by
  decide +kernel
def t198054 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t198054_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,4,0,5,9] [12] [] t198054 = true := by
  decide +kernel
def t170222 : CertTree := (.advance 8 10 t198068)
theorem t170222_ok : checkTreeNode 11 72 12 [2,1,0,9,8,0,4,6,5,7] [] [] t170222 = true := by
  dsimp only [t170222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198068_ok]
  decide +kernel
def t170221 : CertTree := (.advance 8 10 t198067)
theorem t170221_ok : checkTreeNode 11 72 12 [2,1,0,8,9,0,4,6,5,7] [] [] t170221 = true := by
  dsimp only [t170221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198067_ok]
  decide +kernel
def t170220 : CertTree := (.branch false t198064 [(2,t198065),(5,t198066)])
theorem t170220_ok : checkTreeNode 11 72 12 [2,1,0,9,7,0,4,6,5,8] [] [] t170220 = true := by
  dsimp only [t170220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198064_ok,t198065_ok,t198066_ok]
  decide +kernel
def t170219 : CertTree := (.branch false t198061 [(2,t198062),(5,t198063)])
theorem t170219_ok : checkTreeNode 11 72 12 [2,1,0,7,9,0,4,6,5,8] [] [] t170219 = true := by
  dsimp only [t170219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198061_ok,t198062_ok,t198063_ok]
  decide +kernel
def t170218 : CertTree := (.conflictDup 3 6 7 10)
theorem t170218_ok : checkTreeNode 11 72 12 [2,1,0,9,8,6,4,11,5,7] [] [] t170218 = true := by
  decide +kernel
def t170217 : CertTree := (.conflictDup 1 3 8 10)
theorem t170217_ok : checkTreeNode 11 72 12 [2,1,11,9,8,6,4,0,5,7] [] [] t170217 = true := by
  decide +kernel
def t170216 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170216_ok : checkTreeNode 11 72 12 [2,1,0,9,8,6,4,0,5,7] [11] [] t170216 = true := by
  decide +kernel
def t170215 : CertTree := (.conflictDup 3 6 7 10)
theorem t170215_ok : checkTreeNode 11 72 12 [2,1,0,8,9,6,4,11,5,7] [] [] t170215 = true := by
  decide +kernel
def t170214 : CertTree := (.conflictDup 1 3 8 10)
theorem t170214_ok : checkTreeNode 11 72 12 [2,1,11,8,9,6,4,0,5,7] [] [] t170214 = true := by
  decide +kernel
def t170213 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170213_ok : checkTreeNode 11 72 12 [2,1,0,8,9,6,4,0,5,7] [11] [] t170213 = true := by
  decide +kernel
def t170212 : CertTree := (.conflictDup 3 5 7 9)
theorem t170212_ok : checkTreeNode 11 72 12 [2,1,0,7,9,6,4,11,5,8] [] [] t170212 = true := by
  decide +kernel
def t170211 : CertTree := (.conflictDup 1 4 4 7)
theorem t170211_ok : checkTreeNode 11 72 12 [2,1,11,7,9,6,4,0,5,8] [] [] t170211 = true := by
  decide +kernel
def t170210 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170210_ok : checkTreeNode 11 72 12 [2,1,0,7,9,6,4,0,5,8] [11] [] t170210 = true := by
  decide +kernel
def t170209 : CertTree := (.advance 8 10 t198060)
theorem t170209_ok : checkTreeNode 11 72 12 [2,1,8,0,6,10,4,0,5,7] [] [] t170209 = true := by
  dsimp only [t170209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198060_ok]
  decide +kernel
def t170208 : CertTree := (.branch false t198057 [(3,t198058),(5,t198059)])
theorem t170208_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,4,11,5,9] [] [] t170208 = true := by
  dsimp only [t170208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198057_ok,t198058_ok,t198059_ok]
  decide +kernel
def t170207 : CertTree := (.branch false t198054 [(3,t198055),(7,t198056)])
theorem t170207_ok : checkTreeNode 11 72 12 [2,1,7,0,6,11,4,0,5,9] [] [] t170207 = true := by
  dsimp only [t170207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198054_ok,t198055_ok,t198056_ok]
  decide +kernel
def t170206 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t170206_ok : checkTreeNode 11 72 12 [2,1,7,11,6,0,4,0,5,9] [] [] t170206 = true := by
  decide +kernel
def t170205 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t170205_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,4,0,5,9] [11] [] t170205 = true := by
  decide +kernel
def t133954 : CertTree := (.advance 7 9 t170222)
theorem t133954_ok : checkTreeNode 11 72 11 [2,1,0,9,8,0,4,6,5,7] [] [] t133954 = true := by
  dsimp only [t133954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170222_ok]
  decide +kernel
def t133953 : CertTree := (.advance 7 9 t170221)
theorem t133953_ok : checkTreeNode 11 72 11 [2,1,0,8,9,0,4,6,5,7] [] [] t133953 = true := by
  dsimp only [t133953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170221_ok]
  decide +kernel
def t133952 : CertTree := (.advance 7 9 t170220)
theorem t133952_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,4,6,5,8] [] [] t133952 = true := by
  dsimp only [t133952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170220_ok]
  decide +kernel
def t133951 : CertTree := (.advance 7 9 t170219)
theorem t133951_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,4,6,5,8] [] [] t133951 = true := by
  dsimp only [t133951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170219_ok]
  decide +kernel
def t133950 : CertTree := (.branch false t170216 [(2,t170217),(7,t170218)])
theorem t133950_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,4,0,5,7] [] [] t133950 = true := by
  dsimp only [t133950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170216_ok,t170217_ok,t170218_ok]
  decide +kernel
def t133949 : CertTree := (.branch false t170213 [(2,t170214),(7,t170215)])
theorem t133949_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,4,0,5,7] [] [] t133949 = true := by
  dsimp only [t133949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170213_ok,t170214_ok,t170215_ok]
  decide +kernel
def t133948 : CertTree := (.branch false t170210 [(2,t170211),(7,t170212)])
theorem t133948_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,4,0,5,8] [] [] t133948 = true := by
  dsimp only [t133948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170210_ok,t170211_ok,t170212_ok]
  decide +kernel
def t133947 : CertTree := (.conflictDup 4 6 7 9)
theorem t133947_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,4,10,5,7] [] [] t133947 = true := by
  decide +kernel
def t133946 : CertTree := (.conflictDup 0 3 5 7)
theorem t133946_ok : checkTreeNode 11 72 11 [2,1,10,8,6,9,4,0,5,7] [] [] t133946 = true := by
  decide +kernel
def t133945 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133945_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,4,0,5,7] [10] [] t133945 = true := by
  decide +kernel
def t133944 : CertTree := (.dual 2 [(2,p 0x63182108)] [])
theorem t133944_ok : checkTreeNode 11 72 11 [2,1,8,0,6,0,4,10,5,7] [] [] t133944 = true := by
  decide +kernel
def t133943 : CertTree := (.advance 0 3 t170209)
theorem t133943_ok : checkTreeNode 11 72 11 [2,1,8,0,6,10,4,0,5,7] [] [] t133943 = true := by
  dsimp only [t133943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170209_ok]
  decide +kernel
def t133942 : CertTree := (.dual 16 [(1,p 0x2a520e3c73143188),(2,p 0x1525071e398a),(3,p 0x318c)] [])
theorem t133942_ok : checkTreeNode 11 72 11 [2,1,8,10,6,0,4,0,5,7] [] [] t133942 = true := by
  decide +kernel
def t133941 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t133941_ok : checkTreeNode 11 72 11 [2,1,8,0,6,0,4,0,5,7] [10] [] t133941 = true := by
  decide +kernel
def t133940 : CertTree := (.conflictDup 4 7 7 10)
theorem t133940_ok : checkTreeNode 11 72 11 [2,1,0,9,6,10,4,7,5,8] [] [] t133940 = true := by
  decide +kernel
def t133939 : CertTree := (.conflictDup 0 3 8 10)
theorem t133939_ok : checkTreeNode 11 72 11 [2,1,10,9,6,0,4,7,5,8] [] [] t133939 = true := by
  decide +kernel
def t133938 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133938_ok : checkTreeNode 11 72 11 [2,1,0,9,6,0,4,7,5,8] [10] [] t133938 = true := by
  decide +kernel
def t133937 : CertTree := (.branch false t170205 [(3,t170206),(5,t170207),(7,t170208)])
theorem t133937_ok : checkTreeNode 11 72 11 [2,1,7,0,6,0,4,0,5,9] [] [] t133937 = true := by
  dsimp only [t133937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170205_ok,t170206_ok,t170207_ok,t170208_ok]
  decide +kernel
def t133936 : CertTree := (.conflictDup 3 5 6 8)
theorem t133936_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,4,10,5,7] [] [] t133936 = true := by
  decide +kernel
def t133935 : CertTree := (.conflictDup 0 3 5 7)
theorem t133935_ok : checkTreeNode 11 72 11 [2,1,10,6,8,9,4,0,5,7] [] [] t133935 = true := by
  decide +kernel
def t133934 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133934_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,4,0,5,7] [10] [] t133934 = true := by
  decide +kernel
def t133933 : CertTree := (.dual 13 [(1,p 0x2c418820c2),(1,p 0x24418820c2)] [])
theorem t133933_ok : checkTreeNode 11 72 11 [2,1,0,6,9,10,4,7,5,8] [] [] t133933 = true := by
  decide +kernel
def t133932 : CertTree := (.conflictDup 0 3 8 10)
theorem t133932_ok : checkTreeNode 11 72 11 [2,1,10,6,9,0,4,7,5,8] [] [] t133932 = true := by
  decide +kernel
def t133931 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133931_ok : checkTreeNode 11 72 11 [2,1,0,6,9,0,4,7,5,8] [10] [] t133931 = true := by
  decide +kernel
def t133930 : CertTree := (.conflictDup 3 5 7 9)
theorem t133930_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,4,10,5,8] [] [] t133930 = true := by
  decide +kernel
def t133929 : CertTree := (.conflictDup 0 3 8 10)
theorem t133929_ok : checkTreeNode 11 72 11 [2,1,10,6,9,7,4,0,5,8] [] [] t133929 = true := by
  decide +kernel
def t133928 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133928_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,4,0,5,8] [10] [] t133928 = true := by
  decide +kernel
def t133770 : CertTree := (.conflictDup 3 5 5 8)
theorem t133770_ok : checkTreeNode 11 72 11 [2,1,0,9,10,4,8,7,6,5] [] [] t133770 = true := by
  decide +kernel
def t133769 : CertTree := (.conflictDup 1 3 8 10)
theorem t133769_ok : checkTreeNode 11 72 11 [2,1,10,9,0,4,8,7,6,5] [] [] t133769 = true := by
  decide +kernel
def t133768 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133768_ok : checkTreeNode 11 72 11 [2,1,0,9,0,4,8,7,6,5] [10] [] t133768 = true := by
  decide +kernel
def t133767 : CertTree := (.conflictDup 3 5 6 8)
theorem t133767_ok : checkTreeNode 11 72 11 [2,1,0,9,8,4,10,7,6,5] [] [] t133767 = true := by
  decide +kernel
def t133766 : CertTree := (.conflictDup 1 3 8 10)
theorem t133766_ok : checkTreeNode 11 72 11 [2,1,10,9,8,4,0,7,6,5] [] [] t133766 = true := by
  decide +kernel
def t133765 : CertTree := (.dual 10006 [(556,p 0xa94730a39441c834618830c2),(1111,p 0x1e39cc1c318818c2)] [])
theorem t133765_ok : checkTreeNode 11 72 11 [2,1,0,9,8,4,0,7,6,5] [10] [] t133765 = true := by
  decide +kernel
def t133764 : CertTree := (.conflictDup 4 6 7 9)
theorem t133764_ok : checkTreeNode 11 72 11 [2,1,0,7,10,4,9,8,6,5] [] [] t133764 = true := by
  decide +kernel
def t133763 : CertTree := (.conflictDup 1 3 8 10)
theorem t133763_ok : checkTreeNode 11 72 11 [2,1,10,7,0,4,9,8,6,5] [] [] t133763 = true := by
  decide +kernel
def t133762 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133762_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,9,8,6,5] [10] [] t133762 = true := by
  decide +kernel
def t133761 : CertTree := (.conflictDup 5 7 7 9)
theorem t133761_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,10,8,6,5] [] [] t133761 = true := by
  decide +kernel
def t133760 : CertTree := (.conflictDup 1 3 8 10)
theorem t133760_ok : checkTreeNode 11 72 11 [2,1,10,7,9,4,0,8,6,5] [] [] t133760 = true := by
  decide +kernel
def t133759 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t133759_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,0,8,6,5] [10] [] t133759 = true := by
  decide +kernel
def t133758 : CertTree := (.conflictDup 3 5 6 8)
theorem t133758_ok : checkTreeNode 11 72 11 [2,1,0,7,10,4,8,9,6,5] [] [] t133758 = true := by
  decide +kernel
def t133757 : CertTree := (.conflictDup 1 3 8 10)
theorem t133757_ok : checkTreeNode 11 72 11 [2,1,10,7,0,4,8,9,6,5] [] [] t133757 = true := by
  decide +kernel
def t133756 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133756_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,8,9,6,5] [10] [] t133756 = true := by
  decide +kernel
def t133755 : CertTree := (.conflictDup 4 7 7 10)
theorem t133755_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,8,10,6,5] [] [] t133755 = true := by
  decide +kernel
def t133754 : CertTree := (.conflictDup 1 3 8 10)
theorem t133754_ok : checkTreeNode 11 72 11 [2,1,10,7,9,4,8,0,6,5] [] [] t133754 = true := by
  decide +kernel
def t133753 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133753_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,8,0,6,5] [10] [] t133753 = true := by
  decide +kernel
def t133752 : CertTree := (.conflictDup 4 7 7 10)
theorem t133752_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,9,10,6,5] [] [] t133752 = true := by
  decide +kernel
def t133751 : CertTree := (.conflictDup 1 3 8 10)
theorem t133751_ok : checkTreeNode 11 72 11 [2,1,10,7,8,4,9,0,6,5] [] [] t133751 = true := by
  decide +kernel
def t133750 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133750_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,9,0,6,5] [10] [] t133750 = true := by
  decide +kernel
def t94598 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t94598_ok : checkTreeNode 11 72 10 [2,1,0,0,8,9,4,6,5,7] [] [] t94598 = true := by
  decide +kernel
def t94597 : CertTree := (.advance 6 8 t133954)
theorem t94597_ok : checkTreeNode 11 72 10 [2,1,0,9,8,0,4,6,5,7] [] [] t94597 = true := by
  dsimp only [t94597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133954_ok]
  decide +kernel
def t94596 : CertTree := (.conflictDup 0 3 8 10)
theorem t94596_ok : checkTreeNode 11 72 10 [2,1,9,0,8,0,4,6,5,7] [] [] t94596 = true := by
  decide +kernel
def t94595 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94595_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,4,6,5,7] [9] [] t94595 = true := by
  decide +kernel
def t94594 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94594_ok : checkTreeNode 11 72 10 [2,1,0,8,0,9,4,6,5,7] [] [] t94594 = true := by
  decide +kernel
def t94593 : CertTree := (.advance 6 8 t133953)
theorem t94593_ok : checkTreeNode 11 72 10 [2,1,0,8,9,0,4,6,5,7] [] [] t94593 = true := by
  dsimp only [t94593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133953_ok]
  decide +kernel
def t94592 : CertTree := (.conflictDup 0 3 8 10)
theorem t94592_ok : checkTreeNode 11 72 10 [2,1,9,8,0,0,4,6,5,7] [] [] t94592 = true := by
  decide +kernel
def t94591 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94591_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,4,6,5,7] [9] [] t94591 = true := by
  decide +kernel
def t94590 : CertTree := (.conflictDup 5 7 8 10)
theorem t94590_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,4,6,5,8] [] [] t94590 = true := by
  decide +kernel
def t94589 : CertTree := (.advance 6 8 t133952)
theorem t94589_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,4,6,5,8] [] [] t94589 = true := by
  dsimp only [t94589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133952_ok]
  decide +kernel
def t94588 : CertTree := (.conflictDup 1 3 6 8)
theorem t94588_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,4,6,5,8] [] [] t94588 = true := by
  decide +kernel
def t94587 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94587_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,4,6,5,8] [9] [] t94587 = true := by
  decide +kernel
def t94586 : CertTree := (.conflictDup 5 7 8 10)
theorem t94586_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,4,6,5,8] [] [] t94586 = true := by
  decide +kernel
def t94585 : CertTree := (.advance 6 8 t133951)
theorem t94585_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,4,6,5,8] [] [] t94585 = true := by
  dsimp only [t94585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133951_ok]
  decide +kernel
def t94584 : CertTree := (.conflictDup 0 4 7 10)
theorem t94584_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,4,6,5,8] [] [] t94584 = true := by
  decide +kernel
def t94583 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94583_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,4,6,5,8] [9] [] t94583 = true := by
  decide +kernel
def t94582 : CertTree := (.conflictDup 4 6 7 9)
theorem t94582_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,4,9,5,7] [] [] t94582 = true := by
  decide +kernel
def t94581 : CertTree := (.advance 5 7 t133950)
theorem t94581_ok : checkTreeNode 11 72 10 [2,1,0,9,8,6,4,0,5,7] [] [] t94581 = true := by
  dsimp only [t94581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133950_ok]
  decide +kernel
def t94580 : CertTree := (.conflictDup 0 3 8 10)
theorem t94580_ok : checkTreeNode 11 72 10 [2,1,9,0,8,6,4,0,5,7] [] [] t94580 = true := by
  decide +kernel
def t94579 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94579_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,4,0,5,7] [9] [] t94579 = true := by
  decide +kernel
def t94578 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94578_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,4,9,5,7] [] [] t94578 = true := by
  decide +kernel
def t94577 : CertTree := (.advance 5 7 t133949)
theorem t94577_ok : checkTreeNode 11 72 10 [2,1,0,8,9,6,4,0,5,7] [] [] t94577 = true := by
  dsimp only [t94577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133949_ok]
  decide +kernel
def t94576 : CertTree := (.conflictDup 0 3 8 10)
theorem t94576_ok : checkTreeNode 11 72 10 [2,1,9,8,0,6,4,0,5,7] [] [] t94576 = true := by
  decide +kernel
def t94575 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94575_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,4,0,5,7] [9] [] t94575 = true := by
  decide +kernel
def t94574 : CertTree := (.conflictDup 6 8 8 10)
theorem t94574_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,4,9,5,8] [] [] t94574 = true := by
  decide +kernel
def t94573 : CertTree := (.advance 5 7 t133948)
theorem t94573_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,4,0,5,8] [] [] t94573 = true := by
  dsimp only [t94573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133948_ok]
  decide +kernel
def t94572 : CertTree := (.conflictDup 1 3 5 7)
theorem t94572_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,4,0,5,8] [] [] t94572 = true := by
  decide +kernel
def t94571 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94571_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,4,0,5,8] [9] [] t94571 = true := by
  decide +kernel
def t94570 : CertTree := (.conflictDup 3 5 7 9)
theorem t94570_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,4,9,5,7] [] [] t94570 = true := by
  decide +kernel
def t94569 : CertTree := (.branch false t133945 [(2,t133946),(7,t133947)])
theorem t94569_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,4,0,5,7] [] [] t94569 = true := by
  dsimp only [t94569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133945_ok,t133946_ok,t133947_ok]
  decide +kernel
def t94568 : CertTree := (.conflictDup 0 3 8 10)
theorem t94568_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,4,0,5,7] [] [] t94568 = true := by
  decide +kernel
def t94567 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t94567_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,4,0,5,7] [9] [] t94567 = true := by
  decide +kernel
def t94566 : CertTree := (.branch false t133941 [(3,t133942),(5,t133943),(7,t133944)])
theorem t94566_ok : checkTreeNode 11 72 10 [2,1,8,0,6,0,4,0,5,7] [] [] t94566 = true := by
  dsimp only [t94566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133941_ok,t133942_ok,t133943_ok,t133944_ok]
  decide +kernel
def t94565 : CertTree := (.conflictDup 5 7 8 10)
theorem t94565_ok : checkTreeNode 11 72 10 [2,1,0,0,6,9,4,7,5,8] [] [] t94565 = true := by
  decide +kernel
def t94564 : CertTree := (.branch false t133938 [(2,t133939),(5,t133940)])
theorem t94564_ok : checkTreeNode 11 72 10 [2,1,0,9,6,0,4,7,5,8] [] [] t94564 = true := by
  dsimp only [t94564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133938_ok,t133939_ok,t133940_ok]
  decide +kernel
def t94563 : CertTree := (.conflictDup 0 3 7 9)
theorem t94563_ok : checkTreeNode 11 72 10 [2,1,9,0,6,0,4,7,5,8] [] [] t94563 = true := by
  decide +kernel
def t94562 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94562_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,4,7,5,8] [9] [] t94562 = true := by
  decide +kernel
def t94561 : CertTree := (.advance 0 3 t133937)
theorem t94561_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,4,0,5,9] [] [] t94561 = true := by
  dsimp only [t94561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133937_ok]
  decide +kernel
def t94560 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831468a41852082902),(1111,p 0xa528318c),(4445,p 0x5294)] [])
theorem t94560_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,4,9,5,0] [] [] t94560 = true := by
  decide +kernel
def t94559 : CertTree := (.dual 16 [(1,p 0xa94a495290712830941478c41862082902),(2,p 0x2a52924c841c2908),(8,p 0x5294)] [])
theorem t94559_ok : checkTreeNode 11 72 10 [2,1,7,0,6,9,4,0,5,0] [] [] t94559 = true := by
  decide +kernel
def t94558 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t94558_ok : checkTreeNode 11 72 10 [2,1,7,9,6,0,4,0,5,0] [] [] t94558 = true := by
  decide +kernel
def t94557 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t94557_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,4,0,5,0] [9] [] t94557 = true := by
  decide +kernel
def t94556 : CertTree := (.conflictDup 3 5 7 9)
theorem t94556_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,4,9,5,7] [] [] t94556 = true := by
  decide +kernel
def t94555 : CertTree := (.branch false t133934 [(2,t133935),(7,t133936)])
theorem t94555_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,4,0,5,7] [] [] t94555 = true := by
  dsimp only [t94555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133934_ok,t133935_ok,t133936_ok]
  decide +kernel
def t94554 : CertTree := (.conflictDup 0 3 8 10)
theorem t94554_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,4,0,5,7] [] [] t94554 = true := by
  decide +kernel
def t94553 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t94553_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,4,0,5,7] [9] [] t94553 = true := by
  decide +kernel
def t94552 : CertTree := (.conflictDup 5 7 8 10)
theorem t94552_ok : checkTreeNode 11 72 10 [2,1,0,6,0,9,4,7,5,8] [] [] t94552 = true := by
  decide +kernel
def t94551 : CertTree := (.branch false t133931 [(2,t133932),(5,t133933)])
theorem t94551_ok : checkTreeNode 11 72 10 [2,1,0,6,9,0,4,7,5,8] [] [] t94551 = true := by
  dsimp only [t94551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133931_ok,t133932_ok,t133933_ok]
  decide +kernel
def t94550 : CertTree := (.conflictDup 0 3 7 9)
theorem t94550_ok : checkTreeNode 11 72 10 [2,1,9,6,0,0,4,7,5,8] [] [] t94550 = true := by
  decide +kernel
def t94549 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94549_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,4,7,5,8] [9] [] t94549 = true := by
  decide +kernel
def t94548 : CertTree := (.conflictDup 6 8 8 10)
theorem t94548_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,4,9,5,8] [] [] t94548 = true := by
  decide +kernel
def t94547 : CertTree := (.branch false t133928 [(2,t133929),(7,t133930)])
theorem t94547_ok : checkTreeNode 11 72 10 [2,1,0,6,9,7,4,0,5,8] [] [] t94547 = true := by
  dsimp only [t94547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133928_ok,t133929_ok,t133930_ok]
  decide +kernel
def t94546 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t94546_ok : checkTreeNode 11 72 10 [2,1,9,6,0,7,4,0,5,8] [] [] t94546 = true := by
  decide +kernel
def t94545 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94545_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,4,0,5,8] [9] [] t94545 = true := by
  decide +kernel
def t94391 : CertTree := (.conflictDup 4 6 7 9)
theorem t94391_ok : checkTreeNode 11 72 10 [2,1,0,0,9,4,8,7,6,5] [] [] t94391 = true := by
  decide +kernel
def t94390 : CertTree := (.branch false t133768 [(2,t133769),(4,t133770)])
theorem t94390_ok : checkTreeNode 11 72 10 [2,1,0,9,0,4,8,7,6,5] [] [] t94390 = true := by
  dsimp only [t94390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133768_ok,t133769_ok,t133770_ok]
  decide +kernel
def t94389 : CertTree := (.conflictDup 0 3 5 7)
theorem t94389_ok : checkTreeNode 11 72 10 [2,1,9,0,0,4,8,7,6,5] [] [] t94389 = true := by
  decide +kernel
def t94388 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t94388_ok : checkTreeNode 11 72 10 [2,1,0,0,0,4,8,7,6,5] [9] [] t94388 = true := by
  decide +kernel
def t94387 : CertTree := (.conflictDup 5 7 7 9)
theorem t94387_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,9,7,6,5] [] [] t94387 = true := by
  decide +kernel
def t94386 : CertTree := (.branch false t133765 [(2,t133766),(6,t133767)])
theorem t94386_ok : checkTreeNode 11 72 10 [2,1,0,9,8,4,0,7,6,5] [] [] t94386 = true := by
  dsimp only [t94386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133765_ok,t133766_ok,t133767_ok]
  decide +kernel
def t94385 : CertTree := (.conflictDup 0 3 4 6)
theorem t94385_ok : checkTreeNode 11 72 10 [2,1,9,0,8,4,0,7,6,5] [] [] t94385 = true := by
  decide +kernel
def t94384 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94384_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,0,7,6,5] [9] [] t94384 = true := by
  decide +kernel
def t94383 : CertTree := (.conflictDup 5 7 7 9)
theorem t94383_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,9,7,6,5] [] [] t94383 = true := by
  decide +kernel
def t94382 : CertTree := (.conflictDup 4 6 7 9)
theorem t94382_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,0,7,6,5] [] [] t94382 = true := by
  decide +kernel
def t94381 : CertTree := (.conflictDup 1 4 7 10)
theorem t94381_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,0,7,6,5] [] [] t94381 = true := by
  decide +kernel
def t94380 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94380_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,0,7,6,5] [9] [] t94380 = true := by
  decide +kernel
def t94379 : CertTree := (.branch false t133762 [(2,t133763),(4,t133764)])
theorem t94379_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,9,8,6,5] [] [] t94379 = true := by
  dsimp only [t94379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133762_ok,t133763_ok,t133764_ok]
  decide +kernel
def t94378 : CertTree := (.branch false t133759 [(2,t133760),(6,t133761)])
theorem t94378_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,0,8,6,5] [] [] t94378 = true := by
  dsimp only [t94378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133759_ok,t133760_ok,t133761_ok]
  decide +kernel
def t94377 : CertTree := (.conflictDup 0 4 7 10)
theorem t94377_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,0,8,6,5] [] [] t94377 = true := by
  decide +kernel
def t94376 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94376_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,0,8,6,5] [9] [] t94376 = true := by
  decide +kernel
def t94375 : CertTree := (.branch false t133756 [(2,t133757),(4,t133758)])
theorem t94375_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,8,9,6,5] [] [] t94375 = true := by
  dsimp only [t94375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133756_ok,t133757_ok,t133758_ok]
  decide +kernel
def t94374 : CertTree := (.branch false t133753 [(2,t133754),(7,t133755)])
theorem t94374_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,8,0,6,5] [] [] t94374 = true := by
  dsimp only [t94374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133753_ok,t133754_ok,t133755_ok]
  decide +kernel
def t94373 : CertTree := (.conflictDup 0 3 5 7)
theorem t94373_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,8,0,6,5] [] [] t94373 = true := by
  decide +kernel
def t94372 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t94372_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,8,0,6,5] [9] [] t94372 = true := by
  decide +kernel
def t94371 : CertTree := (.conflictDup 3 5 7 9)
theorem t94371_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,9,6,5] [] [] t94371 = true := by
  decide +kernel
def t94370 : CertTree := (.branch false t133750 [(2,t133751),(7,t133752)])
theorem t94370_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,9,0,6,5] [] [] t94370 = true := by
  dsimp only [t94370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133750_ok,t133751_ok,t133752_ok]
  decide +kernel
def t94369 : CertTree := (.conflictDup 0 3 4 6)
theorem t94369_ok : checkTreeNode 11 72 10 [2,1,9,7,8,4,0,0,6,5] [] [] t94369 = true := by
  decide +kernel
def t94368 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t94368_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,0,6,5] [9] [] t94368 = true := by
  decide +kernel
def t57624 : CertTree := (.conflictDup 5 7 8 10)
theorem t57624_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,4,6,5,7] [] [] t57624 = true := by
  decide +kernel
def t57623 : CertTree := (.branch false t94595 [(2,t94596),(3,t94597),(5,t94598)])
theorem t57623_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,4,6,5,7] [] [] t57623 = true := by
  dsimp only [t57623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94595_ok,t94596_ok,t94597_ok,t94598_ok]
  decide +kernel
def t57622 : CertTree := (.branch false t94591 [(2,t94592),(4,t94593),(5,t94594)])
theorem t57622_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,4,6,5,7] [] [] t57622 = true := by
  dsimp only [t57622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94591_ok,t94592_ok,t94593_ok,t94594_ok]
  decide +kernel
def t57621 : CertTree := (.conflictDup 0 3 7 9)
theorem t57621_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,4,6,5,7] [] [] t57621 = true := by
  decide +kernel
def t57620 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t57620_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,4,6,5,7] [8] [] t57620 = true := by
  decide +kernel
def t57619 : CertTree := (.branch false t94587 [(2,t94588),(3,t94589),(5,t94590)])
theorem t57619_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,6,5,8] [] [] t57619 = true := by
  dsimp only [t57619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94587_ok,t94588_ok,t94589_ok,t94590_ok]
  decide +kernel
def t57618 : CertTree := (.conflictDup 4 6 6 9)
theorem t57618_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,4,6,5,0] [] [] t57618 = true := by
  decide +kernel
def t57617 : CertTree := (.conflictDup 3 5 6 9)
theorem t57617_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,4,6,5,0] [] [] t57617 = true := by
  decide +kernel
def t57616 : CertTree := (.conflictDup 0 3 7 9)
theorem t57616_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,4,6,5,0] [] [] t57616 = true := by
  decide +kernel
def t57615 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57615_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,6,5,0] [8] [] t57615 = true := by
  decide +kernel
def t57614 : CertTree := (.branch false t94583 [(2,t94584),(4,t94585),(5,t94586)])
theorem t57614_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,6,5,8] [] [] t57614 = true := by
  dsimp only [t57614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94583_ok,t94584_ok,t94585_ok,t94586_ok]
  decide +kernel
def t57613 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57613_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,4,6,5,0] [] [] t57613 = true := by
  decide +kernel
def t57612 : CertTree := (.conflictDup 3 5 6 9)
theorem t57612_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,4,6,5,0] [] [] t57612 = true := by
  decide +kernel
def t57611 : CertTree := (.conflictDup 0 3 7 9)
theorem t57611_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,4,6,5,0] [] [] t57611 = true := by
  decide +kernel
def t57610 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t57610_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,6,5,0] [8] [] t57610 = true := by
  decide +kernel
def t57609 : CertTree := (.conflictDup 6 8 8 10)
theorem t57609_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,4,8,5,7] [] [] t57609 = true := by
  decide +kernel
def t57608 : CertTree := (.branch false t94579 [(2,t94580),(3,t94581),(7,t94582)])
theorem t57608_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,4,0,5,7] [] [] t57608 = true := by
  dsimp only [t57608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94579_ok,t94580_ok,t94581_ok,t94582_ok]
  decide +kernel
def t57607 : CertTree := (.branch false t94575 [(2,t94576),(4,t94577),(7,t94578)])
theorem t57607_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,4,0,5,7] [] [] t57607 = true := by
  dsimp only [t57607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94575_ok,t94576_ok,t94577_ok,t94578_ok]
  decide +kernel
def t57606 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t57606_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,4,0,5,7] [] [] t57606 = true := by
  decide +kernel
def t57605 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t57605_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,4,0,5,7] [8] [] t57605 = true := by
  decide +kernel
def t57604 : CertTree := (.conflictDup 4 6 8 10)
theorem t57604_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,4,0,5,8] [] [] t57604 = true := by
  decide +kernel
def t57603 : CertTree := (.conflictDup 4 6 7 9)
theorem t57603_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,4,8,5,0] [] [] t57603 = true := by
  decide +kernel
def t57602 : CertTree := (.dual 5001 [(128,p 0xa94a495290714830941442083c718838c2),(385,p 0x54a524a948389418420a2c518820c2)] [])
theorem t57602_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,4,0,5,0] [] [] t57602 = true := by
  decide +kernel
def t57601 : CertTree := (.dual 10005 [(556,p 0xa94a495290714830841478e41862082102),(1111,p 0x2a52924c841c420c24420c2104),(4444,p 0x5294)] [])
theorem t57601_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,4,0,5,0] [] [] t57601 = true := by
  decide +kernel
def t57600 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57600_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,4,0,5,0] [8] [] t57600 = true := by
  decide +kernel
def t57599 : CertTree := (.branch false t94571 [(2,t94572),(4,t94573),(7,t94574)])
theorem t57599_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,4,0,5,8] [] [] t57599 = true := by
  dsimp only [t57599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94571_ok,t94572_ok,t94573_ok,t94574_ok]
  decide +kernel
def t57598 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57598_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,4,8,5,0] [] [] t57598 = true := by
  decide +kernel
def t57597 : CertTree := (.dual 5001 [(128,p 0xa94a495290714830941442083c718838c2),(385,p 0x54a524a948389418420a2c518820c2)] [])
theorem t57597_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,4,0,5,0] [] [] t57597 = true := by
  decide +kernel
def t57596 : CertTree := (.dual 30 [(1,p 0xa94a49529071483111ca40c51852882942),(2,p 0x2a529254a41c420c3c62902946),(2,p 0x2a529229081a2948),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57596_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,4,0,5,0] [] [] t57596 = true := by
  decide +kernel
def t57595 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57595_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,4,0,5,0] [8] [] t57595 = true := by
  decide +kernel
def t57594 : CertTree := (.conflictDup 6 8 8 10)
theorem t57594_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,8,5,7] [] [] t57594 = true := by
  decide +kernel
def t57593 : CertTree := (.conflictDup 5 7 8 10)
theorem t57593_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,4,0,5,7] [] [] t57593 = true := by
  decide +kernel
def t57592 : CertTree := (.branch false t94567 [(2,t94568),(5,t94569),(7,t94570)])
theorem t57592_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,4,0,5,7] [] [] t57592 = true := by
  dsimp only [t57592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94567_ok,t94568_ok,t94569_ok,t94570_ok]
  decide +kernel
def t57591 : CertTree := (.advance 1 3 t94566)
theorem t57591_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,4,0,5,7] [] [] t57591 = true := by
  dsimp only [t57591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94566_ok]
  decide +kernel
def t57590 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t57590_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,0,5,7] [8] [] t57590 = true := by
  decide +kernel
def t57589 : CertTree := (.branch false t94562 [(2,t94563),(3,t94564),(5,t94565)])
theorem t57589_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,7,5,8] [] [] t57589 = true := by
  dsimp only [t57589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94562_ok,t94563_ok,t94564_ok,t94565_ok]
  decide +kernel
def t57588 : CertTree := (.conflictDup 5 7 7 9)
theorem t57588_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,4,7,5,0] [] [] t57588 = true := by
  decide +kernel
def t57587 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t57587_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,4,7,5,0] [] [] t57587 = true := by
  decide +kernel
def t57586 : CertTree := (.conflictDup 0 3 6 8)
theorem t57586_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,4,7,5,0] [] [] t57586 = true := by
  decide +kernel
def t57585 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57585_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,7,5,0] [8] [] t57585 = true := by
  decide +kernel
def t57584 : CertTree := (.conflictDup 4 6 8 10)
theorem t57584_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,4,0,5,8] [] [] t57584 = true := by
  decide +kernel
def t57583 : CertTree := (.conflictDup 4 6 7 9)
theorem t57583_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,4,8,5,0] [] [] t57583 = true := by
  decide +kernel
def t57582 : CertTree := (.dual 9999 [(417,p 0xa94a495290714830a4144a083c718838c2),(416,p 0x54a524a9483894184a0a2c518828c2)] [])
theorem t57582_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,4,0,5,0] [] [] t57582 = true := by
  decide +kernel
def t57581 : CertTree := (.conflictDup 0 3 5 7)
theorem t57581_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,4,0,5,0] [] [] t57581 = true := by
  decide +kernel
def t57580 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57580_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,4,0,5,0] [8] [] t57580 = true := by
  decide +kernel
def t57579 : CertTree := (.conflictDup 3 5 8 10)
theorem t57579_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,4,0,5,8] [] [] t57579 = true := by
  decide +kernel
def t57578 : CertTree := (.conflictDup 3 5 7 9)
theorem t57578_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,4,8,5,0] [] [] t57578 = true := by
  decide +kernel
def t57577 : CertTree := (.dual 17 [(1,p 0x54a524a948389418420a2c518828c2),(1,p 0x2a529254a41c4a0c2c518820c2)] [])
theorem t57577_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,4,0,5,0] [] [] t57577 = true := by
  decide +kernel
def t57576 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t57576_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,4,0,5,0] [] [] t57576 = true := by
  decide +kernel
def t57575 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t57575_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,4,0,5,0] [8] [] t57575 = true := by
  decide +kernel
def t57574 : CertTree := (.branch false t94557 [(3,t94558),(5,t94559),(7,t94560),(9,t94561)])
theorem t57574_ok : checkTreeNode 11 72 9 [2,1,7,0,6,0,4,0,5,0] [] [] t57574 = true := by
  dsimp only [t57574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94557_ok,t94558_ok,t94559_ok,t94560_ok,t94561_ok]
  decide +kernel
def t57573 : CertTree := (.conflictDup 6 8 8 10)
theorem t57573_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,8,5,7] [] [] t57573 = true := by
  decide +kernel
def t57572 : CertTree := (.conflictDup 5 7 8 10)
theorem t57572_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,4,0,5,7] [] [] t57572 = true := by
  decide +kernel
def t57571 : CertTree := (.branch false t94553 [(2,t94554),(5,t94555),(7,t94556)])
theorem t57571_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,4,0,5,7] [] [] t57571 = true := by
  dsimp only [t57571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94553_ok,t94554_ok,t94555_ok,t94556_ok]
  decide +kernel
def t57570 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t57570_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,4,0,5,7] [] [] t57570 = true := by
  decide +kernel
def t57569 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t57569_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,0,5,7] [8] [] t57569 = true := by
  decide +kernel
def t57568 : CertTree := (.branch false t94549 [(2,t94550),(4,t94551),(5,t94552)])
theorem t57568_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,7,5,8] [] [] t57568 = true := by
  dsimp only [t57568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94549_ok,t94550_ok,t94551_ok,t94552_ok]
  decide +kernel
def t57567 : CertTree := (.conflictDup 5 7 7 9)
theorem t57567_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,4,7,5,0] [] [] t57567 = true := by
  decide +kernel
def t57566 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t57566_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,4,7,5,0] [] [] t57566 = true := by
  decide +kernel
def t57565 : CertTree := (.conflictDup 0 3 6 8)
theorem t57565_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,4,7,5,0] [] [] t57565 = true := by
  decide +kernel
def t57564 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t57564_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,7,5,0] [8] [] t57564 = true := by
  decide +kernel
def t57563 : CertTree := (.branch false t94545 [(2,t94546),(4,t94547),(7,t94548)])
theorem t57563_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,4,0,5,8] [] [] t57563 = true := by
  dsimp only [t57563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94545_ok,t94546_ok,t94547_ok,t94548_ok]
  decide +kernel
def t57562 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57562_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,4,8,5,0] [] [] t57562 = true := by
  decide +kernel
def t57561 : CertTree := (.dual 17 [(1,p 0x54a524a948389418420a2c518828c2),(1,p 0x2a529254a41c4a0c2c518820c2)] [])
theorem t57561_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,4,0,5,0] [] [] t57561 = true := by
  decide +kernel
def t57560 : CertTree := (.conflictDup 0 3 5 7)
theorem t57560_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,4,0,5,0] [] [] t57560 = true := by
  decide +kernel
def t57559 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57559_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,4,0,5,0] [8] [] t57559 = true := by
  decide +kernel
def t57558 : CertTree := (.conflictDup 3 5 8 10)
theorem t57558_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,4,0,5,8] [] [] t57558 = true := by
  decide +kernel
def t57557 : CertTree := (.conflictDup 3 5 7 9)
theorem t57557_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,4,8,5,0] [] [] t57557 = true := by
  decide +kernel
def t57556 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t57556_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,4,0,5,0] [] [] t57556 = true := by
  decide +kernel
def t57555 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t57555_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,4,0,5,0] [] [] t57555 = true := by
  decide +kernel
def t57554 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t57554_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,4,0,5,0] [8] [] t57554 = true := by
  decide +kernel
def t57361 : CertTree := (.branch false t94388 [(2,t94389),(3,t94390),(4,t94391)])
theorem t57361_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,8,7,6,5] [] [] t57361 = true := by
  dsimp only [t57361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94388_ok,t94389_ok,t94390_ok,t94391_ok]
  decide +kernel
def t57360 : CertTree := (.branch false t94384 [(2,t94385),(3,t94386),(6,t94387)])
theorem t57360_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,0,7,6,5] [] [] t57360 = true := by
  dsimp only [t57360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94384_ok,t94385_ok,t94386_ok,t94387_ok]
  decide +kernel
def t57359 : CertTree := (.branch false t94380 [(2,t94381),(4,t94382),(6,t94383)])
theorem t57359_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,0,7,6,5] [] [] t57359 = true := by
  dsimp only [t57359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94380_ok,t94381_ok,t94382_ok,t94383_ok]
  decide +kernel
def t57358 : CertTree := (.conflictDup 0 3 8 10)
theorem t57358_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,0,7,6,5] [] [] t57358 = true := by
  decide +kernel
def t57357 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57357_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,0,7,6,5] [8] [] t57357 = true := by
  decide +kernel
def t57356 : CertTree := (.branch false t94376 [(2,t94377),(4,t94378),(6,t94379)])
theorem t57356_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,8,6,5] [] [] t57356 = true := by
  dsimp only [t57356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94376_ok,t94377_ok,t94378_ok,t94379_ok]
  decide +kernel
def t57355 : CertTree := (.branch false t94372 [(2,t94373),(4,t94374),(7,t94375)])
theorem t57355_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,8,0,6,5] [] [] t57355 = true := by
  dsimp only [t57355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94372_ok,t94373_ok,t94374_ok,t94375_ok]
  decide +kernel
def t57354 : CertTree := (.branch false t94368 [(2,t94369),(6,t94370),(7,t94371)])
theorem t57354_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,0,0,6,5] [] [] t57354 = true := by
  dsimp only [t57354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94368_ok,t94369_ok,t94370_ok,t94371_ok]
  decide +kernel
def t57353 : CertTree := (.conflictDup 0 3 8 10)
theorem t57353_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,0,0,6,5] [] [] t57353 = true := by
  decide +kernel
def t57352 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t57352_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,0,6,5] [8] [] t57352 = true := by
  decide +kernel
def t29549 : CertTree := (.branch false t57620 [(2,t57621),(3,t57622),(4,t57623),(5,t57624)])
theorem t29549_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,6,5,7] [] [] t29549 = true := by
  dsimp only [t29549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57620_ok,t57621_ok,t57622_ok,t57623_ok,t57624_ok]
  decide +kernel
def t29548 : CertTree := (.conflictDup 5 7 7 9)
theorem t29548_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,4,6,5,0] [] [] t29548 = true := by
  decide +kernel
def t29547 : CertTree := (.branch false t57615 [(2,t57616),(3,t57617),(5,t57618),(9,t57619)])
theorem t29547_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,4,6,5,0] [] [] t29547 = true := by
  dsimp only [t29547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57615_ok,t57616_ok,t57617_ok,t57618_ok,t57619_ok]
  decide +kernel
def t29546 : CertTree := (.branch false t57610 [(2,t57611),(4,t57612),(5,t57613),(9,t57614)])
theorem t29546_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,4,6,5,0] [] [] t29546 = true := by
  dsimp only [t29546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57610_ok,t57611_ok,t57612_ok,t57613_ok,t57614_ok]
  decide +kernel
def t29545 : CertTree := (.conflictDup 0 3 6 8)
theorem t29545_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,4,6,5,0] [] [] t29545 = true := by
  decide +kernel
def t29544 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f34518828c2),(2,p 0x2a5292294814a3913cd2c418820c2),(2,p 0x15294914a40f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t29544_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,6,5,0] [7] [] t29544 = true := by
  decide +kernel
def t29543 : CertTree := (.branch false t57605 [(2,t57606),(3,t57607),(4,t57608),(7,t57609)])
theorem t29543_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,4,0,5,7] [] [] t29543 = true := by
  dsimp only [t29543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57605_ok,t57606_ok,t57607_ok,t57608_ok,t57609_ok]
  decide +kernel
def t29542 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29542_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,4,7,5,0] [] [] t29542 = true := by
  decide +kernel
def t29541 : CertTree := (.branch false t57600 [(2,t57601),(3,t57602),(7,t57603),(9,t57604)])
theorem t29541_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,4,0,5,0] [] [] t29541 = true := by
  dsimp only [t29541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57600_ok,t57601_ok,t57602_ok,t57603_ok,t57604_ok]
  decide +kernel
def t29540 : CertTree := (.branch false t57595 [(2,t57596),(4,t57597),(7,t57598),(9,t57599)])
theorem t29540_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,4,0,5,0] [] [] t29540 = true := by
  dsimp only [t29540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57595_ok,t57596_ok,t57597_ok,t57598_ok,t57599_ok]
  decide +kernel
def t29539 : CertTree := (.conflictDup 0 3 5 7)
theorem t29539_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,4,0,5,0] [] [] t29539 = true := by
  decide +kernel
def t29538 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t29538_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,4,0,5,0] [7] [] t29538 = true := by
  decide +kernel
def t29537 : CertTree := (.branch false t57590 [(2,t57591),(3,t57592),(5,t57593),(7,t57594)])
theorem t29537_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,0,5,7] [] [] t29537 = true := by
  dsimp only [t29537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57590_ok,t57591_ok,t57592_ok,t57593_ok,t57594_ok]
  decide +kernel
def t29536 : CertTree := (.branch false t57585 [(2,t57586),(3,t57587),(5,t57588),(9,t57589)])
theorem t29536_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,7,5,0] [] [] t29536 = true := by
  dsimp only [t29536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57585_ok,t57586_ok,t57587_ok,t57588_ok,t57589_ok]
  decide +kernel
def t29535 : CertTree := (.branch false t57580 [(2,t57581),(3,t57582),(7,t57583),(9,t57584)])
theorem t29535_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,4,0,5,0] [] [] t29535 = true := by
  dsimp only [t29535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57580_ok,t57581_ok,t57582_ok,t57583_ok,t57584_ok]
  decide +kernel
def t29534 : CertTree := (.branch false t57575 [(2,t57576),(5,t57577),(7,t57578),(9,t57579)])
theorem t29534_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,4,0,5,0] [] [] t29534 = true := by
  dsimp only [t29534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57575_ok,t57576_ok,t57577_ok,t57578_ok,t57579_ok]
  decide +kernel
def t29533 : CertTree := (.advance 1 3 t57574)
theorem t29533_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,4,0,5,0] [] [] t29533 = true := by
  dsimp only [t29533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57574_ok]
  decide +kernel
def t29532 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t29532_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,0,5,0] [7] [] t29532 = true := by
  decide +kernel
def t29531 : CertTree := (.branch false t57569 [(2,t57570),(4,t57571),(5,t57572),(7,t57573)])
theorem t29531_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,0,5,7] [] [] t29531 = true := by
  dsimp only [t29531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57569_ok,t57570_ok,t57571_ok,t57572_ok,t57573_ok]
  decide +kernel
def t29530 : CertTree := (.branch false t57564 [(2,t57565),(4,t57566),(5,t57567),(9,t57568)])
theorem t29530_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,7,5,0] [] [] t29530 = true := by
  dsimp only [t29530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57564_ok,t57565_ok,t57566_ok,t57567_ok,t57568_ok]
  decide +kernel
def t29529 : CertTree := (.branch false t57559 [(2,t57560),(4,t57561),(7,t57562),(9,t57563)])
theorem t29529_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,4,0,5,0] [] [] t29529 = true := by
  dsimp only [t29529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57559_ok,t57560_ok,t57561_ok,t57562_ok,t57563_ok]
  decide +kernel
def t29528 : CertTree := (.branch false t57554 [(2,t57555),(5,t57556),(7,t57557),(9,t57558)])
theorem t29528_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,4,0,5,0] [] [] t29528 = true := by
  dsimp only [t29528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57554_ok,t57555_ok,t57556_ok,t57557_ok,t57558_ok]
  decide +kernel
def t29527 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t29527_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,4,0,5,0] [] [] t29527 = true := by
  decide +kernel
def t29526 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29526_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,0,5,0] [7] [] t29526 = true := by
  decide +kernel
def t29435 : CertTree := (.branch false t57357 [(2,t57358),(3,t57359),(4,t57360),(6,t57361)])
theorem t29435_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,7,6,5] [] [] t29435 = true := by
  dsimp only [t29435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57357_ok,t57358_ok,t57359_ok,t57360_ok,t57361_ok]
  decide +kernel
def t29434 : CertTree := (.conflictDup 5 7 8 10)
theorem t29434_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,7,0,6,5] [] [] t29434 = true := by
  decide +kernel
def t29433 : CertTree := (.conflictDup 4 6 8 10)
theorem t29433_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,0,0,6,5] [] [] t29433 = true := by
  decide +kernel
def t29432 : CertTree := (.branch false t57352 [(2,t57353),(4,t57354),(6,t57355),(7,t57356)])
theorem t29432_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,0,0,6,5] [] [] t29432 = true := by
  dsimp only [t29432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57352_ok,t57353_ok,t57354_ok,t57355_ok,t57356_ok]
  decide +kernel
def t29431 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t29431_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,0,0,6,5] [] [] t29431 = true := by
  decide +kernel
def t29430 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29430_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,0,6,5] [7] [] t29430 = true := by
  decide +kernel
def t12247 : CertTree := (.branch false t29544 [(2,t29545),(3,t29546),(4,t29547),(5,t29548),(9,t29549)])
theorem t12247_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,6,5,0] [] [] t12247 = true := by
  dsimp only [t12247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29544_ok,t29545_ok,t29546_ok,t29547_ok,t29548_ok,t29549_ok]
  decide +kernel
def t12246 : CertTree := (.branch false t29538 [(2,t29539),(3,t29540),(4,t29541),(7,t29542),(9,t29543)])
theorem t12246_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,4,0,5,0] [] [] t12246 = true := by
  dsimp only [t12246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29538_ok,t29539_ok,t29540_ok,t29541_ok,t29542_ok,t29543_ok]
  decide +kernel
def t12245 : CertTree := (.branch false t29532 [(2,t29533),(3,t29534),(5,t29535),(7,t29536),(9,t29537)])
theorem t12245_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,4,0,5,0] [] [] t12245 = true := by
  dsimp only [t12245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29532_ok,t29533_ok,t29534_ok,t29535_ok,t29536_ok,t29537_ok]
  decide +kernel
def t12244 : CertTree := (.branch false t29526 [(2,t29527),(4,t29528),(5,t29529),(7,t29530),(9,t29531)])
theorem t12244_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,4,0,5,0] [] [] t12244 = true := by
  dsimp only [t12244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29526_ok,t29527_ok,t29528_ok,t29529_ok,t29530_ok,t29531_ok]
  decide +kernel
def t12243 : CertTree := (.dual 10 [(1,p 0x2a52924c941c79e58a41842082102),(1,p 0xa94a49121071e5922106),(2,p 0x2a529244841c7962108),(2,p 0xa528294a)] [])
theorem t12243_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,4,0,5,0] [] [] t12243 = true := by
  decide +kernel
def t12242 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t12242_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,0,5,0] [6] [] t12242 = true := by
  decide +kernel
def t12213 : CertTree := (.branch false t29430 [(2,t29431),(3,t29432),(4,t29433),(6,t29434),(7,t29435)])
theorem t12213_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,0,6,5] [] [] t12213 = true := by
  dsimp only [t12213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29430_ok,t29431_ok,t29432_ok,t29433_ok,t29434_ok,t29435_ok]
  decide +kernel
end Pure11L72
