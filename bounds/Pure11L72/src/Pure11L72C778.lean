import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227370 : CertTree := (.conflictDup 0 3 6 10)
theorem t227370_ok : checkTreeNode 11 72 16 [1,6,15,12,4,10,9,8,3,2] [] [] t227370 = true := by
  decide +kernel
def t227369 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227369_ok : checkTreeNode 11 72 16 [1,6,0,12,4,10,9,8,3,2] [15] [] t227369 = true := by
  decide +kernel
def t227368 : CertTree := (.conflictDup 0 3 6 10)
theorem t227368_ok : checkTreeNode 11 72 16 [1,6,15,10,4,12,9,8,3,2] [] [] t227368 = true := by
  decide +kernel
def t227367 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227367_ok : checkTreeNode 11 72 16 [1,6,0,10,4,12,9,8,3,2] [15] [] t227367 = true := by
  decide +kernel
def t227366 : CertTree := (.conflictDup 1 3 7 9)
theorem t227366_ok : checkTreeNode 11 72 16 [1,6,12,10,4,9,8,15,3,2] [11] [] t227366 = true := by
  decide +kernel
def t227365 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227365_ok : checkTreeNode 11 72 16 [1,6,12,10,4,9,8,0,3,2] [15,11] [] t227365 = true := by
  decide +kernel
def t227364 : CertTree := (.conflictDup 0 3 7 10)
theorem t227364_ok : checkTreeNode 11 72 16 [1,6,13,10,4,8,9,15,3,2] [11] [] t227364 = true := by
  decide +kernel
def t227363 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227363_ok : checkTreeNode 11 72 16 [1,6,13,10,4,8,9,0,3,2] [15,11] [] t227363 = true := by
  decide +kernel
def t223721 : CertTree := (.branch false t227369 [(2,t227370)])
theorem t223721_ok : checkTreeNode 11 72 15 [1,6,0,12,4,10,9,8,3,2] [] [] t223721 = true := by
  dsimp only [t223721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227369_ok,t227370_ok]
  decide +kernel
def t223720 : CertTree := (.branch false t227367 [(2,t227368)])
theorem t223720_ok : checkTreeNode 11 72 15 [1,6,0,10,4,12,9,8,3,2] [] [] t223720 = true := by
  dsimp only [t223720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227367_ok,t227368_ok]
  decide +kernel
def t223719 : CertTree := (.branch false t227365 [(7,t227366)])
theorem t223719_ok : checkTreeNode 11 72 15 [1,6,12,10,4,9,8,0,3,2] [11] [] t223719 = true := by
  dsimp only [t223719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227365_ok,t227366_ok]
  decide +kernel
def t223718 : CertTree := (.conflictDup 0 3 7 10)
theorem t223718_ok : checkTreeNode 11 72 15 [1,6,12,11,4,9,8,14,3,2] [10] [] t223718 = true := by
  decide +kernel
def t223717 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223717_ok : checkTreeNode 11 72 15 [1,6,12,11,4,9,8,0,3,2] [14,10] [] t223717 = true := by
  decide +kernel
def t223716 : CertTree := (.branch false t227363 [(7,t227364)])
theorem t223716_ok : checkTreeNode 11 72 15 [1,6,13,10,4,8,9,0,3,2] [11] [] t223716 = true := by
  dsimp only [t223716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227363_ok,t227364_ok]
  decide +kernel
def t223715 : CertTree := (.conflictDup 2 4 6 9)
theorem t223715_ok : checkTreeNode 11 72 15 [1,6,14,11,4,8,9,13,3,2] [10] [] t223715 = true := by
  decide +kernel
def t223714 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223714_ok : checkTreeNode 11 72 15 [1,6,0,11,4,8,9,13,3,2] [14,10] [] t223714 = true := by
  decide +kernel
def t223713 : CertTree := (.conflictDup 1 3 7 10)
theorem t223713_ok : checkTreeNode 11 72 15 [1,6,13,11,4,8,9,14,3,2] [10] [] t223713 = true := by
  decide +kernel
def t223712 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223712_ok : checkTreeNode 11 72 15 [1,6,13,11,4,8,9,0,3,2] [14,10] [] t223712 = true := by
  decide +kernel
def t223711 : CertTree := (.conflictDup 2 4 6 8)
theorem t223711_ok : checkTreeNode 11 72 15 [1,6,14,8,4,11,9,13,3,2] [10] [] t223711 = true := by
  decide +kernel
def t223710 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223710_ok : checkTreeNode 11 72 15 [1,6,0,8,4,11,9,13,3,2] [14,10] [] t223710 = true := by
  decide +kernel
def t214961 : CertTree := (.advance 4 6 t223721)
theorem t214961_ok : checkTreeNode 11 72 14 [1,6,0,12,4,10,9,8,3,2] [] [] t214961 = true := by
  dsimp only [t214961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223721_ok]
  decide +kernel
def t214960 : CertTree := (.advance 3 5 t223720)
theorem t214960_ok : checkTreeNode 11 72 14 [1,6,0,10,4,12,9,8,3,2] [] [] t214960 = true := by
  dsimp only [t214960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223720_ok]
  decide +kernel
def t214959 : CertTree := (.advance 3 5 t223719)
theorem t214959_ok : checkTreeNode 11 72 14 [1,6,12,10,4,9,8,0,3,2] [11] [] t214959 = true := by
  dsimp only [t214959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223719_ok]
  decide +kernel
def t214958 : CertTree := (.branch false t223717 [(7,t223718)])
theorem t214958_ok : checkTreeNode 11 72 14 [1,6,12,11,4,9,8,0,3,2] [10] [] t214958 = true := by
  dsimp only [t214958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223717_ok,t223718_ok]
  decide +kernel
def t214957 : CertTree := (.conflictDup 0 3 7 10)
theorem t214957_ok : checkTreeNode 11 72 14 [1,6,11,10,4,12,8,13,3,2] [9] [] t214957 = true := by
  decide +kernel
def t214956 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t214956_ok : checkTreeNode 11 72 14 [1,6,11,10,4,12,8,0,3,2] [13,9] [] t214956 = true := by
  decide +kernel
def t214955 : CertTree := (.conflictDup 3 6 6 8)
theorem t214955_ok : checkTreeNode 11 72 14 [1,6,0,10,4,8,9,13,3,2] [11] [] t214955 = true := by
  decide +kernel
def t214954 : CertTree := (.advance 3 5 t223716)
theorem t214954_ok : checkTreeNode 11 72 14 [1,6,13,10,4,8,9,0,3,2] [11] [] t214954 = true := by
  dsimp only [t214954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223716_ok]
  decide +kernel
def t214953 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214953_ok : checkTreeNode 11 72 14 [1,6,0,10,4,8,9,0,3,2] [13,11] [] t214953 = true := by
  decide +kernel
def t214952 : CertTree := (.branch false t223714 [(2,t223715)])
theorem t214952_ok : checkTreeNode 11 72 14 [1,6,0,11,4,8,9,13,3,2] [10] [] t214952 = true := by
  dsimp only [t214952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223714_ok,t223715_ok]
  decide +kernel
def t214951 : CertTree := (.branch false t223712 [(7,t223713)])
theorem t214951_ok : checkTreeNode 11 72 14 [1,6,13,11,4,8,9,0,3,2] [10] [] t214951 = true := by
  dsimp only [t214951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223712_ok,t223713_ok]
  decide +kernel
def t214950 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214950_ok : checkTreeNode 11 72 14 [1,6,0,11,4,8,9,0,3,2] [13,10] [] t214950 = true := by
  decide +kernel
def t214949 : CertTree := (.conflictDup 5 7 7 10)
theorem t214949_ok : checkTreeNode 11 72 14 [1,6,9,0,4,8,10,13,3,2] [11] [] t214949 = true := by
  decide +kernel
def t214948 : CertTree := (.conflictDup 2 4 4 7)
theorem t214948_ok : checkTreeNode 11 72 14 [1,6,9,13,4,8,10,0,3,2] [11] [] t214948 = true := by
  decide +kernel
def t214947 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t214947_ok : checkTreeNode 11 72 14 [1,6,9,0,4,8,10,0,3,2] [13,11] [] t214947 = true := by
  decide +kernel
def t214946 : CertTree := (.conflictDup 3 6 6 8)
theorem t214946_ok : checkTreeNode 11 72 14 [1,6,0,8,4,10,9,13,3,2] [11] [] t214946 = true := by
  decide +kernel
def t214945 : CertTree := (.conflictDup 1 3 5 7)
theorem t214945_ok : checkTreeNode 11 72 14 [1,6,13,8,4,10,9,0,3,2] [11] [] t214945 = true := by
  decide +kernel
def t214944 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214944_ok : checkTreeNode 11 72 14 [1,6,0,8,4,10,9,0,3,2] [13,11] [] t214944 = true := by
  decide +kernel
def t214943 : CertTree := (.branch false t223710 [(2,t223711)])
theorem t214943_ok : checkTreeNode 11 72 14 [1,6,0,8,4,11,9,13,3,2] [10] [] t214943 = true := by
  dsimp only [t214943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223710_ok,t223711_ok]
  decide +kernel
def t214942 : CertTree := (.conflictDup 0 3 5 7)
theorem t214942_ok : checkTreeNode 11 72 14 [1,6,13,8,4,11,9,0,3,2] [10] [] t214942 = true := by
  decide +kernel
def t214941 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214941_ok : checkTreeNode 11 72 14 [1,6,0,8,4,11,9,0,3,2] [13,10] [] t214941 = true := by
  decide +kernel
def t214940 : CertTree := (.conflictDup 1 3 7 10)
theorem t214940_ok : checkTreeNode 11 72 14 [1,6,12,10,4,11,9,13,3,2] [8] [] t214940 = true := by
  decide +kernel
def t214939 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t214939_ok : checkTreeNode 11 72 14 [1,6,12,10,4,11,9,0,3,2] [13,8] [] t214939 = true := by
  decide +kernel
def t197056 : CertTree := (.advance 7 10 t214961)
theorem t197056_ok : checkTreeNode 11 72 13 [1,6,0,12,4,10,9,8,3,2] [] [] t197056 = true := by
  dsimp only [t197056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214961_ok]
  decide +kernel
def t197055 : CertTree := (.conflictDup 0 3 5 7)
theorem t197055_ok : checkTreeNode 11 72 13 [1,6,12,0,4,10,9,8,3,2] [] [] t197055 = true := by
  decide +kernel
def t197054 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t197054_ok : checkTreeNode 11 72 13 [1,6,0,0,4,10,9,8,3,2] [12] [] t197054 = true := by
  decide +kernel
def t197053 : CertTree := (.advance 7 10 t214960)
theorem t197053_ok : checkTreeNode 11 72 13 [1,6,0,10,4,12,9,8,3,2] [] [] t197053 = true := by
  dsimp only [t197053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214960_ok]
  decide +kernel
def t197052 : CertTree := (.conflictDup 2 4 6 10)
theorem t197052_ok : checkTreeNode 11 72 13 [1,6,12,10,4,0,9,8,3,2] [] [] t197052 = true := by
  decide +kernel
def t197051 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t197051_ok : checkTreeNode 11 72 13 [1,6,0,10,4,0,9,8,3,2] [12] [] t197051 = true := by
  decide +kernel
def t197050 : CertTree := (.conflictDup 0 3 4 6)
theorem t197050_ok : checkTreeNode 11 72 13 [1,6,9,0,4,12,10,8,3,2] [] [] t197050 = true := by
  decide +kernel
def t197049 : CertTree := (.conflictDup 2 4 6 9)
theorem t197049_ok : checkTreeNode 11 72 13 [1,6,9,12,4,0,10,8,3,2] [] [] t197049 = true := by
  decide +kernel
def t197048 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t197048_ok : checkTreeNode 11 72 13 [1,6,9,0,4,0,10,8,3,2] [12] [] t197048 = true := by
  decide +kernel
def t197047 : CertTree := (.conflictDup 5 7 7 10)
theorem t197047_ok : checkTreeNode 11 72 13 [1,6,0,10,4,9,8,12,3,2] [11] [] t197047 = true := by
  decide +kernel
def t197046 : CertTree := (.advance 4 6 t214959)
theorem t197046_ok : checkTreeNode 11 72 13 [1,6,12,10,4,9,8,0,3,2] [11] [] t197046 = true := by
  dsimp only [t197046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214959_ok]
  decide +kernel
def t197045 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197045_ok : checkTreeNode 11 72 13 [1,6,0,10,4,9,8,0,3,2] [12,11] [] t197045 = true := by
  decide +kernel
def t197044 : CertTree := (.conflictDup 5 7 7 10)
theorem t197044_ok : checkTreeNode 11 72 13 [1,6,0,11,4,9,8,12,3,2] [10] [] t197044 = true := by
  decide +kernel
def t197043 : CertTree := (.advance 4 6 t214958)
theorem t197043_ok : checkTreeNode 11 72 13 [1,6,12,11,4,9,8,0,3,2] [10] [] t197043 = true := by
  dsimp only [t197043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214958_ok]
  decide +kernel
def t197042 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197042_ok : checkTreeNode 11 72 13 [1,6,0,11,4,9,8,0,3,2] [12,10] [] t197042 = true := by
  decide +kernel
def t197041 : CertTree := (.conflictDup 3 6 6 9)
theorem t197041_ok : checkTreeNode 11 72 13 [1,6,0,9,4,10,8,12,3,2] [11] [] t197041 = true := by
  decide +kernel
def t197040 : CertTree := (.conflictDup 1 3 5 7)
theorem t197040_ok : checkTreeNode 11 72 13 [1,6,12,9,4,10,8,0,3,2] [11] [] t197040 = true := by
  decide +kernel
def t197039 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197039_ok : checkTreeNode 11 72 13 [1,6,0,9,4,10,8,0,3,2] [12,11] [] t197039 = true := by
  decide +kernel
def t197038 : CertTree := (.conflictDup 0 3 7 10)
theorem t197038_ok : checkTreeNode 11 72 13 [1,6,10,9,4,0,8,12,3,2] [11] [] t197038 = true := by
  decide +kernel
def t197037 : CertTree := (.conflictDup 1 3 4 6)
theorem t197037_ok : checkTreeNode 11 72 13 [1,6,10,9,4,12,8,0,3,2] [11] [] t197037 = true := by
  decide +kernel
def t197036 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197036_ok : checkTreeNode 11 72 13 [1,6,10,9,4,0,8,0,3,2] [12,11] [] t197036 = true := by
  decide +kernel
def t197035 : CertTree := (.conflictDup 4 6 7 10)
theorem t197035_ok : checkTreeNode 11 72 13 [1,6,0,9,4,12,8,11,3,2] [10] [] t197035 = true := by
  decide +kernel
def t197034 : CertTree := (.conflictDup 0 3 6 8)
theorem t197034_ok : checkTreeNode 11 72 13 [1,6,12,9,4,0,8,11,3,2] [10] [] t197034 = true := by
  decide +kernel
def t197033 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197033_ok : checkTreeNode 11 72 13 [1,6,0,9,4,0,8,11,3,2] [12,10] [] t197033 = true := by
  decide +kernel
def t197032 : CertTree := (.conflictDup 4 6 7 9)
theorem t197032_ok : checkTreeNode 11 72 13 [1,6,0,9,4,11,8,12,3,2] [10] [] t197032 = true := by
  decide +kernel
def t197031 : CertTree := (.conflictDup 0 3 5 7)
theorem t197031_ok : checkTreeNode 11 72 13 [1,6,12,9,4,11,8,0,3,2] [10] [] t197031 = true := by
  decide +kernel
def t197030 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197030_ok : checkTreeNode 11 72 13 [1,6,0,9,4,11,8,0,3,2] [12,10] [] t197030 = true := by
  decide +kernel
def t197029 : CertTree := (.conflictDup 1 3 7 10)
theorem t197029_ok : checkTreeNode 11 72 13 [1,6,11,9,4,0,8,12,3,2] [10] [] t197029 = true := by
  decide +kernel
def t197028 : CertTree := (.conflictDup 2 4 5 7)
theorem t197028_ok : checkTreeNode 11 72 13 [1,6,11,9,4,12,8,0,3,2] [10] [] t197028 = true := by
  decide +kernel
def t197027 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197027_ok : checkTreeNode 11 72 13 [1,6,11,9,4,0,8,0,3,2] [12,10] [] t197027 = true := by
  decide +kernel
def t197026 : CertTree := (.conflictDup 1 3 7 9)
theorem t197026_ok : checkTreeNode 11 72 13 [1,6,9,0,4,10,8,12,3,2] [11] [] t197026 = true := by
  decide +kernel
def t197025 : CertTree := (.conflictDup 0 3 3 5)
theorem t197025_ok : checkTreeNode 11 72 13 [1,6,9,12,4,10,8,0,3,2] [11] [] t197025 = true := by
  decide +kernel
def t197024 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197024_ok : checkTreeNode 11 72 13 [1,6,9,0,4,10,8,0,3,2] [12,11] [] t197024 = true := by
  decide +kernel
def t197023 : CertTree := (.conflictDup 1 3 7 9)
theorem t197023_ok : checkTreeNode 11 72 13 [1,6,9,10,4,0,8,12,3,2] [11] [] t197023 = true := by
  decide +kernel
def t197022 : CertTree := (.conflictDup 0 3 4 6)
theorem t197022_ok : checkTreeNode 11 72 13 [1,6,9,10,4,12,8,0,3,2] [11] [] t197022 = true := by
  decide +kernel
def t197021 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197021_ok : checkTreeNode 11 72 13 [1,6,9,10,4,0,8,0,3,2] [12,11] [] t197021 = true := by
  decide +kernel
def t197020 : CertTree := (.conflictDup 3 5 7 9)
theorem t197020_ok : checkTreeNode 11 72 13 [1,6,0,11,4,10,8,12,3,2] [9] [] t197020 = true := by
  decide +kernel
def t197019 : CertTree := (.conflictDup 1 3 5 7)
theorem t197019_ok : checkTreeNode 11 72 13 [1,6,12,11,4,10,8,0,3,2] [9] [] t197019 = true := by
  decide +kernel
def t197018 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197018_ok : checkTreeNode 11 72 13 [1,6,0,11,4,10,8,0,3,2] [12,9] [] t197018 = true := by
  decide +kernel
def t197017 : CertTree := (.conflictDup 4 6 7 9)
theorem t197017_ok : checkTreeNode 11 72 13 [1,6,0,10,4,11,8,12,3,2] [9] [] t197017 = true := by
  decide +kernel
def t197016 : CertTree := (.conflictDup 0 3 5 7)
theorem t197016_ok : checkTreeNode 11 72 13 [1,6,12,10,4,11,8,0,3,2] [9] [] t197016 = true := by
  decide +kernel
def t197015 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197015_ok : checkTreeNode 11 72 13 [1,6,0,10,4,11,8,0,3,2] [12,9] [] t197015 = true := by
  decide +kernel
def t197014 : CertTree := (.conflictDup 1 3 7 10)
theorem t197014_ok : checkTreeNode 11 72 13 [1,6,11,10,4,0,8,12,3,2] [9] [] t197014 = true := by
  decide +kernel
def t197013 : CertTree := (.branch false t214956 [(7,t214957)])
theorem t197013_ok : checkTreeNode 11 72 13 [1,6,11,10,4,12,8,0,3,2] [9] [] t197013 = true := by
  dsimp only [t197013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214956_ok,t214957_ok]
  decide +kernel
def t197012 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197012_ok : checkTreeNode 11 72 13 [1,6,11,10,4,0,8,0,3,2] [12,9] [] t197012 = true := by
  decide +kernel
def t197011 : CertTree := (.conflictDup 0 3 7 10)
theorem t197011_ok : checkTreeNode 11 72 13 [1,6,10,0,4,11,8,12,3,2] [9] [] t197011 = true := by
  decide +kernel
def t197010 : CertTree := (.conflictDup 1 3 3 5)
theorem t197010_ok : checkTreeNode 11 72 13 [1,6,10,12,4,11,8,0,3,2] [9] [] t197010 = true := by
  decide +kernel
def t197009 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197009_ok : checkTreeNode 11 72 13 [1,6,10,0,4,11,8,0,3,2] [12,9] [] t197009 = true := by
  decide +kernel
def t197008 : CertTree := (.conflictDup 0 3 7 10)
theorem t197008_ok : checkTreeNode 11 72 13 [1,6,10,11,4,0,8,12,3,2] [9] [] t197008 = true := by
  decide +kernel
def t197007 : CertTree := (.conflictDup 1 3 4 6)
theorem t197007_ok : checkTreeNode 11 72 13 [1,6,10,11,4,12,8,0,3,2] [9] [] t197007 = true := by
  decide +kernel
def t197006 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197006_ok : checkTreeNode 11 72 13 [1,6,10,11,4,0,8,0,3,2] [12,9] [] t197006 = true := by
  decide +kernel
def t197005 : CertTree := (.branch false t214953 [(2,t214954),(7,t214955)])
theorem t197005_ok : checkTreeNode 11 72 13 [1,6,0,10,4,8,9,0,3,2] [11] [] t197005 = true := by
  dsimp only [t197005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214953_ok,t214954_ok,t214955_ok]
  decide +kernel
def t197004 : CertTree := (.branch false t214950 [(2,t214951),(7,t214952)])
theorem t197004_ok : checkTreeNode 11 72 13 [1,6,0,11,4,8,9,0,3,2] [10] [] t197004 = true := by
  dsimp only [t197004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214950_ok,t214951_ok,t214952_ok]
  decide +kernel
def t197003 : CertTree := (.branch false t214947 [(3,t214948),(7,t214949)])
theorem t197003_ok : checkTreeNode 11 72 13 [1,6,9,0,4,8,10,0,3,2] [11] [] t197003 = true := by
  dsimp only [t197003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214947_ok,t214948_ok,t214949_ok]
  decide +kernel
def t197002 : CertTree := (.branch false t214944 [(2,t214945),(7,t214946)])
theorem t197002_ok : checkTreeNode 11 72 13 [1,6,0,8,4,10,9,0,3,2] [11] [] t197002 = true := by
  dsimp only [t197002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214944_ok,t214945_ok,t214946_ok]
  decide +kernel
def t197001 : CertTree := (.branch false t214941 [(2,t214942),(7,t214943)])
theorem t197001_ok : checkTreeNode 11 72 13 [1,6,0,8,4,11,9,0,3,2] [10] [] t197001 = true := by
  dsimp only [t197001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214941_ok,t214942_ok,t214943_ok]
  decide +kernel
def t197000 : CertTree := (.conflictDup 0 3 7 9)
theorem t197000_ok : checkTreeNode 11 72 13 [1,6,8,0,4,9,10,12,3,2] [11] [] t197000 = true := by
  decide +kernel
def t196999 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t196999_ok : checkTreeNode 11 72 13 [1,6,8,12,4,9,10,0,3,2] [11] [] t196999 = true := by
  decide +kernel
def t196998 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t196998_ok : checkTreeNode 11 72 13 [1,6,8,0,4,9,10,0,3,2] [12,11] [] t196998 = true := by
  decide +kernel
def t196997 : CertTree := (.conflictDup 3 5 7 9)
theorem t196997_ok : checkTreeNode 11 72 13 [1,6,0,11,4,10,9,12,3,2] [8] [] t196997 = true := by
  decide +kernel
def t196996 : CertTree := (.conflictDup 0 3 5 7)
theorem t196996_ok : checkTreeNode 11 72 13 [1,6,12,11,4,10,9,0,3,2] [8] [] t196996 = true := by
  decide +kernel
def t196995 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196995_ok : checkTreeNode 11 72 13 [1,6,0,11,4,10,9,0,3,2] [12,8] [] t196995 = true := by
  decide +kernel
def t196994 : CertTree := (.conflictDup 4 6 7 9)
theorem t196994_ok : checkTreeNode 11 72 13 [1,6,0,10,4,11,9,12,3,2] [8] [] t196994 = true := by
  decide +kernel
def t196993 : CertTree := (.branch false t214939 [(7,t214940)])
theorem t196993_ok : checkTreeNode 11 72 13 [1,6,12,10,4,11,9,0,3,2] [8] [] t196993 = true := by
  dsimp only [t196993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214939_ok,t214940_ok]
  decide +kernel
def t196992 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196992_ok : checkTreeNode 11 72 13 [1,6,0,10,4,11,9,0,3,2] [12,8] [] t196992 = true := by
  decide +kernel
def t196991 : CertTree := (.conflictDup 1 3 7 10)
theorem t196991_ok : checkTreeNode 11 72 13 [1,6,11,10,4,0,9,12,3,2] [8] [] t196991 = true := by
  decide +kernel
def t196990 : CertTree := (.conflictDup 2 4 5 7)
theorem t196990_ok : checkTreeNode 11 72 13 [1,6,11,10,4,12,9,0,3,2] [8] [] t196990 = true := by
  decide +kernel
def t196989 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196989_ok : checkTreeNode 11 72 13 [1,6,11,10,4,0,9,0,3,2] [12,8] [] t196989 = true := by
  decide +kernel
def t168760 : CertTree := (.branch false t197054 [(2,t197055),(3,t197056)])
theorem t168760_ok : checkTreeNode 11 72 12 [1,6,0,0,4,10,9,8,3,2] [] [] t168760 = true := by
  dsimp only [t168760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197054_ok,t197055_ok,t197056_ok]
  decide +kernel
def t168759 : CertTree := (.branch false t197051 [(2,t197052),(5,t197053)])
theorem t168759_ok : checkTreeNode 11 72 12 [1,6,0,10,4,0,9,8,3,2] [] [] t168759 = true := by
  dsimp only [t168759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197051_ok,t197052_ok,t197053_ok]
  decide +kernel
def t168758 : CertTree := (.branch false t197048 [(3,t197049),(5,t197050)])
theorem t168758_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,10,8,3,2] [] [] t168758 = true := by
  dsimp only [t168758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197048_ok,t197049_ok,t197050_ok]
  decide +kernel
def t168757 : CertTree := (.conflictDup 3 5 7 9)
theorem t168757_ok : checkTreeNode 11 72 12 [1,6,0,10,4,9,8,11,3,2] [] [] t168757 = true := by
  decide +kernel
def t168756 : CertTree := (.conflictDup 1 3 5 7)
theorem t168756_ok : checkTreeNode 11 72 12 [1,6,11,10,4,9,8,0,3,2] [] [] t168756 = true := by
  decide +kernel
def t168755 : CertTree := (.branch false t197045 [(2,t197046),(7,t197047)])
theorem t168755_ok : checkTreeNode 11 72 12 [1,6,0,10,4,9,8,0,3,2] [11] [] t168755 = true := by
  dsimp only [t168755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197045_ok,t197046_ok,t197047_ok]
  decide +kernel
def t168754 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t168754_ok : checkTreeNode 11 72 12 [1,6,0,0,4,9,8,11,3,2] [10] [] t168754 = true := by
  decide +kernel
def t168753 : CertTree := (.branch false t197042 [(2,t197043),(7,t197044)])
theorem t168753_ok : checkTreeNode 11 72 12 [1,6,0,11,4,9,8,0,3,2] [10] [] t168753 = true := by
  dsimp only [t168753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197042_ok,t197043_ok,t197044_ok]
  decide +kernel
def t168752 : CertTree := (.conflictDup 1 3 5 7)
theorem t168752_ok : checkTreeNode 11 72 12 [1,6,11,0,4,9,8,0,3,2] [10] [] t168752 = true := by
  decide +kernel
def t168751 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t168751_ok : checkTreeNode 11 72 12 [1,6,0,0,4,9,8,0,3,2] [11,10] [] t168751 = true := by
  decide +kernel
def t168750 : CertTree := (.conflictDup 4 6 7 9)
theorem t168750_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,8,11,3,2] [] [] t168750 = true := by
  decide +kernel
def t168749 : CertTree := (.conflictDup 0 3 5 7)
theorem t168749_ok : checkTreeNode 11 72 12 [1,6,11,9,4,10,8,0,3,2] [] [] t168749 = true := by
  decide +kernel
def t168748 : CertTree := (.branch false t197039 [(2,t197040),(7,t197041)])
theorem t168748_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,8,0,3,2] [11] [] t168748 = true := by
  dsimp only [t168748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197039_ok,t197040_ok,t197041_ok]
  decide +kernel
def t168747 : CertTree := (.conflictDup 1 3 7 10)
theorem t168747_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,8,11,3,2] [] [] t168747 = true := by
  decide +kernel
def t168746 : CertTree := (.conflictDup 2 4 5 7)
theorem t168746_ok : checkTreeNode 11 72 12 [1,6,10,9,4,11,8,0,3,2] [] [] t168746 = true := by
  decide +kernel
def t168745 : CertTree := (.branch false t197036 [(5,t197037),(7,t197038)])
theorem t168745_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,8,0,3,2] [11] [] t168745 = true := by
  dsimp only [t168745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197036_ok,t197037_ok,t197038_ok]
  decide +kernel
def t168744 : CertTree := (.branch false t197033 [(2,t197034),(5,t197035)])
theorem t168744_ok : checkTreeNode 11 72 12 [1,6,0,9,4,0,8,11,3,2] [10] [] t168744 = true := by
  dsimp only [t168744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197033_ok,t197034_ok,t197035_ok]
  decide +kernel
def t168743 : CertTree := (.branch false t197030 [(2,t197031),(7,t197032)])
theorem t168743_ok : checkTreeNode 11 72 12 [1,6,0,9,4,11,8,0,3,2] [10] [] t168743 = true := by
  dsimp only [t168743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197030_ok,t197031_ok,t197032_ok]
  decide +kernel
def t168742 : CertTree := (.branch false t197027 [(5,t197028),(7,t197029)])
theorem t168742_ok : checkTreeNode 11 72 12 [1,6,11,9,4,0,8,0,3,2] [10] [] t168742 = true := by
  dsimp only [t168742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197027_ok,t197028_ok,t197029_ok]
  decide +kernel
def t168741 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168741_ok : checkTreeNode 11 72 12 [1,6,0,9,4,0,8,0,3,2] [11,10] [] t168741 = true := by
  decide +kernel
def t168740 : CertTree := (.conflictDup 0 3 7 10)
theorem t168740_ok : checkTreeNode 11 72 12 [1,6,9,0,4,10,8,11,3,2] [] [] t168740 = true := by
  decide +kernel
def t168739 : CertTree := (.conflictDup 1 3 3 5)
theorem t168739_ok : checkTreeNode 11 72 12 [1,6,9,11,4,10,8,0,3,2] [] [] t168739 = true := by
  decide +kernel
def t168738 : CertTree := (.branch false t197024 [(3,t197025),(7,t197026)])
theorem t168738_ok : checkTreeNode 11 72 12 [1,6,9,0,4,10,8,0,3,2] [11] [] t168738 = true := by
  dsimp only [t168738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197024_ok,t197025_ok,t197026_ok]
  decide +kernel
def t168737 : CertTree := (.conflictDup 0 3 7 10)
theorem t168737_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,8,11,3,2] [] [] t168737 = true := by
  decide +kernel
def t168736 : CertTree := (.conflictDup 2 4 5 7)
theorem t168736_ok : checkTreeNode 11 72 12 [1,6,9,10,4,11,8,0,3,2] [] [] t168736 = true := by
  decide +kernel
def t168735 : CertTree := (.branch false t197021 [(5,t197022),(7,t197023)])
theorem t168735_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,8,0,3,2] [11] [] t168735 = true := by
  dsimp only [t168735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197021_ok,t197022_ok,t197023_ok]
  decide +kernel
def t168734 : CertTree := (.conflictDup 0 3 7 10)
theorem t168734_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,8,11,3,2] [10] [] t168734 = true := by
  decide +kernel
def t168733 : CertTree := (.conflictDup 1 3 4 6)
theorem t168733_ok : checkTreeNode 11 72 12 [1,6,9,0,4,11,8,0,3,2] [10] [] t168733 = true := by
  decide +kernel
def t168732 : CertTree := (.conflictDup 1 3 3 5)
theorem t168732_ok : checkTreeNode 11 72 12 [1,6,9,11,4,0,8,0,3,2] [10] [] t168732 = true := by
  decide +kernel
def t168731 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168731_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,8,0,3,2] [11,10] [] t168731 = true := by
  decide +kernel
def t168730 : CertTree := (.conflictDup 4 6 7 9)
theorem t168730_ok : checkTreeNode 11 72 12 [1,6,0,0,4,10,8,11,3,2] [9] [] t168730 = true := by
  decide +kernel
def t168729 : CertTree := (.branch false t197018 [(2,t197019),(7,t197020)])
theorem t168729_ok : checkTreeNode 11 72 12 [1,6,0,11,4,10,8,0,3,2] [9] [] t168729 = true := by
  dsimp only [t168729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197018_ok,t197019_ok,t197020_ok]
  decide +kernel
def t168728 : CertTree := (.conflictDup 0 3 5 7)
theorem t168728_ok : checkTreeNode 11 72 12 [1,6,11,0,4,10,8,0,3,2] [9] [] t168728 = true := by
  decide +kernel
def t168727 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t168727_ok : checkTreeNode 11 72 12 [1,6,0,0,4,10,8,0,3,2] [11,9] [] t168727 = true := by
  decide +kernel
def t168726 : CertTree := (.conflictDup 3 5 7 9)
theorem t168726_ok : checkTreeNode 11 72 12 [1,6,0,10,4,0,8,11,3,2] [9] [] t168726 = true := by
  decide +kernel
def t168725 : CertTree := (.branch false t197015 [(2,t197016),(7,t197017)])
theorem t168725_ok : checkTreeNode 11 72 12 [1,6,0,10,4,11,8,0,3,2] [9] [] t168725 = true := by
  dsimp only [t168725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197015_ok,t197016_ok,t197017_ok]
  decide +kernel
def t168724 : CertTree := (.branch false t197012 [(5,t197013),(7,t197014)])
theorem t168724_ok : checkTreeNode 11 72 12 [1,6,11,10,4,0,8,0,3,2] [9] [] t168724 = true := by
  dsimp only [t168724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197012_ok,t197013_ok,t197014_ok]
  decide +kernel
def t168723 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168723_ok : checkTreeNode 11 72 12 [1,6,0,10,4,0,8,0,3,2] [11,9] [] t168723 = true := by
  decide +kernel
def t168722 : CertTree := (.conflictDup 1 3 7 10)
theorem t168722_ok : checkTreeNode 11 72 12 [1,6,10,0,4,0,8,11,3,2] [9] [] t168722 = true := by
  decide +kernel
def t168721 : CertTree := (.branch false t197009 [(3,t197010),(7,t197011)])
theorem t168721_ok : checkTreeNode 11 72 12 [1,6,10,0,4,11,8,0,3,2] [9] [] t168721 = true := by
  dsimp only [t168721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197009_ok,t197010_ok,t197011_ok]
  decide +kernel
def t168720 : CertTree := (.branch false t197006 [(5,t197007),(7,t197008)])
theorem t168720_ok : checkTreeNode 11 72 12 [1,6,10,11,4,0,8,0,3,2] [9] [] t168720 = true := by
  dsimp only [t168720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197006_ok,t197007_ok,t197008_ok]
  decide +kernel
def t168719 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168719_ok : checkTreeNode 11 72 12 [1,6,10,0,4,0,8,0,3,2] [11,9] [] t168719 = true := by
  decide +kernel
def t168718 : CertTree := (.conflictDup 3 5 7 10)
theorem t168718_ok : checkTreeNode 11 72 12 [1,6,0,11,4,8,9,10,3,2] [] [] t168718 = true := by
  decide +kernel
def t168717 : CertTree := (.conflictDup 1 3 5 7)
theorem t168717_ok : checkTreeNode 11 72 12 [1,6,11,0,4,8,9,10,3,2] [] [] t168717 = true := by
  decide +kernel
def t168716 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t168716_ok : checkTreeNode 11 72 12 [1,6,0,0,4,8,9,10,3,2] [11] [] t168716 = true := by
  decide +kernel
def t168715 : CertTree := (.conflictDup 3 5 7 9)
theorem t168715_ok : checkTreeNode 11 72 12 [1,6,0,10,4,8,9,11,3,2] [] [] t168715 = true := by
  decide +kernel
def t168714 : CertTree := (.conflictDup 1 3 5 7)
theorem t168714_ok : checkTreeNode 11 72 12 [1,6,11,10,4,8,9,0,3,2] [] [] t168714 = true := by
  decide +kernel
def t168713 : CertTree := (.advance 4 6 t197005)
theorem t168713_ok : checkTreeNode 11 72 12 [1,6,0,10,4,8,9,0,3,2] [11] [] t168713 = true := by
  dsimp only [t168713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197005_ok]
  decide +kernel
def t168712 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t168712_ok : checkTreeNode 11 72 12 [1,6,0,0,4,8,9,11,3,2] [10] [] t168712 = true := by
  decide +kernel
def t168711 : CertTree := (.advance 4 6 t197004)
theorem t168711_ok : checkTreeNode 11 72 12 [1,6,0,11,4,8,9,0,3,2] [10] [] t168711 = true := by
  dsimp only [t168711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197004_ok]
  decide +kernel
def t168710 : CertTree := (.conflictDup 1 3 5 7)
theorem t168710_ok : checkTreeNode 11 72 12 [1,6,11,0,4,8,9,0,3,2] [10] [] t168710 = true := by
  decide +kernel
def t168709 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t168709_ok : checkTreeNode 11 72 12 [1,6,0,0,4,8,9,0,3,2] [11,10] [] t168709 = true := by
  decide +kernel
def t168708 : CertTree := (.conflictDup 3 6 6 8)
theorem t168708_ok : checkTreeNode 11 72 12 [1,6,0,9,4,8,10,11,3,2] [] [] t168708 = true := by
  decide +kernel
def t168707 : CertTree := (.conflictDup 0 3 5 7)
theorem t168707_ok : checkTreeNode 11 72 12 [1,6,11,9,4,8,10,0,3,2] [] [] t168707 = true := by
  decide +kernel
def t168706 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t168706_ok : checkTreeNode 11 72 12 [1,6,0,9,4,8,10,0,3,2] [11] [] t168706 = true := by
  decide +kernel
def t168705 : CertTree := (.conflictDup 1 3 7 10)
theorem t168705_ok : checkTreeNode 11 72 12 [1,6,10,9,4,8,0,11,3,2] [] [] t168705 = true := by
  decide +kernel
def t168704 : CertTree := (.conflictDup 2 4 5 7)
theorem t168704_ok : checkTreeNode 11 72 12 [1,6,10,9,4,8,11,0,3,2] [] [] t168704 = true := by
  decide +kernel
def t168703 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t168703_ok : checkTreeNode 11 72 12 [1,6,10,9,4,8,0,0,3,2] [11] [] t168703 = true := by
  decide +kernel
def t168702 : CertTree := (.conflictDup 0 3 7 10)
theorem t168702_ok : checkTreeNode 11 72 12 [1,6,9,0,4,8,10,11,3,2] [] [] t168702 = true := by
  decide +kernel
def t168701 : CertTree := (.conflictDup 1 3 3 5)
theorem t168701_ok : checkTreeNode 11 72 12 [1,6,9,11,4,8,10,0,3,2] [] [] t168701 = true := by
  decide +kernel
def t168700 : CertTree := (.advance 4 6 t197003)
theorem t168700_ok : checkTreeNode 11 72 12 [1,6,9,0,4,8,10,0,3,2] [11] [] t168700 = true := by
  dsimp only [t168700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197003_ok]
  decide +kernel
def t168699 : CertTree := (.conflictDup 0 3 7 10)
theorem t168699_ok : checkTreeNode 11 72 12 [1,6,9,10,4,8,0,11,3,2] [] [] t168699 = true := by
  decide +kernel
def t168698 : CertTree := (.conflictDup 2 4 5 7)
theorem t168698_ok : checkTreeNode 11 72 12 [1,6,9,10,4,8,11,0,3,2] [] [] t168698 = true := by
  decide +kernel
def t168697 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t168697_ok : checkTreeNode 11 72 12 [1,6,9,10,4,8,0,0,3,2] [11] [] t168697 = true := by
  decide +kernel
def t168696 : CertTree := (.conflictDup 4 6 7 10)
theorem t168696_ok : checkTreeNode 11 72 12 [1,6,0,8,4,11,9,10,3,2] [] [] t168696 = true := by
  decide +kernel
def t168695 : CertTree := (.conflictDup 2 4 6 8)
theorem t168695_ok : checkTreeNode 11 72 12 [1,6,11,8,4,0,9,10,3,2] [] [] t168695 = true := by
  decide +kernel
def t168694 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t168694_ok : checkTreeNode 11 72 12 [1,6,0,8,4,0,9,10,3,2] [11] [] t168694 = true := by
  decide +kernel
def t168693 : CertTree := (.conflictDup 4 6 7 9)
theorem t168693_ok : checkTreeNode 11 72 12 [1,6,0,8,4,10,9,11,3,2] [] [] t168693 = true := by
  decide +kernel
def t168692 : CertTree := (.conflictDup 2 4 5 7)
theorem t168692_ok : checkTreeNode 11 72 12 [1,6,11,8,4,10,9,0,3,2] [] [] t168692 = true := by
  decide +kernel
def t168691 : CertTree := (.advance 3 5 t197002)
theorem t168691_ok : checkTreeNode 11 72 12 [1,6,0,8,4,10,9,0,3,2] [11] [] t168691 = true := by
  dsimp only [t168691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197002_ok]
  decide +kernel
def t168690 : CertTree := (.conflictDup 1 3 7 10)
theorem t168690_ok : checkTreeNode 11 72 12 [1,6,10,8,4,0,9,11,3,2] [] [] t168690 = true := by
  decide +kernel
def t168689 : CertTree := (.conflictDup 1 4 4 7)
theorem t168689_ok : checkTreeNode 11 72 12 [1,6,10,8,4,11,9,0,3,2] [] [] t168689 = true := by
  decide +kernel
def t168688 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t168688_ok : checkTreeNode 11 72 12 [1,6,10,8,4,0,9,0,3,2] [11] [] t168688 = true := by
  decide +kernel
def t168687 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t168687_ok : checkTreeNode 11 72 12 [1,6,0,8,4,0,9,11,3,2] [10] [] t168687 = true := by
  decide +kernel
def t168686 : CertTree := (.advance 3 5 t197001)
theorem t168686_ok : checkTreeNode 11 72 12 [1,6,0,8,4,11,9,0,3,2] [10] [] t168686 = true := by
  dsimp only [t168686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197001_ok]
  decide +kernel
def t168685 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t168685_ok : checkTreeNode 11 72 12 [1,6,11,8,4,0,9,0,3,2] [10] [] t168685 = true := by
  decide +kernel
def t168684 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168684_ok : checkTreeNode 11 72 12 [1,6,0,8,4,0,9,0,3,2] [11,10] [] t168684 = true := by
  decide +kernel
def t168683 : CertTree := (.conflictDup 3 6 6 8)
theorem t168683_ok : checkTreeNode 11 72 12 [1,6,0,8,4,9,10,11,3,2] [] [] t168683 = true := by
  decide +kernel
def t168682 : CertTree := (.conflictDup 2 4 5 7)
theorem t168682_ok : checkTreeNode 11 72 12 [1,6,11,8,4,9,10,0,3,2] [] [] t168682 = true := by
  decide +kernel
def t168681 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t168681_ok : checkTreeNode 11 72 12 [1,6,0,8,4,9,10,0,3,2] [11] [] t168681 = true := by
  decide +kernel
def t168680 : CertTree := (.conflictDup 1 3 7 10)
theorem t168680_ok : checkTreeNode 11 72 12 [1,6,10,8,4,9,0,11,3,2] [] [] t168680 = true := by
  decide +kernel
def t168679 : CertTree := (.conflictDup 1 4 4 7)
theorem t168679_ok : checkTreeNode 11 72 12 [1,6,10,8,4,9,11,0,3,2] [] [] t168679 = true := by
  decide +kernel
def t168678 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t168678_ok : checkTreeNode 11 72 12 [1,6,10,8,4,9,0,0,3,2] [11] [] t168678 = true := by
  decide +kernel
def t168677 : CertTree := (.conflictDup 0 3 7 10)
theorem t168677_ok : checkTreeNode 11 72 12 [1,6,9,8,4,0,10,11,3,2] [] [] t168677 = true := by
  decide +kernel
def t168676 : CertTree := (.conflictDup 2 5 5 7)
theorem t168676_ok : checkTreeNode 11 72 12 [1,6,9,8,4,11,10,0,3,2] [] [] t168676 = true := by
  decide +kernel
def t168675 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t168675_ok : checkTreeNode 11 72 12 [1,6,9,8,4,0,10,0,3,2] [11] [] t168675 = true := by
  decide +kernel
def t168674 : CertTree := (.conflictDup 0 3 7 10)
theorem t168674_ok : checkTreeNode 11 72 12 [1,6,9,8,4,10,0,11,3,2] [] [] t168674 = true := by
  decide +kernel
def t168673 : CertTree := (.conflictDup 2 5 5 7)
theorem t168673_ok : checkTreeNode 11 72 12 [1,6,9,8,4,10,11,0,3,2] [] [] t168673 = true := by
  decide +kernel
def t168672 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x89e39cc)] [])
theorem t168672_ok : checkTreeNode 11 72 12 [1,6,9,8,4,10,0,0,3,2] [11] [] t168672 = true := by
  decide +kernel
def t168671 : CertTree := (.conflictDup 1 3 7 9)
theorem t168671_ok : checkTreeNode 11 72 12 [1,6,8,0,4,0,9,11,3,2] [10] [] t168671 = true := by
  decide +kernel
def t168670 : CertTree := (.conflictDup 0 3 4 6)
theorem t168670_ok : checkTreeNode 11 72 12 [1,6,8,0,4,11,9,0,3,2] [10] [] t168670 = true := by
  decide +kernel
def t168669 : CertTree := (.conflictDup 0 3 3 5)
theorem t168669_ok : checkTreeNode 11 72 12 [1,6,8,11,4,0,9,0,3,2] [10] [] t168669 = true := by
  decide +kernel
def t168668 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168668_ok : checkTreeNode 11 72 12 [1,6,8,0,4,0,9,0,3,2] [11,10] [] t168668 = true := by
  decide +kernel
def t168667 : CertTree := (.conflictDup 1 3 7 9)
theorem t168667_ok : checkTreeNode 11 72 12 [1,6,8,0,4,9,10,11,3,2] [] [] t168667 = true := by
  decide +kernel
def t168666 : CertTree := (.conflictDup 2 4 5 7)
theorem t168666_ok : checkTreeNode 11 72 12 [1,6,8,11,4,9,10,0,3,2] [] [] t168666 = true := by
  decide +kernel
def t168665 : CertTree := (.branch false t196998 [(3,t196999),(7,t197000)])
theorem t168665_ok : checkTreeNode 11 72 12 [1,6,8,0,4,9,10,0,3,2] [11] [] t168665 = true := by
  dsimp only [t168665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196998_ok,t196999_ok,t197000_ok]
  decide +kernel
def t168664 : CertTree := (.conflictDup 1 3 7 9)
theorem t168664_ok : checkTreeNode 11 72 12 [1,6,8,9,4,0,10,11,3,2] [] [] t168664 = true := by
  decide +kernel
def t168663 : CertTree := (.conflictDup 2 5 5 7)
theorem t168663_ok : checkTreeNode 11 72 12 [1,6,8,9,4,11,10,0,3,2] [] [] t168663 = true := by
  decide +kernel
def t168662 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t168662_ok : checkTreeNode 11 72 12 [1,6,8,9,4,0,10,0,3,2] [11] [] t168662 = true := by
  decide +kernel
def t168661 : CertTree := (.conflictDup 4 6 7 9)
theorem t168661_ok : checkTreeNode 11 72 12 [1,6,0,0,4,10,9,11,3,2] [8] [] t168661 = true := by
  decide +kernel
def t168660 : CertTree := (.branch false t196995 [(2,t196996),(7,t196997)])
theorem t168660_ok : checkTreeNode 11 72 12 [1,6,0,11,4,10,9,0,3,2] [8] [] t168660 = true := by
  dsimp only [t168660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196995_ok,t196996_ok,t196997_ok]
  decide +kernel
def t168659 : CertTree := (.dual 3 [(1,p 0xa4202908)] [])
theorem t168659_ok : checkTreeNode 11 72 12 [1,6,11,0,4,10,9,0,3,2] [8] [] t168659 = true := by
  decide +kernel
def t168658 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t168658_ok : checkTreeNode 11 72 12 [1,6,0,0,4,10,9,0,3,2] [11,8] [] t168658 = true := by
  decide +kernel
def t168657 : CertTree := (.conflictDup 3 5 7 9)
theorem t168657_ok : checkTreeNode 11 72 12 [1,6,0,10,4,0,9,11,3,2] [8] [] t168657 = true := by
  decide +kernel
def t168656 : CertTree := (.branch false t196992 [(2,t196993),(7,t196994)])
theorem t168656_ok : checkTreeNode 11 72 12 [1,6,0,10,4,11,9,0,3,2] [8] [] t168656 = true := by
  dsimp only [t168656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196992_ok,t196993_ok,t196994_ok]
  decide +kernel
def t168655 : CertTree := (.branch false t196989 [(5,t196990),(7,t196991)])
theorem t168655_ok : checkTreeNode 11 72 12 [1,6,11,10,4,0,9,0,3,2] [8] [] t168655 = true := by
  dsimp only [t168655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196989_ok,t196990_ok,t196991_ok]
  decide +kernel
def t168654 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168654_ok : checkTreeNode 11 72 12 [1,6,0,10,4,0,9,0,3,2] [11,8] [] t168654 = true := by
  decide +kernel
def t132135 : CertTree := (.advance 7 9 t168760)
theorem t132135_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,9,8,3,2] [] [] t132135 = true := by
  dsimp only [t132135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168760_ok]
  decide +kernel
def t132134 : CertTree := (.advance 7 9 t168759)
theorem t132134_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,9,8,3,2] [] [] t132134 = true := by
  dsimp only [t132134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168759_ok]
  decide +kernel
def t132133 : CertTree := (.conflictDup 0 3 6 8)
theorem t132133_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,9,8,3,2] [] [] t132133 = true := by
  decide +kernel
def t132132 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132132_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,9,8,3,2] [10] [] t132132 = true := by
  decide +kernel
def t132131 : CertTree := (.advance 7 9 t168758)
theorem t132131_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,10,8,3,2] [] [] t132131 = true := by
  dsimp only [t132131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168758_ok]
  decide +kernel
def t132130 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t132130_ok : checkTreeNode 11 72 11 [1,6,9,0,4,10,0,8,3,2] [] [] t132130 = true := by
  decide +kernel
def t132129 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t132129_ok : checkTreeNode 11 72 11 [1,6,9,10,4,0,0,8,3,2] [] [] t132129 = true := by
  decide +kernel
def t132128 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t132128_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,0,8,3,2] [10] [] t132128 = true := by
  decide +kernel
def t132127 : CertTree := (.conflictDup 4 6 7 10)
theorem t132127_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,8,9,3,2] [] [] t132127 = true := by
  decide +kernel
def t132126 : CertTree := (.conflictDup 3 5 7 10)
theorem t132126_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,8,9,3,2] [] [] t132126 = true := by
  decide +kernel
def t132125 : CertTree := (.conflictDup 0 3 6 8)
theorem t132125_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,8,9,3,2] [] [] t132125 = true := by
  decide +kernel
def t132124 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132124_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,8,9,3,2] [10] [] t132124 = true := by
  decide +kernel
def t132123 : CertTree := (.conflictDup 4 6 7 9)
theorem t132123_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,8,10,3,2] [] [] t132123 = true := by
  decide +kernel
def t132122 : CertTree := (.branch false t168755 [(2,t168756),(7,t168757)])
theorem t132122_ok : checkTreeNode 11 72 11 [1,6,0,10,4,9,8,0,3,2] [] [] t132122 = true := by
  dsimp only [t132122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168755_ok,t168756_ok,t168757_ok]
  decide +kernel
def t132121 : CertTree := (.conflictDup 0 3 5 7)
theorem t132121_ok : checkTreeNode 11 72 11 [1,6,10,0,4,9,8,0,3,2] [] [] t132121 = true := by
  decide +kernel
def t132120 : CertTree := (.branch false t168751 [(2,t168752),(3,t168753),(7,t168754)])
theorem t132120_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,8,0,3,2] [10] [] t132120 = true := by
  dsimp only [t132120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168751_ok,t168752_ok,t168753_ok,t168754_ok]
  decide +kernel
def t132119 : CertTree := (.conflictDup 3 5 7 9)
theorem t132119_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,8,10,3,2] [] [] t132119 = true := by
  decide +kernel
def t132118 : CertTree := (.branch false t168748 [(2,t168749),(7,t168750)])
theorem t132118_ok : checkTreeNode 11 72 11 [1,6,0,9,4,10,8,0,3,2] [] [] t132118 = true := by
  dsimp only [t132118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168748_ok,t168749_ok,t168750_ok]
  decide +kernel
def t132117 : CertTree := (.branch false t168745 [(5,t168746),(7,t168747)])
theorem t132117_ok : checkTreeNode 11 72 11 [1,6,10,9,4,0,8,0,3,2] [] [] t132117 = true := by
  dsimp only [t132117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168745_ok,t168746_ok,t168747_ok]
  decide +kernel
def t132116 : CertTree := (.branch false t168741 [(2,t168742),(5,t168743),(7,t168744)])
theorem t132116_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,8,0,3,2] [10] [] t132116 = true := by
  dsimp only [t132116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168741_ok,t168742_ok,t168743_ok,t168744_ok]
  decide +kernel
def t132115 : CertTree := (.conflictDup 1 3 7 10)
theorem t132115_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,8,10,3,2] [] [] t132115 = true := by
  decide +kernel
def t132114 : CertTree := (.branch false t168738 [(3,t168739),(7,t168740)])
theorem t132114_ok : checkTreeNode 11 72 11 [1,6,9,0,4,10,8,0,3,2] [] [] t132114 = true := by
  dsimp only [t132114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168738_ok,t168739_ok,t168740_ok]
  decide +kernel
def t132113 : CertTree := (.branch false t168735 [(5,t168736),(7,t168737)])
theorem t132113_ok : checkTreeNode 11 72 11 [1,6,9,10,4,0,8,0,3,2] [] [] t132113 = true := by
  dsimp only [t132113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168735_ok,t168736_ok,t168737_ok]
  decide +kernel
def t132112 : CertTree := (.branch false t168731 [(3,t168732),(5,t168733),(7,t168734)])
theorem t132112_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,8,0,3,2] [10] [] t132112 = true := by
  dsimp only [t132112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168731_ok,t168732_ok,t168733_ok,t168734_ok]
  decide +kernel
def t132111 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132111_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,8,10,3,2] [9] [] t132111 = true := by
  decide +kernel
def t132110 : CertTree := (.branch false t168727 [(2,t168728),(3,t168729),(7,t168730)])
theorem t132110_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,8,0,3,2] [9] [] t132110 = true := by
  dsimp only [t132110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168727_ok,t168728_ok,t168729_ok,t168730_ok]
  decide +kernel
def t132109 : CertTree := (.branch false t168723 [(2,t168724),(5,t168725),(7,t168726)])
theorem t132109_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,8,0,3,2] [9] [] t132109 = true := by
  dsimp only [t132109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168723_ok,t168724_ok,t168725_ok,t168726_ok]
  decide +kernel
def t132108 : CertTree := (.branch false t168719 [(3,t168720),(5,t168721),(7,t168722)])
theorem t132108_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,8,0,3,2] [9] [] t132108 = true := by
  dsimp only [t132108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168719_ok,t168720_ok,t168721_ok,t168722_ok]
  decide +kernel
def t132107 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132107_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,8,0,3,2] [10,9] [] t132107 = true := by
  decide +kernel
def t132106 : CertTree := (.branch false t168716 [(2,t168717),(3,t168718)])
theorem t132106_ok : checkTreeNode 11 72 11 [1,6,0,0,4,8,9,10,3,2] [] [] t132106 = true := by
  dsimp only [t132106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168716_ok,t168717_ok,t168718_ok]
  decide +kernel
def t132105 : CertTree := (.branch false t168713 [(2,t168714),(7,t168715)])
theorem t132105_ok : checkTreeNode 11 72 11 [1,6,0,10,4,8,9,0,3,2] [] [] t132105 = true := by
  dsimp only [t132105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168713_ok,t168714_ok,t168715_ok]
  decide +kernel
def t132104 : CertTree := (.conflictDup 0 3 5 7)
theorem t132104_ok : checkTreeNode 11 72 11 [1,6,10,0,4,8,9,0,3,2] [] [] t132104 = true := by
  decide +kernel
def t132103 : CertTree := (.branch false t168709 [(2,t168710),(3,t168711),(7,t168712)])
theorem t132103_ok : checkTreeNode 11 72 11 [1,6,0,0,4,8,9,0,3,2] [10] [] t132103 = true := by
  dsimp only [t132103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168709_ok,t168710_ok,t168711_ok,t168712_ok]
  decide +kernel
def t132102 : CertTree := (.conflictDup 3 5 7 9)
theorem t132102_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,0,10,3,2] [] [] t132102 = true := by
  decide +kernel
def t132101 : CertTree := (.branch false t168706 [(2,t168707),(7,t168708)])
theorem t132101_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,10,0,3,2] [] [] t132101 = true := by
  dsimp only [t132101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168706_ok,t168707_ok,t168708_ok]
  decide +kernel
def t132100 : CertTree := (.branch false t168703 [(6,t168704),(7,t168705)])
theorem t132100_ok : checkTreeNode 11 72 11 [1,6,10,9,4,8,0,0,3,2] [] [] t132100 = true := by
  dsimp only [t132100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168703_ok,t168704_ok,t168705_ok]
  decide +kernel
def t132099 : CertTree := (.dual 2 [(1,p 0x4c739c18c6),(1,p 0x739c18c6)] [])
theorem t132099_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,0,0,3,2] [10] [] t132099 = true := by
  decide +kernel
def t132098 : CertTree := (.conflictDup 1 3 7 10)
theorem t132098_ok : checkTreeNode 11 72 11 [1,6,9,0,4,8,0,10,3,2] [] [] t132098 = true := by
  decide +kernel
def t132097 : CertTree := (.branch false t168700 [(3,t168701),(7,t168702)])
theorem t132097_ok : checkTreeNode 11 72 11 [1,6,9,0,4,8,10,0,3,2] [] [] t132097 = true := by
  dsimp only [t132097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168700_ok,t168701_ok,t168702_ok]
  decide +kernel
def t132096 : CertTree := (.branch false t168697 [(6,t168698),(7,t168699)])
theorem t132096_ok : checkTreeNode 11 72 11 [1,6,9,10,4,8,0,0,3,2] [] [] t132096 = true := by
  dsimp only [t132096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168697_ok,t168698_ok,t168699_ok]
  decide +kernel
def t132095 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t132095_ok : checkTreeNode 11 72 11 [1,6,9,0,4,8,0,0,3,2] [10] [] t132095 = true := by
  decide +kernel
def t132094 : CertTree := (.branch false t168694 [(2,t168695),(5,t168696)])
theorem t132094_ok : checkTreeNode 11 72 11 [1,6,0,8,4,0,9,10,3,2] [] [] t132094 = true := by
  dsimp only [t132094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168694_ok,t168695_ok,t168696_ok]
  decide +kernel
def t132093 : CertTree := (.branch false t168691 [(2,t168692),(7,t168693)])
theorem t132093_ok : checkTreeNode 11 72 11 [1,6,0,8,4,10,9,0,3,2] [] [] t132093 = true := by
  dsimp only [t132093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168691_ok,t168692_ok,t168693_ok]
  decide +kernel
def t132092 : CertTree := (.branch false t168688 [(5,t168689),(7,t168690)])
theorem t132092_ok : checkTreeNode 11 72 11 [1,6,10,8,4,0,9,0,3,2] [] [] t132092 = true := by
  dsimp only [t132092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168688_ok,t168689_ok,t168690_ok]
  decide +kernel
def t132091 : CertTree := (.branch false t168684 [(2,t168685),(5,t168686),(7,t168687)])
theorem t132091_ok : checkTreeNode 11 72 11 [1,6,0,8,4,0,9,0,3,2] [10] [] t132091 = true := by
  dsimp only [t132091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168684_ok,t168685_ok,t168686_ok,t168687_ok]
  decide +kernel
def t132090 : CertTree := (.conflictDup 4 6 7 9)
theorem t132090_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,0,10,3,2] [] [] t132090 = true := by
  decide +kernel
def t132089 : CertTree := (.branch false t168681 [(2,t168682),(7,t168683)])
theorem t132089_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,10,0,3,2] [] [] t132089 = true := by
  dsimp only [t132089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168681_ok,t168682_ok,t168683_ok]
  decide +kernel
def t132088 : CertTree := (.branch false t168678 [(6,t168679),(7,t168680)])
theorem t132088_ok : checkTreeNode 11 72 11 [1,6,10,8,4,9,0,0,3,2] [] [] t132088 = true := by
  dsimp only [t132088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168678_ok,t168679_ok,t168680_ok]
  decide +kernel
def t132087 : CertTree := (.dual 2 [(1,p 0x4c739c18c6),(1,p 0x739c18c6)] [])
theorem t132087_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,0,0,3,2] [10] [] t132087 = true := by
  decide +kernel
def t132086 : CertTree := (.conflictDup 1 3 7 10)
theorem t132086_ok : checkTreeNode 11 72 11 [1,6,9,8,4,0,0,10,3,2] [] [] t132086 = true := by
  decide +kernel
def t132085 : CertTree := (.branch false t168675 [(5,t168676),(7,t168677)])
theorem t132085_ok : checkTreeNode 11 72 11 [1,6,9,8,4,0,10,0,3,2] [] [] t132085 = true := by
  dsimp only [t132085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168675_ok,t168676_ok,t168677_ok]
  decide +kernel
def t132084 : CertTree := (.branch false t168672 [(6,t168673),(7,t168674)])
theorem t132084_ok : checkTreeNode 11 72 11 [1,6,9,8,4,10,0,0,3,2] [] [] t132084 = true := by
  dsimp only [t132084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168672_ok,t168673_ok,t168674_ok]
  decide +kernel
def t132083 : CertTree := (.dual 10000 [(294,p 0x2aa9e398a),(1471,p 0x2a89e398a),(588,p 0x2a79e318a),(294,p 0x99e318c),(882,p 0x1e318c)] [])
theorem t132083_ok : checkTreeNode 11 72 11 [1,6,9,8,4,0,0,0,3,2] [10] [] t132083 = true := by
  decide +kernel
def t132082 : CertTree := (.conflictDup 0 3 7 10)
theorem t132082_ok : checkTreeNode 11 72 11 [1,6,8,0,4,0,9,10,3,2] [] [] t132082 = true := by
  decide +kernel
def t132081 : CertTree := (.conflictDup 1 3 4 6)
theorem t132081_ok : checkTreeNode 11 72 11 [1,6,8,0,4,10,9,0,3,2] [] [] t132081 = true := by
  decide +kernel
def t132080 : CertTree := (.conflictDup 1 3 3 5)
theorem t132080_ok : checkTreeNode 11 72 11 [1,6,8,10,4,0,9,0,3,2] [] [] t132080 = true := by
  decide +kernel
def t132079 : CertTree := (.branch false t168668 [(3,t168669),(5,t168670),(7,t168671)])
theorem t132079_ok : checkTreeNode 11 72 11 [1,6,8,0,4,0,9,0,3,2] [10] [] t132079 = true := by
  dsimp only [t132079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168668_ok,t168669_ok,t168670_ok,t168671_ok]
  decide +kernel
def t132078 : CertTree := (.conflictDup 0 3 7 10)
theorem t132078_ok : checkTreeNode 11 72 11 [1,6,8,0,4,9,0,10,3,2] [] [] t132078 = true := by
  decide +kernel
def t132077 : CertTree := (.branch false t168665 [(3,t168666),(7,t168667)])
theorem t132077_ok : checkTreeNode 11 72 11 [1,6,8,0,4,9,10,0,3,2] [] [] t132077 = true := by
  dsimp only [t132077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168665_ok,t168666_ok,t168667_ok]
  decide +kernel
def t132076 : CertTree := (.conflictDup 1 3 3 5)
theorem t132076_ok : checkTreeNode 11 72 11 [1,6,8,10,4,9,0,0,3,2] [] [] t132076 = true := by
  decide +kernel
def t132075 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t132075_ok : checkTreeNode 11 72 11 [1,6,8,0,4,9,0,0,3,2] [10] [] t132075 = true := by
  decide +kernel
def t132074 : CertTree := (.conflictDup 0 3 7 10)
theorem t132074_ok : checkTreeNode 11 72 11 [1,6,8,9,4,0,0,10,3,2] [] [] t132074 = true := by
  decide +kernel
def t132073 : CertTree := (.branch false t168662 [(5,t168663),(7,t168664)])
theorem t132073_ok : checkTreeNode 11 72 11 [1,6,8,9,4,0,10,0,3,2] [] [] t132073 = true := by
  dsimp only [t132073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168662_ok,t168663_ok,t168664_ok]
  decide +kernel
def t132072 : CertTree := (.conflictDup 1 3 4 6)
theorem t132072_ok : checkTreeNode 11 72 11 [1,6,8,9,4,10,0,0,3,2] [] [] t132072 = true := by
  decide +kernel
def t132071 : CertTree := (.dual 10000 [(294,p 0x2aa9e398a),(1471,p 0x2a89e398a),(588,p 0x2a79e318a),(294,p 0x99e318c),(882,p 0x1e318c)] [])
theorem t132071_ok : checkTreeNode 11 72 11 [1,6,8,9,4,0,0,0,3,2] [10] [] t132071 = true := by
  decide +kernel
def t132070 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132070_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,9,10,3,2] [8] [] t132070 = true := by
  decide +kernel
def t132069 : CertTree := (.branch false t168658 [(2,t168659),(3,t168660),(7,t168661)])
theorem t132069_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,9,0,3,2] [8] [] t132069 = true := by
  dsimp only [t132069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168658_ok,t168659_ok,t168660_ok,t168661_ok]
  decide +kernel
def t132068 : CertTree := (.branch false t168654 [(2,t168655),(5,t168656),(7,t168657)])
theorem t132068_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,9,0,3,2] [8] [] t132068 = true := by
  dsimp only [t132068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168654_ok,t168655_ok,t168656_ok,t168657_ok]
  decide +kernel
def t132067 : CertTree := (.dual 10000 [(3333,p 0x52103463142908),(3334,p 0x63182108)] [])
theorem t132067_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,9,0,3,2] [8] [] t132067 = true := by
  decide +kernel
def t132066 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132066_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,9,0,3,2] [10,8] [] t132066 = true := by
  decide +kernel
def t92422 : CertTree := (.branch false t132132 [(2,t132133),(3,t132134),(5,t132135)])
theorem t92422_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,9,8,3,2] [] [] t92422 = true := by
  dsimp only [t92422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132132_ok,t132133_ok,t132134_ok,t132135_ok]
  decide +kernel
def t92421 : CertTree := (.conflictDup 4 6 7 10)
theorem t92421_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,0,8,3,2] [] [] t92421 = true := by
  decide +kernel
def t92420 : CertTree := (.conflictDup 3 5 7 10)
theorem t92420_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,0,8,3,2] [] [] t92420 = true := by
  decide +kernel
def t92419 : CertTree := (.branch false t132128 [(3,t132129),(5,t132130),(6,t132131)])
theorem t92419_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,0,8,3,2] [] [] t92419 = true := by
  dsimp only [t92419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132128_ok,t132129_ok,t132130_ok,t132131_ok]
  decide +kernel
def t92418 : CertTree := (.dual 10001 [(1429,p 0x2678c628b24318818c2),(1428,p 0x1e68c628b1c318818c2),(2857,p 0x3c63182108)] [])
theorem t92418_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,0,8,3,2] [9] [] t92418 = true := by
  decide +kernel
def t92417 : CertTree := (.branch false t132124 [(2,t132125),(3,t132126),(5,t132127)])
theorem t92417_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,8,9,3,2] [] [] t92417 = true := by
  dsimp only [t92417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132124_ok,t132125_ok,t132126_ok,t132127_ok]
  decide +kernel
def t92416 : CertTree := (.branch false t132120 [(2,t132121),(3,t132122),(7,t132123)])
theorem t92416_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,8,0,3,2] [] [] t92416 = true := by
  dsimp only [t92416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132120_ok,t132121_ok,t132122_ok,t132123_ok]
  decide +kernel
def t92415 : CertTree := (.branch false t132116 [(2,t132117),(5,t132118),(7,t132119)])
theorem t92415_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,8,0,3,2] [] [] t92415 = true := by
  dsimp only [t92415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132116_ok,t132117_ok,t132118_ok,t132119_ok]
  decide +kernel
def t92414 : CertTree := (.branch false t132112 [(3,t132113),(5,t132114),(7,t132115)])
theorem t92414_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,8,0,3,2] [] [] t92414 = true := by
  dsimp only [t92414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132112_ok,t132113_ok,t132114_ok,t132115_ok]
  decide +kernel
def t92413 : CertTree := (.branch false t132107 [(2,t132108),(3,t132109),(5,t132110),(7,t132111)])
theorem t92413_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,8,0,3,2] [9] [] t92413 = true := by
  dsimp only [t92413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132107_ok,t132108_ok,t132109_ok,t132110_ok,t132111_ok]
  decide +kernel
def t92412 : CertTree := (.conflictDup 4 6 7 9)
theorem t92412_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,0,9,3,2] [] [] t92412 = true := by
  decide +kernel
def t92411 : CertTree := (.branch false t132103 [(2,t132104),(3,t132105),(7,t132106)])
theorem t92411_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,9,0,3,2] [] [] t92411 = true := by
  dsimp only [t92411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132103_ok,t132104_ok,t132105_ok,t132106_ok]
  decide +kernel
def t92410 : CertTree := (.branch false t132099 [(2,t132100),(6,t132101),(7,t132102)])
theorem t92410_ok : checkTreeNode 11 72 10 [1,6,0,9,4,8,0,0,3,2] [] [] t92410 = true := by
  dsimp only [t92410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132099_ok,t132100_ok,t132101_ok,t132102_ok]
  decide +kernel
def t92409 : CertTree := (.branch false t132095 [(3,t132096),(6,t132097),(7,t132098)])
theorem t92409_ok : checkTreeNode 11 72 10 [1,6,9,0,4,8,0,0,3,2] [] [] t92409 = true := by
  dsimp only [t92409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132095_ok,t132096_ok,t132097_ok,t132098_ok]
  decide +kernel
def t92408 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t92408_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,0,0,3,2] [9] [] t92408 = true := by
  decide +kernel
def t92407 : CertTree := (.conflictDup 3 5 7 9)
theorem t92407_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,0,9,3,2] [] [] t92407 = true := by
  decide +kernel
def t92406 : CertTree := (.branch false t132091 [(2,t132092),(5,t132093),(7,t132094)])
theorem t92406_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,9,0,3,2] [] [] t92406 = true := by
  dsimp only [t92406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132091_ok,t132092_ok,t132093_ok,t132094_ok]
  decide +kernel
def t92405 : CertTree := (.branch false t132087 [(2,t132088),(6,t132089),(7,t132090)])
theorem t92405_ok : checkTreeNode 11 72 10 [1,6,0,8,4,9,0,0,3,2] [] [] t92405 = true := by
  dsimp only [t92405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132087_ok,t132088_ok,t132089_ok,t132090_ok]
  decide +kernel
def t92404 : CertTree := (.branch false t132083 [(5,t132084),(6,t132085),(7,t132086)])
theorem t92404_ok : checkTreeNode 11 72 10 [1,6,9,8,4,0,0,0,3,2] [] [] t92404 = true := by
  dsimp only [t92404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132083_ok,t132084_ok,t132085_ok,t132086_ok]
  decide +kernel
def t92403 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t92403_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,0,0,3,2] [9] [] t92403 = true := by
  decide +kernel
def t92402 : CertTree := (.conflictDup 1 3 7 10)
theorem t92402_ok : checkTreeNode 11 72 10 [1,6,8,0,4,0,0,9,3,2] [] [] t92402 = true := by
  decide +kernel
def t92401 : CertTree := (.branch false t132079 [(3,t132080),(5,t132081),(7,t132082)])
theorem t92401_ok : checkTreeNode 11 72 10 [1,6,8,0,4,0,9,0,3,2] [] [] t92401 = true := by
  dsimp only [t92401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132079_ok,t132080_ok,t132081_ok,t132082_ok]
  decide +kernel
def t92400 : CertTree := (.branch false t132075 [(3,t132076),(6,t132077),(7,t132078)])
theorem t92400_ok : checkTreeNode 11 72 10 [1,6,8,0,4,9,0,0,3,2] [] [] t92400 = true := by
  dsimp only [t92400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132075_ok,t132076_ok,t132077_ok,t132078_ok]
  decide +kernel
def t92399 : CertTree := (.branch false t132071 [(5,t132072),(6,t132073),(7,t132074)])
theorem t92399_ok : checkTreeNode 11 72 10 [1,6,8,9,4,0,0,0,3,2] [] [] t92399 = true := by
  dsimp only [t92399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132071_ok,t132072_ok,t132073_ok,t132074_ok]
  decide +kernel
def t92398 : CertTree := (.dual 10000 [(1667,p 0x153cf18c5162106),(1666,p 0x54f3463142908),(1667,p 0x3c63182108)] [])
theorem t92398_ok : checkTreeNode 11 72 10 [1,6,8,0,4,0,0,0,3,2] [9] [] t92398 = true := by
  decide +kernel
def t92397 : CertTree := (.dual 10001 [(1429,p 0x2678c628b24318818c2),(1428,p 0x1e68c628b1c318818c2),(2857,p 0x3c63182108)] [])
theorem t92397_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,0,9,3,2] [8] [] t92397 = true := by
  decide +kernel
def t92396 : CertTree := (.branch false t132066 [(2,t132067),(3,t132068),(5,t132069),(7,t132070)])
theorem t92396_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,9,0,3,2] [8] [] t92396 = true := by
  dsimp only [t92396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132066_ok,t132067_ok,t132068_ok,t132069_ok,t132070_ok]
  decide +kernel
def t92395 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t92395_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,0,0,3,2] [8] [] t92395 = true := by
  decide +kernel
def t92394 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t92394_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,0,0,3,2] [8] [] t92394 = true := by
  decide +kernel
def t92393 : CertTree := (.dual 10000 [(1667,p 0x153cf18c5162106),(1666,p 0x54f3463142908),(1667,p 0x3c63182108)] [])
theorem t92393_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,0,0,3,2] [8] [] t92393 = true := by
  decide +kernel
def t92392 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t92392_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,0,0,3,2] [9,8] [] t92392 = true := by
  decide +kernel
def t55918 : CertTree := (.branch false t92418 [(2,t92419),(3,t92420),(5,t92421),(6,t92422)])
theorem t55918_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,0,8,3,2] [] [] t55918 = true := by
  dsimp only [t55918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92418_ok,t92419_ok,t92420_ok,t92421_ok,t92422_ok]
  decide +kernel
def t55917 : CertTree := (.branch false t92413 [(2,t92414),(3,t92415),(5,t92416),(7,t92417)])
theorem t55917_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,8,0,3,2] [] [] t55917 = true := by
  dsimp only [t55917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92413_ok,t92414_ok,t92415_ok,t92416_ok,t92417_ok]
  decide +kernel
def t55916 : CertTree := (.branch false t92408 [(2,t92409),(3,t92410),(6,t92411),(7,t92412)])
theorem t55916_ok : checkTreeNode 11 72 9 [1,6,0,0,4,8,0,0,3,2] [] [] t55916 = true := by
  dsimp only [t55916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92408_ok,t92409_ok,t92410_ok,t92411_ok,t92412_ok]
  decide +kernel
def t55915 : CertTree := (.branch false t92403 [(2,t92404),(5,t92405),(6,t92406),(7,t92407)])
theorem t55915_ok : checkTreeNode 11 72 9 [1,6,0,8,4,0,0,0,3,2] [] [] t55915 = true := by
  dsimp only [t55915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92403_ok,t92404_ok,t92405_ok,t92406_ok,t92407_ok]
  decide +kernel
def t55914 : CertTree := (.branch false t92398 [(3,t92399),(5,t92400),(6,t92401),(7,t92402)])
theorem t55914_ok : checkTreeNode 11 72 9 [1,6,8,0,4,0,0,0,3,2] [] [] t55914 = true := by
  dsimp only [t55914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92398_ok,t92399_ok,t92400_ok,t92401_ok,t92402_ok]
  decide +kernel
def t55913 : CertTree := (.branch false t92392 [(2,t92393),(3,t92394),(5,t92395),(6,t92396),(7,t92397)])
theorem t55913_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,0,0,3,2] [8] [] t55913 = true := by
  dsimp only [t55913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92392_ok,t92393_ok,t92394_ok,t92395_ok,t92396_ok,t92397_ok]
  decide +kernel
def t28870 : CertTree := (.branch false t55913 [(2,t55914),(3,t55915),(5,t55916),(6,t55917),(7,t55918)])
theorem t28870_ok : checkTreeNode 11 72 8 [1,6,0,0,4,0,0,0,3,2] [] [] t28870 = true := by
  dsimp only [t28870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55913_ok,t55914_ok,t55915_ok,t55916_ok,t55917_ok,t55918_ok]
  decide +kernel
def t12061 : CertTree := (.advance 0 2 t28870)
theorem t12061_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,0,0,3,2] [] [] t12061 = true := by
  dsimp only [t12061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28870_ok]
  decide +kernel
end Pure11L72
