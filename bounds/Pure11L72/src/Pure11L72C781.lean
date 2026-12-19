import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229353 : CertTree := (.conflictDup 3 6 7 9)
theorem t229353_ok : checkTreeNode 11 72 17 [1,9,14,8,4,7,6,16,3,2] [15] [] t229353 = true := by
  decide +kernel
def t229352 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229352_ok : checkTreeNode 11 72 17 [1,9,14,8,4,7,6,0,3,2] [16,15] [] t229352 = true := by
  decide +kernel
def t229351 : CertTree := (.conflictDup 0 3 6 10)
theorem t229351_ok : checkTreeNode 11 72 17 [1,9,16,8,4,7,6,15,3,2] [14] [] t229351 = true := by
  decide +kernel
def t229350 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229350_ok : checkTreeNode 11 72 17 [1,9,0,8,4,7,6,15,3,2] [16,14] [] t229350 = true := by
  decide +kernel
def t229349 : CertTree := (.conflictDup 3 6 7 9)
theorem t229349_ok : checkTreeNode 11 72 17 [1,9,13,7,4,8,6,16,3,2] [15] [] t229349 = true := by
  decide +kernel
def t229348 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229348_ok : checkTreeNode 11 72 17 [1,9,13,7,4,8,6,0,3,2] [16,15] [] t229348 = true := by
  decide +kernel
def t227398 : CertTree := (.conflictDup 2 5 6 10)
theorem t227398_ok : checkTreeNode 11 72 16 [1,9,14,8,4,7,6,15,3,2] [] [] t227398 = true := by
  decide +kernel
def t227397 : CertTree := (.branch false t229352 [(7,t229353)])
theorem t227397_ok : checkTreeNode 11 72 16 [1,9,14,8,4,7,6,0,3,2] [15] [] t227397 = true := by
  dsimp only [t227397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229352_ok,t229353_ok]
  decide +kernel
def t227396 : CertTree := (.branch false t229350 [(2,t229351)])
theorem t227396_ok : checkTreeNode 11 72 16 [1,9,0,8,4,7,6,15,3,2] [14] [] t227396 = true := by
  dsimp only [t227396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229350_ok,t229351_ok]
  decide +kernel
def t227395 : CertTree := (.conflictDup 0 3 3 7)
theorem t227395_ok : checkTreeNode 11 72 16 [1,9,15,8,4,7,6,0,3,2] [14] [] t227395 = true := by
  decide +kernel
def t227394 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227394_ok : checkTreeNode 11 72 16 [1,9,0,8,4,7,6,0,3,2] [15,14] [] t227394 = true := by
  decide +kernel
def t227393 : CertTree := (.conflictDup 1 3 7 9)
theorem t227393_ok : checkTreeNode 11 72 16 [1,8,10,12,4,7,6,15,3,2] [14] [] t227393 = true := by
  decide +kernel
def t227392 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227392_ok : checkTreeNode 11 72 16 [1,8,10,12,4,7,6,0,3,2] [15,14] [] t227392 = true := by
  decide +kernel
def t227391 : CertTree := (.conflictDup 2 4 7 10)
theorem t227391_ok : checkTreeNode 11 72 16 [1,9,13,7,4,8,6,15,3,2] [] [] t227391 = true := by
  decide +kernel
def t227390 : CertTree := (.branch false t229348 [(7,t229349)])
theorem t227390_ok : checkTreeNode 11 72 16 [1,9,13,7,4,8,6,0,3,2] [15] [] t227390 = true := by
  dsimp only [t227390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229348_ok,t229349_ok]
  decide +kernel
def t227389 : CertTree := (.conflictDup 4 7 7 9)
theorem t227389_ok : checkTreeNode 11 72 16 [1,9,0,7,4,8,6,15,3,2] [13] [] t227389 = true := by
  decide +kernel
def t227388 : CertTree := (.conflictDup 0 3 3 7)
theorem t227388_ok : checkTreeNode 11 72 16 [1,9,15,7,4,8,6,0,3,2] [13] [] t227388 = true := by
  decide +kernel
def t227387 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227387_ok : checkTreeNode 11 72 16 [1,9,0,7,4,8,6,0,3,2] [15,13] [] t227387 = true := by
  decide +kernel
def t223755 : CertTree := (.conflictDup 3 6 7 10)
theorem t223755_ok : checkTreeNode 11 72 15 [1,9,0,8,4,7,6,14,3,2] [] [] t223755 = true := by
  decide +kernel
def t223754 : CertTree := (.branch false t227397 [(7,t227398)])
theorem t223754_ok : checkTreeNode 11 72 15 [1,9,14,8,4,7,6,0,3,2] [] [] t223754 = true := by
  dsimp only [t223754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227397_ok,t227398_ok]
  decide +kernel
def t223753 : CertTree := (.branch false t227394 [(2,t227395),(7,t227396)])
theorem t223753_ok : checkTreeNode 11 72 15 [1,9,0,8,4,7,6,0,3,2] [14] [] t223753 = true := by
  dsimp only [t223753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227394_ok,t227395_ok,t227396_ok]
  decide +kernel
def t223752 : CertTree := (.conflictDup 0 3 7 10)
theorem t223752_ok : checkTreeNode 11 72 15 [1,8,10,12,4,7,6,14,3,2] [] [] t223752 = true := by
  decide +kernel
def t223751 : CertTree := (.branch false t227392 [(7,t227393)])
theorem t223751_ok : checkTreeNode 11 72 15 [1,8,10,12,4,7,6,0,3,2] [14] [] t223751 = true := by
  dsimp only [t223751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227392_ok,t227393_ok]
  decide +kernel
def t223750 : CertTree := (.conflictDup 0 3 7 10)
theorem t223750_ok : checkTreeNode 11 72 15 [1,8,10,0,4,7,6,14,3,2] [12] [] t223750 = true := by
  decide +kernel
def t223749 : CertTree := (.conflictDup 1 3 3 5)
theorem t223749_ok : checkTreeNode 11 72 15 [1,8,10,14,4,7,6,0,3,2] [12] [] t223749 = true := by
  decide +kernel
def t223748 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223748_ok : checkTreeNode 11 72 15 [1,8,10,0,4,7,6,0,3,2] [14,12] [] t223748 = true := by
  decide +kernel
def t223747 : CertTree := (.branch false t227390 [(7,t227391)])
theorem t223747_ok : checkTreeNode 11 72 15 [1,9,13,7,4,8,6,0,3,2] [] [] t223747 = true := by
  dsimp only [t223747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227390_ok,t227391_ok]
  decide +kernel
def t223746 : CertTree := (.branch false t227387 [(2,t227388),(7,t227389)])
theorem t223746_ok : checkTreeNode 11 72 15 [1,9,0,7,4,8,6,0,3,2] [13] [] t223746 = true := by
  dsimp only [t223746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227387_ok,t227388_ok,t227389_ok]
  decide +kernel
def t223745 : CertTree := (.conflictDup 4 7 7 10)
theorem t223745_ok : checkTreeNode 11 72 15 [1,7,10,12,4,9,6,14,3,2] [11] [] t223745 = true := by
  decide +kernel
def t223744 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223744_ok : checkTreeNode 11 72 15 [1,7,10,12,4,9,6,0,3,2] [14,11] [] t223744 = true := by
  decide +kernel
def t215073 : CertTree := (.conflictDup 2 5 5 8)
theorem t215073_ok : checkTreeNode 11 72 14 [1,0,7,13,4,8,10,6,3,2] [] [] t215073 = true := by
  decide +kernel
def t215072 : CertTree := (.conflictDup 0 3 6 10)
theorem t215072_ok : checkTreeNode 11 72 14 [1,13,7,0,4,8,10,6,3,2] [] [] t215072 = true := by
  decide +kernel
def t215071 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t215071_ok : checkTreeNode 11 72 14 [1,0,7,0,4,8,10,6,3,2] [13] [] t215071 = true := by
  decide +kernel
def t215070 : CertTree := (.conflictDup 3 6 6 9)
theorem t215070_ok : checkTreeNode 11 72 14 [1,0,7,10,4,8,13,6,3,2] [] [] t215070 = true := by
  decide +kernel
def t215069 : CertTree := (.conflictDup 0 2 3 5)
theorem t215069_ok : checkTreeNode 11 72 14 [1,13,7,10,4,8,0,6,3,2] [] [] t215069 = true := by
  decide +kernel
def t215068 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t215068_ok : checkTreeNode 11 72 14 [1,0,7,10,4,8,0,6,3,2] [13] [] t215068 = true := by
  decide +kernel
def t215067 : CertTree := (.conflictDup 3 6 6 9)
theorem t215067_ok : checkTreeNode 11 72 14 [1,0,7,8,4,10,13,6,3,2] [] [] t215067 = true := by
  decide +kernel
def t215066 : CertTree := (.conflictDup 0 2 4 6)
theorem t215066_ok : checkTreeNode 11 72 14 [1,13,7,8,4,10,0,6,3,2] [] [] t215066 = true := by
  decide +kernel
def t215065 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t215065_ok : checkTreeNode 11 72 14 [1,0,7,8,4,10,0,6,3,2] [13] [] t215065 = true := by
  decide +kernel
def t215064 : CertTree := (.branch false t223753 [(2,t223754),(7,t223755)])
theorem t215064_ok : checkTreeNode 11 72 14 [1,9,0,8,4,7,6,0,3,2] [] [] t215064 = true := by
  dsimp only [t215064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223753_ok,t223754_ok,t223755_ok]
  decide +kernel
def t215063 : CertTree := (.branch false t223751 [(7,t223752)])
theorem t215063_ok : checkTreeNode 11 72 14 [1,8,10,12,4,7,6,0,3,2] [] [] t215063 = true := by
  dsimp only [t215063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223751_ok,t223752_ok]
  decide +kernel
def t215062 : CertTree := (.branch false t223748 [(3,t223749),(7,t223750)])
theorem t215062_ok : checkTreeNode 11 72 14 [1,8,10,0,4,7,6,0,3,2] [12] [] t215062 = true := by
  dsimp only [t215062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223748_ok,t223749_ok,t223750_ok]
  decide +kernel
def t215061 : CertTree := (.conflictDup 4 7 7 10)
theorem t215061_ok : checkTreeNode 11 72 14 [1,9,0,7,4,8,6,13,3,2] [] [] t215061 = true := by
  decide +kernel
def t215060 : CertTree := (.advance 5 7 t223747)
theorem t215060_ok : checkTreeNode 11 72 14 [1,9,13,7,4,8,6,0,3,2] [] [] t215060 = true := by
  dsimp only [t215060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223747_ok]
  decide +kernel
def t215059 : CertTree := (.advance 5 7 t223746)
theorem t215059_ok : checkTreeNode 11 72 14 [1,9,0,7,4,8,6,0,3,2] [13] [] t215059 = true := by
  dsimp only [t215059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223746_ok]
  decide +kernel
def t215058 : CertTree := (.conflictDup 5 7 7 9)
theorem t215058_ok : checkTreeNode 11 72 14 [1,8,0,7,4,10,6,13,3,2] [12] [] t215058 = true := by
  decide +kernel
def t215057 : CertTree := (.conflictDup 2 4 4 7)
theorem t215057_ok : checkTreeNode 11 72 14 [1,8,13,7,4,10,6,0,3,2] [12] [] t215057 = true := by
  decide +kernel
def t215056 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215056_ok : checkTreeNode 11 72 14 [1,8,0,7,4,10,6,0,3,2] [13,12] [] t215056 = true := by
  decide +kernel
def t215055 : CertTree := (.conflictDup 4 6 7 10)
theorem t215055_ok : checkTreeNode 11 72 14 [1,8,0,7,4,13,6,12,3,2] [10] [] t215055 = true := by
  decide +kernel
def t215054 : CertTree := (.conflictDup 1 3 6 9)
theorem t215054_ok : checkTreeNode 11 72 14 [1,8,13,7,4,0,6,12,3,2] [10] [] t215054 = true := by
  decide +kernel
def t215053 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215053_ok : checkTreeNode 11 72 14 [1,8,0,7,4,0,6,12,3,2] [13,10] [] t215053 = true := by
  decide +kernel
def t215052 : CertTree := (.conflictDup 5 7 7 10)
theorem t215052_ok : checkTreeNode 11 72 14 [1,8,0,7,4,12,6,13,3,2] [10] [] t215052 = true := by
  decide +kernel
def t215051 : CertTree := (.conflictDup 0 3 4 7)
theorem t215051_ok : checkTreeNode 11 72 14 [1,8,13,7,4,12,6,0,3,2] [10] [] t215051 = true := by
  decide +kernel
def t215050 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215050_ok : checkTreeNode 11 72 14 [1,8,0,7,4,12,6,0,3,2] [13,10] [] t215050 = true := by
  decide +kernel
def t215049 : CertTree := (.conflictDup 2 4 6 8)
theorem t215049_ok : checkTreeNode 11 72 14 [1,8,12,7,4,0,6,13,3,2] [10] [] t215049 = true := by
  decide +kernel
def t215048 : CertTree := (.conflictDup 2 4 5 7)
theorem t215048_ok : checkTreeNode 11 72 14 [1,8,12,7,4,13,6,0,3,2] [10] [] t215048 = true := by
  decide +kernel
def t215047 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t215047_ok : checkTreeNode 11 72 14 [1,8,12,7,4,0,6,0,3,2] [13,10] [] t215047 = true := by
  decide +kernel
def t215046 : CertTree := (.conflictDup 4 7 7 10)
theorem t215046_ok : checkTreeNode 11 72 14 [1,9,7,0,4,8,6,13,3,2] [11] [] t215046 = true := by
  decide +kernel
def t215045 : CertTree := (.conflictDup 0 3 3 5)
theorem t215045_ok : checkTreeNode 11 72 14 [1,9,7,13,4,8,6,0,3,2] [11] [] t215045 = true := by
  decide +kernel
def t215044 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215044_ok : checkTreeNode 11 72 14 [1,9,7,0,4,8,6,0,3,2] [13,11] [] t215044 = true := by
  decide +kernel
def t215043 : CertTree := (.branch false t223744 [(7,t223745)])
theorem t215043_ok : checkTreeNode 11 72 14 [1,7,10,12,4,9,6,0,3,2] [11] [] t215043 = true := by
  dsimp only [t215043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223744_ok,t223745_ok]
  decide +kernel
def t215042 : CertTree := (.conflictDup 2 4 6 9)
theorem t215042_ok : checkTreeNode 11 72 14 [1,7,12,10,4,11,6,13,3,2] [9] [] t215042 = true := by
  decide +kernel
def t215041 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215041_ok : checkTreeNode 11 72 14 [1,7,12,10,4,11,6,0,3,2] [13,9] [] t215041 = true := by
  decide +kernel
def t197226 : CertTree := (.branch false t215071 [(1,t215072),(3,t215073)])
theorem t197226_ok : checkTreeNode 11 72 13 [1,0,7,0,4,8,10,6,3,2] [] [] t197226 = true := by
  dsimp only [t197226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215071_ok,t215072_ok,t215073_ok]
  decide +kernel
def t197225 : CertTree := (.branch false t215068 [(1,t215069),(6,t215070)])
theorem t197225_ok : checkTreeNode 11 72 13 [1,0,7,10,4,8,0,6,3,2] [] [] t197225 = true := by
  dsimp only [t197225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215068_ok,t215069_ok,t215070_ok]
  decide +kernel
def t197224 : CertTree := (.branch false t215065 [(1,t215066),(6,t215067)])
theorem t197224_ok : checkTreeNode 11 72 13 [1,0,7,8,4,10,0,6,3,2] [] [] t197224 = true := by
  dsimp only [t197224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215065_ok,t215066_ok,t215067_ok]
  decide +kernel
def t197223 : CertTree := (.advance 5 7 t215064)
theorem t197223_ok : checkTreeNode 11 72 13 [1,9,0,8,4,7,6,0,3,2] [] [] t197223 = true := by
  dsimp only [t197223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215064_ok]
  decide +kernel
def t197222 : CertTree := (.conflictDup 4 7 7 10)
theorem t197222_ok : checkTreeNode 11 72 13 [1,8,0,10,4,7,6,12,3,2] [] [] t197222 = true := by
  decide +kernel
def t197221 : CertTree := (.conflictDup 0 3 3 6)
theorem t197221_ok : checkTreeNode 11 72 13 [1,8,12,10,4,7,6,0,3,2] [] [] t197221 = true := by
  decide +kernel
def t197220 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t197220_ok : checkTreeNode 11 72 13 [1,8,0,10,4,7,6,0,3,2] [12] [] t197220 = true := by
  decide +kernel
def t197219 : CertTree := (.conflictDup 4 7 7 10)
theorem t197219_ok : checkTreeNode 11 72 13 [1,8,10,0,4,7,6,12,3,2] [] [] t197219 = true := by
  decide +kernel
def t197218 : CertTree := (.advance 5 7 t215063)
theorem t197218_ok : checkTreeNode 11 72 13 [1,8,10,12,4,7,6,0,3,2] [] [] t197218 = true := by
  dsimp only [t197218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215063_ok]
  decide +kernel
def t197217 : CertTree := (.advance 5 7 t215062)
theorem t197217_ok : checkTreeNode 11 72 13 [1,8,10,0,4,7,6,0,3,2] [12] [] t197217 = true := by
  dsimp only [t197217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215062_ok]
  decide +kernel
def t197216 : CertTree := (.branch false t215059 [(2,t215060),(7,t215061)])
theorem t197216_ok : checkTreeNode 11 72 13 [1,9,0,7,4,8,6,0,3,2] [] [] t197216 = true := by
  dsimp only [t197216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215059_ok,t215060_ok,t215061_ok]
  decide +kernel
def t197215 : CertTree := (.conflictDup 1 3 7 10)
theorem t197215_ok : checkTreeNode 11 72 13 [1,9,8,7,4,0,6,12,3,2] [] [] t197215 = true := by
  decide +kernel
def t197214 : CertTree := (.conflictDup 0 3 5 7)
theorem t197214_ok : checkTreeNode 11 72 13 [1,9,8,7,4,12,6,0,3,2] [] [] t197214 = true := by
  decide +kernel
def t197213 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t197213_ok : checkTreeNode 11 72 13 [1,9,8,7,4,0,6,0,3,2] [12] [] t197213 = true := by
  decide +kernel
def t197212 : CertTree := (.conflictDup 4 6 6 8)
theorem t197212_ok : checkTreeNode 11 72 13 [1,8,0,7,4,12,6,10,3,2] [] [] t197212 = true := by
  decide +kernel
def t197211 : CertTree := (.conflictDup 0 3 6 10)
theorem t197211_ok : checkTreeNode 11 72 13 [1,8,12,7,4,0,6,10,3,2] [] [] t197211 = true := by
  decide +kernel
def t197210 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t197210_ok : checkTreeNode 11 72 13 [1,8,0,7,4,0,6,10,3,2] [12] [] t197210 = true := by
  decide +kernel
def t197209 : CertTree := (.conflictDup 3 6 6 9)
theorem t197209_ok : checkTreeNode 11 72 13 [1,8,0,7,4,10,6,12,3,2] [] [] t197209 = true := by
  decide +kernel
def t197208 : CertTree := (.conflictDup 1 3 4 7)
theorem t197208_ok : checkTreeNode 11 72 13 [1,8,12,7,4,10,6,0,3,2] [] [] t197208 = true := by
  decide +kernel
def t197207 : CertTree := (.branch false t215056 [(2,t215057),(7,t215058)])
theorem t197207_ok : checkTreeNode 11 72 13 [1,8,0,7,4,10,6,0,3,2] [12] [] t197207 = true := by
  dsimp only [t197207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215056_ok,t215057_ok,t215058_ok]
  decide +kernel
def t197206 : CertTree := (.conflictDup 2 4 7 10)
theorem t197206_ok : checkTreeNode 11 72 13 [1,8,10,7,4,0,6,12,3,2] [] [] t197206 = true := by
  decide +kernel
def t197205 : CertTree := (.conflictDup 1 3 5 7)
theorem t197205_ok : checkTreeNode 11 72 13 [1,8,10,7,4,12,6,0,3,2] [] [] t197205 = true := by
  decide +kernel
def t197204 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t197204_ok : checkTreeNode 11 72 13 [1,8,10,7,4,0,6,0,3,2] [12] [] t197204 = true := by
  decide +kernel
def t197203 : CertTree := (.branch false t215053 [(2,t215054),(5,t215055)])
theorem t197203_ok : checkTreeNode 11 72 13 [1,8,0,7,4,0,6,12,3,2] [10] [] t197203 = true := by
  dsimp only [t197203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215053_ok,t215054_ok,t215055_ok]
  decide +kernel
def t197202 : CertTree := (.branch false t215050 [(2,t215051),(7,t215052)])
theorem t197202_ok : checkTreeNode 11 72 13 [1,8,0,7,4,12,6,0,3,2] [10] [] t197202 = true := by
  dsimp only [t197202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215050_ok,t215051_ok,t215052_ok]
  decide +kernel
def t197201 : CertTree := (.branch false t215047 [(5,t215048),(7,t215049)])
theorem t197201_ok : checkTreeNode 11 72 13 [1,8,12,7,4,0,6,0,3,2] [10] [] t197201 = true := by
  dsimp only [t197201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215047_ok,t215048_ok,t215049_ok]
  decide +kernel
def t197200 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t197200_ok : checkTreeNode 11 72 13 [1,8,0,7,4,0,6,0,3,2] [12,10] [] t197200 = true := by
  decide +kernel
def t197199 : CertTree := (.branch false t215044 [(3,t215045),(7,t215046)])
theorem t197199_ok : checkTreeNode 11 72 13 [1,9,7,0,4,8,6,0,3,2] [11] [] t197199 = true := by
  dsimp only [t197199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215044_ok,t215045_ok,t215046_ok]
  decide +kernel
def t197198 : CertTree := (.conflictDup 1 3 7 10)
theorem t197198_ok : checkTreeNode 11 72 13 [1,10,7,0,4,9,6,12,3,2] [8] [] t197198 = true := by
  decide +kernel
def t197197 : CertTree := (.conflictDup 2 4 4 7)
theorem t197197_ok : checkTreeNode 11 72 13 [1,10,7,12,4,9,6,0,3,2] [8] [] t197197 = true := by
  decide +kernel
def t197196 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197196_ok : checkTreeNode 11 72 13 [1,10,7,0,4,9,6,0,3,2] [12,8] [] t197196 = true := by
  decide +kernel
def t197195 : CertTree := (.conflictDup 5 7 7 9)
theorem t197195_ok : checkTreeNode 11 72 13 [1,7,0,10,4,9,6,12,3,2] [11] [] t197195 = true := by
  decide +kernel
def t197194 : CertTree := (.conflictDup 1 3 4 7)
theorem t197194_ok : checkTreeNode 11 72 13 [1,7,12,10,4,9,6,0,3,2] [11] [] t197194 = true := by
  decide +kernel
def t197193 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197193_ok : checkTreeNode 11 72 13 [1,7,0,10,4,9,6,0,3,2] [12,11] [] t197193 = true := by
  decide +kernel
def t197192 : CertTree := (.conflictDup 1 3 7 10)
theorem t197192_ok : checkTreeNode 11 72 13 [1,7,10,0,4,9,6,12,3,2] [11] [] t197192 = true := by
  decide +kernel
def t197191 : CertTree := (.advance 4 6 t215043)
theorem t197191_ok : checkTreeNode 11 72 13 [1,7,10,12,4,9,6,0,3,2] [11] [] t197191 = true := by
  dsimp only [t197191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215043_ok]
  decide +kernel
def t197190 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197190_ok : checkTreeNode 11 72 13 [1,7,10,0,4,9,6,0,3,2] [12,11] [] t197190 = true := by
  decide +kernel
def t197189 : CertTree := (.conflictDup 3 6 6 10)
theorem t197189_ok : checkTreeNode 11 72 13 [1,7,0,9,4,10,6,12,3,2] [11] [] t197189 = true := by
  decide +kernel
def t197188 : CertTree := (.conflictDup 0 3 4 7)
theorem t197188_ok : checkTreeNode 11 72 13 [1,7,12,9,4,10,6,0,3,2] [11] [] t197188 = true := by
  decide +kernel
def t197187 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197187_ok : checkTreeNode 11 72 13 [1,7,0,9,4,10,6,0,3,2] [12,11] [] t197187 = true := by
  decide +kernel
def t197186 : CertTree := (.conflictDup 1 3 7 10)
theorem t197186_ok : checkTreeNode 11 72 13 [1,7,10,9,4,0,6,12,3,2] [11] [] t197186 = true := by
  decide +kernel
def t197185 : CertTree := (.conflictDup 0 3 5 7)
theorem t197185_ok : checkTreeNode 11 72 13 [1,7,10,9,4,12,6,0,3,2] [11] [] t197185 = true := by
  decide +kernel
def t197184 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197184_ok : checkTreeNode 11 72 13 [1,7,10,9,4,0,6,0,3,2] [12,11] [] t197184 = true := by
  decide +kernel
def t197183 : CertTree := (.conflictDup 5 7 7 10)
theorem t197183_ok : checkTreeNode 11 72 13 [1,7,0,9,4,11,6,12,3,2] [10] [] t197183 = true := by
  decide +kernel
def t197182 : CertTree := (.conflictDup 2 4 4 7)
theorem t197182_ok : checkTreeNode 11 72 13 [1,7,12,9,4,11,6,0,3,2] [10] [] t197182 = true := by
  decide +kernel
def t197181 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197181_ok : checkTreeNode 11 72 13 [1,7,0,9,4,11,6,0,3,2] [12,10] [] t197181 = true := by
  decide +kernel
def t197180 : CertTree := (.conflictDup 1 3 6 8)
theorem t197180_ok : checkTreeNode 11 72 13 [1,7,11,9,4,0,6,12,3,2] [10] [] t197180 = true := by
  decide +kernel
def t197179 : CertTree := (.conflictDup 1 3 5 7)
theorem t197179_ok : checkTreeNode 11 72 13 [1,7,11,9,4,12,6,0,3,2] [10] [] t197179 = true := by
  decide +kernel
def t197178 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197178_ok : checkTreeNode 11 72 13 [1,7,11,9,4,0,6,0,3,2] [12,10] [] t197178 = true := by
  decide +kernel
def t197177 : CertTree := (.conflictDup 0 3 7 10)
theorem t197177_ok : checkTreeNode 11 72 13 [1,7,9,10,4,0,6,12,3,2] [11] [] t197177 = true := by
  decide +kernel
def t197176 : CertTree := (.conflictDup 1 3 4 6)
theorem t197176_ok : checkTreeNode 11 72 13 [1,7,9,10,4,12,6,0,3,2] [11] [] t197176 = true := by
  decide +kernel
def t197175 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197175_ok : checkTreeNode 11 72 13 [1,7,9,10,4,0,6,0,3,2] [12,11] [] t197175 = true := by
  decide +kernel
def t197174 : CertTree := (.conflictDup 0 3 7 10)
theorem t197174_ok : checkTreeNode 11 72 13 [1,7,9,11,4,0,6,12,3,2] [10] [] t197174 = true := by
  decide +kernel
def t197173 : CertTree := (.conflictDup 1 3 4 6)
theorem t197173_ok : checkTreeNode 11 72 13 [1,7,9,11,4,12,6,0,3,2] [10] [] t197173 = true := by
  decide +kernel
def t197172 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197172_ok : checkTreeNode 11 72 13 [1,7,9,11,4,0,6,0,3,2] [12,10] [] t197172 = true := by
  decide +kernel
def t197171 : CertTree := (.conflictDup 3 5 7 9)
theorem t197171_ok : checkTreeNode 11 72 13 [1,7,0,11,4,10,6,12,3,2] [9] [] t197171 = true := by
  decide +kernel
def t197170 : CertTree := (.conflictDup 0 3 4 7)
theorem t197170_ok : checkTreeNode 11 72 13 [1,7,12,11,4,10,6,0,3,2] [9] [] t197170 = true := by
  decide +kernel
def t197169 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197169_ok : checkTreeNode 11 72 13 [1,7,0,11,4,10,6,0,3,2] [12,9] [] t197169 = true := by
  decide +kernel
def t197168 : CertTree := (.conflictDup 1 3 6 8)
theorem t197168_ok : checkTreeNode 11 72 13 [1,7,11,0,4,10,6,12,3,2] [9] [] t197168 = true := by
  decide +kernel
def t197167 : CertTree := (.conflictDup 3 5 5 7)
theorem t197167_ok : checkTreeNode 11 72 13 [1,7,11,12,4,10,6,0,3,2] [9] [] t197167 = true := by
  decide +kernel
def t197166 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197166_ok : checkTreeNode 11 72 13 [1,7,11,0,4,10,6,0,3,2] [12,9] [] t197166 = true := by
  decide +kernel
def t197165 : CertTree := (.conflictDup 5 7 7 10)
theorem t197165_ok : checkTreeNode 11 72 13 [1,7,0,10,4,11,6,12,3,2] [9] [] t197165 = true := by
  decide +kernel
def t197164 : CertTree := (.branch false t215041 [(7,t215042)])
theorem t197164_ok : checkTreeNode 11 72 13 [1,7,12,10,4,11,6,0,3,2] [9] [] t197164 = true := by
  dsimp only [t197164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215041_ok,t215042_ok]
  decide +kernel
def t197163 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197163_ok : checkTreeNode 11 72 13 [1,7,0,10,4,11,6,0,3,2] [12,9] [] t197163 = true := by
  decide +kernel
def t197162 : CertTree := (.conflictDup 2 4 6 9)
theorem t197162_ok : checkTreeNode 11 72 13 [1,7,11,10,4,0,6,12,3,2] [9] [] t197162 = true := by
  decide +kernel
def t197161 : CertTree := (.conflictDup 1 3 5 7)
theorem t197161_ok : checkTreeNode 11 72 13 [1,7,11,10,4,12,6,0,3,2] [9] [] t197161 = true := by
  decide +kernel
def t197160 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197160_ok : checkTreeNode 11 72 13 [1,7,11,10,4,0,6,0,3,2] [12,9] [] t197160 = true := by
  decide +kernel
def t197159 : CertTree := (.conflictDup 1 3 7 10)
theorem t197159_ok : checkTreeNode 11 72 13 [1,7,10,11,4,0,6,12,3,2] [9] [] t197159 = true := by
  decide +kernel
def t197158 : CertTree := (.conflictDup 0 3 5 7)
theorem t197158_ok : checkTreeNode 11 72 13 [1,7,10,11,4,12,6,0,3,2] [9] [] t197158 = true := by
  decide +kernel
def t197157 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197157_ok : checkTreeNode 11 72 13 [1,7,10,11,4,0,6,0,3,2] [12,9] [] t197157 = true := by
  decide +kernel
def t168912 : CertTree := (.advance 4 6 t197226)
theorem t168912_ok : checkTreeNode 11 72 12 [1,0,7,0,4,8,10,6,3,2] [] [] t168912 = true := by
  dsimp only [t168912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197226_ok]
  decide +kernel
def t168911 : CertTree := (.advance 4 6 t197225)
theorem t168911_ok : checkTreeNode 11 72 12 [1,0,7,10,4,8,0,6,3,2] [] [] t168911 = true := by
  dsimp only [t168911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197225_ok]
  decide +kernel
def t168910 : CertTree := (.advance 3 5 t197224)
theorem t168910_ok : checkTreeNode 11 72 12 [1,0,7,8,4,10,0,6,3,2] [] [] t168910 = true := by
  dsimp only [t168910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197224_ok]
  decide +kernel
def t168909 : CertTree := (.advance 3 5 t197223)
theorem t168909_ok : checkTreeNode 11 72 12 [1,9,0,8,4,7,6,0,3,2] [] [] t168909 = true := by
  dsimp only [t168909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197223_ok]
  decide +kernel
def t168908 : CertTree := (.branch false t197220 [(2,t197221),(7,t197222)])
theorem t168908_ok : checkTreeNode 11 72 12 [1,8,0,10,4,7,6,0,3,2] [] [] t168908 = true := by
  dsimp only [t168908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197220_ok,t197221_ok,t197222_ok]
  decide +kernel
def t168907 : CertTree := (.branch false t197217 [(3,t197218),(7,t197219)])
theorem t168907_ok : checkTreeNode 11 72 12 [1,8,10,0,4,7,6,0,3,2] [] [] t168907 = true := by
  dsimp only [t168907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197217_ok,t197218_ok,t197219_ok]
  decide +kernel
def t168906 : CertTree := (.advance 4 6 t197216)
theorem t168906_ok : checkTreeNode 11 72 12 [1,9,0,7,4,8,6,0,3,2] [] [] t168906 = true := by
  dsimp only [t168906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197216_ok]
  decide +kernel
def t168905 : CertTree := (.branch false t197213 [(5,t197214),(7,t197215)])
theorem t168905_ok : checkTreeNode 11 72 12 [1,9,8,7,4,0,6,0,3,2] [] [] t168905 = true := by
  dsimp only [t168905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197213_ok,t197214_ok,t197215_ok]
  decide +kernel
def t168904 : CertTree := (.branch false t197210 [(2,t197211),(5,t197212)])
theorem t168904_ok : checkTreeNode 11 72 12 [1,8,0,7,4,0,6,10,3,2] [] [] t168904 = true := by
  dsimp only [t168904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197210_ok,t197211_ok,t197212_ok]
  decide +kernel
def t168903 : CertTree := (.branch false t197207 [(2,t197208),(7,t197209)])
theorem t168903_ok : checkTreeNode 11 72 12 [1,8,0,7,4,10,6,0,3,2] [] [] t168903 = true := by
  dsimp only [t168903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197207_ok,t197208_ok,t197209_ok]
  decide +kernel
def t168902 : CertTree := (.branch false t197204 [(5,t197205),(7,t197206)])
theorem t168902_ok : checkTreeNode 11 72 12 [1,8,10,7,4,0,6,0,3,2] [] [] t168902 = true := by
  dsimp only [t168902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197204_ok,t197205_ok,t197206_ok]
  decide +kernel
def t168901 : CertTree := (.branch false t197200 [(2,t197201),(5,t197202),(7,t197203)])
theorem t168901_ok : checkTreeNode 11 72 12 [1,8,0,7,4,0,6,0,3,2] [10] [] t168901 = true := by
  dsimp only [t168901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197200_ok,t197201_ok,t197202_ok,t197203_ok]
  decide +kernel
def t168900 : CertTree := (.conflictDup 1 3 7 10)
theorem t168900_ok : checkTreeNode 11 72 12 [1,9,7,0,4,8,6,11,3,2] [] [] t168900 = true := by
  decide +kernel
def t168899 : CertTree := (.conflictDup 2 4 4 7)
theorem t168899_ok : checkTreeNode 11 72 12 [1,9,7,11,4,8,6,0,3,2] [] [] t168899 = true := by
  decide +kernel
def t168898 : CertTree := (.advance 4 6 t197199)
theorem t168898_ok : checkTreeNode 11 72 12 [1,9,7,0,4,8,6,0,3,2] [11] [] t168898 = true := by
  dsimp only [t168898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197199_ok]
  decide +kernel
def t168897 : CertTree := (.conflictDup 1 3 7 10)
theorem t168897_ok : checkTreeNode 11 72 12 [1,9,7,8,4,0,6,11,3,2] [] [] t168897 = true := by
  decide +kernel
def t168896 : CertTree := (.conflictDup 0 3 5 7)
theorem t168896_ok : checkTreeNode 11 72 12 [1,9,7,8,4,11,6,0,3,2] [] [] t168896 = true := by
  decide +kernel
def t168895 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t168895_ok : checkTreeNode 11 72 12 [1,9,7,8,4,0,6,0,3,2] [11] [] t168895 = true := by
  decide +kernel
def t168894 : CertTree := (.conflictDup 0 3 7 10)
theorem t168894_ok : checkTreeNode 11 72 12 [1,8,7,10,4,0,6,11,3,2] [] [] t168894 = true := by
  decide +kernel
def t168893 : CertTree := (.conflictDup 2 4 5 7)
theorem t168893_ok : checkTreeNode 11 72 12 [1,8,7,10,4,11,6,0,3,2] [] [] t168893 = true := by
  decide +kernel
def t168892 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t168892_ok : checkTreeNode 11 72 12 [1,8,7,10,4,0,6,0,3,2] [11] [] t168892 = true := by
  decide +kernel
def t168891 : CertTree := (.conflictDup 0 3 7 10)
theorem t168891_ok : checkTreeNode 11 72 12 [1,8,7,0,4,0,6,11,3,2] [10] [] t168891 = true := by
  decide +kernel
def t168890 : CertTree := (.conflictDup 1 3 4 6)
theorem t168890_ok : checkTreeNode 11 72 12 [1,8,7,0,4,11,6,0,3,2] [10] [] t168890 = true := by
  decide +kernel
def t168889 : CertTree := (.conflictDup 1 3 3 5)
theorem t168889_ok : checkTreeNode 11 72 12 [1,8,7,11,4,0,6,0,3,2] [10] [] t168889 = true := by
  decide +kernel
def t168888 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168888_ok : checkTreeNode 11 72 12 [1,8,7,0,4,0,6,0,3,2] [11,10] [] t168888 = true := by
  decide +kernel
def t168887 : CertTree := (.branch false t197196 [(3,t197197),(7,t197198)])
theorem t168887_ok : checkTreeNode 11 72 12 [1,10,7,0,4,9,6,0,3,2] [8] [] t168887 = true := by
  dsimp only [t168887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197196_ok,t197197_ok,t197198_ok]
  decide +kernel
def t168886 : CertTree := (.conflictDup 1 3 7 10)
theorem t168886_ok : checkTreeNode 11 72 12 [1,9,7,0,4,0,6,11,3,2] [8] [] t168886 = true := by
  decide +kernel
def t168885 : CertTree := (.conflictDup 0 3 5 7)
theorem t168885_ok : checkTreeNode 11 72 12 [1,9,7,0,4,11,6,0,3,2] [8] [] t168885 = true := by
  decide +kernel
def t168884 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t168884_ok : checkTreeNode 11 72 12 [1,9,7,11,4,0,6,0,3,2] [8] [] t168884 = true := by
  decide +kernel
def t168883 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168883_ok : checkTreeNode 11 72 12 [1,9,7,0,4,0,6,0,3,2] [11,8] [] t168883 = true := by
  decide +kernel
def t168882 : CertTree := (.conflictDup 3 5 7 9)
theorem t168882_ok : checkTreeNode 11 72 12 [1,7,0,10,4,9,6,11,3,2] [] [] t168882 = true := by
  decide +kernel
def t168881 : CertTree := (.conflictDup 0 3 4 7)
theorem t168881_ok : checkTreeNode 11 72 12 [1,7,11,10,4,9,6,0,3,2] [] [] t168881 = true := by
  decide +kernel
def t168880 : CertTree := (.branch false t197193 [(2,t197194),(7,t197195)])
theorem t168880_ok : checkTreeNode 11 72 12 [1,7,0,10,4,9,6,0,3,2] [11] [] t168880 = true := by
  dsimp only [t168880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197193_ok,t197194_ok,t197195_ok]
  decide +kernel
def t168879 : CertTree := (.conflictDup 1 3 6 8)
theorem t168879_ok : checkTreeNode 11 72 12 [1,7,10,0,4,9,6,11,3,2] [] [] t168879 = true := by
  decide +kernel
def t168878 : CertTree := (.conflictDup 3 5 5 7)
theorem t168878_ok : checkTreeNode 11 72 12 [1,7,10,11,4,9,6,0,3,2] [] [] t168878 = true := by
  decide +kernel
def t168877 : CertTree := (.branch false t197190 [(3,t197191),(7,t197192)])
theorem t168877_ok : checkTreeNode 11 72 12 [1,7,10,0,4,9,6,0,3,2] [11] [] t168877 = true := by
  dsimp only [t168877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197190_ok,t197191_ok,t197192_ok]
  decide +kernel
def t168876 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t168876_ok : checkTreeNode 11 72 12 [1,7,0,0,4,9,6,11,3,2] [10] [] t168876 = true := by
  decide +kernel
def t168875 : CertTree := (.conflictDup 3 5 5 7)
theorem t168875_ok : checkTreeNode 11 72 12 [1,7,0,11,4,9,6,0,3,2] [10] [] t168875 = true := by
  decide +kernel
def t168874 : CertTree := (.conflictDup 0 3 4 7)
theorem t168874_ok : checkTreeNode 11 72 12 [1,7,11,0,4,9,6,0,3,2] [10] [] t168874 = true := by
  decide +kernel
def t168873 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t168873_ok : checkTreeNode 11 72 12 [1,7,0,0,4,9,6,0,3,2] [11,10] [] t168873 = true := by
  decide +kernel
def t168872 : CertTree := (.conflictDup 5 7 7 10)
theorem t168872_ok : checkTreeNode 11 72 12 [1,7,0,9,4,10,6,11,3,2] [] [] t168872 = true := by
  decide +kernel
def t168871 : CertTree := (.conflictDup 2 4 4 7)
theorem t168871_ok : checkTreeNode 11 72 12 [1,7,11,9,4,10,6,0,3,2] [] [] t168871 = true := by
  decide +kernel
def t168870 : CertTree := (.branch false t197187 [(2,t197188),(7,t197189)])
theorem t168870_ok : checkTreeNode 11 72 12 [1,7,0,9,4,10,6,0,3,2] [11] [] t168870 = true := by
  dsimp only [t168870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197187_ok,t197188_ok,t197189_ok]
  decide +kernel
def t168869 : CertTree := (.conflictDup 1 3 6 8)
theorem t168869_ok : checkTreeNode 11 72 12 [1,7,10,9,4,0,6,11,3,2] [] [] t168869 = true := by
  decide +kernel
def t168868 : CertTree := (.conflictDup 1 3 5 7)
theorem t168868_ok : checkTreeNode 11 72 12 [1,7,10,9,4,11,6,0,3,2] [] [] t168868 = true := by
  decide +kernel
def t168867 : CertTree := (.branch false t197184 [(5,t197185),(7,t197186)])
theorem t168867_ok : checkTreeNode 11 72 12 [1,7,10,9,4,0,6,0,3,2] [11] [] t168867 = true := by
  dsimp only [t168867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197184_ok,t197185_ok,t197186_ok]
  decide +kernel
def t168866 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t168866_ok : checkTreeNode 11 72 12 [1,7,0,9,4,0,6,11,3,2] [10] [] t168866 = true := by
  decide +kernel
def t168865 : CertTree := (.branch false t197181 [(2,t197182),(7,t197183)])
theorem t168865_ok : checkTreeNode 11 72 12 [1,7,0,9,4,11,6,0,3,2] [10] [] t168865 = true := by
  dsimp only [t168865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197181_ok,t197182_ok,t197183_ok]
  decide +kernel
def t168864 : CertTree := (.branch false t197178 [(5,t197179),(7,t197180)])
theorem t168864_ok : checkTreeNode 11 72 12 [1,7,11,9,4,0,6,0,3,2] [10] [] t168864 = true := by
  dsimp only [t168864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197178_ok,t197179_ok,t197180_ok]
  decide +kernel
def t168863 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168863_ok : checkTreeNode 11 72 12 [1,7,0,9,4,0,6,0,3,2] [11,10] [] t168863 = true := by
  decide +kernel
def t168862 : CertTree := (.conflictDup 1 3 7 10)
theorem t168862_ok : checkTreeNode 11 72 12 [1,7,9,10,4,0,6,11,3,2] [] [] t168862 = true := by
  decide +kernel
def t168861 : CertTree := (.conflictDup 0 3 5 7)
theorem t168861_ok : checkTreeNode 11 72 12 [1,7,9,10,4,11,6,0,3,2] [] [] t168861 = true := by
  decide +kernel
def t168860 : CertTree := (.branch false t197175 [(5,t197176),(7,t197177)])
theorem t168860_ok : checkTreeNode 11 72 12 [1,7,9,10,4,0,6,0,3,2] [11] [] t168860 = true := by
  dsimp only [t168860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197175_ok,t197176_ok,t197177_ok]
  decide +kernel
def t168859 : CertTree := (.conflictDup 1 3 7 10)
theorem t168859_ok : checkTreeNode 11 72 12 [1,7,9,0,4,0,6,11,3,2] [10] [] t168859 = true := by
  decide +kernel
def t168858 : CertTree := (.conflictDup 0 3 5 7)
theorem t168858_ok : checkTreeNode 11 72 12 [1,7,9,0,4,11,6,0,3,2] [10] [] t168858 = true := by
  decide +kernel
def t168857 : CertTree := (.branch false t197172 [(5,t197173),(7,t197174)])
theorem t168857_ok : checkTreeNode 11 72 12 [1,7,9,11,4,0,6,0,3,2] [10] [] t168857 = true := by
  dsimp only [t168857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197172_ok,t197173_ok,t197174_ok]
  decide +kernel
def t168856 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168856_ok : checkTreeNode 11 72 12 [1,7,9,0,4,0,6,0,3,2] [11,10] [] t168856 = true := by
  decide +kernel
def t168855 : CertTree := (.conflictDup 5 7 7 10)
theorem t168855_ok : checkTreeNode 11 72 12 [1,7,0,0,4,10,6,11,3,2] [9] [] t168855 = true := by
  decide +kernel
def t168854 : CertTree := (.branch false t197169 [(2,t197170),(7,t197171)])
theorem t168854_ok : checkTreeNode 11 72 12 [1,7,0,11,4,10,6,0,3,2] [9] [] t168854 = true := by
  dsimp only [t168854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197169_ok,t197170_ok,t197171_ok]
  decide +kernel
def t168853 : CertTree := (.branch false t197166 [(3,t197167),(7,t197168)])
theorem t168853_ok : checkTreeNode 11 72 12 [1,7,11,0,4,10,6,0,3,2] [9] [] t168853 = true := by
  dsimp only [t168853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197166_ok,t197167_ok,t197168_ok]
  decide +kernel
def t168852 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t168852_ok : checkTreeNode 11 72 12 [1,7,0,0,4,10,6,0,3,2] [11,9] [] t168852 = true := by
  decide +kernel
def t168851 : CertTree := (.conflictDup 3 5 7 9)
theorem t168851_ok : checkTreeNode 11 72 12 [1,7,0,10,4,0,6,11,3,2] [9] [] t168851 = true := by
  decide +kernel
def t168850 : CertTree := (.branch false t197163 [(2,t197164),(7,t197165)])
theorem t168850_ok : checkTreeNode 11 72 12 [1,7,0,10,4,11,6,0,3,2] [9] [] t168850 = true := by
  dsimp only [t168850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197163_ok,t197164_ok,t197165_ok]
  decide +kernel
def t168849 : CertTree := (.branch false t197160 [(5,t197161),(7,t197162)])
theorem t168849_ok : checkTreeNode 11 72 12 [1,7,11,10,4,0,6,0,3,2] [9] [] t168849 = true := by
  dsimp only [t168849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197160_ok,t197161_ok,t197162_ok]
  decide +kernel
def t168848 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168848_ok : checkTreeNode 11 72 12 [1,7,0,10,4,0,6,0,3,2] [11,9] [] t168848 = true := by
  decide +kernel
def t168847 : CertTree := (.conflictDup 1 3 6 8)
theorem t168847_ok : checkTreeNode 11 72 12 [1,7,10,0,4,0,6,11,3,2] [9] [] t168847 = true := by
  decide +kernel
def t168846 : CertTree := (.conflictDup 1 3 5 7)
theorem t168846_ok : checkTreeNode 11 72 12 [1,7,10,0,4,11,6,0,3,2] [9] [] t168846 = true := by
  decide +kernel
def t168845 : CertTree := (.branch false t197157 [(5,t197158),(7,t197159)])
theorem t168845_ok : checkTreeNode 11 72 12 [1,7,10,11,4,0,6,0,3,2] [9] [] t168845 = true := by
  dsimp only [t168845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197157_ok,t197158_ok,t197159_ok]
  decide +kernel
def t168844 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168844_ok : checkTreeNode 11 72 12 [1,7,10,0,4,0,6,0,3,2] [11,9] [] t168844 = true := by
  decide +kernel
def t132267 : CertTree := (.dual 4 [(1,p 0xd10830e1882)] [])
theorem t132267_ok : checkTreeNode 11 72 11 [1,0,8,0,4,10,7,6,3,2] [] [] t132267 = true := by
  decide +kernel
def t132266 : CertTree := (.conflictDup 2 4 6 10)
theorem t132266_ok : checkTreeNode 11 72 11 [1,0,8,10,4,0,7,6,3,2] [] [] t132266 = true := by
  decide +kernel
def t132265 : CertTree := (.conflictDup 0 2 7 10)
theorem t132265_ok : checkTreeNode 11 72 11 [1,10,8,0,4,0,7,6,3,2] [] [] t132265 = true := by
  decide +kernel
def t132264 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t132264_ok : checkTreeNode 11 72 11 [1,0,8,0,4,0,7,6,3,2] [10] [] t132264 = true := by
  decide +kernel
def t132263 : CertTree := (.conflictDup 4 6 6 8)
theorem t132263_ok : checkTreeNode 11 72 11 [1,0,7,0,4,10,8,6,3,2] [] [] t132263 = true := by
  decide +kernel
def t132262 : CertTree := (.conflictDup 2 4 6 9)
theorem t132262_ok : checkTreeNode 11 72 11 [1,0,7,10,4,0,8,6,3,2] [] [] t132262 = true := by
  decide +kernel
def t132261 : CertTree := (.conflictDup 0 2 7 10)
theorem t132261_ok : checkTreeNode 11 72 11 [1,10,7,0,4,0,8,6,3,2] [] [] t132261 = true := by
  decide +kernel
def t132260 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t132260_ok : checkTreeNode 11 72 11 [1,0,7,0,4,0,8,6,3,2] [10] [] t132260 = true := by
  decide +kernel
def t132259 : CertTree := (.advance 7 10 t168912)
theorem t132259_ok : checkTreeNode 11 72 11 [1,0,7,0,4,8,10,6,3,2] [] [] t132259 = true := by
  dsimp only [t132259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168912_ok]
  decide +kernel
def t132258 : CertTree := (.advance 7 10 t168911)
theorem t132258_ok : checkTreeNode 11 72 11 [1,0,7,10,4,8,0,6,3,2] [] [] t132258 = true := by
  dsimp only [t132258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168911_ok]
  decide +kernel
def t132257 : CertTree := (.conflictDup 0 2 7 10)
theorem t132257_ok : checkTreeNode 11 72 11 [1,10,7,0,4,8,0,6,3,2] [] [] t132257 = true := by
  decide +kernel
def t132256 : CertTree := (.dual 10004 [(385,p 0x1528e614728f1883162882),(769,p 0x111ce60e728d14830e1882),(1923,p 0x39ce10840a1082)] [])
theorem t132256_ok : checkTreeNode 11 72 11 [1,0,7,0,4,8,0,6,3,2] [10] [] t132256 = true := by
  decide +kernel
def t132255 : CertTree := (.conflictDup 2 5 6 9)
theorem t132255_ok : checkTreeNode 11 72 11 [1,0,7,8,4,0,10,6,3,2] [] [] t132255 = true := by
  decide +kernel
def t132254 : CertTree := (.advance 7 10 t168910)
theorem t132254_ok : checkTreeNode 11 72 11 [1,0,7,8,4,10,0,6,3,2] [] [] t132254 = true := by
  dsimp only [t132254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168910_ok]
  decide +kernel
def t132253 : CertTree := (.conflictDup 0 2 7 10)
theorem t132253_ok : checkTreeNode 11 72 11 [1,10,7,8,4,0,0,6,3,2] [] [] t132253 = true := by
  decide +kernel
def t132252 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t132252_ok : checkTreeNode 11 72 11 [1,0,7,8,4,0,0,6,3,2] [10] [] t132252 = true := by
  decide +kernel
def t132251 : CertTree := (.advance 4 6 t168909)
theorem t132251_ok : checkTreeNode 11 72 11 [1,9,0,8,4,7,6,0,3,2] [] [] t132251 = true := by
  dsimp only [t132251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168909_ok]
  decide +kernel
def t132250 : CertTree := (.conflictDup 5 7 7 9)
theorem t132250_ok : checkTreeNode 11 72 11 [1,0,8,0,4,7,6,10,3,2] [9] [] t132250 = true := by
  decide +kernel
def t132249 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132249_ok : checkTreeNode 11 72 11 [1,0,8,10,4,7,6,0,3,2] [9] [] t132249 = true := by
  decide +kernel
def t132248 : CertTree := (.conflictDup 0 2 4 6)
theorem t132248_ok : checkTreeNode 11 72 11 [1,10,8,0,4,7,6,0,3,2] [9] [] t132248 = true := by
  decide +kernel
def t132247 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132247_ok : checkTreeNode 11 72 11 [1,0,8,0,4,7,6,0,3,2] [10,9] [] t132247 = true := by
  decide +kernel
def t132246 : CertTree := (.conflictDup 5 7 7 9)
theorem t132246_ok : checkTreeNode 11 72 11 [1,8,0,0,4,7,6,10,3,2] [] [] t132246 = true := by
  decide +kernel
def t132245 : CertTree := (.advance 4 6 t168908)
theorem t132245_ok : checkTreeNode 11 72 11 [1,8,0,10,4,7,6,0,3,2] [] [] t132245 = true := by
  dsimp only [t132245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168908_ok]
  decide +kernel
def t132244 : CertTree := (.advance 4 6 t168907)
theorem t132244_ok : checkTreeNode 11 72 11 [1,8,10,0,4,7,6,0,3,2] [] [] t132244 = true := by
  dsimp only [t132244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168907_ok]
  decide +kernel
def t132243 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t132243_ok : checkTreeNode 11 72 11 [1,8,0,0,4,7,6,0,3,2] [10] [] t132243 = true := by
  decide +kernel
def t132242 : CertTree := (.conflictDup 3 6 6 9)
theorem t132242_ok : checkTreeNode 11 72 11 [1,0,9,7,4,8,6,10,3,2] [] [] t132242 = true := by
  decide +kernel
def t132241 : CertTree := (.conflictDup 1 3 3 6)
theorem t132241_ok : checkTreeNode 11 72 11 [1,10,9,7,4,8,6,0,3,2] [] [] t132241 = true := by
  decide +kernel
def t132240 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132240_ok : checkTreeNode 11 72 11 [1,0,9,7,4,8,6,0,3,2] [10] [] t132240 = true := by
  decide +kernel
def t132239 : CertTree := (.advance 3 5 t168906)
theorem t132239_ok : checkTreeNode 11 72 11 [1,9,0,7,4,8,6,0,3,2] [] [] t132239 = true := by
  dsimp only [t132239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168906_ok]
  decide +kernel
def t132238 : CertTree := (.advance 3 5 t168905)
theorem t132238_ok : checkTreeNode 11 72 11 [1,9,8,7,4,0,6,0,3,2] [] [] t132238 = true := by
  dsimp only [t132238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168905_ok]
  decide +kernel
def t132237 : CertTree := (.advance 3 5 t168904)
theorem t132237_ok : checkTreeNode 11 72 11 [1,8,0,7,4,0,6,10,3,2] [] [] t132237 = true := by
  dsimp only [t132237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168904_ok]
  decide +kernel
def t132236 : CertTree := (.advance 3 5 t168903)
theorem t132236_ok : checkTreeNode 11 72 11 [1,8,0,7,4,10,6,0,3,2] [] [] t132236 = true := by
  dsimp only [t132236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168903_ok]
  decide +kernel
def t132235 : CertTree := (.advance 3 5 t168902)
theorem t132235_ok : checkTreeNode 11 72 11 [1,8,10,7,4,0,6,0,3,2] [] [] t132235 = true := by
  dsimp only [t132235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168902_ok]
  decide +kernel
def t132234 : CertTree := (.advance 3 5 t168901)
theorem t132234_ok : checkTreeNode 11 72 11 [1,8,0,7,4,0,6,0,3,2] [10] [] t132234 = true := by
  dsimp only [t132234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168901_ok]
  decide +kernel
def t132233 : CertTree := (.conflictDup 3 5 7 9)
theorem t132233_ok : checkTreeNode 11 72 11 [1,0,7,9,4,8,6,10,3,2] [] [] t132233 = true := by
  decide +kernel
def t132232 : CertTree := (.conflictDup 0 3 4 7)
theorem t132232_ok : checkTreeNode 11 72 11 [1,10,7,9,4,8,6,0,3,2] [] [] t132232 = true := by
  decide +kernel
def t132231 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132231_ok : checkTreeNode 11 72 11 [1,0,7,9,4,8,6,0,3,2] [10] [] t132231 = true := by
  decide +kernel
def t132230 : CertTree := (.branch false t168898 [(3,t168899),(7,t168900)])
theorem t132230_ok : checkTreeNode 11 72 11 [1,9,7,0,4,8,6,0,3,2] [] [] t132230 = true := by
  dsimp only [t132230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168898_ok,t168899_ok,t168900_ok]
  decide +kernel
def t132229 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t132229_ok : checkTreeNode 11 72 11 [1,0,7,0,4,8,6,10,3,2] [9] [] t132229 = true := by
  decide +kernel
def t132228 : CertTree := (.conflictDup 3 5 5 7)
theorem t132228_ok : checkTreeNode 11 72 11 [1,0,7,10,4,8,6,0,3,2] [9] [] t132228 = true := by
  decide +kernel
def t132227 : CertTree := (.conflictDup 0 3 4 7)
theorem t132227_ok : checkTreeNode 11 72 11 [1,10,7,0,4,8,6,0,3,2] [9] [] t132227 = true := by
  decide +kernel
def t132226 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132226_ok : checkTreeNode 11 72 11 [1,0,7,0,4,8,6,0,3,2] [10,9] [] t132226 = true := by
  decide +kernel
def t132225 : CertTree := (.branch false t168895 [(5,t168896),(7,t168897)])
theorem t132225_ok : checkTreeNode 11 72 11 [1,9,7,8,4,0,6,0,3,2] [] [] t132225 = true := by
  dsimp only [t132225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168895_ok,t168896_ok,t168897_ok]
  decide +kernel
def t132224 : CertTree := (.conflictDup 1 3 7 10)
theorem t132224_ok : checkTreeNode 11 72 11 [1,8,7,0,4,0,6,10,3,2] [] [] t132224 = true := by
  decide +kernel
def t132223 : CertTree := (.conflictDup 0 3 5 7)
theorem t132223_ok : checkTreeNode 11 72 11 [1,8,7,0,4,10,6,0,3,2] [] [] t132223 = true := by
  decide +kernel
def t132222 : CertTree := (.branch false t168892 [(5,t168893),(7,t168894)])
theorem t132222_ok : checkTreeNode 11 72 11 [1,8,7,10,4,0,6,0,3,2] [] [] t132222 = true := by
  dsimp only [t132222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168892_ok,t168893_ok,t168894_ok]
  decide +kernel
def t132221 : CertTree := (.branch false t168888 [(3,t168889),(5,t168890),(7,t168891)])
theorem t132221_ok : checkTreeNode 11 72 11 [1,8,7,0,4,0,6,0,3,2] [10] [] t132221 = true := by
  dsimp only [t132221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168888_ok,t168889_ok,t168890_ok,t168891_ok]
  decide +kernel
def t132220 : CertTree := (.conflictDup 5 7 7 10)
theorem t132220_ok : checkTreeNode 11 72 11 [1,0,7,0,4,9,6,10,3,2] [8] [] t132220 = true := by
  decide +kernel
def t132219 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132219_ok : checkTreeNode 11 72 11 [1,0,7,10,4,9,6,0,3,2] [8] [] t132219 = true := by
  decide +kernel
def t132218 : CertTree := (.advance 0 2 t168887)
theorem t132218_ok : checkTreeNode 11 72 11 [1,10,7,0,4,9,6,0,3,2] [8] [] t132218 = true := by
  dsimp only [t132218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168887_ok]
  decide +kernel
def t132217 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132217_ok : checkTreeNode 11 72 11 [1,0,7,0,4,9,6,0,3,2] [10,8] [] t132217 = true := by
  decide +kernel
def t132216 : CertTree := (.branch false t168883 [(3,t168884),(5,t168885),(7,t168886)])
theorem t132216_ok : checkTreeNode 11 72 11 [1,9,7,0,4,0,6,0,3,2] [8] [] t132216 = true := by
  dsimp only [t132216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168883_ok,t168884_ok,t168885_ok,t168886_ok]
  decide +kernel
def t132215 : CertTree := (.conflictDup 4 6 7 10)
theorem t132215_ok : checkTreeNode 11 72 11 [1,7,0,0,4,10,6,9,3,2] [] [] t132215 = true := by
  decide +kernel
def t132214 : CertTree := (.conflictDup 3 5 7 10)
theorem t132214_ok : checkTreeNode 11 72 11 [1,7,0,10,4,0,6,9,3,2] [] [] t132214 = true := by
  decide +kernel
def t132213 : CertTree := (.conflictDup 0 3 6 9)
theorem t132213_ok : checkTreeNode 11 72 11 [1,7,10,0,4,0,6,9,3,2] [] [] t132213 = true := by
  decide +kernel
def t132212 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132212_ok : checkTreeNode 11 72 11 [1,7,0,0,4,0,6,9,3,2] [10] [] t132212 = true := by
  decide +kernel
def t132211 : CertTree := (.conflictDup 5 7 7 10)
theorem t132211_ok : checkTreeNode 11 72 11 [1,7,0,0,4,9,6,10,3,2] [] [] t132211 = true := by
  decide +kernel
def t132210 : CertTree := (.branch false t168880 [(2,t168881),(7,t168882)])
theorem t132210_ok : checkTreeNode 11 72 11 [1,7,0,10,4,9,6,0,3,2] [] [] t132210 = true := by
  dsimp only [t132210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168880_ok,t168881_ok,t168882_ok]
  decide +kernel
def t132209 : CertTree := (.branch false t168877 [(3,t168878),(7,t168879)])
theorem t132209_ok : checkTreeNode 11 72 11 [1,7,10,0,4,9,6,0,3,2] [] [] t132209 = true := by
  dsimp only [t132209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168877_ok,t168878_ok,t168879_ok]
  decide +kernel
def t132208 : CertTree := (.branch false t168873 [(2,t168874),(3,t168875),(7,t168876)])
theorem t132208_ok : checkTreeNode 11 72 11 [1,7,0,0,4,9,6,0,3,2] [10] [] t132208 = true := by
  dsimp only [t132208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168873_ok,t168874_ok,t168875_ok,t168876_ok]
  decide +kernel
def t132207 : CertTree := (.conflictDup 3 5 7 9)
theorem t132207_ok : checkTreeNode 11 72 11 [1,7,0,9,4,0,6,10,3,2] [] [] t132207 = true := by
  decide +kernel
def t132206 : CertTree := (.branch false t168870 [(2,t168871),(7,t168872)])
theorem t132206_ok : checkTreeNode 11 72 11 [1,7,0,9,4,10,6,0,3,2] [] [] t132206 = true := by
  dsimp only [t132206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168870_ok,t168871_ok,t168872_ok]
  decide +kernel
def t132205 : CertTree := (.branch false t168867 [(5,t168868),(7,t168869)])
theorem t132205_ok : checkTreeNode 11 72 11 [1,7,10,9,4,0,6,0,3,2] [] [] t132205 = true := by
  dsimp only [t132205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168867_ok,t168868_ok,t168869_ok]
  decide +kernel
def t132204 : CertTree := (.branch false t168863 [(2,t168864),(5,t168865),(7,t168866)])
theorem t132204_ok : checkTreeNode 11 72 11 [1,7,0,9,4,0,6,0,3,2] [10] [] t132204 = true := by
  dsimp only [t132204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168863_ok,t168864_ok,t168865_ok,t168866_ok]
  decide +kernel
def t132203 : CertTree := (.conflictDup 1 3 6 8)
theorem t132203_ok : checkTreeNode 11 72 11 [1,7,9,0,4,0,6,10,3,2] [] [] t132203 = true := by
  decide +kernel
def t132202 : CertTree := (.conflictDup 1 3 5 7)
theorem t132202_ok : checkTreeNode 11 72 11 [1,7,9,0,4,10,6,0,3,2] [] [] t132202 = true := by
  decide +kernel
def t132201 : CertTree := (.branch false t168860 [(5,t168861),(7,t168862)])
theorem t132201_ok : checkTreeNode 11 72 11 [1,7,9,10,4,0,6,0,3,2] [] [] t132201 = true := by
  dsimp only [t132201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168860_ok,t168861_ok,t168862_ok]
  decide +kernel
def t132200 : CertTree := (.branch false t168856 [(3,t168857),(5,t168858),(7,t168859)])
theorem t132200_ok : checkTreeNode 11 72 11 [1,7,9,0,4,0,6,0,3,2] [10] [] t132200 = true := by
  dsimp only [t132200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168856_ok,t168857_ok,t168858_ok,t168859_ok]
  decide +kernel
def t132199 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132199_ok : checkTreeNode 11 72 11 [1,7,0,0,4,0,6,10,3,2] [9] [] t132199 = true := by
  decide +kernel
def t132198 : CertTree := (.branch false t168852 [(2,t168853),(3,t168854),(7,t168855)])
theorem t132198_ok : checkTreeNode 11 72 11 [1,7,0,0,4,10,6,0,3,2] [9] [] t132198 = true := by
  dsimp only [t132198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168852_ok,t168853_ok,t168854_ok,t168855_ok]
  decide +kernel
def t132197 : CertTree := (.branch false t168848 [(2,t168849),(5,t168850),(7,t168851)])
theorem t132197_ok : checkTreeNode 11 72 11 [1,7,0,10,4,0,6,0,3,2] [9] [] t132197 = true := by
  dsimp only [t132197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168848_ok,t168849_ok,t168850_ok,t168851_ok]
  decide +kernel
def t132196 : CertTree := (.branch false t168844 [(3,t168845),(5,t168846),(7,t168847)])
theorem t132196_ok : checkTreeNode 11 72 11 [1,7,10,0,4,0,6,0,3,2] [9] [] t132196 = true := by
  dsimp only [t132196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168844_ok,t168845_ok,t168846_ok,t168847_ok]
  decide +kernel
def t132195 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132195_ok : checkTreeNode 11 72 11 [1,7,0,0,4,0,6,0,3,2] [10,9] [] t132195 = true := by
  decide +kernel
def t92584 : CertTree := (.branch false t132264 [(1,t132265),(3,t132266),(5,t132267)])
theorem t92584_ok : checkTreeNode 11 72 10 [1,0,8,0,4,0,7,6,3,2] [] [] t92584 = true := by
  dsimp only [t92584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132264_ok,t132265_ok,t132266_ok,t132267_ok]
  decide +kernel
def t92583 : CertTree := (.branch false t132260 [(1,t132261),(3,t132262),(5,t132263)])
theorem t92583_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,8,6,3,2] [] [] t92583 = true := by
  dsimp only [t92583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132260_ok,t132261_ok,t132262_ok,t132263_ok]
  decide +kernel
def t92582 : CertTree := (.branch false t132256 [(1,t132257),(3,t132258),(6,t132259)])
theorem t92582_ok : checkTreeNode 11 72 10 [1,0,7,0,4,8,0,6,3,2] [] [] t92582 = true := by
  dsimp only [t92582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132256_ok,t132257_ok,t132258_ok,t132259_ok]
  decide +kernel
def t92581 : CertTree := (.branch false t132252 [(1,t132253),(5,t132254),(6,t132255)])
theorem t92581_ok : checkTreeNode 11 72 10 [1,0,7,8,4,0,0,6,3,2] [] [] t92581 = true := by
  dsimp only [t92581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132252_ok,t132253_ok,t132254_ok,t132255_ok]
  decide +kernel
def t92580 : CertTree := (.conflictDup 4 6 6 8)
theorem t92580_ok : checkTreeNode 11 72 10 [1,0,8,0,4,9,6,7,3,2] [] [] t92580 = true := by
  decide +kernel
def t92579 : CertTree := (.conflictDup 3 5 6 8)
theorem t92579_ok : checkTreeNode 11 72 10 [1,0,8,9,4,0,6,7,3,2] [] [] t92579 = true := by
  decide +kernel
def t92578 : CertTree := (.conflictDup 0 2 7 9)
theorem t92578_ok : checkTreeNode 11 72 10 [1,9,8,0,4,0,6,7,3,2] [] [] t92578 = true := by
  decide +kernel
def t92577 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92577_ok : checkTreeNode 11 72 10 [1,0,8,0,4,0,6,7,3,2] [9] [] t92577 = true := by
  decide +kernel
def t92576 : CertTree := (.conflictDup 3 5 7 9)
theorem t92576_ok : checkTreeNode 11 72 10 [1,0,0,8,4,7,6,9,3,2] [] [] t92576 = true := by
  decide +kernel
def t92575 : CertTree := (.conflictDup 2 4 4 7)
theorem t92575_ok : checkTreeNode 11 72 10 [1,0,9,8,4,7,6,0,3,2] [] [] t92575 = true := by
  decide +kernel
def t92574 : CertTree := (.advance 0 2 t132251)
theorem t92574_ok : checkTreeNode 11 72 10 [1,9,0,8,4,7,6,0,3,2] [] [] t92574 = true := by
  dsimp only [t92574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132251_ok]
  decide +kernel
def t92573 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92573_ok : checkTreeNode 11 72 10 [1,0,0,8,4,7,6,0,3,2] [9] [] t92573 = true := by
  decide +kernel
def t92572 : CertTree := (.dual 8 [(1,p 0xf14830e1882),(1,p 0x14840e1882)] [])
theorem t92572_ok : checkTreeNode 11 72 10 [1,0,8,0,4,7,6,9,3,2] [] [] t92572 = true := by
  decide +kernel
def t92571 : CertTree := (.conflictDup 3 5 5 7)
theorem t92571_ok : checkTreeNode 11 72 10 [1,0,8,9,4,7,6,0,3,2] [] [] t92571 = true := by
  decide +kernel
def t92570 : CertTree := (.conflictDup 1 3 4 7)
theorem t92570_ok : checkTreeNode 11 72 10 [1,9,8,0,4,7,6,0,3,2] [] [] t92570 = true := by
  decide +kernel
def t92569 : CertTree := (.branch false t132247 [(1,t132248),(3,t132249),(7,t132250)])
theorem t92569_ok : checkTreeNode 11 72 10 [1,0,8,0,4,7,6,0,3,2] [9] [] t92569 = true := by
  dsimp only [t92569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132247_ok,t132248_ok,t132249_ok,t132250_ok]
  decide +kernel
def t92568 : CertTree := (.branch false t132243 [(2,t132244),(3,t132245),(7,t132246)])
theorem t92568_ok : checkTreeNode 11 72 10 [1,8,0,0,4,7,6,0,3,2] [] [] t92568 = true := by
  dsimp only [t92568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132243_ok,t132244_ok,t132245_ok,t132246_ok]
  decide +kernel
def t92567 : CertTree := (.conflictDup 5 7 7 10)
theorem t92567_ok : checkTreeNode 11 72 10 [1,0,0,7,4,8,6,9,3,2] [] [] t92567 = true := by
  decide +kernel
def t92566 : CertTree := (.branch false t132240 [(1,t132241),(7,t132242)])
theorem t92566_ok : checkTreeNode 11 72 10 [1,0,9,7,4,8,6,0,3,2] [] [] t92566 = true := by
  dsimp only [t92566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132240_ok,t132241_ok,t132242_ok]
  decide +kernel
def t92565 : CertTree := (.advance 0 2 t132239)
theorem t92565_ok : checkTreeNode 11 72 10 [1,9,0,7,4,8,6,0,3,2] [] [] t92565 = true := by
  dsimp only [t92565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132239_ok]
  decide +kernel
def t92564 : CertTree := (.dual 10002 [(833,p 0x54a41c5922082),(834,p 0x54a41c58e1882),(833,p 0xa1082)] [])
theorem t92564_ok : checkTreeNode 11 72 10 [1,0,0,7,4,8,6,0,3,2] [9] [] t92564 = true := by
  decide +kernel
def t92563 : CertTree := (.conflictDup 2 4 6 8)
theorem t92563_ok : checkTreeNode 11 72 10 [1,0,8,7,4,0,6,9,3,2] [] [] t92563 = true := by
  decide +kernel
def t92562 : CertTree := (.conflictDup 2 4 5 7)
theorem t92562_ok : checkTreeNode 11 72 10 [1,0,8,7,4,9,6,0,3,2] [] [] t92562 = true := by
  decide +kernel
def t92561 : CertTree := (.advance 0 2 t132238)
theorem t92561_ok : checkTreeNode 11 72 10 [1,9,8,7,4,0,6,0,3,2] [] [] t92561 = true := by
  dsimp only [t92561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132238_ok]
  decide +kernel
def t92560 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92560_ok : checkTreeNode 11 72 10 [1,0,8,7,4,0,6,0,3,2] [9] [] t92560 = true := by
  decide +kernel
def t92559 : CertTree := (.branch false t132234 [(2,t132235),(5,t132236),(7,t132237)])
theorem t92559_ok : checkTreeNode 11 72 10 [1,8,0,7,4,0,6,0,3,2] [] [] t92559 = true := by
  dsimp only [t92559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132234_ok,t132235_ok,t132236_ok,t132237_ok]
  decide +kernel
def t92558 : CertTree := (.conflictDup 4 6 7 10)
theorem t92558_ok : checkTreeNode 11 72 10 [1,0,7,0,4,9,6,8,3,2] [] [] t92558 = true := by
  decide +kernel
def t92557 : CertTree := (.conflictDup 3 5 7 10)
theorem t92557_ok : checkTreeNode 11 72 10 [1,0,7,9,4,0,6,8,3,2] [] [] t92557 = true := by
  decide +kernel
def t92556 : CertTree := (.conflictDup 0 3 6 9)
theorem t92556_ok : checkTreeNode 11 72 10 [1,9,7,0,4,0,6,8,3,2] [] [] t92556 = true := by
  decide +kernel
def t92555 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92555_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,6,8,3,2] [9] [] t92555 = true := by
  decide +kernel
def t92554 : CertTree := (.conflictDup 5 7 7 10)
theorem t92554_ok : checkTreeNode 11 72 10 [1,0,7,0,4,8,6,9,3,2] [] [] t92554 = true := by
  decide +kernel
def t92553 : CertTree := (.branch false t132231 [(1,t132232),(7,t132233)])
theorem t92553_ok : checkTreeNode 11 72 10 [1,0,7,9,4,8,6,0,3,2] [] [] t92553 = true := by
  dsimp only [t92553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132231_ok,t132232_ok,t132233_ok]
  decide +kernel
def t92552 : CertTree := (.advance 0 2 t132230)
theorem t92552_ok : checkTreeNode 11 72 10 [1,9,7,0,4,8,6,0,3,2] [] [] t92552 = true := by
  dsimp only [t92552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132230_ok]
  decide +kernel
def t92551 : CertTree := (.branch false t132226 [(1,t132227),(3,t132228),(7,t132229)])
theorem t92551_ok : checkTreeNode 11 72 10 [1,0,7,0,4,8,6,0,3,2] [9] [] t92551 = true := by
  dsimp only [t92551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132226_ok,t132227_ok,t132228_ok,t132229_ok]
  decide +kernel
def t92550 : CertTree := (.conflictDup 3 5 7 9)
theorem t92550_ok : checkTreeNode 11 72 10 [1,0,7,8,4,0,6,9,3,2] [] [] t92550 = true := by
  decide +kernel
def t92549 : CertTree := (.conflictDup 2 4 5 7)
theorem t92549_ok : checkTreeNode 11 72 10 [1,0,7,8,4,9,6,0,3,2] [] [] t92549 = true := by
  decide +kernel
def t92548 : CertTree := (.advance 0 2 t132225)
theorem t92548_ok : checkTreeNode 11 72 10 [1,9,7,8,4,0,6,0,3,2] [] [] t92548 = true := by
  dsimp only [t92548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132225_ok]
  decide +kernel
def t92547 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92547_ok : checkTreeNode 11 72 10 [1,0,7,8,4,0,6,0,3,2] [9] [] t92547 = true := by
  decide +kernel
def t92546 : CertTree := (.branch false t132221 [(3,t132222),(5,t132223),(7,t132224)])
theorem t92546_ok : checkTreeNode 11 72 10 [1,8,7,0,4,0,6,0,3,2] [] [] t92546 = true := by
  dsimp only [t92546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132221_ok,t132222_ok,t132223_ok,t132224_ok]
  decide +kernel
def t92545 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92545_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,6,9,3,2] [8] [] t92545 = true := by
  decide +kernel
def t92544 : CertTree := (.branch false t132217 [(1,t132218),(3,t132219),(7,t132220)])
theorem t92544_ok : checkTreeNode 11 72 10 [1,0,7,0,4,9,6,0,3,2] [8] [] t92544 = true := by
  dsimp only [t92544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132217_ok,t132218_ok,t132219_ok,t132220_ok]
  decide +kernel
def t92543 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92543_ok : checkTreeNode 11 72 10 [1,0,7,9,4,0,6,0,3,2] [8] [] t92543 = true := by
  decide +kernel
def t92542 : CertTree := (.advance 0 2 t132216)
theorem t92542_ok : checkTreeNode 11 72 10 [1,9,7,0,4,0,6,0,3,2] [8] [] t92542 = true := by
  dsimp only [t92542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132216_ok]
  decide +kernel
def t92541 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92541_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,6,0,3,2] [9,8] [] t92541 = true := by
  decide +kernel
def t92540 : CertTree := (.branch false t132212 [(2,t132213),(3,t132214),(5,t132215)])
theorem t92540_ok : checkTreeNode 11 72 10 [1,7,0,0,4,0,6,9,3,2] [] [] t92540 = true := by
  dsimp only [t92540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132212_ok,t132213_ok,t132214_ok,t132215_ok]
  decide +kernel
def t92539 : CertTree := (.branch false t132208 [(2,t132209),(3,t132210),(7,t132211)])
theorem t92539_ok : checkTreeNode 11 72 10 [1,7,0,0,4,9,6,0,3,2] [] [] t92539 = true := by
  dsimp only [t92539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132208_ok,t132209_ok,t132210_ok,t132211_ok]
  decide +kernel
def t92538 : CertTree := (.branch false t132204 [(2,t132205),(5,t132206),(7,t132207)])
theorem t92538_ok : checkTreeNode 11 72 10 [1,7,0,9,4,0,6,0,3,2] [] [] t92538 = true := by
  dsimp only [t92538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132204_ok,t132205_ok,t132206_ok,t132207_ok]
  decide +kernel
def t92537 : CertTree := (.branch false t132200 [(3,t132201),(5,t132202),(7,t132203)])
theorem t92537_ok : checkTreeNode 11 72 10 [1,7,9,0,4,0,6,0,3,2] [] [] t92537 = true := by
  dsimp only [t92537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132200_ok,t132201_ok,t132202_ok,t132203_ok]
  decide +kernel
def t92536 : CertTree := (.branch false t132195 [(2,t132196),(3,t132197),(5,t132198),(7,t132199)])
theorem t92536_ok : checkTreeNode 11 72 10 [1,7,0,0,4,0,6,0,3,2] [9] [] t92536 = true := by
  dsimp only [t92536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132195_ok,t132196_ok,t132197_ok,t132198_ok,t132199_ok]
  decide +kernel
def t56002 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t56002_ok : checkTreeNode 11 72 9 [1,0,0,0,4,8,7,6,3,2] [] [] t56002 = true := by
  decide +kernel
def t56001 : CertTree := (.dual 4 [(1,p 0x3c631448a1082),(1,p 0x631848a1082)] [])
theorem t56001_ok : checkTreeNode 11 72 9 [1,0,0,8,4,0,7,6,3,2] [] [] t56001 = true := by
  decide +kernel
def t56000 : CertTree := (.advance 7 9 t92584)
theorem t56000_ok : checkTreeNode 11 72 9 [1,0,8,0,4,0,7,6,3,2] [] [] t56000 = true := by
  dsimp only [t56000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92584_ok]
  decide +kernel
def t55999 : CertTree := (.conflictDup 0 2 7 9)
theorem t55999_ok : checkTreeNode 11 72 9 [1,8,0,0,4,0,7,6,3,2] [] [] t55999 = true := by
  decide +kernel
def t55998 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t55998_ok : checkTreeNode 11 72 9 [1,0,0,0,4,0,7,6,3,2] [8] [] t55998 = true := by
  decide +kernel
def t55997 : CertTree := (.advance 7 9 t92583)
theorem t55997_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,8,6,3,2] [] [] t55997 = true := by
  dsimp only [t55997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92583_ok]
  decide +kernel
def t55996 : CertTree := (.advance 7 9 t92582)
theorem t55996_ok : checkTreeNode 11 72 9 [1,0,7,0,4,8,0,6,3,2] [] [] t55996 = true := by
  dsimp only [t55996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92582_ok]
  decide +kernel
def t55995 : CertTree := (.advance 7 9 t92581)
theorem t55995_ok : checkTreeNode 11 72 9 [1,0,7,8,4,0,0,6,3,2] [] [] t55995 = true := by
  dsimp only [t55995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92581_ok]
  decide +kernel
def t55994 : CertTree := (.conflictDup 0 2 7 9)
theorem t55994_ok : checkTreeNode 11 72 9 [1,8,7,0,4,0,0,6,3,2] [] [] t55994 = true := by
  decide +kernel
def t55993 : CertTree := (.dual 20 [(2,p 0x2a78e628d14830e1882),(2,p 0x2278c628b14830e1882),(1,p 0x79e318a14840e1882)] [])
theorem t55993_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,0,6,3,2] [8] [] t55993 = true := by
  decide +kernel
def t55992 : CertTree := (.conflictDup 4 6 7 10)
theorem t55992_ok : checkTreeNode 11 72 9 [1,0,0,0,4,8,6,7,3,2] [] [] t55992 = true := by
  decide +kernel
def t55991 : CertTree := (.conflictDup 3 5 7 10)
theorem t55991_ok : checkTreeNode 11 72 9 [1,0,0,8,4,0,6,7,3,2] [] [] t55991 = true := by
  decide +kernel
def t55990 : CertTree := (.branch false t92577 [(1,t92578),(3,t92579),(5,t92580)])
theorem t55990_ok : checkTreeNode 11 72 9 [1,0,8,0,4,0,6,7,3,2] [] [] t55990 = true := by
  dsimp only [t55990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92577_ok,t92578_ok,t92579_ok,t92580_ok]
  decide +kernel
def t55989 : CertTree := (.dual 4 [(1,p 0x78c628b1c318818c2),(1,p 0x18c61618c6)] [])
theorem t55989_ok : checkTreeNode 11 72 9 [1,8,0,0,4,0,6,7,3,2] [] [] t55989 = true := by
  decide +kernel
def t55988 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t55988_ok : checkTreeNode 11 72 9 [1,0,0,0,4,0,6,7,3,2] [8] [] t55988 = true := by
  decide +kernel
def t55987 : CertTree := (.conflictDup 5 7 7 10)
theorem t55987_ok : checkTreeNode 11 72 9 [1,0,0,0,4,7,6,8,3,2] [] [] t55987 = true := by
  decide +kernel
def t55986 : CertTree := (.branch false t92573 [(1,t92574),(2,t92575),(7,t92576)])
theorem t55986_ok : checkTreeNode 11 72 9 [1,0,0,8,4,7,6,0,3,2] [] [] t55986 = true := by
  dsimp only [t55986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92573_ok,t92574_ok,t92575_ok,t92576_ok]
  decide +kernel
def t55985 : CertTree := (.branch false t92569 [(1,t92570),(3,t92571),(7,t92572)])
theorem t55985_ok : checkTreeNode 11 72 9 [1,0,8,0,4,7,6,0,3,2] [] [] t55985 = true := by
  dsimp only [t55985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92569_ok,t92570_ok,t92571_ok,t92572_ok]
  decide +kernel
def t55984 : CertTree := (.advance 0 2 t92568)
theorem t55984_ok : checkTreeNode 11 72 9 [1,8,0,0,4,7,6,0,3,2] [] [] t55984 = true := by
  dsimp only [t55984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92568_ok]
  decide +kernel
def t55983 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t55983_ok : checkTreeNode 11 72 9 [1,0,0,0,4,7,6,0,3,2] [8] [] t55983 = true := by
  decide +kernel
def t55982 : CertTree := (.conflictDup 3 5 7 9)
theorem t55982_ok : checkTreeNode 11 72 9 [1,0,0,7,4,0,6,8,3,2] [] [] t55982 = true := by
  decide +kernel
def t55981 : CertTree := (.branch false t92564 [(1,t92565),(2,t92566),(7,t92567)])
theorem t55981_ok : checkTreeNode 11 72 9 [1,0,0,7,4,8,6,0,3,2] [] [] t55981 = true := by
  dsimp only [t55981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92564_ok,t92565_ok,t92566_ok,t92567_ok]
  decide +kernel
def t55980 : CertTree := (.branch false t92560 [(1,t92561),(5,t92562),(7,t92563)])
theorem t55980_ok : checkTreeNode 11 72 9 [1,0,8,7,4,0,6,0,3,2] [] [] t55980 = true := by
  dsimp only [t55980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92560_ok,t92561_ok,t92562_ok,t92563_ok]
  decide +kernel
def t55979 : CertTree := (.advance 0 2 t92559)
theorem t55979_ok : checkTreeNode 11 72 9 [1,8,0,7,4,0,6,0,3,2] [] [] t55979 = true := by
  dsimp only [t55979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92559_ok]
  decide +kernel
def t55978 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t55978_ok : checkTreeNode 11 72 9 [1,0,0,7,4,0,6,0,3,2] [8] [] t55978 = true := by
  decide +kernel
def t55977 : CertTree := (.branch false t92555 [(1,t92556),(3,t92557),(5,t92558)])
theorem t55977_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,6,8,3,2] [] [] t55977 = true := by
  dsimp only [t55977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92555_ok,t92556_ok,t92557_ok,t92558_ok]
  decide +kernel
def t55976 : CertTree := (.branch false t92551 [(1,t92552),(3,t92553),(7,t92554)])
theorem t55976_ok : checkTreeNode 11 72 9 [1,0,7,0,4,8,6,0,3,2] [] [] t55976 = true := by
  dsimp only [t55976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92551_ok,t92552_ok,t92553_ok,t92554_ok]
  decide +kernel
def t55975 : CertTree := (.branch false t92547 [(1,t92548),(5,t92549),(7,t92550)])
theorem t55975_ok : checkTreeNode 11 72 9 [1,0,7,8,4,0,6,0,3,2] [] [] t55975 = true := by
  dsimp only [t55975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92547_ok,t92548_ok,t92549_ok,t92550_ok]
  decide +kernel
def t55974 : CertTree := (.advance 0 2 t92546)
theorem t55974_ok : checkTreeNode 11 72 9 [1,8,7,0,4,0,6,0,3,2] [] [] t55974 = true := by
  dsimp only [t55974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92546_ok]
  decide +kernel
def t55973 : CertTree := (.branch false t92541 [(1,t92542),(3,t92543),(5,t92544),(7,t92545)])
theorem t55973_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,6,0,3,2] [8] [] t55973 = true := by
  dsimp only [t55973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92541_ok,t92542_ok,t92543_ok,t92544_ok,t92545_ok]
  decide +kernel
def t55972 : CertTree := (.branch false t92536 [(2,t92537),(3,t92538),(5,t92539),(7,t92540)])
theorem t55972_ok : checkTreeNode 11 72 9 [1,7,0,0,4,0,6,0,3,2] [] [] t55972 = true := by
  dsimp only [t55972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92536_ok,t92537_ok,t92538_ok,t92539_ok,t92540_ok]
  decide +kernel
def t28900 : CertTree := (.branch false t55998 [(1,t55999),(2,t56000),(3,t56001),(5,t56002)])
theorem t28900_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,7,6,3,2] [] [] t28900 = true := by
  dsimp only [t28900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55998_ok,t55999_ok,t56000_ok,t56001_ok,t56002_ok]
  decide +kernel
def t28899 : CertTree := (.conflictDup 4 6 7 10)
theorem t28899_ok : checkTreeNode 11 72 8 [1,0,0,0,4,7,0,6,3,2] [] [] t28899 = true := by
  decide +kernel
def t28898 : CertTree := (.conflictDup 3 5 7 10)
theorem t28898_ok : checkTreeNode 11 72 8 [1,0,0,7,4,0,0,6,3,2] [] [] t28898 = true := by
  decide +kernel
def t28897 : CertTree := (.branch false t55993 [(1,t55994),(3,t55995),(5,t55996),(6,t55997)])
theorem t28897_ok : checkTreeNode 11 72 8 [1,0,7,0,4,0,0,6,3,2] [] [] t28897 = true := by
  dsimp only [t28897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55993_ok,t55994_ok,t55995_ok,t55996_ok,t55997_ok]
  decide +kernel
def t28896 : CertTree := (.dual 1 [(1,p 0xf18c61218c6)] [])
theorem t28896_ok : checkTreeNode 11 72 8 [1,7,0,0,4,0,0,6,3,2] [] [] t28896 = true := by
  decide +kernel
def t28895 : CertTree := (.dual 16 [(1,p 0x55324c51a6962882),(2,p 0x4cd18c51638e1082),(1,p 0xd18c51638a1082),(1,p 0x18c6)] [])
theorem t28895_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,0,6,3,2] [7] [] t28895 = true := by
  decide +kernel
def t28894 : CertTree := (.branch false t55988 [(1,t55989),(2,t55990),(3,t55991),(5,t55992)])
theorem t28894_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,6,7,3,2] [] [] t28894 = true := by
  dsimp only [t28894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55988_ok,t55989_ok,t55990_ok,t55991_ok,t55992_ok]
  decide +kernel
def t28893 : CertTree := (.branch false t55983 [(1,t55984),(2,t55985),(3,t55986),(7,t55987)])
theorem t28893_ok : checkTreeNode 11 72 8 [1,0,0,0,4,7,6,0,3,2] [] [] t28893 = true := by
  dsimp only [t28893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55983_ok,t55984_ok,t55985_ok,t55986_ok,t55987_ok]
  decide +kernel
def t28892 : CertTree := (.branch false t55978 [(1,t55979),(2,t55980),(5,t55981),(7,t55982)])
theorem t28892_ok : checkTreeNode 11 72 8 [1,0,0,7,4,0,6,0,3,2] [] [] t28892 = true := by
  dsimp only [t28892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55978_ok,t55979_ok,t55980_ok,t55981_ok,t55982_ok]
  decide +kernel
def t28891 : CertTree := (.branch false t55973 [(1,t55974),(3,t55975),(5,t55976),(7,t55977)])
theorem t28891_ok : checkTreeNode 11 72 8 [1,0,7,0,4,0,6,0,3,2] [] [] t28891 = true := by
  dsimp only [t28891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55973_ok,t55974_ok,t55975_ok,t55976_ok,t55977_ok]
  decide +kernel
def t28890 : CertTree := (.advance 0 2 t55972)
theorem t28890_ok : checkTreeNode 11 72 8 [1,7,0,0,4,0,6,0,3,2] [] [] t28890 = true := by
  dsimp only [t28890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55972_ok]
  decide +kernel
def t28889 : CertTree := (.dual 10002 [(1667,p 0xa94838f1cc51a58e1882),(1666,p 0x18c61238a1082)] [])
theorem t28889_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,6,0,3,2] [7] [] t28889 = true := by
  decide +kernel
def t12066 : CertTree := (.branch false t28895 [(1,t28896),(2,t28897),(3,t28898),(5,t28899),(6,t28900)])
theorem t12066_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,6,3,2] [] [] t12066 = true := by
  dsimp only [t12066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28895_ok,t28896_ok,t28897_ok,t28898_ok,t28899_ok,t28900_ok]
  decide +kernel
def t12065 : CertTree := (.branch false t28889 [(1,t28890),(2,t28891),(3,t28892),(5,t28893),(7,t28894)])
theorem t12065_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,6,0,3,2] [] [] t12065 = true := by
  dsimp only [t12065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28889_ok,t28890_ok,t28891_ok,t28892_ok,t28893_ok,t28894_ok]
  decide +kernel
end Pure11L72
