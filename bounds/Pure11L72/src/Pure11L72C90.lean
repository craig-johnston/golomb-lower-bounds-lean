import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228622 : CertTree := (.conflictDup 2 6 6 10)
theorem t228622_ok : checkTreeNode 11 72 17 [1,8,14,4,2,11,16,3,7,5] [] [] t228622 = true := by
  decide +kernel
def t228621 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228621_ok : checkTreeNode 11 72 17 [1,8,14,4,2,11,0,3,7,5] [16] [] t228621 = true := by
  decide +kernel
def t226106 : CertTree := (.branch false t228621 [(6,t228622)])
theorem t226106_ok : checkTreeNode 11 72 16 [1,8,14,4,2,11,0,3,7,5] [] [] t226106 = true := by
  dsimp only [t226106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228621_ok,t228622_ok]
  decide +kernel
def t220921 : CertTree := (.conflictDup 3 6 6 8)
theorem t220921_ok : checkTreeNode 11 72 15 [1,8,0,4,2,11,14,3,7,5] [] [] t220921 = true := by
  decide +kernel
def t220920 : CertTree := (.advance 7 10 t226106)
theorem t220920_ok : checkTreeNode 11 72 15 [1,8,14,4,2,11,0,3,7,5] [] [] t220920 = true := by
  dsimp only [t220920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226106_ok]
  decide +kernel
def t220919 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220919_ok : checkTreeNode 11 72 15 [1,8,0,4,2,11,0,3,7,5] [14] [] t220919 = true := by
  decide +kernel
def t220918 : CertTree := (.dual 10000 [(1429,p 0x162906),(1428,p 0x162106)] [])
theorem t220918_ok : checkTreeNode 11 72 15 [1,7,4,0,2,14,6,3,10,5] [] [] t220918 = true := by
  decide +kernel
def t220917 : CertTree := (.conflictDup 2 4 7 10)
theorem t220917_ok : checkTreeNode 11 72 15 [1,7,4,14,2,0,6,3,10,5] [] [] t220917 = true := by
  decide +kernel
def t220916 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t220916_ok : checkTreeNode 11 72 15 [1,7,4,0,2,0,6,3,10,5] [14] [] t220916 = true := by
  decide +kernel
def t209027 : CertTree := (.conflictDup 4 6 7 10)
theorem t209027_ok : checkTreeNode 11 72 14 [1,8,0,4,2,13,11,3,7,5] [] [] t209027 = true := by
  decide +kernel
def t209026 : CertTree := (.conflictDup 0 4 6 10)
theorem t209026_ok : checkTreeNode 11 72 14 [1,8,13,4,2,0,11,3,7,5] [] [] t209026 = true := by
  decide +kernel
def t209025 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209025_ok : checkTreeNode 11 72 14 [1,8,0,4,2,0,11,3,7,5] [13] [] t209025 = true := by
  decide +kernel
def t209024 : CertTree := (.branch false t220919 [(2,t220920),(6,t220921)])
theorem t209024_ok : checkTreeNode 11 72 14 [1,8,0,4,2,11,0,3,7,5] [] [] t209024 = true := by
  dsimp only [t209024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220919_ok,t220920_ok,t220921_ok]
  decide +kernel
def t209023 : CertTree := (.conflictDup 4 6 7 10)
theorem t209023_ok : checkTreeNode 11 72 14 [1,9,0,4,2,13,11,3,5,7] [] [] t209023 = true := by
  decide +kernel
def t209022 : CertTree := (.conflictDup 1 4 6 10)
theorem t209022_ok : checkTreeNode 11 72 14 [1,9,13,4,2,0,11,3,5,7] [] [] t209022 = true := by
  decide +kernel
def t209021 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209021_ok : checkTreeNode 11 72 14 [1,9,0,4,2,0,11,3,5,7] [13] [] t209021 = true := by
  decide +kernel
def t209020 : CertTree := (.branch false t220916 [(3,t220917),(5,t220918)])
theorem t209020_ok : checkTreeNode 11 72 14 [1,7,4,0,2,0,6,3,10,5] [] [] t209020 = true := by
  dsimp only [t209020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220916_ok,t220917_ok,t220918_ok]
  decide +kernel
def t186363 : CertTree := (.branch false t209025 [(2,t209026),(5,t209027)])
theorem t186363_ok : checkTreeNode 11 72 13 [1,8,0,4,2,0,11,3,7,5] [] [] t186363 = true := by
  dsimp only [t186363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209025_ok,t209026_ok,t209027_ok]
  decide +kernel
def t186362 : CertTree := (.advance 4 6 t209024)
theorem t186362_ok : checkTreeNode 11 72 13 [1,8,0,4,2,11,0,3,7,5] [] [] t186362 = true := by
  dsimp only [t186362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209024_ok]
  decide +kernel
def t186361 : CertTree := (.branch false t209021 [(2,t209022),(5,t209023)])
theorem t186361_ok : checkTreeNode 11 72 13 [1,9,0,4,2,0,11,3,5,7] [] [] t186361 = true := by
  dsimp only [t186361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209021_ok,t209022_ok,t209023_ok]
  decide +kernel
def t186360 : CertTree := (.advance 7 9 t209020)
theorem t186360_ok : checkTreeNode 11 72 13 [1,7,4,0,2,0,6,3,10,5] [] [] t186360 = true := by
  dsimp only [t186360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209020_ok]
  decide +kernel
def t155076 : CertTree := (.advance 8 10 t186363)
theorem t155076_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,11,3,7,5] [] [] t155076 = true := by
  dsimp only [t155076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186363_ok]
  decide +kernel
def t155075 : CertTree := (.advance 8 10 t186362)
theorem t155075_ok : checkTreeNode 11 72 12 [1,8,0,4,2,11,0,3,7,5] [] [] t155075 = true := by
  dsimp only [t155075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186362_ok]
  decide +kernel
def t155074 : CertTree := (.conflictDup 2 4 7 10)
theorem t155074_ok : checkTreeNode 11 72 12 [1,8,11,4,2,0,0,3,7,5] [] [] t155074 = true := by
  decide +kernel
def t155073 : CertTree := (.dual 16 [(1,p 0x154c9314318834518828c2),(2,p 0x4cd18c50e18c4),(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t155073_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,0,3,7,5] [11] [] t155073 = true := by
  decide +kernel
def t155072 : CertTree := (.conflictDup 3 6 7 10)
theorem t155072_ok : checkTreeNode 11 72 12 [1,7,0,4,2,11,10,3,9,5] [] [] t155072 = true := by
  decide +kernel
def t155071 : CertTree := (.conflictDup 2 5 7 10)
theorem t155071_ok : checkTreeNode 11 72 12 [1,7,11,4,2,0,10,3,9,5] [] [] t155071 = true := by
  decide +kernel
def t155070 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t155070_ok : checkTreeNode 11 72 12 [1,7,0,4,2,0,10,3,9,5] [11] [] t155070 = true := by
  decide +kernel
def t155069 : CertTree := (.advance 8 10 t186361)
theorem t155069_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,11,3,5,7] [] [] t155069 = true := by
  dsimp only [t155069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186361_ok]
  decide +kernel
def t155068 : CertTree := (.dual 2 [(1,p 0x839c20c6)] [])
theorem t155068_ok : checkTreeNode 11 72 12 [1,9,0,4,2,11,0,3,5,7] [] [] t155068 = true := by
  decide +kernel
def t155067 : CertTree := (.conflictDup 2 4 7 10)
theorem t155067_ok : checkTreeNode 11 72 12 [1,9,11,4,2,0,0,3,5,7] [] [] t155067 = true := by
  decide +kernel
def t155066 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155066_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,0,3,5,7] [11] [] t155066 = true := by
  decide +kernel
def t155065 : CertTree := (.advance 0 3 t186360)
theorem t155065_ok : checkTreeNode 11 72 12 [1,7,4,0,2,0,6,3,10,5] [] [] t155065 = true := by
  dsimp only [t155065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186360_ok]
  decide +kernel
def t117514 : CertTree := (.branch false t155073 [(2,t155074),(5,t155075),(6,t155076)])
theorem t117514_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,0,3,7,5] [] [] t117514 = true := by
  dsimp only [t117514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155073_ok,t155074_ok,t155075_ok,t155076_ok]
  decide +kernel
def t117513 : CertTree := (.branch false t155070 [(2,t155071),(5,t155072)])
theorem t117513_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,10,3,9,5] [] [] t117513 = true := by
  dsimp only [t117513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155070_ok,t155071_ok,t155072_ok]
  decide +kernel
def t117512 : CertTree := (.conflictDup 4 6 7 9)
theorem t117512_ok : checkTreeNode 11 72 11 [1,7,0,4,2,10,0,3,9,5] [] [] t117512 = true := by
  decide +kernel
def t117511 : CertTree := (.conflictDup 2 4 8 10)
theorem t117511_ok : checkTreeNode 11 72 11 [1,7,10,4,2,0,0,3,9,5] [] [] t117511 = true := by
  decide +kernel
def t117510 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t117510_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,0,3,9,5] [10] [] t117510 = true := by
  decide +kernel
def t117509 : CertTree := (.conflictDup 3 6 8 10)
theorem t117509_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,0,3,10,5] [] [] t117509 = true := by
  decide +kernel
def t117508 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t117508_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,10,3,0,5] [] [] t117508 = true := by
  decide +kernel
def t117507 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t117507_ok : checkTreeNode 11 72 11 [1,7,10,4,2,9,0,3,0,5] [] [] t117507 = true := by
  decide +kernel
def t117506 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t117506_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,0,3,0,5] [10] [] t117506 = true := by
  decide +kernel
def t117505 : CertTree := (.branch false t155066 [(2,t155067),(5,t155068),(6,t155069)])
theorem t117505_ok : checkTreeNode 11 72 11 [1,9,0,4,2,0,0,3,5,7] [] [] t117505 = true := by
  dsimp only [t117505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155066_ok,t155067_ok,t155068_ok,t155069_ok]
  decide +kernel
def t117504 : CertTree := (.advance 1 3 t155065)
theorem t117504_ok : checkTreeNode 11 72 11 [1,7,4,0,2,0,6,3,10,5] [] [] t117504 = true := by
  dsimp only [t117504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155065_ok]
  decide +kernel
def t117503 : CertTree := (.conflictDup 0 3 4 6)
theorem t117503_ok : checkTreeNode 11 72 11 [1,7,4,0,2,10,6,3,0,5] [] [] t117503 = true := by
  decide +kernel
def t117502 : CertTree := (.conflictDup 0 3 3 5)
theorem t117502_ok : checkTreeNode 11 72 11 [1,7,4,10,2,0,6,3,0,5] [] [] t117502 = true := by
  decide +kernel
def t117501 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t117501_ok : checkTreeNode 11 72 11 [1,7,4,0,2,0,6,3,0,5] [10] [] t117501 = true := by
  decide +kernel
def t117500 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t117500_ok : checkTreeNode 11 72 11 [1,0,4,0,2,7,10,3,5,6] [] [] t117500 = true := by
  decide +kernel
def t117499 : CertTree := (.conflictDup 2 4 7 10)
theorem t117499_ok : checkTreeNode 11 72 11 [1,0,4,10,2,7,0,3,5,6] [] [] t117499 = true := by
  decide +kernel
def t117498 : CertTree := (.conflictDup 0 2 8 10)
theorem t117498_ok : checkTreeNode 11 72 11 [1,10,4,0,2,7,0,3,5,6] [] [] t117498 = true := by
  decide +kernel
def t117497 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117497_ok : checkTreeNode 11 72 11 [1,0,4,0,2,7,0,3,5,6] [10] [] t117497 = true := by
  decide +kernel
def t117496 : CertTree := (.conflictDup 0 3 7 9)
theorem t117496_ok : checkTreeNode 11 72 11 [1,8,4,0,2,5,0,3,10,6] [] [] t117496 = true := by
  decide +kernel
def t117495 : CertTree := (.conflictDup 0 3 6 8)
theorem t117495_ok : checkTreeNode 11 72 11 [1,8,4,0,2,5,10,3,0,6] [] [] t117495 = true := by
  decide +kernel
def t117494 : CertTree := (.conflictDup 1 3 3 5)
theorem t117494_ok : checkTreeNode 11 72 11 [1,8,4,10,2,5,0,3,0,6] [] [] t117494 = true := by
  decide +kernel
def t117493 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117493_ok : checkTreeNode 11 72 11 [1,8,4,0,2,5,0,3,0,6] [10] [] t117493 = true := by
  decide +kernel
def t79053 : CertTree := (.conflictDup 3 6 7 10)
theorem t79053_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,8,3,7,5] [] [] t79053 = true := by
  decide +kernel
def t79052 : CertTree := (.conflictDup 2 5 7 10)
theorem t79052_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,8,3,7,5] [] [] t79052 = true := by
  decide +kernel
def t79051 : CertTree := (.conflictDup 0 2 7 9)
theorem t79051_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,8,3,7,5] [] [] t79051 = true := by
  decide +kernel
def t79050 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79050_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,8,3,7,5] [9] [] t79050 = true := by
  decide +kernel
def t79049 : CertTree := (.advance 7 9 t117514)
theorem t79049_ok : checkTreeNode 11 72 10 [1,8,0,4,2,0,0,3,7,5] [] [] t79049 = true := by
  dsimp only [t79049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117514_ok]
  decide +kernel
def t79048 : CertTree := (.conflictDup 5 7 7 10)
theorem t79048_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,7,3,8,5] [] [] t79048 = true := by
  decide +kernel
def t79047 : CertTree := (.conflictDup 2 4 8 10)
theorem t79047_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,7,3,8,5] [] [] t79047 = true := by
  decide +kernel
def t79046 : CertTree := (.conflictDup 0 2 6 8)
theorem t79046_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,7,3,8,5] [] [] t79046 = true := by
  decide +kernel
def t79045 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79045_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,7,3,8,5] [9] [] t79045 = true := by
  decide +kernel
def t79044 : CertTree := (.branch false t117510 [(2,t117511),(5,t117512),(6,t117513)])
theorem t79044_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,0,3,9,5] [] [] t79044 = true := by
  dsimp only [t79044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117510_ok,t117511_ok,t117512_ok,t117513_ok]
  decide +kernel
def t79043 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t79043_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,9,3,0,5] [] [] t79043 = true := by
  decide +kernel
def t79042 : CertTree := (.branch false t117506 [(2,t117507),(6,t117508),(8,t117509)])
theorem t79042_ok : checkTreeNode 11 72 10 [1,7,0,4,2,9,0,3,0,5] [] [] t79042 = true := by
  dsimp only [t79042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117506_ok,t117507_ok,t117508_ok,t117509_ok]
  decide +kernel
def t79041 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t79041_ok : checkTreeNode 11 72 10 [1,7,9,4,2,0,0,3,0,5] [] [] t79041 = true := by
  decide +kernel
def t79040 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t79040_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,0,3,0,5] [9] [] t79040 = true := by
  decide +kernel
def t79039 : CertTree := (.conflictDup 6 8 8 10)
theorem t79039_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,9,3,5,7] [] [] t79039 = true := by
  decide +kernel
def t79038 : CertTree := (.conflictDup 3 6 7 10)
theorem t79038_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,0,3,5,7] [] [] t79038 = true := by
  decide +kernel
def t79037 : CertTree := (.conflictDup 2 5 7 10)
theorem t79037_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,0,3,5,7] [] [] t79037 = true := by
  decide +kernel
def t79036 : CertTree := (.advance 0 2 t117505)
theorem t79036_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,0,3,5,7] [] [] t79036 = true := by
  dsimp only [t79036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117505_ok]
  decide +kernel
def t79035 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t79035_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,0,3,5,7] [9] [] t79035 = true := by
  decide +kernel
def t79034 : CertTree := (.branch false t117501 [(3,t117502),(5,t117503),(8,t117504)])
theorem t79034_ok : checkTreeNode 11 72 10 [1,7,4,0,2,0,6,3,0,5] [] [] t79034 = true := by
  dsimp only [t79034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117501_ok,t117502_ok,t117503_ok,t117504_ok]
  decide +kernel
def t79033 : CertTree := (.conflictDup 6 8 8 10)
theorem t79033_ok : checkTreeNode 11 72 10 [1,0,4,0,2,6,9,3,7,5] [] [] t79033 = true := by
  decide +kernel
def t79032 : CertTree := (.conflictDup 2 5 7 10)
theorem t79032_ok : checkTreeNode 11 72 10 [1,0,4,9,2,6,0,3,7,5] [] [] t79032 = true := by
  decide +kernel
def t79031 : CertTree := (.conflictDup 0 2 7 9)
theorem t79031_ok : checkTreeNode 11 72 10 [1,9,4,0,2,6,0,3,7,5] [] [] t79031 = true := by
  decide +kernel
def t79030 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79030_ok : checkTreeNode 11 72 10 [1,0,4,0,2,6,0,3,7,5] [9] [] t79030 = true := by
  decide +kernel
def t79029 : CertTree := (.branch false t117497 [(1,t117498),(3,t117499),(6,t117500)])
theorem t79029_ok : checkTreeNode 11 72 10 [1,0,4,0,2,7,0,3,5,6] [] [] t79029 = true := by
  dsimp only [t79029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117497_ok,t117498_ok,t117499_ok,t117500_ok]
  decide +kernel
def t79028 : CertTree := (.conflictDup 5 7 8 10)
theorem t79028_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,9,3,8,6] [] [] t79028 = true := by
  decide +kernel
def t79027 : CertTree := (.conflictDup 3 5 7 9)
theorem t79027_ok : checkTreeNode 11 72 10 [1,0,4,9,2,5,0,3,8,6] [] [] t79027 = true := by
  decide +kernel
def t79026 : CertTree := (.conflictDup 0 3 8 10)
theorem t79026_ok : checkTreeNode 11 72 10 [1,9,4,0,2,5,0,3,8,6] [] [] t79026 = true := by
  decide +kernel
def t79025 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79025_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,0,3,8,6] [9] [] t79025 = true := by
  decide +kernel
def t79024 : CertTree := (.branch false t117493 [(3,t117494),(6,t117495),(8,t117496)])
theorem t79024_ok : checkTreeNode 11 72 10 [1,8,4,0,2,5,0,3,0,6] [] [] t79024 = true := by
  dsimp only [t79024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117493_ok,t117494_ok,t117495_ok,t117496_ok]
  decide +kernel
def t45640 : CertTree := (.branch false t79050 [(1,t79051),(2,t79052),(5,t79053)])
theorem t45640_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,8,3,7,5] [] [] t45640 = true := by
  dsimp only [t45640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79050_ok,t79051_ok,t79052_ok,t79053_ok]
  decide +kernel
def t45639 : CertTree := (.conflictDup 4 6 7 9)
theorem t45639_ok : checkTreeNode 11 72 9 [1,0,0,4,2,8,0,3,7,5] [] [] t45639 = true := by
  decide +kernel
def t45638 : CertTree := (.conflictDup 2 4 8 10)
theorem t45638_ok : checkTreeNode 11 72 9 [1,0,8,4,2,0,0,3,7,5] [] [] t45638 = true := by
  decide +kernel
def t45637 : CertTree := (.advance 0 2 t79049)
theorem t45637_ok : checkTreeNode 11 72 9 [1,8,0,4,2,0,0,3,7,5] [] [] t45637 = true := by
  dsimp only [t45637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79049_ok]
  decide +kernel
def t45636 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t45636_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,0,3,7,5] [8] [] t45636 = true := by
  decide +kernel
def t45635 : CertTree := (.branch false t79045 [(1,t79046),(2,t79047),(5,t79048)])
theorem t45635_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,7,3,8,5] [] [] t45635 = true := by
  dsimp only [t45635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79045_ok,t79046_ok,t79047_ok,t79048_ok]
  decide +kernel
def t45634 : CertTree := (.conflictDup 4 6 6 8)
theorem t45634_ok : checkTreeNode 11 72 9 [1,0,0,4,2,8,7,3,0,5] [] [] t45634 = true := by
  decide +kernel
def t45633 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882)] [])
theorem t45633_ok : checkTreeNode 11 72 9 [1,0,8,4,2,0,7,3,0,5] [] [] t45633 = true := by
  decide +kernel
def t45632 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2),(4,p 0x4a52)] [])
theorem t45632_ok : checkTreeNode 11 72 9 [1,8,0,4,2,0,7,3,0,5] [] [] t45632 = true := by
  decide +kernel
def t45631 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t45631_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,7,3,0,5] [8] [] t45631 = true := by
  decide +kernel
def t45630 : CertTree := (.branch false t79040 [(2,t79041),(5,t79042),(6,t79043),(8,t79044)])
theorem t45630_ok : checkTreeNode 11 72 9 [1,7,0,4,2,0,0,3,0,5] [] [] t45630 = true := by
  dsimp only [t45630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79040_ok,t79041_ok,t79042_ok,t79043_ok,t79044_ok]
  decide +kernel
def t45629 : CertTree := (.branch false t79035 [(1,t79036),(2,t79037),(5,t79038),(6,t79039)])
theorem t45629_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,0,3,5,7] [] [] t45629 = true := by
  dsimp only [t45629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79035_ok,t79036_ok,t79037_ok,t79038_ok,t79039_ok]
  decide +kernel
def t45628 : CertTree := (.advance 6 8 t79034)
theorem t45628_ok : checkTreeNode 11 72 9 [1,7,4,0,2,0,6,3,0,5] [] [] t45628 = true := by
  dsimp only [t45628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79034_ok]
  decide +kernel
def t45627 : CertTree := (.branch false t79030 [(1,t79031),(3,t79032),(6,t79033)])
theorem t45627_ok : checkTreeNode 11 72 9 [1,0,4,0,2,6,0,3,7,5] [] [] t45627 = true := by
  dsimp only [t45627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79030_ok,t79031_ok,t79032_ok,t79033_ok]
  decide +kernel
def t45626 : CertTree := (.conflictDup 0 3 7 9)
theorem t45626_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,0,3,8,5] [] [] t45626 = true := by
  decide +kernel
def t45625 : CertTree := (.conflictDup 0 3 6 8)
theorem t45625_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,8,3,0,5] [] [] t45625 = true := by
  decide +kernel
def t45624 : CertTree := (.conflictDup 1 3 4 6)
theorem t45624_ok : checkTreeNode 11 72 9 [1,6,4,0,2,8,0,3,0,5] [] [] t45624 = true := by
  decide +kernel
def t45623 : CertTree := (.conflictDup 1 3 3 5)
theorem t45623_ok : checkTreeNode 11 72 9 [1,6,4,8,2,0,0,3,0,5] [] [] t45623 = true := by
  decide +kernel
def t45622 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45622_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,0,3,0,5] [8] [] t45622 = true := by
  decide +kernel
def t45621 : CertTree := (.advance 4 6 t79029)
theorem t45621_ok : checkTreeNode 11 72 9 [1,0,4,0,2,7,0,3,5,6] [] [] t45621 = true := by
  dsimp only [t45621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79029_ok]
  decide +kernel
def t45620 : CertTree := (.branch false t79025 [(1,t79026),(3,t79027),(6,t79028)])
theorem t45620_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,3,8,6] [] [] t45620 = true := by
  dsimp only [t45620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79025_ok,t79026_ok,t79027_ok,t79028_ok]
  decide +kernel
def t45619 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t45619_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,8,3,0,6] [] [] t45619 = true := by
  decide +kernel
def t45618 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t45618_ok : checkTreeNode 11 72 9 [1,0,4,8,2,5,0,3,0,6] [] [] t45618 = true := by
  decide +kernel
def t45617 : CertTree := (.advance 0 2 t79024)
theorem t45617_ok : checkTreeNode 11 72 9 [1,8,4,0,2,5,0,3,0,6] [] [] t45617 = true := by
  dsimp only [t45617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79024_ok]
  decide +kernel
def t45616 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45616_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,3,0,6] [8] [] t45616 = true := by
  decide +kernel
def t45615 : CertTree := (.dual 4 [(1,p 0x44d18c5162106),(1,p 0x113463142108)] [])
theorem t45615_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,0,3,8,7] [] [] t45615 = true := by
  decide +kernel
def t45614 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x25291a318a),(2,p 0x4a52)] [])
theorem t45614_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,8,3,0,7] [] [] t45614 = true := by
  decide +kernel
def t45613 : CertTree := (.conflictDup 0 3 4 6)
theorem t45613_ok : checkTreeNode 11 72 9 [1,5,4,0,2,8,0,3,0,7] [] [] t45613 = true := by
  decide +kernel
def t45612 : CertTree := (.conflictDup 0 3 3 5)
theorem t45612_ok : checkTreeNode 11 72 9 [1,5,4,8,2,0,0,3,0,7] [] [] t45612 = true := by
  decide +kernel
def t45611 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45611_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,0,3,0,7] [8] [] t45611 = true := by
  decide +kernel
def t22569 : CertTree := (.branch false t45636 [(1,t45637),(2,t45638),(5,t45639),(6,t45640)])
theorem t22569_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,3,7,5] [] [] t22569 = true := by
  dsimp only [t22569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45636_ok,t45637_ok,t45638_ok,t45639_ok,t45640_ok]
  decide +kernel
def t22568 : CertTree := (.branch false t45631 [(1,t45632),(2,t45633),(5,t45634),(8,t45635)])
theorem t22568_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,7,3,0,5] [] [] t22568 = true := by
  dsimp only [t22568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45631_ok,t45632_ok,t45633_ok,t45634_ok,t45635_ok]
  decide +kernel
def t22567 : CertTree := (.dual 10003 [(755,p 0xa94941528e612728839069a3082),(188,p 0xa92940739c38a1082),(755,p 0x5494a038a1082),(189,p 0x29290a1082)] [])
theorem t22567_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,0,3,0,5] [] [] t22567 = true := by
  decide +kernel
def t22566 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882)] [])
theorem t22566_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,0,3,0,5] [] [] t22566 = true := by
  decide +kernel
def t22565 : CertTree := (.advance 0 2 t45630)
theorem t22565_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,0,3,0,5] [] [] t22565 = true := by
  dsimp only [t22565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45630_ok]
  decide +kernel
def t22564 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t22564_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,3,0,5] [7] [] t22564 = true := by
  decide +kernel
def t22563 : CertTree := (.advance 7 9 t45629)
theorem t22563_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,3,5,7] [] [] t22563 = true := by
  dsimp only [t22563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45629_ok]
  decide +kernel
def t22562 : CertTree := (.dual 9998 [(690,p 0x15294914a40a51ca9062873106962882),(344,p 0x15294914a40a51c88e62873105962882),(863,p 0x294a0a1082)] [])
theorem t22562_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,7,3,5,0] [] [] t22562 = true := by
  decide +kernel
def t22561 : CertTree := (.dual 50 [(2,p 0x15294914a41528e612728939069a2882),(1,p 0x15294914a41520e60e72873906962882),(2,p 0x15294914a4151ce60e72873905962882),(3,p 0x54a5241084),(5,p 0xa5281084),(17,p 0x5294)] [])
theorem t22561_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,0,3,5,0] [] [] t22561 = true := by
  decide +kernel
def t22560 : CertTree := (.dual 10000 [(385,p 0x15294914a4154c731439881cc3162882),(1153,p 0xa94a48a5209a2318a18c4122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t22560_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,0,3,5,0] [] [] t22560 = true := by
  decide +kernel
def t22559 : CertTree := (.conflictDup 0 2 7 9)
theorem t22559_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,0,3,5,0] [] [] t22559 = true := by
  decide +kernel
def t22558 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t22558_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,3,5,0] [7] [] t22558 = true := by
  decide +kernel
def t22557 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22557_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,7,3,6,5] [] [] t22557 = true := by
  decide +kernel
def t22556 : CertTree := (.conflictDup 4 6 7 9)
theorem t22556_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,0,3,6,5] [] [] t22556 = true := by
  decide +kernel
def t22555 : CertTree := (.conflictDup 2 4 8 10)
theorem t22555_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,0,3,6,5] [] [] t22555 = true := by
  decide +kernel
def t22554 : CertTree := (.conflictDup 1 3 8 10)
theorem t22554_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,0,3,6,5] [] [] t22554 = true := by
  decide +kernel
def t22553 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22553_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,0,3,6,5] [7] [] t22553 = true := by
  decide +kernel
def t22552 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22552_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,6,3,7,5] [] [] t22552 = true := by
  decide +kernel
def t22551 : CertTree := (.conflictDup 4 6 6 8)
theorem t22551_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,6,3,0,5] [] [] t22551 = true := by
  decide +kernel
def t22550 : CertTree := (.conflictDup 3 5 6 8)
theorem t22550_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,6,3,0,5] [] [] t22550 = true := by
  decide +kernel
def t22549 : CertTree := (.advance 0 2 t45628)
theorem t22549_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,6,3,0,5] [] [] t22549 = true := by
  dsimp only [t22549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45628_ok]
  decide +kernel
def t22548 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22548_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,6,3,0,5] [7] [] t22548 = true := by
  decide +kernel
def t22547 : CertTree := (.advance 4 6 t45627)
theorem t22547_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,0,3,7,5] [] [] t22547 = true := by
  dsimp only [t22547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45627_ok]
  decide +kernel
def t22546 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t22546_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,7,3,0,5] [] [] t22546 = true := by
  decide +kernel
def t22545 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t22545_ok : checkTreeNode 11 72 8 [1,0,4,7,2,6,0,3,0,5] [] [] t22545 = true := by
  decide +kernel
def t22544 : CertTree := (.conflictDup 0 2 4 6)
theorem t22544_ok : checkTreeNode 11 72 8 [1,7,4,0,2,6,0,3,0,5] [] [] t22544 = true := by
  decide +kernel
def t22543 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22543_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,0,3,0,5] [7] [] t22543 = true := by
  decide +kernel
def t22542 : CertTree := (.branch false t45622 [(3,t45623),(5,t45624),(6,t45625),(8,t45626)])
theorem t22542_ok : checkTreeNode 11 72 8 [1,6,4,0,2,0,0,3,0,5] [] [] t22542 = true := by
  dsimp only [t22542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45622_ok,t45623_ok,t45624_ok,t45625_ok,t45626_ok]
  decide +kernel
def t22541 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22541_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,7,3,5,6] [] [] t22541 = true := by
  decide +kernel
def t22540 : CertTree := (.advance 7 9 t45621)
theorem t22540_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,0,3,5,6] [] [] t22540 = true := by
  dsimp only [t22540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45621_ok]
  decide +kernel
def t22539 : CertTree := (.conflictDup 2 4 8 10)
theorem t22539_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,0,3,5,6] [] [] t22539 = true := by
  decide +kernel
def t22538 : CertTree := (.conflictDup 1 3 8 10)
theorem t22538_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,0,3,5,6] [] [] t22538 = true := by
  decide +kernel
def t22537 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22537_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,0,3,5,6] [7] [] t22537 = true := by
  decide +kernel
def t22536 : CertTree := (.branch false t45616 [(1,t45617),(3,t45618),(6,t45619),(8,t45620)])
theorem t22536_ok : checkTreeNode 11 72 8 [1,0,4,0,2,5,0,3,0,6] [] [] t22536 = true := by
  dsimp only [t22536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45616_ok,t45617_ok,t45618_ok,t45619_ok,t45620_ok]
  decide +kernel
def t22535 : CertTree := (.branch false t45611 [(3,t45612),(5,t45613),(6,t45614),(8,t45615)])
theorem t22535_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,3,0,7] [] [] t22535 = true := by
  dsimp only [t22535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45611_ok,t45612_ok,t45613_ok,t45614_ok,t45615_ok]
  decide +kernel
def t22534 : CertTree := (.conflictDup 0 3 7 9)
theorem t22534_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,3,7,0] [] [] t22534 = true := by
  decide +kernel
def t22533 : CertTree := (.conflictDup 0 3 6 8)
theorem t22533_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,7,3,0,0] [] [] t22533 = true := by
  decide +kernel
def t22532 : CertTree := (.conflictDup 1 3 4 6)
theorem t22532_ok : checkTreeNode 11 72 8 [1,5,4,0,2,7,0,3,0,0] [] [] t22532 = true := by
  decide +kernel
def t22531 : CertTree := (.conflictDup 1 3 3 5)
theorem t22531_ok : checkTreeNode 11 72 8 [1,5,4,7,2,0,0,3,0,0] [] [] t22531 = true := by
  decide +kernel
def t22530 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t22530_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,3,0,0] [7] [] t22530 = true := by
  decide +kernel
def t8629 : CertTree := (.branch false t22564 [(1,t22565),(2,t22566),(5,t22567),(6,t22568),(8,t22569)])
theorem t8629_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,0,3,0,5] [] [] t8629 = true := by
  dsimp only [t8629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22564_ok,t22565_ok,t22566_ok,t22567_ok,t22568_ok,t22569_ok]
  decide +kernel
def t8628 : CertTree := (.branch false t22558 [(1,t22559),(2,t22560),(5,t22561),(6,t22562),(9,t22563)])
theorem t8628_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,0,3,5,0] [] [] t8628 = true := by
  dsimp only [t8628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22558_ok,t22559_ok,t22560_ok,t22561_ok,t22562_ok,t22563_ok]
  decide +kernel
def t8627 : CertTree := (.branch false t22553 [(1,t22554),(3,t22555),(5,t22556),(6,t22557)])
theorem t8627_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,3,6,5] [] [] t8627 = true := by
  dsimp only [t8627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22553_ok,t22554_ok,t22555_ok,t22556_ok,t22557_ok]
  decide +kernel
def t8626 : CertTree := (.branch false t22548 [(1,t22549),(3,t22550),(5,t22551),(8,t22552)])
theorem t8626_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,6,3,0,5] [] [] t8626 = true := by
  dsimp only [t8626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22548_ok,t22549_ok,t22550_ok,t22551_ok,t22552_ok]
  decide +kernel
def t8625 : CertTree := (.branch false t22543 [(1,t22544),(3,t22545),(6,t22546),(8,t22547)])
theorem t8625_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,0,3,0,5] [] [] t8625 = true := by
  dsimp only [t8625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22543_ok,t22544_ok,t22545_ok,t22546_ok,t22547_ok]
  decide +kernel
def t8624 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t8624_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,0,3,0,5] [] [] t8624 = true := by
  decide +kernel
def t8623 : CertTree := (.advance 0 2 t22542)
theorem t8623_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,0,3,0,5] [] [] t8623 = true := by
  dsimp only [t8623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22542_ok]
  decide +kernel
def t8622 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t8622_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,3,0,5] [6] [] t8622 = true := by
  decide +kernel
def t8621 : CertTree := (.branch false t22537 [(1,t22538),(3,t22539),(5,t22540),(6,t22541)])
theorem t8621_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,3,5,6] [] [] t8621 = true := by
  dsimp only [t8621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22537_ok,t22538_ok,t22539_ok,t22540_ok,t22541_ok]
  decide +kernel
def t8620 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8620_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,6,3,5,0] [] [] t8620 = true := by
  decide +kernel
def t8619 : CertTree := (.conflictDup 4 6 7 9)
theorem t8619_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,0,3,5,0] [] [] t8619 = true := by
  decide +kernel
def t8618 : CertTree := (.conflictDup 3 5 7 9)
theorem t8618_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,0,3,5,0] [] [] t8618 = true := by
  decide +kernel
def t8617 : CertTree := (.dual 10000 [(833,p 0x15294914a4154c931468c41852082902),(417,p 0x15294914a4133463142908),(417,p 0x15294914a40f3463142908),(4166,p 0x5294)] [])
theorem t8617_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,0,3,5,0] [] [] t8617 = true := by
  decide +kernel
def t8616 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t8616_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,3,5,0] [6] [] t8616 = true := by
  decide +kernel
def t8615 : CertTree := (.advance 4 6 t22536)
theorem t8615_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,3,0,6] [] [] t8615 = true := by
  dsimp only [t8615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22536_ok]
  decide +kernel
def t8614 : CertTree := (.dual 20 [(2,p 0x15294914a41524e612728d1883162882),(1,p 0x1529490e1882),(10,p 0x5294)] [])
theorem t8614_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,3,6,0] [] [] t8614 = true := by
  decide +kernel
def t8613 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t8613_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,6,3,0,0] [] [] t8613 = true := by
  decide +kernel
def t8612 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t8612_ok : checkTreeNode 11 72 7 [1,0,4,6,2,5,0,3,0,0] [] [] t8612 = true := by
  decide +kernel
def t8611 : CertTree := (.conflictDup 0 2 4 6)
theorem t8611_ok : checkTreeNode 11 72 7 [1,6,4,0,2,5,0,3,0,0] [] [] t8611 = true := by
  decide +kernel
def t8610 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t8610_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,3,0,0] [6] [] t8610 = true := by
  decide +kernel
def t8609 : CertTree := (.branch false t22530 [(3,t22531),(5,t22532),(6,t22533),(8,t22534),(9,t22535)])
theorem t8609_ok : checkTreeNode 11 72 7 [1,5,4,0,2,0,0,3,0,0] [] [] t8609 = true := by
  dsimp only [t8609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22530_ok,t22531_ok,t22532_ok,t22533_ok,t22534_ok,t22535_ok]
  decide +kernel
def t2569 : CertTree := (.advance 3 5 t8629)
theorem t2569_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,3,0,5] [] [] t2569 = true := by
  dsimp only [t2569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8629_ok]
  decide +kernel
def t2568 : CertTree := (.advance 3 5 t8628)
theorem t2568_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,3,5,0] [] [] t2568 = true := by
  dsimp only [t2568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8628_ok]
  decide +kernel
def t2567 : CertTree := (.dual 10002 [(870,p 0x2aa94940a49c99062883106962882),(144,p 0x2aa94940949c68c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2567_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,5,3,0,0] [] [] t2567 = true := by
  decide +kernel
def t2566 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t2566_ok : checkTreeNode 11 72 6 [1,0,0,4,2,5,0,3,0,0] [] [] t2566 = true := by
  decide +kernel
def t2565 : CertTree := (.dual 10002 [(870,p 0x2aa9494154c8314418818c3162882),(144,p 0x1554a4a099a318a18c4162882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2565_ok : checkTreeNode 11 72 6 [1,0,5,4,2,0,0,3,0,0] [] [] t2565 = true := by
  decide +kernel
def t2564 : CertTree := (.conflictDup 0 2 3 5)
theorem t2564_ok : checkTreeNode 11 72 6 [1,5,0,4,2,0,0,3,0,0] [] [] t2564 = true := by
  decide +kernel
def t2563 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873106962882),(2,p 0x55529282a88e62863105922082),(2,p 0x2aa94940f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t2563_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,3,0,0] [5] [] t2563 = true := by
  decide +kernel
def t2562 : CertTree := (.branch false t8622 [(1,t8623),(3,t8624),(5,t8625),(6,t8626),(8,t8627)])
theorem t2562_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,3,0,5] [] [] t2562 = true := by
  dsimp only [t2562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8622_ok,t8623_ok,t8624_ok,t8625_ok,t8626_ok,t8627_ok]
  decide +kernel
def t2561 : CertTree := (.branch false t8616 [(1,t8617),(3,t8618),(5,t8619),(6,t8620),(9,t8621)])
theorem t2561_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,3,5,0] [] [] t2561 = true := by
  dsimp only [t2561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8616_ok,t8617_ok,t8618_ok,t8619_ok,t8620_ok,t8621_ok]
  decide +kernel
def t2560 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t2560_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,5,3,0,0] [] [] t2560 = true := by
  decide +kernel
def t2559 : CertTree := (.branch false t8610 [(1,t8611),(3,t8612),(6,t8613),(8,t8614),(9,t8615)])
theorem t2559_ok : checkTreeNode 11 72 6 [1,0,4,0,2,5,0,3,0,0] [] [] t2559 = true := by
  dsimp only [t2559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8610_ok,t8611_ok,t8612_ok,t8613_ok,t8614_ok,t8615_ok]
  decide +kernel
def t2558 : CertTree := (.dual 10002 [(870,p 0x2aa9494154c8314418818c3162882),(144,p 0x1554a4a099a318a18c4162882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2558_ok : checkTreeNode 11 72 6 [1,0,4,5,2,0,0,3,0,0] [] [] t2558 = true := by
  decide +kernel
def t2557 : CertTree := (.advance 0 2 t8609)
theorem t2557_ok : checkTreeNode 11 72 6 [1,5,4,0,2,0,0,3,0,0] [] [] t2557 = true := by
  dsimp only [t2557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8609_ok]
  decide +kernel
def t2556 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t2556_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,3,0,0] [5] [] t2556 = true := by
  decide +kernel
def t541 : CertTree := (.branch false t2563 [(1,t2564),(2,t2565),(5,t2566),(6,t2567),(8,t2568),(9,t2569)])
theorem t541_ok : checkTreeNode 11 72 5 [1,0,0,4,2,0,0,3,0,0] [] [] t541 = true := by
  dsimp only [t541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2563_ok,t2564_ok,t2565_ok,t2566_ok,t2567_ok,t2568_ok,t2569_ok]
  decide +kernel
def t540 : CertTree := (.branch false t2556 [(1,t2557),(3,t2558),(5,t2559),(6,t2560),(8,t2561),(9,t2562)])
theorem t540_ok : checkTreeNode 11 72 5 [1,0,4,0,2,0,0,3,0,0] [] [] t540 = true := by
  dsimp only [t540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2556_ok,t2557_ok,t2558_ok,t2559_ok,t2560_ok,t2561_ok,t2562_ok]
  decide +kernel
end Pure11L72
