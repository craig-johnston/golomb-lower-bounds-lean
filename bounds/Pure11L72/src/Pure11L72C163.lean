import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229966 : CertTree := (.conflictDup 0 3 7 10)
theorem t229966_ok : checkTreeNode 11 72 18 [1,5,17,10,3,8,4,14,2,7] [] [] t229966 = true := by
  decide +kernel
def t229965 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229965_ok : checkTreeNode 11 72 18 [1,5,0,10,3,8,4,14,2,7] [17] [] t229965 = true := by
  decide +kernel
def t228894 : CertTree := (.branch false t229965 [(2,t229966)])
theorem t228894_ok : checkTreeNode 11 72 17 [1,5,0,10,3,8,4,14,2,7] [] [] t228894 = true := by
  dsimp only [t228894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229965_ok,t229966_ok]
  decide +kernel
def t228893 : CertTree := (.conflictDup 3 7 7 10)
theorem t228893_ok : checkTreeNode 11 72 17 [1,5,14,10,3,8,4,16,2,7] [] [] t228893 = true := by
  decide +kernel
def t228892 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t228892_ok : checkTreeNode 11 72 17 [1,5,14,10,3,8,4,0,2,7] [16] [] t228892 = true := by
  decide +kernel
def t226573 : CertTree := (.conflictDup 2 4 7 10)
theorem t226573_ok : checkTreeNode 11 72 16 [1,11,8,14,3,6,4,15,2,5] [] [] t226573 = true := by
  decide +kernel
def t226572 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226572_ok : checkTreeNode 11 72 16 [1,11,8,14,3,6,4,0,2,5] [15] [] t226572 = true := by
  decide +kernel
def t226571 : CertTree := (.advance 7 9 t228894)
theorem t226571_ok : checkTreeNode 11 72 16 [1,5,0,10,3,8,4,14,2,7] [] [] t226571 = true := by
  dsimp only [t226571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228894_ok]
  decide +kernel
def t226570 : CertTree := (.branch false t228892 [(7,t228893)])
theorem t226570_ok : checkTreeNode 11 72 16 [1,5,14,10,3,8,4,0,2,7] [] [] t226570 = true := by
  dsimp only [t226570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228892_ok,t228893_ok]
  decide +kernel
def t222036 : CertTree := (.conflictDup 2 4 6 8)
theorem t222036_ok : checkTreeNode 11 72 15 [1,0,8,10,3,9,14,4,2,5] [] [] t222036 = true := by
  decide +kernel
def t222035 : CertTree := (.conflictDup 1 3 3 6)
theorem t222035_ok : checkTreeNode 11 72 15 [1,14,8,10,3,9,0,4,2,5] [] [] t222035 = true := by
  decide +kernel
def t222034 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t222034_ok : checkTreeNode 11 72 15 [1,0,8,10,3,9,0,4,2,5] [14] [] t222034 = true := by
  decide +kernel
def t222033 : CertTree := (.conflictDup 2 5 6 9)
theorem t222033_ok : checkTreeNode 11 72 15 [1,0,8,9,3,10,14,4,2,5] [] [] t222033 = true := by
  decide +kernel
def t222032 : CertTree := (.conflictDup 1 3 3 6)
theorem t222032_ok : checkTreeNode 11 72 15 [1,14,8,9,3,10,0,4,2,5] [] [] t222032 = true := by
  decide +kernel
def t222031 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t222031_ok : checkTreeNode 11 72 15 [1,0,8,9,3,10,0,4,2,5] [14] [] t222031 = true := by
  decide +kernel
def t222030 : CertTree := (.conflictDup 0 3 6 9)
theorem t222030_ok : checkTreeNode 11 72 15 [1,11,8,0,3,6,4,14,2,5] [] [] t222030 = true := by
  decide +kernel
def t222029 : CertTree := (.branch false t226572 [(7,t226573)])
theorem t222029_ok : checkTreeNode 11 72 15 [1,11,8,14,3,6,4,0,2,5] [] [] t222029 = true := by
  dsimp only [t222029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226572_ok,t226573_ok]
  decide +kernel
def t222028 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t222028_ok : checkTreeNode 11 72 15 [1,11,8,0,3,6,4,0,2,5] [14] [] t222028 = true := by
  decide +kernel
def t222027 : CertTree := (.advance 4 7 t226571)
theorem t222027_ok : checkTreeNode 11 72 15 [1,5,0,10,3,8,4,14,2,7] [] [] t222027 = true := by
  dsimp only [t222027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226571_ok]
  decide +kernel
def t222026 : CertTree := (.advance 4 7 t226570)
theorem t222026_ok : checkTreeNode 11 72 15 [1,5,14,10,3,8,4,0,2,7] [] [] t222026 = true := by
  dsimp only [t222026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226570_ok]
  decide +kernel
def t222025 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222025_ok : checkTreeNode 11 72 15 [1,5,0,10,3,8,4,0,2,7] [14] [] t222025 = true := by
  decide +kernel
def t211408 : CertTree := (.branch false t222034 [(1,t222035),(6,t222036)])
theorem t211408_ok : checkTreeNode 11 72 14 [1,0,8,10,3,9,0,4,2,5] [] [] t211408 = true := by
  dsimp only [t211408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222034_ok,t222035_ok,t222036_ok]
  decide +kernel
def t211407 : CertTree := (.branch false t222031 [(1,t222032),(6,t222033)])
theorem t211407_ok : checkTreeNode 11 72 14 [1,0,8,9,3,10,0,4,2,5] [] [] t211407 = true := by
  dsimp only [t211407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222031_ok,t222032_ok,t222033_ok]
  decide +kernel
def t211406 : CertTree := (.branch false t222028 [(3,t222029),(7,t222030)])
theorem t211406_ok : checkTreeNode 11 72 14 [1,11,8,0,3,6,4,0,2,5] [] [] t211406 = true := by
  dsimp only [t211406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222028_ok,t222029_ok,t222030_ok]
  decide +kernel
def t211405 : CertTree := (.branch false t222025 [(2,t222026),(7,t222027)])
theorem t211405_ok : checkTreeNode 11 72 14 [1,5,0,10,3,8,4,0,2,7] [] [] t211405 = true := by
  dsimp only [t211405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222025_ok,t222026_ok,t222027_ok]
  decide +kernel
def t211404 : CertTree := (.conflictDup 4 6 6 9)
theorem t211404_ok : checkTreeNode 11 72 14 [1,5,0,8,3,13,4,10,2,7] [] [] t211404 = true := by
  decide +kernel
def t211403 : CertTree := (.conflictDup 0 3 7 10)
theorem t211403_ok : checkTreeNode 11 72 14 [1,5,13,8,3,0,4,10,2,7] [] [] t211403 = true := by
  decide +kernel
def t211402 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211402_ok : checkTreeNode 11 72 14 [1,5,0,8,3,0,4,10,2,7] [13] [] t211402 = true := by
  decide +kernel
def t190570 : CertTree := (.advance 3 5 t211408)
theorem t190570_ok : checkTreeNode 11 72 13 [1,0,8,10,3,9,0,4,2,5] [] [] t190570 = true := by
  dsimp only [t190570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211408_ok]
  decide +kernel
def t190569 : CertTree := (.advance 4 6 t211407)
theorem t190569_ok : checkTreeNode 11 72 13 [1,0,8,9,3,10,0,4,2,5] [] [] t190569 = true := by
  dsimp only [t190569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211407_ok]
  decide +kernel
def t190568 : CertTree := (.advance 4 7 t211406)
theorem t190568_ok : checkTreeNode 11 72 13 [1,11,8,0,3,6,4,0,2,5] [] [] t190568 = true := by
  dsimp only [t190568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211406_ok]
  decide +kernel
def t190567 : CertTree := (.conflictDup 0 3 7 10)
theorem t190567_ok : checkTreeNode 11 72 13 [1,10,8,6,3,0,4,12,2,5] [] [] t190567 = true := by
  decide +kernel
def t190566 : CertTree := (.conflictDup 0 3 4 7)
theorem t190566_ok : checkTreeNode 11 72 13 [1,10,8,6,3,12,4,0,2,5] [] [] t190566 = true := by
  decide +kernel
def t190565 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t190565_ok : checkTreeNode 11 72 13 [1,10,8,6,3,0,4,0,2,5] [12] [] t190565 = true := by
  decide +kernel
def t190564 : CertTree := (.conflictDup 2 4 7 9)
theorem t190564_ok : checkTreeNode 11 72 13 [1,9,6,8,3,0,4,12,2,5] [] [] t190564 = true := by
  decide +kernel
def t190563 : CertTree := (.conflictDup 0 3 5 7)
theorem t190563_ok : checkTreeNode 11 72 13 [1,9,6,8,3,12,4,0,2,5] [] [] t190563 = true := by
  decide +kernel
def t190562 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t190562_ok : checkTreeNode 11 72 13 [1,9,6,8,3,0,4,0,2,5] [12] [] t190562 = true := by
  decide +kernel
def t190561 : CertTree := (.advance 3 5 t211405)
theorem t190561_ok : checkTreeNode 11 72 13 [1,5,0,10,3,8,4,0,2,7] [] [] t190561 = true := by
  dsimp only [t190561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211405_ok]
  decide +kernel
def t190560 : CertTree := (.branch false t211402 [(2,t211403),(5,t211404)])
theorem t190560_ok : checkTreeNode 11 72 13 [1,5,0,8,3,0,4,10,2,7] [] [] t190560 = true := by
  dsimp only [t190560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211402_ok,t211403_ok,t211404_ok]
  decide +kernel
def t190559 : CertTree := (.conflictDup 3 6 7 10)
theorem t190559_ok : checkTreeNode 11 72 13 [1,5,0,8,3,10,4,12,2,7] [] [] t190559 = true := by
  decide +kernel
def t190558 : CertTree := (.conflictDup 1 3 4 7)
theorem t190558_ok : checkTreeNode 11 72 13 [1,5,12,8,3,10,4,0,2,7] [] [] t190558 = true := by
  decide +kernel
def t190557 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190557_ok : checkTreeNode 11 72 13 [1,5,0,8,3,10,4,0,2,7] [12] [] t190557 = true := by
  decide +kernel
def t190556 : CertTree := (.conflictDup 2 5 7 10)
theorem t190556_ok : checkTreeNode 11 72 13 [1,5,10,8,3,0,4,12,2,7] [] [] t190556 = true := by
  decide +kernel
def t190555 : CertTree := (.conflictDup 0 3 5 7)
theorem t190555_ok : checkTreeNode 11 72 13 [1,5,10,8,3,12,4,0,2,7] [] [] t190555 = true := by
  decide +kernel
def t190554 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t190554_ok : checkTreeNode 11 72 13 [1,5,10,8,3,0,4,0,2,7] [12] [] t190554 = true := by
  decide +kernel
def t160851 : CertTree := (.advance 4 6 t190570)
theorem t160851_ok : checkTreeNode 11 72 12 [1,0,8,10,3,9,0,4,2,5] [] [] t160851 = true := by
  dsimp only [t160851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190570_ok]
  decide +kernel
def t160850 : CertTree := (.advance 3 5 t190569)
theorem t160850_ok : checkTreeNode 11 72 12 [1,0,8,9,3,10,0,4,2,5] [] [] t160850 = true := by
  dsimp only [t160850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190569_ok]
  decide +kernel
def t160849 : CertTree := (.conflictDup 4 7 7 9)
theorem t160849_ok : checkTreeNode 11 72 12 [1,0,8,0,3,6,4,11,2,5] [] [] t160849 = true := by
  decide +kernel
def t160848 : CertTree := (.dual 9998 [(833,p 0x54a41c520c2905162882),(1667,p 0xa1082)] [])
theorem t160848_ok : checkTreeNode 11 72 12 [1,0,8,11,3,6,4,0,2,5] [] [] t160848 = true := by
  decide +kernel
def t160847 : CertTree := (.advance 0 2 t190568)
theorem t160847_ok : checkTreeNode 11 72 12 [1,11,8,0,3,6,4,0,2,5] [] [] t160847 = true := by
  dsimp only [t160847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190568_ok]
  decide +kernel
def t160846 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t160846_ok : checkTreeNode 11 72 12 [1,0,8,0,3,6,4,0,2,5] [11] [] t160846 = true := by
  decide +kernel
def t160845 : CertTree := (.branch false t190565 [(5,t190566),(7,t190567)])
theorem t160845_ok : checkTreeNode 11 72 12 [1,10,8,6,3,0,4,0,2,5] [] [] t160845 = true := by
  dsimp only [t160845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190565_ok,t190566_ok,t190567_ok]
  decide +kernel
def t160844 : CertTree := (.branch false t190562 [(5,t190563),(7,t190564)])
theorem t160844_ok : checkTreeNode 11 72 12 [1,9,6,8,3,0,4,0,2,5] [] [] t160844 = true := by
  dsimp only [t160844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190562_ok,t190563_ok,t190564_ok]
  decide +kernel
def t160843 : CertTree := (.conflictDup 3 5 7 9)
theorem t160843_ok : checkTreeNode 11 72 12 [1,8,6,10,3,0,4,11,2,5] [] [] t160843 = true := by
  decide +kernel
def t160842 : CertTree := (.conflictDup 0 3 5 7)
theorem t160842_ok : checkTreeNode 11 72 12 [1,8,6,10,3,11,4,0,2,5] [] [] t160842 = true := by
  decide +kernel
def t160841 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t160841_ok : checkTreeNode 11 72 12 [1,8,6,10,3,0,4,0,2,5] [11] [] t160841 = true := by
  decide +kernel
def t160840 : CertTree := (.advance 5 7 t190561)
theorem t160840_ok : checkTreeNode 11 72 12 [1,5,0,10,3,8,4,0,2,7] [] [] t160840 = true := by
  dsimp only [t160840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190561_ok]
  decide +kernel
def t160839 : CertTree := (.advance 7 9 t190560)
theorem t160839_ok : checkTreeNode 11 72 12 [1,5,0,8,3,0,4,10,2,7] [] [] t160839 = true := by
  dsimp only [t160839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190560_ok]
  decide +kernel
def t160838 : CertTree := (.branch false t190557 [(2,t190558),(7,t190559)])
theorem t160838_ok : checkTreeNode 11 72 12 [1,5,0,8,3,10,4,0,2,7] [] [] t160838 = true := by
  dsimp only [t160838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190557_ok,t190558_ok,t190559_ok]
  decide +kernel
def t160837 : CertTree := (.branch false t190554 [(5,t190555),(7,t190556)])
theorem t160837_ok : checkTreeNode 11 72 12 [1,5,10,8,3,0,4,0,2,7] [] [] t160837 = true := by
  dsimp only [t160837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190554_ok,t190555_ok,t190556_ok]
  decide +kernel
def t124525 : CertTree := (.dual 2 [(1,p 0x14840a1082)] [])
theorem t124525_ok : checkTreeNode 11 72 11 [1,0,8,0,3,9,10,4,2,5] [] [] t124525 = true := by
  decide +kernel
def t124524 : CertTree := (.advance 7 10 t160851)
theorem t124524_ok : checkTreeNode 11 72 11 [1,0,8,10,3,9,0,4,2,5] [] [] t124524 = true := by
  dsimp only [t124524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160851_ok]
  decide +kernel
def t124523 : CertTree := (.conflictDup 0 2 7 10)
theorem t124523_ok : checkTreeNode 11 72 11 [1,10,8,0,3,9,0,4,2,5] [] [] t124523 = true := by
  decide +kernel
def t124522 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124522_ok : checkTreeNode 11 72 11 [1,0,8,0,3,9,0,4,2,5] [10] [] t124522 = true := by
  decide +kernel
def t124521 : CertTree := (.dual 2 [(1,p 0xd18c50a1082)] [])
theorem t124521_ok : checkTreeNode 11 72 11 [1,0,8,9,3,0,10,4,2,5] [] [] t124521 = true := by
  decide +kernel
def t124520 : CertTree := (.advance 7 10 t160850)
theorem t124520_ok : checkTreeNode 11 72 11 [1,0,8,9,3,10,0,4,2,5] [] [] t124520 = true := by
  dsimp only [t124520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160850_ok]
  decide +kernel
def t124519 : CertTree := (.conflictDup 0 2 7 10)
theorem t124519_ok : checkTreeNode 11 72 11 [1,10,8,9,3,0,0,4,2,5] [] [] t124519 = true := by
  decide +kernel
def t124518 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t124518_ok : checkTreeNode 11 72 11 [1,0,8,9,3,0,0,4,2,5] [10] [] t124518 = true := by
  decide +kernel
def t124517 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t124517_ok : checkTreeNode 11 72 11 [1,0,5,0,3,8,10,4,2,7] [] [] t124517 = true := by
  decide +kernel
def t124516 : CertTree := (.conflictDup 3 5 7 10)
theorem t124516_ok : checkTreeNode 11 72 11 [1,0,5,10,3,8,0,4,2,7] [] [] t124516 = true := by
  decide +kernel
def t124515 : CertTree := (.conflictDup 0 2 4 6)
theorem t124515_ok : checkTreeNode 11 72 11 [1,10,5,0,3,8,0,4,2,7] [] [] t124515 = true := by
  decide +kernel
def t124514 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124514_ok : checkTreeNode 11 72 11 [1,0,5,0,3,8,0,4,2,7] [10] [] t124514 = true := by
  decide +kernel
def t124513 : CertTree := (.branch false t160846 [(1,t160847),(3,t160848),(7,t160849)])
theorem t124513_ok : checkTreeNode 11 72 11 [1,0,8,0,3,6,4,0,2,5] [] [] t124513 = true := by
  dsimp only [t124513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160846_ok,t160847_ok,t160848_ok,t160849_ok]
  decide +kernel
def t124512 : CertTree := (.conflictDup 3 6 7 10)
theorem t124512_ok : checkTreeNode 11 72 11 [1,0,0,6,3,8,4,10,2,5] [] [] t124512 = true := by
  decide +kernel
def t124511 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a2104162882),(1923,p 0xa1082)] [])
theorem t124511_ok : checkTreeNode 11 72 11 [1,0,10,6,3,8,4,0,2,5] [] [] t124511 = true := by
  decide +kernel
def t124510 : CertTree := (.conflictDup 0 2 4 6)
theorem t124510_ok : checkTreeNode 11 72 11 [1,10,0,6,3,8,4,0,2,5] [] [] t124510 = true := by
  decide +kernel
def t124509 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t124509_ok : checkTreeNode 11 72 11 [1,0,0,6,3,8,4,0,2,5] [10] [] t124509 = true := by
  decide +kernel
def t124508 : CertTree := (.conflictDup 2 5 7 10)
theorem t124508_ok : checkTreeNode 11 72 11 [1,0,8,6,3,0,4,10,2,5] [] [] t124508 = true := by
  decide +kernel
def t124507 : CertTree := (.conflictDup 2 4 5 7)
theorem t124507_ok : checkTreeNode 11 72 11 [1,0,8,6,3,10,4,0,2,5] [] [] t124507 = true := by
  decide +kernel
def t124506 : CertTree := (.advance 0 2 t160845)
theorem t124506_ok : checkTreeNode 11 72 11 [1,10,8,6,3,0,4,0,2,5] [] [] t124506 = true := by
  dsimp only [t124506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160845_ok]
  decide +kernel
def t124505 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124505_ok : checkTreeNode 11 72 11 [1,0,8,6,3,0,4,0,2,5] [10] [] t124505 = true := by
  decide +kernel
def t124504 : CertTree := (.advance 3 5 t160844)
theorem t124504_ok : checkTreeNode 11 72 11 [1,9,6,8,3,0,4,0,2,5] [] [] t124504 = true := by
  dsimp only [t124504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160844_ok]
  decide +kernel
def t124503 : CertTree := (.conflictDup 1 3 6 8)
theorem t124503_ok : checkTreeNode 11 72 11 [1,8,6,0,3,0,4,10,2,5] [] [] t124503 = true := by
  decide +kernel
def t124502 : CertTree := (.conflictDup 1 3 5 7)
theorem t124502_ok : checkTreeNode 11 72 11 [1,8,6,0,3,10,4,0,2,5] [] [] t124502 = true := by
  decide +kernel
def t124501 : CertTree := (.branch false t160841 [(5,t160842),(7,t160843)])
theorem t124501_ok : checkTreeNode 11 72 11 [1,8,6,10,3,0,4,0,2,5] [] [] t124501 = true := by
  dsimp only [t124501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160841_ok,t160842_ok,t160843_ok]
  decide +kernel
def t124500 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t124500_ok : checkTreeNode 11 72 11 [1,8,6,0,3,0,4,0,2,5] [10] [] t124500 = true := by
  decide +kernel
def t124499 : CertTree := (.conflictDup 5 7 7 9)
theorem t124499_ok : checkTreeNode 11 72 11 [1,5,0,0,3,8,4,10,2,7] [] [] t124499 = true := by
  decide +kernel
def t124498 : CertTree := (.advance 4 6 t160840)
theorem t124498_ok : checkTreeNode 11 72 11 [1,5,0,10,3,8,4,0,2,7] [] [] t124498 = true := by
  dsimp only [t124498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160840_ok]
  decide +kernel
def t124497 : CertTree := (.conflictDup 1 3 4 7)
theorem t124497_ok : checkTreeNode 11 72 11 [1,5,10,0,3,8,4,0,2,7] [] [] t124497 = true := by
  decide +kernel
def t124496 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t124496_ok : checkTreeNode 11 72 11 [1,5,0,0,3,8,4,0,2,7] [10] [] t124496 = true := by
  decide +kernel
def t124495 : CertTree := (.advance 3 5 t160839)
theorem t124495_ok : checkTreeNode 11 72 11 [1,5,0,8,3,0,4,10,2,7] [] [] t124495 = true := by
  dsimp only [t124495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160839_ok]
  decide +kernel
def t124494 : CertTree := (.advance 3 5 t160838)
theorem t124494_ok : checkTreeNode 11 72 11 [1,5,0,8,3,10,4,0,2,7] [] [] t124494 = true := by
  dsimp only [t124494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160838_ok]
  decide +kernel
def t124493 : CertTree := (.advance 3 5 t160837)
theorem t124493_ok : checkTreeNode 11 72 11 [1,5,10,8,3,0,4,0,2,7] [] [] t124493 = true := by
  dsimp only [t124493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160837_ok]
  decide +kernel
def t124492 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t124492_ok : checkTreeNode 11 72 11 [1,5,0,8,3,0,4,0,2,7] [10] [] t124492 = true := by
  decide +kernel
def t124491 : CertTree := (.conflictDup 0 3 6 8)
theorem t124491_ok : checkTreeNode 11 72 11 [1,5,8,0,3,0,4,10,2,7] [] [] t124491 = true := by
  decide +kernel
def t124490 : CertTree := (.conflictDup 0 3 5 7)
theorem t124490_ok : checkTreeNode 11 72 11 [1,5,8,0,3,10,4,0,2,7] [] [] t124490 = true := by
  decide +kernel
def t124489 : CertTree := (.conflictDup 1 3 3 5)
theorem t124489_ok : checkTreeNode 11 72 11 [1,5,8,10,3,0,4,0,2,7] [] [] t124489 = true := by
  decide +kernel
def t124488 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t124488_ok : checkTreeNode 11 72 11 [1,5,8,0,3,0,4,0,2,7] [10] [] t124488 = true := by
  decide +kernel
def t85645 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0x68c628b14830e1882)] [])
theorem t85645_ok : checkTreeNode 11 72 10 [1,0,8,0,3,0,9,4,2,5] [] [] t85645 = true := by
  decide +kernel
def t85644 : CertTree := (.branch false t124522 [(1,t124523),(3,t124524),(6,t124525)])
theorem t85644_ok : checkTreeNode 11 72 10 [1,0,8,0,3,9,0,4,2,5] [] [] t85644 = true := by
  dsimp only [t85644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124522_ok,t124523_ok,t124524_ok,t124525_ok]
  decide +kernel
def t85643 : CertTree := (.branch false t124518 [(1,t124519),(5,t124520),(6,t124521)])
theorem t85643_ok : checkTreeNode 11 72 10 [1,0,8,9,3,0,0,4,2,5] [] [] t85643 = true := by
  dsimp only [t85643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124518_ok,t124519_ok,t124520_ok,t124521_ok]
  decide +kernel
def t85642 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t85642_ok : checkTreeNode 11 72 10 [1,9,8,0,3,0,0,4,2,5] [] [] t85642 = true := by
  decide +kernel
def t85641 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t85641_ok : checkTreeNode 11 72 10 [1,0,8,0,3,0,0,4,2,5] [9] [] t85641 = true := by
  decide +kernel
def t85640 : CertTree := (.branch false t124514 [(1,t124515),(3,t124516),(6,t124517)])
theorem t85640_ok : checkTreeNode 11 72 10 [1,0,5,0,3,8,0,4,2,7] [] [] t85640 = true := by
  dsimp only [t85640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124514_ok,t124515_ok,t124516_ok,t124517_ok]
  decide +kernel
def t85639 : CertTree := (.advance 5 7 t124513)
theorem t85639_ok : checkTreeNode 11 72 10 [1,0,8,0,3,6,4,0,2,5] [] [] t85639 = true := by
  dsimp only [t85639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124513_ok]
  decide +kernel
def t85638 : CertTree := (.branch false t124509 [(1,t124510),(2,t124511),(7,t124512)])
theorem t85638_ok : checkTreeNode 11 72 10 [1,0,0,6,3,8,4,0,2,5] [] [] t85638 = true := by
  dsimp only [t85638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124509_ok,t124510_ok,t124511_ok,t124512_ok]
  decide +kernel
def t85637 : CertTree := (.branch false t124505 [(1,t124506),(5,t124507),(7,t124508)])
theorem t85637_ok : checkTreeNode 11 72 10 [1,0,8,6,3,0,4,0,2,5] [] [] t85637 = true := by
  dsimp only [t85637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124505_ok,t124506_ok,t124507_ok,t124508_ok]
  decide +kernel
def t85636 : CertTree := (.conflictDup 4 6 7 9)
theorem t85636_ok : checkTreeNode 11 72 10 [1,0,6,0,3,8,4,9,2,5] [] [] t85636 = true := by
  decide +kernel
def t85635 : CertTree := (.conflictDup 3 5 5 7)
theorem t85635_ok : checkTreeNode 11 72 10 [1,0,6,9,3,8,4,0,2,5] [] [] t85635 = true := by
  decide +kernel
def t85634 : CertTree := (.conflictDup 1 3 4 7)
theorem t85634_ok : checkTreeNode 11 72 10 [1,9,6,0,3,8,4,0,2,5] [] [] t85634 = true := by
  decide +kernel
def t85633 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85633_ok : checkTreeNode 11 72 10 [1,0,6,0,3,8,4,0,2,5] [9] [] t85633 = true := by
  decide +kernel
def t85632 : CertTree := (.conflictDup 3 5 7 9)
theorem t85632_ok : checkTreeNode 11 72 10 [1,0,6,8,3,0,4,9,2,5] [] [] t85632 = true := by
  decide +kernel
def t85631 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t85631_ok : checkTreeNode 11 72 10 [1,0,6,8,3,9,4,0,2,5] [] [] t85631 = true := by
  decide +kernel
def t85630 : CertTree := (.advance 0 2 t124504)
theorem t85630_ok : checkTreeNode 11 72 10 [1,9,6,8,3,0,4,0,2,5] [] [] t85630 = true := by
  dsimp only [t85630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124504_ok]
  decide +kernel
def t85629 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85629_ok : checkTreeNode 11 72 10 [1,0,6,8,3,0,4,0,2,5] [9] [] t85629 = true := by
  decide +kernel
def t85628 : CertTree := (.branch false t124500 [(3,t124501),(5,t124502),(7,t124503)])
theorem t85628_ok : checkTreeNode 11 72 10 [1,8,6,0,3,0,4,0,2,5] [] [] t85628 = true := by
  dsimp only [t85628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124500_ok,t124501_ok,t124502_ok,t124503_ok]
  decide +kernel
def t85627 : CertTree := (.conflictDup 5 7 7 9)
theorem t85627_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,4,9,2,6] [] [] t85627 = true := by
  decide +kernel
def t85626 : CertTree := (.conflictDup 2 4 4 7)
theorem t85626_ok : checkTreeNode 11 72 10 [1,0,5,9,3,7,4,0,2,6] [] [] t85626 = true := by
  decide +kernel
def t85625 : CertTree := (.conflictDup 1 3 4 7)
theorem t85625_ok : checkTreeNode 11 72 10 [1,9,5,0,3,7,4,0,2,6] [] [] t85625 = true := by
  decide +kernel
def t85624 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85624_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,4,0,2,6] [9] [] t85624 = true := by
  decide +kernel
def t85623 : CertTree := (.conflictDup 2 5 6 9)
theorem t85623_ok : checkTreeNode 11 72 10 [1,0,5,7,3,0,4,9,2,6] [] [] t85623 = true := by
  decide +kernel
def t85622 : CertTree := (.conflictDup 2 4 4 6)
theorem t85622_ok : checkTreeNode 11 72 10 [1,0,5,7,3,9,4,0,2,6] [] [] t85622 = true := by
  decide +kernel
def t85621 : CertTree := (.conflictDup 0 2 3 5)
theorem t85621_ok : checkTreeNode 11 72 10 [1,9,5,7,3,0,4,0,2,6] [] [] t85621 = true := by
  decide +kernel
def t85620 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85620_ok : checkTreeNode 11 72 10 [1,0,5,7,3,0,4,0,2,6] [9] [] t85620 = true := by
  decide +kernel
def t85619 : CertTree := (.conflictDup 1 3 7 9)
theorem t85619_ok : checkTreeNode 11 72 10 [1,6,5,0,3,0,4,9,2,8] [] [] t85619 = true := by
  decide +kernel
def t85618 : CertTree := (.conflictDup 0 3 4 6)
theorem t85618_ok : checkTreeNode 11 72 10 [1,6,5,0,3,9,4,0,2,8] [] [] t85618 = true := by
  decide +kernel
def t85617 : CertTree := (.conflictDup 0 3 3 5)
theorem t85617_ok : checkTreeNode 11 72 10 [1,6,5,9,3,0,4,0,2,8] [] [] t85617 = true := by
  decide +kernel
def t85616 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t85616_ok : checkTreeNode 11 72 10 [1,6,5,0,3,0,4,0,2,8] [9] [] t85616 = true := by
  decide +kernel
def t85615 : CertTree := (.branch false t124496 [(2,t124497),(3,t124498),(7,t124499)])
theorem t85615_ok : checkTreeNode 11 72 10 [1,5,0,0,3,8,4,0,2,7] [] [] t85615 = true := by
  dsimp only [t85615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124496_ok,t124497_ok,t124498_ok,t124499_ok]
  decide +kernel
def t85614 : CertTree := (.branch false t124492 [(2,t124493),(5,t124494),(7,t124495)])
theorem t85614_ok : checkTreeNode 11 72 10 [1,5,0,8,3,0,4,0,2,7] [] [] t85614 = true := by
  dsimp only [t85614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124492_ok,t124493_ok,t124494_ok,t124495_ok]
  decide +kernel
def t85613 : CertTree := (.branch false t124488 [(3,t124489),(5,t124490),(7,t124491)])
theorem t85613_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,4,0,2,7] [] [] t85613 = true := by
  dsimp only [t85613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124488_ok,t124489_ok,t124490_ok,t124491_ok]
  decide +kernel
def t85612 : CertTree := (.conflictDup 0 3 6 8)
theorem t85612_ok : checkTreeNode 11 72 10 [1,5,7,0,3,0,4,9,2,8] [] [] t85612 = true := by
  decide +kernel
def t85611 : CertTree := (.conflictDup 0 3 5 7)
theorem t85611_ok : checkTreeNode 11 72 10 [1,5,7,0,3,9,4,0,2,8] [] [] t85611 = true := by
  decide +kernel
def t85610 : CertTree := (.conflictDup 1 3 3 5)
theorem t85610_ok : checkTreeNode 11 72 10 [1,5,7,9,3,0,4,0,2,8] [] [] t85610 = true := by
  decide +kernel
def t85609 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t85609_ok : checkTreeNode 11 72 10 [1,5,7,0,3,0,4,0,2,8] [9] [] t85609 = true := by
  decide +kernel
def t51344 : CertTree := (.dual 10000 [(294,p 0x1320c51a58e1882),(1177,p 0xf18c51648e1882),(882,p 0xd18c51648a1082),(1176,p 0xd18c51638a1082)] [])
theorem t51344_ok : checkTreeNode 11 72 9 [1,0,0,0,3,0,8,4,2,5] [] [] t51344 = true := by
  decide +kernel
def t51343 : CertTree := (.conflictDup 4 6 7 10)
theorem t51343_ok : checkTreeNode 11 72 9 [1,0,0,0,3,8,0,4,2,5] [] [] t51343 = true := by
  decide +kernel
def t51342 : CertTree := (.conflictDup 3 5 7 10)
theorem t51342_ok : checkTreeNode 11 72 9 [1,0,0,8,3,0,0,4,2,5] [] [] t51342 = true := by
  decide +kernel
def t51341 : CertTree := (.branch false t85641 [(1,t85642),(3,t85643),(5,t85644),(6,t85645)])
theorem t51341_ok : checkTreeNode 11 72 9 [1,0,8,0,3,0,0,4,2,5] [] [] t51341 = true := by
  dsimp only [t51341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85641_ok,t85642_ok,t85643_ok,t85644_ok,t85645_ok]
  decide +kernel
def t51340 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t51340_ok : checkTreeNode 11 72 9 [1,8,0,0,3,0,0,4,2,5] [] [] t51340 = true := by
  decide +kernel
def t51339 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t51339_ok : checkTreeNode 11 72 9 [1,0,0,0,3,0,0,4,2,5] [8] [] t51339 = true := by
  decide +kernel
def t51338 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t51338_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,8,4,2,7] [] [] t51338 = true := by
  decide +kernel
def t51337 : CertTree := (.advance 8 10 t85640)
theorem t51337_ok : checkTreeNode 11 72 9 [1,0,5,0,3,8,0,4,2,7] [] [] t51337 = true := by
  dsimp only [t51337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85640_ok]
  decide +kernel
def t51336 : CertTree := (.conflictDup 2 4 7 10)
theorem t51336_ok : checkTreeNode 11 72 9 [1,0,5,8,3,0,0,4,2,7] [] [] t51336 = true := by
  decide +kernel
def t51335 : CertTree := (.conflictDup 0 2 8 10)
theorem t51335_ok : checkTreeNode 11 72 9 [1,8,5,0,3,0,0,4,2,7] [] [] t51335 = true := by
  decide +kernel
def t51334 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t51334_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,0,4,2,7] [8] [] t51334 = true := by
  decide +kernel
def t51333 : CertTree := (.conflictDup 4 6 8 10)
theorem t51333_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,0,4,2,8] [] [] t51333 = true := by
  decide +kernel
def t51332 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t51332_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,8,4,2,0] [] [] t51332 = true := by
  decide +kernel
def t51331 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t51331_ok : checkTreeNode 11 72 9 [1,0,5,8,3,7,0,4,2,0] [] [] t51331 = true := by
  decide +kernel
def t51330 : CertTree := (.dual 10003 [(465,p 0xa94a48a520a92730939468a41852082902),(233,p 0xa94a48a520992730739468a41852082902),(3721,p 0xa94a48739c2108)] [])
theorem t51330_ok : checkTreeNode 11 72 9 [1,8,5,0,3,7,0,4,2,0] [] [] t51330 = true := by
  decide +kernel
def t51329 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51329_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,0,4,2,0] [8] [] t51329 = true := by
  decide +kernel
def t51328 : CertTree := (.conflictDup 5 7 7 9)
theorem t51328_ok : checkTreeNode 11 72 9 [1,0,0,0,3,6,4,8,2,5] [] [] t51328 = true := by
  decide +kernel
def t51327 : CertTree := (.dual 9998 [(833,p 0x2a520e29061282884107922082),(2500,p 0x38a1082)] [])
theorem t51327_ok : checkTreeNode 11 72 9 [1,0,0,8,3,6,4,0,2,5] [] [] t51327 = true := by
  decide +kernel
def t51326 : CertTree := (.advance 4 6 t85639)
theorem t51326_ok : checkTreeNode 11 72 9 [1,0,8,0,3,6,4,0,2,5] [] [] t51326 = true := by
  dsimp only [t51326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85639_ok]
  decide +kernel
def t51325 : CertTree := (.conflictDup 0 2 4 6)
theorem t51325_ok : checkTreeNode 11 72 9 [1,8,0,0,3,6,4,0,2,5] [] [] t51325 = true := by
  decide +kernel
def t51324 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t51324_ok : checkTreeNode 11 72 9 [1,0,0,0,3,6,4,0,2,5] [8] [] t51324 = true := by
  decide +kernel
def t51323 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t51323_ok : checkTreeNode 11 72 9 [1,0,0,6,3,0,4,8,2,5] [] [] t51323 = true := by
  decide +kernel
def t51322 : CertTree := (.advance 3 5 t85638)
theorem t51322_ok : checkTreeNode 11 72 9 [1,0,0,6,3,8,4,0,2,5] [] [] t51322 = true := by
  dsimp only [t51322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85638_ok]
  decide +kernel
def t51321 : CertTree := (.advance 3 5 t85637)
theorem t51321_ok : checkTreeNode 11 72 9 [1,0,8,6,3,0,4,0,2,5] [] [] t51321 = true := by
  dsimp only [t51321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85637_ok]
  decide +kernel
def t51320 : CertTree := (.conflictDup 0 2 3 5)
theorem t51320_ok : checkTreeNode 11 72 9 [1,8,0,6,3,0,4,0,2,5] [] [] t51320 = true := by
  decide +kernel
def t51319 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t51319_ok : checkTreeNode 11 72 9 [1,0,0,6,3,0,4,0,2,5] [8] [] t51319 = true := by
  decide +kernel
def t51318 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t51318_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,4,8,2,5] [] [] t51318 = true := by
  decide +kernel
def t51317 : CertTree := (.branch false t85633 [(1,t85634),(3,t85635),(7,t85636)])
theorem t51317_ok : checkTreeNode 11 72 9 [1,0,6,0,3,8,4,0,2,5] [] [] t51317 = true := by
  dsimp only [t51317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85633_ok,t85634_ok,t85635_ok,t85636_ok]
  decide +kernel
def t51316 : CertTree := (.branch false t85629 [(1,t85630),(5,t85631),(7,t85632)])
theorem t51316_ok : checkTreeNode 11 72 9 [1,0,6,8,3,0,4,0,2,5] [] [] t51316 = true := by
  dsimp only [t51316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85629_ok,t85630_ok,t85631_ok,t85632_ok]
  decide +kernel
def t51315 : CertTree := (.advance 0 2 t85628)
theorem t51315_ok : checkTreeNode 11 72 9 [1,8,6,0,3,0,4,0,2,5] [] [] t51315 = true := by
  dsimp only [t51315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85628_ok]
  decide +kernel
def t51314 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51314_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,4,0,2,5] [8] [] t51314 = true := by
  decide +kernel
def t51313 : CertTree := (.branch false t85624 [(1,t85625),(3,t85626),(7,t85627)])
theorem t51313_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,4,0,2,6] [] [] t51313 = true := by
  dsimp only [t51313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85624_ok,t85625_ok,t85626_ok,t85627_ok]
  decide +kernel
def t51312 : CertTree := (.branch false t85620 [(1,t85621),(5,t85622),(7,t85623)])
theorem t51312_ok : checkTreeNode 11 72 9 [1,0,5,7,3,0,4,0,2,6] [] [] t51312 = true := by
  dsimp only [t51312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85620_ok,t85621_ok,t85622_ok,t85623_ok]
  decide +kernel
def t51311 : CertTree := (.branch false t85616 [(3,t85617),(5,t85618),(7,t85619)])
theorem t51311_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,4,0,2,8] [] [] t51311 = true := by
  dsimp only [t51311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85616_ok,t85617_ok,t85618_ok,t85619_ok]
  decide +kernel
def t51310 : CertTree := (.conflictDup 0 3 6 8)
theorem t51310_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,4,8,2,0] [] [] t51310 = true := by
  decide +kernel
def t51309 : CertTree := (.conflictDup 0 3 5 7)
theorem t51309_ok : checkTreeNode 11 72 9 [1,6,5,0,3,8,4,0,2,0] [] [] t51309 = true := by
  decide +kernel
def t51308 : CertTree := (.conflictDup 1 3 3 5)
theorem t51308_ok : checkTreeNode 11 72 9 [1,6,5,8,3,0,4,0,2,0] [] [] t51308 = true := by
  decide +kernel
def t51307 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51307_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,4,0,2,0] [8] [] t51307 = true := by
  decide +kernel
def t51306 : CertTree := (.dual 8 [(2,p 0x78c628b1c318818c2),(1,p 0xd18c51618c6),(1,p 0x1618c6)] [])
theorem t51306_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,4,8,2,7] [] [] t51306 = true := by
  decide +kernel
def t51305 : CertTree := (.advance 8 10 t85615)
theorem t51305_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,4,0,2,7] [] [] t51305 = true := by
  dsimp only [t51305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85615_ok]
  decide +kernel
def t51304 : CertTree := (.advance 8 10 t85614)
theorem t51304_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,4,0,2,7] [] [] t51304 = true := by
  dsimp only [t51304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85614_ok]
  decide +kernel
def t51303 : CertTree := (.advance 8 10 t85613)
theorem t51303_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,4,0,2,7] [] [] t51303 = true := by
  dsimp only [t51303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85613_ok]
  decide +kernel
def t51302 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51302_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,4,0,2,7] [8] [] t51302 = true := by
  decide +kernel
def t51301 : CertTree := (.conflictDup 4 6 8 10)
theorem t51301_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,4,0,2,8] [] [] t51301 = true := by
  decide +kernel
def t51300 : CertTree := (.conflictDup 4 6 7 9)
theorem t51300_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,4,8,2,0] [] [] t51300 = true := by
  decide +kernel
def t51299 : CertTree := (.conflictDup 3 5 5 7)
theorem t51299_ok : checkTreeNode 11 72 9 [1,5,0,8,3,7,4,0,2,0] [] [] t51299 = true := by
  decide +kernel
def t51298 : CertTree := (.conflictDup 0 3 4 7)
theorem t51298_ok : checkTreeNode 11 72 9 [1,5,8,0,3,7,4,0,2,0] [] [] t51298 = true := by
  decide +kernel
def t51297 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51297_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,4,0,2,0] [8] [] t51297 = true := by
  decide +kernel
def t51296 : CertTree := (.conflictDup 3 5 8 10)
theorem t51296_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,4,0,2,8] [] [] t51296 = true := by
  decide +kernel
def t51295 : CertTree := (.conflictDup 3 5 7 9)
theorem t51295_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,4,8,2,0] [] [] t51295 = true := by
  decide +kernel
def t51294 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51294_ok : checkTreeNode 11 72 9 [1,5,0,7,3,8,4,0,2,0] [] [] t51294 = true := by
  decide +kernel
def t51293 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t51293_ok : checkTreeNode 11 72 9 [1,5,8,7,3,0,4,0,2,0] [] [] t51293 = true := by
  decide +kernel
def t51292 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51292_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,4,0,2,0] [8] [] t51292 = true := by
  decide +kernel
def t51291 : CertTree := (.branch false t85609 [(3,t85610),(5,t85611),(7,t85612)])
theorem t51291_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,4,0,2,8] [] [] t51291 = true := by
  dsimp only [t51291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85609_ok,t85610_ok,t85611_ok,t85612_ok]
  decide +kernel
def t51290 : CertTree := (.conflictDup 1 3 6 8)
theorem t51290_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,4,8,2,0] [] [] t51290 = true := by
  decide +kernel
def t51289 : CertTree := (.conflictDup 1 3 5 7)
theorem t51289_ok : checkTreeNode 11 72 9 [1,5,7,0,3,8,4,0,2,0] [] [] t51289 = true := by
  decide +kernel
def t51288 : CertTree := (.dual 10001 [(667,p 0x1529492a520e4483143188),(666,p 0xa94a49525071e398a),(1334,p 0x2a529221081a318a),(666,p 0x5294)] [])
theorem t51288_ok : checkTreeNode 11 72 9 [1,5,7,8,3,0,4,0,2,0] [] [] t51288 = true := by
  decide +kernel
def t51287 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51287_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,4,0,2,0] [8] [] t51287 = true := by
  decide +kernel
def t26327 : CertTree := (.branch false t51339 [(1,t51340),(2,t51341),(3,t51342),(5,t51343),(6,t51344)])
theorem t26327_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,0,4,2,5] [] [] t26327 = true := by
  dsimp only [t26327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51339_ok,t51340_ok,t51341_ok,t51342_ok,t51343_ok,t51344_ok]
  decide +kernel
def t26326 : CertTree := (.dual 10 [(1,p 0x2a49cc24e51a68e1882),(1,p 0x1638a1082),(2,p 0x1238a1082),(1,p 0x18c6)] [])
theorem t26326_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,0,4,2,7] [] [] t26326 = true := by
  decide +kernel
def t26325 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26325_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,7,4,2,0] [] [] t26325 = true := by
  decide +kernel
def t26324 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26324_ok : checkTreeNode 11 72 8 [1,0,0,7,3,5,0,4,2,0] [] [] t26324 = true := by
  decide +kernel
def t26323 : CertTree := (.dual 10 [(1,p 0x15294914a41524e612728d1883162882),(1,p 0x1529490a1082),(4,p 0x5294)] [])
theorem t26323_ok : checkTreeNode 11 72 8 [1,0,7,0,3,5,0,4,2,0] [] [] t26323 = true := by
  decide +kernel
def t26322 : CertTree := (.conflictDup 0 2 4 6)
theorem t26322_ok : checkTreeNode 11 72 8 [1,7,0,0,3,5,0,4,2,0] [] [] t26322 = true := by
  decide +kernel
def t26321 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t26321_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,0,4,2,0] [7] [] t26321 = true := by
  decide +kernel
def t26320 : CertTree := (.branch false t51334 [(1,t51335),(3,t51336),(5,t51337),(6,t51338)])
theorem t26320_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,4,2,7] [] [] t26320 = true := by
  dsimp only [t26320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51334_ok,t51335_ok,t51336_ok,t51337_ok,t51338_ok]
  decide +kernel
def t26319 : CertTree := (.dual 20 [(2,p 0x15294914a40a51c990628b14830e1882),(3,p 0x15294914a40a51c68c628b14830e1882)] [])
theorem t26319_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,7,4,2,0] [] [] t26319 = true := by
  decide +kernel
def t26318 : CertTree := (.branch false t51329 [(1,t51330),(3,t51331),(6,t51332),(9,t51333)])
theorem t26318_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,0,4,2,0] [] [] t26318 = true := by
  dsimp only [t26318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51329_ok,t51330_ok,t51331_ok,t51332_ok,t51333_ok]
  decide +kernel
def t26317 : CertTree := (.dual 16 [(1,p 0x15294914a4154c9314318818c3162882),(2,p 0x54a52452904cd18c50e1082),(1,p 0x15294914a40d18c50a1082),(3,p 0x5294)] [])
theorem t26317_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,0,4,2,0] [] [] t26317 = true := by
  decide +kernel
def t26316 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t26316_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,0,4,2,0] [] [] t26316 = true := by
  decide +kernel
def t26315 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t26315_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,4,2,0] [7] [] t26315 = true := by
  decide +kernel
def t26314 : CertTree := (.branch false t51324 [(1,t51325),(2,t51326),(3,t51327),(7,t51328)])
theorem t26314_ok : checkTreeNode 11 72 8 [1,0,0,0,3,6,4,0,2,5] [] [] t26314 = true := by
  dsimp only [t26314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51324_ok,t51325_ok,t51326_ok,t51327_ok,t51328_ok]
  decide +kernel
def t26313 : CertTree := (.branch false t51319 [(1,t51320),(2,t51321),(5,t51322),(7,t51323)])
theorem t26313_ok : checkTreeNode 11 72 8 [1,0,0,6,3,0,4,0,2,5] [] [] t26313 = true := by
  dsimp only [t26313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51319_ok,t51320_ok,t51321_ok,t51322_ok,t51323_ok]
  decide +kernel
def t26312 : CertTree := (.branch false t51314 [(1,t51315),(3,t51316),(5,t51317),(7,t51318)])
theorem t26312_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,4,0,2,5] [] [] t26312 = true := by
  dsimp only [t26312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51314_ok,t51315_ok,t51316_ok,t51317_ok,t51318_ok]
  decide +kernel
def t26311 : CertTree := (.dual 40 [(1,p 0xa90628b1483122082),(1,p 0xa8e628b1483122082),(1,p 0xa8e628b14830e1882),(6,p 0x78c628b14830e1882)] [])
theorem t26311_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,4,7,2,6] [] [] t26311 = true := by
  decide +kernel
def t26310 : CertTree := (.advance 8 10 t51313)
theorem t26310_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,4,0,2,6] [] [] t26310 = true := by
  dsimp only [t26310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51313_ok]
  decide +kernel
def t26309 : CertTree := (.advance 8 10 t51312)
theorem t26309_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,4,0,2,6] [] [] t26309 = true := by
  dsimp only [t26309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51312_ok]
  decide +kernel
def t26308 : CertTree := (.conflictDup 0 2 8 10)
theorem t26308_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,4,0,2,6] [] [] t26308 = true := by
  decide +kernel
def t26307 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t26307_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,4,0,2,6] [7] [] t26307 = true := by
  decide +kernel
def t26306 : CertTree := (.branch false t51307 [(3,t51308),(5,t51309),(7,t51310),(9,t51311)])
theorem t26306_ok : checkTreeNode 11 72 8 [1,6,5,0,3,0,4,0,2,0] [] [] t26306 = true := by
  dsimp only [t26306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51307_ok,t51308_ok,t51309_ok,t51310_ok,t51311_ok]
  decide +kernel
def t26305 : CertTree := (.branch false t51302 [(2,t51303),(3,t51304),(5,t51305),(7,t51306)])
theorem t26305_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,4,0,2,7] [] [] t26305 = true := by
  dsimp only [t26305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51302_ok,t51303_ok,t51304_ok,t51305_ok,t51306_ok]
  decide +kernel
def t26304 : CertTree := (.dual 10000 [(167,p 0x15294914a40a51c992628f2c518828c2),(166,p 0x15294914a40a51c88e628d2c418820c2),(1500,p 0x15294914a40a51c78e628b24318818c2),(1334,p 0x2a529218c61618c6)] [])
theorem t26304_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,4,7,2,0] [] [] t26304 = true := by
  decide +kernel
def t26303 : CertTree := (.branch false t51297 [(2,t51298),(3,t51299),(7,t51300),(9,t51301)])
theorem t26303_ok : checkTreeNode 11 72 8 [1,5,0,0,3,7,4,0,2,0] [] [] t26303 = true := by
  dsimp only [t26303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51297_ok,t51298_ok,t51299_ok,t51300_ok,t51301_ok]
  decide +kernel
def t26302 : CertTree := (.branch false t51292 [(2,t51293),(5,t51294),(7,t51295),(9,t51296)])
theorem t26302_ok : checkTreeNode 11 72 8 [1,5,0,7,3,0,4,0,2,0] [] [] t26302 = true := by
  dsimp only [t26302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51292_ok,t51293_ok,t51294_ok,t51295_ok,t51296_ok]
  decide +kernel
def t26301 : CertTree := (.branch false t51287 [(3,t51288),(5,t51289),(7,t51290),(9,t51291)])
theorem t26301_ok : checkTreeNode 11 72 8 [1,5,7,0,3,0,4,0,2,0] [] [] t26301 = true := by
  dsimp only [t26301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51287_ok,t51288_ok,t51289_ok,t51290_ok,t51291_ok]
  decide +kernel
def t26300 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t26300_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,4,0,2,0] [7] [] t26300 = true := by
  decide +kernel
def t10796 : CertTree := (.advance 8 10 t26327)
theorem t10796_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,0,4,2,5] [] [] t10796 = true := by
  dsimp only [t10796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26327_ok]
  decide +kernel
def t10795 : CertTree := (.branch false t26321 [(1,t26322),(2,t26323),(3,t26324),(6,t26325),(9,t26326)])
theorem t10795_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,0,4,2,0] [] [] t10795 = true := by
  dsimp only [t10795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26321_ok,t26322_ok,t26323_ok,t26324_ok,t26325_ok,t26326_ok]
  decide +kernel
def t10794 : CertTree := (.branch false t26315 [(1,t26316),(3,t26317),(5,t26318),(6,t26319),(9,t26320)])
theorem t10794_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,0,4,2,0] [] [] t10794 = true := by
  dsimp only [t10794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26315_ok,t26316_ok,t26317_ok,t26318_ok,t26319_ok,t26320_ok]
  decide +kernel
def t10793 : CertTree := (.dual 10000 [(833,p 0x111cc51658e1882),(834,p 0xf18c51648e1882),(833,p 0x1cc61648a1082),(833,p 0x1cc61638a1082)] [])
theorem t10793_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,4,6,2,5] [] [] t10793 = true := by
  decide +kernel
def t10792 : CertTree := (.advance 8 10 t26314)
theorem t10792_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,4,0,2,5] [] [] t10792 = true := by
  dsimp only [t10792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26314_ok]
  decide +kernel
def t10791 : CertTree := (.advance 8 10 t26313)
theorem t10791_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,4,0,2,5] [] [] t10791 = true := by
  dsimp only [t10791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26313_ok]
  decide +kernel
def t10790 : CertTree := (.advance 8 10 t26312)
theorem t10790_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,4,0,2,5] [] [] t10790 = true := by
  dsimp only [t10790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26312_ok]
  decide +kernel
def t10789 : CertTree := (.conflictDup 0 2 8 10)
theorem t10789_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,4,0,2,5] [] [] t10789 = true := by
  decide +kernel
def t10788 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t10788_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,4,0,2,5] [6] [] t10788 = true := by
  decide +kernel
def t10787 : CertTree := (.conflictDup 3 5 8 10)
theorem t10787_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,4,0,2,6] [] [] t10787 = true := by
  decide +kernel
def t10786 : CertTree := (.conflictDup 3 5 7 9)
theorem t10786_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,4,6,2,0] [] [] t10786 = true := by
  decide +kernel
def t10785 : CertTree := (.dual 10006 [(152,p 0x1529492a520e290612828841079e3882),(909,p 0x54a524a94838a4186922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t10785_ok : checkTreeNode 11 72 7 [1,0,0,5,3,6,4,0,2,0] [] [] t10785 = true := by
  decide +kernel
def t10784 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10784_ok : checkTreeNode 11 72 7 [1,0,6,5,3,0,4,0,2,0] [] [] t10784 = true := by
  decide +kernel
def t10783 : CertTree := (.dual 10000 [(1111,p 0x1529492a520e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t10783_ok : checkTreeNode 11 72 7 [1,6,0,5,3,0,4,0,2,0] [] [] t10783 = true := by
  decide +kernel
def t10782 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t10782_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,4,0,2,0] [6] [] t10782 = true := by
  decide +kernel
def t10781 : CertTree := (.branch false t26307 [(1,t26308),(3,t26309),(5,t26310),(7,t26311)])
theorem t10781_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,4,0,2,6] [] [] t10781 = true := by
  dsimp only [t10781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26307_ok,t26308_ok,t26309_ok,t26310_ok,t26311_ok]
  decide +kernel
def t10780 : CertTree := (.dual 16 [(1,p 0x15294914a40a51c990628b14830e1882),(3,p 0x15294914a40a51c78c628b14830e1882)] [])
theorem t10780_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,4,6,2,0] [] [] t10780 = true := by
  decide +kernel
def t10779 : CertTree := (.dual 9998 [(833,p 0x1529492a520e290614828f1c83162882),(1667,p 0x1529490a1082)] [])
theorem t10779_ok : checkTreeNode 11 72 7 [1,0,5,0,3,6,4,0,2,0] [] [] t10779 = true := by
  decide +kernel
def t10778 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10778_ok : checkTreeNode 11 72 7 [1,0,5,6,3,0,4,0,2,0] [] [] t10778 = true := by
  decide +kernel
def t10777 : CertTree := (.advance 0 2 t26306)
theorem t10777_ok : checkTreeNode 11 72 7 [1,6,5,0,3,0,4,0,2,0] [] [] t10777 = true := by
  dsimp only [t10777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26306_ok]
  decide +kernel
def t10776 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t10776_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,4,0,2,0] [6] [] t10776 = true := by
  decide +kernel
def t10775 : CertTree := (.branch false t26300 [(2,t26301),(3,t26302),(5,t26303),(7,t26304),(9,t26305)])
theorem t10775_ok : checkTreeNode 11 72 7 [1,5,0,0,3,0,4,0,2,0] [] [] t10775 = true := by
  dsimp only [t10775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26300_ok,t26301_ok,t26302_ok,t26303_ok,t26304_ok,t26305_ok]
  decide +kernel
def t3432 : CertTree := (.advance 7 9 t10796)
theorem t3432_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,4,2,5] [] [] t3432 = true := by
  dsimp only [t3432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10796_ok]
  decide +kernel
def t3431 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t3431_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,5,4,2,0] [] [] t3431 = true := by
  decide +kernel
def t3430 : CertTree := (.advance 7 9 t10795)
theorem t3430_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,0,4,2,0] [] [] t3430 = true := by
  dsimp only [t3430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10795_ok]
  decide +kernel
def t3429 : CertTree := (.dual 9999 [(294,p 0x2a529229482a99262873106962882),(882,p 0x2a529229482668c628631058e1882),(589,p 0x15294914a41334631448a1082),(882,p 0x15294914a41134631438a1082),(588,p 0x15294914a40f34631438a1082)] [])
theorem t3429_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,0,4,2,0] [] [] t3429 = true := by
  decide +kernel
def t3428 : CertTree := (.advance 7 9 t10794)
theorem t3428_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,0,4,2,0] [] [] t3428 = true := by
  dsimp only [t3428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10794_ok]
  decide +kernel
def t3427 : CertTree := (.conflictDup 0 2 7 9)
theorem t3427_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,0,4,2,0] [] [] t3427 = true := by
  decide +kernel
def t3426 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t3426_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,4,2,0] [5] [] t3426 = true := by
  decide +kernel
def t3425 : CertTree := (.branch false t10788 [(1,t10789),(2,t10790),(3,t10791),(5,t10792),(7,t10793)])
theorem t3425_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,0,2,5] [] [] t3425 = true := by
  dsimp only [t3425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10788_ok,t10789_ok,t10790_ok,t10791_ok,t10792_ok,t10793_ok]
  decide +kernel
def t3424 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t3424_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,5,2,0] [] [] t3424 = true := by
  decide +kernel
def t3423 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3423_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,4,0,2,0] [] [] t3423 = true := by
  decide +kernel
def t3422 : CertTree := (.branch false t10782 [(1,t10783),(2,t10784),(5,t10785),(7,t10786),(9,t10787)])
theorem t3422_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,4,0,2,0] [] [] t3422 = true := by
  dsimp only [t3422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10782_ok,t10783_ok,t10784_ok,t10785_ok,t10786_ok,t10787_ok]
  decide +kernel
def t3421 : CertTree := (.branch false t10776 [(1,t10777),(3,t10778),(5,t10779),(7,t10780),(9,t10781)])
theorem t3421_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,4,0,2,0] [] [] t3421 = true := by
  dsimp only [t3421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10776_ok,t10777_ok,t10778_ok,t10779_ok,t10780_ok,t10781_ok]
  decide +kernel
def t3420 : CertTree := (.advance 0 2 t10775)
theorem t3420_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,4,0,2,0] [] [] t3420 = true := by
  dsimp only [t3420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10775_ok]
  decide +kernel
def t3419 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t3419_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,0,2,0] [5] [] t3419 = true := by
  decide +kernel
def t758 : CertTree := (.dual 30 [(1,p 0xa94a49554a39889e6962882),(2,p 0xa94a49554839879a5922082),(2,p 0xa94a4953c739869638e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t758_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,0,0,2,0] [4] [] t758 = true := by
  decide +kernel
def t756 : CertTree := (.branch false t3426 [(1,t3427),(2,t3428),(3,t3429),(5,t3430),(6,t3431),(9,t3432)])
theorem t756_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,0,4,2,0] [] [] t756 = true := by
  dsimp only [t756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3426_ok,t3427_ok,t3428_ok,t3429_ok,t3430_ok,t3431_ok,t3432_ok]
  decide +kernel
def t755 : CertTree := (.branch false t3419 [(1,t3420),(2,t3421),(3,t3422),(5,t3423),(7,t3424),(9,t3425)])
theorem t755_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,4,0,2,0] [] [] t755 = true := by
  dsimp only [t755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3419_ok,t3420_ok,t3421_ok,t3422_ok,t3423_ok,t3424_ok,t3425_ok]
  decide +kernel
end Pure11L72
