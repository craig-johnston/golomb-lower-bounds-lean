import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225550 : CertTree := (.conflictDup 4 6 7 10)
theorem t225550_ok : checkTreeNode 11 72 15 [3,5,0,6,1,14,10,2,9,4] [] [] t225550 = true := by
  decide +kernel
def t225549 : CertTree := (.conflictDup 1 4 6 10)
theorem t225549_ok : checkTreeNode 11 72 15 [3,5,14,6,1,0,10,2,9,4] [] [] t225549 = true := by
  decide +kernel
def t225548 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225548_ok : checkTreeNode 11 72 15 [3,5,0,6,1,0,10,2,9,4] [14] [] t225548 = true := by
  decide +kernel
def t219753 : CertTree := (.branch false t225548 [(2,t225549),(5,t225550)])
theorem t219753_ok : checkTreeNode 11 72 14 [3,5,0,6,1,0,10,2,9,4] [] [] t219753 = true := by
  dsimp only [t219753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225548_ok,t225549_ok,t225550_ok]
  decide +kernel
def t219752 : CertTree := (.conflictDup 4 6 8 10)
theorem t219752_ok : checkTreeNode 11 72 14 [3,5,0,6,1,13,9,2,10,4] [] [] t219752 = true := by
  decide +kernel
def t219751 : CertTree := (.conflictDup 1 5 6 10)
theorem t219751_ok : checkTreeNode 11 72 14 [3,5,13,6,1,0,9,2,10,4] [] [] t219751 = true := by
  decide +kernel
def t219750 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219750_ok : checkTreeNode 11 72 14 [3,5,0,6,1,0,9,2,10,4] [13] [] t219750 = true := by
  decide +kernel
def t206705 : CertTree := (.advance 8 10 t219753)
theorem t206705_ok : checkTreeNode 11 72 13 [3,5,0,6,1,0,10,2,9,4] [] [] t206705 = true := by
  dsimp only [t206705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219753_ok]
  decide +kernel
def t206704 : CertTree := (.branch false t219750 [(2,t219751),(5,t219752)])
theorem t206704_ok : checkTreeNode 11 72 13 [3,5,0,6,1,0,9,2,10,4] [] [] t206704 = true := by
  dsimp only [t206704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219750_ok,t219751_ok,t219752_ok]
  decide +kernel
def t182060 : CertTree := (.advance 6 8 t206705)
theorem t182060_ok : checkTreeNode 11 72 12 [3,5,0,6,1,0,10,2,9,4] [] [] t182060 = true := by
  dsimp only [t182060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206705_ok]
  decide +kernel
def t182059 : CertTree := (.advance 7 9 t206704)
theorem t182059_ok : checkTreeNode 11 72 12 [3,5,0,6,1,0,9,2,10,4] [] [] t182059 = true := by
  dsimp only [t182059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206704_ok]
  decide +kernel
def t148872 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t148872_ok : checkTreeNode 11 72 11 [3,0,8,0,1,5,10,2,7,4] [] [] t148872 = true := by
  decide +kernel
def t148871 : CertTree := (.conflictDup 3 5 8 10)
theorem t148871_ok : checkTreeNode 11 72 11 [3,0,8,10,1,5,0,2,7,4] [] [] t148871 = true := by
  decide +kernel
def t148870 : CertTree := (.conflictDup 0 2 7 10)
theorem t148870_ok : checkTreeNode 11 72 11 [3,10,8,0,1,5,0,2,7,4] [] [] t148870 = true := by
  decide +kernel
def t148869 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148869_ok : checkTreeNode 11 72 11 [3,0,8,0,1,5,0,2,7,4] [10] [] t148869 = true := by
  decide +kernel
def t148868 : CertTree := (.conflictDup 0 3 8 10)
theorem t148868_ok : checkTreeNode 11 72 11 [3,6,5,0,1,7,0,2,10,4] [] [] t148868 = true := by
  decide +kernel
def t148867 : CertTree := (.dual 4 [(1,p 0x152928162906)] [])
theorem t148867_ok : checkTreeNode 11 72 11 [3,6,5,0,1,7,10,2,0,4] [] [] t148867 = true := by
  decide +kernel
def t148866 : CertTree := (.conflictDup 1 3 3 5)
theorem t148866_ok : checkTreeNode 11 72 11 [3,6,5,10,1,7,0,2,0,4] [] [] t148866 = true := by
  decide +kernel
def t148865 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148865_ok : checkTreeNode 11 72 11 [3,6,5,0,1,7,0,2,0,4] [10] [] t148865 = true := by
  decide +kernel
def t148864 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t148864_ok : checkTreeNode 11 72 11 [3,5,0,0,1,6,10,2,9,4] [] [] t148864 = true := by
  decide +kernel
def t148863 : CertTree := (.conflictDup 3 5 7 9)
theorem t148863_ok : checkTreeNode 11 72 11 [3,5,0,10,1,6,0,2,9,4] [] [] t148863 = true := by
  decide +kernel
def t148862 : CertTree := (.conflictDup 1 3 7 10)
theorem t148862_ok : checkTreeNode 11 72 11 [3,5,10,0,1,6,0,2,9,4] [] [] t148862 = true := by
  decide +kernel
def t148861 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148861_ok : checkTreeNode 11 72 11 [3,5,0,0,1,6,0,2,9,4] [10] [] t148861 = true := by
  decide +kernel
def t148860 : CertTree := (.conflictDup 1 3 8 10)
theorem t148860_ok : checkTreeNode 11 72 11 [3,5,9,0,1,6,0,2,10,4] [] [] t148860 = true := by
  decide +kernel
def t148859 : CertTree := (.conflictDup 0 3 4 7)
theorem t148859_ok : checkTreeNode 11 72 11 [3,5,9,0,1,6,10,2,0,4] [] [] t148859 = true := by
  decide +kernel
def t148858 : CertTree := (.conflictDup 0 3 3 6)
theorem t148858_ok : checkTreeNode 11 72 11 [3,5,9,10,1,6,0,2,0,4] [] [] t148858 = true := by
  decide +kernel
def t148857 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148857_ok : checkTreeNode 11 72 11 [3,5,9,0,1,6,0,2,0,4] [10] [] t148857 = true := by
  decide +kernel
def t148856 : CertTree := (.advance 7 9 t182060)
theorem t148856_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,10,2,9,4] [] [] t148856 = true := by
  dsimp only [t148856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182060_ok]
  decide +kernel
def t148855 : CertTree := (.conflictDup 4 6 7 9)
theorem t148855_ok : checkTreeNode 11 72 11 [3,5,0,6,1,10,0,2,9,4] [] [] t148855 = true := by
  decide +kernel
def t148854 : CertTree := (.conflictDup 1 3 7 10)
theorem t148854_ok : checkTreeNode 11 72 11 [3,5,10,6,1,0,0,2,9,4] [] [] t148854 = true := by
  decide +kernel
def t148853 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148853_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,0,2,9,4] [10] [] t148853 = true := by
  decide +kernel
def t148852 : CertTree := (.advance 6 8 t182059)
theorem t148852_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,9,2,10,4] [] [] t148852 = true := by
  dsimp only [t148852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182059_ok]
  decide +kernel
def t148851 : CertTree := (.conflictDup 4 6 6 8)
theorem t148851_ok : checkTreeNode 11 72 11 [3,5,0,6,1,10,9,2,0,4] [] [] t148851 = true := by
  decide +kernel
def t148850 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t148850_ok : checkTreeNode 11 72 11 [3,5,10,6,1,0,9,2,0,4] [] [] t148850 = true := by
  decide +kernel
def t148849 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148849_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,9,2,0,4] [10] [] t148849 = true := by
  decide +kernel
def t109624 : CertTree := (.branch false t148869 [(1,t148870),(3,t148871),(6,t148872)])
theorem t109624_ok : checkTreeNode 11 72 10 [3,0,8,0,1,5,0,2,7,4] [] [] t109624 = true := by
  dsimp only [t109624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148869_ok,t148870_ok,t148871_ok,t148872_ok]
  decide +kernel
def t109623 : CertTree := (.conflictDup 5 7 7 10)
theorem t109623_ok : checkTreeNode 11 72 10 [3,0,7,0,1,5,9,2,8,4] [] [] t109623 = true := by
  decide +kernel
def t109622 : CertTree := (.conflictDup 3 5 7 9)
theorem t109622_ok : checkTreeNode 11 72 10 [3,0,7,9,1,5,0,2,8,4] [] [] t109622 = true := by
  decide +kernel
def t109621 : CertTree := (.conflictDup 0 2 8 10)
theorem t109621_ok : checkTreeNode 11 72 10 [3,9,7,0,1,5,0,2,8,4] [] [] t109621 = true := by
  decide +kernel
def t109620 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109620_ok : checkTreeNode 11 72 10 [3,0,7,0,1,5,0,2,8,4] [9] [] t109620 = true := by
  decide +kernel
def t109619 : CertTree := (.conflictDup 1 3 7 10)
theorem t109619_ok : checkTreeNode 11 72 10 [3,8,7,0,1,5,0,2,9,4] [] [] t109619 = true := by
  decide +kernel
def t109618 : CertTree := (.conflictDup 0 2 6 8)
theorem t109618_ok : checkTreeNode 11 72 10 [3,8,7,0,1,5,9,2,0,4] [] [] t109618 = true := by
  decide +kernel
def t109617 : CertTree := (.conflictDup 1 3 3 6)
theorem t109617_ok : checkTreeNode 11 72 10 [3,8,7,9,1,5,0,2,0,4] [] [] t109617 = true := by
  decide +kernel
def t109616 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109616_ok : checkTreeNode 11 72 10 [3,8,7,0,1,5,0,2,0,4] [9] [] t109616 = true := by
  decide +kernel
def t109615 : CertTree := (.conflictDup 1 3 7 10)
theorem t109615_ok : checkTreeNode 11 72 10 [3,7,8,0,1,5,0,2,9,4] [] [] t109615 = true := by
  decide +kernel
def t109614 : CertTree := (.conflictDup 1 3 4 7)
theorem t109614_ok : checkTreeNode 11 72 10 [3,7,8,0,1,5,9,2,0,4] [] [] t109614 = true := by
  decide +kernel
def t109613 : CertTree := (.conflictDup 1 3 3 6)
theorem t109613_ok : checkTreeNode 11 72 10 [3,7,8,9,1,5,0,2,0,4] [] [] t109613 = true := by
  decide +kernel
def t109612 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109612_ok : checkTreeNode 11 72 10 [3,7,8,0,1,5,0,2,0,4] [9] [] t109612 = true := by
  decide +kernel
def t109611 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t109611_ok : checkTreeNode 11 72 10 [3,0,5,0,1,6,9,2,8,4] [] [] t109611 = true := by
  decide +kernel
def t109610 : CertTree := (.conflictDup 2 4 7 10)
theorem t109610_ok : checkTreeNode 11 72 10 [3,0,5,9,1,6,0,2,8,4] [] [] t109610 = true := by
  decide +kernel
def t109609 : CertTree := (.conflictDup 0 2 8 10)
theorem t109609_ok : checkTreeNode 11 72 10 [3,9,5,0,1,6,0,2,8,4] [] [] t109609 = true := by
  decide +kernel
def t109608 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109608_ok : checkTreeNode 11 72 10 [3,0,5,0,1,6,0,2,8,4] [9] [] t109608 = true := by
  decide +kernel
def t109607 : CertTree := (.conflictDup 1 3 8 10)
theorem t109607_ok : checkTreeNode 11 72 10 [3,8,5,0,1,6,0,2,9,4] [] [] t109607 = true := by
  decide +kernel
def t109606 : CertTree := (.conflictDup 0 2 6 8)
theorem t109606_ok : checkTreeNode 11 72 10 [3,8,5,0,1,6,9,2,0,4] [] [] t109606 = true := by
  decide +kernel
def t109605 : CertTree := (.conflictDup 0 3 3 6)
theorem t109605_ok : checkTreeNode 11 72 10 [3,8,5,9,1,6,0,2,0,4] [] [] t109605 = true := by
  decide +kernel
def t109604 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109604_ok : checkTreeNode 11 72 10 [3,8,5,0,1,6,0,2,0,4] [9] [] t109604 = true := by
  decide +kernel
def t109603 : CertTree := (.branch false t148865 [(3,t148866),(6,t148867),(8,t148868)])
theorem t109603_ok : checkTreeNode 11 72 10 [3,6,5,0,1,7,0,2,0,4] [] [] t109603 = true := by
  dsimp only [t109603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148865_ok,t148866_ok,t148867_ok,t148868_ok]
  decide +kernel
def t109602 : CertTree := (.branch false t148861 [(2,t148862),(3,t148863),(6,t148864)])
theorem t109602_ok : checkTreeNode 11 72 10 [3,5,0,0,1,6,0,2,9,4] [] [] t109602 = true := by
  dsimp only [t109602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148861_ok,t148862_ok,t148863_ok,t148864_ok]
  decide +kernel
def t109601 : CertTree := (.dual 10001 [(455,p 0x15292814938f2c418820c2),(454,p 0x15292814938d2c418820c2),(455,p 0x15292814938d24418818c2),(454,p 0xa94940b1c318818c2)] [])
theorem t109601_ok : checkTreeNode 11 72 10 [3,5,0,0,1,6,9,2,0,4] [] [] t109601 = true := by
  decide +kernel
def t109600 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t109600_ok : checkTreeNode 11 72 10 [3,5,0,9,1,6,0,2,0,4] [] [] t109600 = true := by
  decide +kernel
def t109599 : CertTree := (.branch false t148857 [(3,t148858),(6,t148859),(8,t148860)])
theorem t109599_ok : checkTreeNode 11 72 10 [3,5,9,0,1,6,0,2,0,4] [] [] t109599 = true := by
  dsimp only [t109599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148857_ok,t148858_ok,t148859_ok,t148860_ok]
  decide +kernel
def t109598 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t109598_ok : checkTreeNode 11 72 10 [3,5,0,0,1,6,0,2,0,4] [9] [] t109598 = true := by
  decide +kernel
def t109597 : CertTree := (.branch false t148853 [(2,t148854),(5,t148855),(6,t148856)])
theorem t109597_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,0,2,9,4] [] [] t109597 = true := by
  dsimp only [t109597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148853_ok,t148854_ok,t148855_ok,t148856_ok]
  decide +kernel
def t109596 : CertTree := (.branch false t148849 [(2,t148850),(5,t148851),(8,t148852)])
theorem t109596_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,9,2,0,4] [] [] t109596 = true := by
  dsimp only [t109596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148849_ok,t148850_ok,t148851_ok,t148852_ok]
  decide +kernel
def t109595 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t109595_ok : checkTreeNode 11 72 10 [3,5,0,6,1,9,0,2,0,4] [] [] t109595 = true := by
  decide +kernel
def t109594 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t109594_ok : checkTreeNode 11 72 10 [3,5,9,6,1,0,0,2,0,4] [] [] t109594 = true := by
  decide +kernel
def t109593 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t109593_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,0,2,0,4] [9] [] t109593 = true := by
  decide +kernel
def t70055 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t70055_ok : checkTreeNode 11 72 9 [3,0,6,0,1,0,8,2,5,4] [] [] t70055 = true := by
  decide +kernel
def t70054 : CertTree := (.conflictDup 4 6 8 10)
theorem t70054_ok : checkTreeNode 11 72 9 [3,0,6,0,1,8,0,2,5,4] [] [] t70054 = true := by
  decide +kernel
def t70053 : CertTree := (.conflictDup 3 5 8 10)
theorem t70053_ok : checkTreeNode 11 72 9 [3,0,6,8,1,0,0,2,5,4] [] [] t70053 = true := by
  decide +kernel
def t70052 : CertTree := (.conflictDup 0 2 7 10)
theorem t70052_ok : checkTreeNode 11 72 9 [3,8,6,0,1,0,0,2,5,4] [] [] t70052 = true := by
  decide +kernel
def t70051 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70051_ok : checkTreeNode 11 72 9 [3,0,6,0,1,0,0,2,5,4] [8] [] t70051 = true := by
  decide +kernel
def t70050 : CertTree := (.dual 10002 [(1667,p 0x890628b2c318818c2),(1666,p 0x1618c6)] [])
theorem t70050_ok : checkTreeNode 11 72 9 [3,6,0,0,1,0,5,2,8,4] [] [] t70050 = true := by
  decide +kernel
def t70049 : CertTree := (.conflictDup 0 2 4 6)
theorem t70049_ok : checkTreeNode 11 72 9 [3,6,0,0,1,8,5,2,0,4] [] [] t70049 = true := by
  decide +kernel
def t70048 : CertTree := (.conflictDup 0 2 3 5)
theorem t70048_ok : checkTreeNode 11 72 9 [3,6,0,8,1,0,5,2,0,4] [] [] t70048 = true := by
  decide +kernel
def t70047 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e44831458a41852082902),(834,p 0x15292814939120c5162906)] [])
theorem t70047_ok : checkTreeNode 11 72 9 [3,6,8,0,1,0,5,2,0,4] [] [] t70047 = true := by
  decide +kernel
def t70046 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t70046_ok : checkTreeNode 11 72 9 [3,6,0,0,1,0,5,2,0,4] [8] [] t70046 = true := by
  decide +kernel
def t70045 : CertTree := (.conflictDup 5 7 7 10)
theorem t70045_ok : checkTreeNode 11 72 9 [3,0,0,0,1,5,8,2,7,4] [] [] t70045 = true := by
  decide +kernel
def t70044 : CertTree := (.conflictDup 3 5 7 9)
theorem t70044_ok : checkTreeNode 11 72 9 [3,0,0,8,1,5,0,2,7,4] [] [] t70044 = true := by
  decide +kernel
def t70043 : CertTree := (.advance 7 9 t109624)
theorem t70043_ok : checkTreeNode 11 72 9 [3,0,8,0,1,5,0,2,7,4] [] [] t70043 = true := by
  dsimp only [t70043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109624_ok]
  decide +kernel
def t70042 : CertTree := (.conflictDup 0 2 8 10)
theorem t70042_ok : checkTreeNode 11 72 9 [3,8,0,0,1,5,0,2,7,4] [] [] t70042 = true := by
  decide +kernel
def t70041 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t70041_ok : checkTreeNode 11 72 9 [3,0,0,0,1,5,0,2,7,4] [8] [] t70041 = true := by
  decide +kernel
def t70040 : CertTree := (.branch false t109620 [(1,t109621),(3,t109622),(6,t109623)])
theorem t70040_ok : checkTreeNode 11 72 9 [3,0,7,0,1,5,0,2,8,4] [] [] t70040 = true := by
  dsimp only [t70040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109620_ok,t109621_ok,t109622_ok,t109623_ok]
  decide +kernel
def t70039 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t70039_ok : checkTreeNode 11 72 9 [3,0,7,0,1,5,8,2,0,4] [] [] t70039 = true := by
  decide +kernel
def t70038 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t70038_ok : checkTreeNode 11 72 9 [3,0,7,8,1,5,0,2,0,4] [] [] t70038 = true := by
  decide +kernel
def t70037 : CertTree := (.branch false t109616 [(3,t109617),(6,t109618),(8,t109619)])
theorem t70037_ok : checkTreeNode 11 72 9 [3,8,7,0,1,5,0,2,0,4] [] [] t70037 = true := by
  dsimp only [t70037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109616_ok,t109617_ok,t109618_ok,t109619_ok]
  decide +kernel
def t70036 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70036_ok : checkTreeNode 11 72 9 [3,0,7,0,1,5,0,2,0,4] [8] [] t70036 = true := by
  decide +kernel
def t70035 : CertTree := (.conflictDup 0 2 7 9)
theorem t70035_ok : checkTreeNode 11 72 9 [3,7,0,0,1,5,0,2,8,4] [] [] t70035 = true := by
  decide +kernel
def t70034 : CertTree := (.conflictDup 0 2 6 8)
theorem t70034_ok : checkTreeNode 11 72 9 [3,7,0,0,1,5,8,2,0,4] [] [] t70034 = true := by
  decide +kernel
def t70033 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t70033_ok : checkTreeNode 11 72 9 [3,7,0,8,1,5,0,2,0,4] [] [] t70033 = true := by
  decide +kernel
def t70032 : CertTree := (.branch false t109612 [(3,t109613),(6,t109614),(8,t109615)])
theorem t70032_ok : checkTreeNode 11 72 9 [3,7,8,0,1,5,0,2,0,4] [] [] t70032 = true := by
  dsimp only [t70032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109612_ok,t109613_ok,t109614_ok,t109615_ok]
  decide +kernel
def t70031 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70031_ok : checkTreeNode 11 72 9 [3,7,0,0,1,5,0,2,0,4] [8] [] t70031 = true := by
  decide +kernel
def t70030 : CertTree := (.conflictDup 0 2 7 9)
theorem t70030_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,0,2,8,4] [] [] t70030 = true := by
  decide +kernel
def t70029 : CertTree := (.conflictDup 0 2 6 8)
theorem t70029_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,8,2,0,4] [] [] t70029 = true := by
  decide +kernel
def t70028 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t70028_ok : checkTreeNode 11 72 9 [3,7,0,5,1,8,0,2,0,4] [] [] t70028 = true := by
  decide +kernel
def t70027 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t70027_ok : checkTreeNode 11 72 9 [3,7,8,5,1,0,0,2,0,4] [] [] t70027 = true := by
  decide +kernel
def t70026 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70026_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,0,2,0,4] [8] [] t70026 = true := by
  decide +kernel
def t70025 : CertTree := (.branch false t109608 [(1,t109609),(3,t109610),(6,t109611)])
theorem t70025_ok : checkTreeNode 11 72 9 [3,0,5,0,1,6,0,2,8,4] [] [] t70025 = true := by
  dsimp only [t70025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109608_ok,t109609_ok,t109610_ok,t109611_ok]
  decide +kernel
def t70024 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t70024_ok : checkTreeNode 11 72 9 [3,0,5,0,1,6,8,2,0,4] [] [] t70024 = true := by
  decide +kernel
def t70023 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t70023_ok : checkTreeNode 11 72 9 [3,0,5,8,1,6,0,2,0,4] [] [] t70023 = true := by
  decide +kernel
def t70022 : CertTree := (.branch false t109604 [(3,t109605),(6,t109606),(8,t109607)])
theorem t70022_ok : checkTreeNode 11 72 9 [3,8,5,0,1,6,0,2,0,4] [] [] t70022 = true := by
  dsimp only [t70022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109604_ok,t109605_ok,t109606_ok,t109607_ok]
  decide +kernel
def t70021 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70021_ok : checkTreeNode 11 72 9 [3,0,5,0,1,6,0,2,0,4] [8] [] t70021 = true := by
  decide +kernel
def t70020 : CertTree := (.advance 0 2 t109603)
theorem t70020_ok : checkTreeNode 11 72 9 [3,6,5,0,1,7,0,2,0,4] [] [] t70020 = true := by
  dsimp only [t70020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109603_ok]
  decide +kernel
def t70019 : CertTree := (.branch false t109598 [(2,t109599),(3,t109600),(6,t109601),(8,t109602)])
theorem t70019_ok : checkTreeNode 11 72 9 [3,5,0,0,1,6,0,2,0,4] [] [] t70019 = true := by
  dsimp only [t70019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109598_ok,t109599_ok,t109600_ok,t109601_ok,t109602_ok]
  decide +kernel
def t70018 : CertTree := (.branch false t109593 [(2,t109594),(5,t109595),(6,t109596),(8,t109597)])
theorem t70018_ok : checkTreeNode 11 72 9 [3,5,0,6,1,0,0,2,0,4] [] [] t70018 = true := by
  dsimp only [t70018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109593_ok,t109594_ok,t109595_ok,t109596_ok,t109597_ok]
  decide +kernel
def t38268 : CertTree := (.branch false t70051 [(1,t70052),(3,t70053),(5,t70054),(6,t70055)])
theorem t38268_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,0,2,5,4] [] [] t38268 = true := by
  dsimp only [t38268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70051_ok,t70052_ok,t70053_ok,t70054_ok,t70055_ok]
  decide +kernel
def t38267 : CertTree := (.branch false t70046 [(2,t70047),(3,t70048),(5,t70049),(8,t70050)])
theorem t38267_ok : checkTreeNode 11 72 8 [3,6,0,0,1,0,5,2,0,4] [] [] t38267 = true := by
  dsimp only [t38267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70046_ok,t70047_ok,t70048_ok,t70049_ok,t70050_ok]
  decide +kernel
def t38266 : CertTree := (.branch false t70041 [(1,t70042),(2,t70043),(3,t70044),(6,t70045)])
theorem t38266_ok : checkTreeNode 11 72 8 [3,0,0,0,1,5,0,2,7,4] [] [] t38266 = true := by
  dsimp only [t38266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70041_ok,t70042_ok,t70043_ok,t70044_ok,t70045_ok]
  decide +kernel
def t38265 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t38265_ok : checkTreeNode 11 72 8 [3,0,0,0,1,5,7,2,0,4] [] [] t38265 = true := by
  decide +kernel
def t38264 : CertTree := (.dual 5000 [(278,p 0xa94941528e614728839079a3082),(69,p 0xa94941524e612728839069a3082),(556,p 0x5494a038a1082)] [])
theorem t38264_ok : checkTreeNode 11 72 8 [3,0,0,7,1,5,0,2,0,4] [] [] t38264 = true := by
  decide +kernel
def t38263 : CertTree := (.branch false t70036 [(1,t70037),(3,t70038),(6,t70039),(8,t70040)])
theorem t38263_ok : checkTreeNode 11 72 8 [3,0,7,0,1,5,0,2,0,4] [] [] t38263 = true := by
  dsimp only [t38263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70036_ok,t70037_ok,t70038_ok,t70039_ok,t70040_ok]
  decide +kernel
def t38262 : CertTree := (.branch false t70031 [(2,t70032),(3,t70033),(6,t70034),(8,t70035)])
theorem t38262_ok : checkTreeNode 11 72 8 [3,7,0,0,1,5,0,2,0,4] [] [] t38262 = true := by
  dsimp only [t38262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70031_ok,t70032_ok,t70033_ok,t70034_ok,t70035_ok]
  decide +kernel
def t38261 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t38261_ok : checkTreeNode 11 72 8 [3,0,0,0,1,5,0,2,0,4] [7] [] t38261 = true := by
  decide +kernel
def t38260 : CertTree := (.dual 9 [(1,p 0x2668c628631058e1082),(1,p 0x1134631458a1082),(2,p 0x1134631438a1082)] [])
theorem t38260_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,0,2,7,4] [] [] t38260 = true := by
  decide +kernel
def t38259 : CertTree := (.dual 9 [(1,p 0xa94940a49c89062883105962882),(1,p 0xa4a41084)] [])
theorem t38259_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,7,2,0,4] [] [] t38259 = true := by
  decide +kernel
def t38258 : CertTree := (.dual 5000 [(278,p 0xa94941528e614728839079a3082),(69,p 0xa94941524e612728839069a3082),(556,p 0x5494a038a1082)] [])
theorem t38258_ok : checkTreeNode 11 72 8 [3,0,0,5,1,7,0,2,0,4] [] [] t38258 = true := by
  decide +kernel
def t38257 : CertTree := (.dual 10001 [(541,p 0xa949415548314398818c3162882),(405,p 0xa949415447314318818c3162882),(405,p 0x54a4a099a318a18c4122082),(1217,p 0x4a52)] [])
theorem t38257_ok : checkTreeNode 11 72 8 [3,0,7,5,1,0,0,2,0,4] [] [] t38257 = true := by
  decide +kernel
def t38256 : CertTree := (.branch false t70026 [(2,t70027),(5,t70028),(6,t70029),(8,t70030)])
theorem t38256_ok : checkTreeNode 11 72 8 [3,7,0,5,1,0,0,2,0,4] [] [] t38256 = true := by
  dsimp only [t38256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70026_ok,t70027_ok,t70028_ok,t70029_ok,t70030_ok]
  decide +kernel
def t38255 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t38255_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,0,2,0,4] [7] [] t38255 = true := by
  decide +kernel
def t38254 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38254_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,7,2,6,4] [] [] t38254 = true := by
  decide +kernel
def t38253 : CertTree := (.conflictDup 4 6 7 9)
theorem t38253_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,0,2,6,4] [] [] t38253 = true := by
  decide +kernel
def t38252 : CertTree := (.conflictDup 2 4 7 10)
theorem t38252_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,0,2,6,4] [] [] t38252 = true := by
  decide +kernel
def t38251 : CertTree := (.conflictDup 0 2 8 10)
theorem t38251_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,0,2,6,4] [] [] t38251 = true := by
  decide +kernel
def t38250 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38250_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,0,2,6,4] [7] [] t38250 = true := by
  decide +kernel
def t38249 : CertTree := (.branch false t70021 [(1,t70022),(3,t70023),(6,t70024),(8,t70025)])
theorem t38249_ok : checkTreeNode 11 72 8 [3,0,5,0,1,6,0,2,0,4] [] [] t38249 = true := by
  dsimp only [t38249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70021_ok,t70022_ok,t70023_ok,t70024_ok,t70025_ok]
  decide +kernel
def t38248 : CertTree := (.conflictDup 1 3 8 10)
theorem t38248_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,0,2,7,4] [] [] t38248 = true := by
  decide +kernel
def t38247 : CertTree := (.conflictDup 0 2 6 8)
theorem t38247_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,7,2,0,4] [] [] t38247 = true := by
  decide +kernel
def t38246 : CertTree := (.advance 4 6 t70020)
theorem t38246_ok : checkTreeNode 11 72 8 [3,6,5,0,1,7,0,2,0,4] [] [] t38246 = true := by
  dsimp only [t38246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70020_ok]
  decide +kernel
def t38245 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t38245_ok : checkTreeNode 11 72 8 [3,6,5,7,1,0,0,2,0,4] [] [] t38245 = true := by
  decide +kernel
def t38244 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38244_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,0,2,0,4] [7] [] t38244 = true := by
  decide +kernel
def t38243 : CertTree := (.advance 0 2 t70019)
theorem t38243_ok : checkTreeNode 11 72 8 [3,5,0,0,1,6,0,2,0,4] [] [] t38243 = true := by
  dsimp only [t38243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70019_ok]
  decide +kernel
def t38242 : CertTree := (.advance 0 2 t70018)
theorem t38242_ok : checkTreeNode 11 72 8 [3,5,0,6,1,0,0,2,0,4] [] [] t38242 = true := by
  dsimp only [t38242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70018_ok]
  decide +kernel
def t38241 : CertTree := (.conflictDup 1 3 8 10)
theorem t38241_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,0,2,7,4] [] [] t38241 = true := by
  decide +kernel
def t38240 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38240_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,7,2,0,4] [] [] t38240 = true := by
  decide +kernel
def t38239 : CertTree := (.conflictDup 0 2 4 6)
theorem t38239_ok : checkTreeNode 11 72 8 [3,5,6,0,1,7,0,2,0,4] [] [] t38239 = true := by
  decide +kernel
def t38238 : CertTree := (.conflictDup 0 2 3 5)
theorem t38238_ok : checkTreeNode 11 72 8 [3,5,6,7,1,0,0,2,0,4] [] [] t38238 = true := by
  decide +kernel
def t38237 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38237_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,0,2,0,4] [7] [] t38237 = true := by
  decide +kernel
def t18264 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18264_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,6,2,5,4] [] [] t18264 = true := by
  decide +kernel
def t18263 : CertTree := (.conflictDup 4 6 7 9)
theorem t18263_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,0,2,5,4] [] [] t18263 = true := by
  decide +kernel
def t18262 : CertTree := (.conflictDup 3 5 7 9)
theorem t18262_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,0,2,5,4] [] [] t18262 = true := by
  decide +kernel
def t18261 : CertTree := (.advance 7 9 t38268)
theorem t18261_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,0,2,5,4] [] [] t18261 = true := by
  dsimp only [t18261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38268_ok]
  decide +kernel
def t18260 : CertTree := (.conflictDup 0 2 8 10)
theorem t18260_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,0,2,5,4] [] [] t18260 = true := by
  decide +kernel
def t18259 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18259_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,0,2,5,4] [6] [] t18259 = true := by
  decide +kernel
def t18258 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18258_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,5,2,6,4] [] [] t18258 = true := by
  decide +kernel
def t18257 : CertTree := (.conflictDup 4 6 6 8)
theorem t18257_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,5,2,0,4] [] [] t18257 = true := by
  decide +kernel
def t18256 : CertTree := (.conflictDup 3 5 6 8)
theorem t18256_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,5,2,0,4] [] [] t18256 = true := by
  decide +kernel
def t18255 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18255_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,5,2,0,4] [] [] t18255 = true := by
  decide +kernel
def t18254 : CertTree := (.advance 6 8 t38267)
theorem t18254_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,5,2,0,4] [] [] t18254 = true := by
  dsimp only [t18254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38267_ok]
  decide +kernel
def t18253 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18253_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,5,2,0,4] [6] [] t18253 = true := by
  decide +kernel
def t18252 : CertTree := (.branch false t38261 [(1,t38262),(2,t38263),(3,t38264),(6,t38265),(8,t38266)])
theorem t18252_ok : checkTreeNode 11 72 7 [3,0,0,0,1,5,0,2,0,4] [] [] t18252 = true := by
  dsimp only [t18252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38261_ok,t38262_ok,t38263_ok,t38264_ok,t38265_ok,t38266_ok]
  decide +kernel
def t18251 : CertTree := (.branch false t38255 [(1,t38256),(2,t38257),(5,t38258),(6,t38259),(8,t38260)])
theorem t18251_ok : checkTreeNode 11 72 7 [3,0,0,5,1,0,0,2,0,4] [] [] t18251 = true := by
  dsimp only [t18251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38255_ok,t38256_ok,t38257_ok,t38258_ok,t38259_ok,t38260_ok]
  decide +kernel
def t18250 : CertTree := (.branch false t38250 [(1,t38251),(3,t38252),(5,t38253),(6,t38254)])
theorem t18250_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,0,2,6,4] [] [] t18250 = true := by
  dsimp only [t18250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38250_ok,t38251_ok,t38252_ok,t38253_ok,t38254_ok]
  decide +kernel
def t18249 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18249_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,6,2,0,4] [] [] t18249 = true := by
  decide +kernel
def t18248 : CertTree := (.advance 4 6 t38249)
theorem t18248_ok : checkTreeNode 11 72 7 [3,0,5,0,1,6,0,2,0,4] [] [] t18248 = true := by
  dsimp only [t18248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38249_ok]
  decide +kernel
def t18247 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18247_ok : checkTreeNode 11 72 7 [3,0,5,6,1,0,0,2,0,4] [] [] t18247 = true := by
  decide +kernel
def t18246 : CertTree := (.branch false t38244 [(3,t38245),(5,t38246),(6,t38247),(8,t38248)])
theorem t18246_ok : checkTreeNode 11 72 7 [3,6,5,0,1,0,0,2,0,4] [] [] t18246 = true := by
  dsimp only [t18246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38244_ok,t38245_ok,t38246_ok,t38247_ok,t38248_ok]
  decide +kernel
def t18245 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18245_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,0,2,0,4] [6] [] t18245 = true := by
  decide +kernel
def t18244 : CertTree := (.conflictDup 0 2 7 9)
theorem t18244_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,0,2,6,4] [] [] t18244 = true := by
  decide +kernel
def t18243 : CertTree := (.conflictDup 0 2 6 8)
theorem t18243_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,6,2,0,4] [] [] t18243 = true := by
  decide +kernel
def t18242 : CertTree := (.advance 4 6 t38243)
theorem t18242_ok : checkTreeNode 11 72 7 [3,5,0,0,1,6,0,2,0,4] [] [] t18242 = true := by
  dsimp only [t18242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38243_ok]
  decide +kernel
def t18241 : CertTree := (.advance 3 5 t38242)
theorem t18241_ok : checkTreeNode 11 72 7 [3,5,0,6,1,0,0,2,0,4] [] [] t18241 = true := by
  dsimp only [t18241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38242_ok]
  decide +kernel
def t18240 : CertTree := (.branch false t38237 [(3,t38238),(5,t38239),(6,t38240),(8,t38241)])
theorem t18240_ok : checkTreeNode 11 72 7 [3,5,6,0,1,0,0,2,0,4] [] [] t18240 = true := by
  dsimp only [t18240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38237_ok,t38238_ok,t38239_ok,t38240_ok,t38241_ok]
  decide +kernel
def t18239 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18239_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,0,2,0,4] [6] [] t18239 = true := by
  decide +kernel
def t6594 : CertTree := (.branch false t18259 [(1,t18260),(2,t18261),(3,t18262),(5,t18263),(6,t18264)])
theorem t6594_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,2,5,4] [] [] t6594 = true := by
  dsimp only [t6594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18259_ok,t18260_ok,t18261_ok,t18262_ok,t18263_ok,t18264_ok]
  decide +kernel
def t6593 : CertTree := (.branch false t18253 [(1,t18254),(2,t18255),(3,t18256),(5,t18257),(8,t18258)])
theorem t6593_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,5,2,0,4] [] [] t6593 = true := by
  dsimp only [t6593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18253_ok,t18254_ok,t18255_ok,t18256_ok,t18257_ok,t18258_ok]
  decide +kernel
def t6592 : CertTree := (.advance 4 6 t18252)
theorem t6592_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,0,2,0,4] [] [] t6592 = true := by
  dsimp only [t6592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18252_ok]
  decide +kernel
def t6591 : CertTree := (.advance 3 5 t18251)
theorem t6591_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,0,2,0,4] [] [] t6591 = true := by
  dsimp only [t6591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18251_ok]
  decide +kernel
def t6590 : CertTree := (.branch false t18245 [(1,t18246),(3,t18247),(5,t18248),(6,t18249),(8,t18250)])
theorem t6590_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,0,2,0,4] [] [] t6590 = true := by
  dsimp only [t6590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18245_ok,t18246_ok,t18247_ok,t18248_ok,t18249_ok,t18250_ok]
  decide +kernel
def t6589 : CertTree := (.branch false t18239 [(2,t18240),(3,t18241),(5,t18242),(6,t18243),(8,t18244)])
theorem t6589_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,0,2,0,4] [] [] t6589 = true := by
  dsimp only [t6589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18239_ok,t18240_ok,t18241_ok,t18242_ok,t18243_ok,t18244_ok]
  decide +kernel
def t6588 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6588_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,2,0,4] [5] [] t6588 = true := by
  decide +kernel
def t1877 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a3cd2cb),(2,p 0x54a4a0aa2398a34b249),(2,p 0x54a4a079e318a2c71c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t1877_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,0,2,0,3] [4] [] t1877 = true := by
  decide +kernel
def t1860 : CertTree := (.branch false t6588 [(1,t6589),(2,t6590),(3,t6591),(5,t6592),(6,t6593),(8,t6594)])
theorem t1860_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,0,2,0,4] [] [] t1860 = true := by
  dsimp only [t1860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6588_ok,t6589_ok,t6590_ok,t6591_ok,t6592_ok,t6593_ok,t6594_ok]
  decide +kernel
end Pure11L72
