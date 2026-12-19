import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228062 : CertTree := (.conflictDup 4 6 7 10)
theorem t228062_ok : checkTreeNode 11 72 16 [4,8,1,10,6,14,7,15,3,2] [] [] t228062 = true := by
  decide +kernel
def t228061 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228061_ok : checkTreeNode 11 72 16 [4,8,1,10,6,14,7,0,3,2] [15] [] t228061 = true := by
  decide +kernel
def t224995 : CertTree := (.conflictDup 1 4 7 10)
theorem t224995_ok : checkTreeNode 11 72 15 [4,8,1,10,6,0,7,14,3,2] [] [] t224995 = true := by
  decide +kernel
def t224994 : CertTree := (.branch false t228061 [(7,t228062)])
theorem t224994_ok : checkTreeNode 11 72 15 [4,8,1,10,6,14,7,0,3,2] [] [] t224994 = true := by
  dsimp only [t224994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228061_ok,t228062_ok]
  decide +kernel
def t224993 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t224993_ok : checkTreeNode 11 72 15 [4,8,1,10,6,0,7,0,3,2] [14] [] t224993 = true := by
  decide +kernel
def t224992 : CertTree := (.conflictDup 1 5 6 10)
theorem t224992_ok : checkTreeNode 11 72 15 [4,7,1,14,6,9,10,13,3,2] [] [] t224992 = true := by
  decide +kernel
def t224991 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t224991_ok : checkTreeNode 11 72 15 [4,7,1,0,6,9,10,13,3,2] [14] [] t224991 = true := by
  decide +kernel
def t218167 : CertTree := (.branch false t224993 [(5,t224994),(7,t224995)])
theorem t218167_ok : checkTreeNode 11 72 14 [4,8,1,10,6,0,7,0,3,2] [] [] t218167 = true := by
  dsimp only [t218167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224993_ok,t224994_ok,t224995_ok]
  decide +kernel
def t218166 : CertTree := (.conflictDup 4 6 7 9)
theorem t218166_ok : checkTreeNode 11 72 14 [4,7,1,0,6,10,9,13,3,2] [] [] t218166 = true := by
  decide +kernel
def t218165 : CertTree := (.conflictDup 3 5 5 7)
theorem t218165_ok : checkTreeNode 11 72 14 [4,7,1,13,6,10,9,0,3,2] [] [] t218165 = true := by
  decide +kernel
def t218164 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218164_ok : checkTreeNode 11 72 14 [4,7,1,0,6,10,9,0,3,2] [13] [] t218164 = true := by
  decide +kernel
def t218163 : CertTree := (.branch false t224991 [(3,t224992)])
theorem t218163_ok : checkTreeNode 11 72 14 [4,7,1,0,6,9,10,13,3,2] [] [] t218163 = true := by
  dsimp only [t218163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224991_ok,t224992_ok]
  decide +kernel
def t218162 : CertTree := (.conflictDup 3 5 5 7)
theorem t218162_ok : checkTreeNode 11 72 14 [4,7,1,13,6,9,10,0,3,2] [] [] t218162 = true := by
  decide +kernel
def t218161 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218161_ok : checkTreeNode 11 72 14 [4,7,1,0,6,9,10,0,3,2] [13] [] t218161 = true := by
  decide +kernel
def t217925 : CertTree := (.conflictDup 3 5 6 9)
theorem t217925_ok : checkTreeNode 11 72 14 [4,0,1,9,12,7,13,6,2,3] [] [] t217925 = true := by
  decide +kernel
def t217924 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t217924_ok : checkTreeNode 11 72 14 [4,13,1,9,12,7,0,6,2,3] [] [] t217924 = true := by
  decide +kernel
def t217923 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217923_ok : checkTreeNode 11 72 14 [4,0,1,9,12,7,0,6,2,3] [13] [] t217923 = true := by
  decide +kernel
def t203858 : CertTree := (.advance 0 3 t218167)
theorem t203858_ok : checkTreeNode 11 72 13 [4,8,1,10,6,0,7,0,3,2] [] [] t203858 = true := by
  dsimp only [t203858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218167_ok]
  decide +kernel
def t203857 : CertTree := (.branch false t218164 [(3,t218165),(7,t218166)])
theorem t203857_ok : checkTreeNode 11 72 13 [4,7,1,0,6,10,9,0,3,2] [] [] t203857 = true := by
  dsimp only [t203857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218164_ok,t218165_ok,t218166_ok]
  decide +kernel
def t203856 : CertTree := (.branch false t218161 [(3,t218162),(7,t218163)])
theorem t203856_ok : checkTreeNode 11 72 13 [4,7,1,0,6,9,10,0,3,2] [] [] t203856 = true := by
  dsimp only [t203856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218161_ok,t218162_ok,t218163_ok]
  decide +kernel
def t203855 : CertTree := (.conflictDup 4 6 6 10)
theorem t203855_ok : checkTreeNode 11 72 13 [4,0,1,6,12,10,9,8,3,2] [] [] t203855 = true := by
  decide +kernel
def t203854 : CertTree := (.conflictDup 1 3 7 10)
theorem t203854_ok : checkTreeNode 11 72 13 [4,12,1,6,0,10,9,8,3,2] [] [] t203854 = true := by
  decide +kernel
def t203853 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t203853_ok : checkTreeNode 11 72 13 [4,0,1,6,0,10,9,8,3,2] [12] [] t203853 = true := by
  decide +kernel
def t203852 : CertTree := (.conflictDup 4 6 6 9)
theorem t203852_ok : checkTreeNode 11 72 13 [4,0,1,6,12,9,10,8,3,2] [] [] t203852 = true := by
  decide +kernel
def t203851 : CertTree := (.conflictDup 1 3 7 10)
theorem t203851_ok : checkTreeNode 11 72 13 [4,12,1,6,0,9,10,8,3,2] [] [] t203851 = true := by
  decide +kernel
def t203850 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t203850_ok : checkTreeNode 11 72 13 [4,0,1,6,0,9,10,8,3,2] [12] [] t203850 = true := by
  decide +kernel
def t203849 : CertTree := (.conflictDup 3 6 6 10)
theorem t203849_ok : checkTreeNode 11 72 13 [4,0,1,6,10,9,12,8,3,2] [] [] t203849 = true := by
  decide +kernel
def t203848 : CertTree := (.conflictDup 1 3 7 10)
theorem t203848_ok : checkTreeNode 11 72 13 [4,12,1,6,10,9,0,8,3,2] [] [] t203848 = true := by
  decide +kernel
def t203847 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203847_ok : checkTreeNode 11 72 13 [4,0,1,6,10,9,0,8,3,2] [12] [] t203847 = true := by
  decide +kernel
def t203846 : CertTree := (.conflictDup 3 6 6 10)
theorem t203846_ok : checkTreeNode 11 72 13 [4,0,1,6,9,10,12,8,3,2] [] [] t203846 = true := by
  decide +kernel
def t203845 : CertTree := (.conflictDup 1 3 7 10)
theorem t203845_ok : checkTreeNode 11 72 13 [4,12,1,6,9,10,0,8,3,2] [] [] t203845 = true := by
  decide +kernel
def t203844 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203844_ok : checkTreeNode 11 72 13 [4,0,1,6,9,10,0,8,3,2] [12] [] t203844 = true := by
  decide +kernel
def t203544 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t203544_ok : checkTreeNode 11 72 13 [4,0,1,9,0,7,12,6,2,3] [] [] t203544 = true := by
  decide +kernel
def t203543 : CertTree := (.branch false t217923 [(1,t217924),(6,t217925)])
theorem t203543_ok : checkTreeNode 11 72 13 [4,0,1,9,12,7,0,6,2,3] [] [] t203543 = true := by
  dsimp only [t203543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217923_ok,t217924_ok,t217925_ok]
  decide +kernel
def t203542 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t203542_ok : checkTreeNode 11 72 13 [4,12,1,9,0,7,0,6,2,3] [] [] t203542 = true := by
  decide +kernel
def t203541 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t203541_ok : checkTreeNode 11 72 13 [4,0,1,9,0,7,0,6,2,3] [12] [] t203541 = true := by
  decide +kernel
def t178034 : CertTree := (.dual 4 [(1,p 0xf18c50e1882),(1,p 0x318c)] [])
theorem t178034_ok : checkTreeNode 11 72 12 [4,0,1,8,6,0,11,7,3,2] [] [] t178034 = true := by
  decide +kernel
def t178033 : CertTree := (.dual 2 [(1,p 0x739c1884),(1,p 0x39ce)] [])
theorem t178033_ok : checkTreeNode 11 72 12 [4,0,1,8,6,11,0,7,3,2] [] [] t178033 = true := by
  decide +kernel
def t178032 : CertTree := (.conflictDup 1 3 7 10)
theorem t178032_ok : checkTreeNode 11 72 12 [4,11,1,8,6,0,0,7,3,2] [] [] t178032 = true := by
  decide +kernel
def t178031 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t178031_ok : checkTreeNode 11 72 12 [4,0,1,8,6,0,0,7,3,2] [11] [] t178031 = true := by
  decide +kernel
def t178030 : CertTree := (.conflictDup 4 6 7 10)
theorem t178030_ok : checkTreeNode 11 72 12 [4,0,1,8,6,10,7,11,3,2] [] [] t178030 = true := by
  decide +kernel
def t178029 : CertTree := (.conflictDup 0 3 4 6)
theorem t178029_ok : checkTreeNode 11 72 12 [4,11,1,8,6,10,7,0,3,2] [] [] t178029 = true := by
  decide +kernel
def t178028 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178028_ok : checkTreeNode 11 72 12 [4,0,1,8,6,10,7,0,3,2] [11] [] t178028 = true := by
  decide +kernel
def t178027 : CertTree := (.conflictDup 4 6 7 10)
theorem t178027_ok : checkTreeNode 11 72 12 [4,8,1,0,6,10,7,11,3,2] [] [] t178027 = true := by
  decide +kernel
def t178026 : CertTree := (.conflictDup 3 5 5 7)
theorem t178026_ok : checkTreeNode 11 72 12 [4,8,1,11,6,10,7,0,3,2] [] [] t178026 = true := by
  decide +kernel
def t178025 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t178025_ok : checkTreeNode 11 72 12 [4,8,1,0,6,10,7,0,3,2] [11] [] t178025 = true := by
  decide +kernel
def t178024 : CertTree := (.advance 0 2 t203858)
theorem t178024_ok : checkTreeNode 11 72 12 [4,8,1,10,6,0,7,0,3,2] [] [] t178024 = true := by
  dsimp only [t178024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203858_ok]
  decide +kernel
def t178023 : CertTree := (.conflictDup 3 5 7 9)
theorem t178023_ok : checkTreeNode 11 72 12 [4,0,1,8,6,7,10,11,3,2] [] [] t178023 = true := by
  decide +kernel
def t178022 : CertTree := (.conflictDup 0 2 2 5)
theorem t178022_ok : checkTreeNode 11 72 12 [4,11,1,8,6,7,10,0,3,2] [] [] t178022 = true := by
  decide +kernel
def t178021 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178021_ok : checkTreeNode 11 72 12 [4,0,1,8,6,7,10,0,3,2] [11] [] t178021 = true := by
  decide +kernel
def t178020 : CertTree := (.conflictDup 4 6 7 10)
theorem t178020_ok : checkTreeNode 11 72 12 [4,0,1,7,6,10,9,11,3,2] [] [] t178020 = true := by
  decide +kernel
def t178019 : CertTree := (.conflictDup 1 4 5 7)
theorem t178019_ok : checkTreeNode 11 72 12 [4,11,1,7,6,10,9,0,3,2] [] [] t178019 = true := by
  decide +kernel
def t178018 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178018_ok : checkTreeNode 11 72 12 [4,0,1,7,6,10,9,0,3,2] [11] [] t178018 = true := by
  decide +kernel
def t178017 : CertTree := (.conflictDup 2 5 7 9)
theorem t178017_ok : checkTreeNode 11 72 12 [4,0,1,7,6,9,10,11,3,2] [] [] t178017 = true := by
  decide +kernel
def t178016 : CertTree := (.conflictDup 1 4 5 7)
theorem t178016_ok : checkTreeNode 11 72 12 [4,11,1,7,6,9,10,0,3,2] [] [] t178016 = true := by
  decide +kernel
def t178015 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178015_ok : checkTreeNode 11 72 12 [4,0,1,7,6,9,10,0,3,2] [11] [] t178015 = true := by
  decide +kernel
def t178014 : CertTree := (.advance 0 3 t203857)
theorem t178014_ok : checkTreeNode 11 72 12 [4,7,1,0,6,10,9,0,3,2] [] [] t178014 = true := by
  dsimp only [t178014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203857_ok]
  decide +kernel
def t178013 : CertTree := (.advance 0 3 t203856)
theorem t178013_ok : checkTreeNode 11 72 12 [4,7,1,0,6,9,10,0,3,2] [] [] t178013 = true := by
  dsimp only [t178013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203856_ok]
  decide +kernel
def t178012 : CertTree := (.branch false t203853 [(1,t203854),(4,t203855)])
theorem t178012_ok : checkTreeNode 11 72 12 [4,0,1,6,0,10,9,8,3,2] [] [] t178012 = true := by
  dsimp only [t178012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203853_ok,t203854_ok,t203855_ok]
  decide +kernel
def t178011 : CertTree := (.branch false t203850 [(1,t203851),(4,t203852)])
theorem t178011_ok : checkTreeNode 11 72 12 [4,0,1,6,0,9,10,8,3,2] [] [] t178011 = true := by
  dsimp only [t178011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203850_ok,t203851_ok,t203852_ok]
  decide +kernel
def t178010 : CertTree := (.branch false t203847 [(1,t203848),(6,t203849)])
theorem t178010_ok : checkTreeNode 11 72 12 [4,0,1,6,10,9,0,8,3,2] [] [] t178010 = true := by
  dsimp only [t178010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203847_ok,t203848_ok,t203849_ok]
  decide +kernel
def t178009 : CertTree := (.branch false t203844 [(1,t203845),(6,t203846)])
theorem t178009_ok : checkTreeNode 11 72 12 [4,0,1,6,9,10,0,8,3,2] [] [] t178009 = true := by
  dsimp only [t178009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203844_ok,t203845_ok,t203846_ok]
  decide +kernel
def t178008 : CertTree := (.conflictDup 3 5 6 8)
theorem t178008_ok : checkTreeNode 11 72 12 [4,0,1,6,11,10,8,9,3,2] [] [] t178008 = true := by
  decide +kernel
def t178007 : CertTree := (.conflictDup 1 3 7 9)
theorem t178007_ok : checkTreeNode 11 72 12 [4,11,1,6,0,10,8,9,3,2] [] [] t178007 = true := by
  decide +kernel
def t178006 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178006_ok : checkTreeNode 11 72 12 [4,0,1,6,0,10,8,9,3,2] [11] [] t178006 = true := by
  decide +kernel
def t178005 : CertTree := (.conflictDup 2 5 6 8)
theorem t178005_ok : checkTreeNode 11 72 12 [4,0,1,6,11,9,8,10,3,2] [] [] t178005 = true := by
  decide +kernel
def t178004 : CertTree := (.conflictDup 0 2 7 10)
theorem t178004_ok : checkTreeNode 11 72 12 [4,11,1,6,0,9,8,10,3,2] [] [] t178004 = true := by
  decide +kernel
def t178003 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178003_ok : checkTreeNode 11 72 12 [4,0,1,6,0,9,8,10,3,2] [11] [] t178003 = true := by
  decide +kernel
def t178002 : CertTree := (.conflictDup 2 5 7 10)
theorem t178002_ok : checkTreeNode 11 72 12 [4,0,1,6,9,10,8,11,3,2] [] [] t178002 = true := by
  decide +kernel
def t178001 : CertTree := (.conflictDup 1 4 5 7)
theorem t178001_ok : checkTreeNode 11 72 12 [4,11,1,6,9,10,8,0,3,2] [] [] t178001 = true := by
  decide +kernel
def t178000 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178000_ok : checkTreeNode 11 72 12 [4,0,1,6,9,10,8,0,3,2] [11] [] t178000 = true := by
  decide +kernel
def t177999 : CertTree := (.conflictDup 4 6 6 8)
theorem t177999_ok : checkTreeNode 11 72 12 [4,0,1,6,11,8,10,9,3,2] [] [] t177999 = true := by
  decide +kernel
def t177998 : CertTree := (.conflictDup 1 3 7 9)
theorem t177998_ok : checkTreeNode 11 72 12 [4,11,1,6,0,8,10,9,3,2] [] [] t177998 = true := by
  decide +kernel
def t177997 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177997_ok : checkTreeNode 11 72 12 [4,0,1,6,0,8,10,9,3,2] [11] [] t177997 = true := by
  decide +kernel
def t177996 : CertTree := (.conflictDup 2 6 6 10)
theorem t177996_ok : checkTreeNode 11 72 12 [4,0,1,6,10,8,11,9,3,2] [] [] t177996 = true := by
  decide +kernel
def t177995 : CertTree := (.conflictDup 1 3 7 9)
theorem t177995_ok : checkTreeNode 11 72 12 [4,11,1,6,10,8,0,9,3,2] [] [] t177995 = true := by
  decide +kernel
def t177994 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t177994_ok : checkTreeNode 11 72 12 [4,0,1,6,10,8,0,9,3,2] [11] [] t177994 = true := by
  decide +kernel
def t177993 : CertTree := (.conflictDup 4 6 6 8)
theorem t177993_ok : checkTreeNode 11 72 12 [4,0,1,6,11,8,9,10,3,2] [] [] t177993 = true := by
  decide +kernel
def t177992 : CertTree := (.conflictDup 0 2 7 10)
theorem t177992_ok : checkTreeNode 11 72 12 [4,11,1,6,0,8,9,10,3,2] [] [] t177992 = true := by
  decide +kernel
def t177991 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177991_ok : checkTreeNode 11 72 12 [4,0,1,6,0,8,9,10,3,2] [11] [] t177991 = true := by
  decide +kernel
def t177990 : CertTree := (.conflictDup 2 5 7 10)
theorem t177990_ok : checkTreeNode 11 72 12 [4,0,1,6,9,8,10,11,3,2] [] [] t177990 = true := by
  decide +kernel
def t177989 : CertTree := (.conflictDup 1 4 5 7)
theorem t177989_ok : checkTreeNode 11 72 12 [4,11,1,6,9,8,10,0,3,2] [] [] t177989 = true := by
  decide +kernel
def t177988 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177988_ok : checkTreeNode 11 72 12 [4,0,1,6,9,8,10,0,3,2] [11] [] t177988 = true := by
  decide +kernel
def t177987 : CertTree := (.conflictDup 3 5 7 9)
theorem t177987_ok : checkTreeNode 11 72 12 [4,0,1,6,8,10,9,11,3,2] [] [] t177987 = true := by
  decide +kernel
def t177986 : CertTree := (.conflictDup 1 4 4 6)
theorem t177986_ok : checkTreeNode 11 72 12 [4,11,1,6,8,10,9,0,3,2] [] [] t177986 = true := by
  decide +kernel
def t177985 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177985_ok : checkTreeNode 11 72 12 [4,0,1,6,8,10,9,0,3,2] [11] [] t177985 = true := by
  decide +kernel
def t177984 : CertTree := (.conflictDup 3 5 7 9)
theorem t177984_ok : checkTreeNode 11 72 12 [4,0,1,6,8,9,10,11,3,2] [] [] t177984 = true := by
  decide +kernel
def t177983 : CertTree := (.conflictDup 0 2 2 5)
theorem t177983_ok : checkTreeNode 11 72 12 [4,11,1,6,8,9,10,0,3,2] [] [] t177983 = true := by
  decide +kernel
def t177982 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177982_ok : checkTreeNode 11 72 12 [4,0,1,6,8,9,10,0,3,2] [11] [] t177982 = true := by
  decide +kernel
def t177571 : CertTree := (.branch false t203541 [(1,t203542),(4,t203543),(6,t203544)])
theorem t177571_ok : checkTreeNode 11 72 12 [4,0,1,9,0,7,0,6,2,3] [] [] t177571 = true := by
  dsimp only [t177571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203541_ok,t203542_ok,t203543_ok,t203544_ok]
  decide +kernel
def t144062 : CertTree := (.branch false t178031 [(1,t178032),(5,t178033),(6,t178034)])
theorem t144062_ok : checkTreeNode 11 72 11 [4,0,1,8,6,0,0,7,3,2] [] [] t144062 = true := by
  dsimp only [t144062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178031_ok,t178032_ok,t178033_ok,t178034_ok]
  decide +kernel
def t144061 : CertTree := (.conflictDup 2 5 7 10)
theorem t144061_ok : checkTreeNode 11 72 11 [4,0,1,8,6,0,7,10,3,2] [] [] t144061 = true := by
  decide +kernel
def t144060 : CertTree := (.branch false t178028 [(1,t178029),(7,t178030)])
theorem t144060_ok : checkTreeNode 11 72 11 [4,0,1,8,6,10,7,0,3,2] [] [] t144060 = true := by
  dsimp only [t144060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178028_ok,t178029_ok,t178030_ok]
  decide +kernel
def t144059 : CertTree := (.conflictDup 0 2 3 5)
theorem t144059_ok : checkTreeNode 11 72 11 [4,10,1,8,6,0,7,0,3,2] [] [] t144059 = true := by
  decide +kernel
def t144058 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t144058_ok : checkTreeNode 11 72 11 [4,0,1,8,6,0,7,0,3,2] [10] [] t144058 = true := by
  decide +kernel
def t144057 : CertTree := (.conflictDup 0 3 7 9)
theorem t144057_ok : checkTreeNode 11 72 11 [4,8,1,0,6,0,7,10,3,2] [] [] t144057 = true := by
  decide +kernel
def t144056 : CertTree := (.branch false t178025 [(3,t178026),(7,t178027)])
theorem t144056_ok : checkTreeNode 11 72 11 [4,8,1,0,6,10,7,0,3,2] [] [] t144056 = true := by
  dsimp only [t144056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178025_ok,t178026_ok,t178027_ok]
  decide +kernel
def t144055 : CertTree := (.advance 2 4 t178024)
theorem t144055_ok : checkTreeNode 11 72 11 [4,8,1,10,6,0,7,0,3,2] [] [] t144055 = true := by
  dsimp only [t144055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178024_ok]
  decide +kernel
def t144054 : CertTree := (.dual 3 [(1,p 0x14840f18c5162106)] [])
theorem t144054_ok : checkTreeNode 11 72 11 [4,8,1,0,6,0,7,0,3,2] [10] [] t144054 = true := by
  decide +kernel
def t144053 : CertTree := (.conflictDup 2 5 6 8)
theorem t144053_ok : checkTreeNode 11 72 11 [4,0,1,10,6,7,8,9,3,2] [] [] t144053 = true := by
  decide +kernel
def t144052 : CertTree := (.conflictDup 0 2 7 10)
theorem t144052_ok : checkTreeNode 11 72 11 [4,10,1,0,6,7,8,9,3,2] [] [] t144052 = true := by
  decide +kernel
def t144051 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t144051_ok : checkTreeNode 11 72 11 [4,0,1,0,6,7,8,9,3,2] [10] [] t144051 = true := by
  decide +kernel
def t144050 : CertTree := (.conflictDup 2 5 7 10)
theorem t144050_ok : checkTreeNode 11 72 11 [4,0,1,8,6,7,0,10,3,2] [] [] t144050 = true := by
  decide +kernel
def t144049 : CertTree := (.branch false t178021 [(1,t178022),(7,t178023)])
theorem t144049_ok : checkTreeNode 11 72 11 [4,0,1,8,6,7,10,0,3,2] [] [] t144049 = true := by
  dsimp only [t144049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178021_ok,t178022_ok,t178023_ok]
  decide +kernel
def t144048 : CertTree := (.conflictDup 0 2 3 5)
theorem t144048_ok : checkTreeNode 11 72 11 [4,10,1,8,6,7,0,0,3,2] [] [] t144048 = true := by
  decide +kernel
def t144047 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t144047_ok : checkTreeNode 11 72 11 [4,0,1,8,6,7,0,0,3,2] [10] [] t144047 = true := by
  decide +kernel
def t144046 : CertTree := (.conflictDup 3 5 7 9)
theorem t144046_ok : checkTreeNode 11 72 11 [4,0,1,7,6,0,9,10,3,2] [] [] t144046 = true := by
  decide +kernel
def t144045 : CertTree := (.branch false t178018 [(1,t178019),(7,t178020)])
theorem t144045_ok : checkTreeNode 11 72 11 [4,0,1,7,6,10,9,0,3,2] [] [] t144045 = true := by
  dsimp only [t144045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178018_ok,t178019_ok,t178020_ok]
  decide +kernel
def t144044 : CertTree := (.conflictDup 0 2 2 5)
theorem t144044_ok : checkTreeNode 11 72 11 [4,10,1,7,6,0,9,0,3,2] [] [] t144044 = true := by
  decide +kernel
def t144043 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t144043_ok : checkTreeNode 11 72 11 [4,0,1,7,6,0,9,0,3,2] [10] [] t144043 = true := by
  decide +kernel
def t144042 : CertTree := (.conflictDup 4 6 7 10)
theorem t144042_ok : checkTreeNode 11 72 11 [4,0,1,7,6,9,0,10,3,2] [] [] t144042 = true := by
  decide +kernel
def t144041 : CertTree := (.branch false t178015 [(1,t178016),(7,t178017)])
theorem t144041_ok : checkTreeNode 11 72 11 [4,0,1,7,6,9,10,0,3,2] [] [] t144041 = true := by
  dsimp only [t144041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178015_ok,t178016_ok,t178017_ok]
  decide +kernel
def t144040 : CertTree := (.conflictDup 0 3 4 6)
theorem t144040_ok : checkTreeNode 11 72 11 [4,10,1,7,6,9,0,0,3,2] [] [] t144040 = true := by
  decide +kernel
def t144039 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t144039_ok : checkTreeNode 11 72 11 [4,0,1,7,6,9,0,0,3,2] [10] [] t144039 = true := by
  decide +kernel
def t144038 : CertTree := (.dual 2 [(1,p 0x18c6122106),(1,p 0x318c)] [])
theorem t144038_ok : checkTreeNode 11 72 11 [4,7,1,0,6,0,9,10,3,2] [] [] t144038 = true := by
  decide +kernel
def t144037 : CertTree := (.advance 0 2 t178014)
theorem t144037_ok : checkTreeNode 11 72 11 [4,7,1,0,6,10,9,0,3,2] [] [] t144037 = true := by
  dsimp only [t144037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178014_ok]
  decide +kernel
def t144036 : CertTree := (.conflictDup 0 2 2 4)
theorem t144036_ok : checkTreeNode 11 72 11 [4,7,1,10,6,0,9,0,3,2] [] [] t144036 = true := by
  decide +kernel
def t144035 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144035_ok : checkTreeNode 11 72 11 [4,7,1,0,6,0,9,0,3,2] [10] [] t144035 = true := by
  decide +kernel
def t144034 : CertTree := (.conflictDup 4 6 7 10)
theorem t144034_ok : checkTreeNode 11 72 11 [4,7,1,0,6,9,0,10,3,2] [] [] t144034 = true := by
  decide +kernel
def t144033 : CertTree := (.advance 0 2 t178013)
theorem t144033_ok : checkTreeNode 11 72 11 [4,7,1,0,6,9,10,0,3,2] [] [] t144033 = true := by
  dsimp only [t144033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178013_ok]
  decide +kernel
def t144032 : CertTree := (.conflictDup 0 2 2 4)
theorem t144032_ok : checkTreeNode 11 72 11 [4,7,1,10,6,9,0,0,3,2] [] [] t144032 = true := by
  decide +kernel
def t144031 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t144031_ok : checkTreeNode 11 72 11 [4,7,1,0,6,9,0,0,3,2] [10] [] t144031 = true := by
  decide +kernel
def t144030 : CertTree := (.advance 7 9 t178012)
theorem t144030_ok : checkTreeNode 11 72 11 [4,0,1,6,0,10,9,8,3,2] [] [] t144030 = true := by
  dsimp only [t144030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178012_ok]
  decide +kernel
def t144029 : CertTree := (.conflictDup 2 5 6 8)
theorem t144029_ok : checkTreeNode 11 72 11 [4,0,1,6,10,0,9,8,3,2] [] [] t144029 = true := by
  decide +kernel
def t144028 : CertTree := (.conflictDup 1 3 7 9)
theorem t144028_ok : checkTreeNode 11 72 11 [4,10,1,6,0,0,9,8,3,2] [] [] t144028 = true := by
  decide +kernel
def t144027 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t144027_ok : checkTreeNode 11 72 11 [4,0,1,6,0,0,9,8,3,2] [10] [] t144027 = true := by
  decide +kernel
def t144026 : CertTree := (.advance 7 9 t178011)
theorem t144026_ok : checkTreeNode 11 72 11 [4,0,1,6,0,9,10,8,3,2] [] [] t144026 = true := by
  dsimp only [t144026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178011_ok]
  decide +kernel
def t144025 : CertTree := (.advance 7 9 t178010)
theorem t144025_ok : checkTreeNode 11 72 11 [4,0,1,6,10,9,0,8,3,2] [] [] t144025 = true := by
  dsimp only [t144025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178010_ok]
  decide +kernel
def t144024 : CertTree := (.conflictDup 1 3 7 9)
theorem t144024_ok : checkTreeNode 11 72 11 [4,10,1,6,0,9,0,8,3,2] [] [] t144024 = true := by
  decide +kernel
def t144023 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t144023_ok : checkTreeNode 11 72 11 [4,0,1,6,0,9,0,8,3,2] [10] [] t144023 = true := by
  decide +kernel
def t144022 : CertTree := (.dual 5 [(1,p 0xf18c5121882),(2,p 0x318c)] [])
theorem t144022_ok : checkTreeNode 11 72 11 [4,0,1,6,9,0,10,8,3,2] [] [] t144022 = true := by
  decide +kernel
def t144021 : CertTree := (.advance 7 9 t178009)
theorem t144021_ok : checkTreeNode 11 72 11 [4,0,1,6,9,10,0,8,3,2] [] [] t144021 = true := by
  dsimp only [t144021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178009_ok]
  decide +kernel
def t144020 : CertTree := (.conflictDup 1 3 7 9)
theorem t144020_ok : checkTreeNode 11 72 11 [4,10,1,6,9,0,0,8,3,2] [] [] t144020 = true := by
  decide +kernel
def t144019 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t144019_ok : checkTreeNode 11 72 11 [4,0,1,6,9,0,0,8,3,2] [10] [] t144019 = true := by
  decide +kernel
def t144018 : CertTree := (.branch false t178006 [(1,t178007),(4,t178008)])
theorem t144018_ok : checkTreeNode 11 72 11 [4,0,1,6,0,10,8,9,3,2] [] [] t144018 = true := by
  dsimp only [t144018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178006_ok,t178007_ok,t178008_ok]
  decide +kernel
def t144017 : CertTree := (.conflictDup 2 5 6 8)
theorem t144017_ok : checkTreeNode 11 72 11 [4,0,1,6,10,0,8,9,3,2] [] [] t144017 = true := by
  decide +kernel
def t144016 : CertTree := (.conflictDup 0 2 7 10)
theorem t144016_ok : checkTreeNode 11 72 11 [4,10,1,6,0,0,8,9,3,2] [] [] t144016 = true := by
  decide +kernel
def t144015 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t144015_ok : checkTreeNode 11 72 11 [4,0,1,6,0,0,8,9,3,2] [10] [] t144015 = true := by
  decide +kernel
def t144014 : CertTree := (.branch false t178003 [(1,t178004),(4,t178005)])
theorem t144014_ok : checkTreeNode 11 72 11 [4,0,1,6,0,9,8,10,3,2] [] [] t144014 = true := by
  dsimp only [t144014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178003_ok,t178004_ok,t178005_ok]
  decide +kernel
def t144013 : CertTree := (.conflictDup 2 5 5 7)
theorem t144013_ok : checkTreeNode 11 72 11 [4,0,1,6,10,9,8,0,3,2] [] [] t144013 = true := by
  decide +kernel
def t144012 : CertTree := (.conflictDup 1 4 5 7)
theorem t144012_ok : checkTreeNode 11 72 11 [4,10,1,6,0,9,8,0,3,2] [] [] t144012 = true := by
  decide +kernel
def t144011 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144011_ok : checkTreeNode 11 72 11 [4,0,1,6,0,9,8,0,3,2] [10] [] t144011 = true := by
  decide +kernel
def t144010 : CertTree := (.conflictDup 3 5 7 10)
theorem t144010_ok : checkTreeNode 11 72 11 [4,0,1,6,9,0,8,10,3,2] [] [] t144010 = true := by
  decide +kernel
def t144009 : CertTree := (.branch false t178000 [(1,t178001),(7,t178002)])
theorem t144009_ok : checkTreeNode 11 72 11 [4,0,1,6,9,10,8,0,3,2] [] [] t144009 = true := by
  dsimp only [t144009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178000_ok,t178001_ok,t178002_ok]
  decide +kernel
def t144008 : CertTree := (.conflictDup 0 3 3 5)
theorem t144008_ok : checkTreeNode 11 72 11 [4,10,1,6,9,0,8,0,3,2] [] [] t144008 = true := by
  decide +kernel
def t144007 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t144007_ok : checkTreeNode 11 72 11 [4,0,1,6,9,0,8,0,3,2] [10] [] t144007 = true := by
  decide +kernel
def t144006 : CertTree := (.branch false t177997 [(1,t177998),(4,t177999)])
theorem t144006_ok : checkTreeNode 11 72 11 [4,0,1,6,0,8,10,9,3,2] [] [] t144006 = true := by
  dsimp only [t144006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177997_ok,t177998_ok,t177999_ok]
  decide +kernel
def t144005 : CertTree := (.branch false t177994 [(1,t177995),(6,t177996)])
theorem t144005_ok : checkTreeNode 11 72 11 [4,0,1,6,10,8,0,9,3,2] [] [] t144005 = true := by
  dsimp only [t144005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177994_ok,t177995_ok,t177996_ok]
  decide +kernel
def t144004 : CertTree := (.conflictDup 0 2 7 10)
theorem t144004_ok : checkTreeNode 11 72 11 [4,10,1,6,0,8,0,9,3,2] [] [] t144004 = true := by
  decide +kernel
def t144003 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t144003_ok : checkTreeNode 11 72 11 [4,0,1,6,0,8,0,9,3,2] [10] [] t144003 = true := by
  decide +kernel
def t144002 : CertTree := (.branch false t177991 [(1,t177992),(4,t177993)])
theorem t144002_ok : checkTreeNode 11 72 11 [4,0,1,6,0,8,9,10,3,2] [] [] t144002 = true := by
  dsimp only [t144002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177991_ok,t177992_ok,t177993_ok]
  decide +kernel
def t144001 : CertTree := (.conflictDup 2 5 5 7)
theorem t144001_ok : checkTreeNode 11 72 11 [4,0,1,6,10,8,9,0,3,2] [] [] t144001 = true := by
  decide +kernel
def t144000 : CertTree := (.conflictDup 1 4 5 7)
theorem t144000_ok : checkTreeNode 11 72 11 [4,10,1,6,0,8,9,0,3,2] [] [] t144000 = true := by
  decide +kernel
def t143999 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143999_ok : checkTreeNode 11 72 11 [4,0,1,6,0,8,9,0,3,2] [10] [] t143999 = true := by
  decide +kernel
def t143998 : CertTree := (.conflictDup 3 5 7 10)
theorem t143998_ok : checkTreeNode 11 72 11 [4,0,1,6,9,8,0,10,3,2] [] [] t143998 = true := by
  decide +kernel
def t143997 : CertTree := (.branch false t177988 [(1,t177989),(7,t177990)])
theorem t143997_ok : checkTreeNode 11 72 11 [4,0,1,6,9,8,10,0,3,2] [] [] t143997 = true := by
  dsimp only [t143997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177988_ok,t177989_ok,t177990_ok]
  decide +kernel
def t143996 : CertTree := (.conflictDup 1 4 4 6)
theorem t143996_ok : checkTreeNode 11 72 11 [4,10,1,6,9,8,0,0,3,2] [] [] t143996 = true := by
  decide +kernel
def t143995 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143995_ok : checkTreeNode 11 72 11 [4,0,1,6,9,8,0,0,3,2] [10] [] t143995 = true := by
  decide +kernel
def t143994 : CertTree := (.conflictDup 2 5 7 10)
theorem t143994_ok : checkTreeNode 11 72 11 [4,0,1,6,8,0,9,10,3,2] [] [] t143994 = true := by
  decide +kernel
def t143993 : CertTree := (.branch false t177985 [(1,t177986),(7,t177987)])
theorem t143993_ok : checkTreeNode 11 72 11 [4,0,1,6,8,10,9,0,3,2] [] [] t143993 = true := by
  dsimp only [t143993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177985_ok,t177986_ok,t177987_ok]
  decide +kernel
def t143992 : CertTree := (.conflictDup 0 2 3 5)
theorem t143992_ok : checkTreeNode 11 72 11 [4,10,1,6,8,0,9,0,3,2] [] [] t143992 = true := by
  decide +kernel
def t143991 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143991_ok : checkTreeNode 11 72 11 [4,0,1,6,8,0,9,0,3,2] [10] [] t143991 = true := by
  decide +kernel
def t143990 : CertTree := (.conflictDup 2 5 7 10)
theorem t143990_ok : checkTreeNode 11 72 11 [4,0,1,6,8,9,0,10,3,2] [] [] t143990 = true := by
  decide +kernel
def t143989 : CertTree := (.branch false t177982 [(1,t177983),(7,t177984)])
theorem t143989_ok : checkTreeNode 11 72 11 [4,0,1,6,8,9,10,0,3,2] [] [] t143989 = true := by
  dsimp only [t143989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177982_ok,t177983_ok,t177984_ok]
  decide +kernel
def t143988 : CertTree := (.conflictDup 1 4 4 6)
theorem t143988_ok : checkTreeNode 11 72 11 [4,10,1,6,8,9,0,0,3,2] [] [] t143988 = true := by
  decide +kernel
def t143987 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143987_ok : checkTreeNode 11 72 11 [4,0,1,6,8,9,0,0,3,2] [10] [] t143987 = true := by
  decide +kernel
def t143422 : CertTree := (.conflictDup 4 6 6 8)
theorem t143422_ok : checkTreeNode 11 72 11 [4,0,1,0,9,7,10,6,2,3] [] [] t143422 = true := by
  decide +kernel
def t143421 : CertTree := (.conflictDup 2 4 7 10)
theorem t143421_ok : checkTreeNode 11 72 11 [4,0,1,10,9,7,0,6,2,3] [] [] t143421 = true := by
  decide +kernel
def t143420 : CertTree := (.conflictDup 1 3 7 10)
theorem t143420_ok : checkTreeNode 11 72 11 [4,10,1,0,9,7,0,6,2,3] [] [] t143420 = true := by
  decide +kernel
def t143419 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143419_ok : checkTreeNode 11 72 11 [4,0,1,0,9,7,0,6,2,3] [10] [] t143419 = true := by
  decide +kernel
def t143418 : CertTree := (.advance 7 10 t177571)
theorem t143418_ok : checkTreeNode 11 72 11 [4,0,1,9,0,7,0,6,2,3] [] [] t143418 = true := by
  dsimp only [t143418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177571_ok]
  decide +kernel
def t143417 : CertTree := (.conflictDup 4 6 6 8)
theorem t143417_ok : checkTreeNode 11 72 11 [4,0,1,0,7,9,10,6,2,3] [] [] t143417 = true := by
  decide +kernel
def t143416 : CertTree := (.conflictDup 2 4 7 10)
theorem t143416_ok : checkTreeNode 11 72 11 [4,0,1,10,7,9,0,6,2,3] [] [] t143416 = true := by
  decide +kernel
def t143415 : CertTree := (.conflictDup 1 3 7 10)
theorem t143415_ok : checkTreeNode 11 72 11 [4,10,1,0,7,9,0,6,2,3] [] [] t143415 = true := by
  decide +kernel
def t143414 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143414_ok : checkTreeNode 11 72 11 [4,0,1,0,7,9,0,6,2,3] [10] [] t143414 = true := by
  decide +kernel
def t104666 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104666_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,9,7,3,2] [] [] t104666 = true := by
  decide +kernel
def t104665 : CertTree := (.conflictDup 2 4 7 9)
theorem t104665_ok : checkTreeNode 11 72 10 [4,0,1,9,6,8,0,7,3,2] [] [] t104665 = true := by
  decide +kernel
def t104664 : CertTree := (.conflictDup 1 3 7 9)
theorem t104664_ok : checkTreeNode 11 72 10 [4,9,1,0,6,8,0,7,3,2] [] [] t104664 = true := by
  decide +kernel
def t104663 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104663_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,0,7,3,2] [9] [] t104663 = true := by
  decide +kernel
def t104662 : CertTree := (.advance 7 9 t144062)
theorem t104662_ok : checkTreeNode 11 72 10 [4,0,1,8,6,0,0,7,3,2] [] [] t104662 = true := by
  dsimp only [t104662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144062_ok]
  decide +kernel
def t104661 : CertTree := (.conflictDup 4 6 7 10)
theorem t104661_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,7,9,3,2] [] [] t104661 = true := by
  decide +kernel
def t104660 : CertTree := (.conflictDup 3 5 5 7)
theorem t104660_ok : checkTreeNode 11 72 10 [4,0,1,9,6,8,7,0,3,2] [] [] t104660 = true := by
  decide +kernel
def t104659 : CertTree := (.conflictDup 0 3 4 6)
theorem t104659_ok : checkTreeNode 11 72 10 [4,9,1,0,6,8,7,0,3,2] [] [] t104659 = true := by
  decide +kernel
def t104658 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104658_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,7,0,3,2] [9] [] t104658 = true := by
  decide +kernel
def t104657 : CertTree := (.branch false t144058 [(1,t144059),(5,t144060),(7,t144061)])
theorem t104657_ok : checkTreeNode 11 72 10 [4,0,1,8,6,0,7,0,3,2] [] [] t104657 = true := by
  dsimp only [t104657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144058_ok,t144059_ok,t144060_ok,t144061_ok]
  decide +kernel
def t104656 : CertTree := (.branch false t144054 [(3,t144055),(5,t144056),(7,t144057)])
theorem t104656_ok : checkTreeNode 11 72 10 [4,8,1,0,6,0,7,0,3,2] [] [] t104656 = true := by
  dsimp only [t104656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144054_ok,t144055_ok,t144056_ok,t144057_ok]
  decide +kernel
def t104655 : CertTree := (.branch false t144051 [(1,t144052),(3,t144053)])
theorem t104655_ok : checkTreeNode 11 72 10 [4,0,1,0,6,7,8,9,3,2] [] [] t104655 = true := by
  dsimp only [t104655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144051_ok,t144052_ok,t144053_ok]
  decide +kernel
def t104654 : CertTree := (.conflictDup 3 5 5 7)
theorem t104654_ok : checkTreeNode 11 72 10 [4,0,1,9,6,7,8,0,3,2] [] [] t104654 = true := by
  decide +kernel
def t104653 : CertTree := (.conflictDup 0 2 4 6)
theorem t104653_ok : checkTreeNode 11 72 10 [4,9,1,0,6,7,8,0,3,2] [] [] t104653 = true := by
  decide +kernel
def t104652 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104652_ok : checkTreeNode 11 72 10 [4,0,1,0,6,7,8,0,3,2] [9] [] t104652 = true := by
  decide +kernel
def t104651 : CertTree := (.branch false t144047 [(1,t144048),(6,t144049),(7,t144050)])
theorem t104651_ok : checkTreeNode 11 72 10 [4,0,1,8,6,7,0,0,3,2] [] [] t104651 = true := by
  dsimp only [t104651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144047_ok,t144048_ok,t144049_ok,t144050_ok]
  decide +kernel
def t104650 : CertTree := (.conflictDup 2 5 7 10)
theorem t104650_ok : checkTreeNode 11 72 10 [4,0,1,7,6,0,0,9,3,2] [] [] t104650 = true := by
  decide +kernel
def t104649 : CertTree := (.branch false t144043 [(1,t144044),(5,t144045),(7,t144046)])
theorem t104649_ok : checkTreeNode 11 72 10 [4,0,1,7,6,0,9,0,3,2] [] [] t104649 = true := by
  dsimp only [t104649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144043_ok,t144044_ok,t144045_ok,t144046_ok]
  decide +kernel
def t104648 : CertTree := (.branch false t144039 [(1,t144040),(6,t144041),(7,t144042)])
theorem t104648_ok : checkTreeNode 11 72 10 [4,0,1,7,6,9,0,0,3,2] [] [] t104648 = true := by
  dsimp only [t104648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144039_ok,t144040_ok,t144041_ok,t144042_ok]
  decide +kernel
def t104647 : CertTree := (.conflictDup 0 2 3 5)
theorem t104647_ok : checkTreeNode 11 72 10 [4,9,1,7,6,0,0,0,3,2] [] [] t104647 = true := by
  decide +kernel
def t104646 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t104646_ok : checkTreeNode 11 72 10 [4,0,1,7,6,0,0,0,3,2] [9] [] t104646 = true := by
  decide +kernel
def t104645 : CertTree := (.conflictDup 0 3 7 9)
theorem t104645_ok : checkTreeNode 11 72 10 [4,7,1,0,6,0,0,9,3,2] [] [] t104645 = true := by
  decide +kernel
def t104644 : CertTree := (.branch false t144035 [(3,t144036),(5,t144037),(7,t144038)])
theorem t104644_ok : checkTreeNode 11 72 10 [4,7,1,0,6,0,9,0,3,2] [] [] t104644 = true := by
  dsimp only [t104644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144035_ok,t144036_ok,t144037_ok,t144038_ok]
  decide +kernel
def t104643 : CertTree := (.branch false t144031 [(3,t144032),(6,t144033),(7,t144034)])
theorem t104643_ok : checkTreeNode 11 72 10 [4,7,1,0,6,9,0,0,3,2] [] [] t104643 = true := by
  dsimp only [t104643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144031_ok,t144032_ok,t144033_ok,t144034_ok]
  decide +kernel
def t104642 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t104642_ok : checkTreeNode 11 72 10 [4,7,1,9,6,0,0,0,3,2] [] [] t104642 = true := by
  decide +kernel
def t104641 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t104641_ok : checkTreeNode 11 72 10 [4,7,1,0,6,0,0,0,3,2] [9] [] t104641 = true := by
  decide +kernel
def t104640 : CertTree := (.branch false t144027 [(1,t144028),(4,t144029),(5,t144030)])
theorem t104640_ok : checkTreeNode 11 72 10 [4,0,1,6,0,0,9,8,3,2] [] [] t104640 = true := by
  dsimp only [t104640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144027_ok,t144028_ok,t144029_ok,t144030_ok]
  decide +kernel
def t104639 : CertTree := (.branch false t144023 [(1,t144024),(4,t144025),(6,t144026)])
theorem t104639_ok : checkTreeNode 11 72 10 [4,0,1,6,0,9,0,8,3,2] [] [] t104639 = true := by
  dsimp only [t104639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144023_ok,t144024_ok,t144025_ok,t144026_ok]
  decide +kernel
def t104638 : CertTree := (.branch false t144019 [(1,t144020),(5,t144021),(6,t144022)])
theorem t104638_ok : checkTreeNode 11 72 10 [4,0,1,6,9,0,0,8,3,2] [] [] t104638 = true := by
  dsimp only [t104638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144019_ok,t144020_ok,t144021_ok,t144022_ok]
  decide +kernel
def t104637 : CertTree := (.conflictDup 0 2 7 10)
theorem t104637_ok : checkTreeNode 11 72 10 [4,9,1,6,0,0,0,8,3,2] [] [] t104637 = true := by
  decide +kernel
def t104636 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t104636_ok : checkTreeNode 11 72 10 [4,0,1,6,0,0,0,8,3,2] [9] [] t104636 = true := by
  decide +kernel
def t104635 : CertTree := (.branch false t144015 [(1,t144016),(4,t144017),(5,t144018)])
theorem t104635_ok : checkTreeNode 11 72 10 [4,0,1,6,0,0,8,9,3,2] [] [] t104635 = true := by
  dsimp only [t104635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144015_ok,t144016_ok,t144017_ok,t144018_ok]
  decide +kernel
def t104634 : CertTree := (.branch false t144011 [(1,t144012),(4,t144013),(7,t144014)])
theorem t104634_ok : checkTreeNode 11 72 10 [4,0,1,6,0,9,8,0,3,2] [] [] t104634 = true := by
  dsimp only [t104634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144011_ok,t144012_ok,t144013_ok,t144014_ok]
  decide +kernel
def t104633 : CertTree := (.branch false t144007 [(1,t144008),(5,t144009),(7,t144010)])
theorem t104633_ok : checkTreeNode 11 72 10 [4,0,1,6,9,0,8,0,3,2] [] [] t104633 = true := by
  dsimp only [t104633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144007_ok,t144008_ok,t144009_ok,t144010_ok]
  decide +kernel
def t104632 : CertTree := (.dual 5 [(1,p 0xa92838f3452902946),(1,p 0x1a294a),(1,p 0x318c)] [])
theorem t104632_ok : checkTreeNode 11 72 10 [4,9,1,6,0,0,8,0,3,2] [] [] t104632 = true := by
  decide +kernel
def t104631 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104631_ok : checkTreeNode 11 72 10 [4,0,1,6,0,0,8,0,3,2] [9] [] t104631 = true := by
  decide +kernel
def t104630 : CertTree := (.branch false t144003 [(1,t144004),(4,t144005),(6,t144006)])
theorem t104630_ok : checkTreeNode 11 72 10 [4,0,1,6,0,8,0,9,3,2] [] [] t104630 = true := by
  dsimp only [t104630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144003_ok,t144004_ok,t144005_ok,t144006_ok]
  decide +kernel
def t104629 : CertTree := (.branch false t143999 [(1,t144000),(4,t144001),(7,t144002)])
theorem t104629_ok : checkTreeNode 11 72 10 [4,0,1,6,0,8,9,0,3,2] [] [] t104629 = true := by
  dsimp only [t104629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143999_ok,t144000_ok,t144001_ok,t144002_ok]
  decide +kernel
def t104628 : CertTree := (.branch false t143995 [(1,t143996),(6,t143997),(7,t143998)])
theorem t104628_ok : checkTreeNode 11 72 10 [4,0,1,6,9,8,0,0,3,2] [] [] t104628 = true := by
  dsimp only [t104628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143995_ok,t143996_ok,t143997_ok,t143998_ok]
  decide +kernel
def t104627 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t104627_ok : checkTreeNode 11 72 10 [4,9,1,6,0,8,0,0,3,2] [] [] t104627 = true := by
  decide +kernel
def t104626 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104626_ok : checkTreeNode 11 72 10 [4,0,1,6,0,8,0,0,3,2] [9] [] t104626 = true := by
  decide +kernel
def t104625 : CertTree := (.conflictDup 3 5 7 10)
theorem t104625_ok : checkTreeNode 11 72 10 [4,0,1,6,8,0,0,9,3,2] [] [] t104625 = true := by
  decide +kernel
def t104624 : CertTree := (.branch false t143991 [(1,t143992),(5,t143993),(7,t143994)])
theorem t104624_ok : checkTreeNode 11 72 10 [4,0,1,6,8,0,9,0,3,2] [] [] t104624 = true := by
  dsimp only [t104624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143991_ok,t143992_ok,t143993_ok,t143994_ok]
  decide +kernel
def t104623 : CertTree := (.branch false t143987 [(1,t143988),(6,t143989),(7,t143990)])
theorem t104623_ok : checkTreeNode 11 72 10 [4,0,1,6,8,9,0,0,3,2] [] [] t104623 = true := by
  dsimp only [t104623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143987_ok,t143988_ok,t143989_ok,t143990_ok]
  decide +kernel
def t104622 : CertTree := (.conflictDup 0 3 3 5)
theorem t104622_ok : checkTreeNode 11 72 10 [4,9,1,6,8,0,0,0,3,2] [] [] t104622 = true := by
  decide +kernel
def t104621 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t104621_ok : checkTreeNode 11 72 10 [4,0,1,6,8,0,0,0,3,2] [9] [] t104621 = true := by
  decide +kernel
def t104023 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t104023_ok : checkTreeNode 11 72 10 [4,0,1,0,0,7,9,6,2,3] [] [] t104023 = true := by
  decide +kernel
def t104022 : CertTree := (.branch false t143419 [(1,t143420),(3,t143421),(6,t143422)])
theorem t104022_ok : checkTreeNode 11 72 10 [4,0,1,0,9,7,0,6,2,3] [] [] t104022 = true := by
  dsimp only [t104022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143419_ok,t143420_ok,t143421_ok,t143422_ok]
  decide +kernel
def t104021 : CertTree := (.advance 2 4 t143418)
theorem t104021_ok : checkTreeNode 11 72 10 [4,0,1,9,0,7,0,6,2,3] [] [] t104021 = true := by
  dsimp only [t104021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143418_ok]
  decide +kernel
def t104020 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t104020_ok : checkTreeNode 11 72 10 [4,9,1,0,0,7,0,6,2,3] [] [] t104020 = true := by
  decide +kernel
def t104019 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t104019_ok : checkTreeNode 11 72 10 [4,0,1,0,0,7,0,6,2,3] [9] [] t104019 = true := by
  decide +kernel
def t104018 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t104018_ok : checkTreeNode 11 72 10 [4,0,1,0,7,0,9,6,2,3] [] [] t104018 = true := by
  decide +kernel
def t104017 : CertTree := (.branch false t143414 [(1,t143415),(3,t143416),(6,t143417)])
theorem t104017_ok : checkTreeNode 11 72 10 [4,0,1,0,7,9,0,6,2,3] [] [] t104017 = true := by
  dsimp only [t104017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143414_ok,t143415_ok,t143416_ok,t143417_ok]
  decide +kernel
def t104016 : CertTree := (.dual 5 [(1,p 0x54f18c5121882),(2,p 0x318c)] [])
theorem t104016_ok : checkTreeNode 11 72 10 [4,0,1,9,7,0,0,6,2,3] [] [] t104016 = true := by
  decide +kernel
def t104015 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t104015_ok : checkTreeNode 11 72 10 [4,9,1,0,7,0,0,6,2,3] [] [] t104015 = true := by
  decide +kernel
def t104014 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t104014_ok : checkTreeNode 11 72 10 [4,0,1,0,7,0,0,6,2,3] [9] [] t104014 = true := by
  decide +kernel
def t65776 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65776_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,8,7,3,2] [] [] t65776 = true := by
  decide +kernel
def t65775 : CertTree := (.branch false t104663 [(1,t104664),(3,t104665),(6,t104666)])
theorem t65775_ok : checkTreeNode 11 72 9 [4,0,1,0,6,8,0,7,3,2] [] [] t65775 = true := by
  dsimp only [t65775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104663_ok,t104664_ok,t104665_ok,t104666_ok]
  decide +kernel
def t65774 : CertTree := (.advance 2 4 t104662)
theorem t65774_ok : checkTreeNode 11 72 9 [4,0,1,8,6,0,0,7,3,2] [] [] t65774 = true := by
  dsimp only [t65774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104662_ok]
  decide +kernel
def t65773 : CertTree := (.conflictDup 0 2 7 10)
theorem t65773_ok : checkTreeNode 11 72 9 [4,8,1,0,6,0,0,7,3,2] [] [] t65773 = true := by
  decide +kernel
def t65772 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65772_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,0,7,3,2] [8] [] t65772 = true := by
  decide +kernel
def t65771 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t65771_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,7,8,3,2] [] [] t65771 = true := by
  decide +kernel
def t65770 : CertTree := (.branch false t104658 [(1,t104659),(3,t104660),(7,t104661)])
theorem t65770_ok : checkTreeNode 11 72 9 [4,0,1,0,6,8,7,0,3,2] [] [] t65770 = true := by
  dsimp only [t65770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104658_ok,t104659_ok,t104660_ok,t104661_ok]
  decide +kernel
def t65769 : CertTree := (.advance 2 4 t104657)
theorem t65769_ok : checkTreeNode 11 72 9 [4,0,1,8,6,0,7,0,3,2] [] [] t65769 = true := by
  dsimp only [t65769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104657_ok]
  decide +kernel
def t65768 : CertTree := (.advance 1 3 t104656)
theorem t65768_ok : checkTreeNode 11 72 9 [4,8,1,0,6,0,7,0,3,2] [] [] t65768 = true := by
  dsimp only [t65768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104656_ok]
  decide +kernel
def t65767 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65767_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,7,0,3,2] [8] [] t65767 = true := by
  decide +kernel
def t65766 : CertTree := (.conflictDup 4 6 7 10)
theorem t65766_ok : checkTreeNode 11 72 9 [4,0,1,0,6,7,0,8,3,2] [] [] t65766 = true := by
  decide +kernel
def t65765 : CertTree := (.branch false t104652 [(1,t104653),(3,t104654),(7,t104655)])
theorem t65765_ok : checkTreeNode 11 72 9 [4,0,1,0,6,7,8,0,3,2] [] [] t65765 = true := by
  dsimp only [t65765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104652_ok,t104653_ok,t104654_ok,t104655_ok]
  decide +kernel
def t65764 : CertTree := (.advance 2 4 t104651)
theorem t65764_ok : checkTreeNode 11 72 9 [4,0,1,8,6,7,0,0,3,2] [] [] t65764 = true := by
  dsimp only [t65764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104651_ok]
  decide +kernel
def t65763 : CertTree := (.conflictDup 0 3 4 6)
theorem t65763_ok : checkTreeNode 11 72 9 [4,8,1,0,6,7,0,0,3,2] [] [] t65763 = true := by
  decide +kernel
def t65762 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65762_ok : checkTreeNode 11 72 9 [4,0,1,0,6,7,0,0,3,2] [8] [] t65762 = true := by
  decide +kernel
def t65761 : CertTree := (.branch false t104646 [(1,t104647),(5,t104648),(6,t104649),(7,t104650)])
theorem t65761_ok : checkTreeNode 11 72 9 [4,0,1,7,6,0,0,0,3,2] [] [] t65761 = true := by
  dsimp only [t65761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104646_ok,t104647_ok,t104648_ok,t104649_ok,t104650_ok]
  decide +kernel
def t65760 : CertTree := (.branch false t104641 [(3,t104642),(5,t104643),(6,t104644),(7,t104645)])
theorem t65760_ok : checkTreeNode 11 72 9 [4,7,1,0,6,0,0,0,3,2] [] [] t65760 = true := by
  dsimp only [t65760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104641_ok,t104642_ok,t104643_ok,t104644_ok,t104645_ok]
  decide +kernel
def t65759 : CertTree := (.branch false t104636 [(1,t104637),(4,t104638),(5,t104639),(6,t104640)])
theorem t65759_ok : checkTreeNode 11 72 9 [4,0,1,6,0,0,0,8,3,2] [] [] t65759 = true := by
  dsimp only [t65759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104636_ok,t104637_ok,t104638_ok,t104639_ok,t104640_ok]
  decide +kernel
def t65758 : CertTree := (.branch false t104631 [(1,t104632),(4,t104633),(5,t104634),(7,t104635)])
theorem t65758_ok : checkTreeNode 11 72 9 [4,0,1,6,0,0,8,0,3,2] [] [] t65758 = true := by
  dsimp only [t65758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104631_ok,t104632_ok,t104633_ok,t104634_ok,t104635_ok]
  decide +kernel
def t65757 : CertTree := (.branch false t104626 [(1,t104627),(4,t104628),(6,t104629),(7,t104630)])
theorem t65757_ok : checkTreeNode 11 72 9 [4,0,1,6,0,8,0,0,3,2] [] [] t65757 = true := by
  dsimp only [t65757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104626_ok,t104627_ok,t104628_ok,t104629_ok,t104630_ok]
  decide +kernel
def t65756 : CertTree := (.branch false t104621 [(1,t104622),(5,t104623),(6,t104624),(7,t104625)])
theorem t65756_ok : checkTreeNode 11 72 9 [4,0,1,6,8,0,0,0,3,2] [] [] t65756 = true := by
  dsimp only [t65756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104621_ok,t104622_ok,t104623_ok,t104624_ok,t104625_ok]
  decide +kernel
def t65755 : CertTree := (.dual 5 [(1,p 0xaa279a2948),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t65755_ok : checkTreeNode 11 72 9 [4,8,1,6,0,0,0,0,3,2] [] [] t65755 = true := by
  decide +kernel
def t65754 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t65754_ok : checkTreeNode 11 72 9 [4,0,1,6,0,0,0,0,3,2] [8] [] t65754 = true := by
  decide +kernel
def t64970 : CertTree := (.branch false t104019 [(1,t104020),(3,t104021),(4,t104022),(6,t104023)])
theorem t64970_ok : checkTreeNode 11 72 9 [4,0,1,0,0,7,0,6,2,3] [] [] t64970 = true := by
  dsimp only [t64970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104019_ok,t104020_ok,t104021_ok,t104022_ok,t104023_ok]
  decide +kernel
def t64969 : CertTree := (.branch false t104014 [(1,t104015),(3,t104016),(5,t104017),(6,t104018)])
theorem t64969_ok : checkTreeNode 11 72 9 [4,0,1,0,7,0,0,6,2,3] [] [] t64969 = true := by
  dsimp only [t64969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104014_ok,t104015_ok,t104016_ok,t104017_ok,t104018_ok]
  decide +kernel
def t34778 : CertTree := (.branch false t65772 [(1,t65773),(3,t65774),(5,t65775),(6,t65776)])
theorem t34778_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,0,7,3,2] [] [] t34778 = true := by
  dsimp only [t34778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65772_ok,t65773_ok,t65774_ok,t65775_ok,t65776_ok]
  decide +kernel
def t34777 : CertTree := (.branch false t65767 [(1,t65768),(3,t65769),(5,t65770),(7,t65771)])
theorem t34777_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,7,0,3,2] [] [] t34777 = true := by
  dsimp only [t34777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65767_ok,t65768_ok,t65769_ok,t65770_ok,t65771_ok]
  decide +kernel
def t34776 : CertTree := (.branch false t65762 [(1,t65763),(3,t65764),(6,t65765),(7,t65766)])
theorem t34776_ok : checkTreeNode 11 72 8 [4,0,1,0,6,7,0,0,3,2] [] [] t34776 = true := by
  dsimp only [t34776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65762_ok,t65763_ok,t65764_ok,t65765_ok,t65766_ok]
  decide +kernel
def t34775 : CertTree := (.advance 2 4 t65761)
theorem t34775_ok : checkTreeNode 11 72 8 [4,0,1,7,6,0,0,0,3,2] [] [] t34775 = true := by
  dsimp only [t34775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65761_ok]
  decide +kernel
def t34774 : CertTree := (.advance 1 3 t65760)
theorem t34774_ok : checkTreeNode 11 72 8 [4,7,1,0,6,0,0,0,3,2] [] [] t34774 = true := by
  dsimp only [t34774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65760_ok]
  decide +kernel
def t34773 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34773_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,0,0,3,2] [7] [] t34773 = true := by
  decide +kernel
def t34772 : CertTree := (.branch false t65754 [(1,t65755),(4,t65756),(5,t65757),(6,t65758),(7,t65759)])
theorem t34772_ok : checkTreeNode 11 72 8 [4,0,1,6,0,0,0,0,3,2] [] [] t34772 = true := by
  dsimp only [t34772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65754_ok,t65755_ok,t65756_ok,t65757_ok,t65758_ok,t65759_ok]
  decide +kernel
def t33987 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t33987_ok : checkTreeNode 11 72 8 [4,0,1,0,0,0,7,6,2,3] [] [] t33987 = true := by
  decide +kernel
def t33986 : CertTree := (.advance 7 9 t64970)
theorem t33986_ok : checkTreeNode 11 72 8 [4,0,1,0,0,7,0,6,2,3] [] [] t33986 = true := by
  dsimp only [t33986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64970_ok]
  decide +kernel
def t33985 : CertTree := (.advance 7 9 t64969)
theorem t33985_ok : checkTreeNode 11 72 8 [4,0,1,0,7,0,0,6,2,3] [] [] t33985 = true := by
  dsimp only [t33985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64969_ok]
  decide +kernel
def t33984 : CertTree := (.conflictDup 2 4 7 9)
theorem t33984_ok : checkTreeNode 11 72 8 [4,0,1,7,0,0,0,6,2,3] [] [] t33984 = true := by
  decide +kernel
def t33983 : CertTree := (.conflictDup 0 2 7 10)
theorem t33983_ok : checkTreeNode 11 72 8 [4,7,1,0,0,0,0,6,2,3] [] [] t33983 = true := by
  decide +kernel
def t33982 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t33982_ok : checkTreeNode 11 72 8 [4,0,1,0,0,0,0,6,2,3] [7] [] t33982 = true := by
  decide +kernel
def t15502 : CertTree := (.branch false t34773 [(1,t34774),(3,t34775),(5,t34776),(6,t34777),(7,t34778)])
theorem t15502_ok : checkTreeNode 11 72 7 [4,0,1,0,6,0,0,0,3,2] [] [] t15502 = true := by
  dsimp only [t15502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34773_ok,t34774_ok,t34775_ok,t34776_ok,t34777_ok,t34778_ok]
  decide +kernel
def t15501 : CertTree := (.advance 2 4 t34772)
theorem t15501_ok : checkTreeNode 11 72 7 [4,0,1,6,0,0,0,0,3,2] [] [] t15501 = true := by
  dsimp only [t15501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34772_ok]
  decide +kernel
def t15500 : CertTree := (.dual 4 [(1,p 0x2679a5922106),(1,p 0x99e6962108),(1,p 0x1e6962108),(1,p 0x79a294a)] [])
theorem t15500_ok : checkTreeNode 11 72 7 [4,6,1,0,0,0,0,0,3,2] [] [] t15500 = true := by
  decide +kernel
def t15499 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15499_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,0,0,3,2] [6] [] t15499 = true := by
  decide +kernel
def t15058 : CertTree := (.branch false t33982 [(1,t33983),(3,t33984),(4,t33985),(5,t33986),(6,t33987)])
theorem t15058_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,0,6,2,3] [] [] t15058 = true := by
  dsimp only [t15058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33982_ok,t33983_ok,t33984_ok,t33985_ok,t33986_ok,t33987_ok]
  decide +kernel
end Pure11L72
