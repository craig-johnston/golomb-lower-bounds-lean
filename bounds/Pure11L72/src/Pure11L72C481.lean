import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230043 : CertTree := (.conflictDup 2 5 7 10)
theorem t230043_ok : checkTreeNode 11 72 18 [1,8,3,15,6,10,4,17,5,2] [13] [] t230043 = true := by
  decide +kernel
def t230042 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230042_ok : checkTreeNode 11 72 18 [1,8,3,15,6,10,4,0,5,2] [17,13] [] t230042 = true := by
  decide +kernel
def t230041 : CertTree := (.conflictDup 2 5 7 10)
theorem t230041_ok : checkTreeNode 11 72 18 [1,10,3,6,15,8,4,17,5,2] [16] [] t230041 = true := by
  decide +kernel
def t230040 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230040_ok : checkTreeNode 11 72 18 [1,10,3,6,15,8,4,0,5,2] [17,16] [] t230040 = true := by
  decide +kernel
def t229096 : CertTree := (.conflictDup 0 4 6 9)
theorem t229096_ok : checkTreeNode 11 72 17 [1,5,3,16,7,12,10,4,11,2] [] [] t229096 = true := by
  decide +kernel
def t229095 : CertTree := (.dual 1 [] [])
theorem t229095_ok : checkTreeNode 11 72 17 [1,5,3,0,7,12,10,4,11,2] [16] [] t229095 = true := by
  decide +kernel
def t229094 : CertTree := (.branch false t230042 [(7,t230043)])
theorem t229094_ok : checkTreeNode 11 72 17 [1,8,3,15,6,10,4,0,5,2] [13] [] t229094 = true := by
  dsimp only [t229094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230042_ok,t230043_ok]
  decide +kernel
def t229093 : CertTree := (.conflictDup 4 6 7 10)
theorem t229093_ok : checkTreeNode 11 72 17 [1,10,3,6,15,8,4,16,5,2] [] [] t229093 = true := by
  decide +kernel
def t229092 : CertTree := (.branch false t230040 [(7,t230041)])
theorem t229092_ok : checkTreeNode 11 72 17 [1,10,3,6,15,8,4,0,5,2] [16] [] t229092 = true := by
  dsimp only [t229092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230040_ok,t230041_ok]
  decide +kernel
def t226925 : CertTree := (.branch false t229095 [(3,t229096)])
theorem t226925_ok : checkTreeNode 11 72 16 [1,5,3,0,7,12,10,4,11,2] [] [] t226925 = true := by
  dsimp only [t226925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229095_ok,t229096_ok]
  decide +kernel
def t226924 : CertTree := (.conflictDup 0 4 6 10)
theorem t226924_ok : checkTreeNode 11 72 16 [1,8,3,14,13,6,4,15,5,2] [] [] t226924 = true := by
  decide +kernel
def t226923 : CertTree := (.dual 1 [] [])
theorem t226923_ok : checkTreeNode 11 72 16 [1,8,3,14,13,6,4,0,5,2] [15] [] t226923 = true := by
  decide +kernel
def t226922 : CertTree := (.conflictDup 1 4 7 9)
theorem t226922_ok : checkTreeNode 11 72 16 [1,9,3,8,6,0,4,15,5,2] [] [] t226922 = true := by
  decide +kernel
def t226921 : CertTree := (.conflictDup 0 4 4 6)
theorem t226921_ok : checkTreeNode 11 72 16 [1,9,3,8,6,15,4,0,5,2] [] [] t226921 = true := by
  decide +kernel
def t226920 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t226920_ok : checkTreeNode 11 72 16 [1,9,3,8,6,0,4,0,5,2] [15] [] t226920 = true := by
  decide +kernel
def t226919 : CertTree := (.conflictDup 4 7 7 9)
theorem t226919_ok : checkTreeNode 11 72 16 [1,8,3,0,6,10,4,15,5,2] [13] [] t226919 = true := by
  decide +kernel
def t226918 : CertTree := (.advance 4 6 t229094)
theorem t226918_ok : checkTreeNode 11 72 16 [1,8,3,15,6,10,4,0,5,2] [13] [] t226918 = true := by
  dsimp only [t226918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229094_ok]
  decide +kernel
def t226917 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t226917_ok : checkTreeNode 11 72 16 [1,8,3,0,6,10,4,0,5,2] [15,13] [] t226917 = true := by
  decide +kernel
def t226916 : CertTree := (.conflictDup 0 4 7 10)
theorem t226916_ok : checkTreeNode 11 72 16 [1,8,3,10,6,14,4,15,5,2] [] [] t226916 = true := by
  decide +kernel
def t226915 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t226915_ok : checkTreeNode 11 72 16 [1,8,3,10,6,14,4,0,5,2] [15] [] t226915 = true := by
  decide +kernel
def t226914 : CertTree := (.conflictDup 0 4 7 9)
theorem t226914_ok : checkTreeNode 11 72 16 [1,10,3,6,0,8,4,15,5,2] [] [] t226914 = true := by
  decide +kernel
def t226913 : CertTree := (.branch false t229092 [(7,t229093)])
theorem t226913_ok : checkTreeNode 11 72 16 [1,10,3,6,15,8,4,0,5,2] [] [] t226913 = true := by
  dsimp only [t226913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229092_ok,t229093_ok]
  decide +kernel
def t226912 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c62902946)] [])
theorem t226912_ok : checkTreeNode 11 72 16 [1,10,3,6,0,8,4,0,5,2] [15] [] t226912 = true := by
  decide +kernel
def t222755 : CertTree := (.advance 7 9 t226925)
theorem t222755_ok : checkTreeNode 11 72 15 [1,5,3,0,7,12,10,4,11,2] [] [] t222755 = true := by
  dsimp only [t222755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226925_ok]
  decide +kernel
def t222754 : CertTree := (.conflictDup 4 6 7 10)
theorem t222754_ok : checkTreeNode 11 72 15 [1,8,3,0,14,6,4,13,5,2] [] [] t222754 = true := by
  decide +kernel
def t222753 : CertTree := (.conflictDup 2 4 6 8)
theorem t222753_ok : checkTreeNode 11 72 15 [1,8,3,14,0,6,4,13,5,2] [] [] t222753 = true := by
  decide +kernel
def t222752 : CertTree := (.dual 1 [] [])
theorem t222752_ok : checkTreeNode 11 72 15 [1,8,3,0,0,6,4,13,5,2] [14] [] t222752 = true := by
  decide +kernel
def t222751 : CertTree := (.conflictDup 4 6 7 9)
theorem t222751_ok : checkTreeNode 11 72 15 [1,8,3,0,13,6,4,14,5,2] [] [] t222751 = true := by
  decide +kernel
def t222750 : CertTree := (.branch false t226923 [(7,t226924)])
theorem t222750_ok : checkTreeNode 11 72 15 [1,8,3,14,13,6,4,0,5,2] [] [] t222750 = true := by
  dsimp only [t222750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226923_ok,t226924_ok]
  decide +kernel
def t222749 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t222749_ok : checkTreeNode 11 72 15 [1,8,3,0,13,6,4,0,5,2] [14] [] t222749 = true := by
  decide +kernel
def t222748 : CertTree := (.conflictDup 0 4 6 10)
theorem t222748_ok : checkTreeNode 11 72 15 [1,8,3,13,0,6,4,14,5,2] [] [] t222748 = true := by
  decide +kernel
def t222747 : CertTree := (.conflictDup 1 4 4 7)
theorem t222747_ok : checkTreeNode 11 72 15 [1,8,3,13,14,6,4,0,5,2] [] [] t222747 = true := by
  decide +kernel
def t222746 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222746_ok : checkTreeNode 11 72 15 [1,8,3,13,0,6,4,0,5,2] [14] [] t222746 = true := by
  decide +kernel
def t222745 : CertTree := (.branch false t226920 [(5,t226921),(7,t226922)])
theorem t222745_ok : checkTreeNode 11 72 15 [1,9,3,8,6,0,4,0,5,2] [] [] t222745 = true := by
  dsimp only [t222745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226920_ok,t226921_ok,t226922_ok]
  decide +kernel
def t222744 : CertTree := (.branch false t226917 [(3,t226918),(7,t226919)])
theorem t222744_ok : checkTreeNode 11 72 15 [1,8,3,0,6,10,4,0,5,2] [13] [] t222744 = true := by
  dsimp only [t222744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226917_ok,t226918_ok,t226919_ok]
  decide +kernel
def t222743 : CertTree := (.conflictDup 1 4 7 10)
theorem t222743_ok : checkTreeNode 11 72 15 [1,8,3,10,6,0,4,14,5,2] [] [] t222743 = true := by
  decide +kernel
def t222742 : CertTree := (.branch false t226915 [(7,t226916)])
theorem t222742_ok : checkTreeNode 11 72 15 [1,8,3,10,6,14,4,0,5,2] [] [] t222742 = true := by
  dsimp only [t222742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226915_ok,t226916_ok]
  decide +kernel
def t222741 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t222741_ok : checkTreeNode 11 72 15 [1,8,3,10,6,0,4,0,5,2] [14] [] t222741 = true := by
  decide +kernel
def t222740 : CertTree := (.branch false t226912 [(4,t226913),(7,t226914)])
theorem t222740_ok : checkTreeNode 11 72 15 [1,10,3,6,0,8,4,0,5,2] [] [] t222740 = true := by
  dsimp only [t222740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226912_ok,t226913_ok,t226914_ok]
  decide +kernel
def t213003 : CertTree := (.conflictDup 5 7 7 9)
theorem t213003_ok : checkTreeNode 11 72 14 [1,5,3,0,12,10,7,4,13,2] [] [] t213003 = true := by
  decide +kernel
def t213002 : CertTree := (.conflictDup 1 4 5 8)
theorem t213002_ok : checkTreeNode 11 72 14 [1,5,3,13,12,10,7,4,0,2] [] [] t213002 = true := by
  decide +kernel
def t213001 : CertTree := (.dual 1 [] [])
theorem t213001_ok : checkTreeNode 11 72 14 [1,5,3,0,12,10,7,4,0,2] [13] [] t213001 = true := by
  decide +kernel
def t213000 : CertTree := (.conflictDup 5 7 7 10)
theorem t213000_ok : checkTreeNode 11 72 14 [1,5,3,0,10,12,7,4,13,2] [] [] t213000 = true := by
  decide +kernel
def t212999 : CertTree := (.conflictDup 3 5 5 8)
theorem t212999_ok : checkTreeNode 11 72 14 [1,5,3,13,10,12,7,4,0,2] [] [] t212999 = true := by
  decide +kernel
def t212998 : CertTree := (.dual 1 [] [])
theorem t212998_ok : checkTreeNode 11 72 14 [1,5,3,0,10,12,7,4,0,2] [13] [] t212998 = true := by
  decide +kernel
def t212997 : CertTree := (.conflictDup 2 4 8 10)
theorem t212997_ok : checkTreeNode 11 72 14 [1,5,3,12,10,0,7,4,13,2] [] [] t212997 = true := by
  decide +kernel
def t212996 : CertTree := (.conflictDup 1 4 5 7)
theorem t212996_ok : checkTreeNode 11 72 14 [1,5,3,12,10,13,7,4,0,2] [] [] t212996 = true := by
  decide +kernel
def t212995 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t212995_ok : checkTreeNode 11 72 14 [1,5,3,12,10,0,7,4,0,2] [13] [] t212995 = true := by
  decide +kernel
def t212994 : CertTree := (.advance 6 8 t222755)
theorem t212994_ok : checkTreeNode 11 72 14 [1,5,3,0,7,12,10,4,11,2] [] [] t212994 = true := by
  dsimp only [t212994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222755_ok]
  decide +kernel
def t212993 : CertTree := (.conflictDup 2 4 7 9)
theorem t212993_ok : checkTreeNode 11 72 14 [1,5,3,13,7,10,11,4,12,2] [] [] t212993 = true := by
  decide +kernel
def t212992 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t212992_ok : checkTreeNode 11 72 14 [1,5,3,0,7,10,11,4,12,2] [13] [] t212992 = true := by
  decide +kernel
def t212991 : CertTree := (.branch false t222752 [(3,t222753),(4,t222754)])
theorem t212991_ok : checkTreeNode 11 72 14 [1,8,3,0,0,6,4,13,5,2] [] [] t212991 = true := by
  dsimp only [t212991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222752_ok,t222753_ok,t222754_ok]
  decide +kernel
def t212990 : CertTree := (.branch false t222749 [(3,t222750),(7,t222751)])
theorem t212990_ok : checkTreeNode 11 72 14 [1,8,3,0,13,6,4,0,5,2] [] [] t212990 = true := by
  dsimp only [t212990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222749_ok,t222750_ok,t222751_ok]
  decide +kernel
def t212989 : CertTree := (.branch false t222746 [(4,t222747),(7,t222748)])
theorem t212989_ok : checkTreeNode 11 72 14 [1,8,3,13,0,6,4,0,5,2] [] [] t212989 = true := by
  dsimp only [t212989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222746_ok,t222747_ok,t222748_ok]
  decide +kernel
def t212988 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t212988_ok : checkTreeNode 11 72 14 [1,8,3,0,0,6,4,0,5,2] [13] [] t212988 = true := by
  decide +kernel
def t212987 : CertTree := (.advance 3 5 t222745)
theorem t212987_ok : checkTreeNode 11 72 14 [1,9,3,8,6,0,4,0,5,2] [] [] t212987 = true := by
  dsimp only [t212987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222745_ok]
  decide +kernel
def t212986 : CertTree := (.conflictDup 5 7 7 10)
theorem t212986_ok : checkTreeNode 11 72 14 [1,8,3,0,6,13,4,10,5,2] [] [] t212986 = true := by
  decide +kernel
def t212985 : CertTree := (.conflictDup 3 5 6 9)
theorem t212985_ok : checkTreeNode 11 72 14 [1,8,3,13,6,0,4,10,5,2] [] [] t212985 = true := by
  decide +kernel
def t212984 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t212984_ok : checkTreeNode 11 72 14 [1,8,3,0,6,0,4,10,5,2] [13] [] t212984 = true := by
  decide +kernel
def t212983 : CertTree := (.conflictDup 4 7 7 10)
theorem t212983_ok : checkTreeNode 11 72 14 [1,8,3,0,6,10,4,13,5,2] [] [] t212983 = true := by
  decide +kernel
def t212982 : CertTree := (.conflictDup 2 4 4 6)
theorem t212982_ok : checkTreeNode 11 72 14 [1,8,3,13,6,10,4,0,5,2] [] [] t212982 = true := by
  decide +kernel
def t212981 : CertTree := (.advance 5 7 t222744)
theorem t212981_ok : checkTreeNode 11 72 14 [1,8,3,0,6,10,4,0,5,2] [13] [] t212981 = true := by
  dsimp only [t212981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222744_ok]
  decide +kernel
def t212980 : CertTree := (.branch false t222741 [(5,t222742),(7,t222743)])
theorem t212980_ok : checkTreeNode 11 72 14 [1,8,3,10,6,0,4,0,5,2] [] [] t212980 = true := by
  dsimp only [t212980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222741_ok,t222742_ok,t222743_ok]
  decide +kernel
def t212979 : CertTree := (.advance 0 3 t222740)
theorem t212979_ok : checkTreeNode 11 72 14 [1,10,3,6,0,8,4,0,5,2] [] [] t212979 = true := by
  dsimp only [t212979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222740_ok]
  decide +kernel
def t193852 : CertTree := (.conflictDup 3 6 6 10)
theorem t193852_ok : checkTreeNode 11 72 13 [1,0,3,5,12,6,10,4,7,2] [] [] t193852 = true := by
  decide +kernel
def t193851 : CertTree := (.conflictDup 0 2 7 10)
theorem t193851_ok : checkTreeNode 11 72 13 [1,12,3,5,0,6,10,4,7,2] [] [] t193851 = true := by
  decide +kernel
def t193850 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193850_ok : checkTreeNode 11 72 13 [1,0,3,5,0,6,10,4,7,2] [12] [] t193850 = true := by
  decide +kernel
def t193849 : CertTree := (.conflictDup 4 6 6 8)
theorem t193849_ok : checkTreeNode 11 72 13 [1,0,3,5,10,6,12,4,7,2] [] [] t193849 = true := by
  decide +kernel
def t193848 : CertTree := (.conflictDup 0 2 7 10)
theorem t193848_ok : checkTreeNode 11 72 13 [1,12,3,5,10,6,0,4,7,2] [] [] t193848 = true := by
  decide +kernel
def t193847 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t193847_ok : checkTreeNode 11 72 13 [1,0,3,5,10,6,0,4,7,2] [12] [] t193847 = true := by
  decide +kernel
def t193846 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t193846_ok : checkTreeNode 11 72 13 [1,5,3,0,0,10,7,4,12,2] [] [] t193846 = true := by
  decide +kernel
def t193845 : CertTree := (.branch false t213001 [(3,t213002),(8,t213003)])
theorem t193845_ok : checkTreeNode 11 72 13 [1,5,3,0,12,10,7,4,0,2] [] [] t193845 = true := by
  dsimp only [t193845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213001_ok,t213002_ok,t213003_ok]
  decide +kernel
def t193844 : CertTree := (.conflictDup 0 4 5 8)
theorem t193844_ok : checkTreeNode 11 72 13 [1,5,3,12,0,10,7,4,0,2] [] [] t193844 = true := by
  decide +kernel
def t193843 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t193843_ok : checkTreeNode 11 72 13 [1,5,3,0,0,10,7,4,0,2] [12] [] t193843 = true := by
  decide +kernel
def t193842 : CertTree := (.dual 2 [(1,p 0x18c6122106)] [])
theorem t193842_ok : checkTreeNode 11 72 13 [1,5,3,0,10,0,7,4,12,2] [] [] t193842 = true := by
  decide +kernel
def t193841 : CertTree := (.branch false t212998 [(3,t212999),(8,t213000)])
theorem t193841_ok : checkTreeNode 11 72 13 [1,5,3,0,10,12,7,4,0,2] [] [] t193841 = true := by
  dsimp only [t193841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212998_ok,t212999_ok,t213000_ok]
  decide +kernel
def t193840 : CertTree := (.branch false t212995 [(5,t212996),(8,t212997)])
theorem t193840_ok : checkTreeNode 11 72 13 [1,5,3,12,10,0,7,4,0,2] [] [] t193840 = true := by
  dsimp only [t193840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212995_ok,t212996_ok,t212997_ok]
  decide +kernel
def t193839 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t193839_ok : checkTreeNode 11 72 13 [1,5,3,0,10,0,7,4,0,2] [12] [] t193839 = true := by
  decide +kernel
def t193838 : CertTree := (.conflictDup 6 8 8 10)
theorem t193838_ok : checkTreeNode 11 72 13 [1,5,3,0,11,7,10,4,12,2] [] [] t193838 = true := by
  decide +kernel
def t193837 : CertTree := (.conflictDup 0 4 5 8)
theorem t193837_ok : checkTreeNode 11 72 13 [1,5,3,12,11,7,10,4,0,2] [] [] t193837 = true := by
  decide +kernel
def t193836 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193836_ok : checkTreeNode 11 72 13 [1,5,3,0,11,7,10,4,0,2] [12] [] t193836 = true := by
  decide +kernel
def t193835 : CertTree := (.conflictDup 5 7 7 10)
theorem t193835_ok : checkTreeNode 11 72 13 [1,5,3,0,10,7,11,4,12,2] [] [] t193835 = true := by
  decide +kernel
def t193834 : CertTree := (.conflictDup 2 4 6 8)
theorem t193834_ok : checkTreeNode 11 72 13 [1,5,3,12,10,7,11,4,0,2] [] [] t193834 = true := by
  decide +kernel
def t193833 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193833_ok : checkTreeNode 11 72 13 [1,5,3,0,10,7,11,4,0,2] [12] [] t193833 = true := by
  decide +kernel
def t193832 : CertTree := (.conflictDup 2 4 8 10)
theorem t193832_ok : checkTreeNode 11 72 13 [1,5,3,11,10,7,0,4,12,2] [] [] t193832 = true := by
  decide +kernel
def t193831 : CertTree := (.conflictDup 1 4 5 7)
theorem t193831_ok : checkTreeNode 11 72 13 [1,5,3,11,10,7,12,4,0,2] [] [] t193831 = true := by
  decide +kernel
def t193830 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193830_ok : checkTreeNode 11 72 13 [1,5,3,11,10,7,0,4,0,2] [12] [] t193830 = true := by
  decide +kernel
def t193829 : CertTree := (.advance 8 10 t212994)
theorem t193829_ok : checkTreeNode 11 72 13 [1,5,3,0,7,12,10,4,11,2] [] [] t193829 = true := by
  dsimp only [t193829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212994_ok]
  decide +kernel
def t193828 : CertTree := (.conflictDup 2 4 7 9)
theorem t193828_ok : checkTreeNode 11 72 13 [1,5,3,12,7,0,10,4,11,2] [] [] t193828 = true := by
  decide +kernel
def t193827 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t193827_ok : checkTreeNode 11 72 13 [1,5,3,0,7,0,10,4,11,2] [12] [] t193827 = true := by
  decide +kernel
def t193826 : CertTree := (.conflictDup 6 8 8 10)
theorem t193826_ok : checkTreeNode 11 72 13 [1,5,3,0,7,11,10,4,12,2] [] [] t193826 = true := by
  decide +kernel
def t193825 : CertTree := (.conflictDup 0 4 5 7)
theorem t193825_ok : checkTreeNode 11 72 13 [1,5,3,12,7,11,10,4,0,2] [] [] t193825 = true := by
  decide +kernel
def t193824 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193824_ok : checkTreeNode 11 72 13 [1,5,3,0,7,11,10,4,0,2] [12] [] t193824 = true := by
  decide +kernel
def t193823 : CertTree := (.branch false t212992 [(3,t212993)])
theorem t193823_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,11,4,12,2] [] [] t193823 = true := by
  dsimp only [t193823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212992_ok,t212993_ok]
  decide +kernel
def t193822 : CertTree := (.conflictDup 2 4 6 8)
theorem t193822_ok : checkTreeNode 11 72 13 [1,5,3,12,7,10,11,4,0,2] [] [] t193822 = true := by
  decide +kernel
def t193821 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193821_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,11,4,0,2] [12] [] t193821 = true := by
  decide +kernel
def t193820 : CertTree := (.conflictDup 2 4 8 10)
theorem t193820_ok : checkTreeNode 11 72 13 [1,5,3,11,7,10,0,4,12,2] [] [] t193820 = true := by
  decide +kernel
def t193819 : CertTree := (.conflictDup 1 5 5 8)
theorem t193819_ok : checkTreeNode 11 72 13 [1,5,3,11,7,10,12,4,0,2] [] [] t193819 = true := by
  decide +kernel
def t193818 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193818_ok : checkTreeNode 11 72 13 [1,5,3,11,7,10,0,4,0,2] [12] [] t193818 = true := by
  decide +kernel
def t193817 : CertTree := (.conflictDup 4 7 7 10)
theorem t193817_ok : checkTreeNode 11 72 13 [1,0,3,8,9,6,4,12,5,2] [] [] t193817 = true := by
  decide +kernel
def t193816 : CertTree := (.conflictDup 1 3 4 6)
theorem t193816_ok : checkTreeNode 11 72 13 [1,12,3,8,9,6,4,0,5,2] [] [] t193816 = true := by
  decide +kernel
def t193815 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193815_ok : checkTreeNode 11 72 13 [1,0,3,8,9,6,4,0,5,2] [12] [] t193815 = true := by
  decide +kernel
def t193814 : CertTree := (.branch false t212988 [(3,t212989),(4,t212990),(7,t212991)])
theorem t193814_ok : checkTreeNode 11 72 13 [1,8,3,0,0,6,4,0,5,2] [] [] t193814 = true := by
  dsimp only [t193814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212988_ok,t212989_ok,t212990_ok,t212991_ok]
  decide +kernel
def t193813 : CertTree := (.advance 0 3 t212987)
theorem t193813_ok : checkTreeNode 11 72 13 [1,9,3,8,6,0,4,0,5,2] [] [] t193813 = true := by
  dsimp only [t193813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212987_ok]
  decide +kernel
def t193812 : CertTree := (.branch false t212984 [(3,t212985),(5,t212986)])
theorem t193812_ok : checkTreeNode 11 72 13 [1,8,3,0,6,0,4,10,5,2] [] [] t193812 = true := by
  dsimp only [t193812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212984_ok,t212985_ok,t212986_ok]
  decide +kernel
def t193811 : CertTree := (.branch false t212981 [(3,t212982),(7,t212983)])
theorem t193811_ok : checkTreeNode 11 72 13 [1,8,3,0,6,10,4,0,5,2] [] [] t193811 = true := by
  dsimp only [t193811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212981_ok,t212982_ok,t212983_ok]
  decide +kernel
def t193810 : CertTree := (.advance 2 4 t212980)
theorem t193810_ok : checkTreeNode 11 72 13 [1,8,3,10,6,0,4,0,5,2] [] [] t193810 = true := by
  dsimp only [t193810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212980_ok]
  decide +kernel
def t193809 : CertTree := (.advance 1 3 t212979)
theorem t193809_ok : checkTreeNode 11 72 13 [1,10,3,6,0,8,4,0,5,2] [] [] t193809 = true := by
  dsimp only [t193809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212979_ok]
  decide +kernel
def t164841 : CertTree := (.branch false t193850 [(1,t193851),(4,t193852)])
theorem t164841_ok : checkTreeNode 11 72 12 [1,0,3,5,0,6,10,4,7,2] [] [] t164841 = true := by
  dsimp only [t164841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193850_ok,t193851_ok,t193852_ok]
  decide +kernel
def t164840 : CertTree := (.branch false t193847 [(1,t193848),(6,t193849)])
theorem t164840_ok : checkTreeNode 11 72 12 [1,0,3,5,10,6,0,4,7,2] [] [] t164840 = true := by
  dsimp only [t164840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193847_ok,t193848_ok,t193849_ok]
  decide +kernel
def t164839 : CertTree := (.branch false t193843 [(3,t193844),(4,t193845),(8,t193846)])
theorem t164839_ok : checkTreeNode 11 72 12 [1,5,3,0,0,10,7,4,0,2] [] [] t164839 = true := by
  dsimp only [t164839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193843_ok,t193844_ok,t193845_ok,t193846_ok]
  decide +kernel
def t164838 : CertTree := (.branch false t193839 [(3,t193840),(5,t193841),(8,t193842)])
theorem t164838_ok : checkTreeNode 11 72 12 [1,5,3,0,10,0,7,4,0,2] [] [] t164838 = true := by
  dsimp only [t164838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193839_ok,t193840_ok,t193841_ok,t193842_ok]
  decide +kernel
def t164837 : CertTree := (.conflictDup 5 7 7 10)
theorem t164837_ok : checkTreeNode 11 72 12 [1,5,3,0,0,7,10,4,11,2] [] [] t164837 = true := by
  decide +kernel
def t164836 : CertTree := (.branch false t193836 [(3,t193837),(8,t193838)])
theorem t164836_ok : checkTreeNode 11 72 12 [1,5,3,0,11,7,10,4,0,2] [] [] t164836 = true := by
  dsimp only [t164836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193836_ok,t193837_ok,t193838_ok]
  decide +kernel
def t164835 : CertTree := (.conflictDup 2 4 6 8)
theorem t164835_ok : checkTreeNode 11 72 12 [1,5,3,11,0,7,10,4,0,2] [] [] t164835 = true := by
  decide +kernel
def t164834 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e25262268a41852082902),(185,p 0x54a4a0524e25262258a41852082902),(617,p 0x54a4a0524e25262258a41842082102),(247,p 0x2a525029272258a41842082102),(185,p 0x2a525029271e58a41842082102),(62,p 0x94a4294a)] [])
theorem t164834_ok : checkTreeNode 11 72 12 [1,5,3,0,0,7,10,4,0,2] [11] [] t164834 = true := by
  decide +kernel
def t164833 : CertTree := (.conflictDup 4 6 7 10)
theorem t164833_ok : checkTreeNode 11 72 12 [1,5,3,0,10,7,0,4,11,2] [] [] t164833 = true := by
  decide +kernel
def t164832 : CertTree := (.branch false t193833 [(3,t193834),(8,t193835)])
theorem t164832_ok : checkTreeNode 11 72 12 [1,5,3,0,10,7,11,4,0,2] [] [] t164832 = true := by
  dsimp only [t164832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193833_ok,t193834_ok,t193835_ok]
  decide +kernel
def t164831 : CertTree := (.branch false t193830 [(6,t193831),(8,t193832)])
theorem t164831_ok : checkTreeNode 11 72 12 [1,5,3,11,10,7,0,4,0,2] [] [] t164831 = true := by
  dsimp only [t164831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193830_ok,t193831_ok,t193832_ok]
  decide +kernel
def t164830 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t164830_ok : checkTreeNode 11 72 12 [1,5,3,0,10,7,0,4,0,2] [11] [] t164830 = true := by
  decide +kernel
def t164829 : CertTree := (.conflictDup 2 4 8 10)
theorem t164829_ok : checkTreeNode 11 72 12 [1,5,3,10,0,7,0,4,11,2] [] [] t164829 = true := by
  decide +kernel
def t164828 : CertTree := (.conflictDup 1 4 5 7)
theorem t164828_ok : checkTreeNode 11 72 12 [1,5,3,10,0,7,11,4,0,2] [] [] t164828 = true := by
  decide +kernel
def t164827 : CertTree := (.conflictDup 1 4 4 6)
theorem t164827_ok : checkTreeNode 11 72 12 [1,5,3,10,11,7,0,4,0,2] [] [] t164827 = true := by
  decide +kernel
def t164826 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t164826_ok : checkTreeNode 11 72 12 [1,5,3,10,0,7,0,4,0,2] [11] [] t164826 = true := by
  decide +kernel
def t164825 : CertTree := (.branch false t193827 [(3,t193828),(5,t193829)])
theorem t164825_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,10,4,11,2] [] [] t164825 = true := by
  dsimp only [t164825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193827_ok,t193828_ok,t193829_ok]
  decide +kernel
def t164824 : CertTree := (.branch false t193824 [(3,t193825),(8,t193826)])
theorem t164824_ok : checkTreeNode 11 72 12 [1,5,3,0,7,11,10,4,0,2] [] [] t164824 = true := by
  dsimp only [t164824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193824_ok,t193825_ok,t193826_ok]
  decide +kernel
def t164823 : CertTree := (.conflictDup 2 4 6 8)
theorem t164823_ok : checkTreeNode 11 72 12 [1,5,3,11,7,0,10,4,0,2] [] [] t164823 = true := by
  decide +kernel
def t164822 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t164822_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,10,4,0,2] [11] [] t164822 = true := by
  decide +kernel
def t164821 : CertTree := (.conflictDup 4 6 7 10)
theorem t164821_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,0,4,11,2] [] [] t164821 = true := by
  decide +kernel
def t164820 : CertTree := (.branch false t193821 [(3,t193822),(8,t193823)])
theorem t164820_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,11,4,0,2] [] [] t164820 = true := by
  dsimp only [t164820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193821_ok,t193822_ok,t193823_ok]
  decide +kernel
def t164819 : CertTree := (.branch false t193818 [(6,t193819),(8,t193820)])
theorem t164819_ok : checkTreeNode 11 72 12 [1,5,3,11,7,10,0,4,0,2] [] [] t164819 = true := by
  dsimp only [t164819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193818_ok,t193819_ok,t193820_ok]
  decide +kernel
def t164818 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t164818_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,0,4,0,2] [11] [] t164818 = true := by
  decide +kernel
def t164817 : CertTree := (.conflictDup 4 7 7 10)
theorem t164817_ok : checkTreeNode 11 72 12 [1,0,3,9,8,6,4,11,5,2] [] [] t164817 = true := by
  decide +kernel
def t164816 : CertTree := (.conflictDup 1 3 4 6)
theorem t164816_ok : checkTreeNode 11 72 12 [1,11,3,9,8,6,4,0,5,2] [] [] t164816 = true := by
  decide +kernel
def t164815 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164815_ok : checkTreeNode 11 72 12 [1,0,3,9,8,6,4,0,5,2] [11] [] t164815 = true := by
  decide +kernel
def t164814 : CertTree := (.branch false t193815 [(1,t193816),(7,t193817)])
theorem t164814_ok : checkTreeNode 11 72 12 [1,0,3,8,9,6,4,0,5,2] [] [] t164814 = true := by
  dsimp only [t164814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193815_ok,t193816_ok,t193817_ok]
  decide +kernel
def t164813 : CertTree := (.advance 0 3 t193814)
theorem t164813_ok : checkTreeNode 11 72 12 [1,8,3,0,0,6,4,0,5,2] [] [] t164813 = true := by
  dsimp only [t164813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193814_ok]
  decide +kernel
def t164812 : CertTree := (.advance 1 3 t193813)
theorem t164812_ok : checkTreeNode 11 72 12 [1,9,3,8,6,0,4,0,5,2] [] [] t164812 = true := by
  dsimp only [t164812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193813_ok]
  decide +kernel
def t164811 : CertTree := (.advance 0 3 t193812)
theorem t164811_ok : checkTreeNode 11 72 12 [1,8,3,0,6,0,4,10,5,2] [] [] t164811 = true := by
  dsimp only [t164811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193812_ok]
  decide +kernel
def t164810 : CertTree := (.advance 0 3 t193811)
theorem t164810_ok : checkTreeNode 11 72 12 [1,8,3,0,6,10,4,0,5,2] [] [] t164810 = true := by
  dsimp only [t164810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193811_ok]
  decide +kernel
def t164809 : CertTree := (.advance 0 3 t193810)
theorem t164809_ok : checkTreeNode 11 72 12 [1,8,3,10,6,0,4,0,5,2] [] [] t164809 = true := by
  dsimp only [t164809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193810_ok]
  decide +kernel
def t164808 : CertTree := (.conflictDup 3 5 6 9)
theorem t164808_ok : checkTreeNode 11 72 12 [1,0,3,6,11,10,4,8,5,2] [] [] t164808 = true := by
  decide +kernel
def t164807 : CertTree := (.conflictDup 0 3 7 10)
theorem t164807_ok : checkTreeNode 11 72 12 [1,11,3,6,0,10,4,8,5,2] [] [] t164807 = true := by
  decide +kernel
def t164806 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164806_ok : checkTreeNode 11 72 12 [1,0,3,6,0,10,4,8,5,2] [11] [] t164806 = true := by
  decide +kernel
def t164805 : CertTree := (.conflictDup 3 5 7 10)
theorem t164805_ok : checkTreeNode 11 72 12 [1,0,3,6,11,8,4,10,5,2] [] [] t164805 = true := by
  decide +kernel
def t164804 : CertTree := (.conflictDup 0 3 7 9)
theorem t164804_ok : checkTreeNode 11 72 12 [1,11,3,6,0,8,4,10,5,2] [] [] t164804 = true := by
  decide +kernel
def t164803 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164803_ok : checkTreeNode 11 72 12 [1,0,3,6,0,8,4,10,5,2] [11] [] t164803 = true := by
  decide +kernel
def t164802 : CertTree := (.conflictDup 4 6 7 10)
theorem t164802_ok : checkTreeNode 11 72 12 [1,0,3,6,10,8,4,11,5,2] [] [] t164802 = true := by
  decide +kernel
def t164801 : CertTree := (.conflictDup 0 2 5 7)
theorem t164801_ok : checkTreeNode 11 72 12 [1,11,3,6,10,8,4,0,5,2] [] [] t164801 = true := by
  decide +kernel
def t164800 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164800_ok : checkTreeNode 11 72 12 [1,0,3,6,10,8,4,0,5,2] [11] [] t164800 = true := by
  decide +kernel
def t164799 : CertTree := (.advance 5 7 t193809)
theorem t164799_ok : checkTreeNode 11 72 12 [1,10,3,6,0,8,4,0,5,2] [] [] t164799 = true := by
  dsimp only [t164799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193809_ok]
  decide +kernel
def t128226 : CertTree := (.advance 7 9 t164841)
theorem t128226_ok : checkTreeNode 11 72 11 [1,0,3,5,0,6,10,4,7,2] [] [] t128226 = true := by
  dsimp only [t128226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164841_ok]
  decide +kernel
def t128225 : CertTree := (.advance 7 9 t164840)
theorem t128225_ok : checkTreeNode 11 72 11 [1,0,3,5,10,6,0,4,7,2] [] [] t128225 = true := by
  dsimp only [t128225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164840_ok]
  decide +kernel
def t128224 : CertTree := (.conflictDup 1 3 7 10)
theorem t128224_ok : checkTreeNode 11 72 11 [1,10,3,5,0,6,0,4,7,2] [] [] t128224 = true := by
  decide +kernel
def t128223 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128223_ok : checkTreeNode 11 72 11 [1,0,3,5,0,6,0,4,7,2] [10] [] t128223 = true := by
  decide +kernel
def t128222 : CertTree := (.dual 8 [(1,p 0x79a58a41842082102),(1,p 0x1e6922106),(2,p 0x1a294a)] [])
theorem t128222_ok : checkTreeNode 11 72 11 [1,5,3,0,0,0,7,4,10,2] [] [] t128222 = true := by
  decide +kernel
def t128221 : CertTree := (.advance 6 8 t164839)
theorem t128221_ok : checkTreeNode 11 72 11 [1,5,3,0,0,10,7,4,0,2] [] [] t128221 = true := by
  dsimp only [t128221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164839_ok]
  decide +kernel
def t128220 : CertTree := (.advance 6 8 t164838)
theorem t128220_ok : checkTreeNode 11 72 11 [1,5,3,0,10,0,7,4,0,2] [] [] t128220 = true := by
  dsimp only [t128220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164838_ok]
  decide +kernel
def t128219 : CertTree := (.dual 2 [(1,p 0x29291a294a),(1,p 0x1a294a)] [])
theorem t128219_ok : checkTreeNode 11 72 11 [1,5,3,10,0,0,7,4,0,2] [] [] t128219 = true := by
  decide +kernel
def t128218 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t128218_ok : checkTreeNode 11 72 11 [1,5,3,0,0,0,7,4,0,2] [10] [] t128218 = true := by
  decide +kernel
def t128217 : CertTree := (.dual 2 [(1,p 0x839c6922106)] [])
theorem t128217_ok : checkTreeNode 11 72 11 [1,5,3,0,0,7,0,4,10,2] [] [] t128217 = true := by
  decide +kernel
def t128216 : CertTree := (.branch false t164834 [(3,t164835),(4,t164836),(8,t164837)])
theorem t128216_ok : checkTreeNode 11 72 11 [1,5,3,0,0,7,10,4,0,2] [] [] t128216 = true := by
  dsimp only [t128216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164834_ok,t164835_ok,t164836_ok,t164837_ok]
  decide +kernel
def t128215 : CertTree := (.branch false t164830 [(3,t164831),(6,t164832),(8,t164833)])
theorem t128215_ok : checkTreeNode 11 72 11 [1,5,3,0,10,7,0,4,0,2] [] [] t128215 = true := by
  dsimp only [t128215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164830_ok,t164831_ok,t164832_ok,t164833_ok]
  decide +kernel
def t128214 : CertTree := (.branch false t164826 [(4,t164827),(6,t164828),(8,t164829)])
theorem t128214_ok : checkTreeNode 11 72 11 [1,5,3,10,0,7,0,4,0,2] [] [] t128214 = true := by
  dsimp only [t128214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164826_ok,t164827_ok,t164828_ok,t164829_ok]
  decide +kernel
def t128213 : CertTree := (.dual 10002 [(395,p 0xa94941528e62268a41852082102),(789,p 0xa94941520e61a58a41852082102),(132,p 0x54a4a0890730d24420c2104),(263,p 0x15292810738d24420c2104),(132,p 0x2a525020e71a2108),(1842,p 0x294a)] [])
theorem t128213_ok : checkTreeNode 11 72 11 [1,5,3,0,0,7,0,4,0,2] [10] [] t128213 = true := by
  decide +kernel
def t128212 : CertTree := (.dual 2 [(1,p 0x44d18c5122106)] [])
theorem t128212_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,0,4,10,2] [] [] t128212 = true := by
  decide +kernel
def t128211 : CertTree := (.branch false t164822 [(3,t164823),(5,t164824),(8,t164825)])
theorem t128211_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,10,4,0,2] [] [] t128211 = true := by
  dsimp only [t128211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164822_ok,t164823_ok,t164824_ok,t164825_ok]
  decide +kernel
def t128210 : CertTree := (.branch false t164818 [(3,t164819),(6,t164820),(8,t164821)])
theorem t128210_ok : checkTreeNode 11 72 11 [1,5,3,0,7,10,0,4,0,2] [] [] t128210 = true := by
  dsimp only [t128210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164818_ok,t164819_ok,t164820_ok,t164821_ok]
  decide +kernel
def t128209 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a)] [])
theorem t128209_ok : checkTreeNode 11 72 11 [1,5,3,10,7,0,0,4,0,2] [] [] t128209 = true := by
  decide +kernel
def t128208 : CertTree := (.dual 10002 [(395,p 0xa94941554831468a41852082102),(789,p 0xa94941544631458a41852082102),(132,p 0x54a4a08a2318a24420c2104),(263,p 0x54a4a089a318a24420c2104),(132,p 0xa9494113463142108),(1973,p 0x318c)] [])
theorem t128208_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,0,4,0,2] [10] [] t128208 = true := by
  decide +kernel
def t128207 : CertTree := (.branch false t164815 [(1,t164816),(7,t164817)])
theorem t128207_ok : checkTreeNode 11 72 11 [1,0,3,9,8,6,4,0,5,2] [] [] t128207 = true := by
  dsimp only [t128207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164815_ok,t164816_ok,t164817_ok]
  decide +kernel
def t128206 : CertTree := (.advance 2 4 t164814)
theorem t128206_ok : checkTreeNode 11 72 11 [1,0,3,8,9,6,4,0,5,2] [] [] t128206 = true := by
  dsimp only [t128206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164814_ok]
  decide +kernel
def t128205 : CertTree := (.advance 1 3 t164813)
theorem t128205_ok : checkTreeNode 11 72 11 [1,8,3,0,0,6,4,0,5,2] [] [] t128205 = true := by
  dsimp only [t128205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164813_ok]
  decide +kernel
def t128204 : CertTree := (.conflictDup 2 5 7 10)
theorem t128204_ok : checkTreeNode 11 72 11 [1,0,3,8,6,9,4,10,5,2] [] [] t128204 = true := by
  decide +kernel
def t128203 : CertTree := (.conflictDup 1 3 5 7)
theorem t128203_ok : checkTreeNode 11 72 11 [1,10,3,8,6,9,4,0,5,2] [] [] t128203 = true := by
  decide +kernel
def t128202 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t128202_ok : checkTreeNode 11 72 11 [1,0,3,8,6,9,4,0,5,2] [10] [] t128202 = true := by
  decide +kernel
def t128201 : CertTree := (.advance 2 4 t164812)
theorem t128201_ok : checkTreeNode 11 72 11 [1,9,3,8,6,0,4,0,5,2] [] [] t128201 = true := by
  dsimp only [t128201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164812_ok]
  decide +kernel
def t128200 : CertTree := (.advance 1 3 t164811)
theorem t128200_ok : checkTreeNode 11 72 11 [1,8,3,0,6,0,4,10,5,2] [] [] t128200 = true := by
  dsimp only [t128200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164811_ok]
  decide +kernel
def t128199 : CertTree := (.advance 1 3 t164810)
theorem t128199_ok : checkTreeNode 11 72 11 [1,8,3,0,6,10,4,0,5,2] [] [] t128199 = true := by
  dsimp only [t128199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164810_ok]
  decide +kernel
def t128198 : CertTree := (.advance 1 3 t164809)
theorem t128198_ok : checkTreeNode 11 72 11 [1,8,3,10,6,0,4,0,5,2] [] [] t128198 = true := by
  dsimp only [t128198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164809_ok]
  decide +kernel
def t128197 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t128197_ok : checkTreeNode 11 72 11 [1,8,3,0,6,0,4,0,5,2] [10] [] t128197 = true := by
  decide +kernel
def t128196 : CertTree := (.branch false t164806 [(1,t164807),(4,t164808)])
theorem t128196_ok : checkTreeNode 11 72 11 [1,0,3,6,0,10,4,8,5,2] [] [] t128196 = true := by
  dsimp only [t128196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164806_ok,t164807_ok,t164808_ok]
  decide +kernel
def t128195 : CertTree := (.conflictDup 2 5 6 10)
theorem t128195_ok : checkTreeNode 11 72 11 [1,0,3,6,10,0,4,8,5,2] [] [] t128195 = true := by
  decide +kernel
def t128194 : CertTree := (.conflictDup 1 3 7 9)
theorem t128194_ok : checkTreeNode 11 72 11 [1,10,3,6,0,0,4,8,5,2] [] [] t128194 = true := by
  decide +kernel
def t128193 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128193_ok : checkTreeNode 11 72 11 [1,0,3,6,0,0,4,8,5,2] [10] [] t128193 = true := by
  decide +kernel
def t128192 : CertTree := (.branch false t164803 [(1,t164804),(4,t164805)])
theorem t128192_ok : checkTreeNode 11 72 11 [1,0,3,6,0,8,4,10,5,2] [] [] t128192 = true := by
  dsimp only [t128192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164803_ok,t164804_ok,t164805_ok]
  decide +kernel
def t128191 : CertTree := (.branch false t164800 [(1,t164801),(7,t164802)])
theorem t128191_ok : checkTreeNode 11 72 11 [1,0,3,6,10,8,4,0,5,2] [] [] t128191 = true := by
  dsimp only [t128191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164800_ok,t164801_ok,t164802_ok]
  decide +kernel
def t128190 : CertTree := (.advance 0 2 t164799)
theorem t128190_ok : checkTreeNode 11 72 11 [1,10,3,6,0,8,4,0,5,2] [] [] t128190 = true := by
  dsimp only [t128190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164799_ok]
  decide +kernel
def t128189 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128189_ok : checkTreeNode 11 72 11 [1,0,3,6,0,8,4,0,5,2] [10] [] t128189 = true := by
  decide +kernel
def t128188 : CertTree := (.conflictDup 2 5 7 10)
theorem t128188_ok : checkTreeNode 11 72 11 [1,0,3,6,8,0,4,10,5,2] [] [] t128188 = true := by
  decide +kernel
def t128187 : CertTree := (.conflictDup 3 5 5 7)
theorem t128187_ok : checkTreeNode 11 72 11 [1,0,3,6,8,10,4,0,5,2] [] [] t128187 = true := by
  decide +kernel
def t128186 : CertTree := (.conflictDup 0 3 3 5)
theorem t128186_ok : checkTreeNode 11 72 11 [1,10,3,6,8,0,4,0,5,2] [] [] t128186 = true := by
  decide +kernel
def t128185 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128185_ok : checkTreeNode 11 72 11 [1,0,3,6,8,0,4,0,5,2] [10] [] t128185 = true := by
  decide +kernel
def t88772 : CertTree := (.conflictDup 5 7 7 9)
theorem t88772_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,6,4,9,2] [] [] t88772 = true := by
  decide +kernel
def t88771 : CertTree := (.conflictDup 2 5 5 8)
theorem t88771_ok : checkTreeNode 11 72 10 [1,0,3,5,9,7,6,4,0,2] [] [] t88771 = true := by
  decide +kernel
def t88770 : CertTree := (.conflictDup 0 2 6 8)
theorem t88770_ok : checkTreeNode 11 72 10 [1,9,3,5,0,7,6,4,0,2] [] [] t88770 = true := by
  decide +kernel
def t88769 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88769_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,6,4,0,2] [9] [] t88769 = true := by
  decide +kernel
def t88768 : CertTree := (.conflictDup 2 5 7 10)
theorem t88768_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,6,4,9,2] [] [] t88768 = true := by
  decide +kernel
def t88767 : CertTree := (.conflictDup 2 5 5 7)
theorem t88767_ok : checkTreeNode 11 72 10 [1,0,3,5,7,9,6,4,0,2] [] [] t88767 = true := by
  decide +kernel
def t88766 : CertTree := (.conflictDup 0 2 6 8)
theorem t88766_ok : checkTreeNode 11 72 10 [1,9,3,5,7,0,6,4,0,2] [] [] t88766 = true := by
  decide +kernel
def t88765 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t88765_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,6,4,0,2] [9] [] t88765 = true := by
  decide +kernel
def t88764 : CertTree := (.branch false t128223 [(1,t128224),(4,t128225),(6,t128226)])
theorem t88764_ok : checkTreeNode 11 72 10 [1,0,3,5,0,6,0,4,7,2] [] [] t88764 = true := by
  dsimp only [t88764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128223_ok,t128224_ok,t128225_ok,t128226_ok]
  decide +kernel
def t88763 : CertTree := (.conflictDup 6 8 8 10)
theorem t88763_ok : checkTreeNode 11 72 10 [1,0,3,5,0,6,7,4,9,2] [] [] t88763 = true := by
  decide +kernel
def t88762 : CertTree := (.conflictDup 2 5 5 8)
theorem t88762_ok : checkTreeNode 11 72 10 [1,0,3,5,9,6,7,4,0,2] [] [] t88762 = true := by
  decide +kernel
def t88761 : CertTree := (.conflictDup 1 4 5 8)
theorem t88761_ok : checkTreeNode 11 72 10 [1,9,3,5,0,6,7,4,0,2] [] [] t88761 = true := by
  decide +kernel
def t88760 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88760_ok : checkTreeNode 11 72 10 [1,0,3,5,0,6,7,4,0,2] [9] [] t88760 = true := by
  decide +kernel
def t88759 : CertTree := (.conflictDup 2 5 7 10)
theorem t88759_ok : checkTreeNode 11 72 10 [1,0,3,5,7,6,0,4,9,2] [] [] t88759 = true := by
  decide +kernel
def t88758 : CertTree := (.conflictDup 4 6 6 8)
theorem t88758_ok : checkTreeNode 11 72 10 [1,0,3,5,7,6,9,4,0,2] [] [] t88758 = true := by
  decide +kernel
def t88757 : CertTree := (.conflictDup 0 3 4 6)
theorem t88757_ok : checkTreeNode 11 72 10 [1,9,3,5,7,6,0,4,0,2] [] [] t88757 = true := by
  decide +kernel
def t88756 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t88756_ok : checkTreeNode 11 72 10 [1,0,3,5,7,6,0,4,0,2] [9] [] t88756 = true := by
  decide +kernel
def t88755 : CertTree := (.conflictDup 3 5 8 10)
theorem t88755_ok : checkTreeNode 11 72 10 [1,0,3,5,6,7,0,4,9,2] [] [] t88755 = true := by
  decide +kernel
def t88754 : CertTree := (.conflictDup 4 6 6 8)
theorem t88754_ok : checkTreeNode 11 72 10 [1,0,3,5,6,7,9,4,0,2] [] [] t88754 = true := by
  decide +kernel
def t88753 : CertTree := (.conflictDup 0 3 4 6)
theorem t88753_ok : checkTreeNode 11 72 10 [1,9,3,5,6,7,0,4,0,2] [] [] t88753 = true := by
  decide +kernel
def t88752 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t88752_ok : checkTreeNode 11 72 10 [1,0,3,5,6,7,0,4,0,2] [9] [] t88752 = true := by
  decide +kernel
def t88751 : CertTree := (.branch false t128218 [(3,t128219),(4,t128220),(5,t128221),(8,t128222)])
theorem t88751_ok : checkTreeNode 11 72 10 [1,5,3,0,0,0,7,4,0,2] [] [] t88751 = true := by
  dsimp only [t88751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128218_ok,t128219_ok,t128220_ok,t128221_ok,t128222_ok]
  decide +kernel
def t88750 : CertTree := (.branch false t128213 [(3,t128214),(4,t128215),(6,t128216),(8,t128217)])
theorem t88750_ok : checkTreeNode 11 72 10 [1,5,3,0,0,7,0,4,0,2] [] [] t88750 = true := by
  dsimp only [t88750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128213_ok,t128214_ok,t128215_ok,t128216_ok,t128217_ok]
  decide +kernel
def t88749 : CertTree := (.branch false t128208 [(3,t128209),(5,t128210),(6,t128211),(8,t128212)])
theorem t88749_ok : checkTreeNode 11 72 10 [1,5,3,0,7,0,0,4,0,2] [] [] t88749 = true := by
  dsimp only [t88749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128208_ok,t128209_ok,t128210_ok,t128211_ok,t128212_ok]
  decide +kernel
def t88748 : CertTree := (.conflictDup 4 6 7 9)
theorem t88748_ok : checkTreeNode 11 72 10 [1,0,3,0,8,6,4,9,5,2] [] [] t88748 = true := by
  decide +kernel
def t88747 : CertTree := (.advance 5 7 t128207)
theorem t88747_ok : checkTreeNode 11 72 10 [1,0,3,9,8,6,4,0,5,2] [] [] t88747 = true := by
  dsimp only [t88747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128207_ok]
  decide +kernel
def t88746 : CertTree := (.conflictDup 0 2 5 7)
theorem t88746_ok : checkTreeNode 11 72 10 [1,9,3,0,8,6,4,0,5,2] [] [] t88746 = true := by
  decide +kernel
def t88745 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t88745_ok : checkTreeNode 11 72 10 [1,0,3,0,8,6,4,0,5,2] [9] [] t88745 = true := by
  decide +kernel
def t88744 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t88744_ok : checkTreeNode 11 72 10 [1,0,3,8,0,6,4,9,5,2] [] [] t88744 = true := by
  decide +kernel
def t88743 : CertTree := (.advance 5 7 t128206)
theorem t88743_ok : checkTreeNode 11 72 10 [1,0,3,8,9,6,4,0,5,2] [] [] t88743 = true := by
  dsimp only [t88743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128206_ok]
  decide +kernel
def t88742 : CertTree := (.conflictDup 0 2 5 7)
theorem t88742_ok : checkTreeNode 11 72 10 [1,9,3,8,0,6,4,0,5,2] [] [] t88742 = true := by
  decide +kernel
def t88741 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t88741_ok : checkTreeNode 11 72 10 [1,0,3,8,0,6,4,0,5,2] [9] [] t88741 = true := by
  decide +kernel
def t88740 : CertTree := (.advance 5 7 t128205)
theorem t88740_ok : checkTreeNode 11 72 10 [1,8,3,0,0,6,4,0,5,2] [] [] t88740 = true := by
  dsimp only [t88740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128205_ok]
  decide +kernel
def t88739 : CertTree := (.conflictDup 4 6 7 10)
theorem t88739_ok : checkTreeNode 11 72 10 [1,0,3,0,6,9,4,8,5,2] [] [] t88739 = true := by
  decide +kernel
def t88738 : CertTree := (.conflictDup 3 5 7 10)
theorem t88738_ok : checkTreeNode 11 72 10 [1,0,3,9,6,0,4,8,5,2] [] [] t88738 = true := by
  decide +kernel
def t88737 : CertTree := (.conflictDup 0 3 7 9)
theorem t88737_ok : checkTreeNode 11 72 10 [1,9,3,0,6,0,4,8,5,2] [] [] t88737 = true := by
  decide +kernel
def t88736 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88736_ok : checkTreeNode 11 72 10 [1,0,3,0,6,0,4,8,5,2] [9] [] t88736 = true := by
  decide +kernel
def t88735 : CertTree := (.conflictDup 4 6 7 9)
theorem t88735_ok : checkTreeNode 11 72 10 [1,0,3,0,6,8,4,9,5,2] [] [] t88735 = true := by
  decide +kernel
def t88734 : CertTree := (.conflictDup 2 4 5 7)
theorem t88734_ok : checkTreeNode 11 72 10 [1,0,3,9,6,8,4,0,5,2] [] [] t88734 = true := by
  decide +kernel
def t88733 : CertTree := (.conflictDup 1 3 5 7)
theorem t88733_ok : checkTreeNode 11 72 10 [1,9,3,0,6,8,4,0,5,2] [] [] t88733 = true := by
  decide +kernel
def t88732 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t88732_ok : checkTreeNode 11 72 10 [1,0,3,0,6,8,4,0,5,2] [9] [] t88732 = true := by
  decide +kernel
def t88731 : CertTree := (.conflictDup 3 5 7 9)
theorem t88731_ok : checkTreeNode 11 72 10 [1,0,3,8,6,0,4,9,5,2] [] [] t88731 = true := by
  decide +kernel
def t88730 : CertTree := (.branch false t128202 [(1,t128203),(7,t128204)])
theorem t88730_ok : checkTreeNode 11 72 10 [1,0,3,8,6,9,4,0,5,2] [] [] t88730 = true := by
  dsimp only [t88730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128202_ok,t128203_ok,t128204_ok]
  decide +kernel
def t88729 : CertTree := (.advance 0 2 t128201)
theorem t88729_ok : checkTreeNode 11 72 10 [1,9,3,8,6,0,4,0,5,2] [] [] t88729 = true := by
  dsimp only [t88729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128201_ok]
  decide +kernel
def t88728 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t88728_ok : checkTreeNode 11 72 10 [1,0,3,8,6,0,4,0,5,2] [9] [] t88728 = true := by
  decide +kernel
def t88727 : CertTree := (.branch false t128197 [(3,t128198),(5,t128199),(7,t128200)])
theorem t88727_ok : checkTreeNode 11 72 10 [1,8,3,0,6,0,4,0,5,2] [] [] t88727 = true := by
  dsimp only [t88727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128197_ok,t128198_ok,t128199_ok,t128200_ok]
  decide +kernel
def t88726 : CertTree := (.branch false t128193 [(1,t128194),(4,t128195),(5,t128196)])
theorem t88726_ok : checkTreeNode 11 72 10 [1,0,3,6,0,0,4,8,5,2] [] [] t88726 = true := by
  dsimp only [t88726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128193_ok,t128194_ok,t128195_ok,t128196_ok]
  decide +kernel
def t88725 : CertTree := (.branch false t128189 [(1,t128190),(4,t128191),(7,t128192)])
theorem t88725_ok : checkTreeNode 11 72 10 [1,0,3,6,0,8,4,0,5,2] [] [] t88725 = true := by
  dsimp only [t88725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128189_ok,t128190_ok,t128191_ok,t128192_ok]
  decide +kernel
def t88724 : CertTree := (.branch false t128185 [(1,t128186),(5,t128187),(7,t128188)])
theorem t88724_ok : checkTreeNode 11 72 10 [1,0,3,6,8,0,4,0,5,2] [] [] t88724 = true := by
  dsimp only [t88724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128185_ok,t128186_ok,t128187_ok,t128188_ok]
  decide +kernel
def t53287 : CertTree := (.branch false t88769 [(1,t88770),(4,t88771),(8,t88772)])
theorem t53287_ok : checkTreeNode 11 72 9 [1,0,3,5,0,7,6,4,0,2] [] [] t53287 = true := by
  dsimp only [t53287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88769_ok,t88770_ok,t88771_ok,t88772_ok]
  decide +kernel
def t53286 : CertTree := (.branch false t88765 [(1,t88766),(5,t88767),(8,t88768)])
theorem t53286_ok : checkTreeNode 11 72 9 [1,0,3,5,7,0,6,4,0,2] [] [] t53286 = true := by
  dsimp only [t53286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88765_ok,t88766_ok,t88767_ok,t88768_ok]
  decide +kernel
def t53285 : CertTree := (.advance 8 10 t88764)
theorem t53285_ok : checkTreeNode 11 72 9 [1,0,3,5,0,6,0,4,7,2] [] [] t53285 = true := by
  dsimp only [t53285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88764_ok]
  decide +kernel
def t53284 : CertTree := (.branch false t88760 [(1,t88761),(4,t88762),(8,t88763)])
theorem t53284_ok : checkTreeNode 11 72 9 [1,0,3,5,0,6,7,4,0,2] [] [] t53284 = true := by
  dsimp only [t53284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88760_ok,t88761_ok,t88762_ok,t88763_ok]
  decide +kernel
def t53283 : CertTree := (.branch false t88756 [(1,t88757),(6,t88758),(8,t88759)])
theorem t53283_ok : checkTreeNode 11 72 9 [1,0,3,5,7,6,0,4,0,2] [] [] t53283 = true := by
  dsimp only [t53283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88756_ok,t88757_ok,t88758_ok,t88759_ok]
  decide +kernel
def t53282 : CertTree := (.branch false t88752 [(1,t88753),(6,t88754),(8,t88755)])
theorem t53282_ok : checkTreeNode 11 72 9 [1,0,3,5,6,7,0,4,0,2] [] [] t53282 = true := by
  dsimp only [t53282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88752_ok,t88753_ok,t88754_ok,t88755_ok]
  decide +kernel
def t53281 : CertTree := (.advance 0 3 t88751)
theorem t53281_ok : checkTreeNode 11 72 9 [1,5,3,0,0,0,7,4,0,2] [] [] t53281 = true := by
  dsimp only [t53281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88751_ok]
  decide +kernel
def t53280 : CertTree := (.advance 0 3 t88750)
theorem t53280_ok : checkTreeNode 11 72 9 [1,5,3,0,0,7,0,4,0,2] [] [] t53280 = true := by
  dsimp only [t53280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88750_ok]
  decide +kernel
def t53279 : CertTree := (.advance 0 3 t88749)
theorem t53279_ok : checkTreeNode 11 72 9 [1,5,3,0,7,0,0,4,0,2] [] [] t53279 = true := by
  dsimp only [t53279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88749_ok]
  decide +kernel
def t53278 : CertTree := (.dual 10000 [(806,p 0x44d1883122082),(968,p 0x34b10830e1882),(323,p 0x34910830e1882)] [])
theorem t53278_ok : checkTreeNode 11 72 9 [1,0,3,0,0,6,4,8,5,2] [] [] t53278 = true := by
  decide +kernel
def t53277 : CertTree := (.branch false t88745 [(1,t88746),(3,t88747),(7,t88748)])
theorem t53277_ok : checkTreeNode 11 72 9 [1,0,3,0,8,6,4,0,5,2] [] [] t53277 = true := by
  dsimp only [t53277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88745_ok,t88746_ok,t88747_ok,t88748_ok]
  decide +kernel
def t53276 : CertTree := (.branch false t88741 [(1,t88742),(4,t88743),(7,t88744)])
theorem t53276_ok : checkTreeNode 11 72 9 [1,0,3,8,0,6,4,0,5,2] [] [] t53276 = true := by
  dsimp only [t53276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88741_ok,t88742_ok,t88743_ok,t88744_ok]
  decide +kernel
def t53275 : CertTree := (.advance 0 2 t88740)
theorem t53275_ok : checkTreeNode 11 72 9 [1,8,3,0,0,6,4,0,5,2] [] [] t53275 = true := by
  dsimp only [t53275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88740_ok]
  decide +kernel
def t53274 : CertTree := (.dual 5001 [(682,p 0x54a41c420c3cd1483122082),(227,p 0x10840d10840e1882)] [])
theorem t53274_ok : checkTreeNode 11 72 9 [1,0,3,0,0,6,4,0,5,2] [8] [] t53274 = true := by
  decide +kernel
def t53273 : CertTree := (.branch false t88736 [(1,t88737),(3,t88738),(5,t88739)])
theorem t53273_ok : checkTreeNode 11 72 9 [1,0,3,0,6,0,4,8,5,2] [] [] t53273 = true := by
  dsimp only [t53273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88736_ok,t88737_ok,t88738_ok,t88739_ok]
  decide +kernel
def t53272 : CertTree := (.branch false t88732 [(1,t88733),(3,t88734),(7,t88735)])
theorem t53272_ok : checkTreeNode 11 72 9 [1,0,3,0,6,8,4,0,5,2] [] [] t53272 = true := by
  dsimp only [t53272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88732_ok,t88733_ok,t88734_ok,t88735_ok]
  decide +kernel
def t53271 : CertTree := (.branch false t88728 [(1,t88729),(5,t88730),(7,t88731)])
theorem t53271_ok : checkTreeNode 11 72 9 [1,0,3,8,6,0,4,0,5,2] [] [] t53271 = true := by
  dsimp only [t53271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88728_ok,t88729_ok,t88730_ok,t88731_ok]
  decide +kernel
def t53270 : CertTree := (.advance 0 2 t88727)
theorem t53270_ok : checkTreeNode 11 72 9 [1,8,3,0,6,0,4,0,5,2] [] [] t53270 = true := by
  dsimp only [t53270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88727_ok]
  decide +kernel
def t53269 : CertTree := (.dual 10000 [(833,p 0x54a41c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t53269_ok : checkTreeNode 11 72 9 [1,0,3,0,6,0,4,0,5,2] [8] [] t53269 = true := by
  decide +kernel
def t53268 : CertTree := (.advance 2 4 t88726)
theorem t53268_ok : checkTreeNode 11 72 9 [1,0,3,6,0,0,4,8,5,2] [] [] t53268 = true := by
  dsimp only [t53268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88726_ok]
  decide +kernel
def t53267 : CertTree := (.advance 2 4 t88725)
theorem t53267_ok : checkTreeNode 11 72 9 [1,0,3,6,0,8,4,0,5,2] [] [] t53267 = true := by
  dsimp only [t53267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88725_ok]
  decide +kernel
def t53266 : CertTree := (.advance 2 4 t88724)
theorem t53266_ok : checkTreeNode 11 72 9 [1,0,3,6,8,0,4,0,5,2] [] [] t53266 = true := by
  dsimp only [t53266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88724_ok]
  decide +kernel
def t53265 : CertTree := (.conflictDup 0 2 2 4)
theorem t53265_ok : checkTreeNode 11 72 9 [1,8,3,6,0,0,4,0,5,2] [] [] t53265 = true := by
  decide +kernel
def t53264 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t53264_ok : checkTreeNode 11 72 9 [1,0,3,6,0,0,4,0,5,2] [8] [] t53264 = true := by
  decide +kernel
def t27316 : CertTree := (.dual 10002 [(1667,p 0x896294814a3122082),(5000,p 0x1a294a)] [])
theorem t27316_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,6,4,7,2] [] [] t27316 = true := by
  decide +kernel
def t27315 : CertTree := (.advance 2 4 t53287)
theorem t27315_ok : checkTreeNode 11 72 8 [1,0,3,5,0,7,6,4,0,2] [] [] t27315 = true := by
  dsimp only [t27315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53287_ok]
  decide +kernel
def t27314 : CertTree := (.advance 2 4 t53286)
theorem t27314_ok : checkTreeNode 11 72 8 [1,0,3,5,7,0,6,4,0,2] [] [] t27314 = true := by
  dsimp only [t27314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53286_ok]
  decide +kernel
def t27313 : CertTree := (.conflictDup 1 3 6 8)
theorem t27313_ok : checkTreeNode 11 72 8 [1,7,3,5,0,0,6,4,0,2] [] [] t27313 = true := by
  decide +kernel
def t27312 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t27312_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,6,4,0,2] [7] [] t27312 = true := by
  decide +kernel
def t27311 : CertTree := (.advance 2 4 t53285)
theorem t27311_ok : checkTreeNode 11 72 8 [1,0,3,5,0,6,0,4,7,2] [] [] t27311 = true := by
  dsimp only [t27311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53285_ok]
  decide +kernel
def t27310 : CertTree := (.advance 2 4 t53284)
theorem t27310_ok : checkTreeNode 11 72 8 [1,0,3,5,0,6,7,4,0,2] [] [] t27310 = true := by
  dsimp only [t27310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53284_ok]
  decide +kernel
def t27309 : CertTree := (.advance 2 4 t53283)
theorem t27309_ok : checkTreeNode 11 72 8 [1,0,3,5,7,6,0,4,0,2] [] [] t27309 = true := by
  dsimp only [t27309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53283_ok]
  decide +kernel
def t27308 : CertTree := (.conflictDup 0 2 2 4)
theorem t27308_ok : checkTreeNode 11 72 8 [1,7,3,5,0,6,0,4,0,2] [] [] t27308 = true := by
  decide +kernel
def t27307 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27307_ok : checkTreeNode 11 72 8 [1,0,3,5,0,6,0,4,0,2] [7] [] t27307 = true := by
  decide +kernel
def t27306 : CertTree := (.conflictDup 3 5 7 9)
theorem t27306_ok : checkTreeNode 11 72 8 [1,0,3,5,6,0,0,4,7,2] [] [] t27306 = true := by
  decide +kernel
def t27305 : CertTree := (.conflictDup 3 5 6 8)
theorem t27305_ok : checkTreeNode 11 72 8 [1,0,3,5,6,0,7,4,0,2] [] [] t27305 = true := by
  decide +kernel
def t27304 : CertTree := (.advance 2 4 t53282)
theorem t27304_ok : checkTreeNode 11 72 8 [1,0,3,5,6,7,0,4,0,2] [] [] t27304 = true := by
  dsimp only [t27304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53282_ok]
  decide +kernel
def t27303 : CertTree := (.conflictDup 0 3 3 5)
theorem t27303_ok : checkTreeNode 11 72 8 [1,7,3,5,6,0,0,4,0,2] [] [] t27303 = true := by
  decide +kernel
def t27302 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27302_ok : checkTreeNode 11 72 8 [1,0,3,5,6,0,0,4,0,2] [7] [] t27302 = true := by
  decide +kernel
def t27301 : CertTree := (.conflictDup 0 3 8 10)
theorem t27301_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,0,4,7,2] [] [] t27301 = true := by
  decide +kernel
def t27300 : CertTree := (.advance 1 3 t53281)
theorem t27300_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,7,4,0,2] [] [] t27300 = true := by
  dsimp only [t27300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53281_ok]
  decide +kernel
def t27299 : CertTree := (.advance 1 3 t53280)
theorem t27299_ok : checkTreeNode 11 72 8 [1,5,3,0,0,7,0,4,0,2] [] [] t27299 = true := by
  dsimp only [t27299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53280_ok]
  decide +kernel
def t27298 : CertTree := (.advance 1 3 t53279)
theorem t27298_ok : checkTreeNode 11 72 8 [1,5,3,0,7,0,0,4,0,2] [] [] t27298 = true := by
  dsimp only [t27298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53279_ok]
  decide +kernel
def t27297 : CertTree := (.dual 3 [(1,p 0x1525282279a2948)] [])
theorem t27297_ok : checkTreeNode 11 72 8 [1,5,3,7,0,0,0,4,0,2] [] [] t27297 = true := by
  decide +kernel
def t27296 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t27296_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,0,4,0,2] [7] [] t27296 = true := by
  decide +kernel
def t27295 : CertTree := (.branch false t53274 [(1,t53275),(3,t53276),(4,t53277),(7,t53278)])
theorem t27295_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,4,0,5,2] [] [] t27295 = true := by
  dsimp only [t27295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53274_ok,t53275_ok,t53276_ok,t53277_ok,t53278_ok]
  decide +kernel
def t27294 : CertTree := (.branch false t53269 [(1,t53270),(3,t53271),(5,t53272),(7,t53273)])
theorem t27294_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,4,0,5,2] [] [] t27294 = true := by
  dsimp only [t27294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53269_ok,t53270_ok,t53271_ok,t53272_ok,t53273_ok]
  decide +kernel
def t27293 : CertTree := (.branch false t53264 [(1,t53265),(4,t53266),(5,t53267),(7,t53268)])
theorem t27293_ok : checkTreeNode 11 72 8 [1,0,3,6,0,0,4,0,5,2] [] [] t27293 = true := by
  dsimp only [t27293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53264_ok,t53265_ok,t53266_ok,t53267_ok,t53268_ok]
  decide +kernel
def t11238 : CertTree := (.conflictDup 2 4 8 10)
theorem t11238_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,0,4,6,2] [] [] t11238 = true := by
  decide +kernel
def t11237 : CertTree := (.branch false t27312 [(1,t27313),(4,t27314),(5,t27315),(8,t27316)])
theorem t11237_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,6,4,0,2] [] [] t11237 = true := by
  dsimp only [t11237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27312_ok,t27313_ok,t27314_ok,t27315_ok,t27316_ok]
  decide +kernel
def t11236 : CertTree := (.branch false t27307 [(1,t27308),(4,t27309),(6,t27310),(8,t27311)])
theorem t11236_ok : checkTreeNode 11 72 7 [1,0,3,5,0,6,0,4,0,2] [] [] t11236 = true := by
  dsimp only [t11236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27307_ok,t27308_ok,t27309_ok,t27310_ok,t27311_ok]
  decide +kernel
def t11235 : CertTree := (.branch false t27302 [(1,t27303),(5,t27304),(6,t27305),(8,t27306)])
theorem t11235_ok : checkTreeNode 11 72 7 [1,0,3,5,6,0,0,4,0,2] [] [] t11235 = true := by
  dsimp only [t11235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27302_ok,t27303_ok,t27304_ok,t27305_ok,t27306_ok]
  decide +kernel
def t11234 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t11234_ok : checkTreeNode 11 72 7 [1,6,3,5,0,0,0,4,0,2] [] [] t11234 = true := by
  decide +kernel
def t11233 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t11233_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,0,4,0,2] [6] [] t11233 = true := by
  decide +kernel
def t11232 : CertTree := (.branch false t27296 [(3,t27297),(4,t27298),(5,t27299),(6,t27300),(8,t27301)])
theorem t11232_ok : checkTreeNode 11 72 7 [1,5,3,0,0,0,0,4,0,2] [] [] t11232 = true := by
  dsimp only [t11232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27296_ok,t27297_ok,t27298_ok,t27299_ok,t27300_ok,t27301_ok]
  decide +kernel
def t11231 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t11231_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,4,6,5,2] [] [] t11231 = true := by
  decide +kernel
def t11230 : CertTree := (.advance 8 10 t27295)
theorem t11230_ok : checkTreeNode 11 72 7 [1,0,3,0,0,6,4,0,5,2] [] [] t11230 = true := by
  dsimp only [t11230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27295_ok]
  decide +kernel
def t11229 : CertTree := (.advance 8 10 t27294)
theorem t11229_ok : checkTreeNode 11 72 7 [1,0,3,0,6,0,4,0,5,2] [] [] t11229 = true := by
  dsimp only [t11229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27294_ok]
  decide +kernel
def t11228 : CertTree := (.advance 8 10 t27293)
theorem t11228_ok : checkTreeNode 11 72 7 [1,0,3,6,0,0,4,0,5,2] [] [] t11228 = true := by
  dsimp only [t11228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27293_ok]
  decide +kernel
def t11227 : CertTree := (.conflictDup 0 2 8 10)
theorem t11227_ok : checkTreeNode 11 72 7 [1,6,3,0,0,0,4,0,5,2] [] [] t11227 = true := by
  decide +kernel
def t11226 : CertTree := (.dual 10001 [(161,p 0xa94839544f1883162882),(968,p 0xa9483913cd1483122082),(323,p 0xa92838f3cb10830e1882),(322,p 0x3cb10840a1082),(161,p 0x34b10840a1082),(323,p 0xd14a50a1082)] [])
theorem t11226_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,4,0,5,2] [6] [] t11226 = true := by
  decide +kernel
def t3569 : CertTree := (.branch false t11233 [(1,t11234),(4,t11235),(5,t11236),(6,t11237),(8,t11238)])
theorem t3569_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,0,4,0,2] [] [] t3569 = true := by
  dsimp only [t3569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11233_ok,t11234_ok,t11235_ok,t11236_ok,t11237_ok,t11238_ok]
  decide +kernel
def t3568 : CertTree := (.advance 0 2 t11232)
theorem t3568_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,0,4,0,2] [] [] t3568 = true := by
  dsimp only [t3568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11232_ok]
  decide +kernel
def t3567 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t3567_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,4,0,2] [5] [] t3567 = true := by
  decide +kernel
def t3566 : CertTree := (.branch false t11226 [(1,t11227),(3,t11228),(4,t11229),(5,t11230),(7,t11231)])
theorem t3566_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,4,0,5,2] [] [] t3566 = true := by
  dsimp only [t3566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11226_ok,t11227_ok,t11228_ok,t11229_ok,t11230_ok,t11231_ok]
  decide +kernel
end Pure11L72
