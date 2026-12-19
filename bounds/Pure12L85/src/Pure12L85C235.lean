import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203270 : CertTree := (.conflictDup 6 8 8 11)
theorem t203270_ok : checkTreeNode 12 85 15 [1,8,3,0,10,5,13,7,14,2,4] [] [] t203270 = true := by
  decide +kernel
def t203269 : CertTree := (.conflictDup 1 4 5 8)
theorem t203269_ok : checkTreeNode 12 85 15 [1,8,3,14,10,5,13,7,0,2,4] [] [] t203269 = true := by
  decide +kernel
def t203268 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203268_ok : checkTreeNode 12 85 15 [1,8,3,0,10,5,13,7,0,2,4] [14] [] t203268 = true := by
  decide +kernel
def t190495 : CertTree := (.conflictDup 4 6 8 10)
theorem t190495_ok : checkTreeNode 12 85 14 [1,8,3,0,10,5,0,7,13,2,4] [] [] t190495 = true := by
  decide +kernel
def t190494 : CertTree := (.branch false t203268 [(3,t203269),(8,t203270)])
theorem t190494_ok : checkTreeNode 12 85 14 [1,8,3,0,10,5,13,7,0,2,4] [] [] t190494 = true := by
  dsimp only [t190494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203268_ok,t203269_ok,t203270_ok]
  decide +kernel
def t190493 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t190493_ok : checkTreeNode 12 85 14 [1,8,3,13,10,5,0,7,0,2,4] [] [] t190493 = true := by
  decide +kernel
def t190492 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190492_ok : checkTreeNode 12 85 14 [1,8,3,0,10,5,0,7,0,2,4] [13] [] t190492 = true := by
  decide +kernel
def t165168 : CertTree := (.branch false t190492 [(3,t190493),(6,t190494),(8,t190495)])
theorem t165168_ok : checkTreeNode 12 85 13 [1,8,3,0,10,5,0,7,0,2,4] [] [] t165168 = true := by
  dsimp only [t165168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190492_ok,t190493_ok,t190494_ok,t190495_ok]
  decide +kernel
def t128369 : CertTree := (.advance 0 3 t165168)
theorem t128369_ok : checkTreeNode 12 85 12 [1,8,3,0,10,5,0,7,0,2,4] [] [] t128369 = true := by
  dsimp only [t128369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165168_ok]
  decide +kernel
def t128368 : CertTree := (.conflictDup 6 8 8 11)
theorem t128368_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,8,9,11,2,4] [] [] t128368 = true := by
  decide +kernel
def t128367 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t128367_ok : checkTreeNode 12 85 12 [1,0,3,7,11,5,8,9,0,2,4] [] [] t128367 = true := by
  decide +kernel
def t128366 : CertTree := (.conflictDup 0 4 5 8)
theorem t128366_ok : checkTreeNode 12 85 12 [1,11,3,7,0,5,8,9,0,2,4] [] [] t128366 = true := by
  decide +kernel
def t128365 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128365_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,8,9,0,2,4] [11] [] t128365 = true := by
  decide +kernel
def t91019 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t91019_ok : checkTreeNode 12 85 11 [1,0,3,0,9,5,8,7,10,2,4] [] [] t91019 = true := by
  decide +kernel
def t91018 : CertTree := (.conflictDup 2 4 5 7)
theorem t91018_ok : checkTreeNode 12 85 11 [1,0,3,10,9,5,8,7,0,2,4] [] [] t91018 = true := by
  decide +kernel
def t91017 : CertTree := (.conflictDup 1 3 5 7)
theorem t91017_ok : checkTreeNode 12 85 11 [1,10,3,0,9,5,8,7,0,2,4] [] [] t91017 = true := by
  decide +kernel
def t91016 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91016_ok : checkTreeNode 12 85 11 [1,0,3,0,9,5,8,7,0,2,4] [10] [] t91016 = true := by
  decide +kernel
def t91015 : CertTree := (.conflictDup 2 4 8 10)
theorem t91015_ok : checkTreeNode 12 85 11 [1,0,3,9,0,5,8,7,10,2,4] [] [] t91015 = true := by
  decide +kernel
def t91014 : CertTree := (.conflictDup 4 6 6 8)
theorem t91014_ok : checkTreeNode 12 85 11 [1,0,3,9,10,5,8,7,0,2,4] [] [] t91014 = true := by
  decide +kernel
def t91013 : CertTree := (.conflictDup 1 3 5 7)
theorem t91013_ok : checkTreeNode 12 85 11 [1,10,3,9,0,5,8,7,0,2,4] [] [] t91013 = true := by
  decide +kernel
def t91012 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91012_ok : checkTreeNode 12 85 11 [1,0,3,9,0,5,8,7,0,2,4] [10] [] t91012 = true := by
  decide +kernel
def t91011 : CertTree := (.conflictDup 6 8 8 11)
theorem t91011_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,9,7,10,2,4] [] [] t91011 = true := by
  decide +kernel
def t91010 : CertTree := (.conflictDup 2 5 5 8)
theorem t91010_ok : checkTreeNode 12 85 11 [1,0,3,10,8,5,9,7,0,2,4] [] [] t91010 = true := by
  decide +kernel
def t91009 : CertTree := (.conflictDup 0 3 5 7)
theorem t91009_ok : checkTreeNode 12 85 11 [1,10,3,0,8,5,9,7,0,2,4] [] [] t91009 = true := by
  decide +kernel
def t91008 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91008_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,9,7,0,2,4] [10] [] t91008 = true := by
  decide +kernel
def t91007 : CertTree := (.conflictDup 6 8 8 11)
theorem t91007_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,9,7,10,2,4] [] [] t91007 = true := by
  decide +kernel
def t91006 : CertTree := (.conflictDup 2 5 5 8)
theorem t91006_ok : checkTreeNode 12 85 11 [1,0,3,8,10,5,9,7,0,2,4] [] [] t91006 = true := by
  decide +kernel
def t91005 : CertTree := (.conflictDup 1 4 5 8)
theorem t91005_ok : checkTreeNode 12 85 11 [1,10,3,8,0,5,9,7,0,2,4] [] [] t91005 = true := by
  decide +kernel
def t91004 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91004_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,9,7,0,2,4] [10] [] t91004 = true := by
  decide +kernel
def t91003 : CertTree := (.conflictDup 0 3 8 10)
theorem t91003_ok : checkTreeNode 12 85 11 [1,8,3,0,0,5,0,7,10,2,4] [] [] t91003 = true := by
  decide +kernel
def t91002 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t91002_ok : checkTreeNode 12 85 11 [1,8,3,0,0,5,10,7,0,2,4] [] [] t91002 = true := by
  decide +kernel
def t91001 : CertTree := (.advance 1 3 t128369)
theorem t91001_ok : checkTreeNode 12 85 11 [1,8,3,0,10,5,0,7,0,2,4] [] [] t91001 = true := by
  dsimp only [t91001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128369_ok]
  decide +kernel
def t91000 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t91000_ok : checkTreeNode 12 85 11 [1,8,3,10,0,5,0,7,0,2,4] [] [] t91000 = true := by
  decide +kernel
def t90999 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t90999_ok : checkTreeNode 12 85 11 [1,8,3,0,0,5,0,7,0,2,4] [10] [] t90999 = true := by
  decide +kernel
def t90998 : CertTree := (.conflictDup 5 7 8 10)
theorem t90998_ok : checkTreeNode 12 85 11 [1,0,3,0,9,5,7,8,10,2,4] [] [] t90998 = true := by
  decide +kernel
def t90997 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t90997_ok : checkTreeNode 12 85 11 [1,0,3,10,9,5,7,8,0,2,4] [] [] t90997 = true := by
  decide +kernel
def t90996 : CertTree := (.conflictDup 0 3 4 6)
theorem t90996_ok : checkTreeNode 12 85 11 [1,10,3,0,9,5,7,8,0,2,4] [] [] t90996 = true := by
  decide +kernel
def t90995 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90995_ok : checkTreeNode 12 85 11 [1,0,3,0,9,5,7,8,0,2,4] [10] [] t90995 = true := by
  decide +kernel
def t90994 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t90994_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,7,10,9,2,4] [] [] t90994 = true := by
  decide +kernel
def t90993 : CertTree := (.conflictDup 2 4 4 6)
theorem t90993_ok : checkTreeNode 12 85 11 [1,0,3,10,8,5,7,0,9,2,4] [] [] t90993 = true := by
  decide +kernel
def t90992 : CertTree := (.conflictDup 0 2 8 10)
theorem t90992_ok : checkTreeNode 12 85 11 [1,10,3,0,8,5,7,0,9,2,4] [] [] t90992 = true := by
  decide +kernel
def t90991 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t90991_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,7,0,9,2,4] [10] [] t90991 = true := by
  decide +kernel
def t90990 : CertTree := (.conflictDup 6 8 8 11)
theorem t90990_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,7,9,10,2,4] [] [] t90990 = true := by
  decide +kernel
def t90989 : CertTree := (.conflictDup 2 5 5 8)
theorem t90989_ok : checkTreeNode 12 85 11 [1,0,3,10,8,5,7,9,0,2,4] [] [] t90989 = true := by
  decide +kernel
def t90988 : CertTree := (.conflictDup 1 3 4 6)
theorem t90988_ok : checkTreeNode 12 85 11 [1,10,3,0,8,5,7,9,0,2,4] [] [] t90988 = true := by
  decide +kernel
def t90987 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90987_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,7,9,0,2,4] [10] [] t90987 = true := by
  decide +kernel
def t90986 : CertTree := (.conflictDup 6 8 8 11)
theorem t90986_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,7,9,10,2,4] [] [] t90986 = true := by
  decide +kernel
def t90985 : CertTree := (.conflictDup 2 5 5 8)
theorem t90985_ok : checkTreeNode 12 85 11 [1,0,3,8,10,5,7,9,0,2,4] [] [] t90985 = true := by
  decide +kernel
def t90984 : CertTree := (.conflictDup 1 4 5 8)
theorem t90984_ok : checkTreeNode 12 85 11 [1,10,3,8,0,5,7,9,0,2,4] [] [] t90984 = true := by
  decide +kernel
def t90983 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t90983_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,7,9,0,2,4] [10] [] t90983 = true := by
  decide +kernel
def t90982 : CertTree := (.conflictDup 4 6 8 10)
theorem t90982_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,9,8,10,2,4] [] [] t90982 = true := by
  decide +kernel
def t90981 : CertTree := (.conflictDup 3 5 6 8)
theorem t90981_ok : checkTreeNode 12 85 11 [1,0,3,10,7,5,9,8,0,2,4] [] [] t90981 = true := by
  decide +kernel
def t90980 : CertTree := (.conflictDup 0 3 5 7)
theorem t90980_ok : checkTreeNode 12 85 11 [1,10,3,0,7,5,9,8,0,2,4] [] [] t90980 = true := by
  decide +kernel
def t90979 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90979_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,9,8,0,2,4] [10] [] t90979 = true := by
  decide +kernel
def t90978 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t90978_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,8,10,9,2,4] [] [] t90978 = true := by
  decide +kernel
def t90977 : CertTree := (.conflictDup 2 4 5 7)
theorem t90977_ok : checkTreeNode 12 85 11 [1,0,3,10,7,5,8,0,9,2,4] [] [] t90977 = true := by
  decide +kernel
def t90976 : CertTree := (.conflictDup 0 2 8 10)
theorem t90976_ok : checkTreeNode 12 85 11 [1,10,3,0,7,5,8,0,9,2,4] [] [] t90976 = true := by
  decide +kernel
def t90975 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t90975_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,8,0,9,2,4] [10] [] t90975 = true := by
  decide +kernel
def t90974 : CertTree := (.conflictDup 4 6 8 10)
theorem t90974_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,8,9,10,2,4] [] [] t90974 = true := by
  decide +kernel
def t90973 : CertTree := (.conflictDup 3 5 6 8)
theorem t90973_ok : checkTreeNode 12 85 11 [1,0,3,10,7,5,8,9,0,2,4] [] [] t90973 = true := by
  decide +kernel
def t90972 : CertTree := (.conflictDup 1 3 5 7)
theorem t90972_ok : checkTreeNode 12 85 11 [1,10,3,0,7,5,8,9,0,2,4] [] [] t90972 = true := by
  decide +kernel
def t90971 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90971_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,8,9,0,2,4] [10] [] t90971 = true := by
  decide +kernel
def t90970 : CertTree := (.branch false t128365 [(1,t128366),(4,t128367),(8,t128368)])
theorem t90970_ok : checkTreeNode 12 85 11 [1,0,3,7,0,5,8,9,0,2,4] [] [] t90970 = true := by
  dsimp only [t90970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128365_ok,t128366_ok,t128367_ok,t128368_ok]
  decide +kernel
def t54713 : CertTree := (.conflictDup 6 8 8 11)
theorem t54713_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,8,7,9,2,4] [] [] t54713 = true := by
  decide +kernel
def t54712 : CertTree := (.branch false t91016 [(1,t91017),(3,t91018),(8,t91019)])
theorem t54712_ok : checkTreeNode 12 85 10 [1,0,3,0,9,5,8,7,0,2,4] [] [] t54712 = true := by
  dsimp only [t54712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91016_ok,t91017_ok,t91018_ok,t91019_ok]
  decide +kernel
def t54711 : CertTree := (.branch false t91012 [(1,t91013),(4,t91014),(8,t91015)])
theorem t54711_ok : checkTreeNode 12 85 10 [1,0,3,9,0,5,8,7,0,2,4] [] [] t54711 = true := by
  dsimp only [t54711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91012_ok,t91013_ok,t91014_ok,t91015_ok]
  decide +kernel
def t54710 : CertTree := (.conflictDup 0 3 5 7)
theorem t54710_ok : checkTreeNode 12 85 10 [1,9,3,0,0,5,8,7,0,2,4] [] [] t54710 = true := by
  decide +kernel
def t54709 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t54709_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,8,7,0,2,4] [9] [] t54709 = true := by
  decide +kernel
def t54708 : CertTree := (.dual 16 [(3,p 0x1120e60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t54708_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,0,7,9,2,4] [] [] t54708 = true := by
  decide +kernel
def t54707 : CertTree := (.branch false t91008 [(1,t91009),(3,t91010),(8,t91011)])
theorem t54707_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,9,7,0,2,4] [] [] t54707 = true := by
  dsimp only [t54707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91008_ok,t91009_ok,t91010_ok,t91011_ok]
  decide +kernel
def t54706 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t54706_ok : checkTreeNode 12 85 10 [1,0,3,9,8,5,0,7,0,2,4] [] [] t54706 = true := by
  decide +kernel
def t54705 : CertTree := (.conflictDup 0 3 4 6)
theorem t54705_ok : checkTreeNode 12 85 10 [1,9,3,0,8,5,0,7,0,2,4] [] [] t54705 = true := by
  decide +kernel
def t54704 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54704_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,0,7,0,2,4] [9] [] t54704 = true := by
  decide +kernel
def t54703 : CertTree := (.conflictDup 2 4 8 10)
theorem t54703_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,0,7,9,2,4] [] [] t54703 = true := by
  decide +kernel
def t54702 : CertTree := (.branch false t91004 [(1,t91005),(4,t91006),(8,t91007)])
theorem t54702_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,9,7,0,2,4] [] [] t54702 = true := by
  dsimp only [t54702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91004_ok,t91005_ok,t91006_ok,t91007_ok]
  decide +kernel
def t54701 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54701_ok : checkTreeNode 12 85 10 [1,0,3,8,9,5,0,7,0,2,4] [] [] t54701 = true := by
  decide +kernel
def t54700 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t54700_ok : checkTreeNode 12 85 10 [1,9,3,8,0,5,0,7,0,2,4] [] [] t54700 = true := by
  decide +kernel
def t54699 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t54699_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,0,7,0,2,4] [9] [] t54699 = true := by
  decide +kernel
def t54698 : CertTree := (.branch false t90999 [(3,t91000),(4,t91001),(6,t91002),(8,t91003)])
theorem t54698_ok : checkTreeNode 12 85 10 [1,8,3,0,0,5,0,7,0,2,4] [] [] t54698 = true := by
  dsimp only [t54698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90999_ok,t91000_ok,t91001_ok,t91002_ok,t91003_ok]
  decide +kernel
def t54697 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t54697_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,7,9,8,2,4] [] [] t54697 = true := by
  decide +kernel
def t54696 : CertTree := (.conflictDup 4 6 8 11)
theorem t54696_ok : checkTreeNode 12 85 10 [1,0,3,0,9,5,7,0,8,2,4] [] [] t54696 = true := by
  decide +kernel
def t54695 : CertTree := (.conflictDup 2 4 5 7)
theorem t54695_ok : checkTreeNode 12 85 10 [1,0,3,9,0,5,7,0,8,2,4] [] [] t54695 = true := by
  decide +kernel
def t54694 : CertTree := (.conflictDup 0 2 8 10)
theorem t54694_ok : checkTreeNode 12 85 10 [1,9,3,0,0,5,7,0,8,2,4] [] [] t54694 = true := by
  decide +kernel
def t54693 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t54693_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,7,0,8,2,4] [9] [] t54693 = true := by
  decide +kernel
def t54692 : CertTree := (.conflictDup 6 8 8 11)
theorem t54692_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,7,8,9,2,4] [] [] t54692 = true := by
  decide +kernel
def t54691 : CertTree := (.branch false t90995 [(1,t90996),(3,t90997),(8,t90998)])
theorem t54691_ok : checkTreeNode 12 85 10 [1,0,3,0,9,5,7,8,0,2,4] [] [] t54691 = true := by
  dsimp only [t54691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90995_ok,t90996_ok,t90997_ok,t90998_ok]
  decide +kernel
def t54690 : CertTree := (.conflictDup 2 4 5 7)
theorem t54690_ok : checkTreeNode 12 85 10 [1,0,3,9,0,5,7,8,0,2,4] [] [] t54690 = true := by
  decide +kernel
def t54689 : CertTree := (.conflictDup 1 3 5 7)
theorem t54689_ok : checkTreeNode 12 85 10 [1,9,3,0,0,5,7,8,0,2,4] [] [] t54689 = true := by
  decide +kernel
def t54688 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t54688_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,7,8,0,2,4] [9] [] t54688 = true := by
  decide +kernel
def t54687 : CertTree := (.branch false t90991 [(1,t90992),(3,t90993),(7,t90994)])
theorem t54687_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,7,0,9,2,4] [] [] t54687 = true := by
  dsimp only [t54687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90991_ok,t90992_ok,t90993_ok,t90994_ok]
  decide +kernel
def t54686 : CertTree := (.branch false t90987 [(1,t90988),(3,t90989),(8,t90990)])
theorem t54686_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,7,9,0,2,4] [] [] t54686 = true := by
  dsimp only [t54686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90987_ok,t90988_ok,t90989_ok,t90990_ok]
  decide +kernel
def t54685 : CertTree := (.conflictDup 2 4 5 7)
theorem t54685_ok : checkTreeNode 12 85 10 [1,0,3,9,8,5,7,0,0,2,4] [] [] t54685 = true := by
  decide +kernel
def t54684 : CertTree := (.conflictDup 1 3 5 7)
theorem t54684_ok : checkTreeNode 12 85 10 [1,9,3,0,8,5,7,0,0,2,4] [] [] t54684 = true := by
  decide +kernel
def t54683 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t54683_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,7,0,0,2,4] [9] [] t54683 = true := by
  decide +kernel
def t54682 : CertTree := (.conflictDup 2 4 8 10)
theorem t54682_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,7,0,9,2,4] [] [] t54682 = true := by
  decide +kernel
def t54681 : CertTree := (.branch false t90983 [(1,t90984),(4,t90985),(8,t90986)])
theorem t54681_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,7,9,0,2,4] [] [] t54681 = true := by
  dsimp only [t54681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90983_ok,t90984_ok,t90985_ok,t90986_ok]
  decide +kernel
def t54680 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t54680_ok : checkTreeNode 12 85 10 [1,0,3,8,9,5,7,0,0,2,4] [] [] t54680 = true := by
  decide +kernel
def t54679 : CertTree := (.conflictDup 1 3 5 7)
theorem t54679_ok : checkTreeNode 12 85 10 [1,9,3,8,0,5,7,0,0,2,4] [] [] t54679 = true := by
  decide +kernel
def t54678 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t54678_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,7,0,0,2,4] [9] [] t54678 = true := by
  decide +kernel
def t54677 : CertTree := (.dual 16 [(3,p 0x1120e60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t54677_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,0,9,8,2,4] [] [] t54677 = true := by
  decide +kernel
def t54676 : CertTree := (.conflictDup 5 7 8 11)
theorem t54676_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,9,0,8,2,4] [] [] t54676 = true := by
  decide +kernel
def t54675 : CertTree := (.conflictDup 2 4 4 6)
theorem t54675_ok : checkTreeNode 12 85 10 [1,0,3,9,7,5,0,0,8,2,4] [] [] t54675 = true := by
  decide +kernel
def t54674 : CertTree := (.conflictDup 0 2 8 10)
theorem t54674_ok : checkTreeNode 12 85 10 [1,9,3,0,7,5,0,0,8,2,4] [] [] t54674 = true := by
  decide +kernel
def t54673 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t54673_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,0,0,8,2,4] [9] [] t54673 = true := by
  decide +kernel
def t54672 : CertTree := (.dual 16 [(3,p 0x1120e60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t54672_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,0,8,9,2,4] [] [] t54672 = true := by
  decide +kernel
def t54671 : CertTree := (.branch false t90979 [(1,t90980),(3,t90981),(8,t90982)])
theorem t54671_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,9,8,0,2,4] [] [] t54671 = true := by
  dsimp only [t54671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90979_ok,t90980_ok,t90981_ok,t90982_ok]
  decide +kernel
def t54670 : CertTree := (.conflictDup 2 4 4 6)
theorem t54670_ok : checkTreeNode 12 85 10 [1,0,3,9,7,5,0,8,0,2,4] [] [] t54670 = true := by
  decide +kernel
def t54669 : CertTree := (.conflictDup 1 3 4 6)
theorem t54669_ok : checkTreeNode 12 85 10 [1,9,3,0,7,5,0,8,0,2,4] [] [] t54669 = true := by
  decide +kernel
def t54668 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54668_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,0,8,0,2,4] [9] [] t54668 = true := by
  decide +kernel
def t54667 : CertTree := (.branch false t90975 [(1,t90976),(3,t90977),(7,t90978)])
theorem t54667_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,8,0,9,2,4] [] [] t54667 = true := by
  dsimp only [t54667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90975_ok,t90976_ok,t90977_ok,t90978_ok]
  decide +kernel
def t54666 : CertTree := (.branch false t90971 [(1,t90972),(3,t90973),(8,t90974)])
theorem t54666_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,8,9,0,2,4] [] [] t54666 = true := by
  dsimp only [t54666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90971_ok,t90972_ok,t90973_ok,t90974_ok]
  decide +kernel
def t54665 : CertTree := (.conflictDup 2 4 4 6)
theorem t54665_ok : checkTreeNode 12 85 10 [1,0,3,9,7,5,8,0,0,2,4] [] [] t54665 = true := by
  decide +kernel
def t54664 : CertTree := (.conflictDup 0 3 5 7)
theorem t54664_ok : checkTreeNode 12 85 10 [1,9,3,0,7,5,8,0,0,2,4] [] [] t54664 = true := by
  decide +kernel
def t54663 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t54663_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,8,0,0,2,4] [9] [] t54663 = true := by
  decide +kernel
def t54662 : CertTree := (.dual 40 [(3,p 0x2e4a0e21061e314818a3122082),(3,p 0x2e420e21061e314814a3122082),(1,p 0x421014a50e1882)] [])
theorem t54662_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,8,0,9,2,4] [] [] t54662 = true := by
  decide +kernel
def t54661 : CertTree := (.advance 2 4 t90970)
theorem t54661_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,8,9,0,2,4] [] [] t54661 = true := by
  dsimp only [t54661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90970_ok]
  decide +kernel
def t54660 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t54660_ok : checkTreeNode 12 85 10 [1,0,3,7,9,5,8,0,0,2,4] [] [] t54660 = true := by
  decide +kernel
def t54659 : CertTree := (.conflictDup 0 3 5 7)
theorem t54659_ok : checkTreeNode 12 85 10 [1,9,3,7,0,5,8,0,0,2,4] [] [] t54659 = true := by
  decide +kernel
def t54658 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t54658_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,8,0,0,2,4] [9] [] t54658 = true := by
  decide +kernel
def t29183 : CertTree := (.dual 10000 [(111,p 0x2e59cc44d1883122082),(1111,p 0x2641cc3cd1483122082),(667,p 0x88e730d14840e1882)] [])
theorem t29183_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,0,8,7,2,4] [] [] t29183 = true := by
  decide +kernel
def t29182 : CertTree := (.conflictDup 5 7 8 11)
theorem t29182_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,8,0,7,2,4] [] [] t29182 = true := by
  decide +kernel
def t29181 : CertTree := (.conflictDup 4 6 8 11)
theorem t29181_ok : checkTreeNode 12 85 9 [1,0,3,0,8,5,0,0,7,2,4] [] [] t29181 = true := by
  decide +kernel
def t29180 : CertTree := (.dual 10002 [(909,p 0x5d320e61e314818a3122082),(455,p 0x5d320e61e314814a3122082),(454,p 0x89e39cc18a50e1882),(909,p 0x39ce)] [])
theorem t29180_ok : checkTreeNode 12 85 9 [1,0,3,8,0,5,0,0,7,2,4] [] [] t29180 = true := by
  decide +kernel
def t29179 : CertTree := (.conflictDup 0 2 8 10)
theorem t29179_ok : checkTreeNode 12 85 9 [1,8,3,0,0,5,0,0,7,2,4] [] [] t29179 = true := by
  decide +kernel
def t29178 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t29178_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,0,0,7,2,4] [8] [] t29178 = true := by
  decide +kernel
def t29177 : CertTree := (.dual 10000 [(111,p 0x2e59cc44d1883122082),(1111,p 0x2641cc3cd1483122082),(667,p 0x88e730d14840e1882)] [])
theorem t29177_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,0,7,8,2,4] [] [] t29177 = true := by
  decide +kernel
def t29176 : CertTree := (.branch false t54709 [(1,t54710),(3,t54711),(4,t54712),(8,t54713)])
theorem t29176_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,8,7,0,2,4] [] [] t29176 = true := by
  dsimp only [t29176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54709_ok,t54710_ok,t54711_ok,t54712_ok,t54713_ok]
  decide +kernel
def t29175 : CertTree := (.branch false t54704 [(1,t54705),(3,t54706),(6,t54707),(8,t54708)])
theorem t29175_ok : checkTreeNode 12 85 9 [1,0,3,0,8,5,0,7,0,2,4] [] [] t29175 = true := by
  dsimp only [t29175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54704_ok,t54705_ok,t54706_ok,t54707_ok,t54708_ok]
  decide +kernel
def t29174 : CertTree := (.branch false t54699 [(1,t54700),(4,t54701),(6,t54702),(8,t54703)])
theorem t29174_ok : checkTreeNode 12 85 9 [1,0,3,8,0,5,0,7,0,2,4] [] [] t29174 = true := by
  dsimp only [t29174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54699_ok,t54700_ok,t54701_ok,t54702_ok,t54703_ok]
  decide +kernel
def t29173 : CertTree := (.advance 0 2 t54698)
theorem t29173_ok : checkTreeNode 12 85 9 [1,8,3,0,0,5,0,7,0,2,4] [] [] t29173 = true := by
  dsimp only [t29173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54698_ok]
  decide +kernel
def t29172 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29172_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,0,7,0,2,4] [8] [] t29172 = true := by
  decide +kernel
def t29171 : CertTree := (.branch false t54693 [(1,t54694),(3,t54695),(4,t54696),(7,t54697)])
theorem t29171_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,7,0,8,2,4] [] [] t29171 = true := by
  dsimp only [t29171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54693_ok,t54694_ok,t54695_ok,t54696_ok,t54697_ok]
  decide +kernel
def t29170 : CertTree := (.branch false t54688 [(1,t54689),(3,t54690),(4,t54691),(8,t54692)])
theorem t29170_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,7,8,0,2,4] [] [] t29170 = true := by
  dsimp only [t29170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54688_ok,t54689_ok,t54690_ok,t54691_ok,t54692_ok]
  decide +kernel
def t29169 : CertTree := (.branch false t54683 [(1,t54684),(3,t54685),(7,t54686),(8,t54687)])
theorem t29169_ok : checkTreeNode 12 85 9 [1,0,3,0,8,5,7,0,0,2,4] [] [] t29169 = true := by
  dsimp only [t29169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54683_ok,t54684_ok,t54685_ok,t54686_ok,t54687_ok]
  decide +kernel
def t29168 : CertTree := (.branch false t54678 [(1,t54679),(4,t54680),(7,t54681),(8,t54682)])
theorem t29168_ok : checkTreeNode 12 85 9 [1,0,3,8,0,5,7,0,0,2,4] [] [] t29168 = true := by
  dsimp only [t29168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54678_ok,t54679_ok,t54680_ok,t54681_ok,t54682_ok]
  decide +kernel
def t29167 : CertTree := (.conflictDup 0 3 5 7)
theorem t29167_ok : checkTreeNode 12 85 9 [1,8,3,0,0,5,7,0,0,2,4] [] [] t29167 = true := by
  decide +kernel
def t29166 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t29166_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,7,0,0,2,4] [8] [] t29166 = true := by
  decide +kernel
def t29165 : CertTree := (.branch false t54673 [(1,t54674),(3,t54675),(6,t54676),(7,t54677)])
theorem t29165_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,0,0,8,2,4] [] [] t29165 = true := by
  dsimp only [t29165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54673_ok,t54674_ok,t54675_ok,t54676_ok,t54677_ok]
  decide +kernel
def t29164 : CertTree := (.branch false t54668 [(1,t54669),(3,t54670),(6,t54671),(8,t54672)])
theorem t29164_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,0,8,0,2,4] [] [] t29164 = true := by
  dsimp only [t29164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54668_ok,t54669_ok,t54670_ok,t54671_ok,t54672_ok]
  decide +kernel
def t29163 : CertTree := (.branch false t54663 [(1,t54664),(3,t54665),(7,t54666),(8,t54667)])
theorem t29163_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,8,0,0,2,4] [] [] t29163 = true := by
  dsimp only [t29163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54663_ok,t54664_ok,t54665_ok,t54666_ok,t54667_ok]
  decide +kernel
def t29162 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29162_ok : checkTreeNode 12 85 9 [1,0,3,8,7,5,0,0,0,2,4] [] [] t29162 = true := by
  decide +kernel
def t29161 : CertTree := (.conflictDup 0 3 4 6)
theorem t29161_ok : checkTreeNode 12 85 9 [1,8,3,0,7,5,0,0,0,2,4] [] [] t29161 = true := by
  decide +kernel
def t29160 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29160_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,0,0,0,2,4] [8] [] t29160 = true := by
  decide +kernel
def t29159 : CertTree := (.conflictDup 2 4 8 10)
theorem t29159_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,0,0,8,2,4] [] [] t29159 = true := by
  decide +kernel
def t29158 : CertTree := (.dual 10002 [(417,p 0xb96941320e61e314818a3122082),(416,p 0xb96941120e61e314818a3122082),(417,p 0xb96941120e61e314814a3122082),(417,p 0xb94941120e61a294814a3122082)] [])
theorem t29158_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,0,8,0,2,4] [] [] t29158 = true := by
  decide +kernel
def t29157 : CertTree := (.branch false t54658 [(1,t54659),(4,t54660),(7,t54661),(8,t54662)])
theorem t29157_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,8,0,0,2,4] [] [] t29157 = true := by
  dsimp only [t29157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54658_ok,t54659_ok,t54660_ok,t54661_ok,t54662_ok]
  decide +kernel
def t29156 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29156_ok : checkTreeNode 12 85 9 [1,0,3,7,8,5,0,0,0,2,4] [] [] t29156 = true := by
  decide +kernel
def t29155 : CertTree := (.dual 10000 [(769,p 0x175511ce61a2948),(1539,p 0x5513c7398314a),(1538,p 0x1544739c294a),(3077,p 0x44739c294a)] [])
theorem t29155_ok : checkTreeNode 12 85 9 [1,8,3,7,0,5,0,0,0,2,4] [] [] t29155 = true := by
  decide +kernel
def t29154 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t29154_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,0,0,0,2,4] [8] [] t29154 = true := by
  decide +kernel
def t14839 : CertTree := (.branch false t29178 [(1,t29179),(3,t29180),(4,t29181),(6,t29182),(7,t29183)])
theorem t14839_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,0,7,2,4] [] [] t14839 = true := by
  dsimp only [t14839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29178_ok,t29179_ok,t29180_ok,t29181_ok,t29182_ok,t29183_ok]
  decide +kernel
def t14838 : CertTree := (.branch false t29172 [(1,t29173),(3,t29174),(4,t29175),(6,t29176),(8,t29177)])
theorem t14838_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,7,0,2,4] [] [] t14838 = true := by
  dsimp only [t14838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29172_ok,t29173_ok,t29174_ok,t29175_ok,t29176_ok,t29177_ok]
  decide +kernel
def t14837 : CertTree := (.branch false t29166 [(1,t29167),(3,t29168),(4,t29169),(7,t29170),(8,t29171)])
theorem t14837_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,7,0,0,2,4] [] [] t14837 = true := by
  dsimp only [t14837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29166_ok,t29167_ok,t29168_ok,t29169_ok,t29170_ok,t29171_ok]
  decide +kernel
def t14836 : CertTree := (.branch false t29160 [(1,t29161),(3,t29162),(6,t29163),(7,t29164),(8,t29165)])
theorem t14836_ok : checkTreeNode 12 85 8 [1,0,3,0,7,5,0,0,0,2,4] [] [] t14836 = true := by
  dsimp only [t14836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29160_ok,t29161_ok,t29162_ok,t29163_ok,t29164_ok,t29165_ok]
  decide +kernel
def t14835 : CertTree := (.branch false t29154 [(1,t29155),(4,t29156),(6,t29157),(7,t29158),(8,t29159)])
theorem t14835_ok : checkTreeNode 12 85 8 [1,0,3,7,0,5,0,0,0,2,4] [] [] t14835 = true := by
  dsimp only [t14835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29154_ok,t29155_ok,t29156_ok,t29157_ok,t29158_ok,t29159_ok]
  decide +kernel
def t14834 : CertTree := (.dual 5 [(1,p 0x5d14473986922106),(1,p 0x1544739c6922106),(1,p 0x111ce7162108)] [])
theorem t14834_ok : checkTreeNode 12 85 8 [1,7,3,0,0,5,0,0,0,2,4] [] [] t14834 = true := by
  decide +kernel
def t14833 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t14833_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,0,0,2,4] [7] [] t14833 = true := by
  decide +kernel
def t6935 : CertTree := (.branch false t14833 [(1,t14834),(3,t14835),(4,t14836),(6,t14837),(7,t14838),(8,t14839)])
theorem t6935_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,0,0,2,4] [] [] t6935 = true := by
  dsimp only [t6935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14833_ok,t14834_ok,t14835_ok,t14836_ok,t14837_ok,t14838_ok,t14839_ok]
  decide +kernel
def t2616 : CertTree := (.advance 9 11 t6935)
theorem t2616_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,0,0,0,2,4] [] [] t2616 = true := by
  dsimp only [t2616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6935_ok]
  decide +kernel
end Pure12L85
