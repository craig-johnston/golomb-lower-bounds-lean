import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230045 : CertTree := (.conflictDup 0 4 6 9)
theorem t230045_ok : checkTreeNode 11 72 18 [1,6,3,17,5,8,11,4,12,2] [] [] t230045 = true := by
  decide +kernel
def t230044 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t230044_ok : checkTreeNode 11 72 18 [1,6,3,0,5,8,11,4,12,2] [17] [] t230044 = true := by
  decide +kernel
def t229099 : CertTree := (.conflictDup 1 4 6 10)
theorem t229099_ok : checkTreeNode 11 72 17 [1,6,3,16,5,14,8,4,11,2] [] [] t229099 = true := by
  decide +kernel
def t229098 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t229098_ok : checkTreeNode 11 72 17 [1,6,3,0,5,14,8,4,11,2] [16] [] t229098 = true := by
  decide +kernel
def t229097 : CertTree := (.branch false t230044 [(3,t230045)])
theorem t229097_ok : checkTreeNode 11 72 17 [1,6,3,0,5,8,11,4,12,2] [] [] t229097 = true := by
  dsimp only [t229097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230044_ok,t230045_ok]
  decide +kernel
def t226927 : CertTree := (.branch false t229098 [(3,t229099)])
theorem t226927_ok : checkTreeNode 11 72 16 [1,6,3,0,5,14,8,4,11,2] [] [] t226927 = true := by
  dsimp only [t226927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229098_ok,t229099_ok]
  decide +kernel
def t226926 : CertTree := (.advance 7 9 t229097)
theorem t226926_ok : checkTreeNode 11 72 16 [1,6,3,0,5,8,11,4,12,2] [] [] t226926 = true := by
  dsimp only [t226926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229097_ok]
  decide +kernel
def t222762 : CertTree := (.conflictDup 4 6 8 10)
theorem t222762_ok : checkTreeNode 11 72 15 [1,6,3,0,11,5,8,4,14,2] [] [] t222762 = true := by
  decide +kernel
def t222761 : CertTree := (.conflictDup 2 4 5 8)
theorem t222761_ok : checkTreeNode 11 72 15 [1,6,3,14,11,5,8,4,0,2] [] [] t222761 = true := by
  decide +kernel
def t222760 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t222760_ok : checkTreeNode 11 72 15 [1,6,3,0,11,5,8,4,0,2] [14] [] t222760 = true := by
  decide +kernel
def t222759 : CertTree := (.advance 7 9 t226927)
theorem t222759_ok : checkTreeNode 11 72 15 [1,6,3,0,5,14,8,4,11,2] [] [] t222759 = true := by
  dsimp only [t222759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226927_ok]
  decide +kernel
def t222758 : CertTree := (.conflictDup 2 4 7 10)
theorem t222758_ok : checkTreeNode 11 72 15 [1,6,3,14,5,0,8,4,11,2] [] [] t222758 = true := by
  decide +kernel
def t222757 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t222757_ok : checkTreeNode 11 72 15 [1,6,3,0,5,0,8,4,11,2] [14] [] t222757 = true := by
  decide +kernel
def t222756 : CertTree := (.advance 6 8 t226926)
theorem t222756_ok : checkTreeNode 11 72 15 [1,6,3,0,5,8,11,4,12,2] [] [] t222756 = true := by
  dsimp only [t222756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226926_ok]
  decide +kernel
def t213021 : CertTree := (.conflictDup 5 7 7 10)
theorem t213021_ok : checkTreeNode 11 72 14 [1,7,3,0,6,13,5,4,12,2] [] [] t213021 = true := by
  decide +kernel
def t213020 : CertTree := (.conflictDup 2 4 7 9)
theorem t213020_ok : checkTreeNode 11 72 14 [1,7,3,13,6,0,5,4,12,2] [] [] t213020 = true := by
  decide +kernel
def t213019 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t213019_ok : checkTreeNode 11 72 14 [1,7,3,0,6,0,5,4,12,2] [13] [] t213019 = true := by
  decide +kernel
def t213018 : CertTree := (.conflictDup 5 7 7 9)
theorem t213018_ok : checkTreeNode 11 72 14 [1,7,3,0,6,12,5,4,13,2] [] [] t213018 = true := by
  decide +kernel
def t213017 : CertTree := (.conflictDup 1 4 4 7)
theorem t213017_ok : checkTreeNode 11 72 14 [1,7,3,13,6,12,5,4,0,2] [] [] t213017 = true := by
  decide +kernel
def t213016 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t213016_ok : checkTreeNode 11 72 14 [1,7,3,0,6,12,5,4,0,2] [13] [] t213016 = true := by
  decide +kernel
def t213015 : CertTree := (.conflictDup 2 4 8 10)
theorem t213015_ok : checkTreeNode 11 72 14 [1,7,3,12,6,0,5,4,13,2] [] [] t213015 = true := by
  decide +kernel
def t213014 : CertTree := (.conflictDup 1 4 5 8)
theorem t213014_ok : checkTreeNode 11 72 14 [1,7,3,12,6,13,5,4,0,2] [] [] t213014 = true := by
  decide +kernel
def t213013 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t213013_ok : checkTreeNode 11 72 14 [1,7,3,12,6,0,5,4,0,2] [13] [] t213013 = true := by
  decide +kernel
def t213012 : CertTree := (.branch false t222760 [(3,t222761),(8,t222762)])
theorem t213012_ok : checkTreeNode 11 72 14 [1,6,3,0,11,5,8,4,0,2] [] [] t213012 = true := by
  dsimp only [t213012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222760_ok,t222761_ok,t222762_ok]
  decide +kernel
def t213011 : CertTree := (.branch false t222757 [(3,t222758),(5,t222759)])
theorem t213011_ok : checkTreeNode 11 72 14 [1,6,3,0,5,0,8,4,11,2] [] [] t213011 = true := by
  dsimp only [t213011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222757_ok,t222758_ok,t222759_ok]
  decide +kernel
def t213010 : CertTree := (.conflictDup 5 7 7 10)
theorem t213010_ok : checkTreeNode 11 72 14 [1,6,3,0,5,11,8,4,13,2] [] [] t213010 = true := by
  decide +kernel
def t213009 : CertTree := (.conflictDup 0 4 5 8)
theorem t213009_ok : checkTreeNode 11 72 14 [1,6,3,13,5,11,8,4,0,2] [] [] t213009 = true := by
  decide +kernel
def t213008 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t213008_ok : checkTreeNode 11 72 14 [1,6,3,0,5,11,8,4,0,2] [13] [] t213008 = true := by
  decide +kernel
def t213007 : CertTree := (.conflictDup 2 5 7 10)
theorem t213007_ok : checkTreeNode 11 72 14 [1,6,3,11,5,0,8,4,13,2] [] [] t213007 = true := by
  decide +kernel
def t213006 : CertTree := (.conflictDup 1 5 5 8)
theorem t213006_ok : checkTreeNode 11 72 14 [1,6,3,11,5,13,8,4,0,2] [] [] t213006 = true := by
  decide +kernel
def t213005 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t213005_ok : checkTreeNode 11 72 14 [1,6,3,11,5,0,8,4,0,2] [13] [] t213005 = true := by
  decide +kernel
def t213004 : CertTree := (.advance 8 10 t222756)
theorem t213004_ok : checkTreeNode 11 72 14 [1,6,3,0,5,8,11,4,12,2] [] [] t213004 = true := by
  dsimp only [t213004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222756_ok]
  decide +kernel
def t193875 : CertTree := (.conflictDup 2 5 6 9)
theorem t193875_ok : checkTreeNode 11 72 13 [1,0,3,10,8,6,12,4,5,2] [] [] t193875 = true := by
  decide +kernel
def t193874 : CertTree := (.conflictDup 0 2 2 4)
theorem t193874_ok : checkTreeNode 11 72 13 [1,12,3,10,8,6,0,4,5,2] [] [] t193874 = true := by
  decide +kernel
def t193873 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t193873_ok : checkTreeNode 11 72 13 [1,0,3,10,8,6,0,4,5,2] [12] [] t193873 = true := by
  decide +kernel
def t193872 : CertTree := (.conflictDup 3 5 6 8)
theorem t193872_ok : checkTreeNode 11 72 13 [1,0,3,10,6,8,12,4,5,2] [] [] t193872 = true := by
  decide +kernel
def t193871 : CertTree := (.conflictDup 0 3 3 5)
theorem t193871_ok : checkTreeNode 11 72 13 [1,12,3,10,6,8,0,4,5,2] [] [] t193871 = true := by
  decide +kernel
def t193870 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t193870_ok : checkTreeNode 11 72 13 [1,0,3,10,6,8,0,4,5,2] [12] [] t193870 = true := by
  decide +kernel
def t193869 : CertTree := (.branch false t213019 [(3,t213020),(5,t213021)])
theorem t193869_ok : checkTreeNode 11 72 13 [1,7,3,0,6,0,5,4,12,2] [] [] t193869 = true := by
  dsimp only [t193869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213019_ok,t213020_ok,t213021_ok]
  decide +kernel
def t193868 : CertTree := (.branch false t213016 [(3,t213017),(8,t213018)])
theorem t193868_ok : checkTreeNode 11 72 13 [1,7,3,0,6,12,5,4,0,2] [] [] t193868 = true := by
  dsimp only [t193868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213016_ok,t213017_ok,t213018_ok]
  decide +kernel
def t193867 : CertTree := (.branch false t213013 [(5,t213014),(8,t213015)])
theorem t193867_ok : checkTreeNode 11 72 13 [1,7,3,12,6,0,5,4,0,2] [] [] t193867 = true := by
  dsimp only [t193867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213013_ok,t213014_ok,t213015_ok]
  decide +kernel
def t193866 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t193866_ok : checkTreeNode 11 72 13 [1,7,3,0,6,0,5,4,0,2] [12] [] t193866 = true := by
  decide +kernel
def t193865 : CertTree := (.advance 5 7 t213012)
theorem t193865_ok : checkTreeNode 11 72 13 [1,6,3,0,11,5,8,4,0,2] [] [] t193865 = true := by
  dsimp only [t193865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213012_ok]
  decide +kernel
def t193864 : CertTree := (.conflictDup 5 7 7 9)
theorem t193864_ok : checkTreeNode 11 72 13 [1,6,3,0,8,5,11,4,12,2] [] [] t193864 = true := by
  decide +kernel
def t193863 : CertTree := (.conflictDup 2 4 6 8)
theorem t193863_ok : checkTreeNode 11 72 13 [1,6,3,12,8,5,11,4,0,2] [] [] t193863 = true := by
  decide +kernel
def t193862 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t193862_ok : checkTreeNode 11 72 13 [1,6,3,0,8,5,11,4,0,2] [12] [] t193862 = true := by
  decide +kernel
def t193861 : CertTree := (.conflictDup 2 4 8 10)
theorem t193861_ok : checkTreeNode 11 72 13 [1,6,3,11,8,5,0,4,12,2] [] [] t193861 = true := by
  decide +kernel
def t193860 : CertTree := (.conflictDup 0 4 5 8)
theorem t193860_ok : checkTreeNode 11 72 13 [1,6,3,11,8,5,12,4,0,2] [] [] t193860 = true := by
  decide +kernel
def t193859 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193859_ok : checkTreeNode 11 72 13 [1,6,3,11,8,5,0,4,0,2] [12] [] t193859 = true := by
  decide +kernel
def t193858 : CertTree := (.advance 8 10 t213011)
theorem t193858_ok : checkTreeNode 11 72 13 [1,6,3,0,5,0,8,4,11,2] [] [] t193858 = true := by
  dsimp only [t193858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213011_ok]
  decide +kernel
def t193857 : CertTree := (.branch false t213008 [(3,t213009),(8,t213010)])
theorem t193857_ok : checkTreeNode 11 72 13 [1,6,3,0,5,11,8,4,0,2] [] [] t193857 = true := by
  dsimp only [t193857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213008_ok,t213009_ok,t213010_ok]
  decide +kernel
def t193856 : CertTree := (.branch false t213005 [(5,t213006),(8,t213007)])
theorem t193856_ok : checkTreeNode 11 72 13 [1,6,3,11,5,0,8,4,0,2] [] [] t193856 = true := by
  dsimp only [t193856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213005_ok,t213006_ok,t213007_ok]
  decide +kernel
def t193855 : CertTree := (.advance 4 6 t213004)
theorem t193855_ok : checkTreeNode 11 72 13 [1,6,3,0,5,8,11,4,12,2] [] [] t193855 = true := by
  dsimp only [t193855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213004_ok]
  decide +kernel
def t193854 : CertTree := (.conflictDup 2 4 6 8)
theorem t193854_ok : checkTreeNode 11 72 13 [1,6,3,12,5,8,11,4,0,2] [] [] t193854 = true := by
  decide +kernel
def t193853 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t193853_ok : checkTreeNode 11 72 13 [1,6,3,0,5,8,11,4,0,2] [12] [] t193853 = true := by
  decide +kernel
def t164860 : CertTree := (.branch false t193873 [(1,t193874),(6,t193875)])
theorem t164860_ok : checkTreeNode 11 72 12 [1,0,3,10,8,6,0,4,5,2] [] [] t164860 = true := by
  dsimp only [t164860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193873_ok,t193874_ok,t193875_ok]
  decide +kernel
def t164859 : CertTree := (.branch false t193870 [(1,t193871),(6,t193872)])
theorem t164859_ok : checkTreeNode 11 72 12 [1,0,3,10,6,8,0,4,5,2] [] [] t164859 = true := by
  dsimp only [t164859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193870_ok,t193871_ok,t193872_ok]
  decide +kernel
def t164858 : CertTree := (.branch false t193866 [(3,t193867),(5,t193868),(8,t193869)])
theorem t164858_ok : checkTreeNode 11 72 12 [1,7,3,0,6,0,5,4,0,2] [] [] t164858 = true := by
  dsimp only [t164858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193866_ok,t193867_ok,t193868_ok,t193869_ok]
  decide +kernel
def t164857 : CertTree := (.conflictDup 5 7 8 10)
theorem t164857_ok : checkTreeNode 11 72 12 [1,6,3,0,0,5,8,4,11,2] [] [] t164857 = true := by
  decide +kernel
def t164856 : CertTree := (.advance 6 8 t193865)
theorem t164856_ok : checkTreeNode 11 72 12 [1,6,3,0,11,5,8,4,0,2] [] [] t164856 = true := by
  dsimp only [t164856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193865_ok]
  decide +kernel
def t164855 : CertTree := (.dual 10000 [(3333,p 0x5494a0314a),(3334,p 0x294a)] [])
theorem t164855_ok : checkTreeNode 11 72 12 [1,6,3,11,0,5,8,4,0,2] [] [] t164855 = true := by
  decide +kernel
def t164854 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t164854_ok : checkTreeNode 11 72 12 [1,6,3,0,0,5,8,4,0,2] [11] [] t164854 = true := by
  decide +kernel
def t164853 : CertTree := (.conflictDup 4 6 8 10)
theorem t164853_ok : checkTreeNode 11 72 12 [1,6,3,0,8,5,0,4,11,2] [] [] t164853 = true := by
  decide +kernel
def t164852 : CertTree := (.branch false t193862 [(3,t193863),(8,t193864)])
theorem t164852_ok : checkTreeNode 11 72 12 [1,6,3,0,8,5,11,4,0,2] [] [] t164852 = true := by
  dsimp only [t164852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193862_ok,t193863_ok,t193864_ok]
  decide +kernel
def t164851 : CertTree := (.branch false t193859 [(6,t193860),(8,t193861)])
theorem t164851_ok : checkTreeNode 11 72 12 [1,6,3,11,8,5,0,4,0,2] [] [] t164851 = true := by
  dsimp only [t164851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193859_ok,t193860_ok,t193861_ok]
  decide +kernel
def t164850 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t164850_ok : checkTreeNode 11 72 12 [1,6,3,0,8,5,0,4,0,2] [11] [] t164850 = true := by
  decide +kernel
def t164849 : CertTree := (.advance 6 8 t193858)
theorem t164849_ok : checkTreeNode 11 72 12 [1,6,3,0,5,0,8,4,11,2] [] [] t164849 = true := by
  dsimp only [t164849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193858_ok]
  decide +kernel
def t164848 : CertTree := (.advance 6 8 t193857)
theorem t164848_ok : checkTreeNode 11 72 12 [1,6,3,0,5,11,8,4,0,2] [] [] t164848 = true := by
  dsimp only [t164848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193857_ok]
  decide +kernel
def t164847 : CertTree := (.advance 6 8 t193856)
theorem t164847_ok : checkTreeNode 11 72 12 [1,6,3,11,5,0,8,4,0,2] [] [] t164847 = true := by
  dsimp only [t164847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193856_ok]
  decide +kernel
def t164846 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t164846_ok : checkTreeNode 11 72 12 [1,6,3,0,5,0,8,4,0,2] [11] [] t164846 = true := by
  decide +kernel
def t164845 : CertTree := (.conflictDup 4 6 8 10)
theorem t164845_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,0,4,11,2] [] [] t164845 = true := by
  decide +kernel
def t164844 : CertTree := (.branch false t193853 [(3,t193854),(8,t193855)])
theorem t164844_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,11,4,0,2] [] [] t164844 = true := by
  dsimp only [t164844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193853_ok,t193854_ok,t193855_ok]
  decide +kernel
def t164843 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t164843_ok : checkTreeNode 11 72 12 [1,6,3,11,5,8,0,4,0,2] [] [] t164843 = true := by
  decide +kernel
def t164842 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t164842_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,0,4,0,2] [11] [] t164842 = true := by
  decide +kernel
def t128239 : CertTree := (.conflictDup 4 6 6 8)
theorem t128239_ok : checkTreeNode 11 72 11 [1,0,3,0,8,6,10,4,5,2] [] [] t128239 = true := by
  decide +kernel
def t128238 : CertTree := (.advance 7 10 t164860)
theorem t128238_ok : checkTreeNode 11 72 11 [1,0,3,10,8,6,0,4,5,2] [] [] t128238 = true := by
  dsimp only [t128238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164860_ok]
  decide +kernel
def t128237 : CertTree := (.conflictDup 0 2 7 10)
theorem t128237_ok : checkTreeNode 11 72 11 [1,10,3,0,8,6,0,4,5,2] [] [] t128237 = true := by
  decide +kernel
def t128236 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t128236_ok : checkTreeNode 11 72 11 [1,0,3,0,8,6,0,4,5,2] [10] [] t128236 = true := by
  decide +kernel
def t128235 : CertTree := (.conflictDup 4 6 6 8)
theorem t128235_ok : checkTreeNode 11 72 11 [1,0,3,0,6,8,10,4,5,2] [] [] t128235 = true := by
  decide +kernel
def t128234 : CertTree := (.advance 7 10 t164859)
theorem t128234_ok : checkTreeNode 11 72 11 [1,0,3,10,6,8,0,4,5,2] [] [] t128234 = true := by
  dsimp only [t128234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164859_ok]
  decide +kernel
def t128233 : CertTree := (.conflictDup 0 2 7 10)
theorem t128233_ok : checkTreeNode 11 72 11 [1,10,3,0,6,8,0,4,5,2] [] [] t128233 = true := by
  decide +kernel
def t128232 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t128232_ok : checkTreeNode 11 72 11 [1,0,3,0,6,8,0,4,5,2] [10] [] t128232 = true := by
  decide +kernel
def t128231 : CertTree := (.advance 0 3 t164858)
theorem t128231_ok : checkTreeNode 11 72 11 [1,7,3,0,6,0,5,4,0,2] [] [] t128231 = true := by
  dsimp only [t128231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164858_ok]
  decide +kernel
def t128230 : CertTree := (.branch false t164854 [(3,t164855),(4,t164856),(8,t164857)])
theorem t128230_ok : checkTreeNode 11 72 11 [1,6,3,0,0,5,8,4,0,2] [] [] t128230 = true := by
  dsimp only [t128230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164854_ok,t164855_ok,t164856_ok,t164857_ok]
  decide +kernel
def t128229 : CertTree := (.branch false t164850 [(3,t164851),(6,t164852),(8,t164853)])
theorem t128229_ok : checkTreeNode 11 72 11 [1,6,3,0,8,5,0,4,0,2] [] [] t128229 = true := by
  dsimp only [t128229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164850_ok,t164851_ok,t164852_ok,t164853_ok]
  decide +kernel
def t128228 : CertTree := (.branch false t164846 [(3,t164847),(5,t164848),(8,t164849)])
theorem t128228_ok : checkTreeNode 11 72 11 [1,6,3,0,5,0,8,4,0,2] [] [] t128228 = true := by
  dsimp only [t128228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164846_ok,t164847_ok,t164848_ok,t164849_ok]
  decide +kernel
def t128227 : CertTree := (.branch false t164842 [(3,t164843),(6,t164844),(8,t164845)])
theorem t128227_ok : checkTreeNode 11 72 11 [1,6,3,0,5,8,0,4,0,2] [] [] t128227 = true := by
  dsimp only [t128227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164842_ok,t164843_ok,t164844_ok,t164845_ok]
  decide +kernel
def t88779 : CertTree := (.branch false t128236 [(1,t128237),(3,t128238),(6,t128239)])
theorem t88779_ok : checkTreeNode 11 72 10 [1,0,3,0,8,6,0,4,5,2] [] [] t88779 = true := by
  dsimp only [t88779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128236_ok,t128237_ok,t128238_ok,t128239_ok]
  decide +kernel
def t88778 : CertTree := (.branch false t128232 [(1,t128233),(3,t128234),(6,t128235)])
theorem t88778_ok : checkTreeNode 11 72 10 [1,0,3,0,6,8,0,4,5,2] [] [] t88778 = true := by
  dsimp only [t88778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128232_ok,t128233_ok,t128234_ok,t128235_ok]
  decide +kernel
def t88777 : CertTree := (.advance 1 3 t128231)
theorem t88777_ok : checkTreeNode 11 72 10 [1,7,3,0,6,0,5,4,0,2] [] [] t88777 = true := by
  dsimp only [t88777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128231_ok]
  decide +kernel
def t88776 : CertTree := (.advance 0 3 t128230)
theorem t88776_ok : checkTreeNode 11 72 10 [1,6,3,0,0,5,8,4,0,2] [] [] t88776 = true := by
  dsimp only [t88776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128230_ok]
  decide +kernel
def t88775 : CertTree := (.advance 0 3 t128229)
theorem t88775_ok : checkTreeNode 11 72 10 [1,6,3,0,8,5,0,4,0,2] [] [] t88775 = true := by
  dsimp only [t88775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128229_ok]
  decide +kernel
def t88774 : CertTree := (.advance 0 3 t128228)
theorem t88774_ok : checkTreeNode 11 72 10 [1,6,3,0,5,0,8,4,0,2] [] [] t88774 = true := by
  dsimp only [t88774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128228_ok]
  decide +kernel
def t88773 : CertTree := (.advance 0 3 t128227)
theorem t88773_ok : checkTreeNode 11 72 10 [1,6,3,0,5,8,0,4,0,2] [] [] t88773 = true := by
  dsimp only [t88773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128227_ok]
  decide +kernel
def t53352 : CertTree := (.dual 10000 [(806,p 0x44d1883122082),(968,p 0x34b10830e1882),(323,p 0x34910830e1882)] [])
theorem t53352_ok : checkTreeNode 11 72 9 [1,0,3,0,0,6,8,4,5,2] [] [] t53352 = true := by
  decide +kernel
def t53351 : CertTree := (.advance 7 9 t88779)
theorem t53351_ok : checkTreeNode 11 72 9 [1,0,3,0,8,6,0,4,5,2] [] [] t53351 = true := by
  dsimp only [t53351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88779_ok]
  decide +kernel
def t53350 : CertTree := (.conflictDup 2 4 7 10)
theorem t53350_ok : checkTreeNode 11 72 9 [1,0,3,8,0,6,0,4,5,2] [] [] t53350 = true := by
  decide +kernel
def t53349 : CertTree := (.conflictDup 1 3 7 10)
theorem t53349_ok : checkTreeNode 11 72 9 [1,8,3,0,0,6,0,4,5,2] [] [] t53349 = true := by
  decide +kernel
def t53348 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t53348_ok : checkTreeNode 11 72 9 [1,0,3,0,0,6,0,4,5,2] [8] [] t53348 = true := by
  decide +kernel
def t53347 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t53347_ok : checkTreeNode 11 72 9 [1,0,3,0,6,0,8,4,5,2] [] [] t53347 = true := by
  decide +kernel
def t53346 : CertTree := (.advance 7 9 t88778)
theorem t53346_ok : checkTreeNode 11 72 9 [1,0,3,0,6,8,0,4,5,2] [] [] t53346 = true := by
  dsimp only [t53346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88778_ok]
  decide +kernel
def t53345 : CertTree := (.conflictDup 2 4 7 10)
theorem t53345_ok : checkTreeNode 11 72 9 [1,0,3,8,6,0,0,4,5,2] [] [] t53345 = true := by
  decide +kernel
def t53344 : CertTree := (.conflictDup 1 3 7 10)
theorem t53344_ok : checkTreeNode 11 72 9 [1,8,3,0,6,0,0,4,5,2] [] [] t53344 = true := by
  decide +kernel
def t53343 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t53343_ok : checkTreeNode 11 72 9 [1,0,3,0,6,0,0,4,5,2] [8] [] t53343 = true := by
  decide +kernel
def t53342 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t53342_ok : checkTreeNode 11 72 9 [1,0,3,0,7,6,5,4,8,2] [] [] t53342 = true := by
  decide +kernel
def t53341 : CertTree := (.conflictDup 3 5 5 8)
theorem t53341_ok : checkTreeNode 11 72 9 [1,0,3,8,7,6,5,4,0,2] [] [] t53341 = true := by
  decide +kernel
def t53340 : CertTree := (.conflictDup 0 2 6 8)
theorem t53340_ok : checkTreeNode 11 72 9 [1,8,3,0,7,6,5,4,0,2] [] [] t53340 = true := by
  decide +kernel
def t53339 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53339_ok : checkTreeNode 11 72 9 [1,0,3,0,7,6,5,4,0,2] [8] [] t53339 = true := by
  decide +kernel
def t53338 : CertTree := (.conflictDup 2 4 8 10)
theorem t53338_ok : checkTreeNode 11 72 9 [1,0,3,7,0,6,5,4,8,2] [] [] t53338 = true := by
  decide +kernel
def t53337 : CertTree := (.conflictDup 3 5 5 8)
theorem t53337_ok : checkTreeNode 11 72 9 [1,0,3,7,8,6,5,4,0,2] [] [] t53337 = true := by
  decide +kernel
def t53336 : CertTree := (.conflictDup 0 2 6 8)
theorem t53336_ok : checkTreeNode 11 72 9 [1,8,3,7,0,6,5,4,0,2] [] [] t53336 = true := by
  decide +kernel
def t53335 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53335_ok : checkTreeNode 11 72 9 [1,0,3,7,0,6,5,4,0,2] [8] [] t53335 = true := by
  decide +kernel
def t53334 : CertTree := (.conflictDup 5 7 7 9)
theorem t53334_ok : checkTreeNode 11 72 9 [1,0,3,0,6,7,5,4,8,2] [] [] t53334 = true := by
  decide +kernel
def t53333 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t53333_ok : checkTreeNode 11 72 9 [1,0,3,8,6,7,5,4,0,2] [] [] t53333 = true := by
  decide +kernel
def t53332 : CertTree := (.conflictDup 0 2 6 8)
theorem t53332_ok : checkTreeNode 11 72 9 [1,8,3,0,6,7,5,4,0,2] [] [] t53332 = true := by
  decide +kernel
def t53331 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53331_ok : checkTreeNode 11 72 9 [1,0,3,0,6,7,5,4,0,2] [8] [] t53331 = true := by
  decide +kernel
def t53330 : CertTree := (.conflictDup 2 4 8 10)
theorem t53330_ok : checkTreeNode 11 72 9 [1,0,3,7,6,0,5,4,8,2] [] [] t53330 = true := by
  decide +kernel
def t53329 : CertTree := (.conflictDup 3 5 5 7)
theorem t53329_ok : checkTreeNode 11 72 9 [1,0,3,7,6,8,5,4,0,2] [] [] t53329 = true := by
  decide +kernel
def t53328 : CertTree := (.conflictDup 0 2 6 8)
theorem t53328_ok : checkTreeNode 11 72 9 [1,8,3,7,6,0,5,4,0,2] [] [] t53328 = true := by
  decide +kernel
def t53327 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t53327_ok : checkTreeNode 11 72 9 [1,0,3,7,6,0,5,4,0,2] [8] [] t53327 = true := by
  decide +kernel
def t53326 : CertTree := (.advance 6 8 t88777)
theorem t53326_ok : checkTreeNode 11 72 9 [1,7,3,0,6,0,5,4,0,2] [] [] t53326 = true := by
  dsimp only [t53326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88777_ok]
  decide +kernel
def t53325 : CertTree := (.conflictDup 6 8 8 10)
theorem t53325_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,6,4,8,2] [] [] t53325 = true := by
  decide +kernel
def t53324 : CertTree := (.conflictDup 3 5 5 8)
theorem t53324_ok : checkTreeNode 11 72 9 [1,0,3,8,7,5,6,4,0,2] [] [] t53324 = true := by
  decide +kernel
def t53323 : CertTree := (.conflictDup 1 3 5 7)
theorem t53323_ok : checkTreeNode 11 72 9 [1,8,3,0,7,5,6,4,0,2] [] [] t53323 = true := by
  decide +kernel
def t53322 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53322_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,6,4,0,2] [8] [] t53322 = true := by
  decide +kernel
def t53321 : CertTree := (.conflictDup 2 4 8 10)
theorem t53321_ok : checkTreeNode 11 72 9 [1,0,3,7,6,5,0,4,8,2] [] [] t53321 = true := by
  decide +kernel
def t53320 : CertTree := (.conflictDup 3 5 5 7)
theorem t53320_ok : checkTreeNode 11 72 9 [1,0,3,7,6,5,8,4,0,2] [] [] t53320 = true := by
  decide +kernel
def t53319 : CertTree := (.conflictDup 1 3 4 6)
theorem t53319_ok : checkTreeNode 11 72 9 [1,8,3,7,6,5,0,4,0,2] [] [] t53319 = true := by
  decide +kernel
def t53318 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t53318_ok : checkTreeNode 11 72 9 [1,0,3,7,6,5,0,4,0,2] [8] [] t53318 = true := by
  decide +kernel
def t53317 : CertTree := (.conflictDup 5 7 7 9)
theorem t53317_ok : checkTreeNode 11 72 9 [1,0,3,6,0,5,7,4,8,2] [] [] t53317 = true := by
  decide +kernel
def t53316 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t53316_ok : checkTreeNode 11 72 9 [1,0,3,6,8,5,7,4,0,2] [] [] t53316 = true := by
  decide +kernel
def t53315 : CertTree := (.conflictDup 1 3 6 8)
theorem t53315_ok : checkTreeNode 11 72 9 [1,8,3,6,0,5,7,4,0,2] [] [] t53315 = true := by
  decide +kernel
def t53314 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53314_ok : checkTreeNode 11 72 9 [1,0,3,6,0,5,7,4,0,2] [8] [] t53314 = true := by
  decide +kernel
def t53313 : CertTree := (.conflictDup 4 6 7 9)
theorem t53313_ok : checkTreeNode 11 72 9 [1,0,3,6,7,5,0,4,8,2] [] [] t53313 = true := by
  decide +kernel
def t53312 : CertTree := (.conflictDup 4 6 6 8)
theorem t53312_ok : checkTreeNode 11 72 9 [1,0,3,6,7,5,8,4,0,2] [] [] t53312 = true := by
  decide +kernel
def t53311 : CertTree := (.conflictDup 0 3 4 6)
theorem t53311_ok : checkTreeNode 11 72 9 [1,8,3,6,7,5,0,4,0,2] [] [] t53311 = true := by
  decide +kernel
def t53310 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t53310_ok : checkTreeNode 11 72 9 [1,0,3,6,7,5,0,4,0,2] [8] [] t53310 = true := by
  decide +kernel
def t53309 : CertTree := (.conflictDup 0 3 8 10)
theorem t53309_ok : checkTreeNode 11 72 9 [1,6,3,0,0,5,0,4,8,2] [] [] t53309 = true := by
  decide +kernel
def t53308 : CertTree := (.advance 1 3 t88776)
theorem t53308_ok : checkTreeNode 11 72 9 [1,6,3,0,0,5,8,4,0,2] [] [] t53308 = true := by
  dsimp only [t53308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88776_ok]
  decide +kernel
def t53307 : CertTree := (.advance 1 3 t88775)
theorem t53307_ok : checkTreeNode 11 72 9 [1,6,3,0,8,5,0,4,0,2] [] [] t53307 = true := by
  dsimp only [t53307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88775_ok]
  decide +kernel
def t53306 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t53306_ok : checkTreeNode 11 72 9 [1,6,3,8,0,5,0,4,0,2] [] [] t53306 = true := by
  decide +kernel
def t53305 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t53305_ok : checkTreeNode 11 72 9 [1,6,3,0,0,5,0,4,0,2] [8] [] t53305 = true := by
  decide +kernel
def t53304 : CertTree := (.conflictDup 6 8 8 10)
theorem t53304_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,6,4,8,2] [] [] t53304 = true := by
  decide +kernel
def t53303 : CertTree := (.conflictDup 3 5 5 7)
theorem t53303_ok : checkTreeNode 11 72 9 [1,0,3,8,5,7,6,4,0,2] [] [] t53303 = true := by
  decide +kernel
def t53302 : CertTree := (.conflictDup 0 3 4 6)
theorem t53302_ok : checkTreeNode 11 72 9 [1,8,3,0,5,7,6,4,0,2] [] [] t53302 = true := by
  decide +kernel
def t53301 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53301_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,6,4,0,2] [8] [] t53301 = true := by
  decide +kernel
def t53300 : CertTree := (.conflictDup 2 4 8 10)
theorem t53300_ok : checkTreeNode 11 72 9 [1,0,3,7,5,6,0,4,8,2] [] [] t53300 = true := by
  decide +kernel
def t53299 : CertTree := (.conflictDup 3 5 6 8)
theorem t53299_ok : checkTreeNode 11 72 9 [1,0,3,7,5,6,8,4,0,2] [] [] t53299 = true := by
  decide +kernel
def t53298 : CertTree := (.conflictDup 1 3 4 6)
theorem t53298_ok : checkTreeNode 11 72 9 [1,8,3,7,5,6,0,4,0,2] [] [] t53298 = true := by
  decide +kernel
def t53297 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t53297_ok : checkTreeNode 11 72 9 [1,0,3,7,5,6,0,4,0,2] [8] [] t53297 = true := by
  decide +kernel
def t53296 : CertTree := (.conflictDup 2 5 7 10)
theorem t53296_ok : checkTreeNode 11 72 9 [1,0,3,6,5,7,0,4,8,2] [] [] t53296 = true := by
  decide +kernel
def t53295 : CertTree := (.conflictDup 4 6 6 8)
theorem t53295_ok : checkTreeNode 11 72 9 [1,0,3,6,5,7,8,4,0,2] [] [] t53295 = true := by
  decide +kernel
def t53294 : CertTree := (.conflictDup 0 3 4 6)
theorem t53294_ok : checkTreeNode 11 72 9 [1,8,3,6,5,7,0,4,0,2] [] [] t53294 = true := by
  decide +kernel
def t53293 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t53293_ok : checkTreeNode 11 72 9 [1,0,3,6,5,7,0,4,0,2] [8] [] t53293 = true := by
  decide +kernel
def t53292 : CertTree := (.conflictDup 0 3 8 10)
theorem t53292_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,0,4,8,2] [] [] t53292 = true := by
  decide +kernel
def t53291 : CertTree := (.advance 1 3 t88774)
theorem t53291_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,8,4,0,2] [] [] t53291 = true := by
  dsimp only [t53291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88774_ok]
  decide +kernel
def t53290 : CertTree := (.advance 1 3 t88773)
theorem t53290_ok : checkTreeNode 11 72 9 [1,6,3,0,5,8,0,4,0,2] [] [] t53290 = true := by
  dsimp only [t53290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88773_ok]
  decide +kernel
def t53289 : CertTree := (.dual 5001 [(379,p 0xa9494154483143988),(227,p 0xa9494113c63143188),(909,p 0x29291e318c)] [])
theorem t53289_ok : checkTreeNode 11 72 9 [1,6,3,8,5,0,0,4,0,2] [] [] t53289 = true := by
  decide +kernel
def t53288 : CertTree := (.dual 16 [(2,p 0xa94941544731468a41842082102),(1,p 0xa94940f3c63142908)] [])
theorem t53288_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,0,4,0,2] [8] [] t53288 = true := by
  decide +kernel
def t27370 : CertTree := (.branch false t53348 [(1,t53349),(3,t53350),(4,t53351),(6,t53352)])
theorem t27370_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,0,4,5,2] [] [] t27370 = true := by
  dsimp only [t27370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53348_ok,t53349_ok,t53350_ok,t53351_ok,t53352_ok]
  decide +kernel
def t27369 : CertTree := (.branch false t53343 [(1,t53344),(3,t53345),(5,t53346),(6,t53347)])
theorem t27369_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,0,4,5,2] [] [] t27369 = true := by
  dsimp only [t27369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53343_ok,t53344_ok,t53345_ok,t53346_ok,t53347_ok]
  decide +kernel
def t27368 : CertTree := (.conflictDup 6 8 8 10)
theorem t27368_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,5,4,7,2] [] [] t27368 = true := by
  decide +kernel
def t27367 : CertTree := (.branch false t53339 [(1,t53340),(3,t53341),(8,t53342)])
theorem t27367_ok : checkTreeNode 11 72 8 [1,0,3,0,7,6,5,4,0,2] [] [] t27367 = true := by
  dsimp only [t27367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53339_ok,t53340_ok,t53341_ok,t53342_ok]
  decide +kernel
def t27366 : CertTree := (.branch false t53335 [(1,t53336),(4,t53337),(8,t53338)])
theorem t27366_ok : checkTreeNode 11 72 8 [1,0,3,7,0,6,5,4,0,2] [] [] t27366 = true := by
  dsimp only [t27366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53335_ok,t53336_ok,t53337_ok,t53338_ok]
  decide +kernel
def t27365 : CertTree := (.conflictDup 0 3 5 7)
theorem t27365_ok : checkTreeNode 11 72 8 [1,7,3,0,0,6,5,4,0,2] [] [] t27365 = true := by
  decide +kernel
def t27364 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t27364_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,5,4,0,2] [7] [] t27364 = true := by
  decide +kernel
def t27363 : CertTree := (.conflictDup 6 8 8 10)
theorem t27363_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,5,4,7,2] [] [] t27363 = true := by
  decide +kernel
def t27362 : CertTree := (.branch false t53331 [(1,t53332),(3,t53333),(8,t53334)])
theorem t27362_ok : checkTreeNode 11 72 8 [1,0,3,0,6,7,5,4,0,2] [] [] t27362 = true := by
  dsimp only [t27362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53331_ok,t53332_ok,t53333_ok,t53334_ok]
  decide +kernel
def t27361 : CertTree := (.branch false t53327 [(1,t53328),(5,t53329),(8,t53330)])
theorem t27361_ok : checkTreeNode 11 72 8 [1,0,3,7,6,0,5,4,0,2] [] [] t27361 = true := by
  dsimp only [t27361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53327_ok,t53328_ok,t53329_ok,t53330_ok]
  decide +kernel
def t27360 : CertTree := (.advance 0 2 t53326)
theorem t27360_ok : checkTreeNode 11 72 8 [1,7,3,0,6,0,5,4,0,2] [] [] t27360 = true := by
  dsimp only [t27360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53326_ok]
  decide +kernel
def t27359 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27359_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,5,4,0,2] [7] [] t27359 = true := by
  decide +kernel
def t27358 : CertTree := (.conflictDup 5 7 7 10)
theorem t27358_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,7,4,6,2] [] [] t27358 = true := by
  decide +kernel
def t27357 : CertTree := (.conflictDup 4 6 7 10)
theorem t27357_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,0,4,6,2] [] [] t27357 = true := by
  decide +kernel
def t27356 : CertTree := (.conflictDup 2 4 7 9)
theorem t27356_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,0,4,6,2] [] [] t27356 = true := by
  decide +kernel
def t27355 : CertTree := (.conflictDup 0 2 8 10)
theorem t27355_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,0,4,6,2] [] [] t27355 = true := by
  decide +kernel
def t27354 : CertTree := (.dual 10 [(1,p 0x2a49cc3cd1883122082),(1,p 0x1e39cc34910830e1882)] [])
theorem t27354_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,4,6,2] [7] [] t27354 = true := by
  decide +kernel
def t27353 : CertTree := (.conflictDup 5 7 7 9)
theorem t27353_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,6,4,7,2] [] [] t27353 = true := by
  decide +kernel
def t27352 : CertTree := (.branch false t53322 [(1,t53323),(3,t53324),(8,t53325)])
theorem t27352_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,6,4,0,2] [] [] t27352 = true := by
  dsimp only [t27352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53322_ok,t53323_ok,t53324_ok,t53325_ok]
  decide +kernel
def t27351 : CertTree := (.conflictDup 2 4 6 8)
theorem t27351_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,6,4,0,2] [] [] t27351 = true := by
  decide +kernel
def t27350 : CertTree := (.conflictDup 1 3 6 8)
theorem t27350_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,6,4,0,2] [] [] t27350 = true := by
  decide +kernel
def t27349 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t27349_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,6,4,0,2] [7] [] t27349 = true := by
  decide +kernel
def t27348 : CertTree := (.conflictDup 4 6 7 9)
theorem t27348_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,0,4,7,2] [] [] t27348 = true := by
  decide +kernel
def t27347 : CertTree := (.conflictDup 4 6 6 8)
theorem t27347_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,7,4,0,2] [] [] t27347 = true := by
  decide +kernel
def t27346 : CertTree := (.branch false t53318 [(1,t53319),(6,t53320),(8,t53321)])
theorem t27346_ok : checkTreeNode 11 72 8 [1,0,3,7,6,5,0,4,0,2] [] [] t27346 = true := by
  dsimp only [t27346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53318_ok,t53319_ok,t53320_ok,t53321_ok]
  decide +kernel
def t27345 : CertTree := (.conflictDup 0 3 4 6)
theorem t27345_ok : checkTreeNode 11 72 8 [1,7,3,0,6,5,0,4,0,2] [] [] t27345 = true := by
  decide +kernel
def t27344 : CertTree := (.dual 16 [(2,p 0xa94941520e60e728d1483122082),(1,p 0x1529281e39cc14840e1882)] [])
theorem t27344_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,0,4,0,2] [7] [] t27344 = true := by
  decide +kernel
def t27343 : CertTree := (.conflictDup 2 4 8 10)
theorem t27343_ok : checkTreeNode 11 72 8 [1,0,3,6,0,5,0,4,7,2] [] [] t27343 = true := by
  decide +kernel
def t27342 : CertTree := (.branch false t53314 [(1,t53315),(4,t53316),(8,t53317)])
theorem t27342_ok : checkTreeNode 11 72 8 [1,0,3,6,0,5,7,4,0,2] [] [] t27342 = true := by
  dsimp only [t27342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53314_ok,t53315_ok,t53316_ok,t53317_ok]
  decide +kernel
def t27341 : CertTree := (.branch false t53310 [(1,t53311),(6,t53312),(8,t53313)])
theorem t27341_ok : checkTreeNode 11 72 8 [1,0,3,6,7,5,0,4,0,2] [] [] t27341 = true := by
  dsimp only [t27341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53310_ok,t53311_ok,t53312_ok,t53313_ok]
  decide +kernel
def t27340 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t27340_ok : checkTreeNode 11 72 8 [1,7,3,6,0,5,0,4,0,2] [] [] t27340 = true := by
  decide +kernel
def t27339 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27339_ok : checkTreeNode 11 72 8 [1,0,3,6,0,5,0,4,0,2] [7] [] t27339 = true := by
  decide +kernel
def t27338 : CertTree := (.branch false t53305 [(3,t53306),(4,t53307),(6,t53308),(8,t53309)])
theorem t27338_ok : checkTreeNode 11 72 8 [1,6,3,0,0,5,0,4,0,2] [] [] t27338 = true := by
  dsimp only [t27338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53305_ok,t53306_ok,t53307_ok,t53308_ok,t53309_ok]
  decide +kernel
def t27337 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t27337_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,7,4,6,2] [] [] t27337 = true := by
  decide +kernel
def t27336 : CertTree := (.conflictDup 4 6 7 10)
theorem t27336_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,0,4,6,2] [] [] t27336 = true := by
  decide +kernel
def t27335 : CertTree := (.conflictDup 3 5 7 10)
theorem t27335_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,0,4,6,2] [] [] t27335 = true := by
  decide +kernel
def t27334 : CertTree := (.conflictDup 0 2 8 10)
theorem t27334_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,0,4,6,2] [] [] t27334 = true := by
  decide +kernel
def t27333 : CertTree := (.dual 8 [(1,p 0x2678e628b14830e1882),(1,p 0x1e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t27333_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,4,6,2] [7] [] t27333 = true := by
  decide +kernel
def t27332 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t27332_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,6,4,7,2] [] [] t27332 = true := by
  decide +kernel
def t27331 : CertTree := (.branch false t53301 [(1,t53302),(3,t53303),(8,t53304)])
theorem t27331_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,6,4,0,2] [] [] t27331 = true := by
  dsimp only [t27331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53301_ok,t53302_ok,t53303_ok,t53304_ok]
  decide +kernel
def t27330 : CertTree := (.conflictDup 2 4 6 8)
theorem t27330_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,6,4,0,2] [] [] t27330 = true := by
  decide +kernel
def t27329 : CertTree := (.conflictDup 1 3 6 8)
theorem t27329_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,6,4,0,2] [] [] t27329 = true := by
  decide +kernel
def t27328 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27328_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,6,4,0,2] [7] [] t27328 = true := by
  decide +kernel
def t27327 : CertTree := (.conflictDup 4 6 7 9)
theorem t27327_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,0,4,7,2] [] [] t27327 = true := by
  decide +kernel
def t27326 : CertTree := (.conflictDup 4 6 6 8)
theorem t27326_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,7,4,0,2] [] [] t27326 = true := by
  decide +kernel
def t27325 : CertTree := (.branch false t53297 [(1,t53298),(6,t53299),(8,t53300)])
theorem t27325_ok : checkTreeNode 11 72 8 [1,0,3,7,5,6,0,4,0,2] [] [] t27325 = true := by
  dsimp only [t27325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53297_ok,t53298_ok,t53299_ok,t53300_ok]
  decide +kernel
def t27324 : CertTree := (.conflictDup 0 3 4 6)
theorem t27324_ok : checkTreeNode 11 72 8 [1,7,3,0,5,6,0,4,0,2] [] [] t27324 = true := by
  decide +kernel
def t27323 : CertTree := (.dual 16 [(2,p 0xa94941520e60e728d1483122082),(1,p 0x1529281e39cc14840e1882)] [])
theorem t27323_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,0,4,0,2] [7] [] t27323 = true := by
  decide +kernel
def t27322 : CertTree := (.conflictDup 2 4 8 10)
theorem t27322_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,0,4,7,2] [] [] t27322 = true := by
  decide +kernel
def t27321 : CertTree := (.conflictDup 3 5 6 8)
theorem t27321_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,7,4,0,2] [] [] t27321 = true := by
  decide +kernel
def t27320 : CertTree := (.branch false t53293 [(1,t53294),(6,t53295),(8,t53296)])
theorem t27320_ok : checkTreeNode 11 72 8 [1,0,3,6,5,7,0,4,0,2] [] [] t27320 = true := by
  dsimp only [t27320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53293_ok,t53294_ok,t53295_ok,t53296_ok]
  decide +kernel
def t27319 : CertTree := (.conflictDup 0 3 3 5)
theorem t27319_ok : checkTreeNode 11 72 8 [1,7,3,6,5,0,0,4,0,2] [] [] t27319 = true := by
  decide +kernel
def t27318 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27318_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,0,4,0,2] [7] [] t27318 = true := by
  decide +kernel
def t27317 : CertTree := (.branch false t53288 [(3,t53289),(5,t53290),(6,t53291),(8,t53292)])
theorem t27317_ok : checkTreeNode 11 72 8 [1,6,3,0,5,0,0,4,0,2] [] [] t27317 = true := by
  dsimp only [t27317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53288_ok,t53289_ok,t53290_ok,t53291_ok,t53292_ok]
  decide +kernel
def t11262 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t11262_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,6,4,5,2] [] [] t11262 = true := by
  decide +kernel
def t11261 : CertTree := (.advance 8 10 t27370)
theorem t11261_ok : checkTreeNode 11 72 7 [1,0,3,0,0,6,0,4,5,2] [] [] t11261 = true := by
  dsimp only [t11261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27370_ok]
  decide +kernel
def t11260 : CertTree := (.advance 8 10 t27369)
theorem t11260_ok : checkTreeNode 11 72 7 [1,0,3,0,6,0,0,4,5,2] [] [] t11260 = true := by
  dsimp only [t11260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27369_ok]
  decide +kernel
def t11259 : CertTree := (.conflictDup 2 4 7 9)
theorem t11259_ok : checkTreeNode 11 72 7 [1,0,3,6,0,0,0,4,5,2] [] [] t11259 = true := by
  decide +kernel
def t11258 : CertTree := (.conflictDup 0 2 8 10)
theorem t11258_ok : checkTreeNode 11 72 7 [1,6,3,0,0,0,0,4,5,2] [] [] t11258 = true := by
  decide +kernel
def t11257 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t11257_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,0,4,5,2] [6] [] t11257 = true := by
  decide +kernel
def t11256 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t11256_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,5,4,6,2] [] [] t11256 = true := by
  decide +kernel
def t11255 : CertTree := (.branch false t27364 [(1,t27365),(3,t27366),(4,t27367),(8,t27368)])
theorem t11255_ok : checkTreeNode 11 72 7 [1,0,3,0,0,6,5,4,0,2] [] [] t11255 = true := by
  dsimp only [t11255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27364_ok,t27365_ok,t27366_ok,t27367_ok,t27368_ok]
  decide +kernel
def t11254 : CertTree := (.branch false t27359 [(1,t27360),(3,t27361),(5,t27362),(8,t27363)])
theorem t11254_ok : checkTreeNode 11 72 7 [1,0,3,0,6,0,5,4,0,2] [] [] t11254 = true := by
  dsimp only [t11254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27359_ok,t27360_ok,t27361_ok,t27362_ok,t27363_ok]
  decide +kernel
def t11253 : CertTree := (.conflictDup 2 4 6 8)
theorem t11253_ok : checkTreeNode 11 72 7 [1,0,3,6,0,0,5,4,0,2] [] [] t11253 = true := by
  decide +kernel
def t11252 : CertTree := (.conflictDup 1 3 6 8)
theorem t11252_ok : checkTreeNode 11 72 7 [1,6,3,0,0,0,5,4,0,2] [] [] t11252 = true := by
  decide +kernel
def t11251 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t11251_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,5,4,0,2] [6] [] t11251 = true := by
  decide +kernel
def t11250 : CertTree := (.branch false t27354 [(1,t27355),(3,t27356),(4,t27357),(6,t27358)])
theorem t11250_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,0,4,6,2] [] [] t11250 = true := by
  dsimp only [t11250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27354_ok,t27355_ok,t27356_ok,t27357_ok,t27358_ok]
  decide +kernel
def t11249 : CertTree := (.branch false t27349 [(1,t27350),(3,t27351),(4,t27352),(8,t27353)])
theorem t11249_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,6,4,0,2] [] [] t11249 = true := by
  dsimp only [t11249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27349_ok,t27350_ok,t27351_ok,t27352_ok,t27353_ok]
  decide +kernel
def t11248 : CertTree := (.branch false t27344 [(1,t27345),(3,t27346),(6,t27347),(8,t27348)])
theorem t11248_ok : checkTreeNode 11 72 7 [1,0,3,0,6,5,0,4,0,2] [] [] t11248 = true := by
  dsimp only [t11248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27344_ok,t27345_ok,t27346_ok,t27347_ok,t27348_ok]
  decide +kernel
def t11247 : CertTree := (.branch false t27339 [(1,t27340),(4,t27341),(6,t27342),(8,t27343)])
theorem t11247_ok : checkTreeNode 11 72 7 [1,0,3,6,0,5,0,4,0,2] [] [] t11247 = true := by
  dsimp only [t11247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27339_ok,t27340_ok,t27341_ok,t27342_ok,t27343_ok]
  decide +kernel
def t11246 : CertTree := (.advance 0 2 t27338)
theorem t11246_ok : checkTreeNode 11 72 7 [1,6,3,0,0,5,0,4,0,2] [] [] t11246 = true := by
  dsimp only [t11246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27338_ok]
  decide +kernel
def t11245 : CertTree := (.dual 16 [(2,p 0x1529282a41cc3cd1483122082),(1,p 0x54a4a078e730d14840e1882)] [])
theorem t11245_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,0,4,0,2] [6] [] t11245 = true := by
  decide +kernel
def t11244 : CertTree := (.branch false t27333 [(1,t27334),(3,t27335),(5,t27336),(6,t27337)])
theorem t11244_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,0,4,6,2] [] [] t11244 = true := by
  dsimp only [t11244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27333_ok,t27334_ok,t27335_ok,t27336_ok,t27337_ok]
  decide +kernel
def t11243 : CertTree := (.branch false t27328 [(1,t27329),(3,t27330),(5,t27331),(8,t27332)])
theorem t11243_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,6,4,0,2] [] [] t11243 = true := by
  dsimp only [t11243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27328_ok,t27329_ok,t27330_ok,t27331_ok,t27332_ok]
  decide +kernel
def t11242 : CertTree := (.branch false t27323 [(1,t27324),(3,t27325),(6,t27326),(8,t27327)])
theorem t11242_ok : checkTreeNode 11 72 7 [1,0,3,0,5,6,0,4,0,2] [] [] t11242 = true := by
  dsimp only [t11242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27323_ok,t27324_ok,t27325_ok,t27326_ok,t27327_ok]
  decide +kernel
def t11241 : CertTree := (.branch false t27318 [(1,t27319),(5,t27320),(6,t27321),(8,t27322)])
theorem t11241_ok : checkTreeNode 11 72 7 [1,0,3,6,5,0,0,4,0,2] [] [] t11241 = true := by
  dsimp only [t11241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27318_ok,t27319_ok,t27320_ok,t27321_ok,t27322_ok]
  decide +kernel
def t11240 : CertTree := (.advance 0 2 t27317)
theorem t11240_ok : checkTreeNode 11 72 7 [1,6,3,0,5,0,0,4,0,2] [] [] t11240 = true := by
  dsimp only [t11240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27317_ok]
  decide +kernel
def t11239 : CertTree := (.dual 16 [(2,p 0x1529282a88e628d1483122082),(1,p 0x54a4a079e318a14840e1882)] [])
theorem t11239_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,0,4,0,2] [6] [] t11239 = true := by
  decide +kernel
def t3575 : CertTree := (.conflictDup 0 2 8 10)
theorem t3575_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,0,0,4,2] [] [] t3575 = true := by
  decide +kernel
def t3574 : CertTree := (.dual 10001 [(1250,p 0x155513cd1483122082),(417,p 0x54f3cd14840e1882),(416,p 0xf34b10840a1082),(834,p 0x1a294a)] [])
theorem t3574_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,0,4,2] [5] [] t3574 = true := by
  decide +kernel
def t3573 : CertTree := (.branch false t11257 [(1,t11258),(3,t11259),(4,t11260),(5,t11261),(6,t11262)])
theorem t3573_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,4,5,2] [] [] t3573 = true := by
  dsimp only [t3573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11257_ok,t11258_ok,t11259_ok,t11260_ok,t11261_ok,t11262_ok]
  decide +kernel
def t3572 : CertTree := (.branch false t11251 [(1,t11252),(3,t11253),(4,t11254),(5,t11255),(8,t11256)])
theorem t3572_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,5,4,0,2] [] [] t3572 = true := by
  dsimp only [t3572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11251_ok,t11252_ok,t11253_ok,t11254_ok,t11255_ok,t11256_ok]
  decide +kernel
def t3571 : CertTree := (.branch false t11245 [(1,t11246),(3,t11247),(4,t11248),(6,t11249),(8,t11250)])
theorem t3571_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,0,4,0,2] [] [] t3571 = true := by
  dsimp only [t3571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11245_ok,t11246_ok,t11247_ok,t11248_ok,t11249_ok,t11250_ok]
  decide +kernel
def t3570 : CertTree := (.branch false t11239 [(1,t11240),(3,t11241),(5,t11242),(6,t11243),(8,t11244)])
theorem t3570_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,0,4,0,2] [] [] t3570 = true := by
  dsimp only [t3570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11239_ok,t11240_ok,t11241_ok,t11242_ok,t11243_ok,t11244_ok]
  decide +kernel
end Pure11L72
