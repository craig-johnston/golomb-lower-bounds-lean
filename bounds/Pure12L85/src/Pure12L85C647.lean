import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209950 : CertTree := (.conflictDup 0 4 7 11)
theorem t209950_ok : checkTreeNode 12 85 16 [2,1,15,9,5,8,12,6,10,7,4] [] [] t209950 = true := by
  decide +kernel
def t209949 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209949_ok : checkTreeNode 12 85 16 [2,1,0,9,5,8,12,6,10,7,4] [15] [] t209949 = true := by
  decide +kernel
def t207076 : CertTree := (.branch false t209949 [(2,t209950)])
theorem t207076_ok : checkTreeNode 12 85 15 [2,1,0,9,5,8,12,6,10,7,4] [] [] t207076 = true := by
  dsimp only [t207076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209949_ok,t209950_ok]
  decide +kernel
def t198754 : CertTree := (.advance 3 5 t207076)
theorem t198754_ok : checkTreeNode 12 85 14 [2,1,0,9,5,8,12,6,10,7,4] [] [] t198754 = true := by
  dsimp only [t198754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207076_ok]
  decide +kernel
def t180251 : CertTree := (.advance 4 6 t198754)
theorem t180251_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,12,6,10,7,4] [] [] t180251 = true := by
  dsimp only [t180251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198754_ok]
  decide +kernel
def t180250 : CertTree := (.conflictDup 2 4 8 11)
theorem t180250_ok : checkTreeNode 12 85 13 [2,1,12,9,5,8,0,6,10,7,4] [] [] t180250 = true := by
  decide +kernel
def t180249 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180249_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,0,6,10,7,4] [12] [] t180249 = true := by
  decide +kernel
def t180248 : CertTree := (.conflictDup 5 7 8 11)
theorem t180248_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,12,6,10,7,4] [] [] t180248 = true := by
  decide +kernel
def t180247 : CertTree := (.conflictDup 1 4 8 11)
theorem t180247_ok : checkTreeNode 12 85 13 [2,1,12,8,5,9,0,6,10,7,4] [] [] t180247 = true := by
  decide +kernel
def t180246 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180246_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,0,6,10,7,4] [12] [] t180246 = true := by
  decide +kernel
def t180245 : CertTree := (.conflictDup 5 7 8 10)
theorem t180245_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,10,6,12,7,4] [] [] t180245 = true := by
  decide +kernel
def t180244 : CertTree := (.conflictDup 2 5 5 8)
theorem t180244_ok : checkTreeNode 12 85 13 [2,1,12,8,5,9,10,6,0,7,4] [] [] t180244 = true := by
  decide +kernel
def t180243 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180243_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,10,6,0,7,4] [12] [] t180243 = true := by
  decide +kernel
def t148545 : CertTree := (.branch false t180249 [(2,t180250),(6,t180251)])
theorem t148545_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,0,6,10,7,4] [] [] t148545 = true := by
  dsimp only [t148545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180249_ok,t180250_ok,t180251_ok]
  decide +kernel
def t148544 : CertTree := (.branch false t180246 [(2,t180247),(6,t180248)])
theorem t148544_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,0,6,10,7,4] [] [] t148544 = true := by
  dsimp only [t148544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180246_ok,t180247_ok,t180248_ok]
  decide +kernel
def t148543 : CertTree := (.branch false t180243 [(2,t180244),(8,t180245)])
theorem t148543_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,10,6,0,7,4] [] [] t148543 = true := by
  dsimp only [t148543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180243_ok,t180244_ok,t180245_ok]
  decide +kernel
def t148542 : CertTree := (.conflictDup 6 8 8 10)
theorem t148542_ok : checkTreeNode 12 85 12 [2,1,0,10,5,7,11,6,8,9,4] [] [] t148542 = true := by
  decide +kernel
def t148541 : CertTree := (.conflictDup 2 4 8 11)
theorem t148541_ok : checkTreeNode 12 85 12 [2,1,11,10,5,7,0,6,8,9,4] [] [] t148541 = true := by
  decide +kernel
def t148540 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148540_ok : checkTreeNode 12 85 12 [2,1,0,10,5,7,0,6,8,9,4] [11] [] t148540 = true := by
  decide +kernel
def t148539 : CertTree := (.conflictDup 5 7 8 11)
theorem t148539_ok : checkTreeNode 12 85 12 [2,1,0,7,5,10,11,6,8,9,4] [] [] t148539 = true := by
  decide +kernel
def t148538 : CertTree := (.conflictDup 0 4 8 11)
theorem t148538_ok : checkTreeNode 12 85 12 [2,1,11,7,5,10,0,6,8,9,4] [] [] t148538 = true := by
  decide +kernel
def t148537 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148537_ok : checkTreeNode 12 85 12 [2,1,0,7,5,10,0,6,8,9,4] [11] [] t148537 = true := by
  decide +kernel
def t109022 : CertTree := (.conflictDup 6 8 8 10)
theorem t109022_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,10,6,9,7,4] [] [] t109022 = true := by
  decide +kernel
def t109021 : CertTree := (.conflictDup 3 5 7 9)
theorem t109021_ok : checkTreeNode 12 85 11 [2,1,0,10,5,8,0,6,9,7,4] [] [] t109021 = true := by
  decide +kernel
def t109020 : CertTree := (.conflictDup 1 3 9 11)
theorem t109020_ok : checkTreeNode 12 85 11 [2,1,10,0,5,8,0,6,9,7,4] [] [] t109020 = true := by
  decide +kernel
def t109019 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109019_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,0,6,9,7,4] [10] [] t109019 = true := by
  decide +kernel
def t109018 : CertTree := (.conflictDup 5 7 8 10)
theorem t109018_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,9,6,10,7,4] [] [] t109018 = true := by
  decide +kernel
def t109017 : CertTree := (.conflictDup 3 5 6 8)
theorem t109017_ok : checkTreeNode 12 85 11 [2,1,0,10,5,8,9,6,0,7,4] [] [] t109017 = true := by
  decide +kernel
def t109016 : CertTree := (.conflictDup 1 3 9 11)
theorem t109016_ok : checkTreeNode 12 85 11 [2,1,10,0,5,8,9,6,0,7,4] [] [] t109016 = true := by
  decide +kernel
def t109015 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109015_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,9,6,0,7,4] [10] [] t109015 = true := by
  decide +kernel
def t109014 : CertTree := (.advance 9 11 t148545)
theorem t109014_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,0,6,10,7,4] [] [] t109014 = true := by
  dsimp only [t109014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148545_ok]
  decide +kernel
def t109013 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t109013_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,10,6,0,7,4] [] [] t109013 = true := by
  decide +kernel
def t109012 : CertTree := (.conflictDup 1 3 9 11)
theorem t109012_ok : checkTreeNode 12 85 11 [2,1,10,9,5,8,0,6,0,7,4] [] [] t109012 = true := by
  decide +kernel
def t109011 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109011_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,0,6,0,7,4] [10] [] t109011 = true := by
  decide +kernel
def t109010 : CertTree := (.conflictDup 6 8 8 10)
theorem t109010_ok : checkTreeNode 12 85 11 [2,1,0,8,5,0,10,6,9,7,4] [] [] t109010 = true := by
  decide +kernel
def t109009 : CertTree := (.conflictDup 4 6 7 9)
theorem t109009_ok : checkTreeNode 12 85 11 [2,1,0,8,5,10,0,6,9,7,4] [] [] t109009 = true := by
  decide +kernel
def t109008 : CertTree := (.conflictDup 1 3 9 11)
theorem t109008_ok : checkTreeNode 12 85 11 [2,1,10,8,5,0,0,6,9,7,4] [] [] t109008 = true := by
  decide +kernel
def t109007 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109007_ok : checkTreeNode 12 85 11 [2,1,0,8,5,0,0,6,9,7,4] [10] [] t109007 = true := by
  decide +kernel
def t109006 : CertTree := (.advance 9 11 t148544)
theorem t109006_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,0,6,10,7,4] [] [] t109006 = true := by
  dsimp only [t109006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148544_ok]
  decide +kernel
def t109005 : CertTree := (.advance 9 11 t148543)
theorem t109005_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,10,6,0,7,4] [] [] t109005 = true := by
  dsimp only [t109005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148543_ok]
  decide +kernel
def t109004 : CertTree := (.conflictDup 1 3 9 11)
theorem t109004_ok : checkTreeNode 12 85 11 [2,1,10,8,5,9,0,6,0,7,4] [] [] t109004 = true := by
  decide +kernel
def t109003 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109003_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,0,6,0,7,4] [10] [] t109003 = true := by
  decide +kernel
def t109002 : CertTree := (.conflictDup 5 7 8 11)
theorem t109002_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,10,6,7,8,4] [] [] t109002 = true := by
  decide +kernel
def t109001 : CertTree := (.conflictDup 3 5 8 10)
theorem t109001_ok : checkTreeNode 12 85 11 [2,1,0,10,5,9,0,6,7,8,4] [] [] t109001 = true := by
  decide +kernel
def t109000 : CertTree := (.conflictDup 0 3 7 9)
theorem t109000_ok : checkTreeNode 12 85 11 [2,1,10,0,5,9,0,6,7,8,4] [] [] t109000 = true := by
  decide +kernel
def t108999 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108999_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,0,6,7,8,4] [10] [] t108999 = true := by
  decide +kernel
def t108998 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t108998_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,10,6,7,8,4] [] [] t108998 = true := by
  decide +kernel
def t108997 : CertTree := (.conflictDup 4 6 8 10)
theorem t108997_ok : checkTreeNode 12 85 11 [2,1,0,9,5,10,0,6,7,8,4] [] [] t108997 = true := by
  decide +kernel
def t108996 : CertTree := (.conflictDup 2 4 8 11)
theorem t108996_ok : checkTreeNode 12 85 11 [2,1,10,9,5,0,0,6,7,8,4] [] [] t108996 = true := by
  decide +kernel
def t108995 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108995_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,0,6,7,8,4] [10] [] t108995 = true := by
  decide +kernel
def t108994 : CertTree := (.conflictDup 5 8 8 11)
theorem t108994_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,7,6,10,8,4] [] [] t108994 = true := by
  decide +kernel
def t108993 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t108993_ok : checkTreeNode 12 85 11 [2,1,0,10,5,9,7,6,0,8,4] [] [] t108993 = true := by
  decide +kernel
def t108992 : CertTree := (.conflictDup 0 3 6 8)
theorem t108992_ok : checkTreeNode 12 85 11 [2,1,10,0,5,9,7,6,0,8,4] [] [] t108992 = true := by
  decide +kernel
def t108991 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t108991_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,7,6,0,8,4] [10] [] t108991 = true := by
  decide +kernel
def t108990 : CertTree := (.conflictDup 5 7 8 10)
theorem t108990_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,10,6,8,9,4] [] [] t108990 = true := by
  decide +kernel
def t108989 : CertTree := (.branch false t148540 [(2,t148541),(6,t148542)])
theorem t108989_ok : checkTreeNode 12 85 11 [2,1,0,10,5,7,0,6,8,9,4] [] [] t108989 = true := by
  dsimp only [t108989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148540_ok,t148541_ok,t148542_ok]
  decide +kernel
def t108988 : CertTree := (.conflictDup 0 3 9 11)
theorem t108988_ok : checkTreeNode 12 85 11 [2,1,10,0,5,7,0,6,8,9,4] [] [] t108988 = true := by
  decide +kernel
def t108987 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108987_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,0,6,8,9,4] [10] [] t108987 = true := by
  decide +kernel
def t108986 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t108986_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,10,6,8,9,4] [] [] t108986 = true := by
  decide +kernel
def t108985 : CertTree := (.branch false t148537 [(2,t148538),(6,t148539)])
theorem t108985_ok : checkTreeNode 12 85 11 [2,1,0,7,5,10,0,6,8,9,4] [] [] t108985 = true := by
  dsimp only [t108985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148537_ok,t148538_ok,t148539_ok]
  decide +kernel
def t108984 : CertTree := (.conflictDup 0 3 9 11)
theorem t108984_ok : checkTreeNode 12 85 11 [2,1,10,7,5,0,0,6,8,9,4] [] [] t108984 = true := by
  decide +kernel
def t108983 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108983_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,0,6,8,9,4] [10] [] t108983 = true := by
  decide +kernel
def t71047 : CertTree := (.conflictDup 6 8 8 10)
theorem t71047_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,9,6,8,7,4] [] [] t71047 = true := by
  decide +kernel
def t71046 : CertTree := (.conflictDup 4 6 7 9)
theorem t71046_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,0,6,8,7,4] [] [] t71046 = true := by
  decide +kernel
def t71045 : CertTree := (.conflictDup 3 5 7 9)
theorem t71045_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,0,6,8,7,4] [] [] t71045 = true := by
  decide +kernel
def t71044 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t71044_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,0,6,8,7,4] [] [] t71044 = true := by
  decide +kernel
def t71043 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t71043_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,0,6,8,7,4] [9] [] t71043 = true := by
  decide +kernel
def t71042 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71042_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,6,9,7,4] [] [] t71042 = true := by
  decide +kernel
def t71041 : CertTree := (.conflictDup 4 6 6 8)
theorem t71041_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,8,6,0,7,4] [] [] t71041 = true := by
  decide +kernel
def t71040 : CertTree := (.conflictDup 3 5 6 8)
theorem t71040_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,8,6,0,7,4] [] [] t71040 = true := by
  decide +kernel
def t71039 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x4a523463142108),(1,p 0x94a4318c)] [])
theorem t71039_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,8,6,0,7,4] [] [] t71039 = true := by
  decide +kernel
def t71038 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71038_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,6,0,7,4] [9] [] t71038 = true := by
  decide +kernel
def t71037 : CertTree := (.branch false t109019 [(2,t109020),(3,t109021),(6,t109022)])
theorem t71037_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,0,6,9,7,4] [] [] t71037 = true := by
  dsimp only [t71037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109019_ok,t109020_ok,t109021_ok,t109022_ok]
  decide +kernel
def t71036 : CertTree := (.branch false t109015 [(2,t109016),(3,t109017),(8,t109018)])
theorem t71036_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,9,6,0,7,4] [] [] t71036 = true := by
  dsimp only [t71036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109015_ok,t109016_ok,t109017_ok,t109018_ok]
  decide +kernel
def t71035 : CertTree := (.branch false t109011 [(2,t109012),(6,t109013),(8,t109014)])
theorem t71035_ok : checkTreeNode 12 85 10 [2,1,0,9,5,8,0,6,0,7,4] [] [] t71035 = true := by
  dsimp only [t71035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109011_ok,t109012_ok,t109013_ok,t109014_ok]
  decide +kernel
def t71034 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t71034_ok : checkTreeNode 12 85 10 [2,1,9,0,5,8,0,6,0,7,4] [] [] t71034 = true := by
  decide +kernel
def t71033 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71033_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,0,6,0,7,4] [9] [] t71033 = true := by
  decide +kernel
def t71032 : CertTree := (.branch false t109007 [(2,t109008),(5,t109009),(6,t109010)])
theorem t71032_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,0,6,9,7,4] [] [] t71032 = true := by
  dsimp only [t71032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109007_ok,t109008_ok,t109009_ok,t109010_ok]
  decide +kernel
def t71031 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t71031_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,9,6,0,7,4] [] [] t71031 = true := by
  decide +kernel
def t71030 : CertTree := (.branch false t109003 [(2,t109004),(6,t109005),(8,t109006)])
theorem t71030_ok : checkTreeNode 12 85 10 [2,1,0,8,5,9,0,6,0,7,4] [] [] t71030 = true := by
  dsimp only [t71030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109003_ok,t109004_ok,t109005_ok,t109006_ok]
  decide +kernel
def t71029 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t71029_ok : checkTreeNode 12 85 10 [2,1,9,8,5,0,0,6,0,7,4] [] [] t71029 = true := by
  decide +kernel
def t71028 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71028_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,0,6,0,7,4] [9] [] t71028 = true := by
  decide +kernel
def t71027 : CertTree := (.conflictDup 6 8 8 10)
theorem t71027_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,9,6,7,8,4] [] [] t71027 = true := by
  decide +kernel
def t71026 : CertTree := (.branch false t108999 [(2,t109000),(3,t109001),(6,t109002)])
theorem t71026_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,0,6,7,8,4] [] [] t71026 = true := by
  dsimp only [t71026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108999_ok,t109000_ok,t109001_ok,t109002_ok]
  decide +kernel
def t71025 : CertTree := (.branch false t108995 [(2,t108996),(5,t108997),(6,t108998)])
theorem t71025_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,0,6,7,8,4] [] [] t71025 = true := by
  dsimp only [t71025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108995_ok,t108996_ok,t108997_ok,t108998_ok]
  decide +kernel
def t71024 : CertTree := (.conflictDup 0 3 9 11)
theorem t71024_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,0,6,7,8,4] [] [] t71024 = true := by
  decide +kernel
def t71023 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t71023_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,0,6,7,8,4] [9] [] t71023 = true := by
  decide +kernel
def t71022 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t71022_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,6,9,8,4] [] [] t71022 = true := by
  decide +kernel
def t71021 : CertTree := (.branch false t108991 [(2,t108992),(3,t108993),(8,t108994)])
theorem t71021_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,7,6,0,8,4] [] [] t71021 = true := by
  dsimp only [t71021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108991_ok,t108992_ok,t108993_ok,t108994_ok]
  decide +kernel
def t71020 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t71020_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,7,6,0,8,4] [] [] t71020 = true := by
  decide +kernel
def t71019 : CertTree := (.conflictDup 0 3 9 11)
theorem t71019_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,7,6,0,8,4] [] [] t71019 = true := by
  decide +kernel
def t71018 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71018_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,6,0,8,4] [9] [] t71018 = true := by
  decide +kernel
def t71017 : CertTree := (.branch false t108987 [(2,t108988),(3,t108989),(6,t108990)])
theorem t71017_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,6,8,9,4] [] [] t71017 = true := by
  dsimp only [t71017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108987_ok,t108988_ok,t108989_ok,t108990_ok]
  decide +kernel
def t71016 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71016_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,9,6,8,0,4] [] [] t71016 = true := by
  decide +kernel
def t71015 : CertTree := (.conflictDup 3 5 7 9)
theorem t71015_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,0,6,8,0,4] [] [] t71015 = true := by
  decide +kernel
def t71014 : CertTree := (.conflictDup 0 3 4 6)
theorem t71014_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,0,6,8,0,4] [] [] t71014 = true := by
  decide +kernel
def t71013 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t71013_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,6,8,0,4] [9] [] t71013 = true := by
  decide +kernel
def t71012 : CertTree := (.branch false t108983 [(2,t108984),(5,t108985),(6,t108986)])
theorem t71012_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,0,6,8,9,4] [] [] t71012 = true := by
  dsimp only [t71012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108983_ok,t108984_ok,t108985_ok,t108986_ok]
  decide +kernel
def t71011 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t71011_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,9,6,8,0,4] [] [] t71011 = true := by
  decide +kernel
def t71010 : CertTree := (.conflictDup 4 6 7 9)
theorem t71010_ok : checkTreeNode 12 85 10 [2,1,0,7,5,9,0,6,8,0,4] [] [] t71010 = true := by
  decide +kernel
def t71009 : CertTree := (.conflictDup 0 3 3 5)
theorem t71009_ok : checkTreeNode 12 85 10 [2,1,9,7,5,0,0,6,8,0,4] [] [] t71009 = true := by
  decide +kernel
def t71008 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t71008_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,0,6,8,0,4] [9] [] t71008 = true := by
  decide +kernel
def t38181 : CertTree := (.branch false t71043 [(2,t71044),(3,t71045),(5,t71046),(6,t71047)])
theorem t38181_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,6,8,7,4] [] [] t38181 = true := by
  dsimp only [t38181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71043_ok,t71044_ok,t71045_ok,t71046_ok,t71047_ok]
  decide +kernel
def t38180 : CertTree := (.branch false t71038 [(2,t71039),(3,t71040),(5,t71041),(8,t71042)])
theorem t38180_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,6,0,7,4] [] [] t38180 = true := by
  dsimp only [t38180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71038_ok,t71039_ok,t71040_ok,t71041_ok,t71042_ok]
  decide +kernel
def t38179 : CertTree := (.branch false t71033 [(2,t71034),(3,t71035),(6,t71036),(8,t71037)])
theorem t38179_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,6,0,7,4] [] [] t38179 = true := by
  dsimp only [t38179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71033_ok,t71034_ok,t71035_ok,t71036_ok,t71037_ok]
  decide +kernel
def t38178 : CertTree := (.branch false t71028 [(2,t71029),(5,t71030),(6,t71031),(8,t71032)])
theorem t38178_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,6,0,7,4] [] [] t38178 = true := by
  dsimp only [t38178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71028_ok,t71029_ok,t71030_ok,t71031_ok,t71032_ok]
  decide +kernel
def t38177 : CertTree := (.conflictDup 0 3 9 11)
theorem t38177_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,6,0,7,4] [] [] t38177 = true := by
  decide +kernel
def t38176 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38176_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,6,0,7,4] [8] [] t38176 = true := by
  decide +kernel
def t38175 : CertTree := (.branch false t71023 [(2,t71024),(3,t71025),(5,t71026),(6,t71027)])
theorem t38175_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,6,7,8,4] [] [] t38175 = true := by
  dsimp only [t38175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71023_ok,t71024_ok,t71025_ok,t71026_ok,t71027_ok]
  decide +kernel
def t38174 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38174_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,6,7,0,4] [] [] t38174 = true := by
  decide +kernel
def t38173 : CertTree := (.conflictDup 4 6 7 9)
theorem t38173_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,6,7,0,4] [] [] t38173 = true := by
  decide +kernel
def t38172 : CertTree := (.conflictDup 3 5 7 9)
theorem t38172_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,6,7,0,4] [] [] t38172 = true := by
  decide +kernel
def t38171 : CertTree := (.dual 10003 [(870,p 0x172d4916a4134c831468a41852082902),(434,p 0x16a50f3463142108),(1739,p 0x5a943c63182108),(435,p 0x294a1e318c)] [])
theorem t38171_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,6,7,0,4] [] [] t38171 = true := by
  decide +kernel
def t38170 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t38170_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,6,7,0,4] [8] [] t38170 = true := by
  decide +kernel
def t38169 : CertTree := (.branch false t71018 [(2,t71019),(3,t71020),(5,t71021),(8,t71022)])
theorem t38169_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,6,0,8,4] [] [] t38169 = true := by
  dsimp only [t38169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71018_ok,t71019_ok,t71020_ok,t71021_ok,t71022_ok]
  decide +kernel
def t38168 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38168_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,6,8,0,4] [] [] t38168 = true := by
  decide +kernel
def t38167 : CertTree := (.conflictDup 4 6 6 8)
theorem t38167_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,7,6,0,0,4] [] [] t38167 = true := by
  decide +kernel
def t38166 : CertTree := (.conflictDup 3 5 6 8)
theorem t38166_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,7,6,0,0,4] [] [] t38166 = true := by
  decide +kernel
def t38165 : CertTree := (.dual 10003 [(263,p 0x175cb4a0524e4c831468a41852082902),(790,p 0x175cb4a0524e44831468a41852082902),(526,p 0x2e4a523c63142108),(789,p 0x5c94a4318c)] [])
theorem t38165_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,7,6,0,0,4] [] [] t38165 = true := by
  decide +kernel
def t38164 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t38164_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,6,0,0,4] [8] [] t38164 = true := by
  decide +kernel
def t38163 : CertTree := (.conflictDup 4 6 9 11)
theorem t38163_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,6,0,8,4] [] [] t38163 = true := by
  decide +kernel
def t38162 : CertTree := (.branch false t71013 [(2,t71014),(3,t71015),(6,t71016),(9,t71017)])
theorem t38162_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,6,8,0,4] [] [] t38162 = true := by
  dsimp only [t38162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71013_ok,t71014_ok,t71015_ok,t71016_ok,t71017_ok]
  decide +kernel
def t38161 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38161_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,8,6,0,0,4] [] [] t38161 = true := by
  decide +kernel
def t38160 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38160_ok : checkTreeNode 12 85 9 [2,1,0,8,5,7,0,6,0,0,4] [] [] t38160 = true := by
  decide +kernel
def t38159 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t38159_ok : checkTreeNode 12 85 9 [2,1,8,0,5,7,0,6,0,0,4] [] [] t38159 = true := by
  decide +kernel
def t38158 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t38158_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,6,0,0,4] [8] [] t38158 = true := by
  decide +kernel
def t38157 : CertTree := (.conflictDup 3 5 9 11)
theorem t38157_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,6,0,8,4] [] [] t38157 = true := by
  decide +kernel
def t38156 : CertTree := (.branch false t71008 [(2,t71009),(5,t71010),(6,t71011),(9,t71012)])
theorem t38156_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,6,8,0,4] [] [] t38156 = true := by
  dsimp only [t38156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71008_ok,t71009_ok,t71010_ok,t71011_ok,t71012_ok]
  decide +kernel
def t38155 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38155_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,8,6,0,0,4] [] [] t38155 = true := by
  decide +kernel
def t38154 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38154_ok : checkTreeNode 12 85 9 [2,1,0,7,5,8,0,6,0,0,4] [] [] t38154 = true := by
  decide +kernel
def t38153 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t38153_ok : checkTreeNode 12 85 9 [2,1,8,7,5,0,0,6,0,0,4] [] [] t38153 = true := by
  decide +kernel
def t38152 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t38152_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,6,0,0,4] [8] [] t38152 = true := by
  decide +kernel
def t19112 : CertTree := (.branch false t38176 [(2,t38177),(3,t38178),(5,t38179),(6,t38180),(8,t38181)])
theorem t19112_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,6,0,7,4] [] [] t19112 = true := by
  dsimp only [t19112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38176_ok,t38177_ok,t38178_ok,t38179_ok,t38180_ok,t38181_ok]
  decide +kernel
def t19111 : CertTree := (.branch false t38170 [(2,t38171),(3,t38172),(5,t38173),(6,t38174),(9,t38175)])
theorem t19111_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,6,7,0,4] [] [] t19111 = true := by
  dsimp only [t19111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38170_ok,t38171_ok,t38172_ok,t38173_ok,t38174_ok,t38175_ok]
  decide +kernel
def t19110 : CertTree := (.branch false t38164 [(2,t38165),(3,t38166),(5,t38167),(8,t38168),(9,t38169)])
theorem t19110_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,7,6,0,0,4] [] [] t19110 = true := by
  dsimp only [t19110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38164_ok,t38165_ok,t38166_ok,t38167_ok,t38168_ok,t38169_ok]
  decide +kernel
def t19109 : CertTree := (.branch false t38158 [(2,t38159),(3,t38160),(6,t38161),(8,t38162),(9,t38163)])
theorem t19109_ok : checkTreeNode 12 85 8 [2,1,0,0,5,7,0,6,0,0,4] [] [] t19109 = true := by
  dsimp only [t19109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38158_ok,t38159_ok,t38160_ok,t38161_ok,t38162_ok,t38163_ok]
  decide +kernel
def t19108 : CertTree := (.branch false t38152 [(2,t38153),(5,t38154),(6,t38155),(8,t38156),(9,t38157)])
theorem t19108_ok : checkTreeNode 12 85 8 [2,1,0,7,5,0,0,6,0,0,4] [] [] t19108 = true := by
  dsimp only [t19108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38152_ok,t38153_ok,t38154_ok,t38155_ok,t38156_ok,t38157_ok]
  decide +kernel
def t19107 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t19107_ok : checkTreeNode 12 85 8 [2,1,7,0,5,0,0,6,0,0,4] [] [] t19107 = true := by
  decide +kernel
def t19106 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t19106_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,6,0,0,4] [7] [] t19106 = true := by
  decide +kernel
def t8857 : CertTree := (.branch false t19106 [(2,t19107),(3,t19108),(5,t19109),(6,t19110),(8,t19111),(9,t19112)])
theorem t8857_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,6,0,0,4] [] [] t8857 = true := by
  dsimp only [t8857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19106_ok,t19107_ok,t19108_ok,t19109_ok,t19110_ok,t19111_ok,t19112_ok]
  decide +kernel
end Pure12L85
