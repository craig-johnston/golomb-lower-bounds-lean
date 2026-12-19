import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224237 : CertTree := (.conflictDup 3 5 7 9)
theorem t224237_ok : checkTreeNode 11 72 15 [4,1,11,13,7,8,2,14,6,3] [] [] t224237 = true := by
  decide +kernel
def t224236 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t224236_ok : checkTreeNode 11 72 15 [4,1,11,13,7,8,2,0,6,3] [14] [] t224236 = true := by
  decide +kernel
def t224235 : CertTree := (.conflictDup 0 4 6 9)
theorem t224235_ok : checkTreeNode 11 72 15 [4,1,7,10,11,13,2,14,6,3] [] [] t224235 = true := by
  decide +kernel
def t224234 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224234_ok : checkTreeNode 11 72 15 [4,1,7,10,11,13,2,0,6,3] [14] [] t224234 = true := by
  decide +kernel
def t224233 : CertTree := (.conflictDup 2 4 7 10)
theorem t224233_ok : checkTreeNode 11 72 15 [4,1,11,13,9,6,2,14,7,3] [] [] t224233 = true := by
  decide +kernel
def t224232 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t224232_ok : checkTreeNode 11 72 15 [4,1,11,13,9,6,2,0,7,3] [14] [] t224232 = true := by
  decide +kernel
def t224231 : CertTree := (.conflictDup 3 6 7 10)
theorem t224231_ok : checkTreeNode 11 72 15 [4,1,10,7,13,6,2,14,9,3] [] [] t224231 = true := by
  decide +kernel
def t224230 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224230_ok : checkTreeNode 11 72 15 [4,1,10,7,13,6,2,0,9,3] [14] [] t224230 = true := by
  decide +kernel
def t216310 : CertTree := (.conflictDup 4 6 6 8)
theorem t216310_ok : checkTreeNode 11 72 14 [4,1,11,0,7,8,2,13,6,3] [] [] t216310 = true := by
  decide +kernel
def t216309 : CertTree := (.branch false t224236 [(7,t224237)])
theorem t216309_ok : checkTreeNode 11 72 14 [4,1,11,13,7,8,2,0,6,3] [] [] t216309 = true := by
  dsimp only [t216309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224236_ok,t224237_ok]
  decide +kernel
def t216308 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t216308_ok : checkTreeNode 11 72 14 [4,1,11,0,7,8,2,0,6,3] [13] [] t216308 = true := by
  decide +kernel
def t216307 : CertTree := (.conflictDup 1 4 7 9)
theorem t216307_ok : checkTreeNode 11 72 14 [4,1,11,7,0,8,2,13,6,3] [] [] t216307 = true := by
  decide +kernel
def t216306 : CertTree := (.conflictDup 0 4 4 7)
theorem t216306_ok : checkTreeNode 11 72 14 [4,1,11,7,13,8,2,0,6,3] [] [] t216306 = true := by
  decide +kernel
def t216305 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c62902946)] [])
theorem t216305_ok : checkTreeNode 11 72 14 [4,1,11,7,0,8,2,0,6,3] [13] [] t216305 = true := by
  decide +kernel
def t216304 : CertTree := (.conflictDup 1 4 7 9)
theorem t216304_ok : checkTreeNode 11 72 14 [4,1,7,11,10,0,2,13,6,3] [] [] t216304 = true := by
  decide +kernel
def t216303 : CertTree := (.conflictDup 0 4 4 6)
theorem t216303_ok : checkTreeNode 11 72 14 [4,1,7,11,10,13,2,0,6,3] [] [] t216303 = true := by
  decide +kernel
def t216302 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t216302_ok : checkTreeNode 11 72 14 [4,1,7,11,10,0,2,0,6,3] [13] [] t216302 = true := by
  decide +kernel
def t216301 : CertTree := (.conflictDup 0 4 7 10)
theorem t216301_ok : checkTreeNode 11 72 14 [4,1,7,10,11,0,2,13,6,3] [] [] t216301 = true := by
  decide +kernel
def t216300 : CertTree := (.branch false t224234 [(7,t224235)])
theorem t216300_ok : checkTreeNode 11 72 14 [4,1,7,10,11,13,2,0,6,3] [] [] t216300 = true := by
  dsimp only [t216300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224234_ok,t224235_ok]
  decide +kernel
def t216299 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t216299_ok : checkTreeNode 11 72 14 [4,1,7,10,11,0,2,0,6,3] [13] [] t216299 = true := by
  decide +kernel
def t216298 : CertTree := (.conflictDup 4 6 6 8)
theorem t216298_ok : checkTreeNode 11 72 14 [4,1,11,0,9,6,2,13,7,3] [] [] t216298 = true := by
  decide +kernel
def t216297 : CertTree := (.branch false t224232 [(7,t224233)])
theorem t216297_ok : checkTreeNode 11 72 14 [4,1,11,13,9,6,2,0,7,3] [] [] t216297 = true := by
  dsimp only [t216297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224232_ok,t224233_ok]
  decide +kernel
def t216296 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t216296_ok : checkTreeNode 11 72 14 [4,1,11,0,9,6,2,0,7,3] [13] [] t216296 = true := by
  decide +kernel
def t216295 : CertTree := (.conflictDup 2 4 7 9)
theorem t216295_ok : checkTreeNode 11 72 14 [4,1,11,9,0,6,2,13,7,3] [] [] t216295 = true := by
  decide +kernel
def t216294 : CertTree := (.conflictDup 1 4 4 7)
theorem t216294_ok : checkTreeNode 11 72 14 [4,1,11,9,13,6,2,0,7,3] [] [] t216294 = true := by
  decide +kernel
def t216293 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t216293_ok : checkTreeNode 11 72 14 [4,1,11,9,0,6,2,0,7,3] [13] [] t216293 = true := by
  decide +kernel
def t216292 : CertTree := (.conflictDup 0 3 8 10)
theorem t216292_ok : checkTreeNode 11 72 14 [4,1,11,10,0,6,2,7,13,3] [] [] t216292 = true := by
  decide +kernel
def t216291 : CertTree := (.conflictDup 2 4 4 7)
theorem t216291_ok : checkTreeNode 11 72 14 [4,1,11,10,13,6,2,7,0,3] [] [] t216291 = true := by
  decide +kernel
def t216290 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t216290_ok : checkTreeNode 11 72 14 [4,1,11,10,0,6,2,7,0,3] [13] [] t216290 = true := by
  decide +kernel
def t216289 : CertTree := (.conflictDup 0 4 7 9)
theorem t216289_ok : checkTreeNode 11 72 14 [4,1,10,7,0,6,2,13,9,3] [] [] t216289 = true := by
  decide +kernel
def t216288 : CertTree := (.branch false t224230 [(7,t224231)])
theorem t216288_ok : checkTreeNode 11 72 14 [4,1,10,7,13,6,2,0,9,3] [] [] t216288 = true := by
  dsimp only [t216288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224230_ok,t224231_ok]
  decide +kernel
def t216287 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216287_ok : checkTreeNode 11 72 14 [4,1,10,7,0,6,2,0,9,3] [13] [] t216287 = true := by
  decide +kernel
def t200018 : CertTree := (.conflictDup 3 5 7 9)
theorem t200018_ok : checkTreeNode 11 72 13 [4,1,0,11,7,8,2,12,6,3] [] [] t200018 = true := by
  decide +kernel
def t200017 : CertTree := (.conflictDup 0 3 4 7)
theorem t200017_ok : checkTreeNode 11 72 13 [4,1,12,11,7,8,2,0,6,3] [] [] t200017 = true := by
  decide +kernel
def t200016 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t200016_ok : checkTreeNode 11 72 13 [4,1,0,11,7,8,2,0,6,3] [12] [] t200016 = true := by
  decide +kernel
def t200015 : CertTree := (.branch false t216308 [(3,t216309),(7,t216310)])
theorem t200015_ok : checkTreeNode 11 72 13 [4,1,11,0,7,8,2,0,6,3] [] [] t200015 = true := by
  dsimp only [t200015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216308_ok,t216309_ok,t216310_ok]
  decide +kernel
def t200014 : CertTree := (.conflictDup 3 5 6 10)
theorem t200014_ok : checkTreeNode 11 72 13 [4,1,0,7,12,11,2,8,6,3] [] [] t200014 = true := by
  decide +kernel
def t200013 : CertTree := (.conflictDup 0 3 7 10)
theorem t200013_ok : checkTreeNode 11 72 13 [4,1,12,7,0,11,2,8,6,3] [] [] t200013 = true := by
  decide +kernel
def t200012 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200012_ok : checkTreeNode 11 72 13 [4,1,0,7,0,11,2,8,6,3] [12] [] t200012 = true := by
  decide +kernel
def t200011 : CertTree := (.conflictDup 5 7 7 9)
theorem t200011_ok : checkTreeNode 11 72 13 [4,1,0,7,11,12,2,8,6,3] [] [] t200011 = true := by
  decide +kernel
def t200010 : CertTree := (.conflictDup 0 3 7 10)
theorem t200010_ok : checkTreeNode 11 72 13 [4,1,12,7,11,0,2,8,6,3] [] [] t200010 = true := by
  decide +kernel
def t200009 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200009_ok : checkTreeNode 11 72 13 [4,1,0,7,11,0,2,8,6,3] [12] [] t200009 = true := by
  decide +kernel
def t200008 : CertTree := (.conflictDup 4 6 7 10)
theorem t200008_ok : checkTreeNode 11 72 13 [4,1,0,7,12,8,2,11,6,3] [] [] t200008 = true := by
  decide +kernel
def t200007 : CertTree := (.conflictDup 1 4 7 10)
theorem t200007_ok : checkTreeNode 11 72 13 [4,1,12,7,0,8,2,11,6,3] [] [] t200007 = true := by
  decide +kernel
def t200006 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200006_ok : checkTreeNode 11 72 13 [4,1,0,7,0,8,2,11,6,3] [12] [] t200006 = true := by
  decide +kernel
def t200005 : CertTree := (.conflictDup 4 7 7 10)
theorem t200005_ok : checkTreeNode 11 72 13 [4,1,0,7,11,8,2,12,6,3] [] [] t200005 = true := by
  decide +kernel
def t200004 : CertTree := (.conflictDup 2 4 4 6)
theorem t200004_ok : checkTreeNode 11 72 13 [4,1,12,7,11,8,2,0,6,3] [] [] t200004 = true := by
  decide +kernel
def t200003 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t200003_ok : checkTreeNode 11 72 13 [4,1,0,7,11,8,2,0,6,3] [12] [] t200003 = true := by
  decide +kernel
def t200002 : CertTree := (.branch false t216305 [(4,t216306),(7,t216307)])
theorem t200002_ok : checkTreeNode 11 72 13 [4,1,11,7,0,8,2,0,6,3] [] [] t200002 = true := by
  dsimp only [t200002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216305_ok,t216306_ok,t216307_ok]
  decide +kernel
def t200001 : CertTree := (.branch false t216302 [(5,t216303),(7,t216304)])
theorem t200001_ok : checkTreeNode 11 72 13 [4,1,7,11,10,0,2,0,6,3] [] [] t200001 = true := by
  dsimp only [t200001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216302_ok,t216303_ok,t216304_ok]
  decide +kernel
def t200000 : CertTree := (.branch false t216299 [(5,t216300),(7,t216301)])
theorem t200000_ok : checkTreeNode 11 72 13 [4,1,7,10,11,0,2,0,6,3] [] [] t200000 = true := by
  dsimp only [t200000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216299_ok,t216300_ok,t216301_ok]
  decide +kernel
def t199999 : CertTree := (.conflictDup 4 6 7 9)
theorem t199999_ok : checkTreeNode 11 72 13 [4,1,9,0,7,11,2,6,12,3] [] [] t199999 = true := by
  decide +kernel
def t199998 : CertTree := (.conflictDup 3 5 5 8)
theorem t199998_ok : checkTreeNode 11 72 13 [4,1,9,12,7,11,2,6,0,3] [] [] t199998 = true := by
  decide +kernel
def t199997 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t199997_ok : checkTreeNode 11 72 13 [4,1,9,0,7,11,2,6,0,3] [12] [] t199997 = true := by
  decide +kernel
def t199996 : CertTree := (.conflictDup 1 4 7 10)
theorem t199996_ok : checkTreeNode 11 72 13 [4,1,9,11,7,0,2,6,12,3] [] [] t199996 = true := by
  decide +kernel
def t199995 : CertTree := (.conflictDup 2 4 5 8)
theorem t199995_ok : checkTreeNode 11 72 13 [4,1,9,11,7,12,2,6,0,3] [] [] t199995 = true := by
  decide +kernel
def t199994 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t199994_ok : checkTreeNode 11 72 13 [4,1,9,11,7,0,2,6,0,3] [12] [] t199994 = true := by
  decide +kernel
def t199993 : CertTree := (.conflictDup 0 4 7 10)
theorem t199993_ok : checkTreeNode 11 72 13 [4,1,9,7,0,11,2,6,12,3] [] [] t199993 = true := by
  decide +kernel
def t199992 : CertTree := (.conflictDup 3 5 5 8)
theorem t199992_ok : checkTreeNode 11 72 13 [4,1,9,7,12,11,2,6,0,3] [] [] t199992 = true := by
  decide +kernel
def t199991 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t199991_ok : checkTreeNode 11 72 13 [4,1,9,7,0,11,2,6,0,3] [12] [] t199991 = true := by
  decide +kernel
def t199990 : CertTree := (.conflictDup 3 5 5 8)
theorem t199990_ok : checkTreeNode 11 72 13 [4,1,0,11,9,6,2,12,7,3] [] [] t199990 = true := by
  decide +kernel
def t199989 : CertTree := (.conflictDup 0 3 4 7)
theorem t199989_ok : checkTreeNode 11 72 13 [4,1,12,11,9,6,2,0,7,3] [] [] t199989 = true := by
  decide +kernel
def t199988 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t199988_ok : checkTreeNode 11 72 13 [4,1,0,11,9,6,2,0,7,3] [12] [] t199988 = true := by
  decide +kernel
def t199987 : CertTree := (.branch false t216296 [(3,t216297),(7,t216298)])
theorem t199987_ok : checkTreeNode 11 72 13 [4,1,11,0,9,6,2,0,7,3] [] [] t199987 = true := by
  dsimp only [t199987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216296_ok,t216297_ok,t216298_ok]
  decide +kernel
def t199986 : CertTree := (.conflictDup 3 5 7 10)
theorem t199986_ok : checkTreeNode 11 72 13 [4,1,0,9,12,6,2,11,7,3] [] [] t199986 = true := by
  decide +kernel
def t199985 : CertTree := (.conflictDup 2 4 7 10)
theorem t199985_ok : checkTreeNode 11 72 13 [4,1,12,9,0,6,2,11,7,3] [] [] t199985 = true := by
  decide +kernel
def t199984 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199984_ok : checkTreeNode 11 72 13 [4,1,0,9,0,6,2,11,7,3] [12] [] t199984 = true := by
  decide +kernel
def t199983 : CertTree := (.conflictDup 4 7 7 9)
theorem t199983_ok : checkTreeNode 11 72 13 [4,1,0,9,11,6,2,12,7,3] [] [] t199983 = true := by
  decide +kernel
def t199982 : CertTree := (.conflictDup 0 3 4 6)
theorem t199982_ok : checkTreeNode 11 72 13 [4,1,12,9,11,6,2,0,7,3] [] [] t199982 = true := by
  decide +kernel
def t199981 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t199981_ok : checkTreeNode 11 72 13 [4,1,0,9,11,6,2,0,7,3] [12] [] t199981 = true := by
  decide +kernel
def t199980 : CertTree := (.branch false t216293 [(4,t216294),(7,t216295)])
theorem t199980_ok : checkTreeNode 11 72 13 [4,1,11,9,0,6,2,0,7,3] [] [] t199980 = true := by
  dsimp only [t199980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216293_ok,t216294_ok,t216295_ok]
  decide +kernel
def t199979 : CertTree := (.branch false t216290 [(4,t216291),(8,t216292)])
theorem t199979_ok : checkTreeNode 11 72 13 [4,1,11,10,0,6,2,7,0,3] [] [] t199979 = true := by
  dsimp only [t199979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216290_ok,t216291_ok,t216292_ok]
  decide +kernel
def t199978 : CertTree := (.branch false t216287 [(4,t216288),(7,t216289)])
theorem t199978_ok : checkTreeNode 11 72 13 [4,1,10,7,0,6,2,0,9,3] [] [] t199978 = true := by
  dsimp only [t199978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216287_ok,t216288_ok,t216289_ok]
  decide +kernel
def t172910 : CertTree := (.conflictDup 4 7 7 9)
theorem t172910_ok : checkTreeNode 11 72 12 [4,1,0,0,7,8,2,11,6,3] [] [] t172910 = true := by
  decide +kernel
def t172909 : CertTree := (.branch false t200016 [(2,t200017),(7,t200018)])
theorem t172909_ok : checkTreeNode 11 72 12 [4,1,0,11,7,8,2,0,6,3] [] [] t172909 = true := by
  dsimp only [t172909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200016_ok,t200017_ok,t200018_ok]
  decide +kernel
def t172908 : CertTree := (.advance 1 3 t200015)
theorem t172908_ok : checkTreeNode 11 72 12 [4,1,11,0,7,8,2,0,6,3] [] [] t172908 = true := by
  dsimp only [t172908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200015_ok]
  decide +kernel
def t172907 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t172907_ok : checkTreeNode 11 72 12 [4,1,0,0,7,8,2,0,6,3] [11] [] t172907 = true := by
  decide +kernel
def t172906 : CertTree := (.conflictDup 4 6 6 9)
theorem t172906_ok : checkTreeNode 11 72 12 [4,1,0,8,7,11,2,10,6,3] [] [] t172906 = true := by
  decide +kernel
def t172905 : CertTree := (.conflictDup 2 4 7 10)
theorem t172905_ok : checkTreeNode 11 72 12 [4,1,11,8,7,0,2,10,6,3] [] [] t172905 = true := by
  decide +kernel
def t172904 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172904_ok : checkTreeNode 11 72 12 [4,1,0,8,7,0,2,10,6,3] [11] [] t172904 = true := by
  decide +kernel
def t172903 : CertTree := (.conflictDup 4 6 7 9)
theorem t172903_ok : checkTreeNode 11 72 12 [4,1,0,8,7,10,2,11,6,3] [] [] t172903 = true := by
  decide +kernel
def t172902 : CertTree := (.conflictDup 1 3 5 7)
theorem t172902_ok : checkTreeNode 11 72 12 [4,1,11,8,7,10,2,0,6,3] [] [] t172902 = true := by
  decide +kernel
def t172901 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t172901_ok : checkTreeNode 11 72 12 [4,1,0,8,7,10,2,0,6,3] [11] [] t172901 = true := by
  decide +kernel
def t172900 : CertTree := (.branch false t200012 [(2,t200013),(4,t200014)])
theorem t172900_ok : checkTreeNode 11 72 12 [4,1,0,7,0,11,2,8,6,3] [] [] t172900 = true := by
  dsimp only [t172900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200012_ok,t200013_ok,t200014_ok]
  decide +kernel
def t172899 : CertTree := (.branch false t200009 [(2,t200010),(5,t200011)])
theorem t172899_ok : checkTreeNode 11 72 12 [4,1,0,7,11,0,2,8,6,3] [] [] t172899 = true := by
  dsimp only [t172899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200009_ok,t200010_ok,t200011_ok]
  decide +kernel
def t172898 : CertTree := (.conflictDup 1 4 6 10)
theorem t172898_ok : checkTreeNode 11 72 12 [4,1,11,7,0,0,2,8,6,3] [] [] t172898 = true := by
  decide +kernel
def t172897 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t172897_ok : checkTreeNode 11 72 12 [4,1,0,7,0,0,2,8,6,3] [11] [] t172897 = true := by
  decide +kernel
def t172896 : CertTree := (.branch false t200006 [(2,t200007),(4,t200008)])
theorem t172896_ok : checkTreeNode 11 72 12 [4,1,0,7,0,8,2,11,6,3] [] [] t172896 = true := by
  dsimp only [t172896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200006_ok,t200007_ok,t200008_ok]
  decide +kernel
def t172895 : CertTree := (.branch false t200003 [(2,t200004),(7,t200005)])
theorem t172895_ok : checkTreeNode 11 72 12 [4,1,0,7,11,8,2,0,6,3] [] [] t172895 = true := by
  dsimp only [t172895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200003_ok,t200004_ok,t200005_ok]
  decide +kernel
def t172894 : CertTree := (.advance 1 3 t200002)
theorem t172894_ok : checkTreeNode 11 72 12 [4,1,11,7,0,8,2,0,6,3] [] [] t172894 = true := by
  dsimp only [t172894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200002_ok]
  decide +kernel
def t172893 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t172893_ok : checkTreeNode 11 72 12 [4,1,0,7,0,8,2,0,6,3] [11] [] t172893 = true := by
  decide +kernel
def t172892 : CertTree := (.conflictDup 4 6 7 10)
theorem t172892_ok : checkTreeNode 11 72 12 [4,1,0,7,8,11,2,10,6,3] [] [] t172892 = true := by
  decide +kernel
def t172891 : CertTree := (.conflictDup 1 4 7 10)
theorem t172891_ok : checkTreeNode 11 72 12 [4,1,11,7,8,0,2,10,6,3] [] [] t172891 = true := by
  decide +kernel
def t172890 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172890_ok : checkTreeNode 11 72 12 [4,1,0,7,8,0,2,10,6,3] [11] [] t172890 = true := by
  decide +kernel
def t172889 : CertTree := (.conflictDup 4 7 7 10)
theorem t172889_ok : checkTreeNode 11 72 12 [4,1,0,7,8,10,2,11,6,3] [] [] t172889 = true := by
  decide +kernel
def t172888 : CertTree := (.conflictDup 1 3 5 7)
theorem t172888_ok : checkTreeNode 11 72 12 [4,1,11,7,8,10,2,0,6,3] [] [] t172888 = true := by
  decide +kernel
def t172887 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t172887_ok : checkTreeNode 11 72 12 [4,1,0,7,8,10,2,0,6,3] [11] [] t172887 = true := by
  decide +kernel
def t172886 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t172886_ok : checkTreeNode 11 72 12 [4,1,7,0,10,0,2,11,6,3] [] [] t172886 = true := by
  decide +kernel
def t172885 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t172885_ok : checkTreeNode 11 72 12 [4,1,7,0,10,11,2,0,6,3] [] [] t172885 = true := by
  decide +kernel
def t172884 : CertTree := (.advance 0 3 t200001)
theorem t172884_ok : checkTreeNode 11 72 12 [4,1,7,11,10,0,2,0,6,3] [] [] t172884 = true := by
  dsimp only [t172884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200001_ok]
  decide +kernel
def t172883 : CertTree := (.dual 10000 [(294,p 0x2a520e3c731458a41852082102),(1471,p 0x1521071e398a2c420c2104),(588,p 0x29081e318a24420c2104),(294,p 0x1284063182108),(882,p 0x318c)] [])
theorem t172883_ok : checkTreeNode 11 72 12 [4,1,7,0,10,0,2,0,6,3] [11] [] t172883 = true := by
  decide +kernel
def t172882 : CertTree := (.conflictDup 2 4 7 9)
theorem t172882_ok : checkTreeNode 11 72 12 [4,1,7,10,0,0,2,11,6,3] [] [] t172882 = true := by
  decide +kernel
def t172881 : CertTree := (.dual 10000 [(3333,p 0x4c841c294a),(6667,p 0x294a)] [])
theorem t172881_ok : checkTreeNode 11 72 12 [4,1,7,10,0,11,2,0,6,3] [] [] t172881 = true := by
  decide +kernel
def t172880 : CertTree := (.advance 0 3 t200000)
theorem t172880_ok : checkTreeNode 11 72 12 [4,1,7,10,11,0,2,0,6,3] [] [] t172880 = true := by
  dsimp only [t172880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200000_ok]
  decide +kernel
def t172879 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t172879_ok : checkTreeNode 11 72 12 [4,1,7,10,0,0,2,0,6,3] [11] [] t172879 = true := by
  decide +kernel
def t172878 : CertTree := (.conflictDup 4 6 7 9)
theorem t172878_ok : checkTreeNode 11 72 12 [4,1,0,9,7,10,2,6,11,3] [] [] t172878 = true := by
  decide +kernel
def t172877 : CertTree := (.conflictDup 1 3 5 7)
theorem t172877_ok : checkTreeNode 11 72 12 [4,1,11,9,7,10,2,6,0,3] [] [] t172877 = true := by
  decide +kernel
def t172876 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172876_ok : checkTreeNode 11 72 12 [4,1,0,9,7,10,2,6,0,3] [11] [] t172876 = true := by
  decide +kernel
def t172875 : CertTree := (.conflictDup 0 3 8 10)
theorem t172875_ok : checkTreeNode 11 72 12 [4,1,9,0,7,0,2,6,11,3] [] [] t172875 = true := by
  decide +kernel
def t172874 : CertTree := (.branch false t199997 [(3,t199998),(8,t199999)])
theorem t172874_ok : checkTreeNode 11 72 12 [4,1,9,0,7,11,2,6,0,3] [] [] t172874 = true := by
  dsimp only [t172874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199997_ok,t199998_ok,t199999_ok]
  decide +kernel
def t172873 : CertTree := (.branch false t199994 [(5,t199995),(8,t199996)])
theorem t172873_ok : checkTreeNode 11 72 12 [4,1,9,11,7,0,2,6,0,3] [] [] t172873 = true := by
  dsimp only [t172873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199994_ok,t199995_ok,t199996_ok]
  decide +kernel
def t172872 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t172872_ok : checkTreeNode 11 72 12 [4,1,9,0,7,0,2,6,0,3] [11] [] t172872 = true := by
  decide +kernel
def t172871 : CertTree := (.conflictDup 4 6 6 9)
theorem t172871_ok : checkTreeNode 11 72 12 [4,1,0,7,9,10,2,6,11,3] [] [] t172871 = true := by
  decide +kernel
def t172870 : CertTree := (.conflictDup 2 4 5 8)
theorem t172870_ok : checkTreeNode 11 72 12 [4,1,11,7,9,10,2,6,0,3] [] [] t172870 = true := by
  decide +kernel
def t172869 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172869_ok : checkTreeNode 11 72 12 [4,1,0,7,9,10,2,6,0,3] [11] [] t172869 = true := by
  decide +kernel
def t172868 : CertTree := (.conflictDup 0 3 8 10)
theorem t172868_ok : checkTreeNode 11 72 12 [4,1,9,7,0,0,2,6,11,3] [] [] t172868 = true := by
  decide +kernel
def t172867 : CertTree := (.branch false t199991 [(4,t199992),(8,t199993)])
theorem t172867_ok : checkTreeNode 11 72 12 [4,1,9,7,0,11,2,6,0,3] [] [] t172867 = true := by
  dsimp only [t172867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199991_ok,t199992_ok,t199993_ok]
  decide +kernel
def t172866 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t172866_ok : checkTreeNode 11 72 12 [4,1,9,7,11,0,2,6,0,3] [] [] t172866 = true := by
  decide +kernel
def t172865 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t172865_ok : checkTreeNode 11 72 12 [4,1,9,7,0,0,2,6,0,3] [11] [] t172865 = true := by
  decide +kernel
def t172864 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t172864_ok : checkTreeNode 11 72 12 [4,1,0,0,9,6,2,11,7,3] [] [] t172864 = true := by
  decide +kernel
def t172863 : CertTree := (.branch false t199988 [(2,t199989),(7,t199990)])
theorem t172863_ok : checkTreeNode 11 72 12 [4,1,0,11,9,6,2,0,7,3] [] [] t172863 = true := by
  dsimp only [t172863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199988_ok,t199989_ok,t199990_ok]
  decide +kernel
def t172862 : CertTree := (.advance 1 3 t199987)
theorem t172862_ok : checkTreeNode 11 72 12 [4,1,11,0,9,6,2,0,7,3] [] [] t172862 = true := by
  dsimp only [t172862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199987_ok]
  decide +kernel
def t172861 : CertTree := (.dual 8 [(1,p 0x15290710830d2c418820c2),(1,p 0x21081218c6)] [])
theorem t172861_ok : checkTreeNode 11 72 12 [4,1,0,0,9,6,2,0,7,3] [11] [] t172861 = true := by
  decide +kernel
def t172860 : CertTree := (.branch false t199984 [(2,t199985),(4,t199986)])
theorem t172860_ok : checkTreeNode 11 72 12 [4,1,0,9,0,6,2,11,7,3] [] [] t172860 = true := by
  dsimp only [t172860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199984_ok,t199985_ok,t199986_ok]
  decide +kernel
def t172859 : CertTree := (.branch false t199981 [(2,t199982),(7,t199983)])
theorem t172859_ok : checkTreeNode 11 72 12 [4,1,0,9,11,6,2,0,7,3] [] [] t172859 = true := by
  dsimp only [t172859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199981_ok,t199982_ok,t199983_ok]
  decide +kernel
def t172858 : CertTree := (.advance 1 3 t199980)
theorem t172858_ok : checkTreeNode 11 72 12 [4,1,11,9,0,6,2,0,7,3] [] [] t172858 = true := by
  dsimp only [t172858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199980_ok]
  decide +kernel
def t172857 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t172857_ok : checkTreeNode 11 72 12 [4,1,0,9,0,6,2,0,7,3] [11] [] t172857 = true := by
  decide +kernel
def t172856 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t172856_ok : checkTreeNode 11 72 12 [4,1,0,10,0,6,2,7,11,3] [] [] t172856 = true := by
  decide +kernel
def t172855 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c24418820c2)] [])
theorem t172855_ok : checkTreeNode 11 72 12 [4,1,0,10,11,6,2,7,0,3] [] [] t172855 = true := by
  decide +kernel
def t172854 : CertTree := (.advance 1 3 t199979)
theorem t172854_ok : checkTreeNode 11 72 12 [4,1,11,10,0,6,2,7,0,3] [] [] t172854 = true := by
  dsimp only [t172854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199979_ok]
  decide +kernel
def t172853 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t172853_ok : checkTreeNode 11 72 12 [4,1,0,10,0,6,2,7,0,3] [11] [] t172853 = true := by
  decide +kernel
def t172852 : CertTree := (.conflictDup 3 6 7 10)
theorem t172852_ok : checkTreeNode 11 72 12 [4,1,0,10,7,6,2,11,9,3] [] [] t172852 = true := by
  decide +kernel
def t172851 : CertTree := (.conflictDup 1 3 8 10)
theorem t172851_ok : checkTreeNode 11 72 12 [4,1,11,10,7,6,2,0,9,3] [] [] t172851 = true := by
  decide +kernel
def t172850 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172850_ok : checkTreeNode 11 72 12 [4,1,0,10,7,6,2,0,9,3] [11] [] t172850 = true := by
  decide +kernel
def t172849 : CertTree := (.conflictDup 3 7 7 10)
theorem t172849_ok : checkTreeNode 11 72 12 [4,1,0,9,7,6,2,10,11,3] [] [] t172849 = true := by
  decide +kernel
def t172848 : CertTree := (.conflictDup 1 3 6 8)
theorem t172848_ok : checkTreeNode 11 72 12 [4,1,11,9,7,6,2,10,0,3] [] [] t172848 = true := by
  decide +kernel
def t172847 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172847_ok : checkTreeNode 11 72 12 [4,1,0,9,7,6,2,10,0,3] [11] [] t172847 = true := by
  decide +kernel
def t172846 : CertTree := (.conflictDup 3 6 7 10)
theorem t172846_ok : checkTreeNode 11 72 12 [4,1,0,7,10,6,2,11,9,3] [] [] t172846 = true := by
  decide +kernel
def t172845 : CertTree := (.conflictDup 1 3 8 10)
theorem t172845_ok : checkTreeNode 11 72 12 [4,1,11,7,10,6,2,0,9,3] [] [] t172845 = true := by
  decide +kernel
def t172844 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172844_ok : checkTreeNode 11 72 12 [4,1,0,7,10,6,2,0,9,3] [11] [] t172844 = true := by
  decide +kernel
def t172843 : CertTree := (.advance 8 10 t199978)
theorem t172843_ok : checkTreeNode 11 72 12 [4,1,10,7,0,6,2,0,9,3] [] [] t172843 = true := by
  dsimp only [t172843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199978_ok]
  decide +kernel
def t172842 : CertTree := (.conflictDup 6 8 8 10)
theorem t172842_ok : checkTreeNode 11 72 12 [4,1,0,7,9,6,2,11,10,3] [] [] t172842 = true := by
  decide +kernel
def t172841 : CertTree := (.conflictDup 0 3 3 5)
theorem t172841_ok : checkTreeNode 11 72 12 [4,1,11,7,9,6,2,0,10,3] [] [] t172841 = true := by
  decide +kernel
def t172840 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172840_ok : checkTreeNode 11 72 12 [4,1,0,7,9,6,2,0,10,3] [11] [] t172840 = true := by
  decide +kernel
def t172839 : CertTree := (.conflictDup 3 7 7 10)
theorem t172839_ok : checkTreeNode 11 72 12 [4,1,0,7,9,6,2,10,11,3] [] [] t172839 = true := by
  decide +kernel
def t172838 : CertTree := (.conflictDup 1 3 6 8)
theorem t172838_ok : checkTreeNode 11 72 12 [4,1,11,7,9,6,2,10,0,3] [] [] t172838 = true := by
  decide +kernel
def t172837 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172837_ok : checkTreeNode 11 72 12 [4,1,0,7,9,6,2,10,0,3] [11] [] t172837 = true := by
  decide +kernel
def t172836 : CertTree := (.conflictDup 0 3 8 10)
theorem t172836_ok : checkTreeNode 11 72 12 [4,1,9,7,0,6,2,0,11,3] [] [] t172836 = true := by
  decide +kernel
def t172835 : CertTree := (.dual 10001 [(1667,p 0x29291e2948),(3333,p 0xa4a4294a)] [])
theorem t172835_ok : checkTreeNode 11 72 12 [4,1,9,7,0,6,2,11,0,3] [] [] t172835 = true := by
  decide +kernel
def t172834 : CertTree := (.conflictDup 1 4 4 6)
theorem t172834_ok : checkTreeNode 11 72 12 [4,1,9,7,11,6,2,0,0,3] [] [] t172834 = true := by
  decide +kernel
def t172833 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t172833_ok : checkTreeNode 11 72 12 [4,1,9,7,0,6,2,0,0,3] [11] [] t172833 = true := by
  decide +kernel
def t137881 : CertTree := (.branch false t172907 [(2,t172908),(3,t172909),(7,t172910)])
theorem t137881_ok : checkTreeNode 11 72 11 [4,1,0,0,7,8,2,0,6,3] [] [] t137881 = true := by
  dsimp only [t137881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172907_ok,t172908_ok,t172909_ok,t172910_ok]
  decide +kernel
def t137880 : CertTree := (.branch false t172904 [(2,t172905),(5,t172906)])
theorem t137880_ok : checkTreeNode 11 72 11 [4,1,0,8,7,0,2,10,6,3] [] [] t137880 = true := by
  dsimp only [t137880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172904_ok,t172905_ok,t172906_ok]
  decide +kernel
def t137879 : CertTree := (.branch false t172901 [(2,t172902),(7,t172903)])
theorem t137879_ok : checkTreeNode 11 72 11 [4,1,0,8,7,10,2,0,6,3] [] [] t137879 = true := by
  dsimp only [t137879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172901_ok,t172902_ok,t172903_ok]
  decide +kernel
def t137878 : CertTree := (.conflictDup 0 3 3 5)
theorem t137878_ok : checkTreeNode 11 72 11 [4,1,10,8,7,0,2,0,6,3] [] [] t137878 = true := by
  decide +kernel
def t137877 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t137877_ok : checkTreeNode 11 72 11 [4,1,0,8,7,0,2,0,6,3] [10] [] t137877 = true := by
  decide +kernel
def t137876 : CertTree := (.branch false t172897 [(2,t172898),(4,t172899),(5,t172900)])
theorem t137876_ok : checkTreeNode 11 72 11 [4,1,0,7,0,0,2,8,6,3] [] [] t137876 = true := by
  dsimp only [t137876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172897_ok,t172898_ok,t172899_ok,t172900_ok]
  decide +kernel
def t137875 : CertTree := (.branch false t172893 [(2,t172894),(4,t172895),(7,t172896)])
theorem t137875_ok : checkTreeNode 11 72 11 [4,1,0,7,0,8,2,0,6,3] [] [] t137875 = true := by
  dsimp only [t137875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172893_ok,t172894_ok,t172895_ok,t172896_ok]
  decide +kernel
def t137874 : CertTree := (.branch false t172890 [(2,t172891),(5,t172892)])
theorem t137874_ok : checkTreeNode 11 72 11 [4,1,0,7,8,0,2,10,6,3] [] [] t137874 = true := by
  dsimp only [t137874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172890_ok,t172891_ok,t172892_ok]
  decide +kernel
def t137873 : CertTree := (.branch false t172887 [(2,t172888),(7,t172889)])
theorem t137873_ok : checkTreeNode 11 72 11 [4,1,0,7,8,10,2,0,6,3] [] [] t137873 = true := by
  dsimp only [t137873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172887_ok,t172888_ok,t172889_ok]
  decide +kernel
def t137872 : CertTree := (.conflictDup 0 3 3 5)
theorem t137872_ok : checkTreeNode 11 72 11 [4,1,10,7,8,0,2,0,6,3] [] [] t137872 = true := by
  decide +kernel
def t137871 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t137871_ok : checkTreeNode 11 72 11 [4,1,0,7,8,0,2,0,6,3] [10] [] t137871 = true := by
  decide +kernel
def t137870 : CertTree := (.conflictDup 0 3 6 8)
theorem t137870_ok : checkTreeNode 11 72 11 [4,1,7,0,0,0,2,10,6,3] [] [] t137870 = true := by
  decide +kernel
def t137869 : CertTree := (.conflictDup 0 3 5 7)
theorem t137869_ok : checkTreeNode 11 72 11 [4,1,7,0,0,10,2,0,6,3] [] [] t137869 = true := by
  decide +kernel
def t137868 : CertTree := (.branch false t172883 [(3,t172884),(5,t172885),(7,t172886)])
theorem t137868_ok : checkTreeNode 11 72 11 [4,1,7,0,10,0,2,0,6,3] [] [] t137868 = true := by
  dsimp only [t137868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172883_ok,t172884_ok,t172885_ok,t172886_ok]
  decide +kernel
def t137867 : CertTree := (.branch false t172879 [(4,t172880),(5,t172881),(7,t172882)])
theorem t137867_ok : checkTreeNode 11 72 11 [4,1,7,10,0,0,2,0,6,3] [] [] t137867 = true := by
  dsimp only [t137867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172879_ok,t172880_ok,t172881_ok,t172882_ok]
  decide +kernel
def t137866 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t137866_ok : checkTreeNode 11 72 11 [4,1,7,0,0,0,2,0,6,3] [10] [] t137866 = true := by
  decide +kernel
def t137865 : CertTree := (.conflictDup 5 7 8 10)
theorem t137865_ok : checkTreeNode 11 72 11 [4,1,0,0,7,10,2,6,9,3] [] [] t137865 = true := by
  decide +kernel
def t137864 : CertTree := (.conflictDup 3 5 6 9)
theorem t137864_ok : checkTreeNode 11 72 11 [4,1,0,10,7,0,2,6,9,3] [] [] t137864 = true := by
  decide +kernel
def t137863 : CertTree := (.conflictDup 0 3 7 9)
theorem t137863_ok : checkTreeNode 11 72 11 [4,1,10,0,7,0,2,6,9,3] [] [] t137863 = true := by
  decide +kernel
def t137862 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t137862_ok : checkTreeNode 11 72 11 [4,1,0,0,7,0,2,6,9,3] [10] [] t137862 = true := by
  decide +kernel
def t137861 : CertTree := (.conflictDup 4 6 7 9)
theorem t137861_ok : checkTreeNode 11 72 11 [4,1,0,0,7,9,2,6,10,3] [] [] t137861 = true := by
  decide +kernel
def t137860 : CertTree := (.conflictDup 3 5 5 8)
theorem t137860_ok : checkTreeNode 11 72 11 [4,1,0,10,7,9,2,6,0,3] [] [] t137860 = true := by
  decide +kernel
def t137859 : CertTree := (.conflictDup 1 3 5 7)
theorem t137859_ok : checkTreeNode 11 72 11 [4,1,10,0,7,9,2,6,0,3] [] [] t137859 = true := by
  decide +kernel
def t137858 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t137858_ok : checkTreeNode 11 72 11 [4,1,0,0,7,9,2,6,0,3] [10] [] t137858 = true := by
  decide +kernel
def t137857 : CertTree := (.conflictDup 3 5 7 9)
theorem t137857_ok : checkTreeNode 11 72 11 [4,1,0,9,7,0,2,6,10,3] [] [] t137857 = true := by
  decide +kernel
def t137856 : CertTree := (.branch false t172876 [(2,t172877),(8,t172878)])
theorem t137856_ok : checkTreeNode 11 72 11 [4,1,0,9,7,10,2,6,0,3] [] [] t137856 = true := by
  dsimp only [t137856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172876_ok,t172877_ok,t172878_ok]
  decide +kernel
def t137855 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t137855_ok : checkTreeNode 11 72 11 [4,1,10,9,7,0,2,6,0,3] [] [] t137855 = true := by
  decide +kernel
def t137854 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137854_ok : checkTreeNode 11 72 11 [4,1,0,9,7,0,2,6,0,3] [10] [] t137854 = true := by
  decide +kernel
def t137853 : CertTree := (.branch false t172872 [(3,t172873),(5,t172874),(8,t172875)])
theorem t137853_ok : checkTreeNode 11 72 11 [4,1,9,0,7,0,2,6,0,3] [] [] t137853 = true := by
  dsimp only [t137853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172872_ok,t172873_ok,t172874_ok,t172875_ok]
  decide +kernel
def t137852 : CertTree := (.conflictDup 5 7 8 10)
theorem t137852_ok : checkTreeNode 11 72 11 [4,1,0,7,0,10,2,6,9,3] [] [] t137852 = true := by
  decide +kernel
def t137851 : CertTree := (.conflictDup 3 5 6 9)
theorem t137851_ok : checkTreeNode 11 72 11 [4,1,0,7,10,0,2,6,9,3] [] [] t137851 = true := by
  decide +kernel
def t137850 : CertTree := (.conflictDup 1 4 7 10)
theorem t137850_ok : checkTreeNode 11 72 11 [4,1,10,7,0,0,2,6,9,3] [] [] t137850 = true := by
  decide +kernel
def t137849 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137849_ok : checkTreeNode 11 72 11 [4,1,0,7,0,0,2,6,9,3] [10] [] t137849 = true := by
  decide +kernel
def t137848 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137848_ok : checkTreeNode 11 72 11 [4,1,0,7,0,9,2,6,10,3] [] [] t137848 = true := by
  decide +kernel
def t137847 : CertTree := (.conflictDup 3 5 5 8)
theorem t137847_ok : checkTreeNode 11 72 11 [4,1,0,7,10,9,2,6,0,3] [] [] t137847 = true := by
  decide +kernel
def t137846 : CertTree := (.conflictDup 2 4 5 8)
theorem t137846_ok : checkTreeNode 11 72 11 [4,1,10,7,0,9,2,6,0,3] [] [] t137846 = true := by
  decide +kernel
def t137845 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137845_ok : checkTreeNode 11 72 11 [4,1,0,7,0,9,2,6,0,3] [10] [] t137845 = true := by
  decide +kernel
def t137844 : CertTree := (.conflictDup 3 5 7 9)
theorem t137844_ok : checkTreeNode 11 72 11 [4,1,0,7,9,0,2,6,10,3] [] [] t137844 = true := by
  decide +kernel
def t137843 : CertTree := (.branch false t172869 [(2,t172870),(8,t172871)])
theorem t137843_ok : checkTreeNode 11 72 11 [4,1,0,7,9,10,2,6,0,3] [] [] t137843 = true := by
  dsimp only [t137843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172869_ok,t172870_ok,t172871_ok]
  decide +kernel
def t137842 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t137842_ok : checkTreeNode 11 72 11 [4,1,10,7,9,0,2,6,0,3] [] [] t137842 = true := by
  decide +kernel
def t137841 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137841_ok : checkTreeNode 11 72 11 [4,1,0,7,9,0,2,6,0,3] [10] [] t137841 = true := by
  decide +kernel
def t137840 : CertTree := (.branch false t172865 [(4,t172866),(5,t172867),(8,t172868)])
theorem t137840_ok : checkTreeNode 11 72 11 [4,1,9,7,0,0,2,6,0,3] [] [] t137840 = true := by
  dsimp only [t137840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172865_ok,t172866_ok,t172867_ok,t172868_ok]
  decide +kernel
def t137839 : CertTree := (.branch false t172861 [(2,t172862),(3,t172863),(7,t172864)])
theorem t137839_ok : checkTreeNode 11 72 11 [4,1,0,0,9,6,2,0,7,3] [] [] t137839 = true := by
  dsimp only [t137839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172861_ok,t172862_ok,t172863_ok,t172864_ok]
  decide +kernel
def t137838 : CertTree := (.branch false t172857 [(2,t172858),(4,t172859),(7,t172860)])
theorem t137838_ok : checkTreeNode 11 72 11 [4,1,0,9,0,6,2,0,7,3] [] [] t137838 = true := by
  dsimp only [t137838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172857_ok,t172858_ok,t172859_ok,t172860_ok]
  decide +kernel
def t137837 : CertTree := (.dual 9 [(1,p 0x3cb24418820c2),(1,p 0x34b1c318818c2),(2,p 0x162108)] [])
theorem t137837_ok : checkTreeNode 11 72 11 [4,1,0,0,0,6,2,7,10,3] [] [] t137837 = true := by
  decide +kernel
def t137836 : CertTree := (.dual 9999 [(1304,p 0x2a5250292712930f24418820c2),(435,p 0x1494891c318818c2),(435,p 0x48e18c4)] [])
theorem t137836_ok : checkTreeNode 11 72 11 [4,1,0,0,10,6,2,7,0,3] [] [] t137836 = true := by
  decide +kernel
def t137835 : CertTree := (.branch false t172853 [(2,t172854),(4,t172855),(8,t172856)])
theorem t137835_ok : checkTreeNode 11 72 11 [4,1,0,10,0,6,2,7,0,3] [] [] t137835 = true := by
  dsimp only [t137835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172853_ok,t172854_ok,t172855_ok,t172856_ok]
  decide +kernel
def t137834 : CertTree := (.conflictDup 0 3 5 8)
theorem t137834_ok : checkTreeNode 11 72 11 [4,1,10,0,0,6,2,7,0,3] [] [] t137834 = true := by
  decide +kernel
def t137833 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t137833_ok : checkTreeNode 11 72 11 [4,1,0,0,0,6,2,7,0,3] [10] [] t137833 = true := by
  decide +kernel
def t137832 : CertTree := (.conflictDup 6 8 8 10)
theorem t137832_ok : checkTreeNode 11 72 11 [4,1,0,0,7,6,2,10,9,3] [] [] t137832 = true := by
  decide +kernel
def t137831 : CertTree := (.branch false t172850 [(2,t172851),(7,t172852)])
theorem t137831_ok : checkTreeNode 11 72 11 [4,1,0,10,7,6,2,0,9,3] [] [] t137831 = true := by
  dsimp only [t137831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172850_ok,t172851_ok,t172852_ok]
  decide +kernel
def t137830 : CertTree := (.conflictDup 0 3 4 7)
theorem t137830_ok : checkTreeNode 11 72 11 [4,1,10,0,7,6,2,0,9,3] [] [] t137830 = true := by
  decide +kernel
def t137829 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137829_ok : checkTreeNode 11 72 11 [4,1,0,0,7,6,2,0,9,3] [10] [] t137829 = true := by
  decide +kernel
def t137828 : CertTree := (.conflictDup 4 6 8 10)
theorem t137828_ok : checkTreeNode 11 72 11 [4,1,0,0,7,6,2,9,10,3] [] [] t137828 = true := by
  decide +kernel
def t137827 : CertTree := (.conflictDup 3 5 5 8)
theorem t137827_ok : checkTreeNode 11 72 11 [4,1,0,10,7,6,2,9,0,3] [] [] t137827 = true := by
  decide +kernel
def t137826 : CertTree := (.conflictDup 1 3 6 8)
theorem t137826_ok : checkTreeNode 11 72 11 [4,1,10,0,7,6,2,9,0,3] [] [] t137826 = true := by
  decide +kernel
def t137825 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t137825_ok : checkTreeNode 11 72 11 [4,1,0,0,7,6,2,9,0,3] [10] [] t137825 = true := by
  decide +kernel
def t137824 : CertTree := (.conflictDup 4 6 8 10)
theorem t137824_ok : checkTreeNode 11 72 11 [4,1,0,9,7,6,2,0,10,3] [] [] t137824 = true := by
  decide +kernel
def t137823 : CertTree := (.branch false t172847 [(2,t172848),(8,t172849)])
theorem t137823_ok : checkTreeNode 11 72 11 [4,1,0,9,7,6,2,10,0,3] [] [] t137823 = true := by
  dsimp only [t137823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172847_ok,t172848_ok,t172849_ok]
  decide +kernel
def t137822 : CertTree := (.conflictDup 0 3 4 7)
theorem t137822_ok : checkTreeNode 11 72 11 [4,1,10,9,7,6,2,0,0,3] [] [] t137822 = true := by
  decide +kernel
def t137821 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137821_ok : checkTreeNode 11 72 11 [4,1,0,9,7,6,2,0,0,3] [10] [] t137821 = true := by
  decide +kernel
def t137820 : CertTree := (.conflictDup 6 8 8 10)
theorem t137820_ok : checkTreeNode 11 72 11 [4,1,0,7,0,6,2,10,9,3] [] [] t137820 = true := by
  decide +kernel
def t137819 : CertTree := (.branch false t172844 [(2,t172845),(7,t172846)])
theorem t137819_ok : checkTreeNode 11 72 11 [4,1,0,7,10,6,2,0,9,3] [] [] t137819 = true := by
  dsimp only [t137819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172844_ok,t172845_ok,t172846_ok]
  decide +kernel
def t137818 : CertTree := (.advance 1 3 t172843)
theorem t137818_ok : checkTreeNode 11 72 11 [4,1,10,7,0,6,2,0,9,3] [] [] t137818 = true := by
  dsimp only [t137818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172843_ok]
  decide +kernel
def t137817 : CertTree := (.dual 9999 [(1333,p 0x2a520e21061e314824418820c2),(667,p 0x8420294a1c318818c2)] [])
theorem t137817_ok : checkTreeNode 11 72 11 [4,1,0,7,0,6,2,0,9,3] [10] [] t137817 = true := by
  decide +kernel
def t137816 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t137816_ok : checkTreeNode 11 72 11 [4,1,0,7,0,6,2,9,10,3] [] [] t137816 = true := by
  decide +kernel
def t137815 : CertTree := (.conflictDup 3 5 5 8)
theorem t137815_ok : checkTreeNode 11 72 11 [4,1,0,7,10,6,2,9,0,3] [] [] t137815 = true := by
  decide +kernel
def t137814 : CertTree := (.conflictDup 1 3 6 8)
theorem t137814_ok : checkTreeNode 11 72 11 [4,1,10,7,0,6,2,9,0,3] [] [] t137814 = true := by
  decide +kernel
def t137813 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137813_ok : checkTreeNode 11 72 11 [4,1,0,7,0,6,2,9,0,3] [10] [] t137813 = true := by
  decide +kernel
def t137812 : CertTree := (.branch false t172840 [(2,t172841),(7,t172842)])
theorem t137812_ok : checkTreeNode 11 72 11 [4,1,0,7,9,6,2,0,10,3] [] [] t137812 = true := by
  dsimp only [t137812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172840_ok,t172841_ok,t172842_ok]
  decide +kernel
def t137811 : CertTree := (.branch false t172837 [(2,t172838),(8,t172839)])
theorem t137811_ok : checkTreeNode 11 72 11 [4,1,0,7,9,6,2,10,0,3] [] [] t137811 = true := by
  dsimp only [t137811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172837_ok,t172838_ok,t172839_ok]
  decide +kernel
def t137810 : CertTree := (.conflictDup 2 4 4 7)
theorem t137810_ok : checkTreeNode 11 72 11 [4,1,10,7,9,6,2,0,0,3] [] [] t137810 = true := by
  decide +kernel
def t137809 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137809_ok : checkTreeNode 11 72 11 [4,1,0,7,9,6,2,0,0,3] [10] [] t137809 = true := by
  decide +kernel
def t137808 : CertTree := (.branch false t172833 [(4,t172834),(7,t172835),(8,t172836)])
theorem t137808_ok : checkTreeNode 11 72 11 [4,1,9,7,0,6,2,0,0,3] [] [] t137808 = true := by
  dsimp only [t137808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172833_ok,t172834_ok,t172835_ok,t172836_ok]
  decide +kernel
def t99015 : CertTree := (.advance 5 7 t137881)
theorem t99015_ok : checkTreeNode 11 72 10 [4,1,0,0,7,8,2,0,6,3] [] [] t99015 = true := by
  dsimp only [t99015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137881_ok]
  decide +kernel
def t99014 : CertTree := (.branch false t137877 [(2,t137878),(5,t137879),(7,t137880)])
theorem t99014_ok : checkTreeNode 11 72 10 [4,1,0,8,7,0,2,0,6,3] [] [] t99014 = true := by
  dsimp only [t99014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137877_ok,t137878_ok,t137879_ok,t137880_ok]
  decide +kernel
def t99013 : CertTree := (.advance 6 8 t137876)
theorem t99013_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,2,8,6,3] [] [] t99013 = true := by
  dsimp only [t99013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137876_ok]
  decide +kernel
def t99012 : CertTree := (.advance 5 7 t137875)
theorem t99012_ok : checkTreeNode 11 72 10 [4,1,0,7,0,8,2,0,6,3] [] [] t99012 = true := by
  dsimp only [t99012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137875_ok]
  decide +kernel
def t99011 : CertTree := (.branch false t137871 [(2,t137872),(5,t137873),(7,t137874)])
theorem t99011_ok : checkTreeNode 11 72 10 [4,1,0,7,8,0,2,0,6,3] [] [] t99011 = true := by
  dsimp only [t99011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137871_ok,t137872_ok,t137873_ok,t137874_ok]
  decide +kernel
def t99010 : CertTree := (.branch false t137866 [(3,t137867),(4,t137868),(5,t137869),(7,t137870)])
theorem t99010_ok : checkTreeNode 11 72 10 [4,1,7,0,0,0,2,0,6,3] [] [] t99010 = true := by
  dsimp only [t99010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137866_ok,t137867_ok,t137868_ok,t137869_ok,t137870_ok]
  decide +kernel
def t99009 : CertTree := (.branch false t137862 [(2,t137863),(3,t137864),(5,t137865)])
theorem t99009_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,2,6,9,3] [] [] t99009 = true := by
  dsimp only [t99009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137862_ok,t137863_ok,t137864_ok,t137865_ok]
  decide +kernel
def t99008 : CertTree := (.branch false t137858 [(2,t137859),(3,t137860),(8,t137861)])
theorem t99008_ok : checkTreeNode 11 72 10 [4,1,0,0,7,9,2,6,0,3] [] [] t99008 = true := by
  dsimp only [t99008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137858_ok,t137859_ok,t137860_ok,t137861_ok]
  decide +kernel
def t99007 : CertTree := (.branch false t137854 [(2,t137855),(5,t137856),(8,t137857)])
theorem t99007_ok : checkTreeNode 11 72 10 [4,1,0,9,7,0,2,6,0,3] [] [] t99007 = true := by
  dsimp only [t99007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137854_ok,t137855_ok,t137856_ok,t137857_ok]
  decide +kernel
def t99006 : CertTree := (.advance 1 3 t137853)
theorem t99006_ok : checkTreeNode 11 72 10 [4,1,9,0,7,0,2,6,0,3] [] [] t99006 = true := by
  dsimp only [t99006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137853_ok]
  decide +kernel
def t99005 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t99005_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,2,6,0,3] [9] [] t99005 = true := by
  decide +kernel
def t99004 : CertTree := (.branch false t137849 [(2,t137850),(4,t137851),(5,t137852)])
theorem t99004_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,2,6,9,3] [] [] t99004 = true := by
  dsimp only [t99004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137849_ok,t137850_ok,t137851_ok,t137852_ok]
  decide +kernel
def t99003 : CertTree := (.branch false t137845 [(2,t137846),(4,t137847),(8,t137848)])
theorem t99003_ok : checkTreeNode 11 72 10 [4,1,0,7,0,9,2,6,0,3] [] [] t99003 = true := by
  dsimp only [t99003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137845_ok,t137846_ok,t137847_ok,t137848_ok]
  decide +kernel
def t99002 : CertTree := (.branch false t137841 [(2,t137842),(5,t137843),(8,t137844)])
theorem t99002_ok : checkTreeNode 11 72 10 [4,1,0,7,9,0,2,6,0,3] [] [] t99002 = true := by
  dsimp only [t99002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137841_ok,t137842_ok,t137843_ok,t137844_ok]
  decide +kernel
def t99001 : CertTree := (.advance 1 3 t137840)
theorem t99001_ok : checkTreeNode 11 72 10 [4,1,9,7,0,0,2,6,0,3] [] [] t99001 = true := by
  dsimp only [t99001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137840_ok]
  decide +kernel
def t99000 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t99000_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,2,6,0,3] [9] [] t99000 = true := by
  decide +kernel
def t98999 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t98999_ok : checkTreeNode 11 72 10 [4,1,0,0,0,6,2,9,7,3] [] [] t98999 = true := by
  decide +kernel
def t98998 : CertTree := (.advance 8 10 t137839)
theorem t98998_ok : checkTreeNode 11 72 10 [4,1,0,0,9,6,2,0,7,3] [] [] t98998 = true := by
  dsimp only [t98998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137839_ok]
  decide +kernel
def t98997 : CertTree := (.advance 8 10 t137838)
theorem t98997_ok : checkTreeNode 11 72 10 [4,1,0,9,0,6,2,0,7,3] [] [] t98997 = true := by
  dsimp only [t98997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137838_ok]
  decide +kernel
def t98996 : CertTree := (.conflictDup 1 3 8 10)
theorem t98996_ok : checkTreeNode 11 72 10 [4,1,9,0,0,6,2,0,7,3] [] [] t98996 = true := by
  decide +kernel
def t98995 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98995_ok : checkTreeNode 11 72 10 [4,1,0,0,0,6,2,0,7,3] [9] [] t98995 = true := by
  decide +kernel
def t98994 : CertTree := (.branch false t137833 [(2,t137834),(3,t137835),(4,t137836),(8,t137837)])
theorem t98994_ok : checkTreeNode 11 72 10 [4,1,0,0,0,6,2,7,0,3] [] [] t98994 = true := by
  dsimp only [t98994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137833_ok,t137834_ok,t137835_ok,t137836_ok,t137837_ok]
  decide +kernel
def t98993 : CertTree := (.branch false t137829 [(2,t137830),(3,t137831),(7,t137832)])
theorem t98993_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,2,0,9,3] [] [] t98993 = true := by
  dsimp only [t98993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137829_ok,t137830_ok,t137831_ok,t137832_ok]
  decide +kernel
def t98992 : CertTree := (.branch false t137825 [(2,t137826),(3,t137827),(8,t137828)])
theorem t98992_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,2,9,0,3] [] [] t98992 = true := by
  dsimp only [t98992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137825_ok,t137826_ok,t137827_ok,t137828_ok]
  decide +kernel
def t98991 : CertTree := (.branch false t137821 [(2,t137822),(7,t137823),(8,t137824)])
theorem t98991_ok : checkTreeNode 11 72 10 [4,1,0,9,7,6,2,0,0,3] [] [] t98991 = true := by
  dsimp only [t98991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137821_ok,t137822_ok,t137823_ok,t137824_ok]
  decide +kernel
def t98990 : CertTree := (.dual 8 [(1,p 0x1544841c58841842082102),(3,p 0x1544841c2108)] [])
theorem t98990_ok : checkTreeNode 11 72 10 [4,1,9,0,7,6,2,0,0,3] [] [] t98990 = true := by
  decide +kernel
def t98989 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t98989_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,2,0,0,3] [9] [] t98989 = true := by
  decide +kernel
def t98988 : CertTree := (.branch false t137817 [(2,t137818),(4,t137819),(7,t137820)])
theorem t98988_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,2,0,9,3] [] [] t98988 = true := by
  dsimp only [t98988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137817_ok,t137818_ok,t137819_ok,t137820_ok]
  decide +kernel
def t98987 : CertTree := (.branch false t137813 [(2,t137814),(4,t137815),(8,t137816)])
theorem t98987_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,2,9,0,3] [] [] t98987 = true := by
  dsimp only [t98987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137813_ok,t137814_ok,t137815_ok,t137816_ok]
  decide +kernel
def t98986 : CertTree := (.branch false t137809 [(2,t137810),(7,t137811),(8,t137812)])
theorem t98986_ok : checkTreeNode 11 72 10 [4,1,0,7,9,6,2,0,0,3] [] [] t98986 = true := by
  dsimp only [t98986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137809_ok,t137810_ok,t137811_ok,t137812_ok]
  decide +kernel
def t98985 : CertTree := (.advance 1 3 t137808)
theorem t98985_ok : checkTreeNode 11 72 10 [4,1,9,7,0,6,2,0,0,3] [] [] t98985 = true := by
  dsimp only [t98985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137808_ok]
  decide +kernel
def t98984 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98984_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,2,0,0,3] [9] [] t98984 = true := by
  decide +kernel
def t60929 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t60929_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,2,8,6,3] [] [] t60929 = true := by
  decide +kernel
def t60928 : CertTree := (.advance 8 10 t99015)
theorem t60928_ok : checkTreeNode 11 72 9 [4,1,0,0,7,8,2,0,6,3] [] [] t60928 = true := by
  dsimp only [t60928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99015_ok]
  decide +kernel
def t60927 : CertTree := (.advance 8 10 t99014)
theorem t60927_ok : checkTreeNode 11 72 9 [4,1,0,8,7,0,2,0,6,3] [] [] t60927 = true := by
  dsimp only [t60927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99014_ok]
  decide +kernel
def t60926 : CertTree := (.conflictDup 1 3 8 10)
theorem t60926_ok : checkTreeNode 11 72 9 [4,1,8,0,7,0,2,0,6,3] [] [] t60926 = true := by
  decide +kernel
def t60925 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60925_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,2,0,6,3] [8] [] t60925 = true := by
  decide +kernel
def t60924 : CertTree := (.advance 8 10 t99013)
theorem t60924_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,2,8,6,3] [] [] t60924 = true := by
  dsimp only [t60924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99013_ok]
  decide +kernel
def t60923 : CertTree := (.advance 8 10 t99012)
theorem t60923_ok : checkTreeNode 11 72 9 [4,1,0,7,0,8,2,0,6,3] [] [] t60923 = true := by
  dsimp only [t60923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99012_ok]
  decide +kernel
def t60922 : CertTree := (.advance 8 10 t99011)
theorem t60922_ok : checkTreeNode 11 72 9 [4,1,0,7,8,0,2,0,6,3] [] [] t60922 = true := by
  dsimp only [t60922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99011_ok]
  decide +kernel
def t60921 : CertTree := (.conflictDup 1 3 8 10)
theorem t60921_ok : checkTreeNode 11 72 9 [4,1,8,7,0,0,2,0,6,3] [] [] t60921 = true := by
  decide +kernel
def t60920 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60920_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,2,0,6,3] [8] [] t60920 = true := by
  decide +kernel
def t60919 : CertTree := (.advance 8 10 t99010)
theorem t60919_ok : checkTreeNode 11 72 9 [4,1,7,0,0,0,2,0,6,3] [] [] t60919 = true := by
  dsimp only [t60919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99010_ok]
  decide +kernel
def t60918 : CertTree := (.branch false t99005 [(2,t99006),(3,t99007),(5,t99008),(8,t99009)])
theorem t60918_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,2,6,0,3] [] [] t60918 = true := by
  dsimp only [t60918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99005_ok,t99006_ok,t99007_ok,t99008_ok,t99009_ok]
  decide +kernel
def t60917 : CertTree := (.branch false t99000 [(2,t99001),(4,t99002),(5,t99003),(8,t99004)])
theorem t60917_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,2,6,0,3] [] [] t60917 = true := by
  dsimp only [t60917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99000_ok,t99001_ok,t99002_ok,t99003_ok,t99004_ok]
  decide +kernel
def t60916 : CertTree := (.branch false t98995 [(2,t98996),(3,t98997),(4,t98998),(7,t98999)])
theorem t60916_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,2,0,7,3] [] [] t60916 = true := by
  dsimp only [t60916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98995_ok,t98996_ok,t98997_ok,t98998_ok,t98999_ok]
  decide +kernel
def t60915 : CertTree := (.advance 6 8 t98994)
theorem t60915_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,2,7,0,3] [] [] t60915 = true := by
  dsimp only [t60915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98994_ok]
  decide +kernel
def t60914 : CertTree := (.branch false t98989 [(2,t98990),(3,t98991),(7,t98992),(8,t98993)])
theorem t60914_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,2,0,0,3] [] [] t60914 = true := by
  dsimp only [t60914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98989_ok,t98990_ok,t98991_ok,t98992_ok,t98993_ok]
  decide +kernel
def t60913 : CertTree := (.branch false t98984 [(2,t98985),(4,t98986),(7,t98987),(8,t98988)])
theorem t60913_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,2,0,0,3] [] [] t60913 = true := by
  dsimp only [t60913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98984_ok,t98985_ok,t98986_ok,t98987_ok,t98988_ok]
  decide +kernel
def t31106 : CertTree := (.conflictDup 6 8 8 10)
theorem t31106_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,2,7,6,3] [] [] t31106 = true := by
  decide +kernel
def t31105 : CertTree := (.conflictDup 5 7 8 10)
theorem t31105_ok : checkTreeNode 11 72 8 [4,1,0,0,0,7,2,0,6,3] [] [] t31105 = true := by
  decide +kernel
def t31104 : CertTree := (.branch false t60925 [(2,t60926),(3,t60927),(5,t60928),(7,t60929)])
theorem t31104_ok : checkTreeNode 11 72 8 [4,1,0,0,7,0,2,0,6,3] [] [] t31104 = true := by
  dsimp only [t31104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60925_ok,t60926_ok,t60927_ok,t60928_ok,t60929_ok]
  decide +kernel
def t31103 : CertTree := (.branch false t60920 [(2,t60921),(4,t60922),(5,t60923),(7,t60924)])
theorem t31103_ok : checkTreeNode 11 72 8 [4,1,0,7,0,0,2,0,6,3] [] [] t31103 = true := by
  dsimp only [t31103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60920_ok,t60921_ok,t60922_ok,t60923_ok,t60924_ok]
  decide +kernel
def t31102 : CertTree := (.advance 1 3 t60919)
theorem t31102_ok : checkTreeNode 11 72 8 [4,1,7,0,0,0,2,0,6,3] [] [] t31102 = true := by
  dsimp only [t31102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60919_ok]
  decide +kernel
def t31101 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t31101_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,2,0,6,3] [7] [] t31101 = true := by
  decide +kernel
def t31100 : CertTree := (.dual 5 [(1,p 0x113cb24418818c2),(1,p 0x162108)] [])
theorem t31100_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,2,6,7,3] [] [] t31100 = true := by
  decide +kernel
def t31099 : CertTree := (.dual 20 [(2,p 0xa94940a49c4a4c44f24418820c2),(1,p 0x54a4a0524e44b24418820c2),(1,p 0x1648e18c4)] [])
theorem t31099_ok : checkTreeNode 11 72 8 [4,1,0,0,0,7,2,6,0,3] [] [] t31099 = true := by
  decide +kernel
def t31098 : CertTree := (.advance 6 8 t60918)
theorem t31098_ok : checkTreeNode 11 72 8 [4,1,0,0,7,0,2,6,0,3] [] [] t31098 = true := by
  dsimp only [t31098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60918_ok]
  decide +kernel
def t31097 : CertTree := (.advance 6 8 t60917)
theorem t31097_ok : checkTreeNode 11 72 8 [4,1,0,7,0,0,2,6,0,3] [] [] t31097 = true := by
  dsimp only [t31097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60917_ok]
  decide +kernel
def t31096 : CertTree := (.conflictDup 1 3 6 8)
theorem t31096_ok : checkTreeNode 11 72 8 [4,1,7,0,0,0,2,6,0,3] [] [] t31096 = true := by
  decide +kernel
def t31095 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t31095_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,2,6,0,3] [7] [] t31095 = true := by
  decide +kernel
def t31094 : CertTree := (.advance 5 7 t60916)
theorem t31094_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,2,0,7,3] [] [] t31094 = true := by
  dsimp only [t31094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60916_ok]
  decide +kernel
def t31093 : CertTree := (.advance 5 7 t60915)
theorem t31093_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,2,7,0,3] [] [] t31093 = true := by
  dsimp only [t31093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60915_ok]
  decide +kernel
def t31092 : CertTree := (.advance 5 7 t60914)
theorem t31092_ok : checkTreeNode 11 72 8 [4,1,0,0,7,6,2,0,0,3] [] [] t31092 = true := by
  dsimp only [t31092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60914_ok]
  decide +kernel
def t31091 : CertTree := (.advance 5 7 t60913)
theorem t31091_ok : checkTreeNode 11 72 8 [4,1,0,7,0,6,2,0,0,3] [] [] t31091 = true := by
  dsimp only [t31091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60913_ok]
  decide +kernel
def t31090 : CertTree := (.conflictDup 1 3 5 7)
theorem t31090_ok : checkTreeNode 11 72 8 [4,1,7,0,0,6,2,0,0,3] [] [] t31090 = true := by
  decide +kernel
def t31089 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t31089_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,2,0,0,3] [7] [] t31089 = true := by
  decide +kernel
def t13066 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t13066_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,2,0,5] [6] [] t13066 = true := by
  decide +kernel
def t13002 : CertTree := (.branch false t31101 [(2,t31102),(3,t31103),(4,t31104),(5,t31105),(7,t31106)])
theorem t13002_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,2,0,6,3] [] [] t13002 = true := by
  dsimp only [t13002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31101_ok,t31102_ok,t31103_ok,t31104_ok,t31105_ok,t31106_ok]
  decide +kernel
def t13001 : CertTree := (.branch false t31095 [(2,t31096),(3,t31097),(4,t31098),(5,t31099),(8,t31100)])
theorem t13001_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,2,6,0,3] [] [] t13001 = true := by
  dsimp only [t13001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31095_ok,t31096_ok,t31097_ok,t31098_ok,t31099_ok,t31100_ok]
  decide +kernel
def t13000 : CertTree := (.branch false t31089 [(2,t31090),(3,t31091),(4,t31092),(7,t31093),(8,t31094)])
theorem t13000_ok : checkTreeNode 11 72 7 [4,1,0,0,0,6,2,0,0,3] [] [] t13000 = true := by
  dsimp only [t13000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31089_ok,t31090_ok,t31091_ok,t31092_ok,t31093_ok,t31094_ok]
  decide +kernel
end Pure11L72
