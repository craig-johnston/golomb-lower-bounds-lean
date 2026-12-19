import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218217 : CertTree := (.conflictDup 5 7 7 10)
theorem t218217_ok : checkTreeNode 11 72 14 [2,3,0,1,9,13,6,8,4,7] [] [] t218217 = true := by
  decide +kernel
def t218216 : CertTree := (.conflictDup 0 4 7 10)
theorem t218216_ok : checkTreeNode 11 72 14 [2,3,13,1,9,0,6,8,4,7] [] [] t218216 = true := by
  decide +kernel
def t218215 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218215_ok : checkTreeNode 11 72 14 [2,3,0,1,9,0,6,8,4,7] [13] [] t218215 = true := by
  decide +kernel
def t218214 : CertTree := (.conflictDup 5 7 7 10)
theorem t218214_ok : checkTreeNode 11 72 14 [2,3,0,1,9,6,13,8,4,7] [] [] t218214 = true := by
  decide +kernel
def t218213 : CertTree := (.conflictDup 0 4 7 10)
theorem t218213_ok : checkTreeNode 11 72 14 [2,3,13,1,9,6,0,8,4,7] [] [] t218213 = true := by
  decide +kernel
def t218212 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218212_ok : checkTreeNode 11 72 14 [2,3,0,1,9,6,0,8,4,7] [13] [] t218212 = true := by
  decide +kernel
def t218211 : CertTree := (.conflictDup 5 7 7 10)
theorem t218211_ok : checkTreeNode 11 72 14 [2,3,0,1,9,6,13,7,4,8] [] [] t218211 = true := by
  decide +kernel
def t218210 : CertTree := (.conflictDup 0 4 7 10)
theorem t218210_ok : checkTreeNode 11 72 14 [2,3,13,1,9,6,0,7,4,8] [] [] t218210 = true := by
  decide +kernel
def t218209 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218209_ok : checkTreeNode 11 72 14 [2,3,0,1,9,6,0,7,4,8] [13] [] t218209 = true := by
  decide +kernel
def t203936 : CertTree := (.branch false t218215 [(2,t218216),(5,t218217)])
theorem t203936_ok : checkTreeNode 11 72 13 [2,3,0,1,9,0,6,8,4,7] [] [] t203936 = true := by
  dsimp only [t203936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218215_ok,t218216_ok,t218217_ok]
  decide +kernel
def t203935 : CertTree := (.conflictDup 4 7 7 10)
theorem t203935_ok : checkTreeNode 11 72 13 [2,3,0,1,9,8,6,12,4,7] [] [] t203935 = true := by
  decide +kernel
def t203934 : CertTree := (.conflictDup 0 3 4 6)
theorem t203934_ok : checkTreeNode 11 72 13 [2,3,12,1,9,8,6,0,4,7] [] [] t203934 = true := by
  decide +kernel
def t203933 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203933_ok : checkTreeNode 11 72 13 [2,3,0,1,9,8,6,0,4,7] [12] [] t203933 = true := by
  decide +kernel
def t203932 : CertTree := (.conflictDup 3 6 7 10)
theorem t203932_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,6,10,4,7] [] [] t203932 = true := by
  decide +kernel
def t203931 : CertTree := (.conflictDup 2 5 7 10)
theorem t203931_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,6,10,4,7] [] [] t203931 = true := by
  decide +kernel
def t203930 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203930_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,6,10,4,7] [12] [] t203930 = true := by
  decide +kernel
def t203929 : CertTree := (.conflictDup 5 7 7 9)
theorem t203929_ok : checkTreeNode 11 72 13 [2,3,0,1,8,10,6,12,4,7] [] [] t203929 = true := by
  decide +kernel
def t203928 : CertTree := (.conflictDup 1 4 5 7)
theorem t203928_ok : checkTreeNode 11 72 13 [2,3,12,1,8,10,6,0,4,7] [] [] t203928 = true := by
  decide +kernel
def t203927 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203927_ok : checkTreeNode 11 72 13 [2,3,0,1,8,10,6,0,4,7] [12] [] t203927 = true := by
  decide +kernel
def t203926 : CertTree := (.branch false t218212 [(2,t218213),(6,t218214)])
theorem t203926_ok : checkTreeNode 11 72 13 [2,3,0,1,9,6,0,8,4,7] [] [] t203926 = true := by
  dsimp only [t203926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218212_ok,t218213_ok,t218214_ok]
  decide +kernel
def t203925 : CertTree := (.conflictDup 4 7 7 10)
theorem t203925_ok : checkTreeNode 11 72 13 [2,3,0,1,9,6,8,12,4,7] [] [] t203925 = true := by
  decide +kernel
def t203924 : CertTree := (.conflictDup 1 3 4 6)
theorem t203924_ok : checkTreeNode 11 72 13 [2,3,12,1,9,6,8,0,4,7] [] [] t203924 = true := by
  decide +kernel
def t203923 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203923_ok : checkTreeNode 11 72 13 [2,3,0,1,9,6,8,0,4,7] [12] [] t203923 = true := by
  decide +kernel
def t203922 : CertTree := (.conflictDup 5 7 7 9)
theorem t203922_ok : checkTreeNode 11 72 13 [2,3,0,1,8,6,10,12,4,7] [] [] t203922 = true := by
  decide +kernel
def t203921 : CertTree := (.conflictDup 1 4 5 7)
theorem t203921_ok : checkTreeNode 11 72 13 [2,3,12,1,8,6,10,0,4,7] [] [] t203921 = true := by
  decide +kernel
def t203920 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203920_ok : checkTreeNode 11 72 13 [2,3,0,1,8,6,10,0,4,7] [12] [] t203920 = true := by
  decide +kernel
def t203919 : CertTree := (.branch false t218209 [(2,t218210),(6,t218211)])
theorem t203919_ok : checkTreeNode 11 72 13 [2,3,0,1,9,6,0,7,4,8] [] [] t203919 = true := by
  dsimp only [t203919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218209_ok,t218210_ok,t218211_ok]
  decide +kernel
def t178196 : CertTree := (.advance 7 9 t203936)
theorem t178196_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,6,8,4,7] [] [] t178196 = true := by
  dsimp only [t178196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203936_ok]
  decide +kernel
def t178195 : CertTree := (.branch false t203933 [(2,t203934),(7,t203935)])
theorem t178195_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,6,0,4,7] [] [] t178195 = true := by
  dsimp only [t178195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203933_ok,t203934_ok,t203935_ok]
  decide +kernel
def t178194 : CertTree := (.branch false t203930 [(2,t203931),(5,t203932)])
theorem t178194_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,6,10,4,7] [] [] t178194 = true := by
  dsimp only [t178194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203930_ok,t203931_ok,t203932_ok]
  decide +kernel
def t178193 : CertTree := (.branch false t203927 [(2,t203928),(7,t203929)])
theorem t178193_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,6,0,4,7] [] [] t178193 = true := by
  dsimp only [t178193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203927_ok,t203928_ok,t203929_ok]
  decide +kernel
def t178192 : CertTree := (.conflictDup 3 7 7 10)
theorem t178192_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,6,11,4,8] [] [] t178192 = true := by
  decide +kernel
def t178191 : CertTree := (.conflictDup 2 4 8 10)
theorem t178191_ok : checkTreeNode 11 72 12 [2,3,11,1,9,7,6,0,4,8] [] [] t178191 = true := by
  decide +kernel
def t178190 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178190_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,6,0,4,8] [11] [] t178190 = true := by
  decide +kernel
def t178189 : CertTree := (.advance 7 9 t203926)
theorem t178189_ok : checkTreeNode 11 72 12 [2,3,0,1,9,6,0,8,4,7] [] [] t178189 = true := by
  dsimp only [t178189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203926_ok]
  decide +kernel
def t178188 : CertTree := (.branch false t203923 [(2,t203924),(7,t203925)])
theorem t178188_ok : checkTreeNode 11 72 12 [2,3,0,1,9,6,8,0,4,7] [] [] t178188 = true := by
  dsimp only [t178188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203923_ok,t203924_ok,t203925_ok]
  decide +kernel
def t178187 : CertTree := (.branch false t203920 [(2,t203921),(7,t203922)])
theorem t178187_ok : checkTreeNode 11 72 12 [2,3,0,1,8,6,10,0,4,7] [] [] t178187 = true := by
  dsimp only [t178187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203920_ok,t203921_ok,t203922_ok]
  decide +kernel
def t178186 : CertTree := (.advance 8 10 t203919)
theorem t178186_ok : checkTreeNode 11 72 12 [2,3,0,1,9,6,0,7,4,8] [] [] t178186 = true := by
  dsimp only [t178186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203919_ok]
  decide +kernel
def t144317 : CertTree := (.conflictDup 3 5 8 10)
theorem t144317_ok : checkTreeNode 11 72 11 [2,3,0,1,10,9,6,8,4,7] [] [] t144317 = true := by
  decide +kernel
def t144316 : CertTree := (.conflictDup 2 4 8 10)
theorem t144316_ok : checkTreeNode 11 72 11 [2,3,10,1,0,9,6,8,4,7] [] [] t144316 = true := by
  decide +kernel
def t144315 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144315_ok : checkTreeNode 11 72 11 [2,3,0,1,0,9,6,8,4,7] [10] [] t144315 = true := by
  decide +kernel
def t144314 : CertTree := (.advance 8 10 t178196)
theorem t144314_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,6,8,4,7] [] [] t144314 = true := by
  dsimp only [t144314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178196_ok]
  decide +kernel
def t144313 : CertTree := (.conflictDup 3 5 8 10)
theorem t144313_ok : checkTreeNode 11 72 11 [2,3,0,1,10,8,6,9,4,7] [] [] t144313 = true := by
  decide +kernel
def t144312 : CertTree := (.conflictDup 2 4 8 10)
theorem t144312_ok : checkTreeNode 11 72 11 [2,3,10,1,0,8,6,9,4,7] [] [] t144312 = true := by
  decide +kernel
def t144311 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144311_ok : checkTreeNode 11 72 11 [2,3,0,1,0,8,6,9,4,7] [10] [] t144311 = true := by
  decide +kernel
def t144310 : CertTree := (.advance 8 10 t178195)
theorem t144310_ok : checkTreeNode 11 72 11 [2,3,0,1,9,8,6,0,4,7] [] [] t144310 = true := by
  dsimp only [t144310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178195_ok]
  decide +kernel
def t144309 : CertTree := (.advance 8 10 t178194)
theorem t144309_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,6,10,4,7] [] [] t144309 = true := by
  dsimp only [t144309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178194_ok]
  decide +kernel
def t144308 : CertTree := (.advance 8 10 t178193)
theorem t144308_ok : checkTreeNode 11 72 11 [2,3,0,1,8,10,6,0,4,7] [] [] t144308 = true := by
  dsimp only [t144308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178193_ok]
  decide +kernel
def t144307 : CertTree := (.conflictDup 2 4 8 10)
theorem t144307_ok : checkTreeNode 11 72 11 [2,3,10,1,8,0,6,0,4,7] [] [] t144307 = true := by
  decide +kernel
def t144306 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t144306_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,6,0,4,7] [10] [] t144306 = true := by
  decide +kernel
def t144305 : CertTree := (.branch false t178190 [(2,t178191),(7,t178192)])
theorem t144305_ok : checkTreeNode 11 72 11 [2,3,0,1,9,7,6,0,4,8] [] [] t144305 = true := by
  dsimp only [t144305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178190_ok,t178191_ok,t178192_ok]
  decide +kernel
def t144304 : CertTree := (.conflictDup 3 5 8 10)
theorem t144304_ok : checkTreeNode 11 72 11 [2,3,0,1,10,6,9,8,4,7] [] [] t144304 = true := by
  decide +kernel
def t144303 : CertTree := (.conflictDup 2 4 8 10)
theorem t144303_ok : checkTreeNode 11 72 11 [2,3,10,1,0,6,9,8,4,7] [] [] t144303 = true := by
  decide +kernel
def t144302 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144302_ok : checkTreeNode 11 72 11 [2,3,0,1,0,6,9,8,4,7] [10] [] t144302 = true := by
  decide +kernel
def t144301 : CertTree := (.advance 8 10 t178189)
theorem t144301_ok : checkTreeNode 11 72 11 [2,3,0,1,9,6,0,8,4,7] [] [] t144301 = true := by
  dsimp only [t144301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178189_ok]
  decide +kernel
def t144300 : CertTree := (.conflictDup 3 5 8 10)
theorem t144300_ok : checkTreeNode 11 72 11 [2,3,0,1,10,6,8,9,4,7] [] [] t144300 = true := by
  decide +kernel
def t144299 : CertTree := (.conflictDup 2 4 8 10)
theorem t144299_ok : checkTreeNode 11 72 11 [2,3,10,1,0,6,8,9,4,7] [] [] t144299 = true := by
  decide +kernel
def t144298 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144298_ok : checkTreeNode 11 72 11 [2,3,0,1,0,6,8,9,4,7] [10] [] t144298 = true := by
  decide +kernel
def t144297 : CertTree := (.advance 8 10 t178188)
theorem t144297_ok : checkTreeNode 11 72 11 [2,3,0,1,9,6,8,0,4,7] [] [] t144297 = true := by
  dsimp only [t144297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178188_ok]
  decide +kernel
def t144296 : CertTree := (.conflictDup 4 6 7 9)
theorem t144296_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,0,10,4,7] [] [] t144296 = true := by
  decide +kernel
def t144295 : CertTree := (.advance 8 10 t178187)
theorem t144295_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,10,0,4,7] [] [] t144295 = true := by
  dsimp only [t144295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178187_ok]
  decide +kernel
def t144294 : CertTree := (.conflictDup 2 4 8 10)
theorem t144294_ok : checkTreeNode 11 72 11 [2,3,10,1,8,6,0,0,4,7] [] [] t144294 = true := by
  decide +kernel
def t144293 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t144293_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,0,0,4,7] [10] [] t144293 = true := by
  decide +kernel
def t144292 : CertTree := (.advance 7 9 t178186)
theorem t144292_ok : checkTreeNode 11 72 11 [2,3,0,1,9,6,0,7,4,8] [] [] t144292 = true := by
  dsimp only [t144292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178186_ok]
  decide +kernel
def t105019 : CertTree := (.conflictDup 5 7 7 10)
theorem t105019_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,8,6,4,7] [] [] t105019 = true := by
  decide +kernel
def t105018 : CertTree := (.conflictDup 3 5 7 9)
theorem t105018_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,8,6,4,7] [] [] t105018 = true := by
  decide +kernel
def t105017 : CertTree := (.conflictDup 2 4 7 9)
theorem t105017_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,8,6,4,7] [] [] t105017 = true := by
  decide +kernel
def t105016 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105016_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,8,6,4,7] [9] [] t105016 = true := by
  decide +kernel
def t105015 : CertTree := (.conflictDup 5 7 7 10)
theorem t105015_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,9,6,4,7] [] [] t105015 = true := by
  decide +kernel
def t105014 : CertTree := (.conflictDup 4 6 7 10)
theorem t105014_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,0,6,4,7] [] [] t105014 = true := by
  decide +kernel
def t105013 : CertTree := (.conflictDup 2 4 7 9)
theorem t105013_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,0,6,4,7] [] [] t105013 = true := by
  decide +kernel
def t105012 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105012_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,0,6,4,7] [9] [] t105012 = true := by
  decide +kernel
def t105011 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t105011_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,7,6,4,8] [] [] t105011 = true := by
  decide +kernel
def t105010 : CertTree := (.conflictDup 3 5 7 9)
theorem t105010_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,7,6,4,8] [] [] t105010 = true := by
  decide +kernel
def t105009 : CertTree := (.conflictDup 1 3 8 10)
theorem t105009_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,7,6,4,8] [] [] t105009 = true := by
  decide +kernel
def t105008 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105008_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,7,6,4,8] [9] [] t105008 = true := by
  decide +kernel
def t105007 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105007_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,9,6,4,8] [] [] t105007 = true := by
  decide +kernel
def t105006 : CertTree := (.conflictDup 3 5 7 9)
theorem t105006_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,0,6,4,8] [] [] t105006 = true := by
  decide +kernel
def t105005 : CertTree := (.conflictDup 1 3 8 10)
theorem t105005_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,0,6,4,8] [] [] t105005 = true := by
  decide +kernel
def t105004 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105004_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,0,6,4,8] [9] [] t105004 = true := by
  decide +kernel
def t105003 : CertTree := (.branch false t144315 [(2,t144316),(4,t144317)])
theorem t105003_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,6,8,4,7] [] [] t105003 = true := by
  dsimp only [t105003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144315_ok,t144316_ok,t144317_ok]
  decide +kernel
def t105002 : CertTree := (.advance 3 5 t144314)
theorem t105002_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,6,8,4,7] [] [] t105002 = true := by
  dsimp only [t105002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144314_ok]
  decide +kernel
def t105001 : CertTree := (.conflictDup 1 3 7 9)
theorem t105001_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,6,8,4,7] [] [] t105001 = true := by
  decide +kernel
def t105000 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105000_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,6,8,4,7] [9] [] t105000 = true := by
  decide +kernel
def t104999 : CertTree := (.branch false t144311 [(2,t144312),(4,t144313)])
theorem t104999_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,6,9,4,7] [] [] t104999 = true := by
  dsimp only [t104999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144311_ok,t144312_ok,t144313_ok]
  decide +kernel
def t104998 : CertTree := (.advance 3 5 t144310)
theorem t104998_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,6,0,4,7] [] [] t104998 = true := by
  dsimp only [t104998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144310_ok]
  decide +kernel
def t104997 : CertTree := (.conflictDup 0 3 5 7)
theorem t104997_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,6,0,4,7] [] [] t104997 = true := by
  decide +kernel
def t104996 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104996_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,6,0,4,7] [9] [] t104996 = true := by
  decide +kernel
def t104995 : CertTree := (.branch false t144306 [(2,t144307),(5,t144308),(7,t144309)])
theorem t104995_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,6,0,4,7] [] [] t104995 = true := by
  dsimp only [t104995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144306_ok,t144307_ok,t144308_ok,t144309_ok]
  decide +kernel
def t104994 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t104994_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,6,7,4,8] [] [] t104994 = true := by
  decide +kernel
def t104993 : CertTree := (.dual 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] [])
theorem t104993_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,6,7,4,8] [] [] t104993 = true := by
  decide +kernel
def t104992 : CertTree := (.conflictDup 1 3 8 10)
theorem t104992_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,6,7,4,8] [] [] t104992 = true := by
  decide +kernel
def t104991 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t104991_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,6,7,4,8] [9] [] t104991 = true := by
  decide +kernel
def t104990 : CertTree := (.conflictDup 5 7 7 9)
theorem t104990_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,6,9,4,8] [] [] t104990 = true := by
  decide +kernel
def t104989 : CertTree := (.advance 3 5 t144305)
theorem t104989_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,6,0,4,8] [] [] t104989 = true := by
  dsimp only [t104989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144305_ok]
  decide +kernel
def t104988 : CertTree := (.conflictDup 1 3 8 10)
theorem t104988_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,6,0,4,8] [] [] t104988 = true := by
  decide +kernel
def t104987 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104987_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,6,0,4,8] [9] [] t104987 = true := by
  decide +kernel
def t104986 : CertTree := (.branch false t144302 [(2,t144303),(4,t144304)])
theorem t104986_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,9,8,4,7] [] [] t104986 = true := by
  dsimp only [t104986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144302_ok,t144303_ok,t144304_ok]
  decide +kernel
def t104985 : CertTree := (.advance 3 5 t144301)
theorem t104985_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,0,8,4,7] [] [] t104985 = true := by
  dsimp only [t104985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144301_ok]
  decide +kernel
def t104984 : CertTree := (.conflictDup 1 3 7 9)
theorem t104984_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,0,8,4,7] [] [] t104984 = true := by
  decide +kernel
def t104983 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104983_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,0,8,4,7] [9] [] t104983 = true := by
  decide +kernel
def t104982 : CertTree := (.branch false t144298 [(2,t144299),(4,t144300)])
theorem t104982_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,8,9,4,7] [] [] t104982 = true := by
  dsimp only [t104982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144298_ok,t144299_ok,t144300_ok]
  decide +kernel
def t104981 : CertTree := (.advance 3 5 t144297)
theorem t104981_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,8,0,4,7] [] [] t104981 = true := by
  dsimp only [t104981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144297_ok]
  decide +kernel
def t104980 : CertTree := (.conflictDup 0 3 5 7)
theorem t104980_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,8,0,4,7] [] [] t104980 = true := by
  decide +kernel
def t104979 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104979_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,8,0,4,7] [9] [] t104979 = true := by
  decide +kernel
def t104978 : CertTree := (.branch false t144293 [(2,t144294),(6,t144295),(7,t144296)])
theorem t104978_ok : checkTreeNode 11 72 10 [2,3,0,1,8,6,0,0,4,7] [] [] t104978 = true := by
  dsimp only [t104978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144293_ok,t144294_ok,t144295_ok,t144296_ok]
  decide +kernel
def t104977 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t104977_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,9,7,4,8] [] [] t104977 = true := by
  decide +kernel
def t104976 : CertTree := (.advance 3 5 t144292)
theorem t104976_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,0,7,4,8] [] [] t104976 = true := by
  dsimp only [t104976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144292_ok]
  decide +kernel
def t104975 : CertTree := (.conflictDup 1 3 8 10)
theorem t104975_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,0,7,4,8] [] [] t104975 = true := by
  decide +kernel
def t104974 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104974_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,0,7,4,8] [9] [] t104974 = true := by
  decide +kernel
def t104973 : CertTree := (.conflictDup 5 7 7 9)
theorem t104973_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,7,9,4,8] [] [] t104973 = true := by
  decide +kernel
def t104972 : CertTree := (.dual 9998 [(513,p 0x1529071483094144a083c718830c2),(256,p 0x1529071483094144a0834618828c2)] [])
theorem t104972_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,7,0,4,8] [] [] t104972 = true := by
  decide +kernel
def t104971 : CertTree := (.conflictDup 1 3 8 10)
theorem t104971_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,7,0,4,8] [] [] t104971 = true := by
  decide +kernel
def t104970 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104970_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,7,0,4,8] [9] [] t104970 = true := by
  decide +kernel
def t66052 : CertTree := (.branch false t105016 [(2,t105017),(4,t105018),(5,t105019)])
theorem t66052_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,8,6,4,7] [] [] t66052 = true := by
  dsimp only [t66052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105016_ok,t105017_ok,t105018_ok,t105019_ok]
  decide +kernel
def t66051 : CertTree := (.branch false t105012 [(2,t105013),(4,t105014),(6,t105015)])
theorem t66051_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,0,6,4,7] [] [] t66051 = true := by
  dsimp only [t66051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105012_ok,t105013_ok,t105014_ok,t105015_ok]
  decide +kernel
def t66050 : CertTree := (.dual 10000 [(1111,p 0x133c631431882c518828c2),(5556,p 0x1e318c)] [])
theorem t66050_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,0,6,4,7] [] [] t66050 = true := by
  decide +kernel
def t66049 : CertTree := (.conflictDup 1 3 8 10)
theorem t66049_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,0,6,4,7] [] [] t66049 = true := by
  decide +kernel
def t66048 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66048_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,0,6,4,7] [8] [] t66048 = true := by
  decide +kernel
def t66047 : CertTree := (.branch false t105008 [(2,t105009),(4,t105010),(5,t105011)])
theorem t66047_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,6,4,8] [] [] t66047 = true := by
  dsimp only [t66047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105008_ok,t105009_ok,t105010_ok,t105011_ok]
  decide +kernel
def t66046 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66046_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,7,6,4,0] [] [] t66046 = true := by
  decide +kernel
def t66045 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(1667,p 0x2a5292)] [])
theorem t66045_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,7,6,4,0] [] [] t66045 = true := by
  decide +kernel
def t66044 : CertTree := (.conflictDup 0 3 6 8)
theorem t66044_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,7,6,4,0] [] [] t66044 = true := by
  decide +kernel
def t66043 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t66043_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,6,4,0] [8] [] t66043 = true := by
  decide +kernel
def t66042 : CertTree := (.branch false t105004 [(2,t105005),(4,t105006),(6,t105007)])
theorem t66042_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,6,4,8] [] [] t66042 = true := by
  dsimp only [t66042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105004_ok,t105005_ok,t105006_ok,t105007_ok]
  decide +kernel
def t66041 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66041_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,8,6,4,0] [] [] t66041 = true := by
  decide +kernel
def t66040 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a94730939439c834618830c2),(5834,p 0x5294)] [])
theorem t66040_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,0,6,4,0] [] [] t66040 = true := by
  decide +kernel
def t66039 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66039_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,0,6,4,0] [] [] t66039 = true := by
  decide +kernel
def t66038 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66038_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,6,4,0] [8] [] t66038 = true := by
  decide +kernel
def t66037 : CertTree := (.branch false t105000 [(2,t105001),(4,t105002),(5,t105003)])
theorem t66037_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,6,8,4,7] [] [] t66037 = true := by
  dsimp only [t66037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105000_ok,t105001_ok,t105002_ok,t105003_ok]
  decide +kernel
def t66036 : CertTree := (.branch false t104996 [(2,t104997),(4,t104998),(7,t104999)])
theorem t66036_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,6,0,4,7] [] [] t66036 = true := by
  dsimp only [t66036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104996_ok,t104997_ok,t104998_ok,t104999_ok]
  decide +kernel
def t66035 : CertTree := (.advance 3 5 t104995)
theorem t66035_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,6,0,4,7] [] [] t66035 = true := by
  dsimp only [t66035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104995_ok]
  decide +kernel
def t66034 : CertTree := (.conflictDup 1 3 8 10)
theorem t66034_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,6,0,4,7] [] [] t66034 = true := by
  decide +kernel
def t66033 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66033_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,6,0,4,7] [8] [] t66033 = true := by
  decide +kernel
def t66032 : CertTree := (.branch false t104991 [(2,t104992),(4,t104993),(5,t104994)])
theorem t66032_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,6,7,4,8] [] [] t66032 = true := by
  dsimp only [t66032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104991_ok,t104992_ok,t104993_ok,t104994_ok]
  decide +kernel
def t66031 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66031_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,6,7,4,0] [] [] t66031 = true := by
  decide +kernel
def t66030 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(1667,p 0x2a5292)] [])
theorem t66030_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,6,7,4,0] [] [] t66030 = true := by
  decide +kernel
def t66029 : CertTree := (.conflictDup 1 3 7 9)
theorem t66029_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,6,7,4,0] [] [] t66029 = true := by
  decide +kernel
def t66028 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t66028_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,6,7,4,0] [8] [] t66028 = true := by
  decide +kernel
def t66027 : CertTree := (.branch false t104987 [(2,t104988),(4,t104989),(7,t104990)])
theorem t66027_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,6,0,4,8] [] [] t66027 = true := by
  dsimp only [t66027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104987_ok,t104988_ok,t104989_ok,t104990_ok]
  decide +kernel
def t66026 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66026_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,6,8,4,0] [] [] t66026 = true := by
  decide +kernel
def t66025 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t66025_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,6,0,4,0] [] [] t66025 = true := by
  decide +kernel
def t66024 : CertTree := (.conflictDup 0 3 5 7)
theorem t66024_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,6,0,4,0] [] [] t66024 = true := by
  decide +kernel
def t66023 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t66023_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,6,0,4,0] [8] [] t66023 = true := by
  decide +kernel
def t66022 : CertTree := (.branch false t104983 [(2,t104984),(4,t104985),(6,t104986)])
theorem t66022_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,8,4,7] [] [] t66022 = true := by
  dsimp only [t66022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104983_ok,t104984_ok,t104985_ok,t104986_ok]
  decide +kernel
def t66021 : CertTree := (.branch false t104979 [(2,t104980),(4,t104981),(7,t104982)])
theorem t66021_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,8,0,4,7] [] [] t66021 = true := by
  dsimp only [t66021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104979_ok,t104980_ok,t104981_ok,t104982_ok]
  decide +kernel
def t66020 : CertTree := (.advance 3 5 t104978)
theorem t66020_ok : checkTreeNode 11 72 9 [2,3,0,1,8,6,0,0,4,7] [] [] t66020 = true := by
  dsimp only [t66020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104978_ok]
  decide +kernel
def t66019 : CertTree := (.conflictDup 1 3 8 10)
theorem t66019_ok : checkTreeNode 11 72 9 [2,3,8,1,0,6,0,0,4,7] [] [] t66019 = true := by
  decide +kernel
def t66018 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66018_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,0,4,7] [8] [] t66018 = true := by
  decide +kernel
def t66017 : CertTree := (.branch false t104974 [(2,t104975),(4,t104976),(6,t104977)])
theorem t66017_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,7,4,8] [] [] t66017 = true := by
  dsimp only [t66017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104974_ok,t104975_ok,t104976_ok,t104977_ok]
  decide +kernel
def t66016 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66016_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,8,7,4,0] [] [] t66016 = true := by
  decide +kernel
def t66015 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a94730939439c834618830c2),(5834,p 0x5294)] [])
theorem t66015_ok : checkTreeNode 11 72 9 [2,3,0,1,8,6,0,7,4,0] [] [] t66015 = true := by
  decide +kernel
def t66014 : CertTree := (.conflictDup 1 3 7 9)
theorem t66014_ok : checkTreeNode 11 72 9 [2,3,8,1,0,6,0,7,4,0] [] [] t66014 = true := by
  decide +kernel
def t66013 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66013_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,7,4,0] [8] [] t66013 = true := by
  decide +kernel
def t66012 : CertTree := (.branch false t104970 [(2,t104971),(4,t104972),(7,t104973)])
theorem t66012_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,7,0,4,8] [] [] t66012 = true := by
  dsimp only [t66012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104970_ok,t104971_ok,t104972_ok,t104973_ok]
  decide +kernel
def t66011 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66011_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,7,8,4,0] [] [] t66011 = true := by
  decide +kernel
def t66010 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t66010_ok : checkTreeNode 11 72 9 [2,3,0,1,8,6,7,0,4,0] [] [] t66010 = true := by
  decide +kernel
def t66009 : CertTree := (.conflictDup 0 3 5 7)
theorem t66009_ok : checkTreeNode 11 72 9 [2,3,8,1,0,6,7,0,4,0] [] [] t66009 = true := by
  decide +kernel
def t66008 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t66008_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,7,0,4,0] [8] [] t66008 = true := by
  decide +kernel
def t34926 : CertTree := (.branch false t66048 [(2,t66049),(4,t66050),(5,t66051),(6,t66052)])
theorem t34926_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,6,4,7] [] [] t34926 = true := by
  dsimp only [t34926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66048_ok,t66049_ok,t66050_ok,t66051_ok,t66052_ok]
  decide +kernel
def t34925 : CertTree := (.branch false t66043 [(2,t66044),(4,t66045),(5,t66046),(9,t66047)])
theorem t34925_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,7,6,4,0] [] [] t34925 = true := by
  dsimp only [t34925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66043_ok,t66044_ok,t66045_ok,t66046_ok,t66047_ok]
  decide +kernel
def t34924 : CertTree := (.branch false t66038 [(2,t66039),(4,t66040),(6,t66041),(9,t66042)])
theorem t34924_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,0,6,4,0] [] [] t34924 = true := by
  dsimp only [t34924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66038_ok,t66039_ok,t66040_ok,t66041_ok,t66042_ok]
  decide +kernel
def t34923 : CertTree := (.dual 10000 [(435,p 0x15294914a4154c731439882c518828c2),(869,p 0x15294914a4133c631431882c418820c2),(2609,p 0x1529491e318c),(435,p 0xa528318c)] [])
theorem t34923_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,0,6,4,0] [] [] t34923 = true := by
  decide +kernel
def t34922 : CertTree := (.conflictDup 1 3 7 9)
theorem t34922_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,0,6,4,0] [] [] t34922 = true := by
  decide +kernel
def t34921 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t34921_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,6,4,0] [7] [] t34921 = true := by
  decide +kernel
def t34920 : CertTree := (.branch false t66033 [(2,t66034),(4,t66035),(5,t66036),(7,t66037)])
theorem t34920_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,6,0,4,7] [] [] t34920 = true := by
  dsimp only [t34920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66033_ok,t66034_ok,t66035_ok,t66036_ok,t66037_ok]
  decide +kernel
def t34919 : CertTree := (.branch false t66028 [(2,t66029),(4,t66030),(5,t66031),(9,t66032)])
theorem t34919_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,6,7,4,0] [] [] t34919 = true := by
  dsimp only [t34919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66028_ok,t66029_ok,t66030_ok,t66031_ok,t66032_ok]
  decide +kernel
def t34918 : CertTree := (.branch false t66023 [(2,t66024),(4,t66025),(7,t66026),(9,t66027)])
theorem t34918_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,6,0,4,0] [] [] t34918 = true := by
  dsimp only [t34918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66023_ok,t66024_ok,t66025_ok,t66026_ok,t66027_ok]
  decide +kernel
def t34917 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c731439882c518820c2),(666,p 0x1529492a520e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t34917_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,6,0,4,0] [] [] t34917 = true := by
  decide +kernel
def t34916 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t34916_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,6,0,4,0] [] [] t34916 = true := by
  decide +kernel
def t34915 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t34915_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,6,0,4,0] [7] [] t34915 = true := by
  decide +kernel
def t34914 : CertTree := (.branch false t66018 [(2,t66019),(4,t66020),(6,t66021),(7,t66022)])
theorem t34914_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,0,4,7] [] [] t34914 = true := by
  dsimp only [t34914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66018_ok,t66019_ok,t66020_ok,t66021_ok,t66022_ok]
  decide +kernel
def t34913 : CertTree := (.branch false t66013 [(2,t66014),(4,t66015),(6,t66016),(9,t66017)])
theorem t34913_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,7,4,0] [] [] t34913 = true := by
  dsimp only [t34913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66013_ok,t66014_ok,t66015_ok,t66016_ok,t66017_ok]
  decide +kernel
def t34912 : CertTree := (.branch false t66008 [(2,t66009),(4,t66010),(7,t66011),(9,t66012)])
theorem t34912_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,7,0,4,0] [] [] t34912 = true := by
  dsimp only [t34912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66008_ok,t66009_ok,t66010_ok,t66011_ok,t66012_ok]
  decide +kernel
def t34911 : CertTree := (.dual 10002 [(455,p 0x1529492aa94730939449c834618830c2),(454,p 0x1529492a992730739439c834518828c2),(909,p 0xa5284210),(5455,p 0x5294)] [])
theorem t34911_ok : checkTreeNode 11 72 8 [2,3,0,1,7,6,0,0,4,0] [] [] t34911 = true := by
  decide +kernel
def t34910 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t34910_ok : checkTreeNode 11 72 8 [2,3,7,1,0,6,0,0,4,0] [] [] t34910 = true := by
  decide +kernel
def t34909 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t34909_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,0,4,0] [7] [] t34909 = true := by
  decide +kernel
def t15553 : CertTree := (.branch false t34921 [(2,t34922),(4,t34923),(5,t34924),(6,t34925),(9,t34926)])
theorem t15553_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,6,4,0] [] [] t15553 = true := by
  dsimp only [t15553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34921_ok,t34922_ok,t34923_ok,t34924_ok,t34925_ok,t34926_ok]
  decide +kernel
def t15552 : CertTree := (.branch false t34915 [(2,t34916),(4,t34917),(5,t34918),(7,t34919),(9,t34920)])
theorem t15552_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,6,0,4,0] [] [] t15552 = true := by
  dsimp only [t15552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34915_ok,t34916_ok,t34917_ok,t34918_ok,t34919_ok,t34920_ok]
  decide +kernel
def t15551 : CertTree := (.branch false t34909 [(2,t34910),(4,t34911),(6,t34912),(7,t34913),(9,t34914)])
theorem t15551_ok : checkTreeNode 11 72 7 [2,3,0,1,0,6,0,0,4,0] [] [] t15551 = true := by
  dsimp only [t15551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34909_ok,t34910_ok,t34911_ok,t34912_ok,t34913_ok,t34914_ok]
  decide +kernel
end Pure11L72
