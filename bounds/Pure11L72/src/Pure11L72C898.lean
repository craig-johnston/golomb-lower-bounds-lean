import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218231 : CertTree := (.conflictDup 1 4 7 9)
theorem t218231_ok : checkTreeNode 11 72 14 [2,3,13,1,8,6,12,10,7,4] [] [] t218231 = true := by
  decide +kernel
def t218230 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218230_ok : checkTreeNode 11 72 14 [2,3,0,1,8,6,12,10,7,4] [13] [] t218230 = true := by
  decide +kernel
def t218229 : CertTree := (.conflictDup 0 4 7 9)
theorem t218229_ok : checkTreeNode 11 72 14 [2,3,13,1,8,6,10,12,7,4] [] [] t218229 = true := by
  decide +kernel
def t218228 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218228_ok : checkTreeNode 11 72 14 [2,3,0,1,8,6,10,12,7,4] [13] [] t218228 = true := by
  decide +kernel
def t203990 : CertTree := (.conflictDup 4 6 6 9)
theorem t203990_ok : checkTreeNode 11 72 13 [2,3,0,1,9,12,6,8,7,4] [] [] t203990 = true := by
  decide +kernel
def t203989 : CertTree := (.conflictDup 1 3 7 9)
theorem t203989_ok : checkTreeNode 11 72 13 [2,3,12,1,9,0,6,8,7,4] [] [] t203989 = true := by
  decide +kernel
def t203988 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t203988_ok : checkTreeNode 11 72 13 [2,3,0,1,9,0,6,8,7,4] [12] [] t203988 = true := by
  decide +kernel
def t203987 : CertTree := (.conflictDup 4 7 7 10)
theorem t203987_ok : checkTreeNode 11 72 13 [2,3,0,1,9,8,6,12,7,4] [] [] t203987 = true := by
  decide +kernel
def t203986 : CertTree := (.conflictDup 0 3 4 6)
theorem t203986_ok : checkTreeNode 11 72 13 [2,3,12,1,9,8,6,0,7,4] [] [] t203986 = true := by
  decide +kernel
def t203985 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t203985_ok : checkTreeNode 11 72 13 [2,3,0,1,9,8,6,0,7,4] [12] [] t203985 = true := by
  decide +kernel
def t203984 : CertTree := (.conflictDup 3 6 7 10)
theorem t203984_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,6,10,7,4] [] [] t203984 = true := by
  decide +kernel
def t203983 : CertTree := (.conflictDup 2 5 7 10)
theorem t203983_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,6,10,7,4] [] [] t203983 = true := by
  decide +kernel
def t203982 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t203982_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,6,10,7,4] [12] [] t203982 = true := by
  decide +kernel
def t203981 : CertTree := (.conflictDup 3 6 7 9)
theorem t203981_ok : checkTreeNode 11 72 13 [2,3,0,1,8,10,6,12,7,4] [] [] t203981 = true := by
  decide +kernel
def t203980 : CertTree := (.conflictDup 1 4 5 7)
theorem t203980_ok : checkTreeNode 11 72 13 [2,3,12,1,8,10,6,0,7,4] [] [] t203980 = true := by
  decide +kernel
def t203979 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t203979_ok : checkTreeNode 11 72 13 [2,3,0,1,8,10,6,0,7,4] [12] [] t203979 = true := by
  decide +kernel
def t203978 : CertTree := (.conflictDup 4 7 7 10)
theorem t203978_ok : checkTreeNode 11 72 13 [2,3,0,1,9,6,8,12,7,4] [] [] t203978 = true := by
  decide +kernel
def t203977 : CertTree := (.conflictDup 1 3 4 6)
theorem t203977_ok : checkTreeNode 11 72 13 [2,3,12,1,9,6,8,0,7,4] [] [] t203977 = true := by
  decide +kernel
def t203976 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t203976_ok : checkTreeNode 11 72 13 [2,3,0,1,9,6,8,0,7,4] [12] [] t203976 = true := by
  decide +kernel
def t203975 : CertTree := (.branch false t218230 [(2,t218231)])
theorem t203975_ok : checkTreeNode 11 72 13 [2,3,0,1,8,6,12,10,7,4] [] [] t203975 = true := by
  dsimp only [t203975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218230_ok,t218231_ok]
  decide +kernel
def t203974 : CertTree := (.conflictDup 2 5 7 10)
theorem t203974_ok : checkTreeNode 11 72 13 [2,3,12,1,8,6,0,10,7,4] [] [] t203974 = true := by
  decide +kernel
def t203973 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t203973_ok : checkTreeNode 11 72 13 [2,3,0,1,8,6,0,10,7,4] [12] [] t203973 = true := by
  decide +kernel
def t203972 : CertTree := (.branch false t218228 [(2,t218229)])
theorem t203972_ok : checkTreeNode 11 72 13 [2,3,0,1,8,6,10,12,7,4] [] [] t203972 = true := by
  dsimp only [t203972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218228_ok,t218229_ok]
  decide +kernel
def t203971 : CertTree := (.conflictDup 1 4 5 7)
theorem t203971_ok : checkTreeNode 11 72 13 [2,3,12,1,8,6,10,0,7,4] [] [] t203971 = true := by
  decide +kernel
def t203970 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t203970_ok : checkTreeNode 11 72 13 [2,3,0,1,8,6,10,0,7,4] [12] [] t203970 = true := by
  decide +kernel
def t178335 : CertTree := (.branch false t203988 [(2,t203989),(5,t203990)])
theorem t178335_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,6,8,7,4] [] [] t178335 = true := by
  dsimp only [t178335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203988_ok,t203989_ok,t203990_ok]
  decide +kernel
def t178334 : CertTree := (.branch false t203985 [(2,t203986),(7,t203987)])
theorem t178334_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,6,0,7,4] [] [] t178334 = true := by
  dsimp only [t178334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203985_ok,t203986_ok,t203987_ok]
  decide +kernel
def t178333 : CertTree := (.branch false t203982 [(2,t203983),(5,t203984)])
theorem t178333_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,6,10,7,4] [] [] t178333 = true := by
  dsimp only [t178333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203982_ok,t203983_ok,t203984_ok]
  decide +kernel
def t178332 : CertTree := (.branch false t203979 [(2,t203980),(7,t203981)])
theorem t178332_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,6,0,7,4] [] [] t178332 = true := by
  dsimp only [t178332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203979_ok,t203980_ok,t203981_ok]
  decide +kernel
def t178331 : CertTree := (.conflictDup 3 6 6 9)
theorem t178331_ok : checkTreeNode 11 72 12 [2,3,0,1,9,11,6,7,8,4] [] [] t178331 = true := by
  decide +kernel
def t178330 : CertTree := (.conflictDup 2 4 8 10)
theorem t178330_ok : checkTreeNode 11 72 12 [2,3,11,1,9,0,6,7,8,4] [] [] t178330 = true := by
  decide +kernel
def t178329 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178329_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,6,7,8,4] [11] [] t178329 = true := by
  decide +kernel
def t178328 : CertTree := (.conflictDup 3 6 7 9)
theorem t178328_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,6,7,11,4] [] [] t178328 = true := by
  decide +kernel
def t178327 : CertTree := (.conflictDup 2 5 5 8)
theorem t178327_ok : checkTreeNode 11 72 12 [2,3,11,1,9,8,6,7,0,4] [] [] t178327 = true := by
  decide +kernel
def t178326 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178326_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,6,7,0,4] [11] [] t178326 = true := by
  decide +kernel
def t178325 : CertTree := (.conflictDup 5 7 7 9)
theorem t178325_ok : checkTreeNode 11 72 12 [2,3,0,1,8,11,6,7,10,4] [] [] t178325 = true := by
  decide +kernel
def t178324 : CertTree := (.conflictDup 1 3 8 10)
theorem t178324_ok : checkTreeNode 11 72 12 [2,3,11,1,8,0,6,7,10,4] [] [] t178324 = true := by
  decide +kernel
def t178323 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178323_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,6,7,10,4] [11] [] t178323 = true := by
  decide +kernel
def t178322 : CertTree := (.conflictDup 4 6 7 9)
theorem t178322_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,6,7,11,4] [] [] t178322 = true := by
  decide +kernel
def t178321 : CertTree := (.conflictDup 1 5 5 8)
theorem t178321_ok : checkTreeNode 11 72 12 [2,3,11,1,8,10,6,7,0,4] [] [] t178321 = true := by
  decide +kernel
def t178320 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178320_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,6,7,0,4] [11] [] t178320 = true := by
  decide +kernel
def t178319 : CertTree := (.conflictDup 3 7 7 10)
theorem t178319_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,6,11,8,4] [] [] t178319 = true := by
  decide +kernel
def t178318 : CertTree := (.conflictDup 2 4 8 10)
theorem t178318_ok : checkTreeNode 11 72 12 [2,3,11,1,9,7,6,0,8,4] [] [] t178318 = true := by
  decide +kernel
def t178317 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178317_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,6,0,8,4] [11] [] t178317 = true := by
  decide +kernel
def t178316 : CertTree := (.conflictDup 3 7 7 10)
theorem t178316_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,6,8,11,4] [] [] t178316 = true := by
  decide +kernel
def t178315 : CertTree := (.conflictDup 1 3 6 8)
theorem t178315_ok : checkTreeNode 11 72 12 [2,3,11,1,9,7,6,8,0,4] [] [] t178315 = true := by
  decide +kernel
def t178314 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178314_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,6,8,0,4] [11] [] t178314 = true := by
  decide +kernel
def t178313 : CertTree := (.conflictDup 4 7 7 9)
theorem t178313_ok : checkTreeNode 11 72 12 [2,3,0,1,8,7,6,11,10,4] [] [] t178313 = true := by
  decide +kernel
def t178312 : CertTree := (.conflictDup 1 3 8 10)
theorem t178312_ok : checkTreeNode 11 72 12 [2,3,11,1,8,7,6,0,10,4] [] [] t178312 = true := by
  decide +kernel
def t178311 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178311_ok : checkTreeNode 11 72 12 [2,3,0,1,8,7,6,0,10,4] [11] [] t178311 = true := by
  decide +kernel
def t178310 : CertTree := (.conflictDup 3 6 7 9)
theorem t178310_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,6,10,9,4] [] [] t178310 = true := by
  decide +kernel
def t178309 : CertTree := (.conflictDup 2 5 7 9)
theorem t178309_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,6,10,9,4] [] [] t178309 = true := by
  decide +kernel
def t178308 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178308_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,6,10,9,4] [11] [] t178308 = true := by
  decide +kernel
def t178307 : CertTree := (.conflictDup 3 7 7 10)
theorem t178307_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,6,11,9,4] [] [] t178307 = true := by
  decide +kernel
def t178306 : CertTree := (.conflictDup 0 3 5 7)
theorem t178306_ok : checkTreeNode 11 72 12 [2,3,11,1,7,10,6,0,9,4] [] [] t178306 = true := by
  decide +kernel
def t178305 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178305_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,6,0,9,4] [11] [] t178305 = true := by
  decide +kernel
def t178304 : CertTree := (.conflictDup 3 6 7 9)
theorem t178304_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,6,9,10,4] [] [] t178304 = true := by
  decide +kernel
def t178303 : CertTree := (.conflictDup 1 3 8 10)
theorem t178303_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,6,9,10,4] [] [] t178303 = true := by
  decide +kernel
def t178302 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178302_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,6,9,10,4] [11] [] t178302 = true := by
  decide +kernel
def t178301 : CertTree := (.conflictDup 6 8 8 10)
theorem t178301_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,6,9,11,4] [] [] t178301 = true := by
  decide +kernel
def t178300 : CertTree := (.conflictDup 1 4 6 8)
theorem t178300_ok : checkTreeNode 11 72 12 [2,3,11,1,7,10,6,9,0,4] [] [] t178300 = true := by
  decide +kernel
def t178299 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178299_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,6,9,0,4] [11] [] t178299 = true := by
  decide +kernel
def t178298 : CertTree := (.conflictDup 3 6 6 8)
theorem t178298_ok : checkTreeNode 11 72 12 [2,3,0,1,7,9,6,11,10,4] [] [] t178298 = true := by
  decide +kernel
def t178297 : CertTree := (.conflictDup 1 3 8 10)
theorem t178297_ok : checkTreeNode 11 72 12 [2,3,11,1,7,9,6,0,10,4] [] [] t178297 = true := by
  decide +kernel
def t178296 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178296_ok : checkTreeNode 11 72 12 [2,3,0,1,7,9,6,0,10,4] [11] [] t178296 = true := by
  decide +kernel
def t178295 : CertTree := (.branch false t203976 [(2,t203977),(7,t203978)])
theorem t178295_ok : checkTreeNode 11 72 12 [2,3,0,1,9,6,8,0,7,4] [] [] t178295 = true := by
  dsimp only [t178295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203976_ok,t203977_ok,t203978_ok]
  decide +kernel
def t178294 : CertTree := (.branch false t203973 [(2,t203974),(6,t203975)])
theorem t178294_ok : checkTreeNode 11 72 12 [2,3,0,1,8,6,0,10,7,4] [] [] t178294 = true := by
  dsimp only [t178294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203973_ok,t203974_ok,t203975_ok]
  decide +kernel
def t178293 : CertTree := (.branch false t203970 [(2,t203971),(7,t203972)])
theorem t178293_ok : checkTreeNode 11 72 12 [2,3,0,1,8,6,10,0,7,4] [] [] t178293 = true := by
  dsimp only [t178293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203970_ok,t203971_ok,t203972_ok]
  decide +kernel
def t178292 : CertTree := (.conflictDup 3 6 8 10)
theorem t178292_ok : checkTreeNode 11 72 12 [2,3,0,1,8,6,10,7,11,4] [] [] t178292 = true := by
  decide +kernel
def t178291 : CertTree := (.conflictDup 0 4 6 8)
theorem t178291_ok : checkTreeNode 11 72 12 [2,3,11,1,8,6,10,7,0,4] [] [] t178291 = true := by
  decide +kernel
def t178290 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178290_ok : checkTreeNode 11 72 12 [2,3,0,1,8,6,10,7,0,4] [11] [] t178290 = true := by
  decide +kernel
def t178289 : CertTree := (.conflictDup 3 7 7 10)
theorem t178289_ok : checkTreeNode 11 72 12 [2,3,0,1,9,6,7,11,8,4] [] [] t178289 = true := by
  decide +kernel
def t178288 : CertTree := (.conflictDup 2 4 8 10)
theorem t178288_ok : checkTreeNode 11 72 12 [2,3,11,1,9,6,7,0,8,4] [] [] t178288 = true := by
  decide +kernel
def t178287 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178287_ok : checkTreeNode 11 72 12 [2,3,0,1,9,6,7,0,8,4] [11] [] t178287 = true := by
  decide +kernel
def t178286 : CertTree := (.conflictDup 3 6 8 10)
theorem t178286_ok : checkTreeNode 11 72 12 [2,3,0,1,8,6,7,10,11,4] [] [] t178286 = true := by
  decide +kernel
def t178285 : CertTree := (.conflictDup 0 4 6 8)
theorem t178285_ok : checkTreeNode 11 72 12 [2,3,11,1,8,6,7,10,0,4] [] [] t178285 = true := by
  decide +kernel
def t178284 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178284_ok : checkTreeNode 11 72 12 [2,3,0,1,8,6,7,10,0,4] [11] [] t178284 = true := by
  decide +kernel
def t178283 : CertTree := (.conflictDup 3 7 7 10)
theorem t178283_ok : checkTreeNode 11 72 12 [2,3,0,1,7,6,10,9,11,4] [] [] t178283 = true := by
  decide +kernel
def t178282 : CertTree := (.conflictDup 2 5 6 8)
theorem t178282_ok : checkTreeNode 11 72 12 [2,3,11,1,7,6,10,9,0,4] [] [] t178282 = true := by
  decide +kernel
def t178281 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178281_ok : checkTreeNode 11 72 12 [2,3,0,1,7,6,10,9,0,4] [11] [] t178281 = true := by
  decide +kernel
def t144442 : CertTree := (.advance 8 10 t178335)
theorem t144442_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,6,8,7,4] [] [] t144442 = true := by
  dsimp only [t144442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178335_ok]
  decide +kernel
def t144441 : CertTree := (.conflictDup 3 5 8 10)
theorem t144441_ok : checkTreeNode 11 72 11 [2,3,0,1,10,8,6,9,7,4] [] [] t144441 = true := by
  decide +kernel
def t144440 : CertTree := (.conflictDup 2 4 8 10)
theorem t144440_ok : checkTreeNode 11 72 11 [2,3,10,1,0,8,6,9,7,4] [] [] t144440 = true := by
  decide +kernel
def t144439 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144439_ok : checkTreeNode 11 72 11 [2,3,0,1,0,8,6,9,7,4] [10] [] t144439 = true := by
  decide +kernel
def t144438 : CertTree := (.advance 8 10 t178334)
theorem t144438_ok : checkTreeNode 11 72 11 [2,3,0,1,9,8,6,0,7,4] [] [] t144438 = true := by
  dsimp only [t144438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178334_ok]
  decide +kernel
def t144437 : CertTree := (.advance 8 10 t178333)
theorem t144437_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,6,10,7,4] [] [] t144437 = true := by
  dsimp only [t144437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178333_ok]
  decide +kernel
def t144436 : CertTree := (.advance 8 10 t178332)
theorem t144436_ok : checkTreeNode 11 72 11 [2,3,0,1,8,10,6,0,7,4] [] [] t144436 = true := by
  dsimp only [t144436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178332_ok]
  decide +kernel
def t144435 : CertTree := (.conflictDup 2 4 8 10)
theorem t144435_ok : checkTreeNode 11 72 11 [2,3,10,1,8,0,6,0,7,4] [] [] t144435 = true := by
  decide +kernel
def t144434 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144434_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,6,0,7,4] [10] [] t144434 = true := by
  decide +kernel
def t144433 : CertTree := (.branch false t178329 [(2,t178330),(5,t178331)])
theorem t144433_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,6,7,8,4] [] [] t144433 = true := by
  dsimp only [t144433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178329_ok,t178330_ok,t178331_ok]
  decide +kernel
def t144432 : CertTree := (.branch false t178326 [(2,t178327),(8,t178328)])
theorem t144432_ok : checkTreeNode 11 72 11 [2,3,0,1,9,8,6,7,0,4] [] [] t144432 = true := by
  dsimp only [t144432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178326_ok,t178327_ok,t178328_ok]
  decide +kernel
def t144431 : CertTree := (.branch false t178323 [(2,t178324),(5,t178325)])
theorem t144431_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,6,7,10,4] [] [] t144431 = true := by
  dsimp only [t144431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178323_ok,t178324_ok,t178325_ok]
  decide +kernel
def t144430 : CertTree := (.branch false t178320 [(2,t178321),(8,t178322)])
theorem t144430_ok : checkTreeNode 11 72 11 [2,3,0,1,8,10,6,7,0,4] [] [] t144430 = true := by
  dsimp only [t144430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178320_ok,t178321_ok,t178322_ok]
  decide +kernel
def t144429 : CertTree := (.conflictDup 1 3 6 8)
theorem t144429_ok : checkTreeNode 11 72 11 [2,3,10,1,8,0,6,7,0,4] [] [] t144429 = true := by
  decide +kernel
def t144428 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t144428_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,6,7,0,4] [10] [] t144428 = true := by
  decide +kernel
def t144427 : CertTree := (.conflictDup 4 6 7 9)
theorem t144427_ok : checkTreeNode 11 72 11 [2,3,0,1,10,7,6,9,8,4] [] [] t144427 = true := by
  decide +kernel
def t144426 : CertTree := (.conflictDup 0 3 6 8)
theorem t144426_ok : checkTreeNode 11 72 11 [2,3,10,1,0,7,6,9,8,4] [] [] t144426 = true := by
  decide +kernel
def t144425 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144425_ok : checkTreeNode 11 72 11 [2,3,0,1,0,7,6,9,8,4] [10] [] t144425 = true := by
  decide +kernel
def t144424 : CertTree := (.branch false t178317 [(2,t178318),(7,t178319)])
theorem t144424_ok : checkTreeNode 11 72 11 [2,3,0,1,9,7,6,0,8,4] [] [] t144424 = true := by
  dsimp only [t144424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178317_ok,t178318_ok,t178319_ok]
  decide +kernel
def t144423 : CertTree := (.branch false t178314 [(2,t178315),(8,t178316)])
theorem t144423_ok : checkTreeNode 11 72 11 [2,3,0,1,9,7,6,8,0,4] [] [] t144423 = true := by
  dsimp only [t144423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178314_ok,t178315_ok,t178316_ok]
  decide +kernel
def t144422 : CertTree := (.branch false t178311 [(2,t178312),(7,t178313)])
theorem t144422_ok : checkTreeNode 11 72 11 [2,3,0,1,8,7,6,0,10,4] [] [] t144422 = true := by
  dsimp only [t144422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178311_ok,t178312_ok,t178313_ok]
  decide +kernel
def t144421 : CertTree := (.conflictDup 3 6 6 8)
theorem t144421_ok : checkTreeNode 11 72 11 [2,3,0,1,8,7,6,10,0,4] [] [] t144421 = true := by
  decide +kernel
def t144420 : CertTree := (.conflictDup 1 3 5 7)
theorem t144420_ok : checkTreeNode 11 72 11 [2,3,10,1,8,7,6,0,0,4] [] [] t144420 = true := by
  decide +kernel
def t144419 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144419_ok : checkTreeNode 11 72 11 [2,3,0,1,8,7,6,0,0,4] [10] [] t144419 = true := by
  decide +kernel
def t144418 : CertTree := (.branch false t178308 [(2,t178309),(5,t178310)])
theorem t144418_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,6,10,9,4] [] [] t144418 = true := by
  dsimp only [t144418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178308_ok,t178309_ok,t178310_ok]
  decide +kernel
def t144417 : CertTree := (.branch false t178305 [(2,t178306),(7,t178307)])
theorem t144417_ok : checkTreeNode 11 72 11 [2,3,0,1,7,10,6,0,9,4] [] [] t144417 = true := by
  dsimp only [t144417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178305_ok,t178306_ok,t178307_ok]
  decide +kernel
def t144416 : CertTree := (.conflictDup 1 3 8 10)
theorem t144416_ok : checkTreeNode 11 72 11 [2,3,10,1,7,0,6,0,9,4] [] [] t144416 = true := by
  decide +kernel
def t144415 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144415_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,6,0,9,4] [10] [] t144415 = true := by
  decide +kernel
def t144414 : CertTree := (.branch false t178302 [(2,t178303),(5,t178304)])
theorem t144414_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,6,9,10,4] [] [] t144414 = true := by
  dsimp only [t144414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178302_ok,t178303_ok,t178304_ok]
  decide +kernel
def t144413 : CertTree := (.branch false t178299 [(2,t178300),(8,t178301)])
theorem t144413_ok : checkTreeNode 11 72 11 [2,3,0,1,7,10,6,9,0,4] [] [] t144413 = true := by
  dsimp only [t144413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178299_ok,t178300_ok,t178301_ok]
  decide +kernel
def t144412 : CertTree := (.conflictDup 0 3 6 8)
theorem t144412_ok : checkTreeNode 11 72 11 [2,3,10,1,7,0,6,9,0,4] [] [] t144412 = true := by
  decide +kernel
def t144411 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t144411_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,6,9,0,4] [10] [] t144411 = true := by
  decide +kernel
def t144410 : CertTree := (.branch false t178296 [(2,t178297),(7,t178298)])
theorem t144410_ok : checkTreeNode 11 72 11 [2,3,0,1,7,9,6,0,10,4] [] [] t144410 = true := by
  dsimp only [t144410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178296_ok,t178297_ok,t178298_ok]
  decide +kernel
def t144409 : CertTree := (.conflictDup 4 6 6 8)
theorem t144409_ok : checkTreeNode 11 72 11 [2,3,0,1,7,9,6,10,0,4] [] [] t144409 = true := by
  decide +kernel
def t144408 : CertTree := (.conflictDup 0 3 5 7)
theorem t144408_ok : checkTreeNode 11 72 11 [2,3,10,1,7,9,6,0,0,4] [] [] t144408 = true := by
  decide +kernel
def t144407 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144407_ok : checkTreeNode 11 72 11 [2,3,0,1,7,9,6,0,0,4] [10] [] t144407 = true := by
  decide +kernel
def t144406 : CertTree := (.conflictDup 3 5 8 10)
theorem t144406_ok : checkTreeNode 11 72 11 [2,3,0,1,10,6,8,9,7,4] [] [] t144406 = true := by
  decide +kernel
def t144405 : CertTree := (.conflictDup 2 4 8 10)
theorem t144405_ok : checkTreeNode 11 72 11 [2,3,10,1,0,6,8,9,7,4] [] [] t144405 = true := by
  decide +kernel
def t144404 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144404_ok : checkTreeNode 11 72 11 [2,3,0,1,0,6,8,9,7,4] [10] [] t144404 = true := by
  decide +kernel
def t144403 : CertTree := (.advance 8 10 t178295)
theorem t144403_ok : checkTreeNode 11 72 11 [2,3,0,1,9,6,8,0,7,4] [] [] t144403 = true := by
  dsimp only [t144403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178295_ok]
  decide +kernel
def t144402 : CertTree := (.advance 8 10 t178294)
theorem t144402_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,0,10,7,4] [] [] t144402 = true := by
  dsimp only [t144402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178294_ok]
  decide +kernel
def t144401 : CertTree := (.advance 8 10 t178293)
theorem t144401_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,10,0,7,4] [] [] t144401 = true := by
  dsimp only [t144401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178293_ok]
  decide +kernel
def t144400 : CertTree := (.conflictDup 2 4 8 10)
theorem t144400_ok : checkTreeNode 11 72 11 [2,3,10,1,8,6,0,0,7,4] [] [] t144400 = true := by
  decide +kernel
def t144399 : CertTree := (.dual 5 [(1,p 0x1544739839ca24418818c2),(1,p 0x2239ce)] [])
theorem t144399_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,0,0,7,4] [10] [] t144399 = true := by
  decide +kernel
def t144398 : CertTree := (.conflictDup 4 6 7 9)
theorem t144398_ok : checkTreeNode 11 72 11 [2,3,0,1,10,6,8,7,9,4] [] [] t144398 = true := by
  decide +kernel
def t144397 : CertTree := (.conflictDup 1 3 8 10)
theorem t144397_ok : checkTreeNode 11 72 11 [2,3,10,1,0,6,8,7,9,4] [] [] t144397 = true := by
  decide +kernel
def t144396 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144396_ok : checkTreeNode 11 72 11 [2,3,0,1,0,6,8,7,9,4] [10] [] t144396 = true := by
  decide +kernel
def t144395 : CertTree := (.conflictDup 4 6 8 10)
theorem t144395_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,0,7,10,4] [] [] t144395 = true := by
  decide +kernel
def t144394 : CertTree := (.branch false t178290 [(2,t178291),(8,t178292)])
theorem t144394_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,10,7,0,4] [] [] t144394 = true := by
  dsimp only [t144394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178290_ok,t178291_ok,t178292_ok]
  decide +kernel
def t144393 : CertTree := (.conflictDup 1 4 4 6)
theorem t144393_ok : checkTreeNode 11 72 11 [2,3,10,1,8,6,0,7,0,4] [] [] t144393 = true := by
  decide +kernel
def t144392 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144392_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,0,7,0,4] [10] [] t144392 = true := by
  decide +kernel
def t144391 : CertTree := (.conflictDup 3 6 7 9)
theorem t144391_ok : checkTreeNode 11 72 11 [2,3,0,1,10,6,7,9,8,4] [] [] t144391 = true := by
  decide +kernel
def t144390 : CertTree := (.conflictDup 0 4 6 8)
theorem t144390_ok : checkTreeNode 11 72 11 [2,3,10,1,0,6,7,9,8,4] [] [] t144390 = true := by
  decide +kernel
def t144389 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144389_ok : checkTreeNode 11 72 11 [2,3,0,1,0,6,7,9,8,4] [10] [] t144389 = true := by
  decide +kernel
def t144388 : CertTree := (.branch false t178287 [(2,t178288),(7,t178289)])
theorem t144388_ok : checkTreeNode 11 72 11 [2,3,0,1,9,6,7,0,8,4] [] [] t144388 = true := by
  dsimp only [t144388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178287_ok,t178288_ok,t178289_ok]
  decide +kernel
def t144387 : CertTree := (.conflictDup 4 6 8 10)
theorem t144387_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,7,0,10,4] [] [] t144387 = true := by
  decide +kernel
def t144386 : CertTree := (.branch false t178284 [(2,t178285),(8,t178286)])
theorem t144386_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,7,10,0,4] [] [] t144386 = true := by
  dsimp only [t144386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178284_ok,t178285_ok,t178286_ok]
  decide +kernel
def t144385 : CertTree := (.conflictDup 1 3 5 7)
theorem t144385_ok : checkTreeNode 11 72 11 [2,3,10,1,8,6,7,0,0,4] [] [] t144385 = true := by
  decide +kernel
def t144384 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144384_ok : checkTreeNode 11 72 11 [2,3,0,1,8,6,7,0,0,4] [10] [] t144384 = true := by
  decide +kernel
def t144383 : CertTree := (.conflictDup 3 6 8 10)
theorem t144383_ok : checkTreeNode 11 72 11 [2,3,0,1,7,6,0,9,10,4] [] [] t144383 = true := by
  decide +kernel
def t144382 : CertTree := (.branch false t178281 [(2,t178282),(8,t178283)])
theorem t144382_ok : checkTreeNode 11 72 11 [2,3,0,1,7,6,10,9,0,4] [] [] t144382 = true := by
  dsimp only [t144382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178281_ok,t178282_ok,t178283_ok]
  decide +kernel
def t144381 : CertTree := (.conflictDup 1 3 4 6)
theorem t144381_ok : checkTreeNode 11 72 11 [2,3,10,1,7,6,0,9,0,4] [] [] t144381 = true := by
  decide +kernel
def t144380 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144380_ok : checkTreeNode 11 72 11 [2,3,0,1,7,6,0,9,0,4] [10] [] t144380 = true := by
  decide +kernel
def t144379 : CertTree := (.conflictDup 3 6 8 10)
theorem t144379_ok : checkTreeNode 11 72 11 [2,3,0,1,7,6,9,0,10,4] [] [] t144379 = true := by
  decide +kernel
def t144378 : CertTree := (.dual 12 [(1,p 0xa94940a49c4a4c34618830c2)] [])
theorem t144378_ok : checkTreeNode 11 72 11 [2,3,0,1,7,6,9,10,0,4] [] [] t144378 = true := by
  decide +kernel
def t144377 : CertTree := (.conflictDup 0 3 5 7)
theorem t144377_ok : checkTreeNode 11 72 11 [2,3,10,1,7,6,9,0,0,4] [] [] t144377 = true := by
  decide +kernel
def t144376 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144376_ok : checkTreeNode 11 72 11 [2,3,0,1,7,6,9,0,0,4] [10] [] t144376 = true := by
  decide +kernel
def t105135 : CertTree := (.conflictDup 5 7 7 9)
theorem t105135_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,6,8,7,4] [] [] t105135 = true := by
  decide +kernel
def t105134 : CertTree := (.advance 3 5 t144442)
theorem t105134_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,6,8,7,4] [] [] t105134 = true := by
  dsimp only [t105134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144442_ok]
  decide +kernel
def t105133 : CertTree := (.conflictDup 0 4 7 9)
theorem t105133_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,6,8,7,4] [] [] t105133 = true := by
  decide +kernel
def t105132 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105132_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,6,8,7,4] [9] [] t105132 = true := by
  decide +kernel
def t105131 : CertTree := (.branch false t144439 [(2,t144440),(4,t144441)])
theorem t105131_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,6,9,7,4] [] [] t105131 = true := by
  dsimp only [t105131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144439_ok,t144440_ok,t144441_ok]
  decide +kernel
def t105130 : CertTree := (.advance 3 5 t144438)
theorem t105130_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,6,0,7,4] [] [] t105130 = true := by
  dsimp only [t105130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144438_ok]
  decide +kernel
def t105129 : CertTree := (.conflictDup 0 3 5 7)
theorem t105129_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,6,0,7,4] [] [] t105129 = true := by
  decide +kernel
def t105128 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t105128_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,6,0,7,4] [9] [] t105128 = true := by
  decide +kernel
def t105127 : CertTree := (.branch false t144434 [(2,t144435),(5,t144436),(7,t144437)])
theorem t105127_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,6,0,7,4] [] [] t105127 = true := by
  dsimp only [t105127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144434_ok,t144435_ok,t144436_ok,t144437_ok]
  decide +kernel
def t105126 : CertTree := (.conflictDup 5 7 7 9)
theorem t105126_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,6,7,8,4] [] [] t105126 = true := by
  decide +kernel
def t105125 : CertTree := (.advance 3 5 t144433)
theorem t105125_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,6,7,8,4] [] [] t105125 = true := by
  dsimp only [t105125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144433_ok]
  decide +kernel
def t105124 : CertTree := (.conflictDup 1 3 8 10)
theorem t105124_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,6,7,8,4] [] [] t105124 = true := by
  decide +kernel
def t105123 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105123_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,6,7,8,4] [9] [] t105123 = true := by
  decide +kernel
def t105122 : CertTree := (.conflictDup 6 8 8 10)
theorem t105122_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,6,7,9,4] [] [] t105122 = true := by
  decide +kernel
def t105121 : CertTree := (.advance 3 5 t144432)
theorem t105121_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,6,7,0,4] [] [] t105121 = true := by
  dsimp only [t105121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144432_ok]
  decide +kernel
def t105120 : CertTree := (.conflictDup 1 4 6 8)
theorem t105120_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,6,7,0,4] [] [] t105120 = true := by
  decide +kernel
def t105119 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105119_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,6,7,0,4] [9] [] t105119 = true := by
  decide +kernel
def t105118 : CertTree := (.branch false t144428 [(2,t144429),(5,t144430),(8,t144431)])
theorem t105118_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,6,7,0,4] [] [] t105118 = true := by
  dsimp only [t105118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144428_ok,t144429_ok,t144430_ok,t144431_ok]
  decide +kernel
def t105117 : CertTree := (.branch false t144425 [(2,t144426),(4,t144427)])
theorem t105117_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,6,9,8,4] [] [] t105117 = true := by
  dsimp only [t105117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144425_ok,t144426_ok,t144427_ok]
  decide +kernel
def t105116 : CertTree := (.advance 3 5 t144424)
theorem t105116_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,6,0,8,4] [] [] t105116 = true := by
  dsimp only [t105116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144424_ok]
  decide +kernel
def t105115 : CertTree := (.conflictDup 1 3 8 10)
theorem t105115_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,6,0,8,4] [] [] t105115 = true := by
  decide +kernel
def t105114 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t105114_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,6,0,8,4] [9] [] t105114 = true := by
  decide +kernel
def t105113 : CertTree := (.conflictDup 5 7 8 10)
theorem t105113_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,6,8,9,4] [] [] t105113 = true := by
  decide +kernel
def t105112 : CertTree := (.advance 3 5 t144423)
theorem t105112_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,6,8,0,4] [] [] t105112 = true := by
  dsimp only [t105112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144423_ok]
  decide +kernel
def t105111 : CertTree := (.conflictDup 0 3 6 8)
theorem t105111_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,6,8,0,4] [] [] t105111 = true := by
  decide +kernel
def t105110 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105110_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,6,8,0,4] [9] [] t105110 = true := by
  decide +kernel
def t105109 : CertTree := (.branch false t144419 [(2,t144420),(7,t144421),(8,t144422)])
theorem t105109_ok : checkTreeNode 11 72 10 [2,3,0,1,8,7,6,0,0,4] [] [] t105109 = true := by
  dsimp only [t105109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144419_ok,t144420_ok,t144421_ok,t144422_ok]
  decide +kernel
def t105108 : CertTree := (.branch false t144415 [(2,t144416),(5,t144417),(7,t144418)])
theorem t105108_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,6,0,9,4] [] [] t105108 = true := by
  dsimp only [t105108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144415_ok,t144416_ok,t144417_ok,t144418_ok]
  decide +kernel
def t105107 : CertTree := (.branch false t144411 [(2,t144412),(5,t144413),(8,t144414)])
theorem t105107_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,6,9,0,4] [] [] t105107 = true := by
  dsimp only [t105107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144411_ok,t144412_ok,t144413_ok,t144414_ok]
  decide +kernel
def t105106 : CertTree := (.branch false t144407 [(2,t144408),(7,t144409),(8,t144410)])
theorem t105106_ok : checkTreeNode 11 72 10 [2,3,0,1,7,9,6,0,0,4] [] [] t105106 = true := by
  dsimp only [t105106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144407_ok,t144408_ok,t144409_ok,t144410_ok]
  decide +kernel
def t105105 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t105105_ok : checkTreeNode 11 72 10 [2,3,9,1,7,0,6,0,0,4] [] [] t105105 = true := by
  decide +kernel
def t105104 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t105104_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,6,0,0,4] [9] [] t105104 = true := by
  decide +kernel
def t105103 : CertTree := (.conflictDup 5 7 7 9)
theorem t105103_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,9,8,7,4] [] [] t105103 = true := by
  decide +kernel
def t105102 : CertTree := (.conflictDup 4 6 7 9)
theorem t105102_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,0,8,7,4] [] [] t105102 = true := by
  decide +kernel
def t105101 : CertTree := (.conflictDup 0 4 7 9)
theorem t105101_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,0,8,7,4] [] [] t105101 = true := by
  decide +kernel
def t105100 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t105100_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,0,8,7,4] [9] [] t105100 = true := by
  decide +kernel
def t105099 : CertTree := (.branch false t144404 [(2,t144405),(4,t144406)])
theorem t105099_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,8,9,7,4] [] [] t105099 = true := by
  dsimp only [t105099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144404_ok,t144405_ok,t144406_ok]
  decide +kernel
def t105098 : CertTree := (.advance 3 5 t144403)
theorem t105098_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,8,0,7,4] [] [] t105098 = true := by
  dsimp only [t105098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144403_ok]
  decide +kernel
def t105097 : CertTree := (.conflictDup 0 3 5 7)
theorem t105097_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,8,0,7,4] [] [] t105097 = true := by
  decide +kernel
def t105096 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t105096_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,8,0,7,4] [9] [] t105096 = true := by
  decide +kernel
def t105095 : CertTree := (.branch false t144399 [(2,t144400),(6,t144401),(7,t144402)])
theorem t105095_ok : checkTreeNode 11 72 10 [2,3,0,1,8,6,0,0,7,4] [] [] t105095 = true := by
  dsimp only [t105095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144399_ok,t144400_ok,t144401_ok,t144402_ok]
  decide +kernel
def t105094 : CertTree := (.conflictDup 5 7 7 9)
theorem t105094_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,9,7,8,4] [] [] t105094 = true := by
  decide +kernel
def t105093 : CertTree := (.conflictDup 4 6 7 9)
theorem t105093_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,0,7,8,4] [] [] t105093 = true := by
  decide +kernel
def t105092 : CertTree := (.conflictDup 1 3 8 10)
theorem t105092_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,0,7,8,4] [] [] t105092 = true := by
  decide +kernel
def t105091 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t105091_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,0,7,8,4] [9] [] t105091 = true := by
  decide +kernel
def t105090 : CertTree := (.branch false t144396 [(2,t144397),(4,t144398)])
theorem t105090_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,8,7,9,4] [] [] t105090 = true := by
  dsimp only [t105090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144396_ok,t144397_ok,t144398_ok]
  decide +kernel
def t105089 : CertTree := (.conflictDup 4 6 6 8)
theorem t105089_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,8,7,0,4] [] [] t105089 = true := by
  decide +kernel
def t105088 : CertTree := (.conflictDup 0 4 6 8)
theorem t105088_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,8,7,0,4] [] [] t105088 = true := by
  decide +kernel
def t105087 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105087_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,8,7,0,4] [9] [] t105087 = true := by
  decide +kernel
def t105086 : CertTree := (.branch false t144392 [(2,t144393),(6,t144394),(8,t144395)])
theorem t105086_ok : checkTreeNode 11 72 10 [2,3,0,1,8,6,0,7,0,4] [] [] t105086 = true := by
  dsimp only [t105086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144392_ok,t144393_ok,t144394_ok,t144395_ok]
  decide +kernel
def t105085 : CertTree := (.branch false t144389 [(2,t144390),(4,t144391)])
theorem t105085_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,7,9,8,4] [] [] t105085 = true := by
  dsimp only [t105085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144389_ok,t144390_ok,t144391_ok]
  decide +kernel
def t105084 : CertTree := (.advance 3 5 t144388)
theorem t105084_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,7,0,8,4] [] [] t105084 = true := by
  dsimp only [t105084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144388_ok]
  decide +kernel
def t105083 : CertTree := (.conflictDup 1 3 8 10)
theorem t105083_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,7,0,8,4] [] [] t105083 = true := by
  decide +kernel
def t105082 : CertTree := (.dual 5 [(1,p 0x2a420e21061e314824418818c2)] [])
theorem t105082_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,7,0,8,4] [9] [] t105082 = true := by
  decide +kernel
def t105081 : CertTree := (.conflictDup 5 7 8 10)
theorem t105081_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,7,8,9,4] [] [] t105081 = true := by
  decide +kernel
def t105080 : CertTree := (.conflictDup 4 6 6 8)
theorem t105080_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,7,8,0,4] [] [] t105080 = true := by
  decide +kernel
def t105079 : CertTree := (.conflictDup 0 4 6 8)
theorem t105079_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,7,8,0,4] [] [] t105079 = true := by
  decide +kernel
def t105078 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105078_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,7,8,0,4] [9] [] t105078 = true := by
  decide +kernel
def t105077 : CertTree := (.branch false t144384 [(2,t144385),(7,t144386),(8,t144387)])
theorem t105077_ok : checkTreeNode 11 72 10 [2,3,0,1,8,6,7,0,0,4] [] [] t105077 = true := by
  dsimp only [t105077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144384_ok,t144385_ok,t144386_ok,t144387_ok]
  decide +kernel
def t105076 : CertTree := (.conflictDup 4 6 8 10)
theorem t105076_ok : checkTreeNode 11 72 10 [2,3,0,1,7,6,0,0,9,4] [] [] t105076 = true := by
  decide +kernel
def t105075 : CertTree := (.branch false t144380 [(2,t144381),(6,t144382),(8,t144383)])
theorem t105075_ok : checkTreeNode 11 72 10 [2,3,0,1,7,6,0,9,0,4] [] [] t105075 = true := by
  dsimp only [t105075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144380_ok,t144381_ok,t144382_ok,t144383_ok]
  decide +kernel
def t105074 : CertTree := (.branch false t144376 [(2,t144377),(7,t144378),(8,t144379)])
theorem t105074_ok : checkTreeNode 11 72 10 [2,3,0,1,7,6,9,0,0,4] [] [] t105074 = true := by
  dsimp only [t105074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144376_ok,t144377_ok,t144378_ok,t144379_ok]
  decide +kernel
def t105073 : CertTree := (.conflictDup 1 4 4 6)
theorem t105073_ok : checkTreeNode 11 72 10 [2,3,9,1,7,6,0,0,0,4] [] [] t105073 = true := by
  decide +kernel
def t105072 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t105072_ok : checkTreeNode 11 72 10 [2,3,0,1,7,6,0,0,0,4] [9] [] t105072 = true := by
  decide +kernel
def t66106 : CertTree := (.branch false t105132 [(2,t105133),(4,t105134),(5,t105135)])
theorem t66106_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,6,8,7,4] [] [] t66106 = true := by
  dsimp only [t66106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105132_ok,t105133_ok,t105134_ok,t105135_ok]
  decide +kernel
def t66105 : CertTree := (.branch false t105128 [(2,t105129),(4,t105130),(7,t105131)])
theorem t66105_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,6,0,7,4] [] [] t66105 = true := by
  dsimp only [t66105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105128_ok,t105129_ok,t105130_ok,t105131_ok]
  decide +kernel
def t66104 : CertTree := (.advance 3 5 t105127)
theorem t66104_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,6,0,7,4] [] [] t66104 = true := by
  dsimp only [t66104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105127_ok]
  decide +kernel
def t66103 : CertTree := (.conflictDup 1 3 8 10)
theorem t66103_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,6,0,7,4] [] [] t66103 = true := by
  decide +kernel
def t66102 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t66102_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,6,0,7,4] [8] [] t66102 = true := by
  decide +kernel
def t66101 : CertTree := (.branch false t105123 [(2,t105124),(4,t105125),(5,t105126)])
theorem t66101_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,6,7,8,4] [] [] t66101 = true := by
  dsimp only [t66101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105123_ok,t105124_ok,t105125_ok,t105126_ok]
  decide +kernel
def t66100 : CertTree := (.branch false t105119 [(2,t105120),(4,t105121),(8,t105122)])
theorem t66100_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,6,7,0,4] [] [] t66100 = true := by
  dsimp only [t66100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105119_ok,t105120_ok,t105121_ok,t105122_ok]
  decide +kernel
def t66099 : CertTree := (.advance 3 5 t105118)
theorem t66099_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,6,7,0,4] [] [] t66099 = true := by
  dsimp only [t66099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105118_ok]
  decide +kernel
def t66098 : CertTree := (.conflictDup 0 3 6 8)
theorem t66098_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,6,7,0,4] [] [] t66098 = true := by
  decide +kernel
def t66097 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66097_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,6,7,0,4] [8] [] t66097 = true := by
  decide +kernel
def t66096 : CertTree := (.branch false t105114 [(2,t105115),(4,t105116),(7,t105117)])
theorem t66096_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,6,0,8,4] [] [] t66096 = true := by
  dsimp only [t66096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105114_ok,t105115_ok,t105116_ok,t105117_ok]
  decide +kernel
def t66095 : CertTree := (.branch false t105110 [(2,t105111),(4,t105112),(8,t105113)])
theorem t66095_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,6,8,0,4] [] [] t66095 = true := by
  dsimp only [t66095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105110_ok,t105111_ok,t105112_ok,t105113_ok]
  decide +kernel
def t66094 : CertTree := (.advance 3 5 t105109)
theorem t66094_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,6,0,0,4] [] [] t66094 = true := by
  dsimp only [t66094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105109_ok]
  decide +kernel
def t66093 : CertTree := (.conflictDup 0 3 5 7)
theorem t66093_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,6,0,0,4] [] [] t66093 = true := by
  decide +kernel
def t66092 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t66092_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,6,0,0,4] [8] [] t66092 = true := by
  decide +kernel
def t66091 : CertTree := (.branch false t105104 [(2,t105105),(5,t105106),(7,t105107),(8,t105108)])
theorem t66091_ok : checkTreeNode 11 72 9 [2,3,0,1,7,0,6,0,0,4] [] [] t66091 = true := by
  dsimp only [t66091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105104_ok,t105105_ok,t105106_ok,t105107_ok,t105108_ok]
  decide +kernel
def t66090 : CertTree := (.branch false t105100 [(2,t105101),(4,t105102),(6,t105103)])
theorem t66090_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,8,7,4] [] [] t66090 = true := by
  dsimp only [t66090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105100_ok,t105101_ok,t105102_ok,t105103_ok]
  decide +kernel
def t66089 : CertTree := (.branch false t105096 [(2,t105097),(4,t105098),(7,t105099)])
theorem t66089_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,8,0,7,4] [] [] t66089 = true := by
  dsimp only [t66089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105096_ok,t105097_ok,t105098_ok,t105099_ok]
  decide +kernel
def t66088 : CertTree := (.advance 3 5 t105095)
theorem t66088_ok : checkTreeNode 11 72 9 [2,3,0,1,8,6,0,0,7,4] [] [] t66088 = true := by
  dsimp only [t66088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105095_ok]
  decide +kernel
def t66087 : CertTree := (.conflictDup 1 3 8 10)
theorem t66087_ok : checkTreeNode 11 72 9 [2,3,8,1,0,6,0,0,7,4] [] [] t66087 = true := by
  decide +kernel
def t66086 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t66086_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,0,7,4] [8] [] t66086 = true := by
  decide +kernel
def t66085 : CertTree := (.branch false t105091 [(2,t105092),(4,t105093),(6,t105094)])
theorem t66085_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,7,8,4] [] [] t66085 = true := by
  dsimp only [t66085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105091_ok,t105092_ok,t105093_ok,t105094_ok]
  decide +kernel
def t66084 : CertTree := (.branch false t105087 [(2,t105088),(4,t105089),(8,t105090)])
theorem t66084_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,8,7,0,4] [] [] t66084 = true := by
  dsimp only [t66084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105087_ok,t105088_ok,t105089_ok,t105090_ok]
  decide +kernel
def t66083 : CertTree := (.advance 3 5 t105086)
theorem t66083_ok : checkTreeNode 11 72 9 [2,3,0,1,8,6,0,7,0,4] [] [] t66083 = true := by
  dsimp only [t66083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105086_ok]
  decide +kernel
def t66082 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66082_ok : checkTreeNode 11 72 9 [2,3,8,1,0,6,0,7,0,4] [] [] t66082 = true := by
  decide +kernel
def t66081 : CertTree := (.dual 11 [(1,p 0xa94941520e61e314824418820c2),(1,p 0xa94941120e61a314824418818c2),(1,p 0x94a4294a)] [])
theorem t66081_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,7,0,4] [8] [] t66081 = true := by
  decide +kernel
def t66080 : CertTree := (.branch false t105082 [(2,t105083),(4,t105084),(7,t105085)])
theorem t66080_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,7,0,8,4] [] [] t66080 = true := by
  dsimp only [t66080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105082_ok,t105083_ok,t105084_ok,t105085_ok]
  decide +kernel
def t66079 : CertTree := (.branch false t105078 [(2,t105079),(4,t105080),(8,t105081)])
theorem t66079_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,7,8,0,4] [] [] t66079 = true := by
  dsimp only [t66079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105078_ok,t105079_ok,t105080_ok,t105081_ok]
  decide +kernel
def t66078 : CertTree := (.advance 3 5 t105077)
theorem t66078_ok : checkTreeNode 11 72 9 [2,3,0,1,8,6,7,0,0,4] [] [] t66078 = true := by
  dsimp only [t66078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105077_ok]
  decide +kernel
def t66077 : CertTree := (.conflictDup 0 3 5 7)
theorem t66077_ok : checkTreeNode 11 72 9 [2,3,8,1,0,6,7,0,0,4] [] [] t66077 = true := by
  decide +kernel
def t66076 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t66076_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,7,0,0,4] [8] [] t66076 = true := by
  decide +kernel
def t66075 : CertTree := (.branch false t105072 [(2,t105073),(6,t105074),(7,t105075),(8,t105076)])
theorem t66075_ok : checkTreeNode 11 72 9 [2,3,0,1,7,6,0,0,0,4] [] [] t66075 = true := by
  dsimp only [t66075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105072_ok,t105073_ok,t105074_ok,t105075_ok,t105076_ok]
  decide +kernel
def t34945 : CertTree := (.branch false t66102 [(2,t66103),(4,t66104),(5,t66105),(7,t66106)])
theorem t34945_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,6,0,7,4] [] [] t34945 = true := by
  dsimp only [t34945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66102_ok,t66103_ok,t66104_ok,t66105_ok,t66106_ok]
  decide +kernel
def t34944 : CertTree := (.branch false t66097 [(2,t66098),(4,t66099),(5,t66100),(8,t66101)])
theorem t34944_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,6,7,0,4] [] [] t34944 = true := by
  dsimp only [t34944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66097_ok,t66098_ok,t66099_ok,t66100_ok,t66101_ok]
  decide +kernel
def t34943 : CertTree := (.branch false t66092 [(2,t66093),(4,t66094),(7,t66095),(8,t66096)])
theorem t34943_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,6,0,0,4] [] [] t34943 = true := by
  dsimp only [t34943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66092_ok,t66093_ok,t66094_ok,t66095_ok,t66096_ok]
  decide +kernel
def t34942 : CertTree := (.advance 3 5 t66091)
theorem t34942_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,6,0,0,4] [] [] t34942 = true := by
  dsimp only [t34942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66091_ok]
  decide +kernel
def t34941 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t34941_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,6,0,0,4] [] [] t34941 = true := by
  decide +kernel
def t34940 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t34940_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,6,0,0,4] [7] [] t34940 = true := by
  decide +kernel
def t34939 : CertTree := (.branch false t66086 [(2,t66087),(4,t66088),(6,t66089),(7,t66090)])
theorem t34939_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,0,7,4] [] [] t34939 = true := by
  dsimp only [t34939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66086_ok,t66087_ok,t66088_ok,t66089_ok,t66090_ok]
  decide +kernel
def t34938 : CertTree := (.branch false t66081 [(2,t66082),(4,t66083),(6,t66084),(8,t66085)])
theorem t34938_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,7,0,4] [] [] t34938 = true := by
  dsimp only [t34938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66081_ok,t66082_ok,t66083_ok,t66084_ok,t66085_ok]
  decide +kernel
def t34937 : CertTree := (.branch false t66076 [(2,t66077),(4,t66078),(7,t66079),(8,t66080)])
theorem t34937_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,7,0,0,4] [] [] t34937 = true := by
  dsimp only [t34937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66076_ok,t66077_ok,t66078_ok,t66079_ok,t66080_ok]
  decide +kernel
def t34936 : CertTree := (.advance 3 5 t66075)
theorem t34936_ok : checkTreeNode 11 72 8 [2,3,0,1,7,6,0,0,0,4] [] [] t34936 = true := by
  dsimp only [t34936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66075_ok]
  decide +kernel
def t34935 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34935_ok : checkTreeNode 11 72 8 [2,3,7,1,0,6,0,0,0,4] [] [] t34935 = true := by
  decide +kernel
def t34934 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t34934_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,0,0,4] [7] [] t34934 = true := by
  decide +kernel
def t15559 : CertTree := (.branch false t34940 [(2,t34941),(4,t34942),(5,t34943),(7,t34944),(8,t34945)])
theorem t15559_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,6,0,0,4] [] [] t15559 = true := by
  dsimp only [t15559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34940_ok,t34941_ok,t34942_ok,t34943_ok,t34944_ok,t34945_ok]
  decide +kernel
def t15558 : CertTree := (.branch false t34934 [(2,t34935),(4,t34936),(6,t34937),(7,t34938),(8,t34939)])
theorem t15558_ok : checkTreeNode 11 72 7 [2,3,0,1,0,6,0,0,0,4] [] [] t15558 = true := by
  dsimp only [t15558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34934_ok,t34935_ok,t34936_ok,t34937_ok,t34938_ok,t34939_ok]
  decide +kernel
end Pure11L72
