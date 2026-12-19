import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228671 : CertTree := (.conflictDup 2 4 6 10)
theorem t228671_ok : checkTreeNode 11 72 17 [1,5,16,9,2,13,8,10,4,3] [12] [] t228671 = true := by
  decide +kernel
def t228670 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228670_ok : checkTreeNode 11 72 17 [1,5,0,9,2,13,8,10,4,3] [16,12] [] t228670 = true := by
  decide +kernel
def t228669 : CertTree := (.conflictDup 2 4 6 9)
theorem t228669_ok : checkTreeNode 11 72 17 [1,5,16,8,2,12,9,11,4,3] [13] [] t228669 = true := by
  decide +kernel
def t228668 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228668_ok : checkTreeNode 11 72 17 [1,5,0,8,2,12,9,11,4,3] [16,13] [] t228668 = true := by
  decide +kernel
def t228667 : CertTree := (.conflictDup 3 5 7 10)
theorem t228667_ok : checkTreeNode 11 72 17 [1,5,8,16,2,10,9,11,4,3] [] [] t228667 = true := by
  decide +kernel
def t228666 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228666_ok : checkTreeNode 11 72 17 [1,5,8,0,2,10,9,11,4,3] [16] [] t228666 = true := by
  decide +kernel
def t226166 : CertTree := (.branch false t228670 [(2,t228671)])
theorem t226166_ok : checkTreeNode 11 72 16 [1,5,0,9,2,13,8,10,4,3] [12] [] t226166 = true := by
  dsimp only [t226166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228670_ok,t228671_ok]
  decide +kernel
def t226165 : CertTree := (.conflictDup 2 4 6 10)
theorem t226165_ok : checkTreeNode 11 72 16 [1,5,15,12,2,8,11,9,4,3] [] [] t226165 = true := by
  decide +kernel
def t226164 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226164_ok : checkTreeNode 11 72 16 [1,5,0,12,2,8,11,9,4,3] [15] [] t226164 = true := by
  decide +kernel
def t226163 : CertTree := (.conflictDup 1 3 6 8)
theorem t226163_ok : checkTreeNode 11 72 16 [1,5,15,8,2,12,11,9,4,3] [] [] t226163 = true := by
  decide +kernel
def t226162 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226162_ok : checkTreeNode 11 72 16 [1,5,0,8,2,12,11,9,4,3] [15] [] t226162 = true := by
  decide +kernel
def t226161 : CertTree := (.branch false t228668 [(2,t228669)])
theorem t226161_ok : checkTreeNode 11 72 16 [1,5,0,8,2,12,9,11,4,3] [13] [] t226161 = true := by
  dsimp only [t226161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228668_ok,t228669_ok]
  decide +kernel
def t226160 : CertTree := (.branch false t228666 [(3,t228667)])
theorem t226160_ok : checkTreeNode 11 72 16 [1,5,8,0,2,10,9,11,4,3] [] [] t226160 = true := by
  dsimp only [t226160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228666_ok,t228667_ok]
  decide +kernel
def t221084 : CertTree := (.conflictDup 3 6 7 10)
theorem t221084_ok : checkTreeNode 11 72 15 [1,5,0,10,2,9,8,14,4,3] [13] [] t221084 = true := by
  decide +kernel
def t221083 : CertTree := (.conflictDup 1 3 4 7)
theorem t221083_ok : checkTreeNode 11 72 15 [1,5,14,10,2,9,8,0,4,3] [13] [] t221083 = true := by
  decide +kernel
def t221082 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221082_ok : checkTreeNode 11 72 15 [1,5,0,10,2,9,8,0,4,3] [14,13] [] t221082 = true := by
  decide +kernel
def t221081 : CertTree := (.advance 4 6 t226166)
theorem t221081_ok : checkTreeNode 11 72 15 [1,5,0,9,2,13,8,10,4,3] [12] [] t221081 = true := by
  dsimp only [t221081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226166_ok]
  decide +kernel
def t221080 : CertTree := (.conflictDup 3 6 7 10)
theorem t221080_ok : checkTreeNode 11 72 15 [1,5,0,9,2,10,8,14,4,3] [13] [] t221080 = true := by
  decide +kernel
def t221079 : CertTree := (.conflictDup 0 3 4 7)
theorem t221079_ok : checkTreeNode 11 72 15 [1,5,14,9,2,10,8,0,4,3] [13] [] t221079 = true := by
  decide +kernel
def t221078 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221078_ok : checkTreeNode 11 72 15 [1,5,0,9,2,10,8,0,4,3] [14,13] [] t221078 = true := by
  decide +kernel
def t221077 : CertTree := (.branch false t226164 [(2,t226165)])
theorem t221077_ok : checkTreeNode 11 72 15 [1,5,0,12,2,8,11,9,4,3] [] [] t221077 = true := by
  dsimp only [t221077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226164_ok,t226165_ok]
  decide +kernel
def t221076 : CertTree := (.conflictDup 3 5 7 10)
theorem t221076_ok : checkTreeNode 11 72 15 [1,5,12,14,2,8,11,9,4,3] [] [] t221076 = true := by
  decide +kernel
def t221075 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t221075_ok : checkTreeNode 11 72 15 [1,5,12,0,2,8,11,9,4,3] [14] [] t221075 = true := by
  decide +kernel
def t221074 : CertTree := (.branch false t226162 [(2,t226163)])
theorem t221074_ok : checkTreeNode 11 72 15 [1,5,0,8,2,12,11,9,4,3] [] [] t221074 = true := by
  dsimp only [t221074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226162_ok,t226163_ok]
  decide +kernel
def t221073 : CertTree := (.advance 7 9 t226161)
theorem t221073_ok : checkTreeNode 11 72 15 [1,5,0,8,2,12,9,11,4,3] [13] [] t221073 = true := by
  dsimp only [t221073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226161_ok]
  decide +kernel
def t221072 : CertTree := (.conflictDup 1 3 7 10)
theorem t221072_ok : checkTreeNode 11 72 15 [1,5,14,8,2,13,9,12,4,3] [11] [] t221072 = true := by
  decide +kernel
def t221071 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221071_ok : checkTreeNode 11 72 15 [1,5,0,8,2,13,9,12,4,3] [14,11] [] t221071 = true := by
  decide +kernel
def t221070 : CertTree := (.conflictDup 0 3 7 10)
theorem t221070_ok : checkTreeNode 11 72 15 [1,5,14,8,2,9,12,13,4,3] [] [] t221070 = true := by
  decide +kernel
def t221069 : CertTree := (.dual 1 [] [])
theorem t221069_ok : checkTreeNode 11 72 15 [1,5,0,8,2,9,12,13,4,3] [14] [] t221069 = true := by
  decide +kernel
def t221068 : CertTree := (.advance 7 9 t226160)
theorem t221068_ok : checkTreeNode 11 72 15 [1,5,8,0,2,10,9,11,4,3] [] [] t221068 = true := by
  dsimp only [t221068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226160_ok]
  decide +kernel
def t209386 : CertTree := (.conflictDup 3 5 7 10)
theorem t209386_ok : checkTreeNode 11 72 14 [1,5,0,13,2,9,10,8,4,3] [] [] t209386 = true := by
  decide +kernel
def t209385 : CertTree := (.conflictDup 1 3 6 8)
theorem t209385_ok : checkTreeNode 11 72 14 [1,5,13,0,2,9,10,8,4,3] [] [] t209385 = true := by
  decide +kernel
def t209384 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t209384_ok : checkTreeNode 11 72 14 [1,5,0,0,2,9,10,8,4,3] [13] [] t209384 = true := by
  decide +kernel
def t209383 : CertTree := (.conflictDup 4 6 7 10)
theorem t209383_ok : checkTreeNode 11 72 14 [1,5,0,9,2,13,10,8,4,3] [] [] t209383 = true := by
  decide +kernel
def t209382 : CertTree := (.conflictDup 2 4 6 9)
theorem t209382_ok : checkTreeNode 11 72 14 [1,5,13,9,2,0,10,8,4,3] [] [] t209382 = true := by
  decide +kernel
def t209381 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t209381_ok : checkTreeNode 11 72 14 [1,5,0,9,2,0,10,8,4,3] [13] [] t209381 = true := by
  decide +kernel
def t209380 : CertTree := (.conflictDup 5 7 7 9)
theorem t209380_ok : checkTreeNode 11 72 14 [1,5,0,10,2,9,8,13,4,3] [] [] t209380 = true := by
  decide +kernel
def t209379 : CertTree := (.conflictDup 0 3 4 7)
theorem t209379_ok : checkTreeNode 11 72 14 [1,5,13,10,2,9,8,0,4,3] [] [] t209379 = true := by
  decide +kernel
def t209378 : CertTree := (.branch false t221082 [(2,t221083),(7,t221084)])
theorem t209378_ok : checkTreeNode 11 72 14 [1,5,0,10,2,9,8,0,4,3] [13] [] t209378 = true := by
  dsimp only [t209378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221082_ok,t221083_ok,t221084_ok]
  decide +kernel
def t209377 : CertTree := (.conflictDup 5 7 7 9)
theorem t209377_ok : checkTreeNode 11 72 14 [1,5,10,12,2,9,8,13,4,3] [] [] t209377 = true := by
  decide +kernel
def t209376 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t209376_ok : checkTreeNode 11 72 14 [1,5,10,12,2,9,8,0,4,3] [13] [] t209376 = true := by
  decide +kernel
def t209375 : CertTree := (.advance 7 9 t221081)
theorem t209375_ok : checkTreeNode 11 72 14 [1,5,0,9,2,13,8,10,4,3] [12] [] t209375 = true := by
  dsimp only [t209375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221081_ok]
  decide +kernel
def t209374 : CertTree := (.conflictDup 2 4 6 9)
theorem t209374_ok : checkTreeNode 11 72 14 [1,5,13,9,2,0,8,10,4,3] [12] [] t209374 = true := by
  decide +kernel
def t209373 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209373_ok : checkTreeNode 11 72 14 [1,5,0,9,2,0,8,10,4,3] [13,12] [] t209373 = true := by
  decide +kernel
def t209372 : CertTree := (.conflictDup 4 7 7 10)
theorem t209372_ok : checkTreeNode 11 72 14 [1,5,0,9,2,10,8,13,4,3] [] [] t209372 = true := by
  decide +kernel
def t209371 : CertTree := (.conflictDup 1 3 5 7)
theorem t209371_ok : checkTreeNode 11 72 14 [1,5,13,9,2,10,8,0,4,3] [] [] t209371 = true := by
  decide +kernel
def t209370 : CertTree := (.branch false t221078 [(2,t221079),(7,t221080)])
theorem t209370_ok : checkTreeNode 11 72 14 [1,5,0,9,2,10,8,0,4,3] [13] [] t209370 = true := by
  dsimp only [t209370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221078_ok,t221079_ok,t221080_ok]
  decide +kernel
def t209369 : CertTree := (.conflictDup 5 7 7 10)
theorem t209369_ok : checkTreeNode 11 72 14 [1,5,10,9,2,12,8,13,4,3] [] [] t209369 = true := by
  decide +kernel
def t209368 : CertTree := (.dual 5 [(1,p 0x2a4a0e)] [])
theorem t209368_ok : checkTreeNode 11 72 14 [1,5,10,9,2,12,8,0,4,3] [13] [] t209368 = true := by
  decide +kernel
def t209367 : CertTree := (.conflictDup 3 6 6 9)
theorem t209367_ok : checkTreeNode 11 72 14 [1,5,0,9,2,13,8,12,4,3] [10] [] t209367 = true := by
  decide +kernel
def t209366 : CertTree := (.conflictDup 0 3 7 10)
theorem t209366_ok : checkTreeNode 11 72 14 [1,5,13,9,2,0,8,12,4,3] [10] [] t209366 = true := by
  decide +kernel
def t209365 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209365_ok : checkTreeNode 11 72 14 [1,5,0,9,2,0,8,12,4,3] [13,10] [] t209365 = true := by
  decide +kernel
def t209364 : CertTree := (.conflictDup 4 6 7 9)
theorem t209364_ok : checkTreeNode 11 72 14 [1,5,0,10,2,13,8,11,4,3] [9] [] t209364 = true := by
  decide +kernel
def t209363 : CertTree := (.conflictDup 1 3 7 10)
theorem t209363_ok : checkTreeNode 11 72 14 [1,5,13,10,2,0,8,11,4,3] [9] [] t209363 = true := by
  decide +kernel
def t209362 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209362_ok : checkTreeNode 11 72 14 [1,5,0,10,2,0,8,11,4,3] [13,9] [] t209362 = true := by
  decide +kernel
def t209361 : CertTree := (.advance 3 5 t221077)
theorem t209361_ok : checkTreeNode 11 72 14 [1,5,0,12,2,8,11,9,4,3] [] [] t209361 = true := by
  dsimp only [t209361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221077_ok]
  decide +kernel
def t209360 : CertTree := (.branch false t221075 [(3,t221076)])
theorem t209360_ok : checkTreeNode 11 72 14 [1,5,12,0,2,8,11,9,4,3] [] [] t209360 = true := by
  dsimp only [t209360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221075_ok,t221076_ok]
  decide +kernel
def t209359 : CertTree := (.conflictDup 1 3 7 10)
theorem t209359_ok : checkTreeNode 11 72 14 [1,5,13,12,2,8,9,11,4,3] [] [] t209359 = true := by
  decide +kernel
def t209358 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t209358_ok : checkTreeNode 11 72 14 [1,5,0,12,2,8,9,11,4,3] [13] [] t209358 = true := by
  decide +kernel
def t209357 : CertTree := (.conflictDup 5 7 7 10)
theorem t209357_ok : checkTreeNode 11 72 14 [1,5,0,9,2,8,12,13,4,3] [] [] t209357 = true := by
  decide +kernel
def t209356 : CertTree := (.conflictDup 2 4 4 7)
theorem t209356_ok : checkTreeNode 11 72 14 [1,5,13,9,2,8,12,0,4,3] [] [] t209356 = true := by
  decide +kernel
def t209355 : CertTree := (.dual 1 [] [])
theorem t209355_ok : checkTreeNode 11 72 14 [1,5,0,9,2,8,12,0,4,3] [13] [] t209355 = true := by
  decide +kernel
def t209354 : CertTree := (.conflictDup 1 3 7 9)
theorem t209354_ok : checkTreeNode 11 72 14 [1,5,12,9,2,8,0,13,4,3] [] [] t209354 = true := by
  decide +kernel
def t209353 : CertTree := (.conflictDup 2 4 5 7)
theorem t209353_ok : checkTreeNode 11 72 14 [1,5,12,9,2,8,13,0,4,3] [] [] t209353 = true := by
  decide +kernel
def t209352 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t209352_ok : checkTreeNode 11 72 14 [1,5,12,9,2,8,0,0,4,3] [13] [] t209352 = true := by
  decide +kernel
def t209351 : CertTree := (.advance 4 6 t221074)
theorem t209351_ok : checkTreeNode 11 72 14 [1,5,0,8,2,12,11,9,4,3] [] [] t209351 = true := by
  dsimp only [t209351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221074_ok]
  decide +kernel
def t209350 : CertTree := (.conflictDup 1 3 7 10)
theorem t209350_ok : checkTreeNode 11 72 14 [1,5,13,8,2,12,9,11,4,3] [] [] t209350 = true := by
  decide +kernel
def t209349 : CertTree := (.advance 4 6 t221073)
theorem t209349_ok : checkTreeNode 11 72 14 [1,5,0,8,2,12,9,11,4,3] [13] [] t209349 = true := by
  dsimp only [t209349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221073_ok]
  decide +kernel
def t209348 : CertTree := (.conflictDup 4 6 7 9)
theorem t209348_ok : checkTreeNode 11 72 14 [1,5,0,8,2,13,9,11,4,3] [12] [] t209348 = true := by
  decide +kernel
def t209347 : CertTree := (.conflictDup 1 3 7 10)
theorem t209347_ok : checkTreeNode 11 72 14 [1,5,13,8,2,0,9,11,4,3] [12] [] t209347 = true := by
  decide +kernel
def t209346 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209346_ok : checkTreeNode 11 72 14 [1,5,0,8,2,0,9,11,4,3] [13,12] [] t209346 = true := by
  decide +kernel
def t209345 : CertTree := (.branch false t221071 [(2,t221072)])
theorem t209345_ok : checkTreeNode 11 72 14 [1,5,0,8,2,13,9,12,4,3] [11] [] t209345 = true := by
  dsimp only [t209345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221071_ok,t221072_ok]
  decide +kernel
def t209344 : CertTree := (.conflictDup 0 3 7 10)
theorem t209344_ok : checkTreeNode 11 72 14 [1,5,13,8,2,0,9,12,4,3] [11] [] t209344 = true := by
  decide +kernel
def t209343 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209343_ok : checkTreeNode 11 72 14 [1,5,0,8,2,0,9,12,4,3] [13,11] [] t209343 = true := by
  decide +kernel
def t209342 : CertTree := (.branch false t221069 [(2,t221070)])
theorem t209342_ok : checkTreeNode 11 72 14 [1,5,0,8,2,9,12,13,4,3] [] [] t209342 = true := by
  dsimp only [t209342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221069_ok,t221070_ok]
  decide +kernel
def t209341 : CertTree := (.conflictDup 2 4 5 7)
theorem t209341_ok : checkTreeNode 11 72 14 [1,5,13,8,2,9,12,0,4,3] [] [] t209341 = true := by
  decide +kernel
def t209340 : CertTree := (.dual 1 [] [])
theorem t209340_ok : checkTreeNode 11 72 14 [1,5,0,8,2,9,12,0,4,3] [13] [] t209340 = true := by
  decide +kernel
def t209339 : CertTree := (.conflictDup 2 4 7 10)
theorem t209339_ok : checkTreeNode 11 72 14 [1,5,12,8,2,9,0,13,4,3] [] [] t209339 = true := by
  decide +kernel
def t209338 : CertTree := (.conflictDup 2 5 5 7)
theorem t209338_ok : checkTreeNode 11 72 14 [1,5,12,8,2,9,13,0,4,3] [] [] t209338 = true := by
  decide +kernel
def t209337 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t209337_ok : checkTreeNode 11 72 14 [1,5,12,8,2,9,0,0,4,3] [13] [] t209337 = true := by
  decide +kernel
def t209336 : CertTree := (.advance 0 3 t221068)
theorem t209336_ok : checkTreeNode 11 72 14 [1,5,8,0,2,10,9,11,4,3] [] [] t209336 = true := by
  dsimp only [t209336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221068_ok]
  decide +kernel
def t186972 : CertTree := (.branch false t209384 [(2,t209385),(3,t209386)])
theorem t186972_ok : checkTreeNode 11 72 13 [1,5,0,0,2,9,10,8,4,3] [] [] t186972 = true := by
  dsimp only [t186972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209384_ok,t209385_ok,t209386_ok]
  decide +kernel
def t186971 : CertTree := (.branch false t209381 [(2,t209382),(5,t209383)])
theorem t186971_ok : checkTreeNode 11 72 13 [1,5,0,9,2,0,10,8,4,3] [] [] t186971 = true := by
  dsimp only [t186971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209381_ok,t209382_ok,t209383_ok]
  decide +kernel
def t186970 : CertTree := (.branch false t209378 [(2,t209379),(7,t209380)])
theorem t186970_ok : checkTreeNode 11 72 13 [1,5,0,10,2,9,8,0,4,3] [] [] t186970 = true := by
  dsimp only [t186970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209378_ok,t209379_ok,t209380_ok]
  decide +kernel
def t186969 : CertTree := (.conflictDup 4 7 7 10)
theorem t186969_ok : checkTreeNode 11 72 13 [1,5,10,0,2,9,8,12,4,3] [] [] t186969 = true := by
  decide +kernel
def t186968 : CertTree := (.branch false t209376 [(7,t209377)])
theorem t186968_ok : checkTreeNode 11 72 13 [1,5,10,12,2,9,8,0,4,3] [] [] t186968 = true := by
  dsimp only [t186968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209376_ok,t209377_ok]
  decide +kernel
def t186967 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t186967_ok : checkTreeNode 11 72 13 [1,5,10,0,2,9,8,0,4,3] [12] [] t186967 = true := by
  decide +kernel
def t186966 : CertTree := (.conflictDup 4 6 7 9)
theorem t186966_ok : checkTreeNode 11 72 13 [1,5,0,9,2,12,8,10,4,3] [] [] t186966 = true := by
  decide +kernel
def t186965 : CertTree := (.conflictDup 1 3 7 10)
theorem t186965_ok : checkTreeNode 11 72 13 [1,5,12,9,2,0,8,10,4,3] [] [] t186965 = true := by
  decide +kernel
def t186964 : CertTree := (.branch false t209373 [(2,t209374),(5,t209375)])
theorem t186964_ok : checkTreeNode 11 72 13 [1,5,0,9,2,0,8,10,4,3] [12] [] t186964 = true := by
  dsimp only [t186964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209373_ok,t209374_ok,t209375_ok]
  decide +kernel
def t186963 : CertTree := (.branch false t209370 [(2,t209371),(7,t209372)])
theorem t186963_ok : checkTreeNode 11 72 13 [1,5,0,9,2,10,8,0,4,3] [] [] t186963 = true := by
  dsimp only [t186963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209370_ok,t209371_ok,t209372_ok]
  decide +kernel
def t186962 : CertTree := (.conflictDup 2 4 7 10)
theorem t186962_ok : checkTreeNode 11 72 13 [1,5,10,9,2,0,8,12,4,3] [] [] t186962 = true := by
  decide +kernel
def t186961 : CertTree := (.branch false t209368 [(7,t209369)])
theorem t186961_ok : checkTreeNode 11 72 13 [1,5,10,9,2,12,8,0,4,3] [] [] t186961 = true := by
  dsimp only [t186961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209368_ok,t209369_ok]
  decide +kernel
def t186960 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186960_ok : checkTreeNode 11 72 13 [1,5,10,9,2,0,8,0,4,3] [12] [] t186960 = true := by
  decide +kernel
def t186959 : CertTree := (.branch false t209365 [(2,t209366),(5,t209367)])
theorem t186959_ok : checkTreeNode 11 72 13 [1,5,0,9,2,0,8,12,4,3] [10] [] t186959 = true := by
  dsimp only [t186959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209365_ok,t209366_ok,t209367_ok]
  decide +kernel
def t186958 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186958_ok : checkTreeNode 11 72 13 [1,5,0,9,2,12,8,0,4,3] [10] [] t186958 = true := by
  decide +kernel
def t186957 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t186957_ok : checkTreeNode 11 72 13 [1,5,12,9,2,0,8,0,4,3] [10] [] t186957 = true := by
  decide +kernel
def t186956 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t186956_ok : checkTreeNode 11 72 13 [1,5,0,9,2,0,8,0,4,3] [12,10] [] t186956 = true := by
  decide +kernel
def t186955 : CertTree := (.branch false t209362 [(2,t209363),(5,t209364)])
theorem t186955_ok : checkTreeNode 11 72 13 [1,5,0,10,2,0,8,11,4,3] [9] [] t186955 = true := by
  dsimp only [t186955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209362_ok,t209363_ok,t209364_ok]
  decide +kernel
def t186954 : CertTree := (.advance 7 9 t209361)
theorem t186954_ok : checkTreeNode 11 72 13 [1,5,0,12,2,8,11,9,4,3] [] [] t186954 = true := by
  dsimp only [t186954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209361_ok]
  decide +kernel
def t186953 : CertTree := (.advance 7 9 t209360)
theorem t186953_ok : checkTreeNode 11 72 13 [1,5,12,0,2,8,11,9,4,3] [] [] t186953 = true := by
  dsimp only [t186953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209360_ok]
  decide +kernel
def t186952 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t186952_ok : checkTreeNode 11 72 13 [1,5,0,0,2,8,11,9,4,3] [12] [] t186952 = true := by
  decide +kernel
def t186951 : CertTree := (.branch false t209358 [(2,t209359)])
theorem t186951_ok : checkTreeNode 11 72 13 [1,5,0,12,2,8,9,11,4,3] [] [] t186951 = true := by
  dsimp only [t186951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209358_ok,t209359_ok]
  decide +kernel
def t186950 : CertTree := (.conflictDup 0 3 7 10)
theorem t186950_ok : checkTreeNode 11 72 13 [1,5,12,0,2,8,9,11,4,3] [] [] t186950 = true := by
  decide +kernel
def t186949 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t186949_ok : checkTreeNode 11 72 13 [1,5,0,0,2,8,9,11,4,3] [12] [] t186949 = true := by
  decide +kernel
def t186948 : CertTree := (.conflictDup 4 7 7 10)
theorem t186948_ok : checkTreeNode 11 72 13 [1,5,0,11,2,8,9,12,4,3] [] [] t186948 = true := by
  decide +kernel
def t186947 : CertTree := (.conflictDup 1 3 5 7)
theorem t186947_ok : checkTreeNode 11 72 13 [1,5,12,11,2,8,9,0,4,3] [] [] t186947 = true := by
  decide +kernel
def t186946 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186946_ok : checkTreeNode 11 72 13 [1,5,0,11,2,8,9,0,4,3] [12] [] t186946 = true := by
  decide +kernel
def t186945 : CertTree := (.conflictDup 3 6 7 10)
theorem t186945_ok : checkTreeNode 11 72 13 [1,5,0,9,2,8,0,12,4,3] [] [] t186945 = true := by
  decide +kernel
def t186944 : CertTree := (.branch false t209355 [(2,t209356),(7,t209357)])
theorem t186944_ok : checkTreeNode 11 72 13 [1,5,0,9,2,8,12,0,4,3] [] [] t186944 = true := by
  dsimp only [t186944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209355_ok,t209356_ok,t209357_ok]
  decide +kernel
def t186943 : CertTree := (.branch false t209352 [(6,t209353),(7,t209354)])
theorem t186943_ok : checkTreeNode 11 72 13 [1,5,12,9,2,8,0,0,4,3] [] [] t186943 = true := by
  dsimp only [t186943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209352_ok,t209353_ok,t209354_ok]
  decide +kernel
def t186942 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t186942_ok : checkTreeNode 11 72 13 [1,5,0,9,2,8,0,0,4,3] [12] [] t186942 = true := by
  decide +kernel
def t186941 : CertTree := (.conflictDup 5 7 7 10)
theorem t186941_ok : checkTreeNode 11 72 13 [1,5,9,0,2,8,11,12,4,3] [] [] t186941 = true := by
  decide +kernel
def t186940 : CertTree := (.conflictDup 2 4 4 7)
theorem t186940_ok : checkTreeNode 11 72 13 [1,5,9,12,2,8,11,0,4,3] [] [] t186940 = true := by
  decide +kernel
def t186939 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t186939_ok : checkTreeNode 11 72 13 [1,5,9,0,2,8,11,0,4,3] [12] [] t186939 = true := by
  decide +kernel
def t186938 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t186938_ok : checkTreeNode 11 72 13 [1,5,9,11,2,8,0,12,4,3] [] [] t186938 = true := by
  decide +kernel
def t186937 : CertTree := (.conflictDup 2 4 5 7)
theorem t186937_ok : checkTreeNode 11 72 13 [1,5,9,11,2,8,12,0,4,3] [] [] t186937 = true := by
  decide +kernel
def t186936 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t186936_ok : checkTreeNode 11 72 13 [1,5,9,11,2,8,0,0,4,3] [12] [] t186936 = true := by
  decide +kernel
def t186935 : CertTree := (.advance 7 9 t209351)
theorem t186935_ok : checkTreeNode 11 72 13 [1,5,0,8,2,12,11,9,4,3] [] [] t186935 = true := by
  dsimp only [t186935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209351_ok]
  decide +kernel
def t186934 : CertTree := (.conflictDup 1 5 6 10)
theorem t186934_ok : checkTreeNode 11 72 13 [1,5,12,8,2,0,11,9,4,3] [] [] t186934 = true := by
  decide +kernel
def t186933 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t186933_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,11,9,4,3] [12] [] t186933 = true := by
  decide +kernel
def t186932 : CertTree := (.branch false t209349 [(2,t209350)])
theorem t186932_ok : checkTreeNode 11 72 13 [1,5,0,8,2,12,9,11,4,3] [] [] t186932 = true := by
  dsimp only [t186932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209349_ok,t209350_ok]
  decide +kernel
def t186931 : CertTree := (.conflictDup 0 3 7 10)
theorem t186931_ok : checkTreeNode 11 72 13 [1,5,12,8,2,0,9,11,4,3] [] [] t186931 = true := by
  decide +kernel
def t186930 : CertTree := (.branch false t209346 [(2,t209347),(5,t209348)])
theorem t186930_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,9,11,4,3] [12] [] t186930 = true := by
  dsimp only [t186930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209346_ok,t209347_ok,t209348_ok]
  decide +kernel
def t186929 : CertTree := (.conflictDup 3 6 6 8)
theorem t186929_ok : checkTreeNode 11 72 13 [1,5,0,8,2,11,9,12,4,3] [] [] t186929 = true := by
  decide +kernel
def t186928 : CertTree := (.conflictDup 2 4 5 7)
theorem t186928_ok : checkTreeNode 11 72 13 [1,5,12,8,2,11,9,0,4,3] [] [] t186928 = true := by
  decide +kernel
def t186927 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186927_ok : checkTreeNode 11 72 13 [1,5,0,8,2,11,9,0,4,3] [12] [] t186927 = true := by
  decide +kernel
def t186926 : CertTree := (.conflictDup 2 4 7 10)
theorem t186926_ok : checkTreeNode 11 72 13 [1,5,11,8,2,0,9,12,4,3] [] [] t186926 = true := by
  decide +kernel
def t186925 : CertTree := (.conflictDup 2 5 5 7)
theorem t186925_ok : checkTreeNode 11 72 13 [1,5,11,8,2,12,9,0,4,3] [] [] t186925 = true := by
  decide +kernel
def t186924 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186924_ok : checkTreeNode 11 72 13 [1,5,11,8,2,0,9,0,4,3] [12] [] t186924 = true := by
  decide +kernel
def t186923 : CertTree := (.branch false t209343 [(2,t209344),(5,t209345)])
theorem t186923_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,9,12,4,3] [11] [] t186923 = true := by
  dsimp only [t186923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209343_ok,t209344_ok,t209345_ok]
  decide +kernel
def t186922 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186922_ok : checkTreeNode 11 72 13 [1,5,0,8,2,12,9,0,4,3] [11] [] t186922 = true := by
  decide +kernel
def t186921 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186921_ok : checkTreeNode 11 72 13 [1,5,12,8,2,0,9,0,4,3] [11] [] t186921 = true := by
  decide +kernel
def t186920 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t186920_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,9,0,4,3] [12,11] [] t186920 = true := by
  decide +kernel
def t186919 : CertTree := (.conflictDup 3 6 7 10)
theorem t186919_ok : checkTreeNode 11 72 13 [1,5,0,8,2,9,0,12,4,3] [] [] t186919 = true := by
  decide +kernel
def t186918 : CertTree := (.branch false t209340 [(2,t209341),(7,t209342)])
theorem t186918_ok : checkTreeNode 11 72 13 [1,5,0,8,2,9,12,0,4,3] [] [] t186918 = true := by
  dsimp only [t186918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209340_ok,t209341_ok,t209342_ok]
  decide +kernel
def t186917 : CertTree := (.branch false t209337 [(6,t209338),(7,t209339)])
theorem t186917_ok : checkTreeNode 11 72 13 [1,5,12,8,2,9,0,0,4,3] [] [] t186917 = true := by
  dsimp only [t186917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209337_ok,t209338_ok,t209339_ok]
  decide +kernel
def t186916 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t186916_ok : checkTreeNode 11 72 13 [1,5,0,8,2,9,0,0,4,3] [12] [] t186916 = true := by
  decide +kernel
def t186915 : CertTree := (.conflictDup 2 5 7 10)
theorem t186915_ok : checkTreeNode 11 72 13 [1,5,9,8,2,0,11,12,4,3] [] [] t186915 = true := by
  decide +kernel
def t186914 : CertTree := (.conflictDup 0 4 5 7)
theorem t186914_ok : checkTreeNode 11 72 13 [1,5,9,8,2,12,11,0,4,3] [] [] t186914 = true := by
  decide +kernel
def t186913 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186913_ok : checkTreeNode 11 72 13 [1,5,9,8,2,0,11,0,4,3] [12] [] t186913 = true := by
  decide +kernel
def t186912 : CertTree := (.conflictDup 2 5 7 10)
theorem t186912_ok : checkTreeNode 11 72 13 [1,5,9,8,2,11,0,12,4,3] [] [] t186912 = true := by
  decide +kernel
def t186911 : CertTree := (.conflictDup 0 4 5 7)
theorem t186911_ok : checkTreeNode 11 72 13 [1,5,9,8,2,11,12,0,4,3] [] [] t186911 = true := by
  decide +kernel
def t186910 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t186910_ok : checkTreeNode 11 72 13 [1,5,9,8,2,11,0,0,4,3] [12] [] t186910 = true := by
  decide +kernel
def t186909 : CertTree := (.advance 1 3 t209336)
theorem t186909_ok : checkTreeNode 11 72 13 [1,5,8,0,2,10,9,11,4,3] [] [] t186909 = true := by
  dsimp only [t186909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209336_ok]
  decide +kernel
def t186908 : CertTree := (.conflictDup 5 7 7 10)
theorem t186908_ok : checkTreeNode 11 72 13 [1,5,8,0,2,9,10,12,4,3] [] [] t186908 = true := by
  decide +kernel
def t186907 : CertTree := (.conflictDup 0 3 3 5)
theorem t186907_ok : checkTreeNode 11 72 13 [1,5,8,12,2,9,10,0,4,3] [] [] t186907 = true := by
  decide +kernel
def t186906 : CertTree := (.dual 10000 [(3333,p 0xa4202908),(3334,p 0x2108)] [])
theorem t186906_ok : checkTreeNode 11 72 13 [1,5,8,0,2,9,10,0,4,3] [12] [] t186906 = true := by
  decide +kernel
def t186905 : CertTree := (.conflictDup 2 5 7 10)
theorem t186905_ok : checkTreeNode 11 72 13 [1,5,8,9,2,0,10,12,4,3] [] [] t186905 = true := by
  decide +kernel
def t186904 : CertTree := (.conflictDup 1 4 5 7)
theorem t186904_ok : checkTreeNode 11 72 13 [1,5,8,9,2,12,10,0,4,3] [] [] t186904 = true := by
  decide +kernel
def t186903 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186903_ok : checkTreeNode 11 72 13 [1,5,8,9,2,0,10,0,4,3] [12] [] t186903 = true := by
  decide +kernel
def t155787 : CertTree := (.advance 7 9 t186972)
theorem t155787_ok : checkTreeNode 11 72 12 [1,5,0,0,2,9,10,8,4,3] [] [] t155787 = true := by
  dsimp only [t155787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186972_ok]
  decide +kernel
def t155786 : CertTree := (.advance 7 9 t186971)
theorem t155786_ok : checkTreeNode 11 72 12 [1,5,0,9,2,0,10,8,4,3] [] [] t155786 = true := by
  dsimp only [t155786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186971_ok]
  decide +kernel
def t155785 : CertTree := (.conflictDup 3 5 7 9)
theorem t155785_ok : checkTreeNode 11 72 12 [1,5,0,11,2,10,8,9,4,3] [] [] t155785 = true := by
  decide +kernel
def t155784 : CertTree := (.conflictDup 1 3 7 10)
theorem t155784_ok : checkTreeNode 11 72 12 [1,5,11,0,2,10,8,9,4,3] [] [] t155784 = true := by
  decide +kernel
def t155783 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t155783_ok : checkTreeNode 11 72 12 [1,5,0,0,2,10,8,9,4,3] [11] [] t155783 = true := by
  decide +kernel
def t155782 : CertTree := (.conflictDup 4 6 7 9)
theorem t155782_ok : checkTreeNode 11 72 12 [1,5,0,10,2,11,8,9,4,3] [] [] t155782 = true := by
  decide +kernel
def t155781 : CertTree := (.conflictDup 1 3 7 10)
theorem t155781_ok : checkTreeNode 11 72 12 [1,5,11,10,2,0,8,9,4,3] [] [] t155781 = true := by
  decide +kernel
def t155780 : CertTree := (.dual 2 [(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t155780_ok : checkTreeNode 11 72 12 [1,5,0,10,2,0,8,9,4,3] [11] [] t155780 = true := by
  decide +kernel
def t155779 : CertTree := (.advance 3 5 t186970)
theorem t155779_ok : checkTreeNode 11 72 12 [1,5,0,10,2,9,8,0,4,3] [] [] t155779 = true := by
  dsimp only [t155779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186970_ok]
  decide +kernel
def t155778 : CertTree := (.branch false t186967 [(3,t186968),(7,t186969)])
theorem t155778_ok : checkTreeNode 11 72 12 [1,5,10,0,2,9,8,0,4,3] [] [] t155778 = true := by
  dsimp only [t155778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186967_ok,t186968_ok,t186969_ok]
  decide +kernel
def t155777 : CertTree := (.branch false t186964 [(2,t186965),(5,t186966)])
theorem t155777_ok : checkTreeNode 11 72 12 [1,5,0,9,2,0,8,10,4,3] [] [] t155777 = true := by
  dsimp only [t155777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186964_ok,t186965_ok,t186966_ok]
  decide +kernel
def t155776 : CertTree := (.advance 4 6 t186963)
theorem t155776_ok : checkTreeNode 11 72 12 [1,5,0,9,2,10,8,0,4,3] [] [] t155776 = true := by
  dsimp only [t155776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186963_ok]
  decide +kernel
def t155775 : CertTree := (.branch false t186960 [(5,t186961),(7,t186962)])
theorem t155775_ok : checkTreeNode 11 72 12 [1,5,10,9,2,0,8,0,4,3] [] [] t155775 = true := by
  dsimp only [t155775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186960_ok,t186961_ok,t186962_ok]
  decide +kernel
def t155774 : CertTree := (.branch false t186956 [(2,t186957),(5,t186958),(7,t186959)])
theorem t155774_ok : checkTreeNode 11 72 12 [1,5,0,9,2,0,8,0,4,3] [10] [] t155774 = true := by
  dsimp only [t155774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186956_ok,t186957_ok,t186958_ok,t186959_ok]
  decide +kernel
def t155773 : CertTree := (.conflictDup 5 7 7 10)
theorem t155773_ok : checkTreeNode 11 72 12 [1,5,9,0,2,10,8,11,4,3] [] [] t155773 = true := by
  decide +kernel
def t155772 : CertTree := (.conflictDup 2 4 4 7)
theorem t155772_ok : checkTreeNode 11 72 12 [1,5,9,11,2,10,8,0,4,3] [] [] t155772 = true := by
  decide +kernel
def t155771 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t155771_ok : checkTreeNode 11 72 12 [1,5,9,0,2,10,8,0,4,3] [11] [] t155771 = true := by
  decide +kernel
def t155770 : CertTree := (.conflictDup 0 3 7 9)
theorem t155770_ok : checkTreeNode 11 72 12 [1,5,9,10,2,0,8,11,4,3] [] [] t155770 = true := by
  decide +kernel
def t155769 : CertTree := (.conflictDup 2 4 5 7)
theorem t155769_ok : checkTreeNode 11 72 12 [1,5,9,10,2,11,8,0,4,3] [] [] t155769 = true := by
  decide +kernel
def t155768 : CertTree := (.dual 9998 [(833,p 0x2a520e3c73143988),(2500,p 0x21081a318a)] [])
theorem t155768_ok : checkTreeNode 11 72 12 [1,5,9,10,2,0,8,0,4,3] [11] [] t155768 = true := by
  decide +kernel
def t155767 : CertTree := (.advance 3 5 t186955)
theorem t155767_ok : checkTreeNode 11 72 12 [1,5,0,10,2,0,8,11,4,3] [9] [] t155767 = true := by
  dsimp only [t155767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186955_ok]
  decide +kernel
def t155766 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t155766_ok : checkTreeNode 11 72 12 [1,5,0,10,2,11,8,0,4,3] [9] [] t155766 = true := by
  decide +kernel
def t155765 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155765_ok : checkTreeNode 11 72 12 [1,5,11,10,2,0,8,0,4,3] [9] [] t155765 = true := by
  decide +kernel
def t155764 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t155764_ok : checkTreeNode 11 72 12 [1,5,0,10,2,0,8,0,4,3] [11,9] [] t155764 = true := by
  decide +kernel
def t155763 : CertTree := (.branch false t186952 [(2,t186953),(3,t186954)])
theorem t155763_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,11,9,4,3] [] [] t155763 = true := by
  dsimp only [t155763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186952_ok,t186953_ok,t186954_ok]
  decide +kernel
def t155762 : CertTree := (.conflictDup 3 5 7 9)
theorem t155762_ok : checkTreeNode 11 72 12 [1,5,0,11,2,8,0,9,4,3] [] [] t155762 = true := by
  decide +kernel
def t155761 : CertTree := (.conflictDup 1 3 7 10)
theorem t155761_ok : checkTreeNode 11 72 12 [1,5,11,0,2,8,0,9,4,3] [] [] t155761 = true := by
  decide +kernel
def t155760 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t155760_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,0,9,4,3] [11] [] t155760 = true := by
  decide +kernel
def t155759 : CertTree := (.branch false t186949 [(2,t186950),(3,t186951)])
theorem t155759_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,9,11,4,3] [] [] t155759 = true := by
  dsimp only [t155759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186949_ok,t186950_ok,t186951_ok]
  decide +kernel
def t155758 : CertTree := (.branch false t186946 [(2,t186947),(7,t186948)])
theorem t155758_ok : checkTreeNode 11 72 12 [1,5,0,11,2,8,9,0,4,3] [] [] t155758 = true := by
  dsimp only [t155758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186946_ok,t186947_ok,t186948_ok]
  decide +kernel
def t155757 : CertTree := (.conflictDup 0 3 5 7)
theorem t155757_ok : checkTreeNode 11 72 12 [1,5,11,0,2,8,9,0,4,3] [] [] t155757 = true := by
  decide +kernel
def t155756 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t155756_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,9,0,4,3] [11] [] t155756 = true := by
  decide +kernel
def t155755 : CertTree := (.branch false t186942 [(2,t186943),(6,t186944),(7,t186945)])
theorem t155755_ok : checkTreeNode 11 72 12 [1,5,0,9,2,8,0,0,4,3] [] [] t155755 = true := by
  dsimp only [t155755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186942_ok,t186943_ok,t186944_ok,t186945_ok]
  decide +kernel
def t155754 : CertTree := (.conflictDup 0 3 7 9)
theorem t155754_ok : checkTreeNode 11 72 12 [1,5,9,0,2,8,0,11,4,3] [] [] t155754 = true := by
  decide +kernel
def t155753 : CertTree := (.branch false t186939 [(3,t186940),(7,t186941)])
theorem t155753_ok : checkTreeNode 11 72 12 [1,5,9,0,2,8,11,0,4,3] [] [] t155753 = true := by
  dsimp only [t155753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186939_ok,t186940_ok,t186941_ok]
  decide +kernel
def t155752 : CertTree := (.branch false t186936 [(6,t186937),(7,t186938)])
theorem t155752_ok : checkTreeNode 11 72 12 [1,5,9,11,2,8,0,0,4,3] [] [] t155752 = true := by
  dsimp only [t155752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186936_ok,t186937_ok,t186938_ok]
  decide +kernel
def t155751 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t155751_ok : checkTreeNode 11 72 12 [1,5,9,0,2,8,0,0,4,3] [11] [] t155751 = true := by
  decide +kernel
def t155750 : CertTree := (.branch false t186933 [(2,t186934),(5,t186935)])
theorem t155750_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,11,9,4,3] [] [] t155750 = true := by
  dsimp only [t155750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186933_ok,t186934_ok,t186935_ok]
  decide +kernel
def t155749 : CertTree := (.conflictDup 4 6 7 9)
theorem t155749_ok : checkTreeNode 11 72 12 [1,5,0,8,2,11,0,9,4,3] [] [] t155749 = true := by
  decide +kernel
def t155748 : CertTree := (.conflictDup 1 3 7 10)
theorem t155748_ok : checkTreeNode 11 72 12 [1,5,11,8,2,0,0,9,4,3] [] [] t155748 = true := by
  decide +kernel
def t155747 : CertTree := (.dual 10000 [(3333,p 0x79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t155747_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,0,9,4,3] [11] [] t155747 = true := by
  decide +kernel
def t155746 : CertTree := (.branch false t186930 [(2,t186931),(5,t186932)])
theorem t155746_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,9,11,4,3] [] [] t155746 = true := by
  dsimp only [t155746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186930_ok,t186931_ok,t186932_ok]
  decide +kernel
def t155745 : CertTree := (.branch false t186927 [(2,t186928),(7,t186929)])
theorem t155745_ok : checkTreeNode 11 72 12 [1,5,0,8,2,11,9,0,4,3] [] [] t155745 = true := by
  dsimp only [t155745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186927_ok,t186928_ok,t186929_ok]
  decide +kernel
def t155744 : CertTree := (.branch false t186924 [(5,t186925),(7,t186926)])
theorem t155744_ok : checkTreeNode 11 72 12 [1,5,11,8,2,0,9,0,4,3] [] [] t155744 = true := by
  dsimp only [t155744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186924_ok,t186925_ok,t186926_ok]
  decide +kernel
def t155743 : CertTree := (.branch false t186920 [(2,t186921),(5,t186922),(7,t186923)])
theorem t155743_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,9,0,4,3] [11] [] t155743 = true := by
  dsimp only [t155743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186920_ok,t186921_ok,t186922_ok,t186923_ok]
  decide +kernel
def t155742 : CertTree := (.branch false t186916 [(2,t186917),(6,t186918),(7,t186919)])
theorem t155742_ok : checkTreeNode 11 72 12 [1,5,0,8,2,9,0,0,4,3] [] [] t155742 = true := by
  dsimp only [t155742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186916_ok,t186917_ok,t186918_ok,t186919_ok]
  decide +kernel
def t155741 : CertTree := (.conflictDup 0 3 7 9)
theorem t155741_ok : checkTreeNode 11 72 12 [1,5,9,8,2,0,0,11,4,3] [] [] t155741 = true := by
  decide +kernel
def t155740 : CertTree := (.branch false t186913 [(5,t186914),(7,t186915)])
theorem t155740_ok : checkTreeNode 11 72 12 [1,5,9,8,2,0,11,0,4,3] [] [] t155740 = true := by
  dsimp only [t155740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186913_ok,t186914_ok,t186915_ok]
  decide +kernel
def t155739 : CertTree := (.branch false t186910 [(6,t186911),(7,t186912)])
theorem t155739_ok : checkTreeNode 11 72 12 [1,5,9,8,2,11,0,0,4,3] [] [] t155739 = true := by
  dsimp only [t155739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186910_ok,t186911_ok,t186912_ok]
  decide +kernel
def t155738 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t155738_ok : checkTreeNode 11 72 12 [1,5,9,8,2,0,0,0,4,3] [11] [] t155738 = true := by
  decide +kernel
def t155737 : CertTree := (.advance 4 6 t186909)
theorem t155737_ok : checkTreeNode 11 72 12 [1,5,8,0,2,10,9,11,4,3] [] [] t155737 = true := by
  dsimp only [t155737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186909_ok]
  decide +kernel
def t155736 : CertTree := (.conflictDup 2 4 5 7)
theorem t155736_ok : checkTreeNode 11 72 12 [1,5,8,11,2,10,9,0,4,3] [] [] t155736 = true := by
  decide +kernel
def t155735 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t155735_ok : checkTreeNode 11 72 12 [1,5,8,0,2,10,9,0,4,3] [11] [] t155735 = true := by
  decide +kernel
def t155734 : CertTree := (.conflictDup 2 4 7 10)
theorem t155734_ok : checkTreeNode 11 72 12 [1,5,8,10,2,0,9,11,4,3] [] [] t155734 = true := by
  decide +kernel
def t155733 : CertTree := (.conflictDup 2 5 5 7)
theorem t155733_ok : checkTreeNode 11 72 12 [1,5,8,10,2,11,9,0,4,3] [] [] t155733 = true := by
  decide +kernel
def t155732 : CertTree := (.dual 9998 [(833,p 0x2a520e3c73143988),(2500,p 0x21081a318a)] [])
theorem t155732_ok : checkTreeNode 11 72 12 [1,5,8,10,2,0,9,0,4,3] [11] [] t155732 = true := by
  decide +kernel
def t155731 : CertTree := (.branch false t186906 [(3,t186907),(7,t186908)])
theorem t155731_ok : checkTreeNode 11 72 12 [1,5,8,0,2,9,10,0,4,3] [] [] t155731 = true := by
  dsimp only [t155731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186906_ok,t186907_ok,t186908_ok]
  decide +kernel
def t155730 : CertTree := (.branch false t186903 [(5,t186904),(7,t186905)])
theorem t155730_ok : checkTreeNode 11 72 12 [1,5,8,9,2,0,10,0,4,3] [] [] t155730 = true := by
  dsimp only [t155730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186903_ok,t186904_ok,t186905_ok]
  decide +kernel
def t118358 : CertTree := (.conflictDup 4 6 7 9)
theorem t118358_ok : checkTreeNode 11 72 11 [1,5,0,0,2,10,9,8,4,3] [] [] t118358 = true := by
  decide +kernel
def t118357 : CertTree := (.conflictDup 3 5 7 9)
theorem t118357_ok : checkTreeNode 11 72 11 [1,5,0,10,2,0,9,8,4,3] [] [] t118357 = true := by
  decide +kernel
def t118356 : CertTree := (.conflictDup 1 3 7 10)
theorem t118356_ok : checkTreeNode 11 72 11 [1,5,10,0,2,0,9,8,4,3] [] [] t118356 = true := by
  decide +kernel
def t118355 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t118355_ok : checkTreeNode 11 72 11 [1,5,0,0,2,0,9,8,4,3] [10] [] t118355 = true := by
  decide +kernel
def t118354 : CertTree := (.advance 4 6 t155787)
theorem t118354_ok : checkTreeNode 11 72 11 [1,5,0,0,2,9,10,8,4,3] [] [] t118354 = true := by
  dsimp only [t118354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155787_ok]
  decide +kernel
def t118353 : CertTree := (.conflictDup 3 5 7 9)
theorem t118353_ok : checkTreeNode 11 72 11 [1,5,0,10,2,9,0,8,4,3] [] [] t118353 = true := by
  decide +kernel
def t118352 : CertTree := (.conflictDup 1 3 7 10)
theorem t118352_ok : checkTreeNode 11 72 11 [1,5,10,0,2,9,0,8,4,3] [] [] t118352 = true := by
  decide +kernel
def t118351 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t118351_ok : checkTreeNode 11 72 11 [1,5,0,0,2,9,0,8,4,3] [10] [] t118351 = true := by
  decide +kernel
def t118350 : CertTree := (.advance 3 5 t155786)
theorem t118350_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,10,8,4,3] [] [] t118350 = true := by
  dsimp only [t118350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155786_ok]
  decide +kernel
def t118349 : CertTree := (.conflictDup 4 6 7 9)
theorem t118349_ok : checkTreeNode 11 72 11 [1,5,0,9,2,10,0,8,4,3] [] [] t118349 = true := by
  decide +kernel
def t118348 : CertTree := (.conflictDup 1 3 7 10)
theorem t118348_ok : checkTreeNode 11 72 11 [1,5,10,9,2,0,0,8,4,3] [] [] t118348 = true := by
  decide +kernel
def t118347 : CertTree := (.dual 10000 [(3333,p 0x1e318c1c318818c2),(6667,p 0x1e318c)] [])
theorem t118347_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,0,8,4,3] [10] [] t118347 = true := by
  decide +kernel
def t118346 : CertTree := (.branch false t155783 [(2,t155784),(3,t155785)])
theorem t118346_ok : checkTreeNode 11 72 11 [1,5,0,0,2,10,8,9,4,3] [] [] t118346 = true := by
  dsimp only [t118346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155783_ok,t155784_ok,t155785_ok]
  decide +kernel
def t118345 : CertTree := (.branch false t155780 [(2,t155781),(5,t155782)])
theorem t118345_ok : checkTreeNode 11 72 11 [1,5,0,10,2,0,8,9,4,3] [] [] t118345 = true := by
  dsimp only [t118345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155780_ok,t155781_ok,t155782_ok]
  decide +kernel
def t118344 : CertTree := (.conflictDup 0 3 7 10)
theorem t118344_ok : checkTreeNode 11 72 11 [1,5,10,0,2,0,8,9,4,3] [] [] t118344 = true := by
  decide +kernel
def t118343 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t118343_ok : checkTreeNode 11 72 11 [1,5,0,0,2,0,8,9,4,3] [10] [] t118343 = true := by
  decide +kernel
def t118342 : CertTree := (.conflictDup 5 7 7 10)
theorem t118342_ok : checkTreeNode 11 72 11 [1,5,0,0,2,9,8,10,4,3] [] [] t118342 = true := by
  decide +kernel
def t118341 : CertTree := (.advance 4 6 t155779)
theorem t118341_ok : checkTreeNode 11 72 11 [1,5,0,10,2,9,8,0,4,3] [] [] t118341 = true := by
  dsimp only [t118341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155779_ok]
  decide +kernel
def t118340 : CertTree := (.advance 4 6 t155778)
theorem t118340_ok : checkTreeNode 11 72 11 [1,5,10,0,2,9,8,0,4,3] [] [] t118340 = true := by
  dsimp only [t118340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155778_ok]
  decide +kernel
def t118339 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t118339_ok : checkTreeNode 11 72 11 [1,5,0,0,2,9,8,0,4,3] [10] [] t118339 = true := by
  decide +kernel
def t118338 : CertTree := (.advance 3 5 t155777)
theorem t118338_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,8,10,4,3] [] [] t118338 = true := by
  dsimp only [t118338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155777_ok]
  decide +kernel
def t118337 : CertTree := (.advance 3 5 t155776)
theorem t118337_ok : checkTreeNode 11 72 11 [1,5,0,9,2,10,8,0,4,3] [] [] t118337 = true := by
  dsimp only [t118337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155776_ok]
  decide +kernel
def t118336 : CertTree := (.advance 3 5 t155775)
theorem t118336_ok : checkTreeNode 11 72 11 [1,5,10,9,2,0,8,0,4,3] [] [] t118336 = true := by
  dsimp only [t118336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155775_ok]
  decide +kernel
def t118335 : CertTree := (.advance 3 5 t155774)
theorem t118335_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,8,0,4,3] [10] [] t118335 = true := by
  dsimp only [t118335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155774_ok]
  decide +kernel
def t118334 : CertTree := (.conflictDup 1 3 7 9)
theorem t118334_ok : checkTreeNode 11 72 11 [1,5,9,0,2,0,8,10,4,3] [] [] t118334 = true := by
  decide +kernel
def t118333 : CertTree := (.branch false t155771 [(3,t155772),(7,t155773)])
theorem t118333_ok : checkTreeNode 11 72 11 [1,5,9,0,2,10,8,0,4,3] [] [] t118333 = true := by
  dsimp only [t118333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155771_ok,t155772_ok,t155773_ok]
  decide +kernel
def t118332 : CertTree := (.branch false t155768 [(5,t155769),(7,t155770)])
theorem t118332_ok : checkTreeNode 11 72 11 [1,5,9,10,2,0,8,0,4,3] [] [] t118332 = true := by
  dsimp only [t118332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155768_ok,t155769_ok,t155770_ok]
  decide +kernel
def t118331 : CertTree := (.dual 2 [(1,p 0x4a103463142908)] [])
theorem t118331_ok : checkTreeNode 11 72 11 [1,5,9,0,2,0,8,0,4,3] [10] [] t118331 = true := by
  decide +kernel
def t118330 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t118330_ok : checkTreeNode 11 72 11 [1,5,0,0,2,0,8,10,4,3] [9] [] t118330 = true := by
  decide +kernel
def t118329 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t118329_ok : checkTreeNode 11 72 11 [1,5,0,0,2,10,8,0,4,3] [9] [] t118329 = true := by
  decide +kernel
def t118328 : CertTree := (.branch false t155764 [(2,t155765),(5,t155766),(7,t155767)])
theorem t118328_ok : checkTreeNode 11 72 11 [1,5,0,10,2,0,8,0,4,3] [9] [] t118328 = true := by
  dsimp only [t118328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155764_ok,t155765_ok,t155766_ok,t155767_ok]
  decide +kernel
def t118327 : CertTree := (.dual 2 [(1,p 0x4a103463142908)] [])
theorem t118327_ok : checkTreeNode 11 72 11 [1,5,10,0,2,0,8,0,4,3] [9] [] t118327 = true := by
  decide +kernel
def t118326 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t118326_ok : checkTreeNode 11 72 11 [1,5,0,0,2,0,8,0,4,3] [10,9] [] t118326 = true := by
  decide +kernel
def t118325 : CertTree := (.branch false t155760 [(2,t155761),(3,t155762),(6,t155763)])
theorem t118325_ok : checkTreeNode 11 72 11 [1,5,0,0,2,8,0,9,4,3] [] [] t118325 = true := by
  dsimp only [t118325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155760_ok,t155761_ok,t155762_ok,t155763_ok]
  decide +kernel
def t118324 : CertTree := (.branch false t155756 [(2,t155757),(3,t155758),(7,t155759)])
theorem t118324_ok : checkTreeNode 11 72 11 [1,5,0,0,2,8,9,0,4,3] [] [] t118324 = true := by
  dsimp only [t118324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155756_ok,t155757_ok,t155758_ok,t155759_ok]
  decide +kernel
def t118323 : CertTree := (.advance 3 5 t155755)
theorem t118323_ok : checkTreeNode 11 72 11 [1,5,0,9,2,8,0,0,4,3] [] [] t118323 = true := by
  dsimp only [t118323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155755_ok]
  decide +kernel
def t118322 : CertTree := (.branch false t155751 [(3,t155752),(6,t155753),(7,t155754)])
theorem t118322_ok : checkTreeNode 11 72 11 [1,5,9,0,2,8,0,0,4,3] [] [] t118322 = true := by
  dsimp only [t118322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155751_ok,t155752_ok,t155753_ok,t155754_ok]
  decide +kernel
def t118321 : CertTree := (.branch false t155747 [(2,t155748),(5,t155749),(6,t155750)])
theorem t118321_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,0,9,4,3] [] [] t118321 = true := by
  dsimp only [t118321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155747_ok,t155748_ok,t155749_ok,t155750_ok]
  decide +kernel
def t118320 : CertTree := (.branch false t155743 [(2,t155744),(5,t155745),(7,t155746)])
theorem t118320_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,9,0,4,3] [] [] t118320 = true := by
  dsimp only [t118320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155743_ok,t155744_ok,t155745_ok,t155746_ok]
  decide +kernel
def t118319 : CertTree := (.advance 4 6 t155742)
theorem t118319_ok : checkTreeNode 11 72 11 [1,5,0,8,2,9,0,0,4,3] [] [] t118319 = true := by
  dsimp only [t118319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155742_ok]
  decide +kernel
def t118318 : CertTree := (.branch false t155738 [(5,t155739),(6,t155740),(7,t155741)])
theorem t118318_ok : checkTreeNode 11 72 11 [1,5,9,8,2,0,0,0,4,3] [] [] t118318 = true := by
  dsimp only [t118318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155738_ok,t155739_ok,t155740_ok,t155741_ok]
  decide +kernel
def t118317 : CertTree := (.conflictDup 0 3 7 9)
theorem t118317_ok : checkTreeNode 11 72 11 [1,5,8,0,2,0,9,10,4,3] [] [] t118317 = true := by
  decide +kernel
def t118316 : CertTree := (.branch false t155735 [(3,t155736),(7,t155737)])
theorem t118316_ok : checkTreeNode 11 72 11 [1,5,8,0,2,10,9,0,4,3] [] [] t118316 = true := by
  dsimp only [t118316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155735_ok,t155736_ok,t155737_ok]
  decide +kernel
def t118315 : CertTree := (.branch false t155732 [(5,t155733),(7,t155734)])
theorem t118315_ok : checkTreeNode 11 72 11 [1,5,8,10,2,0,9,0,4,3] [] [] t118315 = true := by
  dsimp only [t118315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155732_ok,t155733_ok,t155734_ok]
  decide +kernel
def t118314 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t118314_ok : checkTreeNode 11 72 11 [1,5,8,0,2,0,9,0,4,3] [10] [] t118314 = true := by
  decide +kernel
def t118313 : CertTree := (.conflictDup 0 3 7 9)
theorem t118313_ok : checkTreeNode 11 72 11 [1,5,8,0,2,9,0,10,4,3] [] [] t118313 = true := by
  decide +kernel
def t118312 : CertTree := (.advance 4 6 t155731)
theorem t118312_ok : checkTreeNode 11 72 11 [1,5,8,0,2,9,10,0,4,3] [] [] t118312 = true := by
  dsimp only [t118312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155731_ok]
  decide +kernel
def t118311 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t118311_ok : checkTreeNode 11 72 11 [1,5,8,10,2,9,0,0,4,3] [] [] t118311 = true := by
  decide +kernel
def t118310 : CertTree := (.dual 4 [(1,p 0x2678e73073942908),(1,p 0x4c739c2908)] [])
theorem t118310_ok : checkTreeNode 11 72 11 [1,5,8,0,2,9,0,0,4,3] [10] [] t118310 = true := by
  decide +kernel
def t118309 : CertTree := (.conflictDup 2 4 7 10)
theorem t118309_ok : checkTreeNode 11 72 11 [1,5,8,9,2,0,0,10,4,3] [] [] t118309 = true := by
  decide +kernel
def t118308 : CertTree := (.advance 3 5 t155730)
theorem t118308_ok : checkTreeNode 11 72 11 [1,5,8,9,2,0,10,0,4,3] [] [] t118308 = true := by
  dsimp only [t118308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155730_ok]
  decide +kernel
def t118307 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t118307_ok : checkTreeNode 11 72 11 [1,5,8,9,2,10,0,0,4,3] [] [] t118307 = true := by
  decide +kernel
def t118306 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t118306_ok : checkTreeNode 11 72 11 [1,5,8,9,2,0,0,0,4,3] [10] [] t118306 = true := by
  decide +kernel
def t79797 : CertTree := (.branch false t118355 [(2,t118356),(3,t118357),(5,t118358)])
theorem t79797_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,9,8,4,3] [] [] t79797 = true := by
  dsimp only [t79797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118355_ok,t118356_ok,t118357_ok,t118358_ok]
  decide +kernel
def t79796 : CertTree := (.branch false t118351 [(2,t118352),(3,t118353),(6,t118354)])
theorem t79796_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,0,8,4,3] [] [] t79796 = true := by
  dsimp only [t79796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118351_ok,t118352_ok,t118353_ok,t118354_ok]
  decide +kernel
def t79795 : CertTree := (.branch false t118347 [(2,t118348),(5,t118349),(6,t118350)])
theorem t79795_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,0,8,4,3] [] [] t79795 = true := by
  dsimp only [t79795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118347_ok,t118348_ok,t118349_ok,t118350_ok]
  decide +kernel
def t79794 : CertTree := (.conflictDup 0 3 7 10)
theorem t79794_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,0,8,4,3] [] [] t79794 = true := by
  decide +kernel
def t79793 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t79793_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,0,8,4,3] [9] [] t79793 = true := by
  decide +kernel
def t79792 : CertTree := (.branch false t118343 [(2,t118344),(3,t118345),(5,t118346)])
theorem t79792_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,8,9,4,3] [] [] t79792 = true := by
  dsimp only [t79792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118343_ok,t118344_ok,t118345_ok,t118346_ok]
  decide +kernel
def t79791 : CertTree := (.branch false t118339 [(2,t118340),(3,t118341),(7,t118342)])
theorem t79791_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,8,0,4,3] [] [] t79791 = true := by
  dsimp only [t79791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118339_ok,t118340_ok,t118341_ok,t118342_ok]
  decide +kernel
def t79790 : CertTree := (.branch false t118335 [(2,t118336),(5,t118337),(7,t118338)])
theorem t79790_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,8,0,4,3] [] [] t79790 = true := by
  dsimp only [t79790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118335_ok,t118336_ok,t118337_ok,t118338_ok]
  decide +kernel
def t79789 : CertTree := (.branch false t118331 [(3,t118332),(5,t118333),(7,t118334)])
theorem t79789_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,8,0,4,3] [] [] t79789 = true := by
  dsimp only [t79789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118331_ok,t118332_ok,t118333_ok,t118334_ok]
  decide +kernel
def t79788 : CertTree := (.branch false t118326 [(2,t118327),(3,t118328),(5,t118329),(7,t118330)])
theorem t79788_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,8,0,4,3] [9] [] t79788 = true := by
  dsimp only [t79788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118326_ok,t118327_ok,t118328_ok,t118329_ok,t118330_ok]
  decide +kernel
def t79787 : CertTree := (.advance 4 6 t118325)
theorem t79787_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,0,9,4,3] [] [] t79787 = true := by
  dsimp only [t79787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118325_ok]
  decide +kernel
def t79786 : CertTree := (.advance 4 6 t118324)
theorem t79786_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,9,0,4,3] [] [] t79786 = true := by
  dsimp only [t79786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118324_ok]
  decide +kernel
def t79785 : CertTree := (.advance 4 6 t118323)
theorem t79785_ok : checkTreeNode 11 72 10 [1,5,0,9,2,8,0,0,4,3] [] [] t79785 = true := by
  dsimp only [t79785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118323_ok]
  decide +kernel
def t79784 : CertTree := (.advance 4 6 t118322)
theorem t79784_ok : checkTreeNode 11 72 10 [1,5,9,0,2,8,0,0,4,3] [] [] t79784 = true := by
  dsimp only [t79784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118322_ok]
  decide +kernel
def t79783 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t79783_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,0,0,4,3] [9] [] t79783 = true := by
  decide +kernel
def t79782 : CertTree := (.advance 3 5 t118321)
theorem t79782_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,0,9,4,3] [] [] t79782 = true := by
  dsimp only [t79782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118321_ok]
  decide +kernel
def t79781 : CertTree := (.advance 3 5 t118320)
theorem t79781_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,9,0,4,3] [] [] t79781 = true := by
  dsimp only [t79781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118320_ok]
  decide +kernel
def t79780 : CertTree := (.advance 3 5 t118319)
theorem t79780_ok : checkTreeNode 11 72 10 [1,5,0,8,2,9,0,0,4,3] [] [] t79780 = true := by
  dsimp only [t79780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118319_ok]
  decide +kernel
def t79779 : CertTree := (.advance 3 5 t118318)
theorem t79779_ok : checkTreeNode 11 72 10 [1,5,9,8,2,0,0,0,4,3] [] [] t79779 = true := by
  dsimp only [t79779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118318_ok]
  decide +kernel
def t79778 : CertTree := (.dual 9999 [(714,p 0x5553c731431882c518828c2),(2857,p 0x4cf34631418c6),(715,p 0x3c631818c6)] [])
theorem t79778_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,0,0,4,3] [9] [] t79778 = true := by
  decide +kernel
def t79777 : CertTree := (.conflictDup 1 3 7 9)
theorem t79777_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,0,9,4,3] [] [] t79777 = true := by
  decide +kernel
def t79776 : CertTree := (.branch false t118314 [(3,t118315),(5,t118316),(7,t118317)])
theorem t79776_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,9,0,4,3] [] [] t79776 = true := by
  dsimp only [t79776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118314_ok,t118315_ok,t118316_ok,t118317_ok]
  decide +kernel
def t79775 : CertTree := (.branch false t118310 [(3,t118311),(6,t118312),(7,t118313)])
theorem t79775_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,0,0,4,3] [] [] t79775 = true := by
  dsimp only [t79775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118310_ok,t118311_ok,t118312_ok,t118313_ok]
  decide +kernel
def t79774 : CertTree := (.branch false t118306 [(5,t118307),(6,t118308),(7,t118309)])
theorem t79774_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,0,0,4,3] [] [] t79774 = true := by
  dsimp only [t79774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118306_ok,t118307_ok,t118308_ok,t118309_ok]
  decide +kernel
def t79773 : CertTree := (.dual 5 [(1,p 0x153cf18c5162106),(1,p 0x4cf3463142908)] [])
theorem t79773_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,0,0,4,3] [9] [] t79773 = true := by
  decide +kernel
def t46270 : CertTree := (.branch false t79793 [(2,t79794),(3,t79795),(5,t79796),(6,t79797)])
theorem t46270_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,8,4,3] [] [] t46270 = true := by
  dsimp only [t46270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79793_ok,t79794_ok,t79795_ok,t79796_ok,t79797_ok]
  decide +kernel
def t46269 : CertTree := (.branch false t79788 [(2,t79789),(3,t79790),(5,t79791),(7,t79792)])
theorem t46269_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,8,0,4,3] [] [] t46269 = true := by
  dsimp only [t46269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79788_ok,t79789_ok,t79790_ok,t79791_ok,t79792_ok]
  decide +kernel
def t46268 : CertTree := (.branch false t79783 [(2,t79784),(3,t79785),(6,t79786),(7,t79787)])
theorem t46268_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,0,0,4,3] [] [] t46268 = true := by
  dsimp only [t46268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79783_ok,t79784_ok,t79785_ok,t79786_ok,t79787_ok]
  decide +kernel
def t46267 : CertTree := (.branch false t79778 [(2,t79779),(5,t79780),(6,t79781),(7,t79782)])
theorem t46267_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,0,0,4,3] [] [] t46267 = true := by
  dsimp only [t46267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79778_ok,t79779_ok,t79780_ok,t79781_ok,t79782_ok]
  decide +kernel
def t46266 : CertTree := (.branch false t79773 [(3,t79774),(5,t79775),(6,t79776),(7,t79777)])
theorem t46266_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,0,0,4,3] [] [] t46266 = true := by
  dsimp only [t46266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79773_ok,t79774_ok,t79775_ok,t79776_ok,t79777_ok]
  decide +kernel
def t46265 : CertTree := (.dual 10001 [(345,p 0xaaa78e628d2c518828c2),(1379,p 0xa9e78c628b1c318818c2),(345,p 0x99e68c628b1c318818c2),(1379,p 0x133cd18c51618c6),(345,p 0x113cd18c51618c6)] [])
theorem t46265_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,0,4,3] [8] [] t46265 = true := by
  decide +kernel
def t22993 : CertTree := (.branch false t46265 [(2,t46266),(3,t46267),(5,t46268),(6,t46269),(7,t46270)])
theorem t22993_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,0,0,4,3] [] [] t22993 = true := by
  dsimp only [t22993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46265_ok,t46266_ok,t46267_ok,t46268_ok,t46269_ok,t46270_ok]
  decide +kernel
def t8872 : CertTree := (.advance 8 10 t22993)
theorem t8872_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,0,0,4,3] [] [] t8872 = true := by
  dsimp only [t8872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22993_ok]
  decide +kernel
def t2678 : CertTree := (.advance 0 2 t8872)
theorem t2678_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,0,0,4,3] [] [] t2678 = true := by
  dsimp only [t2678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8872_ok]
  decide +kernel
end Pure11L72
