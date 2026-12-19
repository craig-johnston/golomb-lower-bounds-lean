import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225881 : CertTree := (.conflictDup 1 3 6 8)
theorem t225881_ok : checkTreeNode 11 72 16 [1,2,15,6,8,11,10,7,5,4] [13] [] t225881 = true := by
  decide +kernel
def t225880 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225880_ok : checkTreeNode 11 72 16 [1,2,0,6,8,11,10,7,5,4] [15,13] [] t225880 = true := by
  decide +kernel
def t220481 : CertTree := (.branch false t225880 [(2,t225881)])
theorem t220481_ok : checkTreeNode 11 72 15 [1,2,0,6,8,11,10,7,5,4] [13] [] t220481 = true := by
  dsimp only [t220481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225880_ok,t225881_ok]
  decide +kernel
def t220480 : CertTree := (.conflictDup 2 4 7 10)
theorem t220480_ok : checkTreeNode 11 72 15 [1,2,14,6,7,10,8,11,5,4] [12] [] t220480 = true := by
  decide +kernel
def t220479 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220479_ok : checkTreeNode 11 72 15 [1,2,0,6,7,10,8,11,5,4] [14,12] [] t220479 = true := by
  decide +kernel
def t208031 : CertTree := (.conflictDup 0 3 7 10)
theorem t208031_ok : checkTreeNode 11 72 14 [1,2,13,6,11,10,8,7,5,4] [] [] t208031 = true := by
  decide +kernel
def t208030 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t208030_ok : checkTreeNode 11 72 14 [1,2,0,6,11,10,8,7,5,4] [13] [] t208030 = true := by
  decide +kernel
def t208029 : CertTree := (.conflictDup 0 3 7 10)
theorem t208029_ok : checkTreeNode 11 72 14 [1,2,13,6,8,11,10,7,5,4] [] [] t208029 = true := by
  decide +kernel
def t208028 : CertTree := (.advance 3 5 t220481)
theorem t208028_ok : checkTreeNode 11 72 14 [1,2,0,6,8,11,10,7,5,4] [13] [] t208028 = true := by
  dsimp only [t208028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220481_ok]
  decide +kernel
def t208027 : CertTree := (.branch false t220479 [(2,t220480)])
theorem t208027_ok : checkTreeNode 11 72 14 [1,2,0,6,7,10,8,11,5,4] [12] [] t208027 = true := by
  dsimp only [t208027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220479_ok,t220480_ok]
  decide +kernel
def t184412 : CertTree := (.branch false t208030 [(2,t208031)])
theorem t184412_ok : checkTreeNode 11 72 13 [1,2,0,6,11,10,8,7,5,4] [] [] t184412 = true := by
  dsimp only [t184412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208030_ok,t208031_ok]
  decide +kernel
def t184411 : CertTree := (.branch false t208028 [(2,t208029)])
theorem t184411_ok : checkTreeNode 11 72 13 [1,2,0,6,8,11,10,7,5,4] [] [] t184411 = true := by
  dsimp only [t184411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208028_ok,t208029_ok]
  decide +kernel
def t184410 : CertTree := (.conflictDup 1 4 6 9)
theorem t184410_ok : checkTreeNode 11 72 13 [1,2,12,6,10,11,7,8,5,4] [] [] t184410 = true := by
  decide +kernel
def t184409 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t184409_ok : checkTreeNode 11 72 13 [1,2,0,6,10,11,7,8,5,4] [12] [] t184409 = true := by
  decide +kernel
def t184408 : CertTree := (.conflictDup 2 4 7 9)
theorem t184408_ok : checkTreeNode 11 72 13 [1,2,11,6,10,8,7,12,5,4] [] [] t184408 = true := by
  decide +kernel
def t184407 : CertTree := (.dual 11 [(1,p 0x54a41c420c),(1,p 0x2a420e)] [])
theorem t184407_ok : checkTreeNode 11 72 13 [1,2,11,6,10,8,7,0,5,4] [12] [] t184407 = true := by
  decide +kernel
def t184406 : CertTree := (.conflictDup 3 6 6 9)
theorem t184406_ok : checkTreeNode 11 72 13 [1,2,0,6,10,8,7,12,5,4] [11] [] t184406 = true := by
  decide +kernel
def t184405 : CertTree := (.conflictDup 0 3 5 7)
theorem t184405_ok : checkTreeNode 11 72 13 [1,2,12,6,10,8,7,0,5,4] [11] [] t184405 = true := by
  decide +kernel
def t184404 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184404_ok : checkTreeNode 11 72 13 [1,2,0,6,10,8,7,0,5,4] [12,11] [] t184404 = true := by
  decide +kernel
def t184403 : CertTree := (.conflictDup 3 5 7 9)
theorem t184403_ok : checkTreeNode 11 72 13 [1,2,0,6,11,8,7,12,5,4] [10] [] t184403 = true := by
  decide +kernel
def t184402 : CertTree := (.conflictDup 0 3 5 7)
theorem t184402_ok : checkTreeNode 11 72 13 [1,2,12,6,11,8,7,0,5,4] [10] [] t184402 = true := by
  decide +kernel
def t184401 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184401_ok : checkTreeNode 11 72 13 [1,2,0,6,11,8,7,0,5,4] [12,10] [] t184401 = true := by
  decide +kernel
def t184400 : CertTree := (.conflictDup 5 7 7 10)
theorem t184400_ok : checkTreeNode 11 72 13 [1,2,0,6,8,12,7,10,5,4] [11] [] t184400 = true := by
  decide +kernel
def t184399 : CertTree := (.conflictDup 0 3 7 9)
theorem t184399_ok : checkTreeNode 11 72 13 [1,2,12,6,8,0,7,10,5,4] [11] [] t184399 = true := by
  decide +kernel
def t184398 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184398_ok : checkTreeNode 11 72 13 [1,2,0,6,8,0,7,10,5,4] [12,11] [] t184398 = true := by
  decide +kernel
def t184397 : CertTree := (.conflictDup 5 7 7 9)
theorem t184397_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,7,12,5,4] [11] [] t184397 = true := by
  decide +kernel
def t184396 : CertTree := (.conflictDup 2 4 4 6)
theorem t184396_ok : checkTreeNode 11 72 13 [1,2,12,6,8,10,7,0,5,4] [11] [] t184396 = true := by
  decide +kernel
def t184395 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184395_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,7,0,5,4] [12,11] [] t184395 = true := by
  decide +kernel
def t184394 : CertTree := (.conflictDup 4 6 7 10)
theorem t184394_ok : checkTreeNode 11 72 13 [1,2,0,6,8,12,7,11,5,4] [10] [] t184394 = true := by
  decide +kernel
def t184393 : CertTree := (.conflictDup 1 4 7 10)
theorem t184393_ok : checkTreeNode 11 72 13 [1,2,12,6,8,0,7,11,5,4] [10] [] t184393 = true := by
  decide +kernel
def t184392 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184392_ok : checkTreeNode 11 72 13 [1,2,0,6,8,0,7,11,5,4] [12,10] [] t184392 = true := by
  decide +kernel
def t184391 : CertTree := (.conflictDup 4 6 6 8)
theorem t184391_ok : checkTreeNode 11 72 13 [1,2,0,6,8,11,7,12,5,4] [10] [] t184391 = true := by
  decide +kernel
def t184390 : CertTree := (.conflictDup 2 4 5 7)
theorem t184390_ok : checkTreeNode 11 72 13 [1,2,12,6,8,11,7,0,5,4] [10] [] t184390 = true := by
  decide +kernel
def t184389 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184389_ok : checkTreeNode 11 72 13 [1,2,0,6,8,11,7,0,5,4] [12,10] [] t184389 = true := by
  decide +kernel
def t184388 : CertTree := (.conflictDup 4 6 7 9)
theorem t184388_ok : checkTreeNode 11 72 13 [1,2,0,6,10,7,8,12,5,4] [11] [] t184388 = true := by
  decide +kernel
def t184387 : CertTree := (.conflictDup 0 3 5 7)
theorem t184387_ok : checkTreeNode 11 72 13 [1,2,12,6,10,7,8,0,5,4] [11] [] t184387 = true := by
  decide +kernel
def t184386 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184386_ok : checkTreeNode 11 72 13 [1,2,0,6,10,7,8,0,5,4] [12,11] [] t184386 = true := by
  decide +kernel
def t184385 : CertTree := (.conflictDup 3 5 7 9)
theorem t184385_ok : checkTreeNode 11 72 13 [1,2,0,6,11,7,8,12,5,4] [10] [] t184385 = true := by
  decide +kernel
def t184384 : CertTree := (.conflictDup 0 3 5 7)
theorem t184384_ok : checkTreeNode 11 72 13 [1,2,12,6,11,7,8,0,5,4] [10] [] t184384 = true := by
  decide +kernel
def t184383 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184383_ok : checkTreeNode 11 72 13 [1,2,0,6,11,7,8,0,5,4] [12,10] [] t184383 = true := by
  decide +kernel
def t184382 : CertTree := (.conflictDup 3 6 7 10)
theorem t184382_ok : checkTreeNode 11 72 13 [1,2,0,6,8,7,10,12,5,4] [11] [] t184382 = true := by
  decide +kernel
def t184381 : CertTree := (.conflictDup 0 3 4 6)
theorem t184381_ok : checkTreeNode 11 72 13 [1,2,12,6,8,7,10,0,5,4] [11] [] t184381 = true := by
  decide +kernel
def t184380 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184380_ok : checkTreeNode 11 72 13 [1,2,0,6,8,7,10,0,5,4] [12,11] [] t184380 = true := by
  decide +kernel
def t184379 : CertTree := (.conflictDup 3 6 7 10)
theorem t184379_ok : checkTreeNode 11 72 13 [1,2,0,6,8,7,11,12,5,4] [10] [] t184379 = true := by
  decide +kernel
def t184378 : CertTree := (.conflictDup 2 4 5 7)
theorem t184378_ok : checkTreeNode 11 72 13 [1,2,12,6,8,7,11,0,5,4] [10] [] t184378 = true := by
  decide +kernel
def t184377 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184377_ok : checkTreeNode 11 72 13 [1,2,0,6,8,7,11,0,5,4] [12,10] [] t184377 = true := by
  decide +kernel
def t184376 : CertTree := (.conflictDup 4 6 7 10)
theorem t184376_ok : checkTreeNode 11 72 13 [1,2,0,6,7,12,8,10,5,4] [11] [] t184376 = true := by
  decide +kernel
def t184375 : CertTree := (.conflictDup 0 3 7 9)
theorem t184375_ok : checkTreeNode 11 72 13 [1,2,12,6,7,0,8,10,5,4] [11] [] t184375 = true := by
  decide +kernel
def t184374 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184374_ok : checkTreeNode 11 72 13 [1,2,0,6,7,0,8,10,5,4] [12,11] [] t184374 = true := by
  decide +kernel
def t184373 : CertTree := (.conflictDup 1 4 7 10)
theorem t184373_ok : checkTreeNode 11 72 13 [1,2,12,6,7,10,8,11,5,4] [] [] t184373 = true := by
  decide +kernel
def t184372 : CertTree := (.advance 3 5 t208027)
theorem t184372_ok : checkTreeNode 11 72 13 [1,2,0,6,7,10,8,11,5,4] [12] [] t184372 = true := by
  dsimp only [t184372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208027_ok]
  decide +kernel
def t184371 : CertTree := (.conflictDup 4 6 7 9)
theorem t184371_ok : checkTreeNode 11 72 13 [1,2,0,6,7,10,8,12,5,4] [11] [] t184371 = true := by
  decide +kernel
def t184370 : CertTree := (.conflictDup 2 4 5 7)
theorem t184370_ok : checkTreeNode 11 72 13 [1,2,12,6,7,10,8,0,5,4] [11] [] t184370 = true := by
  decide +kernel
def t184369 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184369_ok : checkTreeNode 11 72 13 [1,2,0,6,7,10,8,0,5,4] [12,11] [] t184369 = true := by
  decide +kernel
def t184368 : CertTree := (.conflictDup 3 6 7 10)
theorem t184368_ok : checkTreeNode 11 72 13 [1,2,0,6,7,8,10,12,5,4] [11] [] t184368 = true := by
  decide +kernel
def t184367 : CertTree := (.conflictDup 2 4 5 7)
theorem t184367_ok : checkTreeNode 11 72 13 [1,2,12,6,7,8,10,0,5,4] [11] [] t184367 = true := by
  decide +kernel
def t184366 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184366_ok : checkTreeNode 11 72 13 [1,2,0,6,7,8,10,0,5,4] [12,11] [] t184366 = true := by
  decide +kernel
def t184365 : CertTree := (.conflictDup 3 6 7 10)
theorem t184365_ok : checkTreeNode 11 72 13 [1,2,0,6,7,8,11,12,5,4] [10] [] t184365 = true := by
  decide +kernel
def t184364 : CertTree := (.conflictDup 0 3 4 6)
theorem t184364_ok : checkTreeNode 11 72 13 [1,2,12,6,7,8,11,0,5,4] [10] [] t184364 = true := by
  decide +kernel
def t184363 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184363_ok : checkTreeNode 11 72 13 [1,2,0,6,7,8,11,0,5,4] [12,10] [] t184363 = true := by
  decide +kernel
def t152342 : CertTree := (.advance 7 9 t184412)
theorem t152342_ok : checkTreeNode 11 72 12 [1,2,0,6,11,10,8,7,5,4] [] [] t152342 = true := by
  dsimp only [t152342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184412_ok]
  decide +kernel
def t152341 : CertTree := (.conflictDup 0 4 6 9)
theorem t152341_ok : checkTreeNode 11 72 12 [1,2,11,6,0,10,8,7,5,4] [] [] t152341 = true := by
  decide +kernel
def t152340 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t152340_ok : checkTreeNode 11 72 12 [1,2,0,6,0,10,8,7,5,4] [11] [] t152340 = true := by
  decide +kernel
def t152339 : CertTree := (.conflictDup 3 5 6 8)
theorem t152339_ok : checkTreeNode 11 72 12 [1,2,0,6,11,8,10,7,5,4] [] [] t152339 = true := by
  decide +kernel
def t152338 : CertTree := (.conflictDup 2 4 6 8)
theorem t152338_ok : checkTreeNode 11 72 12 [1,2,11,6,0,8,10,7,5,4] [] [] t152338 = true := by
  decide +kernel
def t152337 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t152337_ok : checkTreeNode 11 72 12 [1,2,0,6,0,8,10,7,5,4] [11] [] t152337 = true := by
  decide +kernel
def t152336 : CertTree := (.advance 7 9 t184411)
theorem t152336_ok : checkTreeNode 11 72 12 [1,2,0,6,8,11,10,7,5,4] [] [] t152336 = true := by
  dsimp only [t152336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184411_ok]
  decide +kernel
def t152335 : CertTree := (.conflictDup 2 4 6 8)
theorem t152335_ok : checkTreeNode 11 72 12 [1,2,11,6,8,0,10,7,5,4] [] [] t152335 = true := by
  decide +kernel
def t152334 : CertTree := (.dual 10000 [(3333,p 0x318c1c318818c2),(6667,p 0x318c)] [])
theorem t152334_ok : checkTreeNode 11 72 12 [1,2,0,6,8,0,10,7,5,4] [11] [] t152334 = true := by
  decide +kernel
def t152333 : CertTree := (.conflictDup 4 6 6 8)
theorem t152333_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,11,7,5,4] [] [] t152333 = true := by
  decide +kernel
def t152332 : CertTree := (.conflictDup 0 3 3 5)
theorem t152332_ok : checkTreeNode 11 72 12 [1,2,11,6,8,10,0,7,5,4] [] [] t152332 = true := by
  decide +kernel
def t152331 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t152331_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,0,7,5,4] [11] [] t152331 = true := by
  decide +kernel
def t152330 : CertTree := (.branch false t184409 [(2,t184410)])
theorem t152330_ok : checkTreeNode 11 72 12 [1,2,0,6,10,11,7,8,5,4] [] [] t152330 = true := by
  dsimp only [t152330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184409_ok,t184410_ok]
  decide +kernel
def t152329 : CertTree := (.conflictDup 2 4 7 10)
theorem t152329_ok : checkTreeNode 11 72 12 [1,2,11,6,10,0,7,8,5,4] [] [] t152329 = true := by
  decide +kernel
def t152328 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t152328_ok : checkTreeNode 11 72 12 [1,2,0,6,10,0,7,8,5,4] [11] [] t152328 = true := by
  decide +kernel
def t152327 : CertTree := (.conflictDup 3 5 7 9)
theorem t152327_ok : checkTreeNode 11 72 12 [1,2,0,6,10,8,7,11,5,4] [] [] t152327 = true := by
  decide +kernel
def t152326 : CertTree := (.branch false t184407 [(7,t184408)])
theorem t152326_ok : checkTreeNode 11 72 12 [1,2,11,6,10,8,7,0,5,4] [] [] t152326 = true := by
  dsimp only [t152326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184407_ok,t184408_ok]
  decide +kernel
def t152325 : CertTree := (.branch false t184404 [(2,t184405),(7,t184406)])
theorem t152325_ok : checkTreeNode 11 72 12 [1,2,0,6,10,8,7,0,5,4] [11] [] t152325 = true := by
  dsimp only [t152325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184404_ok,t184405_ok,t184406_ok]
  decide +kernel
def t152324 : CertTree := (.conflictDup 2 4 7 9)
theorem t152324_ok : checkTreeNode 11 72 12 [1,2,10,6,0,8,7,11,5,4] [] [] t152324 = true := by
  decide +kernel
def t152323 : CertTree := (.conflictDup 0 4 4 6)
theorem t152323_ok : checkTreeNode 11 72 12 [1,2,10,6,11,8,7,0,5,4] [] [] t152323 = true := by
  decide +kernel
def t152322 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t152322_ok : checkTreeNode 11 72 12 [1,2,10,6,0,8,7,0,5,4] [11] [] t152322 = true := by
  decide +kernel
def t152321 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t152321_ok : checkTreeNode 11 72 12 [1,2,0,6,0,8,7,11,5,4] [10] [] t152321 = true := by
  decide +kernel
def t152320 : CertTree := (.branch false t184401 [(2,t184402),(7,t184403)])
theorem t152320_ok : checkTreeNode 11 72 12 [1,2,0,6,11,8,7,0,5,4] [10] [] t152320 = true := by
  dsimp only [t152320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184401_ok,t184402_ok,t184403_ok]
  decide +kernel
def t152319 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t152319_ok : checkTreeNode 11 72 12 [1,2,11,6,0,8,7,0,5,4] [10] [] t152319 = true := by
  decide +kernel
def t152318 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t152318_ok : checkTreeNode 11 72 12 [1,2,0,6,0,8,7,0,5,4] [11,10] [] t152318 = true := by
  decide +kernel
def t152317 : CertTree := (.conflictDup 4 6 7 10)
theorem t152317_ok : checkTreeNode 11 72 12 [1,2,0,6,8,11,7,10,5,4] [] [] t152317 = true := by
  decide +kernel
def t152316 : CertTree := (.conflictDup 1 4 7 10)
theorem t152316_ok : checkTreeNode 11 72 12 [1,2,11,6,8,0,7,10,5,4] [] [] t152316 = true := by
  decide +kernel
def t152315 : CertTree := (.branch false t184398 [(2,t184399),(5,t184400)])
theorem t152315_ok : checkTreeNode 11 72 12 [1,2,0,6,8,0,7,10,5,4] [11] [] t152315 = true := by
  dsimp only [t152315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184398_ok,t184399_ok,t184400_ok]
  decide +kernel
def t152314 : CertTree := (.conflictDup 4 6 6 8)
theorem t152314_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,7,11,5,4] [] [] t152314 = true := by
  decide +kernel
def t152313 : CertTree := (.conflictDup 2 4 5 7)
theorem t152313_ok : checkTreeNode 11 72 12 [1,2,11,6,8,10,7,0,5,4] [] [] t152313 = true := by
  decide +kernel
def t152312 : CertTree := (.branch false t184395 [(2,t184396),(7,t184397)])
theorem t152312_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,7,0,5,4] [11] [] t152312 = true := by
  dsimp only [t152312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184395_ok,t184396_ok,t184397_ok]
  decide +kernel
def t152311 : CertTree := (.conflictDup 2 4 7 9)
theorem t152311_ok : checkTreeNode 11 72 12 [1,2,10,6,8,0,7,11,5,4] [] [] t152311 = true := by
  decide +kernel
def t152310 : CertTree := (.conflictDup 1 4 5 7)
theorem t152310_ok : checkTreeNode 11 72 12 [1,2,10,6,8,11,7,0,5,4] [] [] t152310 = true := by
  decide +kernel
def t152309 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t152309_ok : checkTreeNode 11 72 12 [1,2,10,6,8,0,7,0,5,4] [11] [] t152309 = true := by
  decide +kernel
def t152308 : CertTree := (.branch false t184392 [(2,t184393),(5,t184394)])
theorem t152308_ok : checkTreeNode 11 72 12 [1,2,0,6,8,0,7,11,5,4] [10] [] t152308 = true := by
  dsimp only [t152308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184392_ok,t184393_ok,t184394_ok]
  decide +kernel
def t152307 : CertTree := (.branch false t184389 [(2,t184390),(7,t184391)])
theorem t152307_ok : checkTreeNode 11 72 12 [1,2,0,6,8,11,7,0,5,4] [10] [] t152307 = true := by
  dsimp only [t152307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184389_ok,t184390_ok,t184391_ok]
  decide +kernel
def t152306 : CertTree := (.conflictDup 0 3 3 5)
theorem t152306_ok : checkTreeNode 11 72 12 [1,2,11,6,8,0,7,0,5,4] [10] [] t152306 = true := by
  decide +kernel
def t152305 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t152305_ok : checkTreeNode 11 72 12 [1,2,0,6,8,0,7,0,5,4] [11,10] [] t152305 = true := by
  decide +kernel
def t152304 : CertTree := (.conflictDup 3 5 7 9)
theorem t152304_ok : checkTreeNode 11 72 12 [1,2,0,6,10,7,8,11,5,4] [] [] t152304 = true := by
  decide +kernel
def t152303 : CertTree := (.conflictDup 2 4 4 6)
theorem t152303_ok : checkTreeNode 11 72 12 [1,2,11,6,10,7,8,0,5,4] [] [] t152303 = true := by
  decide +kernel
def t152302 : CertTree := (.branch false t184386 [(2,t184387),(7,t184388)])
theorem t152302_ok : checkTreeNode 11 72 12 [1,2,0,6,10,7,8,0,5,4] [11] [] t152302 = true := by
  dsimp only [t152302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184386_ok,t184387_ok,t184388_ok]
  decide +kernel
def t152301 : CertTree := (.conflictDup 2 4 7 9)
theorem t152301_ok : checkTreeNode 11 72 12 [1,2,10,6,0,7,8,11,5,4] [] [] t152301 = true := by
  decide +kernel
def t152300 : CertTree := (.conflictDup 1 4 4 6)
theorem t152300_ok : checkTreeNode 11 72 12 [1,2,10,6,11,7,8,0,5,4] [] [] t152300 = true := by
  decide +kernel
def t152299 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t152299_ok : checkTreeNode 11 72 12 [1,2,10,6,0,7,8,0,5,4] [11] [] t152299 = true := by
  decide +kernel
def t152298 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t152298_ok : checkTreeNode 11 72 12 [1,2,0,6,0,7,8,11,5,4] [10] [] t152298 = true := by
  decide +kernel
def t152297 : CertTree := (.branch false t184383 [(2,t184384),(7,t184385)])
theorem t152297_ok : checkTreeNode 11 72 12 [1,2,0,6,11,7,8,0,5,4] [10] [] t152297 = true := by
  dsimp only [t152297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184383_ok,t184384_ok,t184385_ok]
  decide +kernel
def t152296 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t152296_ok : checkTreeNode 11 72 12 [1,2,11,6,0,7,8,0,5,4] [10] [] t152296 = true := by
  decide +kernel
def t152295 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t152295_ok : checkTreeNode 11 72 12 [1,2,0,6,0,7,8,0,5,4] [11,10] [] t152295 = true := by
  decide +kernel
def t152294 : CertTree := (.conflictDup 3 6 6 8)
theorem t152294_ok : checkTreeNode 11 72 12 [1,2,0,6,8,7,10,11,5,4] [] [] t152294 = true := by
  decide +kernel
def t152293 : CertTree := (.conflictDup 2 4 5 7)
theorem t152293_ok : checkTreeNode 11 72 12 [1,2,11,6,8,7,10,0,5,4] [] [] t152293 = true := by
  decide +kernel
def t152292 : CertTree := (.branch false t184380 [(2,t184381),(7,t184382)])
theorem t152292_ok : checkTreeNode 11 72 12 [1,2,0,6,8,7,10,0,5,4] [11] [] t152292 = true := by
  dsimp only [t152292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184380_ok,t184381_ok,t184382_ok]
  decide +kernel
def t152291 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t152291_ok : checkTreeNode 11 72 12 [1,2,0,6,8,7,0,11,5,4] [10] [] t152291 = true := by
  decide +kernel
def t152290 : CertTree := (.branch false t184377 [(2,t184378),(7,t184379)])
theorem t152290_ok : checkTreeNode 11 72 12 [1,2,0,6,8,7,11,0,5,4] [10] [] t152290 = true := by
  dsimp only [t152290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184377_ok,t184378_ok,t184379_ok]
  decide +kernel
def t152289 : CertTree := (.conflictDup 0 3 3 5)
theorem t152289_ok : checkTreeNode 11 72 12 [1,2,11,6,8,7,0,0,5,4] [10] [] t152289 = true := by
  decide +kernel
def t152288 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t152288_ok : checkTreeNode 11 72 12 [1,2,0,6,8,7,0,0,5,4] [11,10] [] t152288 = true := by
  decide +kernel
def t152287 : CertTree := (.conflictDup 5 7 7 10)
theorem t152287_ok : checkTreeNode 11 72 12 [1,2,0,6,7,11,8,10,5,4] [] [] t152287 = true := by
  decide +kernel
def t152286 : CertTree := (.conflictDup 1 4 7 10)
theorem t152286_ok : checkTreeNode 11 72 12 [1,2,11,6,7,0,8,10,5,4] [] [] t152286 = true := by
  decide +kernel
def t152285 : CertTree := (.branch false t184374 [(2,t184375),(5,t184376)])
theorem t152285_ok : checkTreeNode 11 72 12 [1,2,0,6,7,0,8,10,5,4] [11] [] t152285 = true := by
  dsimp only [t152285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184374_ok,t184375_ok,t184376_ok]
  decide +kernel
def t152284 : CertTree := (.branch false t184372 [(2,t184373)])
theorem t152284_ok : checkTreeNode 11 72 12 [1,2,0,6,7,10,8,11,5,4] [] [] t152284 = true := by
  dsimp only [t152284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184372_ok,t184373_ok]
  decide +kernel
def t152283 : CertTree := (.conflictDup 2 4 4 6)
theorem t152283_ok : checkTreeNode 11 72 12 [1,2,11,6,7,10,8,0,5,4] [] [] t152283 = true := by
  decide +kernel
def t152282 : CertTree := (.branch false t184369 [(2,t184370),(7,t184371)])
theorem t152282_ok : checkTreeNode 11 72 12 [1,2,0,6,7,10,8,0,5,4] [11] [] t152282 = true := by
  dsimp only [t152282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184369_ok,t184370_ok,t184371_ok]
  decide +kernel
def t152281 : CertTree := (.conflictDup 3 6 6 8)
theorem t152281_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,10,11,5,4] [] [] t152281 = true := by
  decide +kernel
def t152280 : CertTree := (.conflictDup 1 3 3 5)
theorem t152280_ok : checkTreeNode 11 72 12 [1,2,11,6,7,8,10,0,5,4] [] [] t152280 = true := by
  decide +kernel
def t152279 : CertTree := (.branch false t184366 [(2,t184367),(7,t184368)])
theorem t152279_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,10,0,5,4] [11] [] t152279 = true := by
  dsimp only [t152279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184366_ok,t184367_ok,t184368_ok]
  decide +kernel
def t152278 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t152278_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,0,11,5,4] [10] [] t152278 = true := by
  decide +kernel
def t152277 : CertTree := (.branch false t184363 [(2,t184364),(7,t184365)])
theorem t152277_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,11,0,5,4] [10] [] t152277 = true := by
  dsimp only [t152277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184363_ok,t184364_ok,t184365_ok]
  decide +kernel
def t152276 : CertTree := (.conflictDup 1 3 3 5)
theorem t152276_ok : checkTreeNode 11 72 12 [1,2,11,6,7,8,0,0,5,4] [10] [] t152276 = true := by
  decide +kernel
def t152275 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t152275_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,0,0,5,4] [11,10] [] t152275 = true := by
  decide +kernel
def t114301 : CertTree := (.branch false t152340 [(2,t152341),(4,t152342)])
theorem t114301_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,8,7,5,4] [] [] t114301 = true := by
  dsimp only [t114301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152340_ok,t152341_ok,t152342_ok]
  decide +kernel
def t114300 : CertTree := (.conflictDup 3 5 7 10)
theorem t114300_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,8,7,5,4] [] [] t114300 = true := by
  decide +kernel
def t114299 : CertTree := (.conflictDup 2 4 7 10)
theorem t114299_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,8,7,5,4] [] [] t114299 = true := by
  decide +kernel
def t114298 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t114298_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,8,7,5,4] [10] [] t114298 = true := by
  decide +kernel
def t114297 : CertTree := (.branch false t152337 [(2,t152338),(4,t152339)])
theorem t114297_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,10,7,5,4] [] [] t114297 = true := by
  dsimp only [t114297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152337_ok,t152338_ok,t152339_ok]
  decide +kernel
def t114296 : CertTree := (.conflictDup 3 5 7 10)
theorem t114296_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,0,7,5,4] [] [] t114296 = true := by
  decide +kernel
def t114295 : CertTree := (.conflictDup 2 4 7 10)
theorem t114295_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,0,7,5,4] [] [] t114295 = true := by
  decide +kernel
def t114294 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t114294_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,0,7,5,4] [10] [] t114294 = true := by
  decide +kernel
def t114293 : CertTree := (.branch false t152334 [(2,t152335),(5,t152336)])
theorem t114293_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,10,7,5,4] [] [] t114293 = true := by
  dsimp only [t114293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152334_ok,t152335_ok,t152336_ok]
  decide +kernel
def t114292 : CertTree := (.branch false t152331 [(2,t152332),(6,t152333)])
theorem t114292_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,0,7,5,4] [] [] t114292 = true := by
  dsimp only [t114292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152331_ok,t152332_ok,t152333_ok]
  decide +kernel
def t114291 : CertTree := (.conflictDup 2 4 7 10)
theorem t114291_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,0,7,5,4] [] [] t114291 = true := by
  decide +kernel
def t114290 : CertTree := (.dual 10000 [(3333,p 0x1e318c1c318818c2),(6667,p 0x1e318c)] [])
theorem t114290_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,0,7,5,4] [10] [] t114290 = true := by
  decide +kernel
def t114289 : CertTree := (.conflictDup 5 7 7 10)
theorem t114289_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,7,8,5,4] [] [] t114289 = true := by
  decide +kernel
def t114288 : CertTree := (.branch false t152328 [(2,t152329),(5,t152330)])
theorem t114288_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,7,8,5,4] [] [] t114288 = true := by
  dsimp only [t114288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152328_ok,t152329_ok,t152330_ok]
  decide +kernel
def t114287 : CertTree := (.conflictDup 0 3 7 9)
theorem t114287_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,7,8,5,4] [] [] t114287 = true := by
  decide +kernel
def t114286 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t114286_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,7,8,5,4] [10] [] t114286 = true := by
  decide +kernel
def t114285 : CertTree := (.conflictDup 5 7 7 9)
theorem t114285_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,7,10,5,4] [] [] t114285 = true := by
  decide +kernel
def t114284 : CertTree := (.branch false t152325 [(2,t152326),(7,t152327)])
theorem t114284_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,7,0,5,4] [] [] t114284 = true := by
  dsimp only [t114284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152325_ok,t152326_ok,t152327_ok]
  decide +kernel
def t114283 : CertTree := (.branch false t152322 [(4,t152323),(7,t152324)])
theorem t114283_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,7,0,5,4] [] [] t114283 = true := by
  dsimp only [t114283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152322_ok,t152323_ok,t152324_ok]
  decide +kernel
def t114282 : CertTree := (.branch false t152318 [(2,t152319),(4,t152320),(7,t152321)])
theorem t114282_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,7,0,5,4] [10] [] t114282 = true := by
  dsimp only [t114282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152318_ok,t152319_ok,t152320_ok,t152321_ok]
  decide +kernel
def t114281 : CertTree := (.branch false t152315 [(2,t152316),(5,t152317)])
theorem t114281_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,7,10,5,4] [] [] t114281 = true := by
  dsimp only [t114281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152315_ok,t152316_ok,t152317_ok]
  decide +kernel
def t114280 : CertTree := (.branch false t152312 [(2,t152313),(7,t152314)])
theorem t114280_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,7,0,5,4] [] [] t114280 = true := by
  dsimp only [t114280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152312_ok,t152313_ok,t152314_ok]
  decide +kernel
def t114279 : CertTree := (.branch false t152309 [(5,t152310),(7,t152311)])
theorem t114279_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,7,0,5,4] [] [] t114279 = true := by
  dsimp only [t114279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152309_ok,t152310_ok,t152311_ok]
  decide +kernel
def t114278 : CertTree := (.branch false t152305 [(2,t152306),(5,t152307),(7,t152308)])
theorem t114278_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,7,0,5,4] [10] [] t114278 = true := by
  dsimp only [t114278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152305_ok,t152306_ok,t152307_ok,t152308_ok]
  decide +kernel
def t114277 : CertTree := (.conflictDup 5 7 7 10)
theorem t114277_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,10,8,5,4] [] [] t114277 = true := by
  decide +kernel
def t114276 : CertTree := (.conflictDup 4 6 7 10)
theorem t114276_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,0,8,5,4] [] [] t114276 = true := by
  decide +kernel
def t114275 : CertTree := (.conflictDup 0 3 7 9)
theorem t114275_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,0,8,5,4] [] [] t114275 = true := by
  decide +kernel
def t114274 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t114274_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,0,8,5,4] [10] [] t114274 = true := by
  decide +kernel
def t114273 : CertTree := (.conflictDup 5 7 7 9)
theorem t114273_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,8,10,5,4] [] [] t114273 = true := by
  decide +kernel
def t114272 : CertTree := (.branch false t152302 [(2,t152303),(7,t152304)])
theorem t114272_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,8,0,5,4] [] [] t114272 = true := by
  dsimp only [t114272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152302_ok,t152303_ok,t152304_ok]
  decide +kernel
def t114271 : CertTree := (.branch false t152299 [(4,t152300),(7,t152301)])
theorem t114271_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,8,0,5,4] [] [] t114271 = true := by
  dsimp only [t114271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152299_ok,t152300_ok,t152301_ok]
  decide +kernel
def t114270 : CertTree := (.branch false t152295 [(2,t152296),(4,t152297),(7,t152298)])
theorem t114270_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,8,0,5,4] [10] [] t114270 = true := by
  dsimp only [t114270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152295_ok,t152296_ok,t152297_ok,t152298_ok]
  decide +kernel
def t114269 : CertTree := (.conflictDup 4 6 7 9)
theorem t114269_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,0,10,5,4] [] [] t114269 = true := by
  decide +kernel
def t114268 : CertTree := (.branch false t152292 [(2,t152293),(7,t152294)])
theorem t114268_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,10,0,5,4] [] [] t114268 = true := by
  dsimp only [t114268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152292_ok,t152293_ok,t152294_ok]
  decide +kernel
def t114267 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t114267_ok : checkTreeNode 11 72 11 [1,2,10,6,8,7,0,0,5,4] [] [] t114267 = true := by
  decide +kernel
def t114266 : CertTree := (.branch false t152288 [(2,t152289),(6,t152290),(7,t152291)])
theorem t114266_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,0,0,5,4] [10] [] t114266 = true := by
  dsimp only [t114266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152288_ok,t152289_ok,t152290_ok,t152291_ok]
  decide +kernel
def t114265 : CertTree := (.branch false t152285 [(2,t152286),(5,t152287)])
theorem t114265_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,8,10,5,4] [] [] t114265 = true := by
  dsimp only [t114265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152285_ok,t152286_ok,t152287_ok]
  decide +kernel
def t114264 : CertTree := (.branch false t152282 [(2,t152283),(7,t152284)])
theorem t114264_ok : checkTreeNode 11 72 11 [1,2,0,6,7,10,8,0,5,4] [] [] t114264 = true := by
  dsimp only [t114264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152282_ok,t152283_ok,t152284_ok]
  decide +kernel
def t114263 : CertTree := (.conflictDup 0 3 3 5)
theorem t114263_ok : checkTreeNode 11 72 11 [1,2,10,6,7,0,8,0,5,4] [] [] t114263 = true := by
  decide +kernel
def t114262 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t114262_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,8,0,5,4] [10] [] t114262 = true := by
  decide +kernel
def t114261 : CertTree := (.conflictDup 4 6 7 9)
theorem t114261_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,0,10,5,4] [] [] t114261 = true := by
  decide +kernel
def t114260 : CertTree := (.branch false t152279 [(2,t152280),(7,t152281)])
theorem t114260_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,10,0,5,4] [] [] t114260 = true := by
  dsimp only [t114260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152279_ok,t152280_ok,t152281_ok]
  decide +kernel
def t114259 : CertTree := (.conflictDup 0 3 3 5)
theorem t114259_ok : checkTreeNode 11 72 11 [1,2,10,6,7,8,0,0,5,4] [] [] t114259 = true := by
  decide +kernel
def t114258 : CertTree := (.branch false t152275 [(2,t152276),(6,t152277),(7,t152278)])
theorem t114258_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,0,0,5,4] [10] [] t114258 = true := by
  dsimp only [t114258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152275_ok,t152276_ok,t152277_ok,t152278_ok]
  decide +kernel
def t75516 : CertTree := (.branch false t114298 [(2,t114299),(4,t114300),(5,t114301)])
theorem t75516_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,8,7,5,4] [] [] t75516 = true := by
  dsimp only [t75516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114298_ok,t114299_ok,t114300_ok,t114301_ok]
  decide +kernel
def t75515 : CertTree := (.branch false t114294 [(2,t114295),(4,t114296),(6,t114297)])
theorem t75515_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,0,7,5,4] [] [] t75515 = true := by
  dsimp only [t75515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114294_ok,t114295_ok,t114296_ok,t114297_ok]
  decide +kernel
def t75514 : CertTree := (.branch false t114290 [(2,t114291),(5,t114292),(6,t114293)])
theorem t75514_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,0,7,5,4] [] [] t75514 = true := by
  dsimp only [t75514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114290_ok,t114291_ok,t114292_ok,t114293_ok]
  decide +kernel
def t75513 : CertTree := (.branch false t114286 [(2,t114287),(4,t114288),(5,t114289)])
theorem t75513_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,7,8,5,4] [] [] t75513 = true := by
  dsimp only [t75513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114286_ok,t114287_ok,t114288_ok,t114289_ok]
  decide +kernel
def t75512 : CertTree := (.branch false t114282 [(2,t114283),(4,t114284),(7,t114285)])
theorem t75512_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,7,0,5,4] [] [] t75512 = true := by
  dsimp only [t75512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114282_ok,t114283_ok,t114284_ok,t114285_ok]
  decide +kernel
def t75511 : CertTree := (.branch false t114278 [(2,t114279),(5,t114280),(7,t114281)])
theorem t75511_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,7,0,5,4] [] [] t75511 = true := by
  dsimp only [t75511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114278_ok,t114279_ok,t114280_ok,t114281_ok]
  decide +kernel
def t75510 : CertTree := (.branch false t114274 [(2,t114275),(4,t114276),(6,t114277)])
theorem t75510_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,0,8,5,4] [] [] t75510 = true := by
  dsimp only [t75510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114274_ok,t114275_ok,t114276_ok,t114277_ok]
  decide +kernel
def t75509 : CertTree := (.branch false t114270 [(2,t114271),(4,t114272),(7,t114273)])
theorem t75509_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,8,0,5,4] [] [] t75509 = true := by
  dsimp only [t75509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114270_ok,t114271_ok,t114272_ok,t114273_ok]
  decide +kernel
def t75508 : CertTree := (.branch false t114266 [(2,t114267),(6,t114268),(7,t114269)])
theorem t75508_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,0,0,5,4] [] [] t75508 = true := by
  dsimp only [t75508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114266_ok,t114267_ok,t114268_ok,t114269_ok]
  decide +kernel
def t75507 : CertTree := (.branch false t114262 [(2,t114263),(5,t114264),(7,t114265)])
theorem t75507_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,8,0,5,4] [] [] t75507 = true := by
  dsimp only [t75507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114262_ok,t114263_ok,t114264_ok,t114265_ok]
  decide +kernel
def t75506 : CertTree := (.branch false t114258 [(2,t114259),(6,t114260),(7,t114261)])
theorem t75506_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,0,0,5,4] [] [] t75506 = true := by
  dsimp only [t75506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114258_ok,t114259_ok,t114260_ok,t114261_ok]
  decide +kernel
def t42519 : CertTree := (.advance 8 10 t75516)
theorem t42519_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,8,7,5,4] [] [] t42519 = true := by
  dsimp only [t42519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75516_ok]
  decide +kernel
def t42518 : CertTree := (.advance 8 10 t75515)
theorem t42518_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,0,7,5,4] [] [] t42518 = true := by
  dsimp only [t42518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75515_ok]
  decide +kernel
def t42517 : CertTree := (.advance 8 10 t75514)
theorem t42517_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,0,7,5,4] [] [] t42517 = true := by
  dsimp only [t42517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75514_ok]
  decide +kernel
def t42516 : CertTree := (.conflictDup 1 4 7 10)
theorem t42516_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,0,7,5,4] [] [] t42516 = true := by
  decide +kernel
def t42515 : CertTree := (.dual 10000 [(455,p 0x2a99a314824418820c2),(227,p 0x2689a314824418820c2),(454,p 0x2689a314824418818c2),(1591,p 0x1134d14a40e18c4),(228,p 0x3cd18a50e18c4),(227,p 0x1a294a)] [])
theorem t42515_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,0,7,5,4] [8] [] t42515 = true := by
  decide +kernel
def t42514 : CertTree := (.advance 8 10 t75513)
theorem t42514_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,8,5,4] [] [] t42514 = true := by
  dsimp only [t42514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75513_ok]
  decide +kernel
def t42513 : CertTree := (.advance 8 10 t75512)
theorem t42513_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,7,0,5,4] [] [] t42513 = true := by
  dsimp only [t42513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75512_ok]
  decide +kernel
def t42512 : CertTree := (.advance 8 10 t75511)
theorem t42512_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,7,0,5,4] [] [] t42512 = true := by
  dsimp only [t42512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75511_ok]
  decide +kernel
def t42511 : CertTree := (.dual 5 [(1,p 0x54941c7962948),(3,p 0x1a294a)] [])
theorem t42511_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,7,0,5,4] [] [] t42511 = true := by
  decide +kernel
def t42510 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t42510_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,0,5,4] [8] [] t42510 = true := by
  decide +kernel
def t42509 : CertTree := (.advance 8 10 t75510)
theorem t42509_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,8,5,4] [] [] t42509 = true := by
  dsimp only [t42509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75510_ok]
  decide +kernel
def t42508 : CertTree := (.advance 8 10 t75509)
theorem t42508_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,8,0,5,4] [] [] t42508 = true := by
  dsimp only [t42508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75509_ok]
  decide +kernel
def t42507 : CertTree := (.advance 8 10 t75508)
theorem t42507_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,0,0,5,4] [] [] t42507 = true := by
  dsimp only [t42507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75508_ok]
  decide +kernel
def t42506 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t42506_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,0,0,5,4] [] [] t42506 = true := by
  decide +kernel
def t42505 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t42505_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,0,5,4] [8] [] t42505 = true := by
  decide +kernel
def t42504 : CertTree := (.conflictDup 3 5 7 9)
theorem t42504_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,8,5,4] [] [] t42504 = true := by
  decide +kernel
def t42503 : CertTree := (.advance 8 10 t75507)
theorem t42503_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,8,0,5,4] [] [] t42503 = true := by
  dsimp only [t42503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75507_ok]
  decide +kernel
def t42502 : CertTree := (.advance 8 10 t75506)
theorem t42502_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,0,0,5,4] [] [] t42502 = true := by
  dsimp only [t42502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75506_ok]
  decide +kernel
def t42501 : CertTree := (.dual 10001 [(667,p 0x5554473143988),(666,p 0x5513c63143188),(2667,p 0x89e318c)] [])
theorem t42501_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,0,0,5,4] [] [] t42501 = true := by
  decide +kernel
def t42500 : CertTree := (.dual 10001 [(667,p 0x55544731439882c518828c2),(666,p 0x5513c6314318824418820c2),(2667,p 0x89e318c)] [])
theorem t42500_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,0,5,4] [8] [] t42500 = true := by
  decide +kernel
def t20225 : CertTree := (.branch false t42515 [(2,t42516),(4,t42517),(5,t42518),(6,t42519)])
theorem t20225_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,7,5,4] [] [] t20225 = true := by
  dsimp only [t20225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42515_ok,t42516_ok,t42517_ok,t42518_ok,t42519_ok]
  decide +kernel
def t20224 : CertTree := (.branch false t42510 [(2,t42511),(4,t42512),(5,t42513),(7,t42514)])
theorem t20224_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,7,0,5,4] [] [] t20224 = true := by
  dsimp only [t20224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42510_ok,t42511_ok,t42512_ok,t42513_ok,t42514_ok]
  decide +kernel
def t20223 : CertTree := (.branch false t42505 [(2,t42506),(4,t42507),(6,t42508),(7,t42509)])
theorem t20223_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,0,0,5,4] [] [] t20223 = true := by
  dsimp only [t20223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42505_ok,t42506_ok,t42507_ok,t42508_ok,t42509_ok]
  decide +kernel
def t20222 : CertTree := (.branch false t42500 [(2,t42501),(5,t42502),(6,t42503),(7,t42504)])
theorem t20222_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,0,0,5,4] [] [] t20222 = true := by
  dsimp only [t20222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42500_ok,t42501_ok,t42502_ok,t42503_ok,t42504_ok]
  decide +kernel
def t20221 : CertTree := (.conflictDup 1 3 8 10)
theorem t20221_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,0,0,5,4] [] [] t20221 = true := by
  decide +kernel
def t20220 : CertTree := (.dual 10002 [(1667,p 0xaa279a314824418820c2),(3333,p 0x2279a294a)] [])
theorem t20220_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,0,5,4] [7] [] t20220 = true := by
  decide +kernel
def t7208 : CertTree := (.branch false t20220 [(2,t20221),(4,t20222),(5,t20223),(6,t20224),(7,t20225)])
theorem t7208_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,0,0,5,4] [] [] t7208 = true := by
  dsimp only [t7208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20220_ok,t20221_ok,t20222_ok,t20223_ok,t20224_ok,t20225_ok]
  decide +kernel
end Pure11L72
