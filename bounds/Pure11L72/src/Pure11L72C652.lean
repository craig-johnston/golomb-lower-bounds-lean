import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226000 : CertTree := (.conflictDup 2 4 6 9)
theorem t226000_ok : checkTreeNode 11 72 16 [1,4,15,2,11,12,8,6,3,7] [] [] t226000 = true := by
  decide +kernel
def t225999 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225999_ok : checkTreeNode 11 72 16 [1,4,0,2,11,12,8,6,3,7] [15] [] t225999 = true := by
  decide +kernel
def t220649 : CertTree := (.conflictDup 2 4 7 10)
theorem t220649_ok : checkTreeNode 11 72 15 [1,4,14,2,11,12,8,7,3,6] [] [] t220649 = true := by
  decide +kernel
def t220648 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220648_ok : checkTreeNode 11 72 15 [1,4,0,2,11,12,8,7,3,6] [14] [] t220648 = true := by
  decide +kernel
def t220647 : CertTree := (.conflictDup 1 3 6 9)
theorem t220647_ok : checkTreeNode 11 72 15 [1,4,14,2,10,13,7,8,3,6] [] [] t220647 = true := by
  decide +kernel
def t220646 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220646_ok : checkTreeNode 11 72 15 [1,4,0,2,10,13,7,8,3,6] [14] [] t220646 = true := by
  decide +kernel
def t220645 : CertTree := (.branch false t225999 [(2,t226000)])
theorem t220645_ok : checkTreeNode 11 72 15 [1,4,0,2,11,12,8,6,3,7] [] [] t220645 = true := by
  dsimp only [t220645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225999_ok,t226000_ok]
  decide +kernel
def t220644 : CertTree := (.conflictDup 4 6 6 10)
theorem t220644_ok : checkTreeNode 11 72 15 [1,4,0,2,10,14,7,6,3,8] [] [] t220644 = true := by
  decide +kernel
def t220643 : CertTree := (.conflictDup 2 4 6 9)
theorem t220643_ok : checkTreeNode 11 72 15 [1,4,14,2,10,0,7,6,3,8] [] [] t220643 = true := by
  decide +kernel
def t220642 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220642_ok : checkTreeNode 11 72 15 [1,4,0,2,10,0,7,6,3,8] [14] [] t220642 = true := by
  decide +kernel
def t208460 : CertTree := (.conflictDup 0 3 6 9)
theorem t208460_ok : checkTreeNode 11 72 14 [1,4,13,2,12,11,8,7,3,6] [] [] t208460 = true := by
  decide +kernel
def t208459 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208459_ok : checkTreeNode 11 72 14 [1,4,0,2,12,11,8,7,3,6] [13] [] t208459 = true := by
  decide +kernel
def t208458 : CertTree := (.branch false t220648 [(2,t220649)])
theorem t208458_ok : checkTreeNode 11 72 14 [1,4,0,2,11,12,8,7,3,6] [] [] t208458 = true := by
  dsimp only [t208458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220648_ok,t220649_ok]
  decide +kernel
def t208457 : CertTree := (.conflictDup 2 5 6 10)
theorem t208457_ok : checkTreeNode 11 72 14 [1,4,13,2,12,8,11,7,3,6] [] [] t208457 = true := by
  decide +kernel
def t208456 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t208456_ok : checkTreeNode 11 72 14 [1,4,0,2,12,8,11,7,3,6] [13] [] t208456 = true := by
  decide +kernel
def t208455 : CertTree := (.branch false t220646 [(2,t220647)])
theorem t208455_ok : checkTreeNode 11 72 14 [1,4,0,2,10,13,7,8,3,6] [] [] t208455 = true := by
  dsimp only [t208455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220646_ok,t220647_ok]
  decide +kernel
def t208454 : CertTree := (.conflictDup 1 3 7 10)
theorem t208454_ok : checkTreeNode 11 72 14 [1,4,13,2,10,0,7,8,3,6] [] [] t208454 = true := by
  decide +kernel
def t208453 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208453_ok : checkTreeNode 11 72 14 [1,4,0,2,10,0,7,8,3,6] [13] [] t208453 = true := by
  decide +kernel
def t208452 : CertTree := (.conflictDup 0 4 7 10)
theorem t208452_ok : checkTreeNode 11 72 14 [1,4,13,2,8,7,12,11,3,6] [] [] t208452 = true := by
  decide +kernel
def t208451 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t208451_ok : checkTreeNode 11 72 14 [1,4,0,2,8,7,12,11,3,6] [13] [] t208451 = true := by
  decide +kernel
def t208450 : CertTree := (.advance 6 8 t220645)
theorem t208450_ok : checkTreeNode 11 72 14 [1,4,0,2,11,12,8,6,3,7] [] [] t208450 = true := by
  dsimp only [t208450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220645_ok]
  decide +kernel
def t208449 : CertTree := (.branch false t220642 [(2,t220643),(5,t220644)])
theorem t208449_ok : checkTreeNode 11 72 14 [1,4,0,2,10,0,7,6,3,8] [] [] t208449 = true := by
  dsimp only [t208449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220642_ok,t220643_ok,t220644_ok]
  decide +kernel
def t208448 : CertTree := (.conflictDup 2 4 7 9)
theorem t208448_ok : checkTreeNode 11 72 14 [1,4,13,2,9,8,6,12,3,7] [] [] t208448 = true := by
  decide +kernel
def t208447 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208447_ok : checkTreeNode 11 72 14 [1,4,0,2,9,8,6,12,3,7] [13] [] t208447 = true := by
  decide +kernel
def t185427 : CertTree := (.branch false t208459 [(2,t208460)])
theorem t185427_ok : checkTreeNode 11 72 13 [1,4,0,2,12,11,8,7,3,6] [] [] t185427 = true := by
  dsimp only [t185427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208459_ok,t208460_ok]
  decide +kernel
def t185426 : CertTree := (.conflictDup 1 3 7 10)
theorem t185426_ok : checkTreeNode 11 72 13 [1,4,12,2,0,11,8,7,3,6] [] [] t185426 = true := by
  decide +kernel
def t185425 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185425_ok : checkTreeNode 11 72 13 [1,4,0,2,0,11,8,7,3,6] [12] [] t185425 = true := by
  decide +kernel
def t185424 : CertTree := (.advance 3 5 t208458)
theorem t185424_ok : checkTreeNode 11 72 13 [1,4,0,2,11,12,8,7,3,6] [] [] t185424 = true := by
  dsimp only [t185424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208458_ok]
  decide +kernel
def t185423 : CertTree := (.conflictDup 1 3 7 10)
theorem t185423_ok : checkTreeNode 11 72 13 [1,4,12,2,11,0,8,7,3,6] [] [] t185423 = true := by
  decide +kernel
def t185422 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185422_ok : checkTreeNode 11 72 13 [1,4,0,2,11,0,8,7,3,6] [12] [] t185422 = true := by
  decide +kernel
def t185421 : CertTree := (.branch false t208456 [(2,t208457)])
theorem t185421_ok : checkTreeNode 11 72 13 [1,4,0,2,12,8,11,7,3,6] [] [] t185421 = true := by
  dsimp only [t185421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208456_ok,t208457_ok]
  decide +kernel
def t185420 : CertTree := (.conflictDup 1 3 7 10)
theorem t185420_ok : checkTreeNode 11 72 13 [1,4,12,2,0,8,11,7,3,6] [] [] t185420 = true := by
  decide +kernel
def t185419 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t185419_ok : checkTreeNode 11 72 13 [1,4,0,2,0,8,11,7,3,6] [12] [] t185419 = true := by
  decide +kernel
def t185418 : CertTree := (.conflictDup 4 6 6 8)
theorem t185418_ok : checkTreeNode 11 72 13 [1,4,0,2,11,8,12,7,3,6] [] [] t185418 = true := by
  decide +kernel
def t185417 : CertTree := (.conflictDup 1 3 7 10)
theorem t185417_ok : checkTreeNode 11 72 13 [1,4,12,2,11,8,0,7,3,6] [] [] t185417 = true := by
  decide +kernel
def t185416 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t185416_ok : checkTreeNode 11 72 13 [1,4,0,2,11,8,0,7,3,6] [12] [] t185416 = true := by
  decide +kernel
def t185415 : CertTree := (.branch false t208453 [(2,t208454),(5,t208455)])
theorem t185415_ok : checkTreeNode 11 72 13 [1,4,0,2,10,0,7,8,3,6] [] [] t185415 = true := by
  dsimp only [t185415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208453_ok,t208454_ok,t208455_ok]
  decide +kernel
def t185414 : CertTree := (.conflictDup 4 6 7 10)
theorem t185414_ok : checkTreeNode 11 72 13 [1,4,0,2,8,12,7,11,3,6] [] [] t185414 = true := by
  decide +kernel
def t185413 : CertTree := (.conflictDup 2 4 7 9)
theorem t185413_ok : checkTreeNode 11 72 13 [1,4,12,2,8,0,7,11,3,6] [] [] t185413 = true := by
  decide +kernel
def t185412 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185412_ok : checkTreeNode 11 72 13 [1,4,0,2,8,0,7,11,3,6] [12] [] t185412 = true := by
  decide +kernel
def t185411 : CertTree := (.conflictDup 3 6 7 10)
theorem t185411_ok : checkTreeNode 11 72 13 [1,4,0,2,8,11,7,12,3,6] [] [] t185411 = true := by
  decide +kernel
def t185410 : CertTree := (.conflictDup 1 4 5 7)
theorem t185410_ok : checkTreeNode 11 72 13 [1,4,12,2,8,11,7,0,3,6] [] [] t185410 = true := by
  decide +kernel
def t185409 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185409_ok : checkTreeNode 11 72 13 [1,4,0,2,8,11,7,0,3,6] [12] [] t185409 = true := by
  decide +kernel
def t185408 : CertTree := (.branch false t208451 [(2,t208452)])
theorem t185408_ok : checkTreeNode 11 72 13 [1,4,0,2,8,7,12,11,3,6] [] [] t185408 = true := by
  dsimp only [t185408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208451_ok,t208452_ok]
  decide +kernel
def t185407 : CertTree := (.conflictDup 2 4 7 9)
theorem t185407_ok : checkTreeNode 11 72 13 [1,4,12,2,8,7,0,11,3,6] [] [] t185407 = true := by
  decide +kernel
def t185406 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t185406_ok : checkTreeNode 11 72 13 [1,4,0,2,8,7,0,11,3,6] [12] [] t185406 = true := by
  decide +kernel
def t185405 : CertTree := (.conflictDup 4 6 7 9)
theorem t185405_ok : checkTreeNode 11 72 13 [1,4,0,2,8,7,11,12,3,6] [] [] t185405 = true := by
  decide +kernel
def t185404 : CertTree := (.conflictDup 1 4 5 7)
theorem t185404_ok : checkTreeNode 11 72 13 [1,4,12,2,8,7,11,0,3,6] [] [] t185404 = true := by
  decide +kernel
def t185403 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185403_ok : checkTreeNode 11 72 13 [1,4,0,2,8,7,11,0,3,6] [12] [] t185403 = true := by
  decide +kernel
def t185402 : CertTree := (.conflictDup 3 5 6 8)
theorem t185402_ok : checkTreeNode 11 72 13 [1,4,0,2,12,11,8,6,3,7] [] [] t185402 = true := by
  decide +kernel
def t185401 : CertTree := (.conflictDup 1 3 7 10)
theorem t185401_ok : checkTreeNode 11 72 13 [1,4,12,2,0,11,8,6,3,7] [] [] t185401 = true := by
  decide +kernel
def t185400 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185400_ok : checkTreeNode 11 72 13 [1,4,0,2,0,11,8,6,3,7] [12] [] t185400 = true := by
  decide +kernel
def t185399 : CertTree := (.advance 3 5 t208450)
theorem t185399_ok : checkTreeNode 11 72 13 [1,4,0,2,11,12,8,6,3,7] [] [] t185399 = true := by
  dsimp only [t185399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208450_ok]
  decide +kernel
def t185398 : CertTree := (.conflictDup 1 3 7 10)
theorem t185398_ok : checkTreeNode 11 72 13 [1,4,12,2,11,0,8,6,3,7] [] [] t185398 = true := by
  decide +kernel
def t185397 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185397_ok : checkTreeNode 11 72 13 [1,4,0,2,11,0,8,6,3,7] [12] [] t185397 = true := by
  decide +kernel
def t185396 : CertTree := (.conflictDup 4 6 6 9)
theorem t185396_ok : checkTreeNode 11 72 13 [1,4,0,2,12,8,11,6,3,7] [] [] t185396 = true := by
  decide +kernel
def t185395 : CertTree := (.conflictDup 1 3 7 10)
theorem t185395_ok : checkTreeNode 11 72 13 [1,4,12,2,0,8,11,6,3,7] [] [] t185395 = true := by
  decide +kernel
def t185394 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185394_ok : checkTreeNode 11 72 13 [1,4,0,2,0,8,11,6,3,7] [12] [] t185394 = true := by
  decide +kernel
def t185393 : CertTree := (.conflictDup 3 6 6 9)
theorem t185393_ok : checkTreeNode 11 72 13 [1,4,0,2,11,8,12,6,3,7] [] [] t185393 = true := by
  decide +kernel
def t185392 : CertTree := (.conflictDup 1 3 7 10)
theorem t185392_ok : checkTreeNode 11 72 13 [1,4,12,2,11,8,0,6,3,7] [] [] t185392 = true := by
  decide +kernel
def t185391 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t185391_ok : checkTreeNode 11 72 13 [1,4,0,2,11,8,0,6,3,7] [12] [] t185391 = true := by
  decide +kernel
def t185390 : CertTree := (.advance 6 8 t208449)
theorem t185390_ok : checkTreeNode 11 72 13 [1,4,0,2,10,0,7,6,3,8] [] [] t185390 = true := by
  dsimp only [t185390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208449_ok]
  decide +kernel
def t185389 : CertTree := (.conflictDup 3 5 6 8)
theorem t185389_ok : checkTreeNode 11 72 13 [1,4,0,2,12,9,6,8,3,7] [] [] t185389 = true := by
  decide +kernel
def t185388 : CertTree := (.conflictDup 1 4 7 10)
theorem t185388_ok : checkTreeNode 11 72 13 [1,4,12,2,0,9,6,8,3,7] [] [] t185388 = true := by
  decide +kernel
def t185387 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185387_ok : checkTreeNode 11 72 13 [1,4,0,2,0,9,6,8,3,7] [12] [] t185387 = true := by
  decide +kernel
def t185386 : CertTree := (.branch false t208447 [(2,t208448)])
theorem t185386_ok : checkTreeNode 11 72 13 [1,4,0,2,9,8,6,12,3,7] [] [] t185386 = true := by
  dsimp only [t185386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208447_ok,t208448_ok]
  decide +kernel
def t185385 : CertTree := (.conflictDup 2 4 5 7)
theorem t185385_ok : checkTreeNode 11 72 13 [1,4,12,2,9,8,6,0,3,7] [] [] t185385 = true := by
  decide +kernel
def t185384 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185384_ok : checkTreeNode 11 72 13 [1,4,0,2,9,8,6,0,3,7] [12] [] t185384 = true := by
  decide +kernel
def t185383 : CertTree := (.conflictDup 3 6 7 10)
theorem t185383_ok : checkTreeNode 11 72 13 [1,4,0,2,7,12,6,10,3,8] [] [] t185383 = true := by
  decide +kernel
def t185382 : CertTree := (.conflictDup 2 5 7 10)
theorem t185382_ok : checkTreeNode 11 72 13 [1,4,12,2,7,0,6,10,3,8] [] [] t185382 = true := by
  decide +kernel
def t185381 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185381_ok : checkTreeNode 11 72 13 [1,4,0,2,7,0,6,10,3,8] [12] [] t185381 = true := by
  decide +kernel
def t185380 : CertTree := (.conflictDup 4 7 7 10)
theorem t185380_ok : checkTreeNode 11 72 13 [1,4,0,2,7,10,6,12,3,8] [] [] t185380 = true := by
  decide +kernel
def t185379 : CertTree := (.conflictDup 1 3 5 7)
theorem t185379_ok : checkTreeNode 11 72 13 [1,4,12,2,7,10,6,0,3,8] [] [] t185379 = true := by
  decide +kernel
def t185378 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185378_ok : checkTreeNode 11 72 13 [1,4,0,2,7,10,6,0,3,8] [12] [] t185378 = true := by
  decide +kernel
def t185377 : CertTree := (.conflictDup 4 6 7 10)
theorem t185377_ok : checkTreeNode 11 72 13 [1,4,0,2,12,6,9,8,3,7] [] [] t185377 = true := by
  decide +kernel
def t185376 : CertTree := (.conflictDup 1 4 7 10)
theorem t185376_ok : checkTreeNode 11 72 13 [1,4,12,2,0,6,9,8,3,7] [] [] t185376 = true := by
  decide +kernel
def t185375 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185375_ok : checkTreeNode 11 72 13 [1,4,0,2,0,6,9,8,3,7] [12] [] t185375 = true := by
  decide +kernel
def t185374 : CertTree := (.conflictDup 4 6 7 9)
theorem t185374_ok : checkTreeNode 11 72 13 [1,4,0,2,9,6,8,12,3,7] [] [] t185374 = true := by
  decide +kernel
def t185373 : CertTree := (.conflictDup 2 4 5 7)
theorem t185373_ok : checkTreeNode 11 72 13 [1,4,12,2,9,6,8,0,3,7] [] [] t185373 = true := by
  decide +kernel
def t185372 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185372_ok : checkTreeNode 11 72 13 [1,4,0,2,9,6,8,0,3,7] [12] [] t185372 = true := by
  decide +kernel
def t185371 : CertTree := (.conflictDup 4 6 7 10)
theorem t185371_ok : checkTreeNode 11 72 13 [1,4,0,2,12,6,9,7,3,8] [] [] t185371 = true := by
  decide +kernel
def t185370 : CertTree := (.conflictDup 1 4 7 10)
theorem t185370_ok : checkTreeNode 11 72 13 [1,4,12,2,0,6,9,7,3,8] [] [] t185370 = true := by
  decide +kernel
def t185369 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185369_ok : checkTreeNode 11 72 13 [1,4,0,2,0,6,9,7,3,8] [12] [] t185369 = true := by
  decide +kernel
def t185368 : CertTree := (.conflictDup 4 7 7 10)
theorem t185368_ok : checkTreeNode 11 72 13 [1,4,0,2,7,6,10,12,3,8] [] [] t185368 = true := by
  decide +kernel
def t185367 : CertTree := (.conflictDup 1 3 5 7)
theorem t185367_ok : checkTreeNode 11 72 13 [1,4,12,2,7,6,10,0,3,8] [] [] t185367 = true := by
  decide +kernel
def t185366 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185366_ok : checkTreeNode 11 72 13 [1,4,0,2,7,6,10,0,3,8] [12] [] t185366 = true := by
  decide +kernel
def t153655 : CertTree := (.branch false t185425 [(2,t185426),(4,t185427)])
theorem t153655_ok : checkTreeNode 11 72 12 [1,4,0,2,0,11,8,7,3,6] [] [] t153655 = true := by
  dsimp only [t153655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185425_ok,t185426_ok,t185427_ok]
  decide +kernel
def t153654 : CertTree := (.branch false t185422 [(2,t185423),(5,t185424)])
theorem t153654_ok : checkTreeNode 11 72 12 [1,4,0,2,11,0,8,7,3,6] [] [] t153654 = true := by
  dsimp only [t153654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185422_ok,t185423_ok,t185424_ok]
  decide +kernel
def t153653 : CertTree := (.conflictDup 0 3 7 10)
theorem t153653_ok : checkTreeNode 11 72 12 [1,4,11,2,0,0,8,7,3,6] [] [] t153653 = true := by
  decide +kernel
def t153652 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t153652_ok : checkTreeNode 11 72 12 [1,4,0,2,0,0,8,7,3,6] [11] [] t153652 = true := by
  decide +kernel
def t153651 : CertTree := (.branch false t185419 [(2,t185420),(4,t185421)])
theorem t153651_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,11,7,3,6] [] [] t153651 = true := by
  dsimp only [t153651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185419_ok,t185420_ok,t185421_ok]
  decide +kernel
def t153650 : CertTree := (.branch false t185416 [(2,t185417),(6,t185418)])
theorem t153650_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,0,7,3,6] [] [] t153650 = true := by
  dsimp only [t153650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185416_ok,t185417_ok,t185418_ok]
  decide +kernel
def t153649 : CertTree := (.conflictDup 0 3 7 10)
theorem t153649_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,0,7,3,6] [] [] t153649 = true := by
  decide +kernel
def t153648 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t153648_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,0,7,3,6] [11] [] t153648 = true := by
  decide +kernel
def t153647 : CertTree := (.advance 3 5 t185415)
theorem t153647_ok : checkTreeNode 11 72 12 [1,4,0,2,10,0,7,8,3,6] [] [] t153647 = true := by
  dsimp only [t153647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185415_ok]
  decide +kernel
def t153646 : CertTree := (.conflictDup 4 6 7 10)
theorem t153646_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,7,10,3,6] [] [] t153646 = true := by
  decide +kernel
def t153645 : CertTree := (.conflictDup 2 4 7 9)
theorem t153645_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,7,10,3,6] [] [] t153645 = true := by
  decide +kernel
def t153644 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153644_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,7,10,3,6] [11] [] t153644 = true := by
  decide +kernel
def t153643 : CertTree := (.conflictDup 3 6 7 10)
theorem t153643_ok : checkTreeNode 11 72 12 [1,4,0,2,10,8,7,11,3,6] [] [] t153643 = true := by
  decide +kernel
def t153642 : CertTree := (.conflictDup 1 3 5 7)
theorem t153642_ok : checkTreeNode 11 72 12 [1,4,11,2,10,8,7,0,3,6] [] [] t153642 = true := by
  decide +kernel
def t153641 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153641_ok : checkTreeNode 11 72 12 [1,4,0,2,10,8,7,0,3,6] [11] [] t153641 = true := by
  decide +kernel
def t153640 : CertTree := (.branch false t185412 [(2,t185413),(5,t185414)])
theorem t153640_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,7,11,3,6] [] [] t153640 = true := by
  dsimp only [t153640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185412_ok,t185413_ok,t185414_ok]
  decide +kernel
def t153639 : CertTree := (.branch false t185409 [(2,t185410),(7,t185411)])
theorem t153639_ok : checkTreeNode 11 72 12 [1,4,0,2,8,11,7,0,3,6] [] [] t153639 = true := by
  dsimp only [t153639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185409_ok,t185410_ok,t185411_ok]
  decide +kernel
def t153638 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153638_ok : checkTreeNode 11 72 12 [1,4,11,2,8,0,7,0,3,6] [] [] t153638 = true := by
  decide +kernel
def t153637 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153637_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,7,0,3,6] [11] [] t153637 = true := by
  decide +kernel
def t153636 : CertTree := (.conflictDup 3 5 7 9)
theorem t153636_ok : checkTreeNode 11 72 12 [1,4,0,2,11,7,8,10,3,6] [] [] t153636 = true := by
  decide +kernel
def t153635 : CertTree := (.conflictDup 2 4 7 9)
theorem t153635_ok : checkTreeNode 11 72 12 [1,4,11,2,0,7,8,10,3,6] [] [] t153635 = true := by
  decide +kernel
def t153634 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153634_ok : checkTreeNode 11 72 12 [1,4,0,2,0,7,8,10,3,6] [11] [] t153634 = true := by
  decide +kernel
def t153633 : CertTree := (.conflictDup 3 6 6 8)
theorem t153633_ok : checkTreeNode 11 72 12 [1,4,0,2,10,7,8,11,3,6] [] [] t153633 = true := by
  decide +kernel
def t153632 : CertTree := (.conflictDup 1 3 5 7)
theorem t153632_ok : checkTreeNode 11 72 12 [1,4,11,2,10,7,8,0,3,6] [] [] t153632 = true := by
  decide +kernel
def t153631 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153631_ok : checkTreeNode 11 72 12 [1,4,0,2,10,7,8,0,3,6] [11] [] t153631 = true := by
  decide +kernel
def t153630 : CertTree := (.branch false t185406 [(2,t185407),(6,t185408)])
theorem t153630_ok : checkTreeNode 11 72 12 [1,4,0,2,8,7,0,11,3,6] [] [] t153630 = true := by
  dsimp only [t153630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185406_ok,t185407_ok,t185408_ok]
  decide +kernel
def t153629 : CertTree := (.branch false t185403 [(2,t185404),(7,t185405)])
theorem t153629_ok : checkTreeNode 11 72 12 [1,4,0,2,8,7,11,0,3,6] [] [] t153629 = true := by
  dsimp only [t153629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185403_ok,t185404_ok,t185405_ok]
  decide +kernel
def t153628 : CertTree := (.conflictDup 1 3 4 6)
theorem t153628_ok : checkTreeNode 11 72 12 [1,4,11,2,8,7,0,0,3,6] [] [] t153628 = true := by
  decide +kernel
def t153627 : CertTree := (.dual 5 [(1,p 0x1544739839ca24418818c2),(1,p 0x2239ce)] [])
theorem t153627_ok : checkTreeNode 11 72 12 [1,4,0,2,8,7,0,0,3,6] [11] [] t153627 = true := by
  decide +kernel
def t153626 : CertTree := (.branch false t185400 [(2,t185401),(4,t185402)])
theorem t153626_ok : checkTreeNode 11 72 12 [1,4,0,2,0,11,8,6,3,7] [] [] t153626 = true := by
  dsimp only [t153626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185400_ok,t185401_ok,t185402_ok]
  decide +kernel
def t153625 : CertTree := (.branch false t185397 [(2,t185398),(5,t185399)])
theorem t153625_ok : checkTreeNode 11 72 12 [1,4,0,2,11,0,8,6,3,7] [] [] t153625 = true := by
  dsimp only [t153625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185397_ok,t185398_ok,t185399_ok]
  decide +kernel
def t153624 : CertTree := (.conflictDup 0 3 7 10)
theorem t153624_ok : checkTreeNode 11 72 12 [1,4,11,2,0,0,8,6,3,7] [] [] t153624 = true := by
  decide +kernel
def t153623 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t153623_ok : checkTreeNode 11 72 12 [1,4,0,2,0,0,8,6,3,7] [11] [] t153623 = true := by
  decide +kernel
def t153622 : CertTree := (.branch false t185394 [(2,t185395),(4,t185396)])
theorem t153622_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,11,6,3,7] [] [] t153622 = true := by
  dsimp only [t153622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185394_ok,t185395_ok,t185396_ok]
  decide +kernel
def t153621 : CertTree := (.branch false t185391 [(2,t185392),(6,t185393)])
theorem t153621_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,0,6,3,7] [] [] t153621 = true := by
  dsimp only [t153621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185391_ok,t185392_ok,t185393_ok]
  decide +kernel
def t153620 : CertTree := (.conflictDup 0 3 7 10)
theorem t153620_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,0,6,3,7] [] [] t153620 = true := by
  decide +kernel
def t153619 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153619_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,0,6,3,7] [11] [] t153619 = true := by
  decide +kernel
def t153618 : CertTree := (.advance 3 5 t185390)
theorem t153618_ok : checkTreeNode 11 72 12 [1,4,0,2,10,0,7,6,3,8] [] [] t153618 = true := by
  dsimp only [t153618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185390_ok]
  decide +kernel
def t153617 : CertTree := (.branch false t185387 [(2,t185388),(4,t185389)])
theorem t153617_ok : checkTreeNode 11 72 12 [1,4,0,2,0,9,6,8,3,7] [] [] t153617 = true := by
  dsimp only [t153617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185387_ok,t185388_ok,t185389_ok]
  decide +kernel
def t153616 : CertTree := (.conflictDup 4 6 7 10)
theorem t153616_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,6,9,3,7] [] [] t153616 = true := by
  decide +kernel
def t153615 : CertTree := (.conflictDup 0 4 6 9)
theorem t153615_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,6,9,3,7] [] [] t153615 = true := by
  decide +kernel
def t153614 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153614_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,6,9,3,7] [11] [] t153614 = true := by
  decide +kernel
def t153613 : CertTree := (.branch false t185384 [(2,t185385),(7,t185386)])
theorem t153613_ok : checkTreeNode 11 72 12 [1,4,0,2,9,8,6,0,3,7] [] [] t153613 = true := by
  dsimp only [t153613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185384_ok,t185385_ok,t185386_ok]
  decide +kernel
def t153612 : CertTree := (.branch false t185381 [(2,t185382),(5,t185383)])
theorem t153612_ok : checkTreeNode 11 72 12 [1,4,0,2,7,0,6,10,3,8] [] [] t153612 = true := by
  dsimp only [t153612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185381_ok,t185382_ok,t185383_ok]
  decide +kernel
def t153611 : CertTree := (.branch false t185378 [(2,t185379),(7,t185380)])
theorem t153611_ok : checkTreeNode 11 72 12 [1,4,0,2,7,10,6,0,3,8] [] [] t153611 = true := by
  dsimp only [t153611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185378_ok,t185379_ok,t185380_ok]
  decide +kernel
def t153610 : CertTree := (.branch false t185375 [(2,t185376),(4,t185377)])
theorem t153610_ok : checkTreeNode 11 72 12 [1,4,0,2,0,6,9,8,3,7] [] [] t153610 = true := by
  dsimp only [t153610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185375_ok,t185376_ok,t185377_ok]
  decide +kernel
def t153609 : CertTree := (.conflictDup 3 6 7 10)
theorem t153609_ok : checkTreeNode 11 72 12 [1,4,0,2,11,6,8,9,3,7] [] [] t153609 = true := by
  decide +kernel
def t153608 : CertTree := (.conflictDup 1 4 6 8)
theorem t153608_ok : checkTreeNode 11 72 12 [1,4,11,2,0,6,8,9,3,7] [] [] t153608 = true := by
  decide +kernel
def t153607 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153607_ok : checkTreeNode 11 72 12 [1,4,0,2,0,6,8,9,3,7] [11] [] t153607 = true := by
  decide +kernel
def t153606 : CertTree := (.branch false t185372 [(2,t185373),(7,t185374)])
theorem t153606_ok : checkTreeNode 11 72 12 [1,4,0,2,9,6,8,0,3,7] [] [] t153606 = true := by
  dsimp only [t153606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185372_ok,t185373_ok,t185374_ok]
  decide +kernel
def t153605 : CertTree := (.branch false t185369 [(2,t185370),(4,t185371)])
theorem t153605_ok : checkTreeNode 11 72 12 [1,4,0,2,0,6,9,7,3,8] [] [] t153605 = true := by
  dsimp only [t153605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185369_ok,t185370_ok,t185371_ok]
  decide +kernel
def t153604 : CertTree := (.branch false t185366 [(2,t185367),(7,t185368)])
theorem t153604_ok : checkTreeNode 11 72 12 [1,4,0,2,7,6,10,0,3,8] [] [] t153604 = true := by
  dsimp only [t153604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185366_ok,t185367_ok,t185368_ok]
  decide +kernel
def t115863 : CertTree := (.branch false t153652 [(2,t153653),(4,t153654),(5,t153655)])
theorem t115863_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,8,7,3,6] [] [] t115863 = true := by
  dsimp only [t115863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153652_ok,t153653_ok,t153654_ok,t153655_ok]
  decide +kernel
def t115862 : CertTree := (.branch false t153648 [(2,t153649),(4,t153650),(6,t153651)])
theorem t115862_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,0,7,3,6] [] [] t115862 = true := by
  dsimp only [t115862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153648_ok,t153649_ok,t153650_ok,t153651_ok]
  decide +kernel
def t115861 : CertTree := (.conflictDup 5 7 7 10)
theorem t115861_ok : checkTreeNode 11 72 11 [1,4,0,2,0,10,7,8,3,6] [] [] t115861 = true := by
  decide +kernel
def t115860 : CertTree := (.advance 7 9 t153647)
theorem t115860_ok : checkTreeNode 11 72 11 [1,4,0,2,10,0,7,8,3,6] [] [] t115860 = true := by
  dsimp only [t115860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153647_ok]
  decide +kernel
def t115859 : CertTree := (.conflictDup 0 4 7 10)
theorem t115859_ok : checkTreeNode 11 72 11 [1,4,10,2,0,0,7,8,3,6] [] [] t115859 = true := by
  decide +kernel
def t115858 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115858_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,7,8,3,6] [10] [] t115858 = true := by
  decide +kernel
def t115857 : CertTree := (.branch false t153644 [(2,t153645),(4,t153646)])
theorem t115857_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,7,10,3,6] [] [] t115857 = true := by
  dsimp only [t115857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153644_ok,t153645_ok,t153646_ok]
  decide +kernel
def t115856 : CertTree := (.branch false t153641 [(2,t153642),(7,t153643)])
theorem t115856_ok : checkTreeNode 11 72 11 [1,4,0,2,10,8,7,0,3,6] [] [] t115856 = true := by
  dsimp only [t115856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153641_ok,t153642_ok,t153643_ok]
  decide +kernel
def t115855 : CertTree := (.conflictDup 0 3 5 7)
theorem t115855_ok : checkTreeNode 11 72 11 [1,4,10,2,0,8,7,0,3,6] [] [] t115855 = true := by
  decide +kernel
def t115854 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115854_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,7,0,3,6] [10] [] t115854 = true := by
  decide +kernel
def t115853 : CertTree := (.branch false t153637 [(2,t153638),(5,t153639),(7,t153640)])
theorem t115853_ok : checkTreeNode 11 72 11 [1,4,0,2,8,0,7,0,3,6] [] [] t115853 = true := by
  dsimp only [t115853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153637_ok,t153638_ok,t153639_ok,t153640_ok]
  decide +kernel
def t115852 : CertTree := (.conflictDup 5 7 7 10)
theorem t115852_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,10,8,3,6] [] [] t115852 = true := by
  decide +kernel
def t115851 : CertTree := (.conflictDup 4 6 7 10)
theorem t115851_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,0,8,3,6] [] [] t115851 = true := by
  decide +kernel
def t115850 : CertTree := (.conflictDup 0 4 7 10)
theorem t115850_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,0,8,3,6] [] [] t115850 = true := by
  decide +kernel
def t115849 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t115849_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,0,8,3,6] [10] [] t115849 = true := by
  decide +kernel
def t115848 : CertTree := (.branch false t153634 [(2,t153635),(4,t153636)])
theorem t115848_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,8,10,3,6] [] [] t115848 = true := by
  dsimp only [t115848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153634_ok,t153635_ok,t153636_ok]
  decide +kernel
def t115847 : CertTree := (.branch false t153631 [(2,t153632),(7,t153633)])
theorem t115847_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,8,0,3,6] [] [] t115847 = true := by
  dsimp only [t115847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153631_ok,t153632_ok,t153633_ok]
  decide +kernel
def t115846 : CertTree := (.conflictDup 0 3 5 7)
theorem t115846_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,8,0,3,6] [] [] t115846 = true := by
  decide +kernel
def t115845 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115845_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,8,0,3,6] [10] [] t115845 = true := by
  decide +kernel
def t115844 : CertTree := (.branch false t153627 [(2,t153628),(6,t153629),(7,t153630)])
theorem t115844_ok : checkTreeNode 11 72 11 [1,4,0,2,8,7,0,0,3,6] [] [] t115844 = true := by
  dsimp only [t115844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153627_ok,t153628_ok,t153629_ok,t153630_ok]
  decide +kernel
def t115843 : CertTree := (.branch false t153623 [(2,t153624),(4,t153625),(5,t153626)])
theorem t115843_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,8,6,3,7] [] [] t115843 = true := by
  dsimp only [t115843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153623_ok,t153624_ok,t153625_ok,t153626_ok]
  decide +kernel
def t115842 : CertTree := (.branch false t153619 [(2,t153620),(4,t153621),(6,t153622)])
theorem t115842_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,0,6,3,7] [] [] t115842 = true := by
  dsimp only [t115842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153619_ok,t153620_ok,t153621_ok,t153622_ok]
  decide +kernel
def t115841 : CertTree := (.conflictDup 5 7 7 10)
theorem t115841_ok : checkTreeNode 11 72 11 [1,4,0,2,0,10,7,6,3,8] [] [] t115841 = true := by
  decide +kernel
def t115840 : CertTree := (.advance 8 10 t153618)
theorem t115840_ok : checkTreeNode 11 72 11 [1,4,0,2,10,0,7,6,3,8] [] [] t115840 = true := by
  dsimp only [t115840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153618_ok]
  decide +kernel
def t115839 : CertTree := (.conflictDup 0 4 7 10)
theorem t115839_ok : checkTreeNode 11 72 11 [1,4,10,2,0,0,7,6,3,8] [] [] t115839 = true := by
  decide +kernel
def t115838 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115838_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,7,6,3,8] [10] [] t115838 = true := by
  decide +kernel
def t115837 : CertTree := (.conflictDup 5 7 7 10)
theorem t115837_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,10,6,3,8] [] [] t115837 = true := by
  decide +kernel
def t115836 : CertTree := (.conflictDup 4 6 7 10)
theorem t115836_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,0,6,3,8] [] [] t115836 = true := by
  decide +kernel
def t115835 : CertTree := (.conflictDup 0 4 7 10)
theorem t115835_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,0,6,3,8] [] [] t115835 = true := by
  decide +kernel
def t115834 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115834_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,0,6,3,8] [10] [] t115834 = true := by
  decide +kernel
def t115833 : CertTree := (.advance 7 9 t153617)
theorem t115833_ok : checkTreeNode 11 72 11 [1,4,0,2,0,9,6,8,3,7] [] [] t115833 = true := by
  dsimp only [t115833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153617_ok]
  decide +kernel
def t115832 : CertTree := (.branch false t153614 [(2,t153615),(4,t153616)])
theorem t115832_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,6,9,3,7] [] [] t115832 = true := by
  dsimp only [t115832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153614_ok,t153615_ok,t153616_ok]
  decide +kernel
def t115831 : CertTree := (.advance 3 5 t153613)
theorem t115831_ok : checkTreeNode 11 72 11 [1,4,0,2,9,8,6,0,3,7] [] [] t115831 = true := by
  dsimp only [t115831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153613_ok]
  decide +kernel
def t115830 : CertTree := (.advance 8 10 t153612)
theorem t115830_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,6,10,3,8] [] [] t115830 = true := by
  dsimp only [t115830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153612_ok]
  decide +kernel
def t115829 : CertTree := (.advance 8 10 t153611)
theorem t115829_ok : checkTreeNode 11 72 11 [1,4,0,2,7,10,6,0,3,8] [] [] t115829 = true := by
  dsimp only [t115829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153611_ok]
  decide +kernel
def t115828 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t115828_ok : checkTreeNode 11 72 11 [1,4,10,2,7,0,6,0,3,8] [] [] t115828 = true := by
  decide +kernel
def t115827 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t115827_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,6,0,3,8] [10] [] t115827 = true := by
  decide +kernel
def t115826 : CertTree := (.advance 7 9 t153610)
theorem t115826_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,9,8,3,7] [] [] t115826 = true := by
  dsimp only [t115826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153610_ok]
  decide +kernel
def t115825 : CertTree := (.branch false t153607 [(2,t153608),(4,t153609)])
theorem t115825_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,8,9,3,7] [] [] t115825 = true := by
  dsimp only [t115825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153607_ok,t153608_ok,t153609_ok]
  decide +kernel
def t115824 : CertTree := (.advance 3 5 t153606)
theorem t115824_ok : checkTreeNode 11 72 11 [1,4,0,2,9,6,8,0,3,7] [] [] t115824 = true := by
  dsimp only [t115824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153606_ok]
  decide +kernel
def t115823 : CertTree := (.advance 8 10 t153605)
theorem t115823_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,9,7,3,8] [] [] t115823 = true := by
  dsimp only [t115823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153605_ok]
  decide +kernel
def t115822 : CertTree := (.conflictDup 4 6 7 9)
theorem t115822_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,0,10,3,8] [] [] t115822 = true := by
  decide +kernel
def t115821 : CertTree := (.advance 8 10 t153604)
theorem t115821_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,10,0,3,8] [] [] t115821 = true := by
  dsimp only [t115821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153604_ok]
  decide +kernel
def t115820 : CertTree := (.conflictDup 0 3 3 6)
theorem t115820_ok : checkTreeNode 11 72 11 [1,4,10,2,7,6,0,0,3,8] [] [] t115820 = true := by
  decide +kernel
def t115819 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115819_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,0,0,3,8] [10] [] t115819 = true := by
  decide +kernel
def t77422 : CertTree := (.advance 7 9 t115863)
theorem t77422_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,8,7,3,6] [] [] t77422 = true := by
  dsimp only [t77422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115863_ok]
  decide +kernel
def t77421 : CertTree := (.advance 7 9 t115862)
theorem t77421_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,0,7,3,6] [] [] t77421 = true := by
  dsimp only [t77421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115862_ok]
  decide +kernel
def t77420 : CertTree := (.branch false t115858 [(2,t115859),(4,t115860),(5,t115861)])
theorem t77420_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,7,8,3,6] [] [] t77420 = true := by
  dsimp only [t77420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115858_ok,t115859_ok,t115860_ok,t115861_ok]
  decide +kernel
def t77419 : CertTree := (.branch false t115854 [(2,t115855),(4,t115856),(7,t115857)])
theorem t77419_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,7,0,3,6] [] [] t77419 = true := by
  dsimp only [t77419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115854_ok,t115855_ok,t115856_ok,t115857_ok]
  decide +kernel
def t77418 : CertTree := (.advance 3 5 t115853)
theorem t77418_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,7,0,3,6] [] [] t77418 = true := by
  dsimp only [t77418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115853_ok]
  decide +kernel
def t77417 : CertTree := (.branch false t115849 [(2,t115850),(4,t115851),(6,t115852)])
theorem t77417_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,0,8,3,6] [] [] t77417 = true := by
  dsimp only [t77417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115849_ok,t115850_ok,t115851_ok,t115852_ok]
  decide +kernel
def t77416 : CertTree := (.branch false t115845 [(2,t115846),(4,t115847),(7,t115848)])
theorem t77416_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,8,0,3,6] [] [] t77416 = true := by
  dsimp only [t77416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115845_ok,t115846_ok,t115847_ok,t115848_ok]
  decide +kernel
def t77415 : CertTree := (.advance 3 5 t115844)
theorem t77415_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,0,0,3,6] [] [] t77415 = true := by
  dsimp only [t77415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115844_ok]
  decide +kernel
def t77414 : CertTree := (.advance 8 10 t115843)
theorem t77414_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,8,6,3,7] [] [] t77414 = true := by
  dsimp only [t77414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115843_ok]
  decide +kernel
def t77413 : CertTree := (.advance 8 10 t115842)
theorem t77413_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,0,6,3,7] [] [] t77413 = true := by
  dsimp only [t77413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115842_ok]
  decide +kernel
def t77412 : CertTree := (.branch false t115838 [(2,t115839),(4,t115840),(5,t115841)])
theorem t77412_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,7,6,3,8] [] [] t77412 = true := by
  dsimp only [t77412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115838_ok,t115839_ok,t115840_ok,t115841_ok]
  decide +kernel
def t77411 : CertTree := (.branch false t115834 [(2,t115835),(4,t115836),(6,t115837)])
theorem t77411_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,0,6,3,8] [] [] t77411 = true := by
  dsimp only [t77411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115834_ok,t115835_ok,t115836_ok,t115837_ok]
  decide +kernel
def t77410 : CertTree := (.advance 8 10 t115833)
theorem t77410_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,6,8,3,7] [] [] t77410 = true := by
  dsimp only [t77410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115833_ok]
  decide +kernel
def t77409 : CertTree := (.conflictDup 3 5 7 9)
theorem t77409_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,6,8,3,7] [] [] t77409 = true := by
  decide +kernel
def t77408 : CertTree := (.conflictDup 2 4 7 9)
theorem t77408_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,6,8,3,7] [] [] t77408 = true := by
  decide +kernel
def t77407 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77407_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,6,8,3,7] [9] [] t77407 = true := by
  decide +kernel
def t77406 : CertTree := (.advance 8 10 t115832)
theorem t77406_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,6,9,3,7] [] [] t77406 = true := by
  dsimp only [t77406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115832_ok]
  decide +kernel
def t77405 : CertTree := (.advance 8 10 t115831)
theorem t77405_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,6,0,3,7] [] [] t77405 = true := by
  dsimp only [t77405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115831_ok]
  decide +kernel
def t77404 : CertTree := (.conflictDup 0 3 5 7)
theorem t77404_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,6,0,3,7] [] [] t77404 = true := by
  decide +kernel
def t77403 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77403_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,6,0,3,7] [9] [] t77403 = true := by
  decide +kernel
def t77402 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t77402_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,6,7,3,8] [] [] t77402 = true := by
  decide +kernel
def t77401 : CertTree := (.conflictDup 3 5 8 10)
theorem t77401_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,6,7,3,8] [] [] t77401 = true := by
  decide +kernel
def t77400 : CertTree := (.conflictDup 2 4 8 10)
theorem t77400_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,6,7,3,8] [] [] t77400 = true := by
  decide +kernel
def t77399 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77399_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,6,7,3,8] [9] [] t77399 = true := by
  decide +kernel
def t77398 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t77398_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,6,9,3,8] [] [] t77398 = true := by
  decide +kernel
def t77397 : CertTree := (.conflictDup 3 5 8 10)
theorem t77397_ok : checkTreeNode 11 72 10 [1,4,0,2,9,7,6,0,3,8] [] [] t77397 = true := by
  decide +kernel
def t77396 : CertTree := (.conflictDup 2 4 8 10)
theorem t77396_ok : checkTreeNode 11 72 10 [1,4,9,2,0,7,6,0,3,8] [] [] t77396 = true := by
  decide +kernel
def t77395 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77395_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,6,0,3,8] [9] [] t77395 = true := by
  decide +kernel
def t77394 : CertTree := (.branch false t115827 [(2,t115828),(5,t115829),(7,t115830)])
theorem t77394_ok : checkTreeNode 11 72 10 [1,4,0,2,7,0,6,0,3,8] [] [] t77394 = true := by
  dsimp only [t77394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115827_ok,t115828_ok,t115829_ok,t115830_ok]
  decide +kernel
def t77393 : CertTree := (.advance 8 10 t115826)
theorem t77393_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,9,8,3,7] [] [] t77393 = true := by
  dsimp only [t77393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115826_ok]
  decide +kernel
def t77392 : CertTree := (.conflictDup 3 5 7 9)
theorem t77392_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,0,8,3,7] [] [] t77392 = true := by
  decide +kernel
def t77391 : CertTree := (.conflictDup 2 4 7 9)
theorem t77391_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,0,8,3,7] [] [] t77391 = true := by
  decide +kernel
def t77390 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77390_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,0,8,3,7] [9] [] t77390 = true := by
  decide +kernel
def t77389 : CertTree := (.advance 8 10 t115825)
theorem t77389_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,8,9,3,7] [] [] t77389 = true := by
  dsimp only [t77389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115825_ok]
  decide +kernel
def t77388 : CertTree := (.advance 8 10 t115824)
theorem t77388_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,8,0,3,7] [] [] t77388 = true := by
  dsimp only [t77388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115824_ok]
  decide +kernel
def t77387 : CertTree := (.conflictDup 0 3 5 7)
theorem t77387_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,8,0,3,7] [] [] t77387 = true := by
  decide +kernel
def t77386 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77386_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,8,0,3,7] [9] [] t77386 = true := by
  decide +kernel
def t77385 : CertTree := (.advance 7 9 t115823)
theorem t77385_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,9,7,3,8] [] [] t77385 = true := by
  dsimp only [t77385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115823_ok]
  decide +kernel
def t77384 : CertTree := (.conflictDup 3 5 8 10)
theorem t77384_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,0,7,3,8] [] [] t77384 = true := by
  decide +kernel
def t77383 : CertTree := (.conflictDup 2 4 8 10)
theorem t77383_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,0,7,3,8] [] [] t77383 = true := by
  decide +kernel
def t77382 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77382_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,0,7,3,8] [9] [] t77382 = true := by
  decide +kernel
def t77381 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t77381_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,7,9,3,8] [] [] t77381 = true := by
  decide +kernel
def t77380 : CertTree := (.conflictDup 3 5 8 10)
theorem t77380_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,7,0,3,8] [] [] t77380 = true := by
  decide +kernel
def t77379 : CertTree := (.conflictDup 2 4 8 10)
theorem t77379_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,7,0,3,8] [] [] t77379 = true := by
  decide +kernel
def t77378 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77378_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,7,0,3,8] [9] [] t77378 = true := by
  decide +kernel
def t77377 : CertTree := (.branch false t115819 [(2,t115820),(6,t115821),(7,t115822)])
theorem t77377_ok : checkTreeNode 11 72 10 [1,4,0,2,7,6,0,0,3,8] [] [] t77377 = true := by
  dsimp only [t77377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115819_ok,t115820_ok,t115821_ok,t115822_ok]
  decide +kernel
def t44303 : CertTree := (.advance 8 10 t77422)
theorem t44303_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,8,7,3,6] [] [] t44303 = true := by
  dsimp only [t44303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77422_ok]
  decide +kernel
def t44302 : CertTree := (.advance 8 10 t77421)
theorem t44302_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,0,7,3,6] [] [] t44302 = true := by
  dsimp only [t44302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77421_ok]
  decide +kernel
def t44301 : CertTree := (.conflictDup 3 5 7 9)
theorem t44301_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,0,7,3,6] [] [] t44301 = true := by
  decide +kernel
def t44300 : CertTree := (.conflictDup 2 4 7 9)
theorem t44300_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,0,7,3,6] [] [] t44300 = true := by
  decide +kernel
def t44299 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t44299_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,0,7,3,6] [8] [] t44299 = true := by
  decide +kernel
def t44298 : CertTree := (.advance 8 10 t77420)
theorem t44298_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,8,3,6] [] [] t44298 = true := by
  dsimp only [t44298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77420_ok]
  decide +kernel
def t44297 : CertTree := (.advance 8 10 t77419)
theorem t44297_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,7,0,3,6] [] [] t44297 = true := by
  dsimp only [t44297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77419_ok]
  decide +kernel
def t44296 : CertTree := (.advance 8 10 t77418)
theorem t44296_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,7,0,3,6] [] [] t44296 = true := by
  dsimp only [t44296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77418_ok]
  decide +kernel
def t44295 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t44295_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,7,0,3,6] [] [] t44295 = true := by
  decide +kernel
def t44294 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44294_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,0,3,6] [8] [] t44294 = true := by
  decide +kernel
def t44293 : CertTree := (.advance 8 10 t77417)
theorem t44293_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,8,3,6] [] [] t44293 = true := by
  dsimp only [t44293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77417_ok]
  decide +kernel
def t44292 : CertTree := (.advance 8 10 t77416)
theorem t44292_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,8,0,3,6] [] [] t44292 = true := by
  dsimp only [t44292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77416_ok]
  decide +kernel
def t44291 : CertTree := (.advance 8 10 t77415)
theorem t44291_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,0,0,3,6] [] [] t44291 = true := by
  dsimp only [t44291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77415_ok]
  decide +kernel
def t44290 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2948),(1,p 0x113c7398294a)] [])
theorem t44290_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,0,0,3,6] [] [] t44290 = true := by
  decide +kernel
def t44289 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44289_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,0,3,6] [8] [] t44289 = true := by
  decide +kernel
def t44288 : CertTree := (.advance 7 9 t77414)
theorem t44288_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,8,6,3,7] [] [] t44288 = true := by
  dsimp only [t44288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77414_ok]
  decide +kernel
def t44287 : CertTree := (.advance 7 9 t77413)
theorem t44287_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,0,6,3,7] [] [] t44287 = true := by
  dsimp only [t44287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77413_ok]
  decide +kernel
def t44286 : CertTree := (.conflictDup 3 5 8 10)
theorem t44286_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,0,6,3,7] [] [] t44286 = true := by
  decide +kernel
def t44285 : CertTree := (.conflictDup 2 4 8 10)
theorem t44285_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,0,6,3,7] [] [] t44285 = true := by
  decide +kernel
def t44284 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t44284_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,0,6,3,7] [8] [] t44284 = true := by
  decide +kernel
def t44283 : CertTree := (.advance 7 9 t77412)
theorem t44283_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,6,3,8] [] [] t44283 = true := by
  dsimp only [t44283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77412_ok]
  decide +kernel
def t44282 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44282_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,7,6,3,0] [] [] t44282 = true := by
  decide +kernel
def t44281 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44281_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,7,6,3,0] [] [] t44281 = true := by
  decide +kernel
def t44280 : CertTree := (.conflictDup 0 3 6 8)
theorem t44280_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,7,6,3,0] [] [] t44280 = true := by
  decide +kernel
def t44279 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t44279_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,6,3,0] [8] [] t44279 = true := by
  decide +kernel
def t44278 : CertTree := (.advance 7 9 t77411)
theorem t44278_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,6,3,8] [] [] t44278 = true := by
  dsimp only [t44278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77411_ok]
  decide +kernel
def t44277 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44277_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,8,6,3,0] [] [] t44277 = true := by
  decide +kernel
def t44276 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t44276_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,0,6,3,0] [] [] t44276 = true := by
  decide +kernel
def t44275 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t44275_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,0,6,3,0] [] [] t44275 = true := by
  decide +kernel
def t44274 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t44274_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,6,3,0] [8] [] t44274 = true := by
  decide +kernel
def t44273 : CertTree := (.branch false t77407 [(2,t77408),(4,t77409),(5,t77410)])
theorem t44273_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,8,3,7] [] [] t44273 = true := by
  dsimp only [t44273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77407_ok,t77408_ok,t77409_ok,t77410_ok]
  decide +kernel
def t44272 : CertTree := (.branch false t77403 [(2,t77404),(4,t77405),(7,t77406)])
theorem t44272_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,6,0,3,7] [] [] t44272 = true := by
  dsimp only [t44272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77403_ok,t77404_ok,t77405_ok,t77406_ok]
  decide +kernel
def t44271 : CertTree := (.conflictDup 3 5 8 10)
theorem t44271_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,6,0,3,7] [] [] t44271 = true := by
  decide +kernel
def t44270 : CertTree := (.conflictDup 2 4 8 10)
theorem t44270_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,6,0,3,7] [] [] t44270 = true := by
  decide +kernel
def t44269 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44269_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,0,3,7] [8] [] t44269 = true := by
  decide +kernel
def t44268 : CertTree := (.branch false t77399 [(2,t77400),(4,t77401),(5,t77402)])
theorem t44268_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,7,3,8] [] [] t44268 = true := by
  dsimp only [t44268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77399_ok,t77400_ok,t77401_ok,t77402_ok]
  decide +kernel
def t44267 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44267_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,6,7,3,0] [] [] t44267 = true := by
  decide +kernel
def t44266 : CertTree := (.conflictDup 3 5 7 9)
theorem t44266_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,6,7,3,0] [] [] t44266 = true := by
  decide +kernel
def t44265 : CertTree := (.conflictDup 2 4 7 9)
theorem t44265_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,6,7,3,0] [] [] t44265 = true := by
  decide +kernel
def t44264 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t44264_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,7,3,0] [8] [] t44264 = true := by
  decide +kernel
def t44263 : CertTree := (.branch false t77395 [(2,t77396),(4,t77397),(7,t77398)])
theorem t44263_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,6,0,3,8] [] [] t44263 = true := by
  dsimp only [t44263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77395_ok,t77396_ok,t77397_ok,t77398_ok]
  decide +kernel
def t44262 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44262_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,6,8,3,0] [] [] t44262 = true := by
  decide +kernel
def t44261 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t44261_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,6,0,3,0] [] [] t44261 = true := by
  decide +kernel
def t44260 : CertTree := (.conflictDup 0 3 5 7)
theorem t44260_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,6,0,3,0] [] [] t44260 = true := by
  decide +kernel
def t44259 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t44259_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,6,0,3,0] [8] [] t44259 = true := by
  decide +kernel
def t44258 : CertTree := (.advance 3 5 t77394)
theorem t44258_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,6,0,3,8] [] [] t44258 = true := by
  dsimp only [t44258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77394_ok]
  decide +kernel
def t44257 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44257_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,6,8,3,0] [] [] t44257 = true := by
  decide +kernel
def t44256 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c2c518820c2),(666,p 0x2a529254a41c420c2c418820c2),(4667,p 0x5294)] [])
theorem t44256_ok : checkTreeNode 11 72 9 [1,4,0,2,7,8,6,0,3,0] [] [] t44256 = true := by
  decide +kernel
def t44255 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t44255_ok : checkTreeNode 11 72 9 [1,4,8,2,7,0,6,0,3,0] [] [] t44255 = true := by
  decide +kernel
def t44254 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t44254_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,6,0,3,0] [8] [] t44254 = true := by
  decide +kernel
def t44253 : CertTree := (.branch false t77390 [(2,t77391),(4,t77392),(6,t77393)])
theorem t44253_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,8,3,7] [] [] t44253 = true := by
  dsimp only [t44253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77390_ok,t77391_ok,t77392_ok,t77393_ok]
  decide +kernel
def t44252 : CertTree := (.branch false t77386 [(2,t77387),(4,t77388),(7,t77389)])
theorem t44252_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,8,0,3,7] [] [] t44252 = true := by
  dsimp only [t44252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77386_ok,t77387_ok,t77388_ok,t77389_ok]
  decide +kernel
def t44251 : CertTree := (.conflictDup 3 5 8 10)
theorem t44251_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,0,0,3,7] [] [] t44251 = true := by
  decide +kernel
def t44250 : CertTree := (.conflictDup 2 4 8 10)
theorem t44250_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,0,0,3,7] [] [] t44250 = true := by
  decide +kernel
def t44249 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44249_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,0,3,7] [8] [] t44249 = true := by
  decide +kernel
def t44248 : CertTree := (.branch false t77382 [(2,t77383),(4,t77384),(6,t77385)])
theorem t44248_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,7,3,8] [] [] t44248 = true := by
  dsimp only [t44248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77382_ok,t77383_ok,t77384_ok,t77385_ok]
  decide +kernel
def t44247 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44247_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,8,7,3,0] [] [] t44247 = true := by
  decide +kernel
def t44246 : CertTree := (.conflictDup 3 5 7 9)
theorem t44246_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,0,7,3,0] [] [] t44246 = true := by
  decide +kernel
def t44245 : CertTree := (.conflictDup 2 4 7 9)
theorem t44245_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,0,7,3,0] [] [] t44245 = true := by
  decide +kernel
def t44244 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t44244_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,7,3,0] [8] [] t44244 = true := by
  decide +kernel
def t44243 : CertTree := (.branch false t77378 [(2,t77379),(4,t77380),(7,t77381)])
theorem t44243_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,7,0,3,8] [] [] t44243 = true := by
  dsimp only [t44243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77378_ok,t77379_ok,t77380_ok,t77381_ok]
  decide +kernel
def t44242 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t44242_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,7,8,3,0] [] [] t44242 = true := by
  decide +kernel
def t44241 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t44241_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,7,0,3,0] [] [] t44241 = true := by
  decide +kernel
def t44240 : CertTree := (.conflictDup 0 3 5 7)
theorem t44240_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,7,0,3,0] [] [] t44240 = true := by
  decide +kernel
def t44239 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t44239_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,7,0,3,0] [8] [] t44239 = true := by
  decide +kernel
def t44238 : CertTree := (.advance 3 5 t77377)
theorem t44238_ok : checkTreeNode 11 72 9 [1,4,0,2,7,6,0,0,3,8] [] [] t44238 = true := by
  dsimp only [t44238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77377_ok]
  decide +kernel
def t44237 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730839439c834618830c2),(1667,p 0x54a52439ce),(3333,p 0x5294)] [])
theorem t44237_ok : checkTreeNode 11 72 9 [1,4,0,2,7,6,0,8,3,0] [] [] t44237 = true := by
  decide +kernel
def t44236 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t44236_ok : checkTreeNode 11 72 9 [1,4,0,2,7,6,8,0,3,0] [] [] t44236 = true := by
  decide +kernel
def t44235 : CertTree := (.conflictDup 0 3 4 6)
theorem t44235_ok : checkTreeNode 11 72 9 [1,4,8,2,7,6,0,0,3,0] [] [] t44235 = true := by
  decide +kernel
def t44234 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t44234_ok : checkTreeNode 11 72 9 [1,4,0,2,7,6,0,0,3,0] [8] [] t44234 = true := by
  decide +kernel
def t21686 : CertTree := (.branch false t44299 [(2,t44300),(4,t44301),(5,t44302),(6,t44303)])
theorem t21686_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,7,3,6] [] [] t21686 = true := by
  dsimp only [t21686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44299_ok,t44300_ok,t44301_ok,t44302_ok,t44303_ok]
  decide +kernel
def t21685 : CertTree := (.branch false t44294 [(2,t44295),(4,t44296),(5,t44297),(7,t44298)])
theorem t21685_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,7,0,3,6] [] [] t21685 = true := by
  dsimp only [t21685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44294_ok,t44295_ok,t44296_ok,t44297_ok,t44298_ok]
  decide +kernel
def t21684 : CertTree := (.branch false t44289 [(2,t44290),(4,t44291),(6,t44292),(7,t44293)])
theorem t21684_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,0,0,3,6] [] [] t21684 = true := by
  dsimp only [t21684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44289_ok,t44290_ok,t44291_ok,t44292_ok,t44293_ok]
  decide +kernel
def t21683 : CertTree := (.conflictDup 3 5 8 10)
theorem t21683_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,0,0,3,6] [] [] t21683 = true := by
  decide +kernel
def t21682 : CertTree := (.conflictDup 2 4 8 10)
theorem t21682_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,0,0,3,6] [] [] t21682 = true := by
  decide +kernel
def t21681 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t21681_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,0,3,6] [7] [] t21681 = true := by
  decide +kernel
def t21680 : CertTree := (.branch false t44284 [(2,t44285),(4,t44286),(5,t44287),(6,t44288)])
theorem t21680_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,6,3,7] [] [] t21680 = true := by
  dsimp only [t21680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44284_ok,t44285_ok,t44286_ok,t44287_ok,t44288_ok]
  decide +kernel
def t21679 : CertTree := (.branch false t44279 [(2,t44280),(4,t44281),(5,t44282),(9,t44283)])
theorem t21679_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,7,6,3,0] [] [] t21679 = true := by
  dsimp only [t21679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44279_ok,t44280_ok,t44281_ok,t44282_ok,t44283_ok]
  decide +kernel
def t21678 : CertTree := (.branch false t44274 [(2,t44275),(4,t44276),(6,t44277),(9,t44278)])
theorem t21678_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,0,6,3,0] [] [] t21678 = true := by
  dsimp only [t21678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44274_ok,t44275_ok,t44276_ok,t44277_ok,t44278_ok]
  decide +kernel
def t21677 : CertTree := (.conflictDup 3 5 7 9)
theorem t21677_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,0,6,3,0] [] [] t21677 = true := by
  decide +kernel
def t21676 : CertTree := (.conflictDup 2 4 7 9)
theorem t21676_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,0,6,3,0] [] [] t21676 = true := by
  decide +kernel
def t21675 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t21675_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,6,3,0] [7] [] t21675 = true := by
  decide +kernel
def t21674 : CertTree := (.branch false t44269 [(2,t44270),(4,t44271),(5,t44272),(7,t44273)])
theorem t21674_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,0,3,7] [] [] t21674 = true := by
  dsimp only [t21674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44269_ok,t44270_ok,t44271_ok,t44272_ok,t44273_ok]
  decide +kernel
def t21673 : CertTree := (.branch false t44264 [(2,t44265),(4,t44266),(5,t44267),(9,t44268)])
theorem t21673_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,7,3,0] [] [] t21673 = true := by
  dsimp only [t21673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44264_ok,t44265_ok,t44266_ok,t44267_ok,t44268_ok]
  decide +kernel
def t21672 : CertTree := (.branch false t44259 [(2,t44260),(4,t44261),(7,t44262),(9,t44263)])
theorem t21672_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,6,0,3,0] [] [] t21672 = true := by
  dsimp only [t21672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44259_ok,t44260_ok,t44261_ok,t44262_ok,t44263_ok]
  decide +kernel
def t21671 : CertTree := (.branch false t44254 [(2,t44255),(5,t44256),(7,t44257),(9,t44258)])
theorem t21671_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,6,0,3,0] [] [] t21671 = true := by
  dsimp only [t21671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44254_ok,t44255_ok,t44256_ok,t44257_ok,t44258_ok]
  decide +kernel
def t21670 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t21670_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,6,0,3,0] [] [] t21670 = true := by
  decide +kernel
def t21669 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t21669_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,0,3,0] [7] [] t21669 = true := by
  decide +kernel
def t21668 : CertTree := (.branch false t44249 [(2,t44250),(4,t44251),(6,t44252),(7,t44253)])
theorem t21668_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,0,3,7] [] [] t21668 = true := by
  dsimp only [t21668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44249_ok,t44250_ok,t44251_ok,t44252_ok,t44253_ok]
  decide +kernel
def t21667 : CertTree := (.branch false t44244 [(2,t44245),(4,t44246),(6,t44247),(9,t44248)])
theorem t21667_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,7,3,0] [] [] t21667 = true := by
  dsimp only [t21667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44244_ok,t44245_ok,t44246_ok,t44247_ok,t44248_ok]
  decide +kernel
def t21666 : CertTree := (.branch false t44239 [(2,t44240),(4,t44241),(7,t44242),(9,t44243)])
theorem t21666_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,7,0,3,0] [] [] t21666 = true := by
  dsimp only [t21666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44239_ok,t44240_ok,t44241_ok,t44242_ok,t44243_ok]
  decide +kernel
def t21665 : CertTree := (.branch false t44234 [(2,t44235),(6,t44236),(7,t44237),(9,t44238)])
theorem t21665_ok : checkTreeNode 11 72 8 [1,4,0,2,7,6,0,0,3,0] [] [] t21665 = true := by
  dsimp only [t21665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44234_ok,t44235_ok,t44236_ok,t44237_ok,t44238_ok]
  decide +kernel
def t21664 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t21664_ok : checkTreeNode 11 72 8 [1,4,7,2,0,6,0,0,3,0] [] [] t21664 = true := by
  decide +kernel
def t21663 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t21663_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,0,3,0] [7] [] t21663 = true := by
  decide +kernel
def t8144 : CertTree := (.branch false t21681 [(2,t21682),(4,t21683),(5,t21684),(6,t21685),(7,t21686)])
theorem t8144_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,0,3,6] [] [] t8144 = true := by
  dsimp only [t8144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21681_ok,t21682_ok,t21683_ok,t21684_ok,t21685_ok,t21686_ok]
  decide +kernel
def t8143 : CertTree := (.branch false t21675 [(2,t21676),(4,t21677),(5,t21678),(6,t21679),(9,t21680)])
theorem t8143_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,6,3,0] [] [] t8143 = true := by
  dsimp only [t8143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21675_ok,t21676_ok,t21677_ok,t21678_ok,t21679_ok,t21680_ok]
  decide +kernel
def t8142 : CertTree := (.branch false t21669 [(2,t21670),(4,t21671),(5,t21672),(7,t21673),(9,t21674)])
theorem t8142_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,6,0,3,0] [] [] t8142 = true := by
  dsimp only [t8142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21669_ok,t21670_ok,t21671_ok,t21672_ok,t21673_ok,t21674_ok]
  decide +kernel
def t8141 : CertTree := (.branch false t21663 [(2,t21664),(4,t21665),(6,t21666),(7,t21667),(9,t21668)])
theorem t8141_ok : checkTreeNode 11 72 7 [1,4,0,2,0,6,0,0,3,0] [] [] t8141 = true := by
  dsimp only [t8141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21663_ok,t21664_ok,t21665_ok,t21666_ok,t21667_ok,t21668_ok]
  decide +kernel
end Pure11L72
