import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207011 : CertTree := (.conflictDup 5 8 8 11)
theorem t207011_ok : checkTreeNode 12 85 15 [1,9,0,11,6,7,8,4,14,3,2] [] [] t207011 = true := by
  decide +kernel
def t207010 : CertTree := (.conflictDup 2 4 4 8)
theorem t207010_ok : checkTreeNode 12 85 15 [1,9,14,11,6,7,8,4,0,3,2] [] [] t207010 = true := by
  decide +kernel
def t207009 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207009_ok : checkTreeNode 12 85 15 [1,9,0,11,6,7,8,4,0,3,2] [14] [] t207009 = true := by
  decide +kernel
def t207008 : CertTree := (.conflictDup 5 7 8 11)
theorem t207008_ok : checkTreeNode 12 85 15 [1,9,0,7,6,11,8,4,14,3,2] [] [] t207008 = true := by
  decide +kernel
def t207007 : CertTree := (.conflictDup 1 3 5 8)
theorem t207007_ok : checkTreeNode 12 85 15 [1,9,14,7,6,11,8,4,0,3,2] [] [] t207007 = true := by
  decide +kernel
def t207006 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207006_ok : checkTreeNode 12 85 15 [1,9,0,7,6,11,8,4,0,3,2] [14] [] t207006 = true := by
  decide +kernel
def t207005 : CertTree := (.conflictDup 0 3 7 10)
theorem t207005_ok : checkTreeNode 12 85 15 [1,9,11,7,6,0,8,4,14,3,2] [] [] t207005 = true := by
  decide +kernel
def t207004 : CertTree := (.conflictDup 0 4 4 7)
theorem t207004_ok : checkTreeNode 12 85 15 [1,9,11,7,6,14,8,4,0,3,2] [] [] t207004 = true := by
  decide +kernel
def t207003 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t207003_ok : checkTreeNode 12 85 15 [1,9,11,7,6,0,8,4,0,3,2] [14] [] t207003 = true := by
  decide +kernel
def t198451 : CertTree := (.branch false t207009 [(2,t207010),(8,t207011)])
theorem t198451_ok : checkTreeNode 12 85 14 [1,9,0,11,6,7,8,4,0,3,2] [] [] t198451 = true := by
  dsimp only [t198451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207009_ok,t207010_ok,t207011_ok]
  decide +kernel
def t198450 : CertTree := (.branch false t207006 [(2,t207007),(8,t207008)])
theorem t198450_ok : checkTreeNode 12 85 14 [1,9,0,7,6,11,8,4,0,3,2] [] [] t198450 = true := by
  dsimp only [t198450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207006_ok,t207007_ok,t207008_ok]
  decide +kernel
def t198449 : CertTree := (.branch false t207003 [(5,t207004),(8,t207005)])
theorem t198449_ok : checkTreeNode 12 85 14 [1,9,11,7,6,0,8,4,0,3,2] [] [] t198449 = true := by
  dsimp only [t198449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207003_ok,t207004_ok,t207005_ok]
  decide +kernel
def t198448 : CertTree := (.conflictDup 0 3 8 11)
theorem t198448_ok : checkTreeNode 12 85 14 [1,10,7,9,6,0,8,4,13,3,2] [] [] t198448 = true := by
  decide +kernel
def t198447 : CertTree := (.conflictDup 0 4 4 7)
theorem t198447_ok : checkTreeNode 12 85 14 [1,10,7,9,6,13,8,4,0,3,2] [] [] t198447 = true := by
  decide +kernel
def t198446 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198446_ok : checkTreeNode 12 85 14 [1,10,7,9,6,0,8,4,0,3,2] [13] [] t198446 = true := by
  decide +kernel
def t179407 : CertTree := (.advance 4 6 t198451)
theorem t179407_ok : checkTreeNode 12 85 13 [1,9,0,11,6,7,8,4,0,3,2] [] [] t179407 = true := by
  dsimp only [t179407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198451_ok]
  decide +kernel
def t179406 : CertTree := (.conflictDup 6 8 8 10)
theorem t179406_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,11,4,12,3,2] [] [] t179406 = true := by
  decide +kernel
def t179405 : CertTree := (.conflictDup 0 3 5 8)
theorem t179405_ok : checkTreeNode 12 85 13 [1,9,12,8,6,7,11,4,0,3,2] [] [] t179405 = true := by
  decide +kernel
def t179404 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179404_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,11,4,0,3,2] [12] [] t179404 = true := by
  decide +kernel
def t179403 : CertTree := (.conflictDup 5 7 8 11)
theorem t179403_ok : checkTreeNode 12 85 13 [1,8,11,0,6,7,10,4,12,3,2] [] [] t179403 = true := by
  decide +kernel
def t179402 : CertTree := (.conflictDup 2 4 4 7)
theorem t179402_ok : checkTreeNode 12 85 13 [1,8,11,12,6,7,10,4,0,3,2] [] [] t179402 = true := by
  decide +kernel
def t179401 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179401_ok : checkTreeNode 12 85 13 [1,8,11,0,6,7,10,4,0,3,2] [12] [] t179401 = true := by
  decide +kernel
def t179400 : CertTree := (.conflictDup 6 8 8 10)
theorem t179400_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,11,4,12,3,2] [] [] t179400 = true := by
  decide +kernel
def t179399 : CertTree := (.conflictDup 2 4 5 8)
theorem t179399_ok : checkTreeNode 12 85 13 [1,8,12,10,6,7,11,4,0,3,2] [] [] t179399 = true := by
  decide +kernel
def t179398 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179398_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,11,4,0,3,2] [12] [] t179398 = true := by
  decide +kernel
def t179397 : CertTree := (.conflictDup 2 4 7 11)
theorem t179397_ok : checkTreeNode 12 85 13 [1,8,11,10,6,7,0,4,12,3,2] [] [] t179397 = true := by
  decide +kernel
def t179396 : CertTree := (.conflictDup 3 5 6 8)
theorem t179396_ok : checkTreeNode 12 85 13 [1,8,11,10,6,7,12,4,0,3,2] [] [] t179396 = true := by
  decide +kernel
def t179395 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179395_ok : checkTreeNode 12 85 13 [1,8,11,10,6,7,0,4,0,3,2] [12] [] t179395 = true := by
  decide +kernel
def t179394 : CertTree := (.conflictDup 3 5 8 11)
theorem t179394_ok : checkTreeNode 12 85 13 [1,8,10,11,6,7,0,4,12,3,2] [] [] t179394 = true := by
  decide +kernel
def t179393 : CertTree := (.conflictDup 0 3 5 7)
theorem t179393_ok : checkTreeNode 12 85 13 [1,8,10,11,6,7,12,4,0,3,2] [] [] t179393 = true := by
  decide +kernel
def t179392 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179392_ok : checkTreeNode 12 85 13 [1,8,10,11,6,7,0,4,0,3,2] [12] [] t179392 = true := by
  decide +kernel
def t179391 : CertTree := (.advance 3 5 t198450)
theorem t179391_ok : checkTreeNode 12 85 13 [1,9,0,7,6,11,8,4,0,3,2] [] [] t179391 = true := by
  dsimp only [t179391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198450_ok]
  decide +kernel
def t179390 : CertTree := (.advance 3 5 t198449)
theorem t179390_ok : checkTreeNode 12 85 13 [1,9,11,7,6,0,8,4,0,3,2] [] [] t179390 = true := by
  dsimp only [t179390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198449_ok]
  decide +kernel
def t179389 : CertTree := (.conflictDup 6 8 8 10)
theorem t179389_ok : checkTreeNode 12 85 13 [1,9,0,7,6,8,11,4,12,3,2] [] [] t179389 = true := by
  decide +kernel
def t179388 : CertTree := (.conflictDup 2 4 5 7)
theorem t179388_ok : checkTreeNode 12 85 13 [1,9,12,7,6,8,11,4,0,3,2] [] [] t179388 = true := by
  decide +kernel
def t179387 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179387_ok : checkTreeNode 12 85 13 [1,9,0,7,6,8,11,4,0,3,2] [12] [] t179387 = true := by
  decide +kernel
def t179386 : CertTree := (.conflictDup 4 6 8 11)
theorem t179386_ok : checkTreeNode 12 85 13 [1,8,0,7,6,11,10,4,12,3,2] [] [] t179386 = true := by
  decide +kernel
def t179385 : CertTree := (.conflictDup 2 5 5 8)
theorem t179385_ok : checkTreeNode 12 85 13 [1,8,12,7,6,11,10,4,0,3,2] [] [] t179385 = true := by
  decide +kernel
def t179384 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179384_ok : checkTreeNode 12 85 13 [1,8,0,7,6,11,10,4,0,3,2] [12] [] t179384 = true := by
  decide +kernel
def t179383 : CertTree := (.conflictDup 1 3 7 10)
theorem t179383_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,10,4,12,3,2] [] [] t179383 = true := by
  decide +kernel
def t179382 : CertTree := (.conflictDup 1 4 5 8)
theorem t179382_ok : checkTreeNode 12 85 13 [1,8,11,7,6,12,10,4,0,3,2] [] [] t179382 = true := by
  decide +kernel
def t179381 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179381_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,10,4,0,3,2] [12] [] t179381 = true := by
  decide +kernel
def t179380 : CertTree := (.conflictDup 6 8 8 10)
theorem t179380_ok : checkTreeNode 12 85 13 [1,8,0,7,6,10,11,4,12,3,2] [] [] t179380 = true := by
  decide +kernel
def t179379 : CertTree := (.conflictDup 2 5 5 8)
theorem t179379_ok : checkTreeNode 12 85 13 [1,8,12,7,6,10,11,4,0,3,2] [] [] t179379 = true := by
  decide +kernel
def t179378 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179378_ok : checkTreeNode 12 85 13 [1,8,0,7,6,10,11,4,0,3,2] [12] [] t179378 = true := by
  decide +kernel
def t179377 : CertTree := (.conflictDup 1 3 7 10)
theorem t179377_ok : checkTreeNode 12 85 13 [1,8,11,7,6,10,0,4,12,3,2] [] [] t179377 = true := by
  decide +kernel
def t179376 : CertTree := (.conflictDup 4 6 6 8)
theorem t179376_ok : checkTreeNode 12 85 13 [1,8,11,7,6,10,12,4,0,3,2] [] [] t179376 = true := by
  decide +kernel
def t179375 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179375_ok : checkTreeNode 12 85 13 [1,8,11,7,6,10,0,4,0,3,2] [12] [] t179375 = true := by
  decide +kernel
def t179374 : CertTree := (.conflictDup 2 4 8 11)
theorem t179374_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,11,4,12,3,2] [] [] t179374 = true := by
  decide +kernel
def t179373 : CertTree := (.conflictDup 2 5 5 7)
theorem t179373_ok : checkTreeNode 12 85 13 [1,8,10,7,6,12,11,4,0,3,2] [] [] t179373 = true := by
  decide +kernel
def t179372 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179372_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,11,4,0,3,2] [12] [] t179372 = true := by
  decide +kernel
def t179371 : CertTree := (.branch false t198446 [(5,t198447),(8,t198448)])
theorem t179371_ok : checkTreeNode 12 85 13 [1,10,7,9,6,0,8,4,0,3,2] [] [] t179371 = true := by
  dsimp only [t179371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198446_ok,t198447_ok,t198448_ok]
  decide +kernel
def t179370 : CertTree := (.conflictDup 0 3 8 11)
theorem t179370_ok : checkTreeNode 12 85 13 [1,9,7,0,6,8,11,4,12,3,2] [] [] t179370 = true := by
  decide +kernel
def t179369 : CertTree := (.conflictDup 2 4 5 7)
theorem t179369_ok : checkTreeNode 12 85 13 [1,9,7,12,6,8,11,4,0,3,2] [] [] t179369 = true := by
  decide +kernel
def t179368 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179368_ok : checkTreeNode 12 85 13 [1,9,7,0,6,8,11,4,0,3,2] [12] [] t179368 = true := by
  decide +kernel
def t179367 : CertTree := (.conflictDup 4 6 8 11)
theorem t179367_ok : checkTreeNode 12 85 13 [1,8,7,0,6,11,10,4,12,3,2] [] [] t179367 = true := by
  decide +kernel
def t179366 : CertTree := (.conflictDup 2 5 5 8)
theorem t179366_ok : checkTreeNode 12 85 13 [1,8,7,12,6,11,10,4,0,3,2] [] [] t179366 = true := by
  decide +kernel
def t179365 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179365_ok : checkTreeNode 12 85 13 [1,8,7,0,6,11,10,4,0,3,2] [12] [] t179365 = true := by
  decide +kernel
def t179364 : CertTree := (.conflictDup 3 5 8 11)
theorem t179364_ok : checkTreeNode 12 85 13 [1,8,7,11,6,0,10,4,12,3,2] [] [] t179364 = true := by
  decide +kernel
def t179363 : CertTree := (.conflictDup 1 4 5 8)
theorem t179363_ok : checkTreeNode 12 85 13 [1,8,7,11,6,12,10,4,0,3,2] [] [] t179363 = true := by
  decide +kernel
def t179362 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179362_ok : checkTreeNode 12 85 13 [1,8,7,11,6,0,10,4,0,3,2] [12] [] t179362 = true := by
  decide +kernel
def t179361 : CertTree := (.conflictDup 3 5 8 11)
theorem t179361_ok : checkTreeNode 12 85 13 [1,7,0,11,6,10,9,4,12,3,2] [] [] t179361 = true := by
  decide +kernel
def t179360 : CertTree := (.conflictDup 2 4 5 8)
theorem t179360_ok : checkTreeNode 12 85 13 [1,7,12,11,6,10,9,4,0,3,2] [] [] t179360 = true := by
  decide +kernel
def t179359 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179359_ok : checkTreeNode 12 85 13 [1,7,0,11,6,10,9,4,0,3,2] [12] [] t179359 = true := by
  decide +kernel
def t179358 : CertTree := (.conflictDup 4 6 8 11)
theorem t179358_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,9,4,12,3,2] [] [] t179358 = true := by
  decide +kernel
def t179357 : CertTree := (.conflictDup 0 3 5 7)
theorem t179357_ok : checkTreeNode 12 85 13 [1,7,12,10,6,11,9,4,0,3,2] [] [] t179357 = true := by
  decide +kernel
def t179356 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179356_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,9,4,0,3,2] [12] [] t179356 = true := by
  decide +kernel
def t179355 : CertTree := (.conflictDup 2 4 7 11)
theorem t179355_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,9,4,12,3,2] [] [] t179355 = true := by
  decide +kernel
def t179354 : CertTree := (.conflictDup 2 4 5 7)
theorem t179354_ok : checkTreeNode 12 85 13 [1,7,11,10,6,12,9,4,0,3,2] [] [] t179354 = true := by
  decide +kernel
def t179353 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179353_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,9,4,0,3,2] [12] [] t179353 = true := by
  decide +kernel
def t179352 : CertTree := (.conflictDup 3 5 8 11)
theorem t179352_ok : checkTreeNode 12 85 13 [1,7,0,11,6,9,10,4,12,3,2] [] [] t179352 = true := by
  decide +kernel
def t179351 : CertTree := (.conflictDup 2 4 5 8)
theorem t179351_ok : checkTreeNode 12 85 13 [1,7,12,11,6,9,10,4,0,3,2] [] [] t179351 = true := by
  decide +kernel
def t179350 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179350_ok : checkTreeNode 12 85 13 [1,7,0,11,6,9,10,4,0,3,2] [12] [] t179350 = true := by
  decide +kernel
def t179349 : CertTree := (.conflictDup 4 6 8 10)
theorem t179349_ok : checkTreeNode 12 85 13 [1,7,11,10,6,9,0,4,12,3,2] [] [] t179349 = true := by
  decide +kernel
def t179348 : CertTree := (.conflictDup 3 5 6 8)
theorem t179348_ok : checkTreeNode 12 85 13 [1,7,11,10,6,9,12,4,0,3,2] [] [] t179348 = true := by
  decide +kernel
def t179347 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179347_ok : checkTreeNode 12 85 13 [1,7,11,10,6,9,0,4,0,3,2] [12] [] t179347 = true := by
  decide +kernel
def t179346 : CertTree := (.conflictDup 4 6 8 11)
theorem t179346_ok : checkTreeNode 12 85 13 [1,7,0,9,6,11,10,4,12,3,2] [] [] t179346 = true := by
  decide +kernel
def t179345 : CertTree := (.conflictDup 2 4 5 7)
theorem t179345_ok : checkTreeNode 12 85 13 [1,7,12,9,6,11,10,4,0,3,2] [] [] t179345 = true := by
  decide +kernel
def t179344 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179344_ok : checkTreeNode 12 85 13 [1,7,0,9,6,11,10,4,0,3,2] [12] [] t179344 = true := by
  decide +kernel
def t179343 : CertTree := (.conflictDup 3 5 8 10)
theorem t179343_ok : checkTreeNode 12 85 13 [1,7,11,9,6,0,10,4,12,3,2] [] [] t179343 = true := by
  decide +kernel
def t179342 : CertTree := (.conflictDup 2 5 5 8)
theorem t179342_ok : checkTreeNode 12 85 13 [1,7,11,9,6,12,10,4,0,3,2] [] [] t179342 = true := by
  decide +kernel
def t179341 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179341_ok : checkTreeNode 12 85 13 [1,7,11,9,6,0,10,4,0,3,2] [12] [] t179341 = true := by
  decide +kernel
def t179340 : CertTree := (.conflictDup 3 5 8 10)
theorem t179340_ok : checkTreeNode 12 85 13 [1,7,11,9,6,10,0,4,12,3,2] [] [] t179340 = true := by
  decide +kernel
def t179339 : CertTree := (.conflictDup 4 6 6 8)
theorem t179339_ok : checkTreeNode 12 85 13 [1,7,11,9,6,10,12,4,0,3,2] [] [] t179339 = true := by
  decide +kernel
def t179338 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179338_ok : checkTreeNode 12 85 13 [1,7,11,9,6,10,0,4,0,3,2] [12] [] t179338 = true := by
  decide +kernel
def t146967 : CertTree := (.conflictDup 5 7 7 9)
theorem t146967_ok : checkTreeNode 12 85 12 [1,9,0,0,6,7,8,4,11,3,2] [] [] t146967 = true := by
  decide +kernel
def t146966 : CertTree := (.advance 6 8 t179407)
theorem t146966_ok : checkTreeNode 12 85 12 [1,9,0,11,6,7,8,4,0,3,2] [] [] t146966 = true := by
  dsimp only [t146966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179407_ok]
  decide +kernel
def t146965 : CertTree := (.conflictDup 0 3 4 7)
theorem t146965_ok : checkTreeNode 12 85 12 [1,9,11,0,6,7,8,4,0,3,2] [] [] t146965 = true := by
  decide +kernel
def t146964 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146964_ok : checkTreeNode 12 85 12 [1,9,0,0,6,7,8,4,0,3,2] [11] [] t146964 = true := by
  decide +kernel
def t146963 : CertTree := (.conflictDup 3 5 8 10)
theorem t146963_ok : checkTreeNode 12 85 12 [1,9,0,8,6,7,0,4,11,3,2] [] [] t146963 = true := by
  decide +kernel
def t146962 : CertTree := (.branch false t179404 [(2,t179405),(8,t179406)])
theorem t146962_ok : checkTreeNode 12 85 12 [1,9,0,8,6,7,11,4,0,3,2] [] [] t146962 = true := by
  dsimp only [t146962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179404_ok,t179405_ok,t179406_ok]
  decide +kernel
def t146961 : CertTree := (.conflictDup 0 3 3 6)
theorem t146961_ok : checkTreeNode 12 85 12 [1,9,11,8,6,7,0,4,0,3,2] [] [] t146961 = true := by
  decide +kernel
def t146960 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146960_ok : checkTreeNode 12 85 12 [1,9,0,8,6,7,0,4,0,3,2] [11] [] t146960 = true := by
  decide +kernel
def t146959 : CertTree := (.conflictDup 0 3 7 10)
theorem t146959_ok : checkTreeNode 12 85 12 [1,9,8,0,6,7,0,4,11,3,2] [] [] t146959 = true := by
  decide +kernel
def t146958 : CertTree := (.conflictDup 0 3 5 7)
theorem t146958_ok : checkTreeNode 12 85 12 [1,9,8,0,6,7,11,4,0,3,2] [] [] t146958 = true := by
  decide +kernel
def t146957 : CertTree := (.conflictDup 1 3 3 5)
theorem t146957_ok : checkTreeNode 12 85 12 [1,9,8,11,6,7,0,4,0,3,2] [] [] t146957 = true := by
  decide +kernel
def t146956 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146956_ok : checkTreeNode 12 85 12 [1,9,8,0,6,7,0,4,0,3,2] [11] [] t146956 = true := by
  decide +kernel
def t146955 : CertTree := (.conflictDup 6 8 8 10)
theorem t146955_ok : checkTreeNode 12 85 12 [1,8,0,0,6,7,10,4,11,3,2] [] [] t146955 = true := by
  decide +kernel
def t146954 : CertTree := (.conflictDup 3 5 5 7)
theorem t146954_ok : checkTreeNode 12 85 12 [1,8,0,11,6,7,10,4,0,3,2] [] [] t146954 = true := by
  decide +kernel
def t146953 : CertTree := (.branch false t179401 [(3,t179402),(8,t179403)])
theorem t146953_ok : checkTreeNode 12 85 12 [1,8,11,0,6,7,10,4,0,3,2] [] [] t146953 = true := by
  dsimp only [t146953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179401_ok,t179402_ok,t179403_ok]
  decide +kernel
def t146952 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146952_ok : checkTreeNode 12 85 12 [1,8,0,0,6,7,10,4,0,3,2] [11] [] t146952 = true := by
  decide +kernel
def t146951 : CertTree := (.conflictDup 3 5 8 11)
theorem t146951_ok : checkTreeNode 12 85 12 [1,8,0,10,6,7,0,4,11,3,2] [] [] t146951 = true := by
  decide +kernel
def t146950 : CertTree := (.branch false t179398 [(2,t179399),(8,t179400)])
theorem t146950_ok : checkTreeNode 12 85 12 [1,8,0,10,6,7,11,4,0,3,2] [] [] t146950 = true := by
  dsimp only [t146950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179398_ok,t179399_ok,t179400_ok]
  decide +kernel
def t146949 : CertTree := (.branch false t179395 [(6,t179396),(8,t179397)])
theorem t146949_ok : checkTreeNode 12 85 12 [1,8,11,10,6,7,0,4,0,3,2] [] [] t146949 = true := by
  dsimp only [t146949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179395_ok,t179396_ok,t179397_ok]
  decide +kernel
def t146948 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146948_ok : checkTreeNode 12 85 12 [1,8,0,10,6,7,0,4,0,3,2] [11] [] t146948 = true := by
  decide +kernel
def t146947 : CertTree := (.conflictDup 1 3 7 10)
theorem t146947_ok : checkTreeNode 12 85 12 [1,8,10,0,6,7,0,4,11,3,2] [] [] t146947 = true := by
  decide +kernel
def t146946 : CertTree := (.conflictDup 1 3 5 7)
theorem t146946_ok : checkTreeNode 12 85 12 [1,8,10,0,6,7,11,4,0,3,2] [] [] t146946 = true := by
  decide +kernel
def t146945 : CertTree := (.branch false t179392 [(6,t179393),(8,t179394)])
theorem t146945_ok : checkTreeNode 12 85 12 [1,8,10,11,6,7,0,4,0,3,2] [] [] t146945 = true := by
  dsimp only [t146945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179392_ok,t179393_ok,t179394_ok]
  decide +kernel
def t146944 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146944_ok : checkTreeNode 12 85 12 [1,8,10,0,6,7,0,4,0,3,2] [11] [] t146944 = true := by
  decide +kernel
def t146943 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t146943_ok : checkTreeNode 12 85 12 [1,9,0,7,6,0,8,4,11,3,2] [] [] t146943 = true := by
  decide +kernel
def t146942 : CertTree := (.advance 6 8 t179391)
theorem t146942_ok : checkTreeNode 12 85 12 [1,9,0,7,6,11,8,4,0,3,2] [] [] t146942 = true := by
  dsimp only [t146942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179391_ok]
  decide +kernel
def t146941 : CertTree := (.advance 6 8 t179390)
theorem t146941_ok : checkTreeNode 12 85 12 [1,9,11,7,6,0,8,4,0,3,2] [] [] t146941 = true := by
  dsimp only [t146941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179390_ok]
  decide +kernel
def t146940 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146940_ok : checkTreeNode 12 85 12 [1,9,0,7,6,0,8,4,0,3,2] [11] [] t146940 = true := by
  decide +kernel
def t146939 : CertTree := (.conflictDup 4 6 8 10)
theorem t146939_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,0,4,11,3,2] [] [] t146939 = true := by
  decide +kernel
def t146938 : CertTree := (.branch false t179387 [(2,t179388),(8,t179389)])
theorem t146938_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,11,4,0,3,2] [] [] t146938 = true := by
  dsimp only [t146938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179387_ok,t179388_ok,t179389_ok]
  decide +kernel
def t146937 : CertTree := (.conflictDup 0 3 3 6)
theorem t146937_ok : checkTreeNode 12 85 12 [1,9,11,7,6,8,0,4,0,3,2] [] [] t146937 = true := by
  decide +kernel
def t146936 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146936_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,0,4,0,3,2] [11] [] t146936 = true := by
  decide +kernel
def t146935 : CertTree := (.conflictDup 0 3 7 10)
theorem t146935_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,0,4,11,3,2] [] [] t146935 = true := by
  decide +kernel
def t146934 : CertTree := (.conflictDup 2 4 6 8)
theorem t146934_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,11,4,0,3,2] [] [] t146934 = true := by
  decide +kernel
def t146933 : CertTree := (.conflictDup 1 3 4 6)
theorem t146933_ok : checkTreeNode 12 85 12 [1,9,8,7,6,11,0,4,0,3,2] [] [] t146933 = true := by
  decide +kernel
def t146932 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146932_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,0,4,0,3,2] [11] [] t146932 = true := by
  decide +kernel
def t146931 : CertTree := (.conflictDup 6 8 8 10)
theorem t146931_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,10,4,11,3,2] [] [] t146931 = true := by
  decide +kernel
def t146930 : CertTree := (.branch false t179384 [(2,t179385),(8,t179386)])
theorem t146930_ok : checkTreeNode 12 85 12 [1,8,0,7,6,11,10,4,0,3,2] [] [] t146930 = true := by
  dsimp only [t146930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179384_ok,t179385_ok,t179386_ok]
  decide +kernel
def t146929 : CertTree := (.branch false t179381 [(5,t179382),(8,t179383)])
theorem t146929_ok : checkTreeNode 12 85 12 [1,8,11,7,6,0,10,4,0,3,2] [] [] t146929 = true := by
  dsimp only [t146929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179381_ok,t179382_ok,t179383_ok]
  decide +kernel
def t146928 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146928_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,10,4,0,3,2] [11] [] t146928 = true := by
  decide +kernel
def t146927 : CertTree := (.conflictDup 4 6 8 11)
theorem t146927_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,0,4,11,3,2] [] [] t146927 = true := by
  decide +kernel
def t146926 : CertTree := (.branch false t179378 [(2,t179379),(8,t179380)])
theorem t146926_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,11,4,0,3,2] [] [] t146926 = true := by
  dsimp only [t146926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179378_ok,t179379_ok,t179380_ok]
  decide +kernel
def t146925 : CertTree := (.branch false t179375 [(6,t179376),(8,t179377)])
theorem t146925_ok : checkTreeNode 12 85 12 [1,8,11,7,6,10,0,4,0,3,2] [] [] t146925 = true := by
  dsimp only [t146925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179375_ok,t179376_ok,t179377_ok]
  decide +kernel
def t146924 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146924_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,0,4,0,3,2] [11] [] t146924 = true := by
  decide +kernel
def t146923 : CertTree := (.conflictDup 1 3 7 10)
theorem t146923_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,0,4,11,3,2] [] [] t146923 = true := by
  decide +kernel
def t146922 : CertTree := (.branch false t179372 [(5,t179373),(8,t179374)])
theorem t146922_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,11,4,0,3,2] [] [] t146922 = true := by
  dsimp only [t146922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179372_ok,t179373_ok,t179374_ok]
  decide +kernel
def t146921 : CertTree := (.conflictDup 2 4 4 6)
theorem t146921_ok : checkTreeNode 12 85 12 [1,8,10,7,6,11,0,4,0,3,2] [] [] t146921 = true := by
  decide +kernel
def t146920 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146920_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,0,4,0,3,2] [11] [] t146920 = true := by
  decide +kernel
def t146919 : CertTree := (.advance 6 8 t179371)
theorem t146919_ok : checkTreeNode 12 85 12 [1,10,7,9,6,0,8,4,0,3,2] [] [] t146919 = true := by
  dsimp only [t146919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179371_ok]
  decide +kernel
def t146918 : CertTree := (.conflictDup 1 3 8 11)
theorem t146918_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,8,4,11,3,2] [] [] t146918 = true := by
  decide +kernel
def t146917 : CertTree := (.conflictDup 0 3 4 6)
theorem t146917_ok : checkTreeNode 12 85 12 [1,9,7,0,6,11,8,4,0,3,2] [] [] t146917 = true := by
  decide +kernel
def t146916 : CertTree := (.conflictDup 0 3 3 5)
theorem t146916_ok : checkTreeNode 12 85 12 [1,9,7,11,6,0,8,4,0,3,2] [] [] t146916 = true := by
  decide +kernel
def t146915 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146915_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,8,4,0,3,2] [11] [] t146915 = true := by
  decide +kernel
def t146914 : CertTree := (.conflictDup 1 3 8 11)
theorem t146914_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,0,4,11,3,2] [] [] t146914 = true := by
  decide +kernel
def t146913 : CertTree := (.branch false t179368 [(3,t179369),(8,t179370)])
theorem t146913_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,11,4,0,3,2] [] [] t146913 = true := by
  dsimp only [t146913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179368_ok,t179369_ok,t179370_ok]
  decide +kernel
def t146912 : CertTree := (.conflictDup 0 3 3 5)
theorem t146912_ok : checkTreeNode 12 85 12 [1,9,7,11,6,8,0,4,0,3,2] [] [] t146912 = true := by
  decide +kernel
def t146911 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146911_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,0,4,0,3,2] [11] [] t146911 = true := by
  decide +kernel
def t146910 : CertTree := (.conflictDup 1 3 8 11)
theorem t146910_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,0,4,11,3,2] [] [] t146910 = true := by
  decide +kernel
def t146909 : CertTree := (.conflictDup 2 4 6 8)
theorem t146909_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,11,4,0,3,2] [] [] t146909 = true := by
  decide +kernel
def t146908 : CertTree := (.conflictDup 0 3 4 6)
theorem t146908_ok : checkTreeNode 12 85 12 [1,9,7,8,6,11,0,4,0,3,2] [] [] t146908 = true := by
  decide +kernel
def t146907 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146907_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,0,4,0,3,2] [11] [] t146907 = true := by
  decide +kernel
def t146906 : CertTree := (.conflictDup 0 3 8 11)
theorem t146906_ok : checkTreeNode 12 85 12 [1,8,7,0,6,0,10,4,11,3,2] [] [] t146906 = true := by
  decide +kernel
def t146905 : CertTree := (.branch false t179365 [(3,t179366),(8,t179367)])
theorem t146905_ok : checkTreeNode 12 85 12 [1,8,7,0,6,11,10,4,0,3,2] [] [] t146905 = true := by
  dsimp only [t146905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179365_ok,t179366_ok,t179367_ok]
  decide +kernel
def t146904 : CertTree := (.branch false t179362 [(5,t179363),(8,t179364)])
theorem t146904_ok : checkTreeNode 12 85 12 [1,8,7,11,6,0,10,4,0,3,2] [] [] t146904 = true := by
  dsimp only [t146904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179362_ok,t179363_ok,t179364_ok]
  decide +kernel
def t146903 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146903_ok : checkTreeNode 12 85 12 [1,8,7,0,6,0,10,4,0,3,2] [11] [] t146903 = true := by
  decide +kernel
def t146902 : CertTree := (.conflictDup 4 6 8 11)
theorem t146902_ok : checkTreeNode 12 85 12 [1,7,0,0,6,10,9,4,11,3,2] [] [] t146902 = true := by
  decide +kernel
def t146901 : CertTree := (.branch false t179359 [(2,t179360),(8,t179361)])
theorem t146901_ok : checkTreeNode 12 85 12 [1,7,0,11,6,10,9,4,0,3,2] [] [] t146901 = true := by
  dsimp only [t146901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179359_ok,t179360_ok,t179361_ok]
  decide +kernel
def t146900 : CertTree := (.conflictDup 0 3 5 7)
theorem t146900_ok : checkTreeNode 12 85 12 [1,7,11,0,6,10,9,4,0,3,2] [] [] t146900 = true := by
  decide +kernel
def t146899 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146899_ok : checkTreeNode 12 85 12 [1,7,0,0,6,10,9,4,0,3,2] [11] [] t146899 = true := by
  decide +kernel
def t146898 : CertTree := (.conflictDup 3 5 8 11)
theorem t146898_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,9,4,11,3,2] [] [] t146898 = true := by
  decide +kernel
def t146897 : CertTree := (.branch false t179356 [(2,t179357),(8,t179358)])
theorem t146897_ok : checkTreeNode 12 85 12 [1,7,0,10,6,11,9,4,0,3,2] [] [] t146897 = true := by
  dsimp only [t146897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179356_ok,t179357_ok,t179358_ok]
  decide +kernel
def t146896 : CertTree := (.branch false t179353 [(5,t179354),(8,t179355)])
theorem t146896_ok : checkTreeNode 12 85 12 [1,7,11,10,6,0,9,4,0,3,2] [] [] t146896 = true := by
  dsimp only [t146896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179353_ok,t179354_ok,t179355_ok]
  decide +kernel
def t146895 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146895_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,9,4,0,3,2] [11] [] t146895 = true := by
  decide +kernel
def t146894 : CertTree := (.conflictDup 0 3 7 10)
theorem t146894_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,9,4,11,3,2] [] [] t146894 = true := by
  decide +kernel
def t146893 : CertTree := (.conflictDup 1 3 4 6)
theorem t146893_ok : checkTreeNode 12 85 12 [1,7,10,0,6,11,9,4,0,3,2] [] [] t146893 = true := by
  decide +kernel
def t146892 : CertTree := (.conflictDup 1 3 3 5)
theorem t146892_ok : checkTreeNode 12 85 12 [1,7,10,11,6,0,9,4,0,3,2] [] [] t146892 = true := by
  decide +kernel
def t146891 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146891_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,9,4,0,3,2] [11] [] t146891 = true := by
  decide +kernel
def t146890 : CertTree := (.conflictDup 6 8 8 10)
theorem t146890_ok : checkTreeNode 12 85 12 [1,7,0,0,6,9,10,4,11,3,2] [] [] t146890 = true := by
  decide +kernel
def t146889 : CertTree := (.branch false t179350 [(2,t179351),(8,t179352)])
theorem t146889_ok : checkTreeNode 12 85 12 [1,7,0,11,6,9,10,4,0,3,2] [] [] t146889 = true := by
  dsimp only [t146889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179350_ok,t179351_ok,t179352_ok]
  decide +kernel
def t146888 : CertTree := (.conflictDup 0 3 5 7)
theorem t146888_ok : checkTreeNode 12 85 12 [1,7,11,0,6,9,10,4,0,3,2] [] [] t146888 = true := by
  decide +kernel
def t146887 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146887_ok : checkTreeNode 12 85 12 [1,7,0,0,6,9,10,4,0,3,2] [11] [] t146887 = true := by
  decide +kernel
def t146886 : CertTree := (.conflictDup 3 5 8 11)
theorem t146886_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,0,4,11,3,2] [] [] t146886 = true := by
  decide +kernel
def t146885 : CertTree := (.conflictDup 4 6 6 8)
theorem t146885_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,11,4,0,3,2] [] [] t146885 = true := by
  decide +kernel
def t146884 : CertTree := (.branch false t179347 [(6,t179348),(8,t179349)])
theorem t146884_ok : checkTreeNode 12 85 12 [1,7,11,10,6,9,0,4,0,3,2] [] [] t146884 = true := by
  dsimp only [t146884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179347_ok,t179348_ok,t179349_ok]
  decide +kernel
def t146883 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146883_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,0,4,0,3,2] [11] [] t146883 = true := by
  decide +kernel
def t146882 : CertTree := (.conflictDup 0 3 7 10)
theorem t146882_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,0,4,11,3,2] [] [] t146882 = true := by
  decide +kernel
def t146881 : CertTree := (.conflictDup 4 6 6 8)
theorem t146881_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,11,4,0,3,2] [] [] t146881 = true := by
  decide +kernel
def t146880 : CertTree := (.conflictDup 1 3 3 5)
theorem t146880_ok : checkTreeNode 12 85 12 [1,7,10,11,6,9,0,4,0,3,2] [] [] t146880 = true := by
  decide +kernel
def t146879 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146879_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,0,4,0,3,2] [11] [] t146879 = true := by
  decide +kernel
def t146878 : CertTree := (.conflictDup 6 8 8 10)
theorem t146878_ok : checkTreeNode 12 85 12 [1,7,0,9,6,0,10,4,11,3,2] [] [] t146878 = true := by
  decide +kernel
def t146877 : CertTree := (.branch false t179344 [(2,t179345),(8,t179346)])
theorem t146877_ok : checkTreeNode 12 85 12 [1,7,0,9,6,11,10,4,0,3,2] [] [] t146877 = true := by
  dsimp only [t146877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179344_ok,t179345_ok,t179346_ok]
  decide +kernel
def t146876 : CertTree := (.branch false t179341 [(5,t179342),(8,t179343)])
theorem t146876_ok : checkTreeNode 12 85 12 [1,7,11,9,6,0,10,4,0,3,2] [] [] t146876 = true := by
  dsimp only [t146876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179341_ok,t179342_ok,t179343_ok]
  decide +kernel
def t146875 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146875_ok : checkTreeNode 12 85 12 [1,7,0,9,6,0,10,4,0,3,2] [11] [] t146875 = true := by
  decide +kernel
def t146874 : CertTree := (.conflictDup 4 6 8 11)
theorem t146874_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,0,4,11,3,2] [] [] t146874 = true := by
  decide +kernel
def t146873 : CertTree := (.conflictDup 3 5 6 8)
theorem t146873_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,11,4,0,3,2] [] [] t146873 = true := by
  decide +kernel
def t146872 : CertTree := (.branch false t179338 [(6,t179339),(8,t179340)])
theorem t146872_ok : checkTreeNode 12 85 12 [1,7,11,9,6,10,0,4,0,3,2] [] [] t146872 = true := by
  dsimp only [t146872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179338_ok,t179339_ok,t179340_ok]
  decide +kernel
def t146871 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146871_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,0,4,0,3,2] [11] [] t146871 = true := by
  decide +kernel
def t146870 : CertTree := (.conflictDup 0 3 7 10)
theorem t146870_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,0,4,11,3,2] [] [] t146870 = true := by
  decide +kernel
def t146869 : CertTree := (.conflictDup 3 5 6 8)
theorem t146869_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,11,4,0,3,2] [] [] t146869 = true := by
  decide +kernel
def t146868 : CertTree := (.conflictDup 1 3 4 6)
theorem t146868_ok : checkTreeNode 12 85 12 [1,7,10,9,6,11,0,4,0,3,2] [] [] t146868 = true := by
  decide +kernel
def t146867 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146867_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,0,4,0,3,2] [11] [] t146867 = true := by
  decide +kernel
def t146866 : CertTree := (.conflictDup 1 3 8 11)
theorem t146866_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,10,4,11,3,2] [] [] t146866 = true := by
  decide +kernel
def t146865 : CertTree := (.conflictDup 0 3 4 6)
theorem t146865_ok : checkTreeNode 12 85 12 [1,7,9,0,6,11,10,4,0,3,2] [] [] t146865 = true := by
  decide +kernel
def t146864 : CertTree := (.conflictDup 0 3 3 5)
theorem t146864_ok : checkTreeNode 12 85 12 [1,7,9,11,6,0,10,4,0,3,2] [] [] t146864 = true := by
  decide +kernel
def t146863 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146863_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,10,4,0,3,2] [11] [] t146863 = true := by
  decide +kernel
def t107073 : CertTree := (.conflictDup 5 7 8 11)
theorem t107073_ok : checkTreeNode 12 85 11 [1,0,9,0,6,7,8,4,10,3,2] [] [] t107073 = true := by
  decide +kernel
def t107072 : CertTree := (.conflictDup 2 4 5 8)
theorem t107072_ok : checkTreeNode 12 85 11 [1,0,9,10,6,7,8,4,0,3,2] [] [] t107072 = true := by
  decide +kernel
def t107071 : CertTree := (.conflictDup 1 3 5 8)
theorem t107071_ok : checkTreeNode 12 85 11 [1,10,9,0,6,7,8,4,0,3,2] [] [] t107071 = true := by
  decide +kernel
def t107070 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107070_ok : checkTreeNode 12 85 11 [1,0,9,0,6,7,8,4,0,3,2] [10] [] t107070 = true := by
  decide +kernel
def t107069 : CertTree := (.branch false t146964 [(2,t146965),(3,t146966),(8,t146967)])
theorem t107069_ok : checkTreeNode 12 85 11 [1,9,0,0,6,7,8,4,0,3,2] [] [] t107069 = true := by
  dsimp only [t107069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146964_ok,t146965_ok,t146966_ok,t146967_ok]
  decide +kernel
def t107068 : CertTree := (.conflictDup 4 6 8 10)
theorem t107068_ok : checkTreeNode 12 85 11 [1,0,9,8,6,7,0,4,10,3,2] [] [] t107068 = true := by
  decide +kernel
def t107067 : CertTree := (.conflictDup 3 5 6 8)
theorem t107067_ok : checkTreeNode 12 85 11 [1,0,9,8,6,7,10,4,0,3,2] [] [] t107067 = true := by
  decide +kernel
def t107066 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t107066_ok : checkTreeNode 12 85 11 [1,10,9,8,6,7,0,4,0,3,2] [] [] t107066 = true := by
  decide +kernel
def t107065 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107065_ok : checkTreeNode 12 85 11 [1,0,9,8,6,7,0,4,0,3,2] [10] [] t107065 = true := by
  decide +kernel
def t107064 : CertTree := (.branch false t146960 [(2,t146961),(6,t146962),(8,t146963)])
theorem t107064_ok : checkTreeNode 12 85 11 [1,9,0,8,6,7,0,4,0,3,2] [] [] t107064 = true := by
  dsimp only [t107064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146960_ok,t146961_ok,t146962_ok,t146963_ok]
  decide +kernel
def t107063 : CertTree := (.conflictDup 3 5 8 11)
theorem t107063_ok : checkTreeNode 12 85 11 [1,0,8,9,6,7,0,4,10,3,2] [] [] t107063 = true := by
  decide +kernel
def t107062 : CertTree := (.conflictDup 2 4 5 7)
theorem t107062_ok : checkTreeNode 12 85 11 [1,0,8,9,6,7,10,4,0,3,2] [] [] t107062 = true := by
  decide +kernel
def t107061 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t107061_ok : checkTreeNode 12 85 11 [1,10,8,9,6,7,0,4,0,3,2] [] [] t107061 = true := by
  decide +kernel
def t107060 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107060_ok : checkTreeNode 12 85 11 [1,0,8,9,6,7,0,4,0,3,2] [10] [] t107060 = true := by
  decide +kernel
def t107059 : CertTree := (.branch false t146956 [(3,t146957),(6,t146958),(8,t146959)])
theorem t107059_ok : checkTreeNode 12 85 11 [1,9,8,0,6,7,0,4,0,3,2] [] [] t107059 = true := by
  dsimp only [t107059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146956_ok,t146957_ok,t146958_ok,t146959_ok]
  decide +kernel
def t107058 : CertTree := (.conflictDup 4 6 8 10)
theorem t107058_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,0,4,10,3,2] [] [] t107058 = true := by
  decide +kernel
def t107057 : CertTree := (.branch false t146952 [(2,t146953),(3,t146954),(8,t146955)])
theorem t107057_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,10,4,0,3,2] [] [] t107057 = true := by
  dsimp only [t107057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146952_ok,t146953_ok,t146954_ok,t146955_ok]
  decide +kernel
def t107056 : CertTree := (.branch false t146948 [(2,t146949),(6,t146950),(8,t146951)])
theorem t107056_ok : checkTreeNode 12 85 11 [1,8,0,10,6,7,0,4,0,3,2] [] [] t107056 = true := by
  dsimp only [t107056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146948_ok,t146949_ok,t146950_ok,t146951_ok]
  decide +kernel
def t107055 : CertTree := (.branch false t146944 [(3,t146945),(6,t146946),(8,t146947)])
theorem t107055_ok : checkTreeNode 12 85 11 [1,8,10,0,6,7,0,4,0,3,2] [] [] t107055 = true := by
  dsimp only [t107055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146944_ok,t146945_ok,t146946_ok,t146947_ok]
  decide +kernel
def t107054 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107054_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,0,4,0,3,2] [10] [] t107054 = true := by
  decide +kernel
def t107053 : CertTree := (.branch false t146940 [(2,t146941),(5,t146942),(8,t146943)])
theorem t107053_ok : checkTreeNode 12 85 11 [1,9,0,7,6,0,8,4,0,3,2] [] [] t107053 = true := by
  dsimp only [t107053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146940_ok,t146941_ok,t146942_ok,t146943_ok]
  decide +kernel
def t107052 : CertTree := (.conflictDup 3 5 8 10)
theorem t107052_ok : checkTreeNode 12 85 11 [1,0,9,7,6,8,0,4,10,3,2] [] [] t107052 = true := by
  decide +kernel
def t107051 : CertTree := (.conflictDup 4 6 6 8)
theorem t107051_ok : checkTreeNode 12 85 11 [1,0,9,7,6,8,10,4,0,3,2] [] [] t107051 = true := by
  decide +kernel
def t107050 : CertTree := (.dual 10002 [(556,p 0x5cb4a0890730839439c8),(555,p 0x2e5a5044839841ca),(556,p 0x2e5a5044839839ca)] [])
theorem t107050_ok : checkTreeNode 12 85 11 [1,10,9,7,6,8,0,4,0,3,2] [] [] t107050 = true := by
  decide +kernel
def t107049 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107049_ok : checkTreeNode 12 85 11 [1,0,9,7,6,8,0,4,0,3,2] [10] [] t107049 = true := by
  decide +kernel
def t107048 : CertTree := (.branch false t146936 [(2,t146937),(6,t146938),(8,t146939)])
theorem t107048_ok : checkTreeNode 12 85 11 [1,9,0,7,6,8,0,4,0,3,2] [] [] t107048 = true := by
  dsimp only [t107048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146936_ok,t146937_ok,t146938_ok,t146939_ok]
  decide +kernel
def t107047 : CertTree := (.branch false t146932 [(5,t146933),(6,t146934),(8,t146935)])
theorem t107047_ok : checkTreeNode 12 85 11 [1,9,8,7,6,0,0,4,0,3,2] [] [] t107047 = true := by
  dsimp only [t107047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146932_ok,t146933_ok,t146934_ok,t146935_ok]
  decide +kernel
def t107046 : CertTree := (.conflictDup 3 5 8 10)
theorem t107046_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,0,4,10,3,2] [] [] t107046 = true := by
  decide +kernel
def t107045 : CertTree := (.branch false t146928 [(2,t146929),(5,t146930),(8,t146931)])
theorem t107045_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,10,4,0,3,2] [] [] t107045 = true := by
  dsimp only [t107045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146928_ok,t146929_ok,t146930_ok,t146931_ok]
  decide +kernel
def t107044 : CertTree := (.branch false t146924 [(2,t146925),(6,t146926),(8,t146927)])
theorem t107044_ok : checkTreeNode 12 85 11 [1,8,0,7,6,10,0,4,0,3,2] [] [] t107044 = true := by
  dsimp only [t107044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146924_ok,t146925_ok,t146926_ok,t146927_ok]
  decide +kernel
def t107043 : CertTree := (.branch false t146920 [(5,t146921),(6,t146922),(8,t146923)])
theorem t107043_ok : checkTreeNode 12 85 11 [1,8,10,7,6,0,0,4,0,3,2] [] [] t107043 = true := by
  dsimp only [t107043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146920_ok,t146921_ok,t146922_ok,t146923_ok]
  decide +kernel
def t107042 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107042_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,0,4,0,3,2] [10] [] t107042 = true := by
  decide +kernel
def t107041 : CertTree := (.conflictDup 4 6 8 11)
theorem t107041_ok : checkTreeNode 12 85 11 [1,0,7,0,6,9,8,4,10,3,2] [] [] t107041 = true := by
  decide +kernel
def t107040 : CertTree := (.conflictDup 2 4 5 7)
theorem t107040_ok : checkTreeNode 12 85 11 [1,0,7,10,6,9,8,4,0,3,2] [] [] t107040 = true := by
  decide +kernel
def t107039 : CertTree := (.conflictDup 1 3 5 7)
theorem t107039_ok : checkTreeNode 12 85 11 [1,10,7,0,6,9,8,4,0,3,2] [] [] t107039 = true := by
  decide +kernel
def t107038 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107038_ok : checkTreeNode 12 85 11 [1,0,7,0,6,9,8,4,0,3,2] [10] [] t107038 = true := by
  decide +kernel
def t107037 : CertTree := (.conflictDup 3 5 8 11)
theorem t107037_ok : checkTreeNode 12 85 11 [1,0,7,9,6,0,8,4,10,3,2] [] [] t107037 = true := by
  decide +kernel
def t107036 : CertTree := (.conflictDup 2 5 5 8)
theorem t107036_ok : checkTreeNode 12 85 11 [1,0,7,9,6,10,8,4,0,3,2] [] [] t107036 = true := by
  decide +kernel
def t107035 : CertTree := (.advance 0 2 t146919)
theorem t107035_ok : checkTreeNode 12 85 11 [1,10,7,9,6,0,8,4,0,3,2] [] [] t107035 = true := by
  dsimp only [t107035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146919_ok]
  decide +kernel
def t107034 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t107034_ok : checkTreeNode 12 85 11 [1,0,7,9,6,0,8,4,0,3,2] [10] [] t107034 = true := by
  decide +kernel
def t107033 : CertTree := (.branch false t146915 [(3,t146916),(5,t146917),(8,t146918)])
theorem t107033_ok : checkTreeNode 12 85 11 [1,9,7,0,6,0,8,4,0,3,2] [] [] t107033 = true := by
  dsimp only [t107033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146915_ok,t146916_ok,t146917_ok,t146918_ok]
  decide +kernel
def t107032 : CertTree := (.conflictDup 6 8 8 10)
theorem t107032_ok : checkTreeNode 12 85 11 [1,0,7,0,6,8,9,4,10,3,2] [] [] t107032 = true := by
  decide +kernel
def t107031 : CertTree := (.conflictDup 2 4 5 7)
theorem t107031_ok : checkTreeNode 12 85 11 [1,0,7,10,6,8,9,4,0,3,2] [] [] t107031 = true := by
  decide +kernel
def t107030 : CertTree := (.conflictDup 1 3 5 7)
theorem t107030_ok : checkTreeNode 12 85 11 [1,10,7,0,6,8,9,4,0,3,2] [] [] t107030 = true := by
  decide +kernel
def t107029 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107029_ok : checkTreeNode 12 85 11 [1,0,7,0,6,8,9,4,0,3,2] [10] [] t107029 = true := by
  decide +kernel
def t107028 : CertTree := (.conflictDup 3 5 8 11)
theorem t107028_ok : checkTreeNode 12 85 11 [1,0,7,9,6,8,0,4,10,3,2] [] [] t107028 = true := by
  decide +kernel
def t107027 : CertTree := (.conflictDup 4 6 6 8)
theorem t107027_ok : checkTreeNode 12 85 11 [1,0,7,9,6,8,10,4,0,3,2] [] [] t107027 = true := by
  decide +kernel
def t107026 : CertTree := (.dual 10002 [(556,p 0x5cb4a0890730839439c8),(555,p 0x2e5a5044839841ca),(556,p 0x2e5a5044839839ca)] [])
theorem t107026_ok : checkTreeNode 12 85 11 [1,10,7,9,6,8,0,4,0,3,2] [] [] t107026 = true := by
  decide +kernel
def t107025 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107025_ok : checkTreeNode 12 85 11 [1,0,7,9,6,8,0,4,0,3,2] [10] [] t107025 = true := by
  decide +kernel
def t107024 : CertTree := (.branch false t146911 [(3,t146912),(6,t146913),(8,t146914)])
theorem t107024_ok : checkTreeNode 12 85 11 [1,9,7,0,6,8,0,4,0,3,2] [] [] t107024 = true := by
  dsimp only [t107024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146911_ok,t146912_ok,t146913_ok,t146914_ok]
  decide +kernel
def t107023 : CertTree := (.branch false t146907 [(5,t146908),(6,t146909),(8,t146910)])
theorem t107023_ok : checkTreeNode 12 85 11 [1,9,7,8,6,0,0,4,0,3,2] [] [] t107023 = true := by
  dsimp only [t107023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146907_ok,t146908_ok,t146909_ok,t146910_ok]
  decide +kernel
def t107022 : CertTree := (.conflictDup 1 3 8 11)
theorem t107022_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,0,4,10,3,2] [] [] t107022 = true := by
  decide +kernel
def t107021 : CertTree := (.branch false t146903 [(3,t146904),(5,t146905),(8,t146906)])
theorem t107021_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,10,4,0,3,2] [] [] t107021 = true := by
  dsimp only [t107021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146903_ok,t146904_ok,t146905_ok,t146906_ok]
  decide +kernel
def t107020 : CertTree := (.conflictDup 0 3 4 6)
theorem t107020_ok : checkTreeNode 12 85 11 [1,8,7,0,6,10,0,4,0,3,2] [] [] t107020 = true := by
  decide +kernel
def t107019 : CertTree := (.conflictDup 0 3 3 5)
theorem t107019_ok : checkTreeNode 12 85 11 [1,8,7,10,6,0,0,4,0,3,2] [] [] t107019 = true := by
  decide +kernel
def t107018 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t107018_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,0,4,0,3,2] [10] [] t107018 = true := by
  decide +kernel
def t107017 : CertTree := (.conflictDup 6 8 8 10)
theorem t107017_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,9,4,10,3,2] [] [] t107017 = true := by
  decide +kernel
def t107016 : CertTree := (.branch false t146899 [(2,t146900),(3,t146901),(8,t146902)])
theorem t107016_ok : checkTreeNode 12 85 11 [1,7,0,0,6,10,9,4,0,3,2] [] [] t107016 = true := by
  dsimp only [t107016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146899_ok,t146900_ok,t146901_ok,t146902_ok]
  decide +kernel
def t107015 : CertTree := (.branch false t146895 [(2,t146896),(5,t146897),(8,t146898)])
theorem t107015_ok : checkTreeNode 12 85 11 [1,7,0,10,6,0,9,4,0,3,2] [] [] t107015 = true := by
  dsimp only [t107015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146895_ok,t146896_ok,t146897_ok,t146898_ok]
  decide +kernel
def t107014 : CertTree := (.branch false t146891 [(3,t146892),(5,t146893),(8,t146894)])
theorem t107014_ok : checkTreeNode 12 85 11 [1,7,10,0,6,0,9,4,0,3,2] [] [] t107014 = true := by
  dsimp only [t107014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146891_ok,t146892_ok,t146893_ok,t146894_ok]
  decide +kernel
def t107013 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107013_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,9,4,0,3,2] [10] [] t107013 = true := by
  decide +kernel
def t107012 : CertTree := (.conflictDup 4 6 8 11)
theorem t107012_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,0,4,10,3,2] [] [] t107012 = true := by
  decide +kernel
def t107011 : CertTree := (.branch false t146887 [(2,t146888),(3,t146889),(8,t146890)])
theorem t107011_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,10,4,0,3,2] [] [] t107011 = true := by
  dsimp only [t107011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146887_ok,t146888_ok,t146889_ok,t146890_ok]
  decide +kernel
def t107010 : CertTree := (.branch false t146883 [(2,t146884),(6,t146885),(8,t146886)])
theorem t107010_ok : checkTreeNode 12 85 11 [1,7,0,10,6,9,0,4,0,3,2] [] [] t107010 = true := by
  dsimp only [t107010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146883_ok,t146884_ok,t146885_ok,t146886_ok]
  decide +kernel
def t107009 : CertTree := (.branch false t146879 [(3,t146880),(6,t146881),(8,t146882)])
theorem t107009_ok : checkTreeNode 12 85 11 [1,7,10,0,6,9,0,4,0,3,2] [] [] t107009 = true := by
  dsimp only [t107009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146879_ok,t146880_ok,t146881_ok,t146882_ok]
  decide +kernel
def t107008 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107008_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,0,4,0,3,2] [10] [] t107008 = true := by
  decide +kernel
def t107007 : CertTree := (.conflictDup 3 5 8 11)
theorem t107007_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,0,4,10,3,2] [] [] t107007 = true := by
  decide +kernel
def t107006 : CertTree := (.branch false t146875 [(2,t146876),(5,t146877),(8,t146878)])
theorem t107006_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,10,4,0,3,2] [] [] t107006 = true := by
  dsimp only [t107006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146875_ok,t146876_ok,t146877_ok,t146878_ok]
  decide +kernel
def t107005 : CertTree := (.branch false t146871 [(2,t146872),(6,t146873),(8,t146874)])
theorem t107005_ok : checkTreeNode 12 85 11 [1,7,0,9,6,10,0,4,0,3,2] [] [] t107005 = true := by
  dsimp only [t107005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146871_ok,t146872_ok,t146873_ok,t146874_ok]
  decide +kernel
def t107004 : CertTree := (.branch false t146867 [(5,t146868),(6,t146869),(8,t146870)])
theorem t107004_ok : checkTreeNode 12 85 11 [1,7,10,9,6,0,0,4,0,3,2] [] [] t107004 = true := by
  dsimp only [t107004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146867_ok,t146868_ok,t146869_ok,t146870_ok]
  decide +kernel
def t107003 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107003_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,0,4,0,3,2] [10] [] t107003 = true := by
  decide +kernel
def t107002 : CertTree := (.conflictDup 0 3 7 10)
theorem t107002_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,0,4,10,3,2] [] [] t107002 = true := by
  decide +kernel
def t107001 : CertTree := (.branch false t146863 [(3,t146864),(5,t146865),(8,t146866)])
theorem t107001_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,10,4,0,3,2] [] [] t107001 = true := by
  dsimp only [t107001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146863_ok,t146864_ok,t146865_ok,t146866_ok]
  decide +kernel
def t107000 : CertTree := (.conflictDup 1 3 4 6)
theorem t107000_ok : checkTreeNode 12 85 11 [1,7,9,0,6,10,0,4,0,3,2] [] [] t107000 = true := by
  decide +kernel
def t106999 : CertTree := (.conflictDup 1 3 3 5)
theorem t106999_ok : checkTreeNode 12 85 11 [1,7,9,10,6,0,0,4,0,3,2] [] [] t106999 = true := by
  decide +kernel
def t106998 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t106998_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,0,4,0,3,2] [10] [] t106998 = true := by
  decide +kernel
def t68950 : CertTree := (.conflictDup 6 8 8 10)
theorem t68950_ok : checkTreeNode 12 85 10 [1,0,0,0,6,7,8,4,9,3,2] [] [] t68950 = true := by
  decide +kernel
def t68949 : CertTree := (.conflictDup 3 5 5 7)
theorem t68949_ok : checkTreeNode 12 85 10 [1,0,0,9,6,7,8,4,0,3,2] [] [] t68949 = true := by
  decide +kernel
def t68948 : CertTree := (.branch false t107070 [(1,t107071),(3,t107072),(8,t107073)])
theorem t68948_ok : checkTreeNode 12 85 10 [1,0,9,0,6,7,8,4,0,3,2] [] [] t68948 = true := by
  dsimp only [t68948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107070_ok,t107071_ok,t107072_ok,t107073_ok]
  decide +kernel
def t68947 : CertTree := (.advance 0 2 t107069)
theorem t68947_ok : checkTreeNode 12 85 10 [1,9,0,0,6,7,8,4,0,3,2] [] [] t68947 = true := by
  dsimp only [t68947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107069_ok]
  decide +kernel
def t68946 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t68946_ok : checkTreeNode 12 85 10 [1,0,0,0,6,7,8,4,0,3,2] [9] [] t68946 = true := by
  decide +kernel
def t68945 : CertTree := (.conflictDup 3 5 8 11)
theorem t68945_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,0,4,9,3,2] [] [] t68945 = true := by
  decide +kernel
def t68944 : CertTree := (.conflictDup 4 6 6 8)
theorem t68944_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,9,4,0,3,2] [] [] t68944 = true := by
  decide +kernel
def t68943 : CertTree := (.branch false t107065 [(1,t107066),(6,t107067),(8,t107068)])
theorem t68943_ok : checkTreeNode 12 85 10 [1,0,9,8,6,7,0,4,0,3,2] [] [] t68943 = true := by
  dsimp only [t68943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107065_ok,t107066_ok,t107067_ok,t107068_ok]
  decide +kernel
def t68942 : CertTree := (.advance 0 2 t107064)
theorem t68942_ok : checkTreeNode 12 85 10 [1,9,0,8,6,7,0,4,0,3,2] [] [] t68942 = true := by
  dsimp only [t68942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107064_ok]
  decide +kernel
def t68941 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68941_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,0,4,0,3,2] [9] [] t68941 = true := by
  decide +kernel
def t68940 : CertTree := (.conflictDup 4 6 7 9)
theorem t68940_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,0,4,9,3,2] [] [] t68940 = true := by
  decide +kernel
def t68939 : CertTree := (.conflictDup 4 6 6 8)
theorem t68939_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,9,4,0,3,2] [] [] t68939 = true := by
  decide +kernel
def t68938 : CertTree := (.branch false t107060 [(1,t107061),(6,t107062),(8,t107063)])
theorem t68938_ok : checkTreeNode 12 85 10 [1,0,8,9,6,7,0,4,0,3,2] [] [] t68938 = true := by
  dsimp only [t68938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107060_ok,t107061_ok,t107062_ok,t107063_ok]
  decide +kernel
def t68937 : CertTree := (.advance 0 2 t107059)
theorem t68937_ok : checkTreeNode 12 85 10 [1,9,8,0,6,7,0,4,0,3,2] [] [] t68937 = true := by
  dsimp only [t68937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107059_ok]
  decide +kernel
def t68936 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68936_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,0,4,0,3,2] [9] [] t68936 = true := by
  decide +kernel
def t68935 : CertTree := (.branch false t107054 [(2,t107055),(3,t107056),(6,t107057),(8,t107058)])
theorem t68935_ok : checkTreeNode 12 85 10 [1,8,0,0,6,7,0,4,0,3,2] [] [] t68935 = true := by
  dsimp only [t68935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107054_ok,t107055_ok,t107056_ok,t107057_ok,t107058_ok]
  decide +kernel
def t68934 : CertTree := (.conflictDup 6 8 8 10)
theorem t68934_ok : checkTreeNode 12 85 10 [1,0,0,7,6,0,8,4,9,3,2] [] [] t68934 = true := by
  decide +kernel
def t68933 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68933_ok : checkTreeNode 12 85 10 [1,0,0,7,6,9,8,4,0,3,2] [] [] t68933 = true := by
  decide +kernel
def t68932 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68932_ok : checkTreeNode 12 85 10 [1,0,9,7,6,0,8,4,0,3,2] [] [] t68932 = true := by
  decide +kernel
def t68931 : CertTree := (.advance 0 2 t107053)
theorem t68931_ok : checkTreeNode 12 85 10 [1,9,0,7,6,0,8,4,0,3,2] [] [] t68931 = true := by
  dsimp only [t68931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107053_ok]
  decide +kernel
def t68930 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68930_ok : checkTreeNode 12 85 10 [1,0,0,7,6,0,8,4,0,3,2] [9] [] t68930 = true := by
  decide +kernel
def t68929 : CertTree := (.conflictDup 4 6 8 11)
theorem t68929_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,0,4,9,3,2] [] [] t68929 = true := by
  decide +kernel
def t68928 : CertTree := (.conflictDup 3 5 6 8)
theorem t68928_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,9,4,0,3,2] [] [] t68928 = true := by
  decide +kernel
def t68927 : CertTree := (.branch false t107049 [(1,t107050),(6,t107051),(8,t107052)])
theorem t68927_ok : checkTreeNode 12 85 10 [1,0,9,7,6,8,0,4,0,3,2] [] [] t68927 = true := by
  dsimp only [t68927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107049_ok,t107050_ok,t107051_ok,t107052_ok]
  decide +kernel
def t68926 : CertTree := (.advance 0 2 t107048)
theorem t68926_ok : checkTreeNode 12 85 10 [1,9,0,7,6,8,0,4,0,3,2] [] [] t68926 = true := by
  dsimp only [t68926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107048_ok]
  decide +kernel
def t68925 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68925_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,0,4,0,3,2] [9] [] t68925 = true := by
  decide +kernel
def t68924 : CertTree := (.conflictDup 3 5 7 9)
theorem t68924_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,0,4,9,3,2] [] [] t68924 = true := by
  decide +kernel
def t68923 : CertTree := (.conflictDup 3 5 6 8)
theorem t68923_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,9,4,0,3,2] [] [] t68923 = true := by
  decide +kernel
def t68922 : CertTree := (.conflictDup 2 4 4 6)
theorem t68922_ok : checkTreeNode 12 85 10 [1,0,8,7,6,9,0,4,0,3,2] [] [] t68922 = true := by
  decide +kernel
def t68921 : CertTree := (.advance 0 2 t107047)
theorem t68921_ok : checkTreeNode 12 85 10 [1,9,8,7,6,0,0,4,0,3,2] [] [] t68921 = true := by
  dsimp only [t68921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107047_ok]
  decide +kernel
def t68920 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t68920_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,0,4,0,3,2] [9] [] t68920 = true := by
  decide +kernel
def t68919 : CertTree := (.branch false t107042 [(2,t107043),(5,t107044),(6,t107045),(8,t107046)])
theorem t68919_ok : checkTreeNode 12 85 10 [1,8,0,7,6,0,0,4,0,3,2] [] [] t68919 = true := by
  dsimp only [t68919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107042_ok,t107043_ok,t107044_ok,t107045_ok,t107046_ok]
  decide +kernel
def t68918 : CertTree := (.conflictDup 6 8 8 10)
theorem t68918_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,8,4,9,3,2] [] [] t68918 = true := by
  decide +kernel
def t68917 : CertTree := (.branch false t107038 [(1,t107039),(3,t107040),(8,t107041)])
theorem t68917_ok : checkTreeNode 12 85 10 [1,0,7,0,6,9,8,4,0,3,2] [] [] t68917 = true := by
  dsimp only [t68917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107038_ok,t107039_ok,t107040_ok,t107041_ok]
  decide +kernel
def t68916 : CertTree := (.branch false t107034 [(1,t107035),(5,t107036),(8,t107037)])
theorem t68916_ok : checkTreeNode 12 85 10 [1,0,7,9,6,0,8,4,0,3,2] [] [] t68916 = true := by
  dsimp only [t68916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107034_ok,t107035_ok,t107036_ok,t107037_ok]
  decide +kernel
def t68915 : CertTree := (.advance 0 2 t107033)
theorem t68915_ok : checkTreeNode 12 85 10 [1,9,7,0,6,0,8,4,0,3,2] [] [] t68915 = true := by
  dsimp only [t68915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107033_ok]
  decide +kernel
def t68914 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68914_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,8,4,0,3,2] [9] [] t68914 = true := by
  decide +kernel
def t68913 : CertTree := (.conflictDup 4 6 8 11)
theorem t68913_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,0,4,9,3,2] [] [] t68913 = true := by
  decide +kernel
def t68912 : CertTree := (.branch false t107029 [(1,t107030),(3,t107031),(8,t107032)])
theorem t68912_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,9,4,0,3,2] [] [] t68912 = true := by
  dsimp only [t68912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107029_ok,t107030_ok,t107031_ok,t107032_ok]
  decide +kernel
def t68911 : CertTree := (.branch false t107025 [(1,t107026),(6,t107027),(8,t107028)])
theorem t68911_ok : checkTreeNode 12 85 10 [1,0,7,9,6,8,0,4,0,3,2] [] [] t68911 = true := by
  dsimp only [t68911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107025_ok,t107026_ok,t107027_ok,t107028_ok]
  decide +kernel
def t68910 : CertTree := (.advance 0 2 t107024)
theorem t68910_ok : checkTreeNode 12 85 10 [1,9,7,0,6,8,0,4,0,3,2] [] [] t68910 = true := by
  dsimp only [t68910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107024_ok]
  decide +kernel
def t68909 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68909_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,0,4,0,3,2] [9] [] t68909 = true := by
  decide +kernel
def t68908 : CertTree := (.conflictDup 3 5 8 11)
theorem t68908_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,0,4,9,3,2] [] [] t68908 = true := by
  decide +kernel
def t68907 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68907_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,9,4,0,3,2] [] [] t68907 = true := by
  decide +kernel
def t68906 : CertTree := (.conflictDup 2 4 4 6)
theorem t68906_ok : checkTreeNode 12 85 10 [1,0,7,8,6,9,0,4,0,3,2] [] [] t68906 = true := by
  decide +kernel
def t68905 : CertTree := (.advance 0 2 t107023)
theorem t68905_ok : checkTreeNode 12 85 10 [1,9,7,8,6,0,0,4,0,3,2] [] [] t68905 = true := by
  dsimp only [t68905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107023_ok]
  decide +kernel
def t68904 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t68904_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,0,4,0,3,2] [9] [] t68904 = true := by
  decide +kernel
def t68903 : CertTree := (.branch false t107018 [(3,t107019),(5,t107020),(6,t107021),(8,t107022)])
theorem t68903_ok : checkTreeNode 12 85 10 [1,8,7,0,6,0,0,4,0,3,2] [] [] t68903 = true := by
  dsimp only [t68903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107018_ok,t107019_ok,t107020_ok,t107021_ok,t107022_ok]
  decide +kernel
def t68902 : CertTree := (.dual 10 [(1,p 0x2678c628b2c318818c2),(1,p 0x2268c628b1c318818c2),(2,p 0x44d18c51618c6)] [])
theorem t68902_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,0,4,9,3,2] [] [] t68902 = true := by
  decide +kernel
def t68901 : CertTree := (.branch false t107013 [(2,t107014),(3,t107015),(5,t107016),(8,t107017)])
theorem t68901_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,9,4,0,3,2] [] [] t68901 = true := by
  dsimp only [t68901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107013_ok,t107014_ok,t107015_ok,t107016_ok,t107017_ok]
  decide +kernel
def t68900 : CertTree := (.branch false t107008 [(2,t107009),(3,t107010),(6,t107011),(8,t107012)])
theorem t68900_ok : checkTreeNode 12 85 10 [1,7,0,0,6,9,0,4,0,3,2] [] [] t68900 = true := by
  dsimp only [t68900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107008_ok,t107009_ok,t107010_ok,t107011_ok,t107012_ok]
  decide +kernel
def t68899 : CertTree := (.branch false t107003 [(2,t107004),(5,t107005),(6,t107006),(8,t107007)])
theorem t68899_ok : checkTreeNode 12 85 10 [1,7,0,9,6,0,0,4,0,3,2] [] [] t68899 = true := by
  dsimp only [t68899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107003_ok,t107004_ok,t107005_ok,t107006_ok,t107007_ok]
  decide +kernel
def t68898 : CertTree := (.branch false t106998 [(3,t106999),(5,t107000),(6,t107001),(8,t107002)])
theorem t68898_ok : checkTreeNode 12 85 10 [1,7,9,0,6,0,0,4,0,3,2] [] [] t68898 = true := by
  dsimp only [t68898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106998_ok,t106999_ok,t107000_ok,t107001_ok,t107002_ok]
  decide +kernel
def t68897 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t68897_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,0,4,0,3,2] [9] [] t68897 = true := by
  decide +kernel
def t36925 : CertTree := (.conflictDup 4 6 8 11)
theorem t36925_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,0,4,8,3,2] [] [] t36925 = true := by
  decide +kernel
def t36924 : CertTree := (.branch false t68946 [(1,t68947),(2,t68948),(3,t68949),(8,t68950)])
theorem t36924_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,8,4,0,3,2] [] [] t36924 = true := by
  dsimp only [t36924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68946_ok,t68947_ok,t68948_ok,t68949_ok,t68950_ok]
  decide +kernel
def t36923 : CertTree := (.branch false t68941 [(1,t68942),(2,t68943),(6,t68944),(8,t68945)])
theorem t36923_ok : checkTreeNode 12 85 9 [1,0,0,8,6,7,0,4,0,3,2] [] [] t36923 = true := by
  dsimp only [t36923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68941_ok,t68942_ok,t68943_ok,t68944_ok,t68945_ok]
  decide +kernel
def t36922 : CertTree := (.branch false t68936 [(1,t68937),(3,t68938),(6,t68939),(8,t68940)])
theorem t36922_ok : checkTreeNode 12 85 9 [1,0,8,0,6,7,0,4,0,3,2] [] [] t36922 = true := by
  dsimp only [t36922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68936_ok,t68937_ok,t68938_ok,t68939_ok,t68940_ok]
  decide +kernel
def t36921 : CertTree := (.advance 0 2 t68935)
theorem t36921_ok : checkTreeNode 12 85 9 [1,8,0,0,6,7,0,4,0,3,2] [] [] t36921 = true := by
  dsimp only [t36921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68935_ok]
  decide +kernel
def t36920 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t36920_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,0,4,0,3,2] [8] [] t36920 = true := by
  decide +kernel
def t36919 : CertTree := (.conflictDup 3 5 8 11)
theorem t36919_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,0,4,8,3,2] [] [] t36919 = true := by
  decide +kernel
def t36918 : CertTree := (.branch false t68930 [(1,t68931),(2,t68932),(5,t68933),(8,t68934)])
theorem t36918_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,8,4,0,3,2] [] [] t36918 = true := by
  dsimp only [t36918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68930_ok,t68931_ok,t68932_ok,t68933_ok,t68934_ok]
  decide +kernel
def t36917 : CertTree := (.branch false t68925 [(1,t68926),(2,t68927),(6,t68928),(8,t68929)])
theorem t36917_ok : checkTreeNode 12 85 9 [1,0,0,7,6,8,0,4,0,3,2] [] [] t36917 = true := by
  dsimp only [t36917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68925_ok,t68926_ok,t68927_ok,t68928_ok,t68929_ok]
  decide +kernel
def t36916 : CertTree := (.branch false t68920 [(1,t68921),(5,t68922),(6,t68923),(8,t68924)])
theorem t36916_ok : checkTreeNode 12 85 9 [1,0,8,7,6,0,0,4,0,3,2] [] [] t36916 = true := by
  dsimp only [t36916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68920_ok,t68921_ok,t68922_ok,t68923_ok,t68924_ok]
  decide +kernel
def t36915 : CertTree := (.advance 0 2 t68919)
theorem t36915_ok : checkTreeNode 12 85 9 [1,8,0,7,6,0,0,4,0,3,2] [] [] t36915 = true := by
  dsimp only [t36915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68919_ok]
  decide +kernel
def t36914 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t36914_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,0,4,0,3,2] [8] [] t36914 = true := by
  decide +kernel
def t36913 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36913_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,0,4,8,3,2] [] [] t36913 = true := by
  decide +kernel
def t36912 : CertTree := (.branch false t68914 [(1,t68915),(3,t68916),(5,t68917),(8,t68918)])
theorem t36912_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,8,4,0,3,2] [] [] t36912 = true := by
  dsimp only [t36912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68914_ok,t68915_ok,t68916_ok,t68917_ok,t68918_ok]
  decide +kernel
def t36911 : CertTree := (.branch false t68909 [(1,t68910),(3,t68911),(6,t68912),(8,t68913)])
theorem t36911_ok : checkTreeNode 12 85 9 [1,0,7,0,6,8,0,4,0,3,2] [] [] t36911 = true := by
  dsimp only [t36911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68909_ok,t68910_ok,t68911_ok,t68912_ok,t68913_ok]
  decide +kernel
def t36910 : CertTree := (.branch false t68904 [(1,t68905),(5,t68906),(6,t68907),(8,t68908)])
theorem t36910_ok : checkTreeNode 12 85 9 [1,0,7,8,6,0,0,4,0,3,2] [] [] t36910 = true := by
  dsimp only [t36910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68904_ok,t68905_ok,t68906_ok,t68907_ok,t68908_ok]
  decide +kernel
def t36909 : CertTree := (.advance 0 2 t68903)
theorem t36909_ok : checkTreeNode 12 85 9 [1,8,7,0,6,0,0,4,0,3,2] [] [] t36909 = true := by
  dsimp only [t36909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68903_ok]
  decide +kernel
def t36908 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36908_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,0,4,0,3,2] [8] [] t36908 = true := by
  decide +kernel
def t36907 : CertTree := (.branch false t68897 [(2,t68898),(3,t68899),(5,t68900),(6,t68901),(8,t68902)])
theorem t36907_ok : checkTreeNode 12 85 9 [1,7,0,0,6,0,0,4,0,3,2] [] [] t36907 = true := by
  dsimp only [t36907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68897_ok,t68898_ok,t68899_ok,t68900_ok,t68901_ok,t68902_ok]
  decide +kernel
def t18599 : CertTree := (.branch false t36920 [(1,t36921),(2,t36922),(3,t36923),(6,t36924),(8,t36925)])
theorem t18599_ok : checkTreeNode 12 85 8 [1,0,0,0,6,7,0,4,0,3,2] [] [] t18599 = true := by
  dsimp only [t18599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36920_ok,t36921_ok,t36922_ok,t36923_ok,t36924_ok,t36925_ok]
  decide +kernel
def t18598 : CertTree := (.branch false t36914 [(1,t36915),(2,t36916),(5,t36917),(6,t36918),(8,t36919)])
theorem t18598_ok : checkTreeNode 12 85 8 [1,0,0,7,6,0,0,4,0,3,2] [] [] t18598 = true := by
  dsimp only [t18598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36914_ok,t36915_ok,t36916_ok,t36917_ok,t36918_ok,t36919_ok]
  decide +kernel
def t18597 : CertTree := (.branch false t36908 [(1,t36909),(3,t36910),(5,t36911),(6,t36912),(8,t36913)])
theorem t18597_ok : checkTreeNode 12 85 8 [1,0,7,0,6,0,0,4,0,3,2] [] [] t18597 = true := by
  dsimp only [t18597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36908_ok,t36909_ok,t36910_ok,t36911_ok,t36912_ok,t36913_ok]
  decide +kernel
def t18596 : CertTree := (.advance 0 2 t36907)
theorem t18596_ok : checkTreeNode 12 85 8 [1,7,0,0,6,0,0,4,0,3,2] [] [] t18596 = true := by
  dsimp only [t18596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36907_ok]
  decide +kernel
end Pure12L85
