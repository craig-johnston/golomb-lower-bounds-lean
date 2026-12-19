import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t115029 : CertTree := (.conflictDup 4 6 7 9)
theorem t115029_ok : checkTreeNode 11 72 11 [1,3,0,2,10,5,9,8,7,6] [] [] t115029 = true := by
  decide +kernel
def t115028 : CertTree := (.conflictDup 1 3 8 10)
theorem t115028_ok : checkTreeNode 11 72 11 [1,3,10,2,0,5,9,8,7,6] [] [] t115028 = true := by
  decide +kernel
def t115027 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115027_ok : checkTreeNode 11 72 11 [1,3,0,2,0,5,9,8,7,6] [10] [] t115027 = true := by
  decide +kernel
def t115026 : CertTree := (.conflictDup 5 7 7 9)
theorem t115026_ok : checkTreeNode 11 72 11 [1,3,0,2,9,5,10,8,7,6] [] [] t115026 = true := by
  decide +kernel
def t115025 : CertTree := (.conflictDup 1 3 8 10)
theorem t115025_ok : checkTreeNode 11 72 11 [1,3,10,2,9,5,0,8,7,6] [] [] t115025 = true := by
  decide +kernel
def t115024 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115024_ok : checkTreeNode 11 72 11 [1,3,0,2,9,5,0,8,7,6] [10] [] t115024 = true := by
  decide +kernel
def t115023 : CertTree := (.conflictDup 3 6 8 10)
theorem t115023_ok : checkTreeNode 11 72 11 [1,3,0,2,9,5,8,7,10,6] [] [] t115023 = true := by
  decide +kernel
def t115022 : CertTree := (.conflictDup 1 4 6 8)
theorem t115022_ok : checkTreeNode 11 72 11 [1,3,10,2,9,5,8,7,0,6] [] [] t115022 = true := by
  decide +kernel
def t115021 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115021_ok : checkTreeNode 11 72 11 [1,3,0,2,9,5,8,7,0,6] [10] [] t115021 = true := by
  decide +kernel
def t115020 : CertTree := (.conflictDup 3 6 7 9)
theorem t115020_ok : checkTreeNode 11 72 11 [1,3,0,2,10,5,7,9,8,6] [] [] t115020 = true := by
  decide +kernel
def t115019 : CertTree := (.conflictDup 0 3 8 10)
theorem t115019_ok : checkTreeNode 11 72 11 [1,3,10,2,0,5,7,9,8,6] [] [] t115019 = true := by
  decide +kernel
def t115018 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115018_ok : checkTreeNode 11 72 11 [1,3,0,2,0,5,7,9,8,6] [10] [] t115018 = true := by
  decide +kernel
def t115017 : CertTree := (.conflictDup 3 6 8 10)
theorem t115017_ok : checkTreeNode 11 72 11 [1,3,0,2,9,5,7,8,10,6] [] [] t115017 = true := by
  decide +kernel
def t115016 : CertTree := (.conflictDup 1 4 6 8)
theorem t115016_ok : checkTreeNode 11 72 11 [1,3,10,2,9,5,7,8,0,6] [] [] t115016 = true := by
  decide +kernel
def t115015 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115015_ok : checkTreeNode 11 72 11 [1,3,0,2,9,5,7,8,0,6] [10] [] t115015 = true := by
  decide +kernel
def t115014 : CertTree := (.conflictDup 4 6 7 9)
theorem t115014_ok : checkTreeNode 11 72 11 [1,3,0,2,10,5,7,9,6,8] [] [] t115014 = true := by
  decide +kernel
def t115013 : CertTree := (.conflictDup 0 3 8 10)
theorem t115013_ok : checkTreeNode 11 72 11 [1,3,10,2,0,5,7,9,6,8] [] [] t115013 = true := by
  decide +kernel
def t115012 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115012_ok : checkTreeNode 11 72 11 [1,3,0,2,0,5,7,9,6,8] [10] [] t115012 = true := by
  decide +kernel
def t115011 : CertTree := (.conflictDup 4 6 7 9)
theorem t115011_ok : checkTreeNode 11 72 11 [1,3,0,2,10,5,8,6,9,7] [] [] t115011 = true := by
  decide +kernel
def t115010 : CertTree := (.conflictDup 0 4 8 10)
theorem t115010_ok : checkTreeNode 11 72 11 [1,3,10,2,0,5,8,6,9,7] [] [] t115010 = true := by
  decide +kernel
def t115009 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115009_ok : checkTreeNode 11 72 11 [1,3,0,2,0,5,8,6,9,7] [10] [] t115009 = true := by
  decide +kernel
def t115008 : CertTree := (.conflictDup 5 7 8 10)
theorem t115008_ok : checkTreeNode 11 72 11 [1,3,0,2,9,5,10,6,7,8] [] [] t115008 = true := by
  decide +kernel
def t115007 : CertTree := (.conflictDup 1 4 8 10)
theorem t115007_ok : checkTreeNode 11 72 11 [1,3,10,2,9,5,0,6,7,8] [] [] t115007 = true := by
  decide +kernel
def t115006 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115006_ok : checkTreeNode 11 72 11 [1,3,0,2,9,5,0,6,7,8] [10] [] t115006 = true := by
  decide +kernel
def t115005 : CertTree := (.conflictDup 3 6 7 9)
theorem t115005_ok : checkTreeNode 11 72 11 [1,3,0,2,10,5,6,8,9,7] [] [] t115005 = true := by
  decide +kernel
def t115004 : CertTree := (.conflictDup 0 4 8 10)
theorem t115004_ok : checkTreeNode 11 72 11 [1,3,10,2,0,5,6,8,9,7] [] [] t115004 = true := by
  decide +kernel
def t115003 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115003_ok : checkTreeNode 11 72 11 [1,3,0,2,0,5,6,8,9,7] [10] [] t115003 = true := by
  decide +kernel
def t76379 : CertTree := (.branch false t115027 [(2,t115028),(4,t115029)])
theorem t76379_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,9,8,7,6] [] [] t76379 = true := by
  dsimp only [t76379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115027_ok,t115028_ok,t115029_ok]
  decide +kernel
def t76378 : CertTree := (.branch false t115024 [(2,t115025),(6,t115026)])
theorem t76378_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,0,8,7,6] [] [] t76378 = true := by
  dsimp only [t76378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115024_ok,t115025_ok,t115026_ok]
  decide +kernel
def t76377 : CertTree := (.conflictDup 0 3 8 10)
theorem t76377_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,0,8,7,6] [] [] t76377 = true := by
  decide +kernel
def t76376 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76376_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,0,8,7,6] [9] [] t76376 = true := by
  decide +kernel
def t76375 : CertTree := (.conflictDup 5 7 8 10)
theorem t76375_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,9,7,8,6] [] [] t76375 = true := by
  decide +kernel
def t76374 : CertTree := (.conflictDup 4 6 8 10)
theorem t76374_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,0,7,8,6] [] [] t76374 = true := by
  decide +kernel
def t76373 : CertTree := (.conflictDup 1 4 8 10)
theorem t76373_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,0,7,8,6] [] [] t76373 = true := by
  decide +kernel
def t76372 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76372_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,0,7,8,6] [9] [] t76372 = true := by
  decide +kernel
def t76371 : CertTree := (.conflictDup 6 8 8 10)
theorem t76371_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,8,7,9,6] [] [] t76371 = true := by
  decide +kernel
def t76370 : CertTree := (.branch false t115021 [(2,t115022),(8,t115023)])
theorem t76370_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,8,7,0,6] [] [] t76370 = true := by
  dsimp only [t76370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115021_ok,t115022_ok,t115023_ok]
  decide +kernel
def t76369 : CertTree := (.conflictDup 0 4 6 8)
theorem t76369_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,8,7,0,6] [] [] t76369 = true := by
  decide +kernel
def t76368 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76368_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,8,7,0,6] [9] [] t76368 = true := by
  decide +kernel
def t76367 : CertTree := (.conflictDup 3 6 8 10)
theorem t76367_ok : checkTreeNode 11 72 10 [1,3,0,2,8,5,0,7,9,6] [] [] t76367 = true := by
  decide +kernel
def t76366 : CertTree := (.dual 9997 [(833,p 0x15292814938a4984a4a34618830c2),(2500,p 0x4a52)] [])
theorem t76366_ok : checkTreeNode 11 72 10 [1,3,0,2,8,5,9,7,0,6] [] [] t76366 = true := by
  decide +kernel
def t76365 : CertTree := (.conflictDup 0 3 4 6)
theorem t76365_ok : checkTreeNode 11 72 10 [1,3,9,2,8,5,0,7,0,6] [] [] t76365 = true := by
  decide +kernel
def t76364 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t76364_ok : checkTreeNode 11 72 10 [1,3,0,2,8,5,0,7,0,6] [9] [] t76364 = true := by
  decide +kernel
def t76363 : CertTree := (.branch false t115018 [(2,t115019),(4,t115020)])
theorem t76363_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,7,9,8,6] [] [] t76363 = true := by
  dsimp only [t76363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115018_ok,t115019_ok,t115020_ok]
  decide +kernel
def t76362 : CertTree := (.conflictDup 4 6 8 10)
theorem t76362_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,7,0,8,6] [] [] t76362 = true := by
  decide +kernel
def t76361 : CertTree := (.conflictDup 1 4 8 10)
theorem t76361_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,7,0,8,6] [] [] t76361 = true := by
  decide +kernel
def t76360 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76360_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,7,0,8,6] [9] [] t76360 = true := by
  decide +kernel
def t76359 : CertTree := (.conflictDup 6 8 8 10)
theorem t76359_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,7,8,9,6] [] [] t76359 = true := by
  decide +kernel
def t76358 : CertTree := (.branch false t115015 [(2,t115016),(8,t115017)])
theorem t76358_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,7,8,0,6] [] [] t76358 = true := by
  dsimp only [t76358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115015_ok,t115016_ok,t115017_ok]
  decide +kernel
def t76357 : CertTree := (.conflictDup 0 4 6 8)
theorem t76357_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,7,8,0,6] [] [] t76357 = true := by
  decide +kernel
def t76356 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76356_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,7,8,0,6] [9] [] t76356 = true := by
  decide +kernel
def t76355 : CertTree := (.conflictDup 3 6 8 10)
theorem t76355_ok : checkTreeNode 11 72 10 [1,3,0,2,8,5,7,0,9,6] [] [] t76355 = true := by
  decide +kernel
def t76354 : CertTree := (.dual 9996 [(833,p 0xa94940a49c4a4c34618830c2),(834,p 0x4a52)] [])
theorem t76354_ok : checkTreeNode 11 72 10 [1,3,0,2,8,5,7,9,0,6] [] [] t76354 = true := by
  decide +kernel
def t76353 : CertTree := (.conflictDup 1 3 5 7)
theorem t76353_ok : checkTreeNode 11 72 10 [1,3,9,2,8,5,7,0,0,6] [] [] t76353 = true := by
  decide +kernel
def t76352 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t76352_ok : checkTreeNode 11 72 10 [1,3,0,2,8,5,7,0,0,6] [9] [] t76352 = true := by
  decide +kernel
def t76351 : CertTree := (.conflictDup 5 7 7 9)
theorem t76351_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,9,8,6,7] [] [] t76351 = true := by
  decide +kernel
def t76350 : CertTree := (.conflictDup 4 6 7 9)
theorem t76350_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,0,8,6,7] [] [] t76350 = true := by
  decide +kernel
def t76349 : CertTree := (.conflictDup 0 3 8 10)
theorem t76349_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,0,8,6,7] [] [] t76349 = true := by
  decide +kernel
def t76348 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76348_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,0,8,6,7] [9] [] t76348 = true := by
  decide +kernel
def t76347 : CertTree := (.conflictDup 5 7 8 10)
theorem t76347_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,9,7,6,8] [] [] t76347 = true := by
  decide +kernel
def t76346 : CertTree := (.conflictDup 4 6 8 10)
theorem t76346_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,0,7,6,8] [] [] t76346 = true := by
  decide +kernel
def t76345 : CertTree := (.conflictDup 1 4 8 10)
theorem t76345_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,0,7,6,8] [] [] t76345 = true := by
  decide +kernel
def t76344 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76344_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,0,7,6,8] [9] [] t76344 = true := by
  decide +kernel
def t76343 : CertTree := (.branch false t115012 [(2,t115013),(4,t115014)])
theorem t76343_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,7,9,6,8] [] [] t76343 = true := by
  dsimp only [t76343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115012_ok,t115013_ok,t115014_ok]
  decide +kernel
def t76342 : CertTree := (.conflictDup 4 6 8 10)
theorem t76342_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,7,0,6,8] [] [] t76342 = true := by
  decide +kernel
def t76341 : CertTree := (.conflictDup 1 4 8 10)
theorem t76341_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,7,0,6,8] [] [] t76341 = true := by
  decide +kernel
def t76340 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76340_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,7,0,6,8] [9] [] t76340 = true := by
  decide +kernel
def t76339 : CertTree := (.conflictDup 6 8 8 10)
theorem t76339_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,9,6,8,7] [] [] t76339 = true := by
  decide +kernel
def t76338 : CertTree := (.conflictDup 4 6 7 9)
theorem t76338_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,0,6,8,7] [] [] t76338 = true := by
  decide +kernel
def t76337 : CertTree := (.conflictDup 0 4 8 10)
theorem t76337_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,0,6,8,7] [] [] t76337 = true := by
  decide +kernel
def t76336 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76336_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,0,6,8,7] [9] [] t76336 = true := by
  decide +kernel
def t76335 : CertTree := (.branch false t115009 [(2,t115010),(4,t115011)])
theorem t76335_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,8,6,9,7] [] [] t76335 = true := by
  dsimp only [t76335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115009_ok,t115010_ok,t115011_ok]
  decide +kernel
def t76334 : CertTree := (.conflictDup 4 6 6 8)
theorem t76334_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,8,6,0,7] [] [] t76334 = true := by
  decide +kernel
def t76333 : CertTree := (.conflictDup 1 4 6 8)
theorem t76333_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,8,6,0,7] [] [] t76333 = true := by
  decide +kernel
def t76332 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76332_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,8,6,0,7] [9] [] t76332 = true := by
  decide +kernel
def t76331 : CertTree := (.conflictDup 6 8 8 10)
theorem t76331_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,9,6,7,8] [] [] t76331 = true := by
  decide +kernel
def t76330 : CertTree := (.branch false t115006 [(2,t115007),(6,t115008)])
theorem t76330_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,0,6,7,8] [] [] t76330 = true := by
  dsimp only [t76330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115006_ok,t115007_ok,t115008_ok]
  decide +kernel
def t76329 : CertTree := (.conflictDup 0 4 8 10)
theorem t76329_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,0,6,7,8] [] [] t76329 = true := by
  decide +kernel
def t76328 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76328_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,0,6,7,8] [9] [] t76328 = true := by
  decide +kernel
def t76327 : CertTree := (.conflictDup 6 8 8 10)
theorem t76327_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,6,9,8,7] [] [] t76327 = true := by
  decide +kernel
def t76326 : CertTree := (.conflictDup 3 5 5 7)
theorem t76326_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,6,0,8,7] [] [] t76326 = true := by
  decide +kernel
def t76325 : CertTree := (.conflictDup 0 4 8 10)
theorem t76325_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,6,0,8,7] [] [] t76325 = true := by
  decide +kernel
def t76324 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76324_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,6,0,8,7] [9] [] t76324 = true := by
  decide +kernel
def t76323 : CertTree := (.branch false t115003 [(2,t115004),(4,t115005)])
theorem t76323_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,6,8,9,7] [] [] t76323 = true := by
  dsimp only [t76323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115003_ok,t115004_ok,t115005_ok]
  decide +kernel
def t76322 : CertTree := (.conflictDup 4 6 6 8)
theorem t76322_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,6,8,0,7] [] [] t76322 = true := by
  decide +kernel
def t76321 : CertTree := (.conflictDup 1 4 6 8)
theorem t76321_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,6,8,0,7] [] [] t76321 = true := by
  decide +kernel
def t76320 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76320_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,6,8,0,7] [9] [] t76320 = true := by
  decide +kernel
def t76319 : CertTree := (.conflictDup 6 8 8 10)
theorem t76319_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,6,9,7,8] [] [] t76319 = true := by
  decide +kernel
def t76318 : CertTree := (.conflictDup 3 5 5 7)
theorem t76318_ok : checkTreeNode 11 72 10 [1,3,0,2,9,5,6,0,7,8] [] [] t76318 = true := by
  decide +kernel
def t76317 : CertTree := (.conflictDup 0 4 8 10)
theorem t76317_ok : checkTreeNode 11 72 10 [1,3,9,2,0,5,6,0,7,8] [] [] t76317 = true := by
  decide +kernel
def t76316 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76316_ok : checkTreeNode 11 72 10 [1,3,0,2,0,5,6,0,7,8] [9] [] t76316 = true := by
  decide +kernel
def t43409 : CertTree := (.branch false t76376 [(2,t76377),(4,t76378),(6,t76379)])
theorem t43409_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,8,7,6] [] [] t43409 = true := by
  dsimp only [t43409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76376_ok,t76377_ok,t76378_ok,t76379_ok]
  decide +kernel
def t43408 : CertTree := (.conflictDup 5 7 8 10)
theorem t43408_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,8,0,7,6] [] [] t43408 = true := by
  decide +kernel
def t43407 : CertTree := (.conflictDup 4 6 8 10)
theorem t43407_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,0,0,7,6] [] [] t43407 = true := by
  decide +kernel
def t43406 : CertTree := (.conflictDup 1 4 8 10)
theorem t43406_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,0,0,7,6] [] [] t43406 = true := by
  decide +kernel
def t43405 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43405_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,0,7,6] [8] [] t43405 = true := by
  decide +kernel
def t43404 : CertTree := (.branch false t76372 [(2,t76373),(4,t76374),(6,t76375)])
theorem t43404_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,7,8,6] [] [] t43404 = true := by
  dsimp only [t43404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76372_ok,t76373_ok,t76374_ok,t76375_ok]
  decide +kernel
def t43403 : CertTree := (.branch false t76368 [(2,t76369),(4,t76370),(8,t76371)])
theorem t43403_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,8,7,0,6] [] [] t43403 = true := by
  dsimp only [t43403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76368_ok,t76369_ok,t76370_ok,t76371_ok]
  decide +kernel
def t43402 : CertTree := (.branch false t76364 [(2,t76365),(6,t76366),(8,t76367)])
theorem t43402_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,0,7,0,6] [] [] t43402 = true := by
  dsimp only [t43402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76364_ok,t76365_ok,t76366_ok,t76367_ok]
  decide +kernel
def t43401 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43401_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,0,7,0,6] [] [] t43401 = true := by
  decide +kernel
def t43400 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43400_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,7,0,6] [8] [] t43400 = true := by
  decide +kernel
def t43399 : CertTree := (.branch false t76360 [(2,t76361),(4,t76362),(7,t76363)])
theorem t43399_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,7,0,8,6] [] [] t43399 = true := by
  dsimp only [t43399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76360_ok,t76361_ok,t76362_ok,t76363_ok]
  decide +kernel
def t43398 : CertTree := (.branch false t76356 [(2,t76357),(4,t76358),(8,t76359)])
theorem t43398_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,7,8,0,6] [] [] t43398 = true := by
  dsimp only [t43398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76356_ok,t76357_ok,t76358_ok,t76359_ok]
  decide +kernel
def t43397 : CertTree := (.branch false t76352 [(2,t76353),(7,t76354),(8,t76355)])
theorem t43397_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,7,0,0,6] [] [] t43397 = true := by
  dsimp only [t43397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76352_ok,t76353_ok,t76354_ok,t76355_ok]
  decide +kernel
def t43396 : CertTree := (.conflictDup 0 3 5 7)
theorem t43396_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,7,0,0,6] [] [] t43396 = true := by
  decide +kernel
def t43395 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t43395_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,7,0,0,6] [8] [] t43395 = true := by
  decide +kernel
def t43394 : CertTree := (.conflictDup 3 6 8 10)
theorem t43394_ok : checkTreeNode 11 72 9 [1,3,0,2,7,5,0,0,8,6] [] [] t43394 = true := by
  decide +kernel
def t43393 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t43393_ok : checkTreeNode 11 72 9 [1,3,0,2,7,5,0,8,0,6] [] [] t43393 = true := by
  decide +kernel
def t43392 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t43392_ok : checkTreeNode 11 72 9 [1,3,0,2,7,5,8,0,0,6] [] [] t43392 = true := by
  decide +kernel
def t43391 : CertTree := (.conflictDup 0 3 4 6)
theorem t43391_ok : checkTreeNode 11 72 9 [1,3,8,2,7,5,0,0,0,6] [] [] t43391 = true := by
  decide +kernel
def t43390 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t43390_ok : checkTreeNode 11 72 9 [1,3,0,2,7,5,0,0,0,6] [8] [] t43390 = true := by
  decide +kernel
def t43389 : CertTree := (.branch false t76348 [(2,t76349),(4,t76350),(6,t76351)])
theorem t43389_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,8,6,7] [] [] t43389 = true := by
  dsimp only [t43389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76348_ok,t76349_ok,t76350_ok,t76351_ok]
  decide +kernel
def t43388 : CertTree := (.conflictDup 5 7 8 10)
theorem t43388_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,8,0,6,7] [] [] t43388 = true := by
  decide +kernel
def t43387 : CertTree := (.conflictDup 4 6 8 10)
theorem t43387_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,0,0,6,7] [] [] t43387 = true := by
  decide +kernel
def t43386 : CertTree := (.conflictDup 1 4 8 10)
theorem t43386_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,0,0,6,7] [] [] t43386 = true := by
  decide +kernel
def t43385 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43385_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,0,6,7] [8] [] t43385 = true := by
  decide +kernel
def t43384 : CertTree := (.branch false t76344 [(2,t76345),(4,t76346),(6,t76347)])
theorem t43384_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,7,6,8] [] [] t43384 = true := by
  dsimp only [t43384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76344_ok,t76345_ok,t76346_ok,t76347_ok]
  decide +kernel
def t43383 : CertTree := (.conflictDup 5 7 7 9)
theorem t43383_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,8,7,6,0] [] [] t43383 = true := by
  decide +kernel
def t43382 : CertTree := (.conflictDup 4 6 7 9)
theorem t43382_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,0,7,6,0] [] [] t43382 = true := by
  decide +kernel
def t43381 : CertTree := (.conflictDup 1 4 7 9)
theorem t43381_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,0,7,6,0] [] [] t43381 = true := by
  decide +kernel
def t43380 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43380_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,7,6,0] [8] [] t43380 = true := by
  decide +kernel
def t43379 : CertTree := (.branch false t76340 [(2,t76341),(4,t76342),(7,t76343)])
theorem t43379_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,7,0,6,8] [] [] t43379 = true := by
  dsimp only [t43379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76340_ok,t76341_ok,t76342_ok,t76343_ok]
  decide +kernel
def t43378 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43378_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,7,8,6,0] [] [] t43378 = true := by
  decide +kernel
def t43377 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t43377_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,7,0,6,0] [] [] t43377 = true := by
  decide +kernel
def t43376 : CertTree := (.conflictDup 0 3 5 7)
theorem t43376_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,7,0,6,0] [] [] t43376 = true := by
  decide +kernel
def t43375 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43375_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,7,0,6,0] [8] [] t43375 = true := by
  decide +kernel
def t43374 : CertTree := (.branch false t76336 [(2,t76337),(4,t76338),(6,t76339)])
theorem t43374_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,6,8,7] [] [] t43374 = true := by
  dsimp only [t43374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76336_ok,t76337_ok,t76338_ok,t76339_ok]
  decide +kernel
def t43373 : CertTree := (.branch false t76332 [(2,t76333),(4,t76334),(8,t76335)])
theorem t43373_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,8,6,0,7] [] [] t43373 = true := by
  dsimp only [t43373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76332_ok,t76333_ok,t76334_ok,t76335_ok]
  decide +kernel
def t43372 : CertTree := (.dual 9997 [(278,p 0x54a4a0a94730939449c834618830c2),(555,p 0x54a4a0a92730839441c834618830c2)] [])
theorem t43372_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,0,6,0,7] [] [] t43372 = true := by
  decide +kernel
def t43371 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43371_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,0,6,0,7] [] [] t43371 = true := by
  decide +kernel
def t43370 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43370_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,6,0,7] [8] [] t43370 = true := by
  decide +kernel
def t43369 : CertTree := (.branch false t76328 [(2,t76329),(4,t76330),(6,t76331)])
theorem t43369_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,6,7,8] [] [] t43369 = true := by
  dsimp only [t43369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76328_ok,t76329_ok,t76330_ok,t76331_ok]
  decide +kernel
def t43368 : CertTree := (.conflictDup 5 7 7 9)
theorem t43368_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,8,6,7,0] [] [] t43368 = true := by
  decide +kernel
def t43367 : CertTree := (.conflictDup 4 6 7 9)
theorem t43367_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,0,6,7,0] [] [] t43367 = true := by
  decide +kernel
def t43366 : CertTree := (.conflictDup 1 4 7 9)
theorem t43366_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,0,6,7,0] [] [] t43366 = true := by
  decide +kernel
def t43365 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43365_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,0,6,7,0] [8] [] t43365 = true := by
  decide +kernel
def t43364 : CertTree := (.branch false t76324 [(2,t76325),(4,t76326),(7,t76327)])
theorem t43364_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,6,0,8,7] [] [] t43364 = true := by
  dsimp only [t43364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76324_ok,t76325_ok,t76326_ok,t76327_ok]
  decide +kernel
def t43363 : CertTree := (.branch false t76320 [(2,t76321),(4,t76322),(8,t76323)])
theorem t43363_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,6,8,0,7] [] [] t43363 = true := by
  dsimp only [t43363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76320_ok,t76321_ok,t76322_ok,t76323_ok]
  decide +kernel
def t43362 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t43362_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,6,0,0,7] [] [] t43362 = true := by
  decide +kernel
def t43361 : CertTree := (.conflictDup 1 3 5 7)
theorem t43361_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,6,0,0,7] [] [] t43361 = true := by
  decide +kernel
def t43360 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t43360_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,6,0,0,7] [8] [] t43360 = true := by
  decide +kernel
def t43359 : CertTree := (.branch false t76316 [(2,t76317),(4,t76318),(7,t76319)])
theorem t43359_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,6,0,7,8] [] [] t43359 = true := by
  dsimp only [t43359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76316_ok,t76317_ok,t76318_ok,t76319_ok]
  decide +kernel
def t43358 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43358_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,6,8,7,0] [] [] t43358 = true := by
  decide +kernel
def t43357 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t43357_ok : checkTreeNode 11 72 9 [1,3,0,2,8,5,6,0,7,0] [] [] t43357 = true := by
  decide +kernel
def t43356 : CertTree := (.conflictDup 1 3 5 7)
theorem t43356_ok : checkTreeNode 11 72 9 [1,3,8,2,0,5,6,0,7,0] [] [] t43356 = true := by
  decide +kernel
def t43355 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43355_ok : checkTreeNode 11 72 9 [1,3,0,2,0,5,6,0,7,0] [8] [] t43355 = true := by
  decide +kernel
def t21177 : CertTree := (.branch false t43405 [(2,t43406),(4,t43407),(6,t43408),(7,t43409)])
theorem t21177_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,0,7,6] [] [] t21177 = true := by
  dsimp only [t21177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43405_ok,t43406_ok,t43407_ok,t43408_ok,t43409_ok]
  decide +kernel
def t21176 : CertTree := (.branch false t43400 [(2,t43401),(4,t43402),(6,t43403),(8,t43404)])
theorem t21176_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,7,0,6] [] [] t21176 = true := by
  dsimp only [t21176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43400_ok,t43401_ok,t43402_ok,t43403_ok,t43404_ok]
  decide +kernel
def t21175 : CertTree := (.branch false t43395 [(2,t43396),(4,t43397),(7,t43398),(8,t43399)])
theorem t21175_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,7,0,0,6] [] [] t21175 = true := by
  dsimp only [t21175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43395_ok,t43396_ok,t43397_ok,t43398_ok,t43399_ok]
  decide +kernel
def t21174 : CertTree := (.branch false t43390 [(2,t43391),(6,t43392),(7,t43393),(8,t43394)])
theorem t21174_ok : checkTreeNode 11 72 8 [1,3,0,2,7,5,0,0,0,6] [] [] t21174 = true := by
  dsimp only [t21174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43390_ok,t43391_ok,t43392_ok,t43393_ok,t43394_ok]
  decide +kernel
def t21173 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t21173_ok : checkTreeNode 11 72 8 [1,3,7,2,0,5,0,0,0,6] [] [] t21173 = true := by
  decide +kernel
def t21172 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t21172_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,0,0,6] [7] [] t21172 = true := by
  decide +kernel
def t21171 : CertTree := (.branch false t43385 [(2,t43386),(4,t43387),(6,t43388),(7,t43389)])
theorem t21171_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,0,6,7] [] [] t21171 = true := by
  dsimp only [t21171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43385_ok,t43386_ok,t43387_ok,t43388_ok,t43389_ok]
  decide +kernel
def t21170 : CertTree := (.branch false t43380 [(2,t43381),(4,t43382),(6,t43383),(9,t43384)])
theorem t21170_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,7,6,0] [] [] t21170 = true := by
  dsimp only [t21170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43380_ok,t43381_ok,t43382_ok,t43383_ok,t43384_ok]
  decide +kernel
def t21169 : CertTree := (.branch false t43375 [(2,t43376),(4,t43377),(7,t43378),(9,t43379)])
theorem t21169_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,7,0,6,0] [] [] t21169 = true := by
  dsimp only [t21169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43375_ok,t43376_ok,t43377_ok,t43378_ok,t43379_ok]
  decide +kernel
def t21168 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730839441c834618830c2),(834,p 0x294a2239ce),(833,p 0xa5284210)] [])
theorem t21168_ok : checkTreeNode 11 72 8 [1,3,0,2,7,5,0,0,6,0] [] [] t21168 = true := by
  decide +kernel
def t21167 : CertTree := (.dual 10000 [(1111,p 0xa94a4954c7398398a18a40a51852882942),(2222,p 0x2a52924c739c318a),(2223,p 0xa52839ce)] [])
theorem t21167_ok : checkTreeNode 11 72 8 [1,3,7,2,0,5,0,0,6,0] [] [] t21167 = true := by
  decide +kernel
def t21166 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t21166_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,0,6,0] [7] [] t21166 = true := by
  decide +kernel
def t21165 : CertTree := (.branch false t43370 [(2,t43371),(4,t43372),(6,t43373),(8,t43374)])
theorem t21165_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,6,0,7] [] [] t21165 = true := by
  dsimp only [t21165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43370_ok,t43371_ok,t43372_ok,t43373_ok,t43374_ok]
  decide +kernel
def t21164 : CertTree := (.branch false t43365 [(2,t43366),(4,t43367),(6,t43368),(9,t43369)])
theorem t21164_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,6,7,0] [] [] t21164 = true := by
  dsimp only [t21164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43365_ok,t43366_ok,t43367_ok,t43368_ok,t43369_ok]
  decide +kernel
def t21163 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21163_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,7,6,0,0] [] [] t21163 = true := by
  decide +kernel
def t21162 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t21162_ok : checkTreeNode 11 72 8 [1,3,0,2,7,5,0,6,0,0] [] [] t21162 = true := by
  decide +kernel
def t21161 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21161_ok : checkTreeNode 11 72 8 [1,3,7,2,0,5,0,6,0,0] [] [] t21161 = true := by
  decide +kernel
def t21160 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21160_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,0,6,0,0] [7] [] t21160 = true := by
  decide +kernel
def t21159 : CertTree := (.branch false t43360 [(2,t43361),(4,t43362),(7,t43363),(8,t43364)])
theorem t21159_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,6,0,0,7] [] [] t21159 = true := by
  dsimp only [t21159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43360_ok,t43361_ok,t43362_ok,t43363_ok,t43364_ok]
  decide +kernel
def t21158 : CertTree := (.branch false t43355 [(2,t43356),(4,t43357),(7,t43358),(9,t43359)])
theorem t21158_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,6,0,7,0] [] [] t21158 = true := by
  dsimp only [t21158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43355_ok,t43356_ok,t43357_ok,t43358_ok,t43359_ok]
  decide +kernel
def t21157 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21157_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,6,7,0,0] [] [] t21157 = true := by
  decide +kernel
def t21156 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t21156_ok : checkTreeNode 11 72 8 [1,3,0,2,7,5,6,0,0,0] [] [] t21156 = true := by
  decide +kernel
def t21155 : CertTree := (.conflictDup 0 3 5 7)
theorem t21155_ok : checkTreeNode 11 72 8 [1,3,7,2,0,5,6,0,0,0] [] [] t21155 = true := by
  decide +kernel
def t21154 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t21154_ok : checkTreeNode 11 72 8 [1,3,0,2,0,5,6,0,0,0] [7] [] t21154 = true := by
  decide +kernel
def t7849 : CertTree := (.branch false t21172 [(2,t21173),(4,t21174),(6,t21175),(7,t21176),(8,t21177)])
theorem t7849_ok : checkTreeNode 11 72 7 [1,3,0,2,0,5,0,0,0,6] [] [] t7849 = true := by
  dsimp only [t7849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21172_ok,t21173_ok,t21174_ok,t21175_ok,t21176_ok,t21177_ok]
  decide +kernel
def t7848 : CertTree := (.branch false t21166 [(2,t21167),(4,t21168),(6,t21169),(7,t21170),(9,t21171)])
theorem t7848_ok : checkTreeNode 11 72 7 [1,3,0,2,0,5,0,0,6,0] [] [] t7848 = true := by
  dsimp only [t7848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21166_ok,t21167_ok,t21168_ok,t21169_ok,t21170_ok,t21171_ok]
  decide +kernel
def t7847 : CertTree := (.branch false t21160 [(2,t21161),(4,t21162),(6,t21163),(8,t21164),(9,t21165)])
theorem t7847_ok : checkTreeNode 11 72 7 [1,3,0,2,0,5,0,6,0,0] [] [] t7847 = true := by
  dsimp only [t7847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21160_ok,t21161_ok,t21162_ok,t21163_ok,t21164_ok,t21165_ok]
  decide +kernel
def t7846 : CertTree := (.branch false t21154 [(2,t21155),(4,t21156),(7,t21157),(8,t21158),(9,t21159)])
theorem t7846_ok : checkTreeNode 11 72 7 [1,3,0,2,0,5,6,0,0,0] [] [] t7846 = true := by
  dsimp only [t7846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21154_ok,t21155_ok,t21156_ok,t21157_ok,t21158_ok,t21159_ok]
  decide +kernel
def t7845 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t7845_ok : checkTreeNode 11 72 7 [1,3,0,2,6,5,0,0,0,0] [] [] t7845 = true := by
  decide +kernel
def t7844 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t7844_ok : checkTreeNode 11 72 7 [1,3,6,2,0,5,0,0,0,0] [] [] t7844 = true := by
  decide +kernel
def t7843 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t7843_ok : checkTreeNode 11 72 7 [1,3,0,2,0,5,0,0,0,0] [6] [] t7843 = true := by
  decide +kernel
def t2259 : CertTree := (.branch false t7843 [(2,t7844),(4,t7845),(6,t7846),(7,t7847),(8,t7848),(9,t7849)])
theorem t2259_ok : checkTreeNode 11 72 6 [1,3,0,2,0,5,0,0,0,0] [] [] t2259 = true := by
  dsimp only [t2259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7843_ok,t7844_ok,t7845_ok,t7846_ok,t7847_ok,t7848_ok,t7849_ok]
  decide +kernel
end Pure11L72
