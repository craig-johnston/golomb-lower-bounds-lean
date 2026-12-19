import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t183496 : CertTree := (.conflictDup 1 5 7 10)
theorem t183496_ok : checkTreeNode 11 72 13 [1,2,12,5,8,6,4,11,9,7] [] [] t183496 = true := by
  decide +kernel
def t183495 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183495_ok : checkTreeNode 11 72 13 [1,2,0,5,8,6,4,11,9,7] [12] [] t183495 = true := by
  decide +kernel
def t151042 : CertTree := (.conflictDup 3 6 6 10)
theorem t151042_ok : checkTreeNode 11 72 12 [1,2,0,5,11,9,4,6,8,7] [] [] t151042 = true := by
  decide +kernel
def t151041 : CertTree := (.conflictDup 0 3 7 9)
theorem t151041_ok : checkTreeNode 11 72 12 [1,2,11,5,0,9,4,6,8,7] [] [] t151041 = true := by
  decide +kernel
def t151040 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151040_ok : checkTreeNode 11 72 12 [1,2,0,5,0,9,4,6,8,7] [11] [] t151040 = true := by
  decide +kernel
def t151039 : CertTree := (.conflictDup 5 7 7 9)
theorem t151039_ok : checkTreeNode 11 72 12 [1,2,0,5,8,11,4,6,9,7] [] [] t151039 = true := by
  decide +kernel
def t151038 : CertTree := (.conflictDup 2 4 8 10)
theorem t151038_ok : checkTreeNode 11 72 12 [1,2,11,5,8,0,4,6,9,7] [] [] t151038 = true := by
  decide +kernel
def t151037 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151037_ok : checkTreeNode 11 72 12 [1,2,0,5,8,0,4,6,9,7] [11] [] t151037 = true := by
  decide +kernel
def t151036 : CertTree := (.conflictDup 5 7 8 10)
theorem t151036_ok : checkTreeNode 11 72 12 [1,2,0,5,9,11,4,6,7,8] [] [] t151036 = true := by
  decide +kernel
def t151035 : CertTree := (.conflictDup 1 3 7 9)
theorem t151035_ok : checkTreeNode 11 72 12 [1,2,11,5,9,0,4,6,7,8] [] [] t151035 = true := by
  decide +kernel
def t151034 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151034_ok : checkTreeNode 11 72 12 [1,2,0,5,9,0,4,6,7,8] [11] [] t151034 = true := by
  decide +kernel
def t151033 : CertTree := (.conflictDup 4 6 7 9)
theorem t151033_ok : checkTreeNode 11 72 12 [1,2,0,5,11,6,4,9,8,7] [] [] t151033 = true := by
  decide +kernel
def t151032 : CertTree := (.conflictDup 1 3 6 8)
theorem t151032_ok : checkTreeNode 11 72 12 [1,2,11,5,0,6,4,9,8,7] [] [] t151032 = true := by
  decide +kernel
def t151031 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151031_ok : checkTreeNode 11 72 12 [1,2,0,5,0,6,4,9,8,7] [11] [] t151031 = true := by
  decide +kernel
def t151030 : CertTree := (.branch false t183495 [(2,t183496)])
theorem t151030_ok : checkTreeNode 11 72 12 [1,2,0,5,8,6,4,11,9,7] [] [] t151030 = true := by
  dsimp only [t151030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183495_ok,t183496_ok]
  decide +kernel
def t151029 : CertTree := (.conflictDup 2 4 8 10)
theorem t151029_ok : checkTreeNode 11 72 12 [1,2,11,5,8,6,4,0,9,7] [] [] t151029 = true := by
  decide +kernel
def t151028 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151028_ok : checkTreeNode 11 72 12 [1,2,0,5,8,6,4,0,9,7] [11] [] t151028 = true := by
  decide +kernel
def t112387 : CertTree := (.conflictDup 4 6 6 9)
theorem t112387_ok : checkTreeNode 11 72 11 [1,2,0,5,9,10,4,8,7,6] [] [] t112387 = true := by
  decide +kernel
def t112386 : CertTree := (.conflictDup 0 3 8 10)
theorem t112386_ok : checkTreeNode 11 72 11 [1,2,10,5,9,0,4,8,7,6] [] [] t112386 = true := by
  decide +kernel
def t112385 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112385_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,4,8,7,6] [10] [] t112385 = true := by
  decide +kernel
def t112384 : CertTree := (.conflictDup 4 6 7 9)
theorem t112384_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,4,10,7,6] [] [] t112384 = true := by
  decide +kernel
def t112383 : CertTree := (.conflictDup 0 3 8 10)
theorem t112383_ok : checkTreeNode 11 72 11 [1,2,10,5,9,8,4,0,7,6] [] [] t112383 = true := by
  decide +kernel
def t112382 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112382_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,4,0,7,6] [10] [] t112382 = true := by
  decide +kernel
def t112381 : CertTree := (.conflictDup 3 5 7 9)
theorem t112381_ok : checkTreeNode 11 72 11 [1,2,0,5,10,9,4,7,8,6] [] [] t112381 = true := by
  decide +kernel
def t112380 : CertTree := (.conflictDup 2 4 7 9)
theorem t112380_ok : checkTreeNode 11 72 11 [1,2,10,5,0,9,4,7,8,6] [] [] t112380 = true := by
  decide +kernel
def t112379 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112379_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,4,7,8,6] [10] [] t112379 = true := by
  decide +kernel
def t112378 : CertTree := (.conflictDup 3 5 8 10)
theorem t112378_ok : checkTreeNode 11 72 11 [1,2,0,5,10,8,4,7,9,6] [] [] t112378 = true := by
  decide +kernel
def t112377 : CertTree := (.conflictDup 2 4 8 10)
theorem t112377_ok : checkTreeNode 11 72 11 [1,2,10,5,0,8,4,7,9,6] [] [] t112377 = true := by
  decide +kernel
def t112376 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112376_ok : checkTreeNode 11 72 11 [1,2,0,5,0,8,4,7,9,6] [10] [] t112376 = true := by
  decide +kernel
def t112375 : CertTree := (.conflictDup 4 6 7 9)
theorem t112375_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,4,7,10,6] [] [] t112375 = true := by
  decide +kernel
def t112374 : CertTree := (.conflictDup 1 3 5 7)
theorem t112374_ok : checkTreeNode 11 72 11 [1,2,10,5,9,8,4,7,0,6] [] [] t112374 = true := by
  decide +kernel
def t112373 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112373_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,4,7,0,6] [10] [] t112373 = true := by
  decide +kernel
def t112372 : CertTree := (.conflictDup 4 7 7 10)
theorem t112372_ok : checkTreeNode 11 72 11 [1,2,0,5,8,10,4,7,9,6] [] [] t112372 = true := by
  decide +kernel
def t112371 : CertTree := (.conflictDup 2 4 8 10)
theorem t112371_ok : checkTreeNode 11 72 11 [1,2,10,5,8,0,4,7,9,6] [] [] t112371 = true := by
  decide +kernel
def t112370 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112370_ok : checkTreeNode 11 72 11 [1,2,0,5,8,0,4,7,9,6] [10] [] t112370 = true := by
  decide +kernel
def t112369 : CertTree := (.conflictDup 4 6 7 9)
theorem t112369_ok : checkTreeNode 11 72 11 [1,2,0,5,10,7,4,9,8,6] [] [] t112369 = true := by
  decide +kernel
def t112368 : CertTree := (.conflictDup 1 4 7 9)
theorem t112368_ok : checkTreeNode 11 72 11 [1,2,10,5,0,7,4,9,8,6] [] [] t112368 = true := by
  decide +kernel
def t112367 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112367_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,4,9,8,6] [10] [] t112367 = true := by
  decide +kernel
def t112366 : CertTree := (.conflictDup 3 5 8 10)
theorem t112366_ok : checkTreeNode 11 72 11 [1,2,0,5,10,7,4,8,9,6] [] [] t112366 = true := by
  decide +kernel
def t112365 : CertTree := (.conflictDup 2 4 8 10)
theorem t112365_ok : checkTreeNode 11 72 11 [1,2,10,5,0,7,4,8,9,6] [] [] t112365 = true := by
  decide +kernel
def t112364 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112364_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,4,8,9,6] [10] [] t112364 = true := by
  decide +kernel
def t112363 : CertTree := (.conflictDup 4 6 8 10)
theorem t112363_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,4,8,10,6] [] [] t112363 = true := by
  decide +kernel
def t112362 : CertTree := (.conflictDup 1 3 6 8)
theorem t112362_ok : checkTreeNode 11 72 11 [1,2,10,5,9,7,4,8,0,6] [] [] t112362 = true := by
  decide +kernel
def t112361 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112361_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,4,8,0,6] [10] [] t112361 = true := by
  decide +kernel
def t112360 : CertTree := (.conflictDup 5 7 8 10)
theorem t112360_ok : checkTreeNode 11 72 11 [1,2,0,5,7,10,4,9,8,6] [] [] t112360 = true := by
  decide +kernel
def t112359 : CertTree := (.conflictDup 1 4 7 9)
theorem t112359_ok : checkTreeNode 11 72 11 [1,2,10,5,7,0,4,9,8,6] [] [] t112359 = true := by
  decide +kernel
def t112358 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112358_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,4,9,8,6] [10] [] t112358 = true := by
  decide +kernel
def t112357 : CertTree := (.conflictDup 6 8 8 10)
theorem t112357_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,4,10,8,6] [] [] t112357 = true := by
  decide +kernel
def t112356 : CertTree := (.conflictDup 0 3 5 7)
theorem t112356_ok : checkTreeNode 11 72 11 [1,2,10,5,7,9,4,0,8,6] [] [] t112356 = true := by
  decide +kernel
def t112355 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112355_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,4,0,8,6] [10] [] t112355 = true := by
  decide +kernel
def t112354 : CertTree := (.conflictDup 3 5 6 8)
theorem t112354_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,4,10,6,7] [] [] t112354 = true := by
  decide +kernel
def t112353 : CertTree := (.conflictDup 0 3 8 10)
theorem t112353_ok : checkTreeNode 11 72 11 [1,2,10,5,9,8,4,0,6,7] [] [] t112353 = true := by
  decide +kernel
def t112352 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112352_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,4,0,6,7] [10] [] t112352 = true := by
  decide +kernel
def t112351 : CertTree := (.conflictDup 5 7 8 10)
theorem t112351_ok : checkTreeNode 11 72 11 [1,2,0,5,7,10,4,9,6,8] [] [] t112351 = true := by
  decide +kernel
def t112350 : CertTree := (.conflictDup 2 4 7 9)
theorem t112350_ok : checkTreeNode 11 72 11 [1,2,10,5,7,0,4,9,6,8] [] [] t112350 = true := by
  decide +kernel
def t112349 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112349_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,4,9,6,8] [10] [] t112349 = true := by
  decide +kernel
def t112348 : CertTree := (.conflictDup 6 8 8 10)
theorem t112348_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,4,10,6,8] [] [] t112348 = true := by
  decide +kernel
def t112347 : CertTree := (.conflictDup 0 3 5 7)
theorem t112347_ok : checkTreeNode 11 72 11 [1,2,10,5,7,9,4,0,6,8] [] [] t112347 = true := by
  decide +kernel
def t112346 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112346_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,4,0,6,8] [10] [] t112346 = true := by
  decide +kernel
def t112345 : CertTree := (.branch false t151040 [(2,t151041),(4,t151042)])
theorem t112345_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,4,6,8,7] [] [] t112345 = true := by
  dsimp only [t112345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151040_ok,t151041_ok,t151042_ok]
  decide +kernel
def t112344 : CertTree := (.branch false t151037 [(2,t151038),(5,t151039)])
theorem t112344_ok : checkTreeNode 11 72 11 [1,2,0,5,8,0,4,6,9,7] [] [] t112344 = true := by
  dsimp only [t112344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151037_ok,t151038_ok,t151039_ok]
  decide +kernel
def t112343 : CertTree := (.branch false t151034 [(2,t151035),(5,t151036)])
theorem t112343_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,4,6,7,8] [] [] t112343 = true := by
  dsimp only [t112343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151034_ok,t151035_ok,t151036_ok]
  decide +kernel
def t112342 : CertTree := (.branch false t151031 [(2,t151032),(4,t151033)])
theorem t112342_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,4,9,8,7] [] [] t112342 = true := by
  dsimp only [t112342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151031_ok,t151032_ok,t151033_ok]
  decide +kernel
def t112341 : CertTree := (.branch false t151028 [(2,t151029),(7,t151030)])
theorem t112341_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,4,0,9,7] [] [] t112341 = true := by
  dsimp only [t112341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151028_ok,t151029_ok,t151030_ok]
  decide +kernel
def t112340 : CertTree := (.conflictDup 3 6 6 9)
theorem t112340_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,4,9,8,7] [] [] t112340 = true := by
  decide +kernel
def t112339 : CertTree := (.conflictDup 2 4 8 10)
theorem t112339_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,4,9,8,7] [] [] t112339 = true := by
  decide +kernel
def t112338 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112338_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,4,9,8,7] [10] [] t112338 = true := by
  decide +kernel
def t112337 : CertTree := (.conflictDup 4 6 8 10)
theorem t112337_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,4,8,9,7] [] [] t112337 = true := by
  decide +kernel
def t112336 : CertTree := (.conflictDup 0 5 7 10)
theorem t112336_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,4,8,9,7] [] [] t112336 = true := by
  decide +kernel
def t112335 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112335_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,4,8,9,7] [10] [] t112335 = true := by
  decide +kernel
def t112334 : CertTree := (.conflictDup 3 6 7 9)
theorem t112334_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,4,10,9,7] [] [] t112334 = true := by
  decide +kernel
def t112333 : CertTree := (.conflictDup 1 3 5 7)
theorem t112333_ok : checkTreeNode 11 72 11 [1,2,10,5,6,8,4,0,9,7] [] [] t112333 = true := by
  decide +kernel
def t112332 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112332_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,4,0,9,7] [10] [] t112332 = true := by
  decide +kernel
def t73090 : CertTree := (.conflictDup 5 7 8 10)
theorem t73090_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,4,8,7,6] [] [] t73090 = true := by
  decide +kernel
def t73089 : CertTree := (.branch false t112385 [(2,t112386),(5,t112387)])
theorem t73089_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,4,8,7,6] [] [] t73089 = true := by
  dsimp only [t73089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112385_ok,t112386_ok,t112387_ok]
  decide +kernel
def t73088 : CertTree := (.conflictDup 0 3 6 8)
theorem t73088_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,4,8,7,6] [] [] t73088 = true := by
  decide +kernel
def t73087 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73087_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,4,8,7,6] [9] [] t73087 = true := by
  decide +kernel
def t73086 : CertTree := (.conflictDup 6 8 8 10)
theorem t73086_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,4,9,7,6] [] [] t73086 = true := by
  decide +kernel
def t73085 : CertTree := (.branch false t112382 [(2,t112383),(7,t112384)])
theorem t73085_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,4,0,7,6] [] [] t73085 = true := by
  dsimp only [t73085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112382_ok,t112383_ok,t112384_ok]
  decide +kernel
def t73084 : CertTree := (.conflictDup 0 3 5 7)
theorem t73084_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,4,0,7,6] [] [] t73084 = true := by
  decide +kernel
def t73083 : CertTree := (.dual 9999 [(833,p 0x2a520e29061e394834618820c2),(278,p 0x2a520e29061e394824418820c2)] [])
theorem t73083_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,4,0,7,6] [9] [] t73083 = true := by
  decide +kernel
def t73082 : CertTree := (.branch false t112379 [(2,t112380),(4,t112381)])
theorem t73082_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,4,7,8,6] [] [] t73082 = true := by
  dsimp only [t73082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112379_ok,t112380_ok,t112381_ok]
  decide +kernel
def t73081 : CertTree := (.conflictDup 3 5 8 10)
theorem t73081_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,4,7,8,6] [] [] t73081 = true := by
  decide +kernel
def t73080 : CertTree := (.conflictDup 2 4 8 10)
theorem t73080_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,4,7,8,6] [] [] t73080 = true := by
  decide +kernel
def t73079 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73079_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,4,7,8,6] [9] [] t73079 = true := by
  decide +kernel
def t73078 : CertTree := (.branch false t112376 [(2,t112377),(4,t112378)])
theorem t73078_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,4,7,9,6] [] [] t73078 = true := by
  dsimp only [t73078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112376_ok,t112377_ok,t112378_ok]
  decide +kernel
def t73077 : CertTree := (.branch false t112373 [(2,t112374),(8,t112375)])
theorem t73077_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,4,7,0,6] [] [] t73077 = true := by
  dsimp only [t73077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112373_ok,t112374_ok,t112375_ok]
  decide +kernel
def t73076 : CertTree := (.conflictDup 1 3 6 8)
theorem t73076_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,4,7,0,6] [] [] t73076 = true := by
  decide +kernel
def t73075 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73075_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,4,7,0,6] [9] [] t73075 = true := by
  decide +kernel
def t73074 : CertTree := (.branch false t112370 [(2,t112371),(5,t112372)])
theorem t73074_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,4,7,9,6] [] [] t73074 = true := by
  dsimp only [t73074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112370_ok,t112371_ok,t112372_ok]
  decide +kernel
def t73073 : CertTree := (.conflictDup 3 5 5 7)
theorem t73073_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,4,7,0,6] [] [] t73073 = true := by
  decide +kernel
def t73072 : CertTree := (.conflictDup 1 3 6 8)
theorem t73072_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,4,7,0,6] [] [] t73072 = true := by
  decide +kernel
def t73071 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73071_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,4,7,0,6] [9] [] t73071 = true := by
  decide +kernel
def t73070 : CertTree := (.branch false t112367 [(2,t112368),(4,t112369)])
theorem t73070_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,4,9,8,6] [] [] t73070 = true := by
  dsimp only [t73070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112367_ok,t112368_ok,t112369_ok]
  decide +kernel
def t73069 : CertTree := (.conflictDup 3 5 8 10)
theorem t73069_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,4,0,8,6] [] [] t73069 = true := by
  decide +kernel
def t73068 : CertTree := (.conflictDup 2 4 8 10)
theorem t73068_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,4,0,8,6] [] [] t73068 = true := by
  decide +kernel
def t73067 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t73067_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,4,0,8,6] [9] [] t73067 = true := by
  decide +kernel
def t73066 : CertTree := (.branch false t112364 [(2,t112365),(4,t112366)])
theorem t73066_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,4,8,9,6] [] [] t73066 = true := by
  dsimp only [t73066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112364_ok,t112365_ok,t112366_ok]
  decide +kernel
def t73065 : CertTree := (.branch false t112361 [(2,t112362),(8,t112363)])
theorem t73065_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,4,8,0,6] [] [] t73065 = true := by
  dsimp only [t73065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112361_ok,t112362_ok,t112363_ok]
  decide +kernel
def t73064 : CertTree := (.conflictDup 0 3 6 8)
theorem t73064_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,4,8,0,6] [] [] t73064 = true := by
  decide +kernel
def t73063 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73063_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,4,8,0,6] [9] [] t73063 = true := by
  decide +kernel
def t73062 : CertTree := (.conflictDup 4 6 8 10)
theorem t73062_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,4,0,9,6] [] [] t73062 = true := by
  decide +kernel
def t73061 : CertTree := (.conflictDup 3 5 6 8)
theorem t73061_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,4,9,0,6] [] [] t73061 = true := by
  decide +kernel
def t73060 : CertTree := (.conflictDup 1 3 5 7)
theorem t73060_ok : checkTreeNode 11 72 10 [1,2,9,5,8,7,4,0,0,6] [] [] t73060 = true := by
  decide +kernel
def t73059 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73059_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,4,0,0,6] [9] [] t73059 = true := by
  decide +kernel
def t73058 : CertTree := (.branch false t112358 [(2,t112359),(5,t112360)])
theorem t73058_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,4,9,8,6] [] [] t73058 = true := by
  dsimp only [t73058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112358_ok,t112359_ok,t112360_ok]
  decide +kernel
def t73057 : CertTree := (.branch false t112355 [(2,t112356),(7,t112357)])
theorem t73057_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,4,0,8,6] [] [] t73057 = true := by
  dsimp only [t73057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112355_ok,t112356_ok,t112357_ok]
  decide +kernel
def t73056 : CertTree := (.conflictDup 2 4 8 10)
theorem t73056_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,4,0,8,6] [] [] t73056 = true := by
  decide +kernel
def t73055 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t73055_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,4,0,8,6] [9] [] t73055 = true := by
  decide +kernel
def t73054 : CertTree := (.conflictDup 5 7 8 10)
theorem t73054_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,4,8,6,7] [] [] t73054 = true := by
  decide +kernel
def t73053 : CertTree := (.conflictDup 3 5 7 9)
theorem t73053_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,4,8,6,7] [] [] t73053 = true := by
  decide +kernel
def t73052 : CertTree := (.conflictDup 2 4 7 9)
theorem t73052_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,4,8,6,7] [] [] t73052 = true := by
  decide +kernel
def t73051 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73051_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,4,8,6,7] [9] [] t73051 = true := by
  decide +kernel
def t73050 : CertTree := (.conflictDup 6 8 8 10)
theorem t73050_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,4,9,6,7] [] [] t73050 = true := by
  decide +kernel
def t73049 : CertTree := (.branch false t112352 [(2,t112353),(7,t112354)])
theorem t73049_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,4,0,6,7] [] [] t73049 = true := by
  dsimp only [t73049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112352_ok,t112353_ok,t112354_ok]
  decide +kernel
def t73048 : CertTree := (.conflictDup 0 3 5 7)
theorem t73048_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,4,0,6,7] [] [] t73048 = true := by
  decide +kernel
def t73047 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t73047_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,4,0,6,7] [9] [] t73047 = true := by
  decide +kernel
def t73046 : CertTree := (.conflictDup 5 7 7 9)
theorem t73046_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,4,7,6,8] [] [] t73046 = true := by
  decide +kernel
def t73045 : CertTree := (.conflictDup 3 5 8 10)
theorem t73045_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,4,7,6,8] [] [] t73045 = true := by
  decide +kernel
def t73044 : CertTree := (.conflictDup 2 4 8 10)
theorem t73044_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,4,7,6,8] [] [] t73044 = true := by
  decide +kernel
def t73043 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73043_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,4,7,6,8] [9] [] t73043 = true := by
  decide +kernel
def t73042 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t73042_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,4,9,6,8] [] [] t73042 = true := by
  decide +kernel
def t73041 : CertTree := (.conflictDup 3 5 8 10)
theorem t73041_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,4,0,6,8] [] [] t73041 = true := by
  decide +kernel
def t73040 : CertTree := (.conflictDup 2 4 8 10)
theorem t73040_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,4,0,6,8] [] [] t73040 = true := by
  decide +kernel
def t73039 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t73039_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,4,0,6,8] [9] [] t73039 = true := by
  decide +kernel
def t73038 : CertTree := (.branch false t112349 [(2,t112350),(5,t112351)])
theorem t73038_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,4,9,6,8] [] [] t73038 = true := by
  dsimp only [t73038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112349_ok,t112350_ok,t112351_ok]
  decide +kernel
def t73037 : CertTree := (.branch false t112346 [(2,t112347),(7,t112348)])
theorem t73037_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,4,0,6,8] [] [] t73037 = true := by
  dsimp only [t73037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112346_ok,t112347_ok,t112348_ok]
  decide +kernel
def t73036 : CertTree := (.conflictDup 2 4 8 10)
theorem t73036_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,4,0,6,8] [] [] t73036 = true := by
  decide +kernel
def t73035 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t73035_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,4,0,6,8] [9] [] t73035 = true := by
  decide +kernel
def t73034 : CertTree := (.advance 6 8 t112345)
theorem t73034_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,4,6,8,7] [] [] t73034 = true := by
  dsimp only [t73034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112345_ok]
  decide +kernel
def t73033 : CertTree := (.conflictDup 3 5 7 9)
theorem t73033_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,4,6,8,7] [] [] t73033 = true := by
  decide +kernel
def t73032 : CertTree := (.conflictDup 2 4 7 9)
theorem t73032_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,4,6,8,7] [] [] t73032 = true := by
  decide +kernel
def t73031 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73031_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,4,6,8,7] [9] [] t73031 = true := by
  decide +kernel
def t73030 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t73030_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,4,6,9,7] [] [] t73030 = true := by
  decide +kernel
def t73029 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t73029_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,4,6,0,7] [] [] t73029 = true := by
  decide +kernel
def t73028 : CertTree := (.conflictDup 0 3 5 7)
theorem t73028_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,4,6,0,7] [] [] t73028 = true := by
  decide +kernel
def t73027 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73027_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,4,6,0,7] [9] [] t73027 = true := by
  decide +kernel
def t73026 : CertTree := (.advance 6 8 t112344)
theorem t73026_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,4,6,9,7] [] [] t73026 = true := by
  dsimp only [t73026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112344_ok]
  decide +kernel
def t73025 : CertTree := (.conflictDup 3 5 5 7)
theorem t73025_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,4,6,0,7] [] [] t73025 = true := by
  decide +kernel
def t73024 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t73024_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,4,6,0,7] [] [] t73024 = true := by
  decide +kernel
def t73023 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73023_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,4,6,0,7] [9] [] t73023 = true := by
  decide +kernel
def t73022 : CertTree := (.conflictDup 5 7 7 9)
theorem t73022_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,4,6,7,8] [] [] t73022 = true := by
  decide +kernel
def t73021 : CertTree := (.advance 6 8 t112343)
theorem t73021_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,4,6,7,8] [] [] t73021 = true := by
  dsimp only [t73021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112343_ok]
  decide +kernel
def t73020 : CertTree := (.conflictDup 0 4 6 9)
theorem t73020_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,4,6,7,8] [] [] t73020 = true := by
  decide +kernel
def t73019 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73019_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,4,6,7,8] [9] [] t73019 = true := by
  decide +kernel
def t73018 : CertTree := (.advance 5 7 t112342)
theorem t73018_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,4,9,8,7] [] [] t73018 = true := by
  dsimp only [t73018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112342_ok]
  decide +kernel
def t73017 : CertTree := (.conflictDup 4 6 8 10)
theorem t73017_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,4,0,8,7] [] [] t73017 = true := by
  decide +kernel
def t73016 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t73016_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,4,0,8,7] [] [] t73016 = true := by
  decide +kernel
def t73015 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t73015_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,4,0,8,7] [9] [] t73015 = true := by
  decide +kernel
def t73014 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t73014_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,4,8,9,7] [] [] t73014 = true := by
  decide +kernel
def t73013 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t73013_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,4,8,0,7] [] [] t73013 = true := by
  decide +kernel
def t73012 : CertTree := (.conflictDup 0 3 6 8)
theorem t73012_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,4,8,0,7] [] [] t73012 = true := by
  decide +kernel
def t73011 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73011_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,4,8,0,7] [9] [] t73011 = true := by
  decide +kernel
def t73010 : CertTree := (.advance 5 7 t112341)
theorem t73010_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,4,0,9,7] [] [] t73010 = true := by
  dsimp only [t73010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112341_ok]
  decide +kernel
def t73009 : CertTree := (.conflictDup 3 5 6 8)
theorem t73009_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,4,9,0,7] [] [] t73009 = true := by
  decide +kernel
def t73008 : CertTree := (.conflictDup 2 4 4 6)
theorem t73008_ok : checkTreeNode 11 72 10 [1,2,9,5,8,6,4,0,0,7] [] [] t73008 = true := by
  decide +kernel
def t73007 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73007_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,4,0,0,7] [9] [] t73007 = true := by
  decide +kernel
def t73006 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t73006_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,4,9,7,8] [] [] t73006 = true := by
  decide +kernel
def t73005 : CertTree := (.conflictDup 4 6 8 10)
theorem t73005_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,4,0,7,8] [] [] t73005 = true := by
  decide +kernel
def t73004 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t73004_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,4,0,7,8] [] [] t73004 = true := by
  decide +kernel
def t73003 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t73003_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,4,0,7,8] [9] [] t73003 = true := by
  decide +kernel
def t73002 : CertTree := (.branch false t112338 [(2,t112339),(5,t112340)])
theorem t73002_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,4,9,8,7] [] [] t73002 = true := by
  dsimp only [t73002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112338_ok,t112339_ok,t112340_ok]
  decide +kernel
def t73001 : CertTree := (.conflictDup 4 6 8 10)
theorem t73001_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,4,0,8,7] [] [] t73001 = true := by
  decide +kernel
def t73000 : CertTree := (.conflictDup 1 3 3 5)
theorem t73000_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,4,0,8,7] [] [] t73000 = true := by
  decide +kernel
def t72999 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t72999_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,4,0,8,7] [9] [] t72999 = true := by
  decide +kernel
def t72998 : CertTree := (.branch false t112335 [(2,t112336),(5,t112337)])
theorem t72998_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,4,8,9,7] [] [] t72998 = true := by
  dsimp only [t72998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112335_ok,t112336_ok,t112337_ok]
  decide +kernel
def t72997 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t72997_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,4,8,0,7] [] [] t72997 = true := by
  decide +kernel
def t72996 : CertTree := (.conflictDup 0 3 6 8)
theorem t72996_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,4,8,0,7] [] [] t72996 = true := by
  decide +kernel
def t72995 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72995_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,4,8,0,7] [9] [] t72995 = true := by
  decide +kernel
def t72994 : CertTree := (.branch false t112332 [(2,t112333),(7,t112334)])
theorem t72994_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,4,0,9,7] [] [] t72994 = true := by
  dsimp only [t72994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112332_ok,t112333_ok,t112334_ok]
  decide +kernel
def t72993 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t72993_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,4,9,0,7] [] [] t72993 = true := by
  decide +kernel
def t72992 : CertTree := (.conflictDup 0 3 5 7)
theorem t72992_ok : checkTreeNode 11 72 10 [1,2,9,5,6,8,4,0,0,7] [] [] t72992 = true := by
  decide +kernel
def t72991 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72991_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,4,0,0,7] [9] [] t72991 = true := by
  decide +kernel
def t40702 : CertTree := (.branch false t73087 [(2,t73088),(4,t73089),(5,t73090)])
theorem t40702_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,8,7,6] [] [] t40702 = true := by
  dsimp only [t40702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73087_ok,t73088_ok,t73089_ok,t73090_ok]
  decide +kernel
def t40701 : CertTree := (.branch false t73083 [(2,t73084),(4,t73085),(7,t73086)])
theorem t40701_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,4,0,7,6] [] [] t40701 = true := by
  dsimp only [t40701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73083_ok,t73084_ok,t73085_ok,t73086_ok]
  decide +kernel
def t40700 : CertTree := (.conflictDup 3 5 8 10)
theorem t40700_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,4,0,7,6] [] [] t40700 = true := by
  decide +kernel
def t40699 : CertTree := (.conflictDup 2 4 8 10)
theorem t40699_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,4,0,7,6] [] [] t40699 = true := by
  decide +kernel
def t40698 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t40698_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,0,7,6] [8] [] t40698 = true := by
  decide +kernel
def t40697 : CertTree := (.branch false t73079 [(2,t73080),(4,t73081),(5,t73082)])
theorem t40697_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,7,8,6] [] [] t40697 = true := by
  dsimp only [t40697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73079_ok,t73080_ok,t73081_ok,t73082_ok]
  decide +kernel
def t40696 : CertTree := (.branch false t73075 [(2,t73076),(4,t73077),(8,t73078)])
theorem t40696_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,4,7,0,6] [] [] t40696 = true := by
  dsimp only [t40696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73075_ok,t73076_ok,t73077_ok,t73078_ok]
  decide +kernel
def t40695 : CertTree := (.branch false t73071 [(2,t73072),(5,t73073),(8,t73074)])
theorem t40695_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,4,7,0,6] [] [] t40695 = true := by
  dsimp only [t40695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73071_ok,t73072_ok,t73073_ok,t73074_ok]
  decide +kernel
def t40694 : CertTree := (.conflictDup 0 3 6 8)
theorem t40694_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,4,7,0,6] [] [] t40694 = true := by
  decide +kernel
def t40693 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t40693_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,7,0,6] [8] [] t40693 = true := by
  decide +kernel
def t40692 : CertTree := (.branch false t73067 [(2,t73068),(4,t73069),(7,t73070)])
theorem t40692_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,4,0,8,6] [] [] t40692 = true := by
  dsimp only [t40692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73067_ok,t73068_ok,t73069_ok,t73070_ok]
  decide +kernel
def t40691 : CertTree := (.branch false t73063 [(2,t73064),(4,t73065),(8,t73066)])
theorem t40691_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,4,8,0,6] [] [] t40691 = true := by
  dsimp only [t40691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73063_ok,t73064_ok,t73065_ok,t73066_ok]
  decide +kernel
def t40690 : CertTree := (.branch false t73059 [(2,t73060),(7,t73061),(8,t73062)])
theorem t40690_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,4,0,0,6] [] [] t40690 = true := by
  dsimp only [t40690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73059_ok,t73060_ok,t73061_ok,t73062_ok]
  decide +kernel
def t40689 : CertTree := (.conflictDup 0 3 5 7)
theorem t40689_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,4,0,0,6] [] [] t40689 = true := by
  decide +kernel
def t40688 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t40688_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,4,0,0,6] [8] [] t40688 = true := by
  decide +kernel
def t40687 : CertTree := (.branch false t73055 [(2,t73056),(5,t73057),(7,t73058)])
theorem t40687_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,4,0,8,6] [] [] t40687 = true := by
  dsimp only [t40687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73055_ok,t73056_ok,t73057_ok,t73058_ok]
  decide +kernel
def t40686 : CertTree := (.conflictDup 3 5 6 8)
theorem t40686_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,4,8,0,6] [] [] t40686 = true := by
  decide +kernel
def t40685 : CertTree := (.conflictDup 3 5 5 7)
theorem t40685_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,4,0,0,6] [] [] t40685 = true := by
  decide +kernel
def t40684 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t40684_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,4,0,0,6] [] [] t40684 = true := by
  decide +kernel
def t40683 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t40683_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,4,0,0,6] [8] [] t40683 = true := by
  decide +kernel
def t40682 : CertTree := (.branch false t73051 [(2,t73052),(4,t73053),(5,t73054)])
theorem t40682_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,8,6,7] [] [] t40682 = true := by
  dsimp only [t40682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73051_ok,t73052_ok,t73053_ok,t73054_ok]
  decide +kernel
def t40681 : CertTree := (.branch false t73047 [(2,t73048),(4,t73049),(7,t73050)])
theorem t40681_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,4,0,6,7] [] [] t40681 = true := by
  dsimp only [t40681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73047_ok,t73048_ok,t73049_ok,t73050_ok]
  decide +kernel
def t40680 : CertTree := (.conflictDup 3 5 8 10)
theorem t40680_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,4,0,6,7] [] [] t40680 = true := by
  decide +kernel
def t40679 : CertTree := (.conflictDup 2 4 8 10)
theorem t40679_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,4,0,6,7] [] [] t40679 = true := by
  decide +kernel
def t40678 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t40678_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,0,6,7] [8] [] t40678 = true := by
  decide +kernel
def t40677 : CertTree := (.branch false t73043 [(2,t73044),(4,t73045),(5,t73046)])
theorem t40677_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,7,6,8] [] [] t40677 = true := by
  dsimp only [t40677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73043_ok,t73044_ok,t73045_ok,t73046_ok]
  decide +kernel
def t40676 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40676_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,4,7,6,0] [] [] t40676 = true := by
  decide +kernel
def t40675 : CertTree := (.conflictDup 3 5 7 9)
theorem t40675_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,4,7,6,0] [] [] t40675 = true := by
  decide +kernel
def t40674 : CertTree := (.conflictDup 2 4 7 9)
theorem t40674_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,4,7,6,0] [] [] t40674 = true := by
  decide +kernel
def t40673 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t40673_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,7,6,0] [8] [] t40673 = true := by
  decide +kernel
def t40672 : CertTree := (.branch false t73039 [(2,t73040),(4,t73041),(7,t73042)])
theorem t40672_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,4,0,6,8] [] [] t40672 = true := by
  dsimp only [t40672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73039_ok,t73040_ok,t73041_ok,t73042_ok]
  decide +kernel
def t40671 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40671_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,4,8,6,0] [] [] t40671 = true := by
  decide +kernel
def t40670 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t40670_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,4,0,6,0] [] [] t40670 = true := by
  decide +kernel
def t40669 : CertTree := (.conflictDup 0 3 5 7)
theorem t40669_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,4,0,6,0] [] [] t40669 = true := by
  decide +kernel
def t40668 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40668_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,4,0,6,0] [8] [] t40668 = true := by
  decide +kernel
def t40667 : CertTree := (.branch false t73035 [(2,t73036),(5,t73037),(7,t73038)])
theorem t40667_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,4,0,6,8] [] [] t40667 = true := by
  dsimp only [t40667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73035_ok,t73036_ok,t73037_ok,t73038_ok]
  decide +kernel
def t40666 : CertTree := (.conflictDup 3 5 6 8)
theorem t40666_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,4,8,6,0] [] [] t40666 = true := by
  decide +kernel
def t40665 : CertTree := (.conflictDup 3 5 5 7)
theorem t40665_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,4,0,6,0] [] [] t40665 = true := by
  decide +kernel
def t40664 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40664_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,4,0,6,0] [] [] t40664 = true := by
  decide +kernel
def t40663 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40663_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,4,0,6,0] [8] [] t40663 = true := by
  decide +kernel
def t40662 : CertTree := (.branch false t73031 [(2,t73032),(4,t73033),(5,t73034)])
theorem t40662_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,6,8,7] [] [] t40662 = true := by
  dsimp only [t40662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73031_ok,t73032_ok,t73033_ok,t73034_ok]
  decide +kernel
def t40661 : CertTree := (.branch false t73027 [(2,t73028),(4,t73029),(8,t73030)])
theorem t40661_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,4,6,0,7] [] [] t40661 = true := by
  dsimp only [t40661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73027_ok,t73028_ok,t73029_ok,t73030_ok]
  decide +kernel
def t40660 : CertTree := (.branch false t73023 [(2,t73024),(5,t73025),(8,t73026)])
theorem t40660_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,4,6,0,7] [] [] t40660 = true := by
  dsimp only [t40660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73023_ok,t73024_ok,t73025_ok,t73026_ok]
  decide +kernel
def t40659 : CertTree := (.conflictDup 1 3 6 8)
theorem t40659_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,4,6,0,7] [] [] t40659 = true := by
  decide +kernel
def t40658 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t40658_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,6,0,7] [8] [] t40658 = true := by
  decide +kernel
def t40657 : CertTree := (.branch false t73019 [(2,t73020),(4,t73021),(5,t73022)])
theorem t40657_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,6,7,8] [] [] t40657 = true := by
  dsimp only [t40657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73019_ok,t73020_ok,t73021_ok,t73022_ok]
  decide +kernel
def t40656 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40656_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,4,6,7,0] [] [] t40656 = true := by
  decide +kernel
def t40655 : CertTree := (.conflictDup 3 5 7 9)
theorem t40655_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,4,6,7,0] [] [] t40655 = true := by
  decide +kernel
def t40654 : CertTree := (.conflictDup 2 4 7 9)
theorem t40654_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,4,6,7,0] [] [] t40654 = true := by
  decide +kernel
def t40653 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t40653_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,4,6,7,0] [8] [] t40653 = true := by
  decide +kernel
def t40652 : CertTree := (.branch false t73015 [(2,t73016),(4,t73017),(7,t73018)])
theorem t40652_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,4,0,8,7] [] [] t40652 = true := by
  dsimp only [t40652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73015_ok,t73016_ok,t73017_ok,t73018_ok]
  decide +kernel
def t40651 : CertTree := (.branch false t73011 [(2,t73012),(4,t73013),(8,t73014)])
theorem t40651_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,4,8,0,7] [] [] t40651 = true := by
  dsimp only [t40651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73011_ok,t73012_ok,t73013_ok,t73014_ok]
  decide +kernel
def t40650 : CertTree := (.branch false t73007 [(2,t73008),(7,t73009),(8,t73010)])
theorem t40650_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,4,0,0,7] [] [] t40650 = true := by
  dsimp only [t40650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73007_ok,t73008_ok,t73009_ok,t73010_ok]
  decide +kernel
def t40649 : CertTree := (.conflictDup 1 3 5 7)
theorem t40649_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,4,0,0,7] [] [] t40649 = true := by
  decide +kernel
def t40648 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t40648_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,4,0,0,7] [8] [] t40648 = true := by
  decide +kernel
def t40647 : CertTree := (.branch false t73003 [(2,t73004),(4,t73005),(7,t73006)])
theorem t40647_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,4,0,7,8] [] [] t40647 = true := by
  dsimp only [t40647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73003_ok,t73004_ok,t73005_ok,t73006_ok]
  decide +kernel
def t40646 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40646_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,4,8,7,0] [] [] t40646 = true := by
  decide +kernel
def t40645 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40645_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,4,0,7,0] [] [] t40645 = true := by
  decide +kernel
def t40644 : CertTree := (.conflictDup 1 3 5 7)
theorem t40644_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,4,0,7,0] [] [] t40644 = true := by
  decide +kernel
def t40643 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40643_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,4,0,7,0] [8] [] t40643 = true := by
  decide +kernel
def t40642 : CertTree := (.branch false t72999 [(2,t73000),(5,t73001),(7,t73002)])
theorem t40642_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,4,0,8,7] [] [] t40642 = true := by
  dsimp only [t40642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72999_ok,t73000_ok,t73001_ok,t73002_ok]
  decide +kernel
def t40641 : CertTree := (.branch false t72995 [(2,t72996),(5,t72997),(8,t72998)])
theorem t40641_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,4,8,0,7] [] [] t40641 = true := by
  dsimp only [t40641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72995_ok,t72996_ok,t72997_ok,t72998_ok]
  decide +kernel
def t40640 : CertTree := (.branch false t72991 [(2,t72992),(7,t72993),(8,t72994)])
theorem t40640_ok : checkTreeNode 11 72 9 [1,2,0,5,6,8,4,0,0,7] [] [] t40640 = true := by
  dsimp only [t40640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72991_ok,t72992_ok,t72993_ok,t72994_ok]
  decide +kernel
def t40639 : CertTree := (.conflictDup 0 3 3 5)
theorem t40639_ok : checkTreeNode 11 72 9 [1,2,8,5,6,0,4,0,0,7] [] [] t40639 = true := by
  decide +kernel
def t40638 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t40638_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,4,0,0,7] [8] [] t40638 = true := by
  decide +kernel
def t19541 : CertTree := (.branch false t40698 [(2,t40699),(4,t40700),(5,t40701),(7,t40702)])
theorem t19541_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,0,7,6] [] [] t19541 = true := by
  dsimp only [t19541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40698_ok,t40699_ok,t40700_ok,t40701_ok,t40702_ok]
  decide +kernel
def t19540 : CertTree := (.branch false t40693 [(2,t40694),(4,t40695),(5,t40696),(8,t40697)])
theorem t19540_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,7,0,6] [] [] t19540 = true := by
  dsimp only [t19540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40693_ok,t40694_ok,t40695_ok,t40696_ok,t40697_ok]
  decide +kernel
def t19539 : CertTree := (.branch false t40688 [(2,t40689),(4,t40690),(7,t40691),(8,t40692)])
theorem t19539_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,4,0,0,6] [] [] t19539 = true := by
  dsimp only [t19539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40688_ok,t40689_ok,t40690_ok,t40691_ok,t40692_ok]
  decide +kernel
def t19538 : CertTree := (.branch false t40683 [(2,t40684),(5,t40685),(7,t40686),(8,t40687)])
theorem t19538_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,4,0,0,6] [] [] t19538 = true := by
  dsimp only [t19538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40683_ok,t40684_ok,t40685_ok,t40686_ok,t40687_ok]
  decide +kernel
def t19537 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t19537_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,4,0,0,6] [] [] t19537 = true := by
  decide +kernel
def t19536 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t19536_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,0,0,6] [7] [] t19536 = true := by
  decide +kernel
def t19535 : CertTree := (.branch false t40678 [(2,t40679),(4,t40680),(5,t40681),(7,t40682)])
theorem t19535_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,0,6,7] [] [] t19535 = true := by
  dsimp only [t19535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40678_ok,t40679_ok,t40680_ok,t40681_ok,t40682_ok]
  decide +kernel
def t19534 : CertTree := (.branch false t40673 [(2,t40674),(4,t40675),(5,t40676),(9,t40677)])
theorem t19534_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,7,6,0] [] [] t19534 = true := by
  dsimp only [t19534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40673_ok,t40674_ok,t40675_ok,t40676_ok,t40677_ok]
  decide +kernel
def t19533 : CertTree := (.branch false t40668 [(2,t40669),(4,t40670),(7,t40671),(9,t40672)])
theorem t19533_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,4,0,6,0] [] [] t19533 = true := by
  dsimp only [t19533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40668_ok,t40669_ok,t40670_ok,t40671_ok,t40672_ok]
  decide +kernel
def t19532 : CertTree := (.branch false t40663 [(2,t40664),(5,t40665),(7,t40666),(9,t40667)])
theorem t19532_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,4,0,6,0] [] [] t19532 = true := by
  dsimp only [t19532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40663_ok,t40664_ok,t40665_ok,t40666_ok,t40667_ok]
  decide +kernel
def t19531 : CertTree := (.dual 10000 [(294,p 0xa94a49529071e78a520528c2944),(1471,p 0x2a529254841c79e2948),(588,p 0x2a529229081e314a),(294,p 0x2a529225081a294a),(882,p 0x1529491a294a)] [])
theorem t19531_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,4,0,6,0] [] [] t19531 = true := by
  decide +kernel
def t19530 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t19530_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,0,6,0] [7] [] t19530 = true := by
  decide +kernel
def t19529 : CertTree := (.branch false t40658 [(2,t40659),(4,t40660),(5,t40661),(8,t40662)])
theorem t19529_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,6,0,7] [] [] t19529 = true := by
  dsimp only [t19529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40658_ok,t40659_ok,t40660_ok,t40661_ok,t40662_ok]
  decide +kernel
def t19528 : CertTree := (.branch false t40653 [(2,t40654),(4,t40655),(5,t40656),(9,t40657)])
theorem t19528_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,6,7,0] [] [] t19528 = true := by
  dsimp only [t19528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40653_ok,t40654_ok,t40655_ok,t40656_ok,t40657_ok]
  decide +kernel
def t19527 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19527_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,4,6,0,0] [] [] t19527 = true := by
  decide +kernel
def t19526 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19526_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,4,6,0,0] [] [] t19526 = true := by
  decide +kernel
def t19525 : CertTree := (.conflictDup 0 3 6 8)
theorem t19525_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,4,6,0,0] [] [] t19525 = true := by
  decide +kernel
def t19524 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t19524_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,4,6,0,0] [7] [] t19524 = true := by
  decide +kernel
def t19523 : CertTree := (.branch false t40648 [(2,t40649),(4,t40650),(7,t40651),(8,t40652)])
theorem t19523_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,4,0,0,7] [] [] t19523 = true := by
  dsimp only [t19523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40648_ok,t40649_ok,t40650_ok,t40651_ok,t40652_ok]
  decide +kernel
def t19522 : CertTree := (.branch false t40643 [(2,t40644),(4,t40645),(7,t40646),(9,t40647)])
theorem t19522_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,4,0,7,0] [] [] t19522 = true := by
  dsimp only [t19522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40643_ok,t40644_ok,t40645_ok,t40646_ok,t40647_ok]
  decide +kernel
def t19521 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19521_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,4,7,0,0] [] [] t19521 = true := by
  decide +kernel
def t19520 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19520_ok : checkTreeNode 11 72 8 [1,2,0,5,7,6,4,0,0,0] [] [] t19520 = true := by
  decide +kernel
def t19519 : CertTree := (.conflictDup 0 3 5 7)
theorem t19519_ok : checkTreeNode 11 72 8 [1,2,7,5,0,6,4,0,0,0] [] [] t19519 = true := by
  decide +kernel
def t19518 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t19518_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,4,0,0,0] [7] [] t19518 = true := by
  decide +kernel
def t19517 : CertTree := (.branch false t40638 [(2,t40639),(5,t40640),(7,t40641),(8,t40642)])
theorem t19517_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,4,0,0,7] [] [] t19517 = true := by
  dsimp only [t19517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40638_ok,t40639_ok,t40640_ok,t40641_ok,t40642_ok]
  decide +kernel
def t19516 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t19516_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,4,0,7,0] [] [] t19516 = true := by
  decide +kernel
def t19515 : CertTree := (.conflictDup 3 5 6 8)
theorem t19515_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,4,7,0,0] [] [] t19515 = true := by
  decide +kernel
def t19514 : CertTree := (.conflictDup 3 5 5 7)
theorem t19514_ok : checkTreeNode 11 72 8 [1,2,0,5,6,7,4,0,0,0] [] [] t19514 = true := by
  decide +kernel
def t19513 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t19513_ok : checkTreeNode 11 72 8 [1,2,7,5,6,0,4,0,0,0] [] [] t19513 = true := by
  decide +kernel
def t19512 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398834518828c2),(2,p 0x2aaaa520e44731431882c418820c2),(2,p 0x55529081e318a1c318818c2),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t19512_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,4,0,0,0] [7] [] t19512 = true := by
  decide +kernel
def t7051 : CertTree := (.branch false t19536 [(2,t19537),(4,t19538),(5,t19539),(7,t19540),(8,t19541)])
theorem t7051_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,4,0,0,6] [] [] t7051 = true := by
  dsimp only [t7051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19536_ok,t19537_ok,t19538_ok,t19539_ok,t19540_ok,t19541_ok]
  decide +kernel
def t7050 : CertTree := (.branch false t19530 [(2,t19531),(4,t19532),(5,t19533),(7,t19534),(9,t19535)])
theorem t7050_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,4,0,6,0] [] [] t7050 = true := by
  dsimp only [t7050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19530_ok,t19531_ok,t19532_ok,t19533_ok,t19534_ok,t19535_ok]
  decide +kernel
def t7049 : CertTree := (.branch false t19524 [(2,t19525),(4,t19526),(5,t19527),(8,t19528),(9,t19529)])
theorem t7049_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,4,6,0,0] [] [] t7049 = true := by
  dsimp only [t7049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19524_ok,t19525_ok,t19526_ok,t19527_ok,t19528_ok,t19529_ok]
  decide +kernel
def t7048 : CertTree := (.branch false t19518 [(2,t19519),(4,t19520),(7,t19521),(8,t19522),(9,t19523)])
theorem t7048_ok : checkTreeNode 11 72 7 [1,2,0,5,0,6,4,0,0,0] [] [] t7048 = true := by
  dsimp only [t7048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19518_ok,t19519_ok,t19520_ok,t19521_ok,t19522_ok,t19523_ok]
  decide +kernel
def t7047 : CertTree := (.branch false t19512 [(2,t19513),(5,t19514),(7,t19515),(8,t19516),(9,t19517)])
theorem t7047_ok : checkTreeNode 11 72 7 [1,2,0,5,6,0,4,0,0,0] [] [] t7047 = true := by
  dsimp only [t7047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19512_ok,t19513_ok,t19514_ok,t19515_ok,t19516_ok,t19517_ok]
  decide +kernel
def t7046 : CertTree := (.dual 16 [(2,p 0x1555529072278a520528c2944),(1,p 0x1555121071e394a),(1,p 0x1529291e294a),(4,p 0x5294)] [])
theorem t7046_ok : checkTreeNode 11 72 7 [1,2,6,5,0,0,4,0,0,0] [] [] t7046 = true := by
  decide +kernel
def t7045 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t7045_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,4,0,0,0] [6] [] t7045 = true := by
  decide +kernel
def t2001 : CertTree := (.branch false t7045 [(2,t7046),(4,t7047),(5,t7048),(7,t7049),(8,t7050),(9,t7051)])
theorem t2001_ok : checkTreeNode 11 72 6 [1,2,0,5,0,0,4,0,0,0] [] [] t2001 = true := by
  dsimp only [t2001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7045_ok,t7046_ok,t7047_ok,t7048_ok,t7049_ok,t7050_ok,t7051_ok]
  decide +kernel
end Pure11L72
