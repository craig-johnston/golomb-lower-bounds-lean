import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210059 : CertTree := (.conflictDup 5 7 8 10)
theorem t210059_ok : checkTreeNode 11 72 14 [1,3,8,0,6,13,2,7,10,5] [] [] t210059 = true := by
  decide +kernel
def t210058 : CertTree := (.conflictDup 1 4 6 10)
theorem t210058_ok : checkTreeNode 11 72 14 [1,3,8,13,6,0,2,7,10,5] [] [] t210058 = true := by
  decide +kernel
def t210057 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t210057_ok : checkTreeNode 11 72 14 [1,3,8,0,6,0,2,7,10,5] [13] [] t210057 = true := by
  decide +kernel
def t210056 : CertTree := (.conflictDup 4 6 6 10)
theorem t210056_ok : checkTreeNode 11 72 14 [1,3,0,6,13,9,2,8,7,5] [] [] t210056 = true := by
  decide +kernel
def t210055 : CertTree := (.conflictDup 1 4 6 10)
theorem t210055_ok : checkTreeNode 11 72 14 [1,3,13,6,0,9,2,8,7,5] [] [] t210055 = true := by
  decide +kernel
def t210054 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210054_ok : checkTreeNode 11 72 14 [1,3,0,6,0,9,2,8,7,5] [13] [] t210054 = true := by
  decide +kernel
def t210053 : CertTree := (.conflictDup 4 6 7 10)
theorem t210053_ok : checkTreeNode 11 72 14 [1,3,0,6,13,8,2,9,7,5] [] [] t210053 = true := by
  decide +kernel
def t210052 : CertTree := (.conflictDup 1 3 7 9)
theorem t210052_ok : checkTreeNode 11 72 14 [1,3,13,6,0,8,2,9,7,5] [] [] t210052 = true := by
  decide +kernel
def t210051 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210051_ok : checkTreeNode 11 72 14 [1,3,0,6,0,8,2,9,7,5] [13] [] t210051 = true := by
  decide +kernel
def t188076 : CertTree := (.branch false t210057 [(3,t210058),(5,t210059)])
theorem t188076_ok : checkTreeNode 11 72 13 [1,3,8,0,6,0,2,7,10,5] [] [] t188076 = true := by
  dsimp only [t188076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210057_ok,t210058_ok,t210059_ok]
  decide +kernel
def t188075 : CertTree := (.conflictDup 4 7 8 10)
theorem t188075_ok : checkTreeNode 11 72 13 [1,3,0,7,6,9,2,8,12,5] [] [] t188075 = true := by
  decide +kernel
def t188074 : CertTree := (.conflictDup 2 4 5 8)
theorem t188074_ok : checkTreeNode 11 72 13 [1,3,12,7,6,9,2,8,0,5] [] [] t188074 = true := by
  decide +kernel
def t188073 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188073_ok : checkTreeNode 11 72 13 [1,3,0,7,6,9,2,8,0,5] [12] [] t188073 = true := by
  decide +kernel
def t188072 : CertTree := (.conflictDup 3 6 7 9)
theorem t188072_ok : checkTreeNode 11 72 13 [1,3,0,7,6,8,2,9,12,5] [] [] t188072 = true := by
  decide +kernel
def t188071 : CertTree := (.conflictDup 2 4 5 8)
theorem t188071_ok : checkTreeNode 11 72 13 [1,3,12,7,6,8,2,9,0,5] [] [] t188071 = true := by
  decide +kernel
def t188070 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188070_ok : checkTreeNode 11 72 13 [1,3,0,7,6,8,2,9,0,5] [12] [] t188070 = true := by
  decide +kernel
def t188069 : CertTree := (.conflictDup 1 5 7 10)
theorem t188069_ok : checkTreeNode 11 72 13 [1,3,7,9,6,0,2,12,8,5] [] [] t188069 = true := by
  decide +kernel
def t188068 : CertTree := (.conflictDup 0 4 4 7)
theorem t188068_ok : checkTreeNode 11 72 13 [1,3,7,9,6,12,2,0,8,5] [] [] t188068 = true := by
  decide +kernel
def t188067 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188067_ok : checkTreeNode 11 72 13 [1,3,7,9,6,0,2,0,8,5] [12] [] t188067 = true := by
  decide +kernel
def t188066 : CertTree := (.branch false t210054 [(2,t210055),(4,t210056)])
theorem t188066_ok : checkTreeNode 11 72 13 [1,3,0,6,0,9,2,8,7,5] [] [] t188066 = true := by
  dsimp only [t188066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210054_ok,t210055_ok,t210056_ok]
  decide +kernel
def t188065 : CertTree := (.branch false t210051 [(2,t210052),(4,t210053)])
theorem t188065_ok : checkTreeNode 11 72 13 [1,3,0,6,0,8,2,9,7,5] [] [] t188065 = true := by
  dsimp only [t188065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210051_ok,t210052_ok,t210053_ok]
  decide +kernel
def t188064 : CertTree := (.conflictDup 3 5 7 9)
theorem t188064_ok : checkTreeNode 11 72 13 [1,3,0,6,12,8,2,7,11,5] [] [] t188064 = true := by
  decide +kernel
def t188063 : CertTree := (.conflictDup 0 3 8 10)
theorem t188063_ok : checkTreeNode 11 72 13 [1,3,12,6,0,8,2,7,11,5] [] [] t188063 = true := by
  decide +kernel
def t188062 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188062_ok : checkTreeNode 11 72 13 [1,3,0,6,0,8,2,7,11,5] [12] [] t188062 = true := by
  decide +kernel
def t188061 : CertTree := (.conflictDup 4 6 7 9)
theorem t188061_ok : checkTreeNode 11 72 13 [1,3,0,6,12,7,2,8,11,5] [] [] t188061 = true := by
  decide +kernel
def t188060 : CertTree := (.conflictDup 0 3 8 10)
theorem t188060_ok : checkTreeNode 11 72 13 [1,3,12,6,0,7,2,8,11,5] [] [] t188060 = true := by
  decide +kernel
def t188059 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188059_ok : checkTreeNode 11 72 13 [1,3,0,6,0,7,2,8,11,5] [12] [] t188059 = true := by
  decide +kernel
def t188058 : CertTree := (.conflictDup 3 6 6 9)
theorem t188058_ok : checkTreeNode 11 72 13 [1,3,0,6,7,9,2,8,12,5] [] [] t188058 = true := by
  decide +kernel
def t188057 : CertTree := (.conflictDup 2 4 4 7)
theorem t188057_ok : checkTreeNode 11 72 13 [1,3,12,6,7,9,2,8,0,5] [] [] t188057 = true := by
  decide +kernel
def t188056 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188056_ok : checkTreeNode 11 72 13 [1,3,0,6,7,9,2,8,0,5] [12] [] t188056 = true := by
  decide +kernel
def t188055 : CertTree := (.conflictDup 4 7 8 10)
theorem t188055_ok : checkTreeNode 11 72 13 [1,3,0,6,7,8,2,9,12,5] [] [] t188055 = true := by
  decide +kernel
def t188054 : CertTree := (.conflictDup 1 3 4 6)
theorem t188054_ok : checkTreeNode 11 72 13 [1,3,12,6,7,8,2,9,0,5] [] [] t188054 = true := by
  decide +kernel
def t188053 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188053_ok : checkTreeNode 11 72 13 [1,3,0,6,7,8,2,9,0,5] [12] [] t188053 = true := by
  decide +kernel
def t157407 : CertTree := (.conflictDup 3 6 7 10)
theorem t157407_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,2,11,7,5] [] [] t157407 = true := by
  decide +kernel
def t157406 : CertTree := (.conflictDup 1 3 4 6)
theorem t157406_ok : checkTreeNode 11 72 12 [1,3,11,9,6,8,2,0,7,5] [] [] t157406 = true := by
  decide +kernel
def t157405 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157405_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,2,0,7,5] [11] [] t157405 = true := by
  decide +kernel
def t157404 : CertTree := (.conflictDup 5 7 8 10)
theorem t157404_ok : checkTreeNode 11 72 12 [1,3,0,10,6,11,2,7,8,5] [] [] t157404 = true := by
  decide +kernel
def t157403 : CertTree := (.conflictDup 0 3 7 9)
theorem t157403_ok : checkTreeNode 11 72 12 [1,3,11,10,6,0,2,7,8,5] [] [] t157403 = true := by
  decide +kernel
def t157402 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157402_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,2,7,8,5] [11] [] t157402 = true := by
  decide +kernel
def t157401 : CertTree := (.conflictDup 4 7 8 10)
theorem t157401_ok : checkTreeNode 11 72 12 [1,3,0,0,6,8,2,7,11,5] [] [] t157401 = true := by
  decide +kernel
def t157400 : CertTree := (.conflictDup 3 5 5 8)
theorem t157400_ok : checkTreeNode 11 72 12 [1,3,0,11,6,8,2,7,0,5] [] [] t157400 = true := by
  decide +kernel
def t157399 : CertTree := (.conflictDup 1 3 4 6)
theorem t157399_ok : checkTreeNode 11 72 12 [1,3,11,0,6,8,2,7,0,5] [] [] t157399 = true := by
  decide +kernel
def t157398 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t157398_ok : checkTreeNode 11 72 12 [1,3,0,0,6,8,2,7,0,5] [11] [] t157398 = true := by
  decide +kernel
def t157397 : CertTree := (.conflictDup 4 6 7 9)
theorem t157397_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,2,7,10,5] [] [] t157397 = true := by
  decide +kernel
def t157396 : CertTree := (.conflictDup 0 3 8 10)
theorem t157396_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,2,7,10,5] [] [] t157396 = true := by
  decide +kernel
def t157395 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157395_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,2,7,10,5] [11] [] t157395 = true := by
  decide +kernel
def t157394 : CertTree := (.conflictDup 4 6 8 10)
theorem t157394_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,2,7,11,5] [] [] t157394 = true := by
  decide +kernel
def t157393 : CertTree := (.conflictDup 2 4 5 8)
theorem t157393_ok : checkTreeNode 11 72 12 [1,3,11,8,6,10,2,7,0,5] [] [] t157393 = true := by
  decide +kernel
def t157392 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157392_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,2,7,0,5] [11] [] t157392 = true := by
  decide +kernel
def t157391 : CertTree := (.advance 0 3 t188076)
theorem t157391_ok : checkTreeNode 11 72 12 [1,3,8,0,6,0,2,7,10,5] [] [] t157391 = true := by
  dsimp only [t157391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188076_ok]
  decide +kernel
def t157390 : CertTree := (.dual 9999 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2)] [])
theorem t157390_ok : checkTreeNode 11 72 12 [1,3,0,0,6,7,2,8,11,5] [] [] t157390 = true := by
  decide +kernel
def t157389 : CertTree := (.conflictDup 3 5 5 8)
theorem t157389_ok : checkTreeNode 11 72 12 [1,3,0,11,6,7,2,8,0,5] [] [] t157389 = true := by
  decide +kernel
def t157388 : CertTree := (.conflictDup 0 3 4 7)
theorem t157388_ok : checkTreeNode 11 72 12 [1,3,11,0,6,7,2,8,0,5] [] [] t157388 = true := by
  decide +kernel
def t157387 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t157387_ok : checkTreeNode 11 72 12 [1,3,0,0,6,7,2,8,0,5] [11] [] t157387 = true := by
  decide +kernel
def t157386 : CertTree := (.conflictDup 3 6 7 9)
theorem t157386_ok : checkTreeNode 11 72 12 [1,3,0,8,6,7,2,10,11,5] [] [] t157386 = true := by
  decide +kernel
def t157385 : CertTree := (.conflictDup 2 4 5 8)
theorem t157385_ok : checkTreeNode 11 72 12 [1,3,11,8,6,7,2,10,0,5] [] [] t157385 = true := by
  decide +kernel
def t157384 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157384_ok : checkTreeNode 11 72 12 [1,3,0,8,6,7,2,10,0,5] [11] [] t157384 = true := by
  decide +kernel
def t157383 : CertTree := (.conflictDup 4 6 7 9)
theorem t157383_ok : checkTreeNode 11 72 12 [1,3,0,7,6,11,2,8,9,5] [] [] t157383 = true := by
  decide +kernel
def t157382 : CertTree := (.conflictDup 1 3 8 10)
theorem t157382_ok : checkTreeNode 11 72 12 [1,3,11,7,6,0,2,8,9,5] [] [] t157382 = true := by
  decide +kernel
def t157381 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157381_ok : checkTreeNode 11 72 12 [1,3,0,7,6,0,2,8,9,5] [11] [] t157381 = true := by
  decide +kernel
def t157380 : CertTree := (.branch false t188073 [(2,t188074),(8,t188075)])
theorem t157380_ok : checkTreeNode 11 72 12 [1,3,0,7,6,9,2,8,0,5] [] [] t157380 = true := by
  dsimp only [t157380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188073_ok,t188074_ok,t188075_ok]
  decide +kernel
def t157379 : CertTree := (.branch false t188070 [(2,t188071),(8,t188072)])
theorem t157379_ok : checkTreeNode 11 72 12 [1,3,0,7,6,8,2,9,0,5] [] [] t157379 = true := by
  dsimp only [t157379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188070_ok,t188071_ok,t188072_ok]
  decide +kernel
def t157378 : CertTree := (.branch false t188067 [(5,t188068),(7,t188069)])
theorem t157378_ok : checkTreeNode 11 72 12 [1,3,7,9,6,0,2,0,8,5] [] [] t157378 = true := by
  dsimp only [t157378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188067_ok,t188068_ok,t188069_ok]
  decide +kernel
def t157377 : CertTree := (.advance 8 10 t188066)
theorem t157377_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,2,8,7,5] [] [] t157377 = true := by
  dsimp only [t157377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188066_ok]
  decide +kernel
def t157376 : CertTree := (.advance 8 10 t188065)
theorem t157376_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,2,9,7,5] [] [] t157376 = true := by
  dsimp only [t157376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188065_ok]
  decide +kernel
def t157375 : CertTree := (.conflictDup 3 6 7 10)
theorem t157375_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,2,11,7,5] [] [] t157375 = true := by
  decide +kernel
def t157374 : CertTree := (.conflictDup 2 4 4 6)
theorem t157374_ok : checkTreeNode 11 72 12 [1,3,11,6,9,8,2,0,7,5] [] [] t157374 = true := by
  decide +kernel
def t157373 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t157373_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,2,0,7,5] [11] [] t157373 = true := by
  decide +kernel
def t157372 : CertTree := (.conflictDup 3 5 6 9)
theorem t157372_ok : checkTreeNode 11 72 12 [1,3,0,6,11,10,2,7,8,5] [] [] t157372 = true := by
  decide +kernel
def t157371 : CertTree := (.conflictDup 1 4 7 10)
theorem t157371_ok : checkTreeNode 11 72 12 [1,3,11,6,0,10,2,7,8,5] [] [] t157371 = true := by
  decide +kernel
def t157370 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157370_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,2,7,8,5] [11] [] t157370 = true := by
  decide +kernel
def t157369 : CertTree := (.conflictDup 5 7 8 10)
theorem t157369_ok : checkTreeNode 11 72 12 [1,3,0,6,10,11,2,7,8,5] [] [] t157369 = true := by
  decide +kernel
def t157368 : CertTree := (.conflictDup 1 4 7 10)
theorem t157368_ok : checkTreeNode 11 72 12 [1,3,11,6,10,0,2,7,8,5] [] [] t157368 = true := by
  decide +kernel
def t157367 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157367_ok : checkTreeNode 11 72 12 [1,3,0,6,10,0,2,7,8,5] [11] [] t157367 = true := by
  decide +kernel
def t157366 : CertTree := (.branch false t188062 [(2,t188063),(4,t188064)])
theorem t157366_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,2,7,11,5] [] [] t157366 = true := by
  dsimp only [t157366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188062_ok,t188063_ok,t188064_ok]
  decide +kernel
def t157365 : CertTree := (.conflictDup 3 5 5 8)
theorem t157365_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,2,7,0,5] [] [] t157365 = true := by
  decide +kernel
def t157364 : CertTree := (.conflictDup 2 4 5 8)
theorem t157364_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,2,7,0,5] [] [] t157364 = true := by
  decide +kernel
def t157363 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t157363_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,2,7,0,5] [11] [] t157363 = true := by
  decide +kernel
def t157362 : CertTree := (.conflictDup 4 6 6 9)
theorem t157362_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,2,7,10,5] [] [] t157362 = true := by
  decide +kernel
def t157361 : CertTree := (.conflictDup 0 3 8 10)
theorem t157361_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,2,7,10,5] [] [] t157361 = true := by
  decide +kernel
def t157360 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157360_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,2,7,10,5] [11] [] t157360 = true := by
  decide +kernel
def t157359 : CertTree := (.conflictDup 4 6 7 9)
theorem t157359_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,2,7,11,5] [] [] t157359 = true := by
  decide +kernel
def t157358 : CertTree := (.conflictDup 1 4 4 7)
theorem t157358_ok : checkTreeNode 11 72 12 [1,3,11,6,8,10,2,7,0,5] [] [] t157358 = true := by
  decide +kernel
def t157357 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157357_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,2,7,0,5] [11] [] t157357 = true := by
  decide +kernel
def t157356 : CertTree := (.conflictDup 4 6 7 9)
theorem t157356_ok : checkTreeNode 11 72 12 [1,3,0,6,11,7,2,10,8,5] [] [] t157356 = true := by
  decide +kernel
def t157355 : CertTree := (.conflictDup 1 4 6 9)
theorem t157355_ok : checkTreeNode 11 72 12 [1,3,11,6,0,7,2,10,8,5] [] [] t157355 = true := by
  decide +kernel
def t157354 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157354_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,2,10,8,5] [11] [] t157354 = true := by
  decide +kernel
def t157353 : CertTree := (.conflictDup 6 8 8 10)
theorem t157353_ok : checkTreeNode 11 72 12 [1,3,0,6,10,7,2,11,8,5] [] [] t157353 = true := by
  decide +kernel
def t157352 : CertTree := (.conflictDup 2 4 4 6)
theorem t157352_ok : checkTreeNode 11 72 12 [1,3,11,6,10,7,2,0,8,5] [] [] t157352 = true := by
  decide +kernel
def t157351 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t157351_ok : checkTreeNode 11 72 12 [1,3,0,6,10,7,2,0,8,5] [11] [] t157351 = true := by
  decide +kernel
def t157350 : CertTree := (.branch false t188059 [(2,t188060),(4,t188061)])
theorem t157350_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,2,8,11,5] [] [] t157350 = true := by
  dsimp only [t157350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188059_ok,t188060_ok,t188061_ok]
  decide +kernel
def t157349 : CertTree := (.conflictDup 3 5 5 8)
theorem t157349_ok : checkTreeNode 11 72 12 [1,3,0,6,11,7,2,8,0,5] [] [] t157349 = true := by
  decide +kernel
def t157348 : CertTree := (.conflictDup 2 4 5 8)
theorem t157348_ok : checkTreeNode 11 72 12 [1,3,11,6,0,7,2,8,0,5] [] [] t157348 = true := by
  decide +kernel
def t157347 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t157347_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,2,8,0,5] [11] [] t157347 = true := by
  decide +kernel
def t157346 : CertTree := (.conflictDup 3 6 7 9)
theorem t157346_ok : checkTreeNode 11 72 12 [1,3,0,6,8,7,2,10,11,5] [] [] t157346 = true := by
  decide +kernel
def t157345 : CertTree := (.conflictDup 2 4 4 7)
theorem t157345_ok : checkTreeNode 11 72 12 [1,3,11,6,8,7,2,10,0,5] [] [] t157345 = true := by
  decide +kernel
def t157344 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157344_ok : checkTreeNode 11 72 12 [1,3,0,6,8,7,2,10,0,5] [11] [] t157344 = true := by
  decide +kernel
def t157343 : CertTree := (.conflictDup 3 6 6 10)
theorem t157343_ok : checkTreeNode 11 72 12 [1,3,0,6,7,11,2,8,9,5] [] [] t157343 = true := by
  decide +kernel
def t157342 : CertTree := (.conflictDup 1 3 8 10)
theorem t157342_ok : checkTreeNode 11 72 12 [1,3,11,6,7,0,2,8,9,5] [] [] t157342 = true := by
  decide +kernel
def t157341 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157341_ok : checkTreeNode 11 72 12 [1,3,0,6,7,0,2,8,9,5] [11] [] t157341 = true := by
  decide +kernel
def t157340 : CertTree := (.branch false t188056 [(2,t188057),(8,t188058)])
theorem t157340_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,2,8,0,5] [] [] t157340 = true := by
  dsimp only [t157340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188056_ok,t188057_ok,t188058_ok]
  decide +kernel
def t157339 : CertTree := (.conflictDup 3 5 6 8)
theorem t157339_ok : checkTreeNode 11 72 12 [1,3,0,6,7,8,2,11,9,5] [] [] t157339 = true := by
  decide +kernel
def t157338 : CertTree := (.conflictDup 1 3 8 10)
theorem t157338_ok : checkTreeNode 11 72 12 [1,3,11,6,7,8,2,0,9,5] [] [] t157338 = true := by
  decide +kernel
def t157337 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157337_ok : checkTreeNode 11 72 12 [1,3,0,6,7,8,2,0,9,5] [11] [] t157337 = true := by
  decide +kernel
def t157336 : CertTree := (.branch false t188053 [(2,t188054),(8,t188055)])
theorem t157336_ok : checkTreeNode 11 72 12 [1,3,0,6,7,8,2,9,0,5] [] [] t157336 = true := by
  dsimp only [t157336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188053_ok,t188054_ok,t188055_ok]
  decide +kernel
def t120393 : CertTree := (.branch false t157405 [(2,t157406),(7,t157407)])
theorem t120393_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,2,0,7,5] [] [] t120393 = true := by
  dsimp only [t120393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157405_ok,t157406_ok,t157407_ok]
  decide +kernel
def t120392 : CertTree := (.conflictDup 5 7 8 10)
theorem t120392_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,2,9,7,5] [] [] t120392 = true := by
  decide +kernel
def t120391 : CertTree := (.conflictDup 1 4 7 10)
theorem t120391_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,2,9,7,5] [] [] t120391 = true := by
  decide +kernel
def t120390 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t120390_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,2,9,7,5] [10] [] t120390 = true := by
  decide +kernel
def t120389 : CertTree := (.conflictDup 6 8 8 10)
theorem t120389_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,2,10,7,5] [] [] t120389 = true := by
  decide +kernel
def t120388 : CertTree := (.conflictDup 0 3 3 5)
theorem t120388_ok : checkTreeNode 11 72 11 [1,3,10,8,6,9,2,0,7,5] [] [] t120388 = true := by
  decide +kernel
def t120387 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t120387_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,2,0,7,5] [10] [] t120387 = true := by
  decide +kernel
def t120386 : CertTree := (.dual 10000 [(1429,p 0xd24318818c2),(1428,p 0xb1c318818c2)] [])
theorem t120386_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,2,7,8,5] [] [] t120386 = true := by
  decide +kernel
def t120385 : CertTree := (.branch false t157402 [(2,t157403),(5,t157404)])
theorem t120385_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,2,7,8,5] [] [] t120385 = true := by
  dsimp only [t120385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157402_ok,t157403_ok,t157404_ok]
  decide +kernel
def t120384 : CertTree := (.conflictDup 1 3 8 10)
theorem t120384_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,2,7,8,5] [] [] t120384 = true := by
  decide +kernel
def t120383 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120383_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,2,7,8,5] [10] [] t120383 = true := by
  decide +kernel
def t120382 : CertTree := (.branch false t157398 [(2,t157399),(3,t157400),(8,t157401)])
theorem t120382_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,2,7,0,5] [] [] t120382 = true := by
  dsimp only [t120382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157398_ok,t157399_ok,t157400_ok,t157401_ok]
  decide +kernel
def t120381 : CertTree := (.branch false t157395 [(2,t157396),(5,t157397)])
theorem t120381_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,2,7,10,5] [] [] t120381 = true := by
  dsimp only [t120381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157395_ok,t157396_ok,t157397_ok]
  decide +kernel
def t120380 : CertTree := (.branch false t157392 [(2,t157393),(8,t157394)])
theorem t120380_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,2,7,0,5] [] [] t120380 = true := by
  dsimp only [t120380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157392_ok,t157393_ok,t157394_ok]
  decide +kernel
def t120379 : CertTree := (.conflictDup 0 3 3 5)
theorem t120379_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,2,7,0,5] [] [] t120379 = true := by
  decide +kernel
def t120378 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120378_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,2,7,0,5] [10] [] t120378 = true := by
  decide +kernel
def t120377 : CertTree := (.advance 1 3 t157391)
theorem t120377_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,2,7,10,5] [] [] t120377 = true := by
  dsimp only [t120377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157391_ok]
  decide +kernel
def t120376 : CertTree := (.conflictDup 0 3 5 7)
theorem t120376_ok : checkTreeNode 11 72 11 [1,3,8,0,6,10,2,7,0,5] [] [] t120376 = true := by
  decide +kernel
def t120375 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120375_ok : checkTreeNode 11 72 11 [1,3,8,10,6,0,2,7,0,5] [] [] t120375 = true := by
  decide +kernel
def t120374 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120374_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,2,7,0,5] [10] [] t120374 = true := by
  decide +kernel
def t120373 : CertTree := (.branch false t157387 [(2,t157388),(3,t157389),(8,t157390)])
theorem t120373_ok : checkTreeNode 11 72 11 [1,3,0,0,6,7,2,8,0,5] [] [] t120373 = true := by
  dsimp only [t120373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157387_ok,t157388_ok,t157389_ok,t157390_ok]
  decide +kernel
def t120372 : CertTree := (.conflictDup 4 7 8 10)
theorem t120372_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,2,0,10,5] [] [] t120372 = true := by
  decide +kernel
def t120371 : CertTree := (.branch false t157384 [(2,t157385),(8,t157386)])
theorem t120371_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,2,10,0,5] [] [] t120371 = true := by
  dsimp only [t120371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157384_ok,t157385_ok,t157386_ok]
  decide +kernel
def t120370 : CertTree := (.conflictDup 1 3 4 6)
theorem t120370_ok : checkTreeNode 11 72 11 [1,3,10,8,6,7,2,0,0,5] [] [] t120370 = true := by
  decide +kernel
def t120369 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120369_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,2,0,0,5] [10] [] t120369 = true := by
  decide +kernel
def t120368 : CertTree := (.branch false t157381 [(2,t157382),(5,t157383)])
theorem t120368_ok : checkTreeNode 11 72 11 [1,3,0,7,6,0,2,8,9,5] [] [] t120368 = true := by
  dsimp only [t120368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157381_ok,t157382_ok,t157383_ok]
  decide +kernel
def t120367 : CertTree := (.advance 5 7 t157380)
theorem t120367_ok : checkTreeNode 11 72 11 [1,3,0,7,6,9,2,8,0,5] [] [] t120367 = true := by
  dsimp only [t120367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157380_ok]
  decide +kernel
def t120366 : CertTree := (.advance 6 8 t157379)
theorem t120366_ok : checkTreeNode 11 72 11 [1,3,0,7,6,8,2,9,0,5] [] [] t120366 = true := by
  dsimp only [t120366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157379_ok]
  decide +kernel
def t120365 : CertTree := (.advance 0 3 t157378)
theorem t120365_ok : checkTreeNode 11 72 11 [1,3,7,9,6,0,2,0,8,5] [] [] t120365 = true := by
  dsimp only [t120365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157378_ok]
  decide +kernel
def t120364 : CertTree := (.advance 5 7 t157377)
theorem t120364_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,2,8,7,5] [] [] t120364 = true := by
  dsimp only [t120364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157377_ok]
  decide +kernel
def t120363 : CertTree := (.advance 6 8 t157376)
theorem t120363_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,2,9,7,5] [] [] t120363 = true := by
  dsimp only [t120363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157376_ok]
  decide +kernel
def t120362 : CertTree := (.branch false t157373 [(2,t157374),(7,t157375)])
theorem t120362_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,2,0,7,5] [] [] t120362 = true := by
  dsimp only [t120362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157373_ok,t157374_ok,t157375_ok]
  decide +kernel
def t120361 : CertTree := (.conflictDup 5 7 8 10)
theorem t120361_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,2,9,7,5] [] [] t120361 = true := by
  decide +kernel
def t120360 : CertTree := (.conflictDup 2 4 7 9)
theorem t120360_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,2,9,7,5] [] [] t120360 = true := by
  decide +kernel
def t120359 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t120359_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,2,9,7,5] [10] [] t120359 = true := by
  decide +kernel
def t120358 : CertTree := (.conflictDup 6 8 8 10)
theorem t120358_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,2,10,7,5] [] [] t120358 = true := by
  decide +kernel
def t120357 : CertTree := (.conflictDup 1 4 4 7)
theorem t120357_ok : checkTreeNode 11 72 11 [1,3,10,6,8,9,2,0,7,5] [] [] t120357 = true := by
  decide +kernel
def t120356 : CertTree := (.dual 10005 [(541,p 0x15290714830a4144a083c718838c2),(270,p 0xa948389418420a2c418820c2)] [])
theorem t120356_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,2,0,7,5] [10] [] t120356 = true := by
  decide +kernel
def t120355 : CertTree := (.branch false t157370 [(2,t157371),(4,t157372)])
theorem t120355_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,2,7,8,5] [] [] t120355 = true := by
  dsimp only [t120355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157370_ok,t157371_ok,t157372_ok]
  decide +kernel
def t120354 : CertTree := (.branch false t157367 [(2,t157368),(5,t157369)])
theorem t120354_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,2,7,8,5] [] [] t120354 = true := by
  dsimp only [t120354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157367_ok,t157368_ok,t157369_ok]
  decide +kernel
def t120353 : CertTree := (.conflictDup 1 3 8 10)
theorem t120353_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,2,7,8,5] [] [] t120353 = true := by
  decide +kernel
def t120352 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120352_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,2,7,8,5] [10] [] t120352 = true := by
  decide +kernel
def t120351 : CertTree := (.branch false t157363 [(2,t157364),(4,t157365),(8,t157366)])
theorem t120351_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,2,7,0,5] [] [] t120351 = true := by
  dsimp only [t120351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157363_ok,t157364_ok,t157365_ok,t157366_ok]
  decide +kernel
def t120350 : CertTree := (.branch false t157360 [(2,t157361),(5,t157362)])
theorem t120350_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,2,7,10,5] [] [] t120350 = true := by
  dsimp only [t120350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157360_ok,t157361_ok,t157362_ok]
  decide +kernel
def t120349 : CertTree := (.branch false t157357 [(2,t157358),(8,t157359)])
theorem t120349_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,2,7,0,5] [] [] t120349 = true := by
  dsimp only [t120349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157357_ok,t157358_ok,t157359_ok]
  decide +kernel
def t120348 : CertTree := (.conflictDup 0 3 3 5)
theorem t120348_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,2,7,0,5] [] [] t120348 = true := by
  decide +kernel
def t120347 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120347_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,2,7,0,5] [10] [] t120347 = true := by
  decide +kernel
def t120346 : CertTree := (.branch false t157354 [(2,t157355),(4,t157356)])
theorem t120346_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,2,10,8,5] [] [] t120346 = true := by
  dsimp only [t120346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157354_ok,t157355_ok,t157356_ok]
  decide +kernel
def t120345 : CertTree := (.branch false t157351 [(2,t157352),(7,t157353)])
theorem t120345_ok : checkTreeNode 11 72 11 [1,3,0,6,10,7,2,0,8,5] [] [] t120345 = true := by
  dsimp only [t120345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157351_ok,t157352_ok,t157353_ok]
  decide +kernel
def t120344 : CertTree := (.conflictDup 1 3 8 10)
theorem t120344_ok : checkTreeNode 11 72 11 [1,3,10,6,0,7,2,0,8,5] [] [] t120344 = true := by
  decide +kernel
def t120343 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t120343_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,2,0,8,5] [10] [] t120343 = true := by
  decide +kernel
def t120342 : CertTree := (.branch false t157347 [(2,t157348),(4,t157349),(8,t157350)])
theorem t120342_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,2,8,0,5] [] [] t120342 = true := by
  dsimp only [t120342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157347_ok,t157348_ok,t157349_ok,t157350_ok]
  decide +kernel
def t120341 : CertTree := (.conflictDup 4 6 8 10)
theorem t120341_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,2,0,10,5] [] [] t120341 = true := by
  decide +kernel
def t120340 : CertTree := (.branch false t157344 [(2,t157345),(8,t157346)])
theorem t120340_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,2,10,0,5] [] [] t120340 = true := by
  dsimp only [t120340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157344_ok,t157345_ok,t157346_ok]
  decide +kernel
def t120339 : CertTree := (.conflictDup 0 3 3 5)
theorem t120339_ok : checkTreeNode 11 72 11 [1,3,10,6,8,7,2,0,0,5] [] [] t120339 = true := by
  decide +kernel
def t120338 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120338_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,2,0,0,5] [10] [] t120338 = true := by
  decide +kernel
def t120337 : CertTree := (.branch false t157341 [(2,t157342),(5,t157343)])
theorem t120337_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,2,8,9,5] [] [] t120337 = true := by
  dsimp only [t120337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157341_ok,t157342_ok,t157343_ok]
  decide +kernel
def t120336 : CertTree := (.advance 5 7 t157340)
theorem t120336_ok : checkTreeNode 11 72 11 [1,3,0,6,7,9,2,8,0,5] [] [] t120336 = true := by
  dsimp only [t120336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157340_ok]
  decide +kernel
def t120335 : CertTree := (.branch false t157337 [(2,t157338),(7,t157339)])
theorem t120335_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,2,0,9,5] [] [] t120335 = true := by
  dsimp only [t120335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157337_ok,t157338_ok,t157339_ok]
  decide +kernel
def t120334 : CertTree := (.advance 6 8 t157336)
theorem t120334_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,2,9,0,5] [] [] t120334 = true := by
  dsimp only [t120334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157336_ok]
  decide +kernel
def t81867 : CertTree := (.conflictDup 4 6 7 9)
theorem t81867_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,2,8,7,5] [] [] t81867 = true := by
  decide +kernel
def t81866 : CertTree := (.conflictDup 3 5 7 9)
theorem t81866_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,2,8,7,5] [] [] t81866 = true := by
  decide +kernel
def t81865 : CertTree := (.conflictDup 1 3 8 10)
theorem t81865_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,2,8,7,5] [] [] t81865 = true := by
  decide +kernel
def t81864 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81864_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,2,8,7,5] [9] [] t81864 = true := by
  decide +kernel
def t81863 : CertTree := (.conflictDup 4 7 7 9)
theorem t81863_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,2,9,7,5] [] [] t81863 = true := by
  decide +kernel
def t81862 : CertTree := (.advance 5 7 t120393)
theorem t81862_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,2,0,7,5] [] [] t81862 = true := by
  dsimp only [t81862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120393_ok]
  decide +kernel
def t81861 : CertTree := (.conflictDup 1 3 8 10)
theorem t81861_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,2,0,7,5] [] [] t81861 = true := by
  decide +kernel
def t81860 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t81860_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,2,0,7,5] [9] [] t81860 = true := by
  decide +kernel
def t81859 : CertTree := (.branch false t120390 [(2,t120391),(5,t120392)])
theorem t81859_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,2,9,7,5] [] [] t81859 = true := by
  dsimp only [t81859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120390_ok,t120391_ok,t120392_ok]
  decide +kernel
def t81858 : CertTree := (.branch false t120387 [(2,t120388),(7,t120389)])
theorem t81858_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,2,0,7,5] [] [] t81858 = true := by
  dsimp only [t81858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120387_ok,t120388_ok,t120389_ok]
  decide +kernel
def t81857 : CertTree := (.conflictDup 1 3 8 10)
theorem t81857_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,2,0,7,5] [] [] t81857 = true := by
  decide +kernel
def t81856 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t81856_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,2,0,7,5] [9] [] t81856 = true := by
  decide +kernel
def t81855 : CertTree := (.branch false t120383 [(2,t120384),(3,t120385),(5,t120386)])
theorem t81855_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,2,7,8,5] [] [] t81855 = true := by
  dsimp only [t81855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120383_ok,t120384_ok,t120385_ok,t120386_ok]
  decide +kernel
def t81854 : CertTree := (.advance 5 7 t120382)
theorem t81854_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,2,7,0,5] [] [] t81854 = true := by
  dsimp only [t81854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120382_ok]
  decide +kernel
def t81853 : CertTree := (.branch false t120378 [(2,t120379),(5,t120380),(8,t120381)])
theorem t81853_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,2,7,0,5] [] [] t81853 = true := by
  dsimp only [t81853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120378_ok,t120379_ok,t120380_ok,t120381_ok]
  decide +kernel
def t81852 : CertTree := (.branch false t120374 [(3,t120375),(5,t120376),(8,t120377)])
theorem t81852_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,2,7,0,5] [] [] t81852 = true := by
  dsimp only [t81852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120374_ok,t120375_ok,t120376_ok,t120377_ok]
  decide +kernel
def t81851 : CertTree := (.advance 6 8 t120373)
theorem t81851_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,2,8,0,5] [] [] t81851 = true := by
  dsimp only [t81851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120373_ok]
  decide +kernel
def t81850 : CertTree := (.branch false t120369 [(2,t120370),(7,t120371),(8,t120372)])
theorem t81850_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,2,0,0,5] [] [] t81850 = true := by
  dsimp only [t81850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120369_ok,t120370_ok,t120371_ok,t120372_ok]
  decide +kernel
def t81849 : CertTree := (.advance 6 8 t120368)
theorem t81849_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,2,8,9,5] [] [] t81849 = true := by
  dsimp only [t81849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120368_ok]
  decide +kernel
def t81848 : CertTree := (.advance 6 8 t120367)
theorem t81848_ok : checkTreeNode 11 72 10 [1,3,0,7,6,9,2,8,0,5] [] [] t81848 = true := by
  dsimp only [t81848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120367_ok]
  decide +kernel
def t81847 : CertTree := (.conflictDup 0 3 3 5)
theorem t81847_ok : checkTreeNode 11 72 10 [1,3,9,7,6,0,2,8,0,5] [] [] t81847 = true := by
  decide +kernel
def t81846 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t81846_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,2,8,0,5] [9] [] t81846 = true := by
  decide +kernel
def t81845 : CertTree := (.conflictDup 4 6 8 10)
theorem t81845_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,2,0,9,5] [] [] t81845 = true := by
  decide +kernel
def t81844 : CertTree := (.advance 5 7 t120366)
theorem t81844_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,2,9,0,5] [] [] t81844 = true := by
  dsimp only [t81844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120366_ok]
  decide +kernel
def t81843 : CertTree := (.conflictDup 2 4 4 7)
theorem t81843_ok : checkTreeNode 11 72 10 [1,3,9,7,6,8,2,0,0,5] [] [] t81843 = true := by
  decide +kernel
def t81842 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t81842_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,2,0,0,5] [9] [] t81842 = true := by
  decide +kernel
def t81841 : CertTree := (.conflictDup 0 3 6 8)
theorem t81841_ok : checkTreeNode 11 72 10 [1,3,7,0,6,0,2,9,8,5] [] [] t81841 = true := by
  decide +kernel
def t81840 : CertTree := (.conflictDup 0 3 5 7)
theorem t81840_ok : checkTreeNode 11 72 10 [1,3,7,0,6,9,2,0,8,5] [] [] t81840 = true := by
  decide +kernel
def t81839 : CertTree := (.advance 1 3 t120365)
theorem t81839_ok : checkTreeNode 11 72 10 [1,3,7,9,6,0,2,0,8,5] [] [] t81839 = true := by
  dsimp only [t81839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120365_ok]
  decide +kernel
def t81838 : CertTree := (.dual 49 [(3,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(1,p 0x2a4a0e3c73142908)] [])
theorem t81838_ok : checkTreeNode 11 72 10 [1,3,7,0,6,0,2,0,8,5] [9] [] t81838 = true := by
  decide +kernel
def t81837 : CertTree := (.advance 6 8 t120364)
theorem t81837_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,2,8,7,5] [] [] t81837 = true := by
  dsimp only [t81837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120364_ok]
  decide +kernel
def t81836 : CertTree := (.conflictDup 3 5 7 9)
theorem t81836_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,2,8,7,5] [] [] t81836 = true := by
  decide +kernel
def t81835 : CertTree := (.conflictDup 1 3 8 10)
theorem t81835_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,2,8,7,5] [] [] t81835 = true := by
  decide +kernel
def t81834 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81834_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,2,8,7,5] [9] [] t81834 = true := by
  decide +kernel
def t81833 : CertTree := (.advance 5 7 t120363)
theorem t81833_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,2,9,7,5] [] [] t81833 = true := by
  dsimp only [t81833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120363_ok]
  decide +kernel
def t81832 : CertTree := (.advance 5 7 t120362)
theorem t81832_ok : checkTreeNode 11 72 10 [1,3,0,6,9,8,2,0,7,5] [] [] t81832 = true := by
  dsimp only [t81832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120362_ok]
  decide +kernel
def t81831 : CertTree := (.conflictDup 1 3 8 10)
theorem t81831_ok : checkTreeNode 11 72 10 [1,3,9,6,0,8,2,0,7,5] [] [] t81831 = true := by
  decide +kernel
def t81830 : CertTree := (.dual 10001 [(641,p 0x2a520e290622394834518828c2),(385,p 0x2a520e21061e31482c418820c2),(128,p 0x29081a31482c418820c2)] [])
theorem t81830_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,2,0,7,5] [9] [] t81830 = true := by
  decide +kernel
def t81829 : CertTree := (.branch false t120359 [(2,t120360),(5,t120361)])
theorem t81829_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,2,9,7,5] [] [] t81829 = true := by
  dsimp only [t81829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120359_ok,t120360_ok,t120361_ok]
  decide +kernel
def t81828 : CertTree := (.branch false t120356 [(2,t120357),(7,t120358)])
theorem t81828_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,2,0,7,5] [] [] t81828 = true := by
  dsimp only [t81828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120356_ok,t120357_ok,t120358_ok]
  decide +kernel
def t81827 : CertTree := (.conflictDup 1 3 8 10)
theorem t81827_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,2,0,7,5] [] [] t81827 = true := by
  decide +kernel
def t81826 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t81826_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,2,0,7,5] [9] [] t81826 = true := by
  decide +kernel
def t81825 : CertTree := (.branch false t120352 [(2,t120353),(4,t120354),(5,t120355)])
theorem t81825_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,2,7,8,5] [] [] t81825 = true := by
  dsimp only [t81825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120352_ok,t120353_ok,t120354_ok,t120355_ok]
  decide +kernel
def t81824 : CertTree := (.advance 5 7 t120351)
theorem t81824_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,2,7,0,5] [] [] t81824 = true := by
  dsimp only [t81824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120351_ok]
  decide +kernel
def t81823 : CertTree := (.branch false t120347 [(2,t120348),(5,t120349),(8,t120350)])
theorem t81823_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,2,7,0,5] [] [] t81823 = true := by
  dsimp only [t81823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120347_ok,t120348_ok,t120349_ok,t120350_ok]
  decide +kernel
def t81822 : CertTree := (.branch false t120343 [(2,t120344),(4,t120345),(7,t120346)])
theorem t81822_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,2,0,8,5] [] [] t81822 = true := by
  dsimp only [t81822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120343_ok,t120344_ok,t120345_ok,t120346_ok]
  decide +kernel
def t81821 : CertTree := (.advance 6 8 t120342)
theorem t81821_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,2,8,0,5] [] [] t81821 = true := by
  dsimp only [t81821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120342_ok]
  decide +kernel
def t81820 : CertTree := (.branch false t120338 [(2,t120339),(7,t120340),(8,t120341)])
theorem t81820_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,2,0,0,5] [] [] t81820 = true := by
  dsimp only [t81820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120338_ok,t120339_ok,t120340_ok,t120341_ok]
  decide +kernel
def t81819 : CertTree := (.advance 6 8 t120337)
theorem t81819_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,2,8,9,5] [] [] t81819 = true := by
  dsimp only [t81819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120337_ok]
  decide +kernel
def t81818 : CertTree := (.advance 6 8 t120336)
theorem t81818_ok : checkTreeNode 11 72 10 [1,3,0,6,7,9,2,8,0,5] [] [] t81818 = true := by
  dsimp only [t81818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120336_ok]
  decide +kernel
def t81817 : CertTree := (.conflictDup 0 3 3 5)
theorem t81817_ok : checkTreeNode 11 72 10 [1,3,9,6,7,0,2,8,0,5] [] [] t81817 = true := by
  decide +kernel
def t81816 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t81816_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,2,8,0,5] [9] [] t81816 = true := by
  decide +kernel
def t81815 : CertTree := (.advance 5 7 t120335)
theorem t81815_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,2,0,9,5] [] [] t81815 = true := by
  dsimp only [t81815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120335_ok]
  decide +kernel
def t81814 : CertTree := (.advance 5 7 t120334)
theorem t81814_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,2,9,0,5] [] [] t81814 = true := by
  dsimp only [t81814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120334_ok]
  decide +kernel
def t81813 : CertTree := (.conflictDup 2 4 4 6)
theorem t81813_ok : checkTreeNode 11 72 10 [1,3,9,6,7,8,2,0,0,5] [] [] t81813 = true := by
  decide +kernel
def t81812 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t81812_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,2,0,0,5] [9] [] t81812 = true := by
  decide +kernel
def t47981 : CertTree := (.branch false t81864 [(2,t81865),(3,t81866),(5,t81867)])
theorem t47981_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,2,8,7,5] [] [] t47981 = true := by
  dsimp only [t47981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81864_ok,t81865_ok,t81866_ok,t81867_ok]
  decide +kernel
def t47980 : CertTree := (.branch false t81860 [(2,t81861),(3,t81862),(7,t81863)])
theorem t47980_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,2,0,7,5] [] [] t47980 = true := by
  dsimp only [t47980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81860_ok,t81861_ok,t81862_ok,t81863_ok]
  decide +kernel
def t47979 : CertTree := (.branch false t81856 [(2,t81857),(5,t81858),(7,t81859)])
theorem t47979_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,2,0,7,5] [] [] t47979 = true := by
  dsimp only [t47979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81856_ok,t81857_ok,t81858_ok,t81859_ok]
  decide +kernel
def t47978 : CertTree := (.conflictDup 0 3 8 10)
theorem t47978_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,2,0,7,5] [] [] t47978 = true := by
  decide +kernel
def t47977 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x4c841c78e628b1c318818c2)] [])
theorem t47977_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,2,0,7,5] [8] [] t47977 = true := by
  decide +kernel
def t47976 : CertTree := (.advance 6 8 t81855)
theorem t47976_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,2,7,8,5] [] [] t47976 = true := by
  dsimp only [t47976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81855_ok]
  decide +kernel
def t47975 : CertTree := (.advance 6 8 t81854)
theorem t47975_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,2,7,0,5] [] [] t47975 = true := by
  dsimp only [t47975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81854_ok]
  decide +kernel
def t47974 : CertTree := (.advance 6 8 t81853)
theorem t47974_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,2,7,0,5] [] [] t47974 = true := by
  dsimp only [t47974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81853_ok]
  decide +kernel
def t47973 : CertTree := (.advance 6 8 t81852)
theorem t47973_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,2,7,0,5] [] [] t47973 = true := by
  dsimp only [t47973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81852_ok]
  decide +kernel
def t47972 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t47972_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,2,7,0,5] [8] [] t47972 = true := by
  decide +kernel
def t47971 : CertTree := (.conflictDup 4 6 8 10)
theorem t47971_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,2,0,8,5] [] [] t47971 = true := by
  decide +kernel
def t47970 : CertTree := (.advance 5 7 t81851)
theorem t47970_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,2,8,0,5] [] [] t47970 = true := by
  dsimp only [t47970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81851_ok]
  decide +kernel
def t47969 : CertTree := (.advance 5 7 t81850)
theorem t47969_ok : checkTreeNode 11 72 9 [1,3,0,8,6,7,2,0,0,5] [] [] t47969 = true := by
  dsimp only [t47969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81850_ok]
  decide +kernel
def t47968 : CertTree := (.dual 10005 [(385,p 0x555290710830841478e41862083102),(769,p 0x1544841c2908),(2308,p 0x1544841c2108),(769,p 0x5484202108)] [])
theorem t47968_ok : checkTreeNode 11 72 9 [1,3,8,0,6,7,2,0,0,5] [] [] t47968 = true := by
  decide +kernel
def t47967 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t47967_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,2,0,0,5] [8] [] t47967 = true := by
  decide +kernel
def t47966 : CertTree := (.conflictDup 3 5 8 10)
theorem t47966_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,2,0,8,5] [] [] t47966 = true := by
  decide +kernel
def t47965 : CertTree := (.branch false t81846 [(2,t81847),(5,t81848),(8,t81849)])
theorem t47965_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,2,8,0,5] [] [] t47965 = true := by
  dsimp only [t47965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81846_ok,t81847_ok,t81848_ok,t81849_ok]
  decide +kernel
def t47964 : CertTree := (.branch false t81842 [(2,t81843),(7,t81844),(8,t81845)])
theorem t47964_ok : checkTreeNode 11 72 9 [1,3,0,7,6,8,2,0,0,5] [] [] t47964 = true := by
  dsimp only [t47964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81842_ok,t81843_ok,t81844_ok,t81845_ok]
  decide +kernel
def t47963 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t47963_ok : checkTreeNode 11 72 9 [1,3,8,7,6,0,2,0,0,5] [] [] t47963 = true := by
  decide +kernel
def t47962 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t47962_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,2,0,0,5] [8] [] t47962 = true := by
  decide +kernel
def t47961 : CertTree := (.branch false t81838 [(3,t81839),(5,t81840),(7,t81841)])
theorem t47961_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,2,0,8,5] [] [] t47961 = true := by
  dsimp only [t47961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81838_ok,t81839_ok,t81840_ok,t81841_ok]
  decide +kernel
def t47960 : CertTree := (.conflictDup 1 3 6 8)
theorem t47960_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,2,8,0,5] [] [] t47960 = true := by
  decide +kernel
def t47959 : CertTree := (.conflictDup 1 3 5 7)
theorem t47959_ok : checkTreeNode 11 72 9 [1,3,7,0,6,8,2,0,0,5] [] [] t47959 = true := by
  decide +kernel
def t47958 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t47958_ok : checkTreeNode 11 72 9 [1,3,7,8,6,0,2,0,0,5] [] [] t47958 = true := by
  decide +kernel
def t47957 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t47957_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,2,0,0,5] [8] [] t47957 = true := by
  decide +kernel
def t47956 : CertTree := (.branch false t81834 [(2,t81835),(4,t81836),(5,t81837)])
theorem t47956_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,2,8,7,5] [] [] t47956 = true := by
  dsimp only [t47956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81834_ok,t81835_ok,t81836_ok,t81837_ok]
  decide +kernel
def t47955 : CertTree := (.branch false t81830 [(2,t81831),(4,t81832),(7,t81833)])
theorem t47955_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,2,0,7,5] [] [] t47955 = true := by
  dsimp only [t47955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81830_ok,t81831_ok,t81832_ok,t81833_ok]
  decide +kernel
def t47954 : CertTree := (.branch false t81826 [(2,t81827),(5,t81828),(7,t81829)])
theorem t47954_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,2,0,7,5] [] [] t47954 = true := by
  dsimp only [t47954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81826_ok,t81827_ok,t81828_ok,t81829_ok]
  decide +kernel
def t47953 : CertTree := (.conflictDup 0 3 8 10)
theorem t47953_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,2,0,7,5] [] [] t47953 = true := by
  decide +kernel
def t47952 : CertTree := (.dual 8 [(1,p 0x54a41c89e31482c418820c2),(1,p 0x10840d2c529018c6)] [])
theorem t47952_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,2,0,7,5] [8] [] t47952 = true := by
  decide +kernel
def t47951 : CertTree := (.advance 6 8 t81825)
theorem t47951_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,2,7,8,5] [] [] t47951 = true := by
  dsimp only [t47951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81825_ok]
  decide +kernel
def t47950 : CertTree := (.advance 6 8 t81824)
theorem t47950_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,2,7,0,5] [] [] t47950 = true := by
  dsimp only [t47950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81824_ok]
  decide +kernel
def t47949 : CertTree := (.advance 6 8 t81823)
theorem t47949_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,2,7,0,5] [] [] t47949 = true := by
  dsimp only [t47949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81823_ok]
  decide +kernel
def t47948 : CertTree := (.dual 9999 [(833,p 0x54a4a0524e44f18a40a51852882942),(1111,p 0xa92940949c8962948),(556,p 0x94a48962948)] [])
theorem t47948_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,2,7,0,5] [] [] t47948 = true := by
  decide +kernel
def t47947 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t47947_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,2,7,0,5] [8] [] t47947 = true := by
  decide +kernel
def t47946 : CertTree := (.advance 5 7 t81822)
theorem t47946_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,2,0,8,5] [] [] t47946 = true := by
  dsimp only [t47946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81822_ok]
  decide +kernel
def t47945 : CertTree := (.advance 5 7 t81821)
theorem t47945_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,2,8,0,5] [] [] t47945 = true := by
  dsimp only [t47945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81821_ok]
  decide +kernel
def t47944 : CertTree := (.advance 5 7 t81820)
theorem t47944_ok : checkTreeNode 11 72 9 [1,3,0,6,8,7,2,0,0,5] [] [] t47944 = true := by
  dsimp only [t47944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81820_ok]
  decide +kernel
def t47943 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t47943_ok : checkTreeNode 11 72 9 [1,3,8,6,0,7,2,0,0,5] [] [] t47943 = true := by
  decide +kernel
def t47942 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t47942_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,2,0,0,5] [8] [] t47942 = true := by
  decide +kernel
def t47941 : CertTree := (.conflictDup 3 5 8 10)
theorem t47941_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,2,0,8,5] [] [] t47941 = true := by
  decide +kernel
def t47940 : CertTree := (.branch false t81816 [(2,t81817),(5,t81818),(8,t81819)])
theorem t47940_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,2,8,0,5] [] [] t47940 = true := by
  dsimp only [t47940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81816_ok,t81817_ok,t81818_ok,t81819_ok]
  decide +kernel
def t47939 : CertTree := (.branch false t81812 [(2,t81813),(7,t81814),(8,t81815)])
theorem t47939_ok : checkTreeNode 11 72 9 [1,3,0,6,7,8,2,0,0,5] [] [] t47939 = true := by
  dsimp only [t47939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81812_ok,t81813_ok,t81814_ok,t81815_ok]
  decide +kernel
def t47938 : CertTree := (.dual 10001 [(333,p 0xaaa520e4473143988),(1000,p 0xaaa520e4473143188),(334,p 0xaa2420e3c73143188)] [])
theorem t47938_ok : checkTreeNode 11 72 9 [1,3,8,6,7,0,2,0,0,5] [] [] t47938 = true := by
  decide +kernel
def t47937 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t47937_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,2,0,0,5] [8] [] t47937 = true := by
  decide +kernel
def t24119 : CertTree := (.branch false t47977 [(2,t47978),(3,t47979),(5,t47980),(7,t47981)])
theorem t24119_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,2,0,7,5] [] [] t24119 = true := by
  dsimp only [t24119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47977_ok,t47978_ok,t47979_ok,t47980_ok,t47981_ok]
  decide +kernel
def t24118 : CertTree := (.branch false t47972 [(2,t47973),(3,t47974),(5,t47975),(8,t47976)])
theorem t24118_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,2,7,0,5] [] [] t24118 = true := by
  dsimp only [t24118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47972_ok,t47973_ok,t47974_ok,t47975_ok,t47976_ok]
  decide +kernel
def t24117 : CertTree := (.branch false t47967 [(2,t47968),(3,t47969),(7,t47970),(8,t47971)])
theorem t24117_ok : checkTreeNode 11 72 8 [1,3,0,0,6,7,2,0,0,5] [] [] t24117 = true := by
  dsimp only [t24117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47967_ok,t47968_ok,t47969_ok,t47970_ok,t47971_ok]
  decide +kernel
def t24116 : CertTree := (.branch false t47962 [(2,t47963),(5,t47964),(7,t47965),(8,t47966)])
theorem t24116_ok : checkTreeNode 11 72 8 [1,3,0,7,6,0,2,0,0,5] [] [] t24116 = true := by
  dsimp only [t24116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47962_ok,t47963_ok,t47964_ok,t47965_ok,t47966_ok]
  decide +kernel
def t24115 : CertTree := (.branch false t47957 [(3,t47958),(5,t47959),(7,t47960),(8,t47961)])
theorem t24115_ok : checkTreeNode 11 72 8 [1,3,7,0,6,0,2,0,0,5] [] [] t24115 = true := by
  dsimp only [t24115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47957_ok,t47958_ok,t47959_ok,t47960_ok,t47961_ok]
  decide +kernel
def t24114 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t24114_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,2,0,0,5] [7] [] t24114 = true := by
  decide +kernel
def t24113 : CertTree := (.branch false t47952 [(2,t47953),(4,t47954),(5,t47955),(7,t47956)])
theorem t24113_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,2,0,7,5] [] [] t24113 = true := by
  dsimp only [t24113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47952_ok,t47953_ok,t47954_ok,t47955_ok,t47956_ok]
  decide +kernel
def t24112 : CertTree := (.branch false t47947 [(2,t47948),(4,t47949),(5,t47950),(8,t47951)])
theorem t24112_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,2,7,0,5] [] [] t24112 = true := by
  dsimp only [t24112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47947_ok,t47948_ok,t47949_ok,t47950_ok,t47951_ok]
  decide +kernel
def t24111 : CertTree := (.branch false t47942 [(2,t47943),(4,t47944),(7,t47945),(8,t47946)])
theorem t24111_ok : checkTreeNode 11 72 8 [1,3,0,6,0,7,2,0,0,5] [] [] t24111 = true := by
  dsimp only [t24111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47942_ok,t47943_ok,t47944_ok,t47945_ok,t47946_ok]
  decide +kernel
def t24110 : CertTree := (.branch false t47937 [(2,t47938),(5,t47939),(7,t47940),(8,t47941)])
theorem t24110_ok : checkTreeNode 11 72 8 [1,3,0,6,7,0,2,0,0,5] [] [] t24110 = true := by
  dsimp only [t24110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47937_ok,t47938_ok,t47939_ok,t47940_ok,t47941_ok]
  decide +kernel
def t24109 : CertTree := (.dual 10000 [(323,p 0x2aa9283913452902946),(322,p 0x2aa92838f3452902946),(323,p 0x154c941c79a2948),(1613,p 0x1544841c79a2948),(645,p 0x1544841c7962948),(322,p 0x55121071e294a)] [])
theorem t24109_ok : checkTreeNode 11 72 8 [1,3,7,6,0,0,2,0,0,5] [] [] t24109 = true := by
  decide +kernel
def t24108 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t24108_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,2,0,0,5] [7] [] t24108 = true := by
  decide +kernel
def t9513 : CertTree := (.branch false t24114 [(2,t24115),(3,t24116),(5,t24117),(7,t24118),(8,t24119)])
theorem t9513_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,2,0,0,5] [] [] t9513 = true := by
  dsimp only [t9513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24114_ok,t24115_ok,t24116_ok,t24117_ok,t24118_ok,t24119_ok]
  decide +kernel
def t9512 : CertTree := (.branch false t24108 [(2,t24109),(4,t24110),(5,t24111),(7,t24112),(8,t24113)])
theorem t9512_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,2,0,0,5] [] [] t9512 = true := by
  dsimp only [t9512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24108_ok,t24109_ok,t24110_ok,t24111_ok,t24112_ok,t24113_ok]
  decide +kernel
end Pure11L72
