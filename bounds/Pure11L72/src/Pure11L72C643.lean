import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220478 : CertTree := (.conflictDup 2 5 5 9)
theorem t220478_ok : checkTreeNode 11 72 15 [1,2,14,9,8,13,7,5,6,4] [] [] t220478 = true := by
  decide +kernel
def t220477 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t220477_ok : checkTreeNode 11 72 15 [1,2,0,9,8,13,7,5,6,4] [14] [] t220477 = true := by
  decide +kernel
def t220476 : CertTree := (.conflictDup 1 4 6 10)
theorem t220476_ok : checkTreeNode 11 72 15 [1,2,14,7,9,12,8,5,6,4] [] [] t220476 = true := by
  decide +kernel
def t220475 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t220475_ok : checkTreeNode 11 72 15 [1,2,0,7,9,12,8,5,6,4] [14] [] t220475 = true := by
  decide +kernel
def t208026 : CertTree := (.branch false t220477 [(2,t220478)])
theorem t208026_ok : checkTreeNode 11 72 14 [1,2,0,9,8,13,7,5,6,4] [] [] t208026 = true := by
  dsimp only [t208026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220477_ok,t220478_ok]
  decide +kernel
def t208025 : CertTree := (.conflictDup 1 3 7 10)
theorem t208025_ok : checkTreeNode 11 72 14 [1,2,13,9,8,0,7,5,6,4] [] [] t208025 = true := by
  decide +kernel
def t208024 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t208024_ok : checkTreeNode 11 72 14 [1,2,0,9,8,0,7,5,6,4] [13] [] t208024 = true := by
  decide +kernel
def t208023 : CertTree := (.conflictDup 4 6 6 10)
theorem t208023_ok : checkTreeNode 11 72 14 [1,2,0,8,13,9,7,5,6,4] [] [] t208023 = true := by
  decide +kernel
def t208022 : CertTree := (.conflictDup 1 3 7 10)
theorem t208022_ok : checkTreeNode 11 72 14 [1,2,13,8,0,9,7,5,6,4] [] [] t208022 = true := by
  decide +kernel
def t208021 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208021_ok : checkTreeNode 11 72 14 [1,2,0,8,0,9,7,5,6,4] [13] [] t208021 = true := by
  decide +kernel
def t208020 : CertTree := (.conflictDup 4 6 6 10)
theorem t208020_ok : checkTreeNode 11 72 14 [1,2,0,8,9,13,7,5,6,4] [] [] t208020 = true := by
  decide +kernel
def t208019 : CertTree := (.conflictDup 1 3 7 10)
theorem t208019_ok : checkTreeNode 11 72 14 [1,2,13,8,9,0,7,5,6,4] [] [] t208019 = true := by
  decide +kernel
def t208018 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t208018_ok : checkTreeNode 11 72 14 [1,2,0,8,9,0,7,5,6,4] [13] [] t208018 = true := by
  decide +kernel
def t208017 : CertTree := (.branch false t220475 [(2,t220476)])
theorem t208017_ok : checkTreeNode 11 72 14 [1,2,0,7,9,12,8,5,6,4] [] [] t208017 = true := by
  dsimp only [t208017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220475_ok,t220476_ok]
  decide +kernel
def t208016 : CertTree := (.conflictDup 3 6 6 9)
theorem t208016_ok : checkTreeNode 11 72 14 [1,2,0,7,9,8,13,5,6,4] [12] [] t208016 = true := by
  decide +kernel
def t208015 : CertTree := (.conflictDup 1 3 7 10)
theorem t208015_ok : checkTreeNode 11 72 14 [1,2,13,7,9,8,0,5,6,4] [12] [] t208015 = true := by
  decide +kernel
def t208014 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t208014_ok : checkTreeNode 11 72 14 [1,2,0,7,9,8,0,5,6,4] [13,12] [] t208014 = true := by
  decide +kernel
def t184362 : CertTree := (.branch false t208024 [(2,t208025),(5,t208026)])
theorem t184362_ok : checkTreeNode 11 72 13 [1,2,0,9,8,0,7,5,6,4] [] [] t184362 = true := by
  dsimp only [t184362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208024_ok,t208025_ok,t208026_ok]
  decide +kernel
def t184361 : CertTree := (.branch false t208021 [(2,t208022),(4,t208023)])
theorem t184361_ok : checkTreeNode 11 72 13 [1,2,0,8,0,9,7,5,6,4] [] [] t184361 = true := by
  dsimp only [t184361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208021_ok,t208022_ok,t208023_ok]
  decide +kernel
def t184360 : CertTree := (.branch false t208018 [(2,t208019),(5,t208020)])
theorem t184360_ok : checkTreeNode 11 72 13 [1,2,0,8,9,0,7,5,6,4] [] [] t184360 = true := by
  dsimp only [t184360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208018_ok,t208019_ok,t208020_ok]
  decide +kernel
def t184359 : CertTree := (.conflictDup 3 5 6 9)
theorem t184359_ok : checkTreeNode 11 72 13 [1,2,0,8,12,7,9,5,6,4] [] [] t184359 = true := by
  decide +kernel
def t184358 : CertTree := (.conflictDup 0 3 7 10)
theorem t184358_ok : checkTreeNode 11 72 13 [1,2,12,8,0,7,9,5,6,4] [] [] t184358 = true := by
  decide +kernel
def t184357 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184357_ok : checkTreeNode 11 72 13 [1,2,0,8,0,7,9,5,6,4] [12] [] t184357 = true := by
  decide +kernel
def t184356 : CertTree := (.conflictDup 3 5 6 8)
theorem t184356_ok : checkTreeNode 11 72 13 [1,2,0,8,9,7,12,5,6,4] [] [] t184356 = true := by
  decide +kernel
def t184355 : CertTree := (.conflictDup 0 3 7 10)
theorem t184355_ok : checkTreeNode 11 72 13 [1,2,12,8,9,7,0,5,6,4] [] [] t184355 = true := by
  decide +kernel
def t184354 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t184354_ok : checkTreeNode 11 72 13 [1,2,0,8,9,7,0,5,6,4] [12] [] t184354 = true := by
  decide +kernel
def t184353 : CertTree := (.conflictDup 3 5 6 9)
theorem t184353_ok : checkTreeNode 11 72 13 [1,2,0,12,7,9,8,5,6,4] [] [] t184353 = true := by
  decide +kernel
def t184352 : CertTree := (.conflictDup 0 3 7 10)
theorem t184352_ok : checkTreeNode 11 72 13 [1,2,12,0,7,9,8,5,6,4] [] [] t184352 = true := by
  decide +kernel
def t184351 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t184351_ok : checkTreeNode 11 72 13 [1,2,0,0,7,9,8,5,6,4] [12] [] t184351 = true := by
  decide +kernel
def t184350 : CertTree := (.conflictDup 4 6 6 9)
theorem t184350_ok : checkTreeNode 11 72 13 [1,2,0,9,7,12,8,5,6,4] [] [] t184350 = true := by
  decide +kernel
def t184349 : CertTree := (.conflictDup 0 3 7 10)
theorem t184349_ok : checkTreeNode 11 72 13 [1,2,12,9,7,0,8,5,6,4] [] [] t184349 = true := by
  decide +kernel
def t184348 : CertTree := (.dual 10000 [(455,p 0x4c6314318824418820c2),(227,p 0x446314318824418820c2),(454,p 0x446314318824418818c2),(1819,p 0xd18c50e18c4),(227,p 0x318c)] [])
theorem t184348_ok : checkTreeNode 11 72 13 [1,2,0,9,7,0,8,5,6,4] [12] [] t184348 = true := by
  decide +kernel
def t184347 : CertTree := (.conflictDup 3 5 6 9)
theorem t184347_ok : checkTreeNode 11 72 13 [1,2,0,7,12,9,8,5,6,4] [] [] t184347 = true := by
  decide +kernel
def t184346 : CertTree := (.conflictDup 0 3 7 10)
theorem t184346_ok : checkTreeNode 11 72 13 [1,2,12,7,0,9,8,5,6,4] [] [] t184346 = true := by
  decide +kernel
def t184345 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184345_ok : checkTreeNode 11 72 13 [1,2,0,7,0,9,8,5,6,4] [12] [] t184345 = true := by
  decide +kernel
def t184344 : CertTree := (.advance 6 8 t208017)
theorem t184344_ok : checkTreeNode 11 72 13 [1,2,0,7,9,12,8,5,6,4] [] [] t184344 = true := by
  dsimp only [t184344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208017_ok]
  decide +kernel
def t184343 : CertTree := (.conflictDup 0 3 7 10)
theorem t184343_ok : checkTreeNode 11 72 13 [1,2,12,7,9,0,8,5,6,4] [] [] t184343 = true := by
  decide +kernel
def t184342 : CertTree := (.dual 10000 [(455,p 0x4c6314318824418820c2),(227,p 0x446314318824418820c2),(454,p 0x446314318824418818c2),(1819,p 0xd18c50e18c4),(227,p 0x318c)] [])
theorem t184342_ok : checkTreeNode 11 72 13 [1,2,0,7,9,0,8,5,6,4] [12] [] t184342 = true := by
  decide +kernel
def t184341 : CertTree := (.conflictDup 4 6 6 9)
theorem t184341_ok : checkTreeNode 11 72 13 [1,2,0,7,12,8,9,5,6,4] [] [] t184341 = true := by
  decide +kernel
def t184340 : CertTree := (.conflictDup 0 3 7 10)
theorem t184340_ok : checkTreeNode 11 72 13 [1,2,12,7,0,8,9,5,6,4] [] [] t184340 = true := by
  decide +kernel
def t184339 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t184339_ok : checkTreeNode 11 72 13 [1,2,0,7,0,8,9,5,6,4] [12] [] t184339 = true := by
  decide +kernel
def t184338 : CertTree := (.conflictDup 4 6 6 8)
theorem t184338_ok : checkTreeNode 11 72 13 [1,2,0,7,9,8,12,5,6,4] [] [] t184338 = true := by
  decide +kernel
def t184337 : CertTree := (.conflictDup 0 3 7 10)
theorem t184337_ok : checkTreeNode 11 72 13 [1,2,12,7,9,8,0,5,6,4] [] [] t184337 = true := by
  decide +kernel
def t184336 : CertTree := (.branch false t208014 [(2,t208015),(6,t208016)])
theorem t184336_ok : checkTreeNode 11 72 13 [1,2,0,7,9,8,0,5,6,4] [12] [] t184336 = true := by
  dsimp only [t184336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208014_ok,t208015_ok,t208016_ok]
  decide +kernel
def t184335 : CertTree := (.conflictDup 1 3 8 10)
theorem t184335_ok : checkTreeNode 11 72 13 [1,2,12,8,9,7,6,5,10,4] [] [] t184335 = true := by
  decide +kernel
def t184334 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t184334_ok : checkTreeNode 11 72 13 [1,2,0,8,9,7,6,5,10,4] [12] [] t184334 = true := by
  decide +kernel
def t184333 : CertTree := (.conflictDup 1 3 7 9)
theorem t184333_ok : checkTreeNode 11 72 13 [1,2,12,8,7,10,6,5,9,4] [] [] t184333 = true := by
  decide +kernel
def t184332 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t184332_ok : checkTreeNode 11 72 13 [1,2,0,8,7,10,6,5,9,4] [12] [] t184332 = true := by
  decide +kernel
def t152274 : CertTree := (.advance 6 8 t184362)
theorem t152274_ok : checkTreeNode 11 72 12 [1,2,0,9,8,0,7,5,6,4] [] [] t152274 = true := by
  dsimp only [t152274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184362_ok]
  decide +kernel
def t152273 : CertTree := (.advance 6 8 t184361)
theorem t152273_ok : checkTreeNode 11 72 12 [1,2,0,8,0,9,7,5,6,4] [] [] t152273 = true := by
  dsimp only [t152273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184361_ok]
  decide +kernel
def t152272 : CertTree := (.advance 6 8 t184360)
theorem t152272_ok : checkTreeNode 11 72 12 [1,2,0,8,9,0,7,5,6,4] [] [] t152272 = true := by
  dsimp only [t152272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184360_ok]
  decide +kernel
def t152271 : CertTree := (.branch false t184357 [(2,t184358),(4,t184359)])
theorem t152271_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,9,5,6,4] [] [] t152271 = true := by
  dsimp only [t152271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184357_ok,t184358_ok,t184359_ok]
  decide +kernel
def t152270 : CertTree := (.branch false t184354 [(2,t184355),(6,t184356)])
theorem t152270_ok : checkTreeNode 11 72 12 [1,2,0,8,9,7,0,5,6,4] [] [] t152270 = true := by
  dsimp only [t152270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184354_ok,t184355_ok,t184356_ok]
  decide +kernel
def t152269 : CertTree := (.branch false t184351 [(2,t184352),(3,t184353)])
theorem t152269_ok : checkTreeNode 11 72 12 [1,2,0,0,7,9,8,5,6,4] [] [] t152269 = true := by
  dsimp only [t152269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184351_ok,t184352_ok,t184353_ok]
  decide +kernel
def t152268 : CertTree := (.branch false t184348 [(2,t184349),(5,t184350)])
theorem t152268_ok : checkTreeNode 11 72 12 [1,2,0,9,7,0,8,5,6,4] [] [] t152268 = true := by
  dsimp only [t152268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184348_ok,t184349_ok,t184350_ok]
  decide +kernel
def t152267 : CertTree := (.branch false t184345 [(2,t184346),(4,t184347)])
theorem t152267_ok : checkTreeNode 11 72 12 [1,2,0,7,0,9,8,5,6,4] [] [] t152267 = true := by
  dsimp only [t152267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184345_ok,t184346_ok,t184347_ok]
  decide +kernel
def t152266 : CertTree := (.branch false t184342 [(2,t184343),(5,t184344)])
theorem t152266_ok : checkTreeNode 11 72 12 [1,2,0,7,9,0,8,5,6,4] [] [] t152266 = true := by
  dsimp only [t152266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184342_ok,t184343_ok,t184344_ok]
  decide +kernel
def t152265 : CertTree := (.branch false t184339 [(2,t184340),(4,t184341)])
theorem t152265_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,9,5,6,4] [] [] t152265 = true := by
  dsimp only [t152265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184339_ok,t184340_ok,t184341_ok]
  decide +kernel
def t152264 : CertTree := (.branch false t184336 [(2,t184337),(6,t184338)])
theorem t152264_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,0,5,6,4] [] [] t152264 = true := by
  dsimp only [t152264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184336_ok,t184337_ok,t184338_ok]
  decide +kernel
def t152263 : CertTree := (.branch false t184334 [(2,t184335)])
theorem t152263_ok : checkTreeNode 11 72 12 [1,2,0,8,9,7,6,5,10,4] [] [] t152263 = true := by
  dsimp only [t152263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184334_ok,t184335_ok]
  decide +kernel
def t152262 : CertTree := (.branch false t184332 [(2,t184333)])
theorem t152262_ok : checkTreeNode 11 72 12 [1,2,0,8,7,10,6,5,9,4] [] [] t152262 = true := by
  dsimp only [t152262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184332_ok,t184333_ok]
  decide +kernel
def t114257 : CertTree := (.advance 7 9 t152274)
theorem t114257_ok : checkTreeNode 11 72 11 [1,2,0,9,8,0,7,5,6,4] [] [] t114257 = true := by
  dsimp only [t114257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152274_ok]
  decide +kernel
def t114256 : CertTree := (.advance 7 9 t152273)
theorem t114256_ok : checkTreeNode 11 72 11 [1,2,0,8,0,9,7,5,6,4] [] [] t114256 = true := by
  dsimp only [t114256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152273_ok]
  decide +kernel
def t114255 : CertTree := (.advance 7 9 t152272)
theorem t114255_ok : checkTreeNode 11 72 11 [1,2,0,8,9,0,7,5,6,4] [] [] t114255 = true := by
  dsimp only [t114255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152272_ok]
  decide +kernel
def t114254 : CertTree := (.advance 7 9 t152271)
theorem t114254_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,9,5,6,4] [] [] t114254 = true := by
  dsimp only [t114254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152271_ok]
  decide +kernel
def t114253 : CertTree := (.advance 7 9 t152270)
theorem t114253_ok : checkTreeNode 11 72 11 [1,2,0,8,9,7,0,5,6,4] [] [] t114253 = true := by
  dsimp only [t114253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152270_ok]
  decide +kernel
def t114252 : CertTree := (.advance 7 9 t152269)
theorem t114252_ok : checkTreeNode 11 72 11 [1,2,0,0,7,9,8,5,6,4] [] [] t114252 = true := by
  dsimp only [t114252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152269_ok]
  decide +kernel
def t114251 : CertTree := (.advance 7 9 t152268)
theorem t114251_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,8,5,6,4] [] [] t114251 = true := by
  dsimp only [t114251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152268_ok]
  decide +kernel
def t114250 : CertTree := (.advance 7 9 t152267)
theorem t114250_ok : checkTreeNode 11 72 11 [1,2,0,7,0,9,8,5,6,4] [] [] t114250 = true := by
  dsimp only [t114250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152267_ok]
  decide +kernel
def t114249 : CertTree := (.advance 7 9 t152266)
theorem t114249_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,8,5,6,4] [] [] t114249 = true := by
  dsimp only [t114249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152266_ok]
  decide +kernel
def t114248 : CertTree := (.advance 7 9 t152265)
theorem t114248_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,9,5,6,4] [] [] t114248 = true := by
  dsimp only [t114248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152265_ok]
  decide +kernel
def t114247 : CertTree := (.advance 7 9 t152264)
theorem t114247_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,0,5,6,4] [] [] t114247 = true := by
  dsimp only [t114247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152264_ok]
  decide +kernel
def t114246 : CertTree := (.conflictDup 4 6 7 9)
theorem t114246_ok : checkTreeNode 11 72 11 [1,2,0,9,8,7,6,5,10,4] [] [] t114246 = true := by
  decide +kernel
def t114245 : CertTree := (.conflictDup 0 3 5 7)
theorem t114245_ok : checkTreeNode 11 72 11 [1,2,10,9,8,7,6,5,0,4] [] [] t114245 = true := by
  decide +kernel
def t114244 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114244_ok : checkTreeNode 11 72 11 [1,2,0,9,8,7,6,5,0,4] [10] [] t114244 = true := by
  decide +kernel
def t114243 : CertTree := (.advance 6 8 t152263)
theorem t114243_ok : checkTreeNode 11 72 11 [1,2,0,8,9,7,6,5,10,4] [] [] t114243 = true := by
  dsimp only [t114243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152263_ok]
  decide +kernel
def t114242 : CertTree := (.conflictDup 2 4 5 8)
theorem t114242_ok : checkTreeNode 11 72 11 [1,2,10,8,9,7,6,5,0,4] [] [] t114242 = true := by
  decide +kernel
def t114241 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114241_ok : checkTreeNode 11 72 11 [1,2,0,8,9,7,6,5,0,4] [10] [] t114241 = true := by
  decide +kernel
def t114240 : CertTree := (.conflictDup 3 5 7 10)
theorem t114240_ok : checkTreeNode 11 72 11 [1,2,0,10,7,9,6,5,8,4] [] [] t114240 = true := by
  decide +kernel
def t114239 : CertTree := (.conflictDup 1 3 8 10)
theorem t114239_ok : checkTreeNode 11 72 11 [1,2,10,0,7,9,6,5,8,4] [] [] t114239 = true := by
  decide +kernel
def t114238 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t114238_ok : checkTreeNode 11 72 11 [1,2,0,0,7,9,6,5,8,4] [10] [] t114238 = true := by
  decide +kernel
def t114237 : CertTree := (.conflictDup 4 6 7 10)
theorem t114237_ok : checkTreeNode 11 72 11 [1,2,0,9,7,10,6,5,8,4] [] [] t114237 = true := by
  decide +kernel
def t114236 : CertTree := (.conflictDup 1 3 8 10)
theorem t114236_ok : checkTreeNode 11 72 11 [1,2,10,9,7,0,6,5,8,4] [] [] t114236 = true := by
  decide +kernel
def t114235 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t114235_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,6,5,8,4] [10] [] t114235 = true := by
  decide +kernel
def t114234 : CertTree := (.conflictDup 5 7 8 10)
theorem t114234_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,6,5,10,4] [] [] t114234 = true := by
  decide +kernel
def t114233 : CertTree := (.conflictDup 2 4 5 8)
theorem t114233_ok : checkTreeNode 11 72 11 [1,2,10,9,7,8,6,5,0,4] [] [] t114233 = true := by
  decide +kernel
def t114232 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114232_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,6,5,0,4] [10] [] t114232 = true := by
  decide +kernel
def t114231 : CertTree := (.advance 6 8 t152262)
theorem t114231_ok : checkTreeNode 11 72 11 [1,2,0,8,7,10,6,5,9,4] [] [] t114231 = true := by
  dsimp only [t114231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152262_ok]
  decide +kernel
def t114230 : CertTree := (.conflictDup 0 3 8 10)
theorem t114230_ok : checkTreeNode 11 72 11 [1,2,10,8,7,0,6,5,9,4] [] [] t114230 = true := by
  decide +kernel
def t114229 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t114229_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,6,5,9,4] [10] [] t114229 = true := by
  decide +kernel
def t114228 : CertTree := (.conflictDup 3 5 7 10)
theorem t114228_ok : checkTreeNode 11 72 11 [1,2,0,7,10,9,6,5,8,4] [] [] t114228 = true := by
  decide +kernel
def t114227 : CertTree := (.conflictDup 1 3 8 10)
theorem t114227_ok : checkTreeNode 11 72 11 [1,2,10,7,0,9,6,5,8,4] [] [] t114227 = true := by
  decide +kernel
def t114226 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114226_ok : checkTreeNode 11 72 11 [1,2,0,7,0,9,6,5,8,4] [10] [] t114226 = true := by
  decide +kernel
def t114225 : CertTree := (.conflictDup 4 6 6 9)
theorem t114225_ok : checkTreeNode 11 72 11 [1,2,0,7,9,10,6,5,8,4] [] [] t114225 = true := by
  decide +kernel
def t114224 : CertTree := (.conflictDup 1 3 8 10)
theorem t114224_ok : checkTreeNode 11 72 11 [1,2,10,7,9,0,6,5,8,4] [] [] t114224 = true := by
  decide +kernel
def t114223 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t114223_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,6,5,8,4] [10] [] t114223 = true := by
  decide +kernel
def t114222 : CertTree := (.conflictDup 5 7 8 10)
theorem t114222_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,6,5,10,4] [] [] t114222 = true := by
  decide +kernel
def t114221 : CertTree := (.conflictDup 1 4 5 8)
theorem t114221_ok : checkTreeNode 11 72 11 [1,2,10,7,9,8,6,5,0,4] [] [] t114221 = true := by
  decide +kernel
def t114220 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114220_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,6,5,0,4] [10] [] t114220 = true := by
  decide +kernel
def t114219 : CertTree := (.conflictDup 4 6 7 10)
theorem t114219_ok : checkTreeNode 11 72 11 [1,2,0,7,8,10,6,5,9,4] [] [] t114219 = true := by
  decide +kernel
def t114218 : CertTree := (.conflictDup 0 3 8 10)
theorem t114218_ok : checkTreeNode 11 72 11 [1,2,10,7,8,0,6,5,9,4] [] [] t114218 = true := by
  decide +kernel
def t114217 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t114217_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,6,5,9,4] [10] [] t114217 = true := by
  decide +kernel
def t75505 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t75505_ok : checkTreeNode 11 72 10 [1,2,0,0,8,9,7,5,6,4] [] [] t75505 = true := by
  decide +kernel
def t75504 : CertTree := (.advance 8 10 t114257)
theorem t75504_ok : checkTreeNode 11 72 10 [1,2,0,9,8,0,7,5,6,4] [] [] t75504 = true := by
  dsimp only [t75504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114257_ok]
  decide +kernel
def t75503 : CertTree := (.conflictDup 1 3 7 9)
theorem t75503_ok : checkTreeNode 11 72 10 [1,2,9,0,8,0,7,5,6,4] [] [] t75503 = true := by
  decide +kernel
def t75502 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75502_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,7,5,6,4] [9] [] t75502 = true := by
  decide +kernel
def t75501 : CertTree := (.advance 8 10 t114256)
theorem t75501_ok : checkTreeNode 11 72 10 [1,2,0,8,0,9,7,5,6,4] [] [] t75501 = true := by
  dsimp only [t75501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114256_ok]
  decide +kernel
def t75500 : CertTree := (.advance 8 10 t114255)
theorem t75500_ok : checkTreeNode 11 72 10 [1,2,0,8,9,0,7,5,6,4] [] [] t75500 = true := by
  dsimp only [t75500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114255_ok]
  decide +kernel
def t75499 : CertTree := (.conflictDup 1 3 7 9)
theorem t75499_ok : checkTreeNode 11 72 10 [1,2,9,8,0,0,7,5,6,4] [] [] t75499 = true := by
  decide +kernel
def t75498 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75498_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,7,5,6,4] [9] [] t75498 = true := by
  decide +kernel
def t75497 : CertTree := (.advance 8 10 t114254)
theorem t75497_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,9,5,6,4] [] [] t75497 = true := by
  dsimp only [t75497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114254_ok]
  decide +kernel
def t75496 : CertTree := (.advance 8 10 t114253)
theorem t75496_ok : checkTreeNode 11 72 10 [1,2,0,8,9,7,0,5,6,4] [] [] t75496 = true := by
  dsimp only [t75496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114253_ok]
  decide +kernel
def t75495 : CertTree := (.conflictDup 1 3 7 9)
theorem t75495_ok : checkTreeNode 11 72 10 [1,2,9,8,0,7,0,5,6,4] [] [] t75495 = true := by
  decide +kernel
def t75494 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75494_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,0,5,6,4] [9] [] t75494 = true := by
  decide +kernel
def t75493 : CertTree := (.advance 8 10 t114252)
theorem t75493_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,8,5,6,4] [] [] t75493 = true := by
  dsimp only [t75493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114252_ok]
  decide +kernel
def t75492 : CertTree := (.advance 8 10 t114251)
theorem t75492_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,8,5,6,4] [] [] t75492 = true := by
  dsimp only [t75492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114251_ok]
  decide +kernel
def t75491 : CertTree := (.conflictDup 1 3 7 9)
theorem t75491_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,8,5,6,4] [] [] t75491 = true := by
  decide +kernel
def t75490 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75490_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,8,5,6,4] [9] [] t75490 = true := by
  decide +kernel
def t75489 : CertTree := (.advance 8 10 t114250)
theorem t75489_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,8,5,6,4] [] [] t75489 = true := by
  dsimp only [t75489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114250_ok]
  decide +kernel
def t75488 : CertTree := (.advance 8 10 t114249)
theorem t75488_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,8,5,6,4] [] [] t75488 = true := by
  dsimp only [t75488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114249_ok]
  decide +kernel
def t75487 : CertTree := (.conflictDup 1 3 7 9)
theorem t75487_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,8,5,6,4] [] [] t75487 = true := by
  decide +kernel
def t75486 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75486_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,8,5,6,4] [9] [] t75486 = true := by
  decide +kernel
def t75485 : CertTree := (.advance 8 10 t114248)
theorem t75485_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,9,5,6,4] [] [] t75485 = true := by
  dsimp only [t75485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114248_ok]
  decide +kernel
def t75484 : CertTree := (.advance 8 10 t114247)
theorem t75484_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,0,5,6,4] [] [] t75484 = true := by
  dsimp only [t75484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114247_ok]
  decide +kernel
def t75483 : CertTree := (.conflictDup 1 3 7 9)
theorem t75483_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,0,5,6,4] [] [] t75483 = true := by
  decide +kernel
def t75482 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75482_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,0,5,6,4] [9] [] t75482 = true := by
  decide +kernel
def t75481 : CertTree := (.conflictDup 5 7 8 10)
theorem t75481_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,6,5,9,4] [] [] t75481 = true := by
  decide +kernel
def t75480 : CertTree := (.branch false t114244 [(2,t114245),(8,t114246)])
theorem t75480_ok : checkTreeNode 11 72 10 [1,2,0,9,8,7,6,5,0,4] [] [] t75480 = true := by
  dsimp only [t75480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114244_ok,t114245_ok,t114246_ok]
  decide +kernel
def t75479 : CertTree := (.conflictDup 1 3 6 8)
theorem t75479_ok : checkTreeNode 11 72 10 [1,2,9,0,8,7,6,5,0,4] [] [] t75479 = true := by
  decide +kernel
def t75478 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75478_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,6,5,0,4] [9] [] t75478 = true := by
  decide +kernel
def t75477 : CertTree := (.conflictDup 5 7 8 10)
theorem t75477_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,6,5,9,4] [] [] t75477 = true := by
  decide +kernel
def t75476 : CertTree := (.branch false t114241 [(2,t114242),(8,t114243)])
theorem t75476_ok : checkTreeNode 11 72 10 [1,2,0,8,9,7,6,5,0,4] [] [] t75476 = true := by
  dsimp only [t75476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114241_ok,t114242_ok,t114243_ok]
  decide +kernel
def t75475 : CertTree := (.conflictDup 1 3 6 8)
theorem t75475_ok : checkTreeNode 11 72 10 [1,2,9,8,0,7,6,5,0,4] [] [] t75475 = true := by
  decide +kernel
def t75474 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75474_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,6,5,0,4] [9] [] t75474 = true := by
  decide +kernel
def t75473 : CertTree := (.branch false t114238 [(2,t114239),(3,t114240)])
theorem t75473_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,6,5,8,4] [] [] t75473 = true := by
  dsimp only [t75473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114238_ok,t114239_ok,t114240_ok]
  decide +kernel
def t75472 : CertTree := (.branch false t114235 [(2,t114236),(5,t114237)])
theorem t75472_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,6,5,8,4] [] [] t75472 = true := by
  dsimp only [t75472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114235_ok,t114236_ok,t114237_ok]
  decide +kernel
def t75471 : CertTree := (.conflictDup 0 3 8 10)
theorem t75471_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,6,5,8,4] [] [] t75471 = true := by
  decide +kernel
def t75470 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75470_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,6,5,8,4] [9] [] t75470 = true := by
  decide +kernel
def t75469 : CertTree := (.conflictDup 5 7 7 9)
theorem t75469_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,6,5,9,4] [] [] t75469 = true := by
  decide +kernel
def t75468 : CertTree := (.branch false t114232 [(2,t114233),(8,t114234)])
theorem t75468_ok : checkTreeNode 11 72 10 [1,2,0,9,7,8,6,5,0,4] [] [] t75468 = true := by
  dsimp only [t75468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114232_ok,t114233_ok,t114234_ok]
  decide +kernel
def t75467 : CertTree := (.conflictDup 1 3 6 8)
theorem t75467_ok : checkTreeNode 11 72 10 [1,2,9,0,7,8,6,5,0,4] [] [] t75467 = true := by
  decide +kernel
def t75466 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75466_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,6,5,0,4] [9] [] t75466 = true := by
  decide +kernel
def t75465 : CertTree := (.branch false t114229 [(2,t114230),(5,t114231)])
theorem t75465_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,6,5,9,4] [] [] t75465 = true := by
  dsimp only [t75465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114229_ok,t114230_ok,t114231_ok]
  decide +kernel
def t75464 : CertTree := (.conflictDup 3 5 5 7)
theorem t75464_ok : checkTreeNode 11 72 10 [1,2,0,8,7,9,6,5,0,4] [] [] t75464 = true := by
  decide +kernel
def t75463 : CertTree := (.conflictDup 1 3 6 8)
theorem t75463_ok : checkTreeNode 11 72 10 [1,2,9,8,7,0,6,5,0,4] [] [] t75463 = true := by
  decide +kernel
def t75462 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t75462_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,6,5,0,4] [9] [] t75462 = true := by
  decide +kernel
def t75461 : CertTree := (.branch false t114226 [(2,t114227),(4,t114228)])
theorem t75461_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,6,5,8,4] [] [] t75461 = true := by
  dsimp only [t75461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114226_ok,t114227_ok,t114228_ok]
  decide +kernel
def t75460 : CertTree := (.branch false t114223 [(2,t114224),(5,t114225)])
theorem t75460_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,6,5,8,4] [] [] t75460 = true := by
  dsimp only [t75460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114223_ok,t114224_ok,t114225_ok]
  decide +kernel
def t75459 : CertTree := (.conflictDup 0 3 8 10)
theorem t75459_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,6,5,8,4] [] [] t75459 = true := by
  decide +kernel
def t75458 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75458_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,6,5,8,4] [9] [] t75458 = true := by
  decide +kernel
def t75457 : CertTree := (.conflictDup 5 7 7 9)
theorem t75457_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,6,5,9,4] [] [] t75457 = true := by
  decide +kernel
def t75456 : CertTree := (.branch false t114220 [(2,t114221),(8,t114222)])
theorem t75456_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,6,5,0,4] [] [] t75456 = true := by
  dsimp only [t75456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114220_ok,t114221_ok,t114222_ok]
  decide +kernel
def t75455 : CertTree := (.conflictDup 1 3 6 8)
theorem t75455_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,6,5,0,4] [] [] t75455 = true := by
  decide +kernel
def t75454 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75454_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,6,5,0,4] [9] [] t75454 = true := by
  decide +kernel
def t75453 : CertTree := (.branch false t114217 [(2,t114218),(5,t114219)])
theorem t75453_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,6,5,9,4] [] [] t75453 = true := by
  dsimp only [t75453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114217_ok,t114218_ok,t114219_ok]
  decide +kernel
def t75452 : CertTree := (.conflictDup 3 5 5 7)
theorem t75452_ok : checkTreeNode 11 72 10 [1,2,0,7,8,9,6,5,0,4] [] [] t75452 = true := by
  decide +kernel
def t75451 : CertTree := (.conflictDup 1 3 6 8)
theorem t75451_ok : checkTreeNode 11 72 10 [1,2,9,7,8,0,6,5,0,4] [] [] t75451 = true := by
  decide +kernel
def t75450 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t75450_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,6,5,0,4] [9] [] t75450 = true := by
  decide +kernel
def t42499 : CertTree := (.conflictDup 5 7 7 10)
theorem t42499_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,7,5,6,4] [] [] t42499 = true := by
  decide +kernel
def t42498 : CertTree := (.branch false t75502 [(2,t75503),(3,t75504),(5,t75505)])
theorem t42498_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,7,5,6,4] [] [] t42498 = true := by
  dsimp only [t42498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75502_ok,t75503_ok,t75504_ok,t75505_ok]
  decide +kernel
def t42497 : CertTree := (.branch false t75498 [(2,t75499),(4,t75500),(5,t75501)])
theorem t42497_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,7,5,6,4] [] [] t42497 = true := by
  dsimp only [t42497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75498_ok,t75499_ok,t75500_ok,t75501_ok]
  decide +kernel
def t42496 : CertTree := (.conflictDup 1 3 8 10)
theorem t42496_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,7,5,6,4] [] [] t42496 = true := by
  decide +kernel
def t42495 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t42495_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,7,5,6,4] [8] [] t42495 = true := by
  decide +kernel
def t42494 : CertTree := (.conflictDup 5 7 7 10)
theorem t42494_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,8,5,6,4] [] [] t42494 = true := by
  decide +kernel
def t42493 : CertTree := (.conflictDup 4 6 7 10)
theorem t42493_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,0,5,6,4] [] [] t42493 = true := by
  decide +kernel
def t42492 : CertTree := (.branch false t75494 [(2,t75495),(4,t75496),(6,t75497)])
theorem t42492_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,0,5,6,4] [] [] t42492 = true := by
  dsimp only [t42492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75494_ok,t75495_ok,t75496_ok,t75497_ok]
  decide +kernel
def t42491 : CertTree := (.conflictDup 1 3 8 10)
theorem t42491_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,0,5,6,4] [] [] t42491 = true := by
  decide +kernel
def t42490 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t42490_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,0,5,6,4] [8] [] t42490 = true := by
  decide +kernel
def t42489 : CertTree := (.branch false t75490 [(2,t75491),(3,t75492),(5,t75493)])
theorem t42489_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,8,5,6,4] [] [] t42489 = true := by
  dsimp only [t42489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75490_ok,t75491_ok,t75492_ok,t75493_ok]
  decide +kernel
def t42488 : CertTree := (.conflictDup 4 6 7 10)
theorem t42488_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,0,5,6,4] [] [] t42488 = true := by
  decide +kernel
def t42487 : CertTree := (.conflictDup 3 5 7 10)
theorem t42487_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,0,5,6,4] [] [] t42487 = true := by
  decide +kernel
def t42486 : CertTree := (.conflictDup 1 3 8 10)
theorem t42486_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,0,5,6,4] [] [] t42486 = true := by
  decide +kernel
def t42485 : CertTree := (.dual 4 [(1,p 0x1334631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t42485_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,0,5,6,4] [8] [] t42485 = true := by
  decide +kernel
def t42484 : CertTree := (.branch false t75486 [(2,t75487),(4,t75488),(5,t75489)])
theorem t42484_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,8,5,6,4] [] [] t42484 = true := by
  dsimp only [t42484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75486_ok,t75487_ok,t75488_ok,t75489_ok]
  decide +kernel
def t42483 : CertTree := (.branch false t75482 [(2,t75483),(4,t75484),(6,t75485)])
theorem t42483_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,0,5,6,4] [] [] t42483 = true := by
  dsimp only [t42483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75482_ok,t75483_ok,t75484_ok,t75485_ok]
  decide +kernel
def t42482 : CertTree := (.conflictDup 3 5 7 10)
theorem t42482_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,0,5,6,4] [] [] t42482 = true := by
  decide +kernel
def t42481 : CertTree := (.conflictDup 1 3 8 10)
theorem t42481_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,0,5,6,4] [] [] t42481 = true := by
  decide +kernel
def t42480 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t42480_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,0,5,6,4] [8] [] t42480 = true := by
  decide +kernel
def t42479 : CertTree := (.conflictDup 5 7 7 9)
theorem t42479_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,6,5,8,4] [] [] t42479 = true := by
  decide +kernel
def t42478 : CertTree := (.branch false t75478 [(2,t75479),(3,t75480),(8,t75481)])
theorem t42478_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,6,5,0,4] [] [] t42478 = true := by
  dsimp only [t42478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75478_ok,t75479_ok,t75480_ok,t75481_ok]
  decide +kernel
def t42477 : CertTree := (.branch false t75474 [(2,t75475),(4,t75476),(8,t75477)])
theorem t42477_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,6,5,0,4] [] [] t42477 = true := by
  dsimp only [t42477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75474_ok,t75475_ok,t75476_ok,t75477_ok]
  decide +kernel
def t42476 : CertTree := (.conflictDup 0 3 6 8)
theorem t42476_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,6,5,0,4] [] [] t42476 = true := by
  decide +kernel
def t42475 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t42475_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,6,5,0,4] [8] [] t42475 = true := by
  decide +kernel
def t42474 : CertTree := (.branch false t75470 [(2,t75471),(3,t75472),(5,t75473)])
theorem t42474_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,5,8,4] [] [] t42474 = true := by
  dsimp only [t42474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75470_ok,t75471_ok,t75472_ok,t75473_ok]
  decide +kernel
def t42473 : CertTree := (.branch false t75466 [(2,t75467),(3,t75468),(8,t75469)])
theorem t42473_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,6,5,0,4] [] [] t42473 = true := by
  dsimp only [t42473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75466_ok,t75467_ok,t75468_ok,t75469_ok]
  decide +kernel
def t42472 : CertTree := (.branch false t75462 [(2,t75463),(5,t75464),(8,t75465)])
theorem t42472_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,6,5,0,4] [] [] t42472 = true := by
  dsimp only [t42472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75462_ok,t75463_ok,t75464_ok,t75465_ok]
  decide +kernel
def t42471 : CertTree := (.conflictDup 0 3 6 8)
theorem t42471_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,6,5,0,4] [] [] t42471 = true := by
  decide +kernel
def t42470 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t42470_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,5,0,4] [8] [] t42470 = true := by
  decide +kernel
def t42469 : CertTree := (.branch false t75458 [(2,t75459),(4,t75460),(5,t75461)])
theorem t42469_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,5,8,4] [] [] t42469 = true := by
  dsimp only [t42469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75458_ok,t75459_ok,t75460_ok,t75461_ok]
  decide +kernel
def t42468 : CertTree := (.branch false t75454 [(2,t75455),(4,t75456),(8,t75457)])
theorem t42468_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,6,5,0,4] [] [] t42468 = true := by
  dsimp only [t42468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75454_ok,t75455_ok,t75456_ok,t75457_ok]
  decide +kernel
def t42467 : CertTree := (.branch false t75450 [(2,t75451),(5,t75452),(8,t75453)])
theorem t42467_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,6,5,0,4] [] [] t42467 = true := by
  dsimp only [t42467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75450_ok,t75451_ok,t75452_ok,t75453_ok]
  decide +kernel
def t42466 : CertTree := (.conflictDup 0 3 6 8)
theorem t42466_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,6,5,0,4] [] [] t42466 = true := by
  decide +kernel
def t42465 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t42465_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,5,0,4] [8] [] t42465 = true := by
  decide +kernel
def t20219 : CertTree := (.branch false t42495 [(2,t42496),(3,t42497),(4,t42498),(5,t42499)])
theorem t20219_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,7,5,6,4] [] [] t20219 = true := by
  dsimp only [t20219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42495_ok,t42496_ok,t42497_ok,t42498_ok,t42499_ok]
  decide +kernel
def t20218 : CertTree := (.branch false t42490 [(2,t42491),(3,t42492),(4,t42493),(6,t42494)])
theorem t20218_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,0,5,6,4] [] [] t20218 = true := by
  dsimp only [t20218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42490_ok,t42491_ok,t42492_ok,t42493_ok,t42494_ok]
  decide +kernel
def t20217 : CertTree := (.branch false t42485 [(2,t42486),(3,t42487),(5,t42488),(6,t42489)])
theorem t20217_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,0,5,6,4] [] [] t20217 = true := by
  dsimp only [t20217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42485_ok,t42486_ok,t42487_ok,t42488_ok,t42489_ok]
  decide +kernel
def t20216 : CertTree := (.branch false t42480 [(2,t42481),(4,t42482),(5,t42483),(6,t42484)])
theorem t20216_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,0,5,6,4] [] [] t20216 = true := by
  dsimp only [t20216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42480_ok,t42481_ok,t42482_ok,t42483_ok,t42484_ok]
  decide +kernel
def t20215 : CertTree := (.conflictDup 0 3 8 10)
theorem t20215_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,0,5,6,4] [] [] t20215 = true := by
  decide +kernel
def t20214 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t20214_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,0,5,6,4] [7] [] t20214 = true := by
  decide +kernel
def t20213 : CertTree := (.conflictDup 6 8 8 10)
theorem t20213_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,5,7,4] [] [] t20213 = true := by
  decide +kernel
def t20212 : CertTree := (.branch false t42475 [(2,t42476),(3,t42477),(4,t42478),(8,t42479)])
theorem t20212_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,6,5,0,4] [] [] t20212 = true := by
  dsimp only [t20212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42475_ok,t42476_ok,t42477_ok,t42478_ok,t42479_ok]
  decide +kernel
def t20211 : CertTree := (.branch false t42470 [(2,t42471),(3,t42472),(5,t42473),(8,t42474)])
theorem t20211_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,6,5,0,4] [] [] t20211 = true := by
  dsimp only [t20211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42470_ok,t42471_ok,t42472_ok,t42473_ok,t42474_ok]
  decide +kernel
def t20210 : CertTree := (.branch false t42465 [(2,t42466),(4,t42467),(5,t42468),(8,t42469)])
theorem t20210_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,6,5,0,4] [] [] t20210 = true := by
  dsimp only [t20210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42465_ok,t42466_ok,t42467_ok,t42468_ok,t42469_ok]
  decide +kernel
def t20209 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t20209_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,6,5,0,4] [] [] t20209 = true := by
  decide +kernel
def t20208 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t20208_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,5,0,4] [7] [] t20208 = true := by
  decide +kernel
def t7207 : CertTree := (.conflictDup 0 3 8 10)
theorem t7207_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,0,0,5,4] [] [] t7207 = true := by
  decide +kernel
def t7206 : CertTree := (.dual 10 [(1,p 0x155513cd2c418820c2),(1,p 0x153cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t7206_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,0,5,4] [6] [] t7206 = true := by
  decide +kernel
def t7205 : CertTree := (.branch false t20214 [(2,t20215),(3,t20216),(4,t20217),(5,t20218),(6,t20219)])
theorem t7205_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,5,6,4] [] [] t7205 = true := by
  dsimp only [t7205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20214_ok,t20215_ok,t20216_ok,t20217_ok,t20218_ok,t20219_ok]
  decide +kernel
def t7204 : CertTree := (.branch false t20208 [(2,t20209),(3,t20210),(4,t20211),(5,t20212),(8,t20213)])
theorem t7204_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,6,5,0,4] [] [] t7204 = true := by
  dsimp only [t7204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20208_ok,t20209_ok,t20210_ok,t20211_ok,t20212_ok,t20213_ok]
  decide +kernel
end Pure11L72
