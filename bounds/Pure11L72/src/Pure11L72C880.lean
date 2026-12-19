import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227855 : CertTree := (.conflictDup 2 4 7 9)
theorem t227855_ok : checkTreeNode 11 72 16 [4,1,15,8,6,3,7,12,11,2] [] [] t227855 = true := by
  decide +kernel
def t227854 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227854_ok : checkTreeNode 11 72 16 [4,1,0,8,6,3,7,12,11,2] [15] [] t227854 = true := by
  decide +kernel
def t224628 : CertTree := (.conflictDup 2 5 6 9)
theorem t224628_ok : checkTreeNode 11 72 15 [4,1,14,7,8,3,6,13,10,2] [] [] t224628 = true := by
  decide +kernel
def t224627 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224627_ok : checkTreeNode 11 72 15 [4,1,0,7,8,3,6,13,10,2] [14] [] t224627 = true := by
  decide +kernel
def t224626 : CertTree := (.conflictDup 5 7 7 10)
theorem t224626_ok : checkTreeNode 11 72 15 [4,1,11,13,6,3,14,7,8,2] [] [] t224626 = true := by
  decide +kernel
def t224625 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t224625_ok : checkTreeNode 11 72 15 [4,1,11,13,6,3,0,7,8,2] [14] [] t224625 = true := by
  decide +kernel
def t224624 : CertTree := (.branch false t227854 [(2,t227855)])
theorem t224624_ok : checkTreeNode 11 72 15 [4,1,0,8,6,3,7,12,11,2] [] [] t224624 = true := by
  dsimp only [t224624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227854_ok,t227855_ok]
  decide +kernel
def t224623 : CertTree := (.conflictDup 3 7 7 9)
theorem t224623_ok : checkTreeNode 11 72 15 [4,1,0,7,6,3,8,14,10,2] [] [] t224623 = true := by
  decide +kernel
def t224622 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t224622_ok : checkTreeNode 11 72 15 [4,1,14,7,6,3,8,0,10,2] [] [] t224622 = true := by
  decide +kernel
def t224621 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c518828c2)] [])
theorem t224621_ok : checkTreeNode 11 72 15 [4,1,0,7,6,3,8,0,10,2] [14] [] t224621 = true := by
  decide +kernel
def t217255 : CertTree := (.conflictDup 1 3 8 10)
theorem t217255_ok : checkTreeNode 11 72 14 [4,1,13,8,7,3,6,11,12,2] [] [] t217255 = true := by
  decide +kernel
def t217254 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217254_ok : checkTreeNode 11 72 14 [4,1,0,8,7,3,6,11,12,2] [13] [] t217254 = true := by
  decide +kernel
def t217253 : CertTree := (.conflictDup 0 4 7 10)
theorem t217253_ok : checkTreeNode 11 72 14 [4,1,11,7,0,3,6,13,8,2] [] [] t217253 = true := by
  decide +kernel
def t217252 : CertTree := (.conflictDup 0 3 4 6)
theorem t217252_ok : checkTreeNode 11 72 14 [4,1,11,7,13,3,6,0,8,2] [] [] t217252 = true := by
  decide +kernel
def t217251 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t217251_ok : checkTreeNode 11 72 14 [4,1,11,7,0,3,6,0,8,2] [13] [] t217251 = true := by
  decide +kernel
def t217250 : CertTree := (.branch false t224627 [(2,t224628)])
theorem t217250_ok : checkTreeNode 11 72 14 [4,1,0,7,8,3,6,13,10,2] [] [] t217250 = true := by
  dsimp only [t217250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224627_ok,t224628_ok]
  decide +kernel
def t217249 : CertTree := (.conflictDup 0 3 3 6)
theorem t217249_ok : checkTreeNode 11 72 14 [4,1,13,7,8,3,6,0,10,2] [] [] t217249 = true := by
  decide +kernel
def t217248 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t217248_ok : checkTreeNode 11 72 14 [4,1,0,7,8,3,6,0,10,2] [13] [] t217248 = true := by
  decide +kernel
def t217247 : CertTree := (.conflictDup 0 3 5 7)
theorem t217247_ok : checkTreeNode 11 72 14 [4,1,11,0,6,3,13,7,8,2] [] [] t217247 = true := by
  decide +kernel
def t217246 : CertTree := (.branch false t224625 [(6,t224626)])
theorem t217246_ok : checkTreeNode 11 72 14 [4,1,11,13,6,3,0,7,8,2] [] [] t217246 = true := by
  dsimp only [t217246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224625_ok,t224626_ok]
  decide +kernel
def t217245 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t217245_ok : checkTreeNode 11 72 14 [4,1,11,0,6,3,0,7,8,2] [13] [] t217245 = true := by
  decide +kernel
def t217244 : CertTree := (.advance 3 5 t224624)
theorem t217244_ok : checkTreeNode 11 72 14 [4,1,0,8,6,3,7,12,11,2] [] [] t217244 = true := by
  dsimp only [t217244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224624_ok]
  decide +kernel
def t217243 : CertTree := (.branch false t224621 [(2,t224622),(7,t224623)])
theorem t217243_ok : checkTreeNode 11 72 14 [4,1,0,7,6,3,8,0,10,2] [] [] t217243 = true := by
  dsimp only [t217243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224621_ok,t224622_ok,t224623_ok]
  decide +kernel
def t202401 : CertTree := (.conflictDup 5 7 7 10)
theorem t202401_ok : checkTreeNode 11 72 13 [4,1,0,10,8,3,12,6,7,2] [] [] t202401 = true := by
  decide +kernel
def t202400 : CertTree := (.conflictDup 1 3 7 9)
theorem t202400_ok : checkTreeNode 11 72 13 [4,1,12,10,8,3,0,6,7,2] [] [] t202400 = true := by
  decide +kernel
def t202399 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t202399_ok : checkTreeNode 11 72 13 [4,1,0,10,8,3,0,6,7,2] [12] [] t202399 = true := by
  decide +kernel
def t202398 : CertTree := (.conflictDup 3 6 7 10)
theorem t202398_ok : checkTreeNode 11 72 13 [4,1,0,9,8,3,7,6,12,2] [] [] t202398 = true := by
  decide +kernel
def t202397 : CertTree := (.conflictDup 1 3 6 8)
theorem t202397_ok : checkTreeNode 11 72 13 [4,1,12,9,8,3,7,6,0,2] [] [] t202397 = true := by
  decide +kernel
def t202396 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202396_ok : checkTreeNode 11 72 13 [4,1,0,9,8,3,7,6,0,2] [12] [] t202396 = true := by
  decide +kernel
def t202395 : CertTree := (.conflictDup 6 8 8 10)
theorem t202395_ok : checkTreeNode 11 72 13 [4,1,0,9,7,3,8,6,12,2] [] [] t202395 = true := by
  decide +kernel
def t202394 : CertTree := (.conflictDup 0 3 5 8)
theorem t202394_ok : checkTreeNode 11 72 13 [4,1,12,9,7,3,8,6,0,2] [] [] t202394 = true := by
  decide +kernel
def t202393 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202393_ok : checkTreeNode 11 72 13 [4,1,0,9,7,3,8,6,0,2] [12] [] t202393 = true := by
  decide +kernel
def t202392 : CertTree := (.conflictDup 5 7 8 10)
theorem t202392_ok : checkTreeNode 11 72 13 [4,1,8,0,7,3,11,6,12,2] [] [] t202392 = true := by
  decide +kernel
def t202391 : CertTree := (.conflictDup 2 4 5 8)
theorem t202391_ok : checkTreeNode 11 72 13 [4,1,8,12,7,3,11,6,0,2] [] [] t202391 = true := by
  decide +kernel
def t202390 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202390_ok : checkTreeNode 11 72 13 [4,1,8,0,7,3,11,6,0,2] [12] [] t202390 = true := by
  decide +kernel
def t202389 : CertTree := (.conflictDup 1 4 7 10)
theorem t202389_ok : checkTreeNode 11 72 13 [4,1,8,11,7,3,0,6,12,2] [] [] t202389 = true := by
  decide +kernel
def t202388 : CertTree := (.conflictDup 3 5 6 8)
theorem t202388_ok : checkTreeNode 11 72 13 [4,1,8,11,7,3,12,6,0,2] [] [] t202388 = true := by
  decide +kernel
def t202387 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t202387_ok : checkTreeNode 11 72 13 [4,1,8,11,7,3,0,6,0,2] [12] [] t202387 = true := by
  decide +kernel
def t202386 : CertTree := (.conflictDup 3 6 7 10)
theorem t202386_ok : checkTreeNode 11 72 13 [4,1,0,10,8,3,6,7,12,2] [] [] t202386 = true := by
  decide +kernel
def t202385 : CertTree := (.conflictDup 1 3 6 8)
theorem t202385_ok : checkTreeNode 11 72 13 [4,1,12,10,8,3,6,7,0,2] [] [] t202385 = true := by
  decide +kernel
def t202384 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202384_ok : checkTreeNode 11 72 13 [4,1,0,10,8,3,6,7,0,2] [12] [] t202384 = true := by
  decide +kernel
def t202383 : CertTree := (.conflictDup 1 4 7 9)
theorem t202383_ok : checkTreeNode 11 72 13 [4,1,10,8,0,3,6,7,12,2] [] [] t202383 = true := by
  decide +kernel
def t202382 : CertTree := (.conflictDup 0 3 4 6)
theorem t202382_ok : checkTreeNode 11 72 13 [4,1,10,8,12,3,6,7,0,2] [] [] t202382 = true := by
  decide +kernel
def t202381 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t202381_ok : checkTreeNode 11 72 13 [4,1,10,8,0,3,6,7,0,2] [12] [] t202381 = true := by
  decide +kernel
def t202380 : CertTree := (.conflictDup 3 5 7 9)
theorem t202380_ok : checkTreeNode 11 72 13 [4,1,0,12,7,3,6,8,11,2] [] [] t202380 = true := by
  decide +kernel
def t202379 : CertTree := (.conflictDup 1 3 8 10)
theorem t202379_ok : checkTreeNode 11 72 13 [4,1,12,0,7,3,6,8,11,2] [] [] t202379 = true := by
  decide +kernel
def t202378 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202378_ok : checkTreeNode 11 72 13 [4,1,0,0,7,3,6,8,11,2] [12] [] t202378 = true := by
  decide +kernel
def t202377 : CertTree := (.conflictDup 6 8 8 10)
theorem t202377_ok : checkTreeNode 11 72 13 [4,1,0,11,7,3,6,8,12,2] [] [] t202377 = true := by
  decide +kernel
def t202376 : CertTree := (.conflictDup 0 3 5 8)
theorem t202376_ok : checkTreeNode 11 72 13 [4,1,12,11,7,3,6,8,0,2] [] [] t202376 = true := by
  decide +kernel
def t202375 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202375_ok : checkTreeNode 11 72 13 [4,1,0,11,7,3,6,8,0,2] [12] [] t202375 = true := by
  decide +kernel
def t202374 : CertTree := (.conflictDup 3 6 6 8)
theorem t202374_ok : checkTreeNode 11 72 13 [4,1,0,8,7,3,6,12,11,2] [] [] t202374 = true := by
  decide +kernel
def t202373 : CertTree := (.conflictDup 1 3 8 10)
theorem t202373_ok : checkTreeNode 11 72 13 [4,1,12,8,7,3,6,0,11,2] [] [] t202373 = true := by
  decide +kernel
def t202372 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202372_ok : checkTreeNode 11 72 13 [4,1,0,8,7,3,6,0,11,2] [12] [] t202372 = true := by
  decide +kernel
def t202371 : CertTree := (.branch false t217254 [(2,t217255)])
theorem t202371_ok : checkTreeNode 11 72 13 [4,1,0,8,7,3,6,11,12,2] [] [] t202371 = true := by
  dsimp only [t202371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217254_ok,t217255_ok]
  decide +kernel
def t202370 : CertTree := (.conflictDup 0 3 6 8)
theorem t202370_ok : checkTreeNode 11 72 13 [4,1,12,8,7,3,6,11,0,2] [] [] t202370 = true := by
  decide +kernel
def t202369 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202369_ok : checkTreeNode 11 72 13 [4,1,0,8,7,3,6,11,0,2] [12] [] t202369 = true := by
  decide +kernel
def t202368 : CertTree := (.conflictDup 4 7 7 10)
theorem t202368_ok : checkTreeNode 11 72 13 [4,1,0,7,12,3,6,11,8,2] [] [] t202368 = true := by
  decide +kernel
def t202367 : CertTree := (.conflictDup 2 4 7 9)
theorem t202367_ok : checkTreeNode 11 72 13 [4,1,12,7,0,3,6,11,8,2] [] [] t202367 = true := by
  decide +kernel
def t202366 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t202366_ok : checkTreeNode 11 72 13 [4,1,0,7,0,3,6,11,8,2] [12] [] t202366 = true := by
  decide +kernel
def t202365 : CertTree := (.conflictDup 4 7 7 9)
theorem t202365_ok : checkTreeNode 11 72 13 [4,1,0,7,11,3,6,12,8,2] [] [] t202365 = true := by
  decide +kernel
def t202364 : CertTree := (.conflictDup 1 4 4 7)
theorem t202364_ok : checkTreeNode 11 72 13 [4,1,12,7,11,3,6,0,8,2] [] [] t202364 = true := by
  decide +kernel
def t202363 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t202363_ok : checkTreeNode 11 72 13 [4,1,0,7,11,3,6,0,8,2] [12] [] t202363 = true := by
  decide +kernel
def t202362 : CertTree := (.branch false t217251 [(4,t217252),(7,t217253)])
theorem t202362_ok : checkTreeNode 11 72 13 [4,1,11,7,0,3,6,0,8,2] [] [] t202362 = true := by
  dsimp only [t202362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217251_ok,t217252_ok,t217253_ok]
  decide +kernel
def t202361 : CertTree := (.branch false t217248 [(2,t217249),(7,t217250)])
theorem t202361_ok : checkTreeNode 11 72 13 [4,1,0,7,8,3,6,0,10,2] [] [] t202361 = true := by
  dsimp only [t202361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217248_ok,t217249_ok,t217250_ok]
  decide +kernel
def t202360 : CertTree := (.conflictDup 3 7 7 10)
theorem t202360_ok : checkTreeNode 11 72 13 [4,1,0,7,8,3,6,10,12,2] [] [] t202360 = true := by
  decide +kernel
def t202359 : CertTree := (.conflictDup 2 4 5 8)
theorem t202359_ok : checkTreeNode 11 72 13 [4,1,12,7,8,3,6,10,0,2] [] [] t202359 = true := by
  decide +kernel
def t202358 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202358_ok : checkTreeNode 11 72 13 [4,1,0,7,8,3,6,10,0,2] [12] [] t202358 = true := by
  decide +kernel
def t202357 : CertTree := (.conflictDup 3 5 6 8)
theorem t202357_ok : checkTreeNode 11 72 13 [4,1,0,12,6,3,11,7,8,2] [] [] t202357 = true := by
  decide +kernel
def t202356 : CertTree := (.conflictDup 0 3 7 10)
theorem t202356_ok : checkTreeNode 11 72 13 [4,1,12,0,6,3,11,7,8,2] [] [] t202356 = true := by
  decide +kernel
def t202355 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202355_ok : checkTreeNode 11 72 13 [4,1,0,0,6,3,11,7,8,2] [12] [] t202355 = true := by
  decide +kernel
def t202354 : CertTree := (.branch false t217245 [(3,t217246),(6,t217247)])
theorem t202354_ok : checkTreeNode 11 72 13 [4,1,11,0,6,3,0,7,8,2] [] [] t202354 = true := by
  dsimp only [t202354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217245_ok,t217246_ok,t217247_ok]
  decide +kernel
def t202353 : CertTree := (.conflictDup 3 6 7 9)
theorem t202353_ok : checkTreeNode 11 72 13 [4,1,0,10,6,3,8,7,12,2] [] [] t202353 = true := by
  decide +kernel
def t202352 : CertTree := (.conflictDup 0 3 4 7)
theorem t202352_ok : checkTreeNode 11 72 13 [4,1,12,10,6,3,8,7,0,2] [] [] t202352 = true := by
  decide +kernel
def t202351 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202351_ok : checkTreeNode 11 72 13 [4,1,0,10,6,3,8,7,0,2] [12] [] t202351 = true := by
  decide +kernel
def t202350 : CertTree := (.conflictDup 3 6 7 10)
theorem t202350_ok : checkTreeNode 11 72 13 [4,1,0,12,6,3,7,8,11,2] [] [] t202350 = true := by
  decide +kernel
def t202349 : CertTree := (.conflictDup 1 3 8 10)
theorem t202349_ok : checkTreeNode 11 72 13 [4,1,12,0,6,3,7,8,11,2] [] [] t202349 = true := by
  decide +kernel
def t202348 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202348_ok : checkTreeNode 11 72 13 [4,1,0,0,6,3,7,8,11,2] [12] [] t202348 = true := by
  decide +kernel
def t202347 : CertTree := (.conflictDup 3 6 7 9)
theorem t202347_ok : checkTreeNode 11 72 13 [4,1,0,11,6,3,7,8,12,2] [] [] t202347 = true := by
  decide +kernel
def t202346 : CertTree := (.conflictDup 1 4 4 8)
theorem t202346_ok : checkTreeNode 11 72 13 [4,1,12,11,6,3,7,8,0,2] [] [] t202346 = true := by
  decide +kernel
def t202345 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202345_ok : checkTreeNode 11 72 13 [4,1,0,11,6,3,7,8,0,2] [12] [] t202345 = true := by
  decide +kernel
def t202344 : CertTree := (.advance 8 10 t217244)
theorem t202344_ok : checkTreeNode 11 72 13 [4,1,0,8,6,3,7,12,11,2] [] [] t202344 = true := by
  dsimp only [t202344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217244_ok]
  decide +kernel
def t202343 : CertTree := (.conflictDup 1 3 8 10)
theorem t202343_ok : checkTreeNode 11 72 13 [4,1,12,8,6,3,7,0,11,2] [] [] t202343 = true := by
  decide +kernel
def t202342 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202342_ok : checkTreeNode 11 72 13 [4,1,0,8,6,3,7,0,11,2] [12] [] t202342 = true := by
  decide +kernel
def t202341 : CertTree := (.conflictDup 3 5 8 10)
theorem t202341_ok : checkTreeNode 11 72 13 [4,1,0,8,6,3,7,11,12,2] [] [] t202341 = true := by
  decide +kernel
def t202340 : CertTree := (.conflictDup 1 4 5 8)
theorem t202340_ok : checkTreeNode 11 72 13 [4,1,12,8,6,3,7,11,0,2] [] [] t202340 = true := by
  decide +kernel
def t202339 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202339_ok : checkTreeNode 11 72 13 [4,1,0,8,6,3,7,11,0,2] [12] [] t202339 = true := by
  decide +kernel
def t202338 : CertTree := (.conflictDup 4 7 7 10)
theorem t202338_ok : checkTreeNode 11 72 13 [4,1,0,7,6,3,12,11,8,2] [] [] t202338 = true := by
  decide +kernel
def t202337 : CertTree := (.conflictDup 2 4 7 9)
theorem t202337_ok : checkTreeNode 11 72 13 [4,1,12,7,6,3,0,11,8,2] [] [] t202337 = true := by
  decide +kernel
def t202336 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t202336_ok : checkTreeNode 11 72 13 [4,1,0,7,6,3,0,11,8,2] [12] [] t202336 = true := by
  decide +kernel
def t202335 : CertTree := (.conflictDup 4 7 7 9)
theorem t202335_ok : checkTreeNode 11 72 13 [4,1,0,7,6,3,11,12,8,2] [] [] t202335 = true := by
  decide +kernel
def t202334 : CertTree := (.conflictDup 1 4 4 7)
theorem t202334_ok : checkTreeNode 11 72 13 [4,1,12,7,6,3,11,0,8,2] [] [] t202334 = true := by
  decide +kernel
def t202333 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t202333_ok : checkTreeNode 11 72 13 [4,1,0,7,6,3,11,0,8,2] [12] [] t202333 = true := by
  decide +kernel
def t202332 : CertTree := (.advance 3 5 t217243)
theorem t202332_ok : checkTreeNode 11 72 13 [4,1,0,7,6,3,8,0,10,2] [] [] t202332 = true := by
  dsimp only [t202332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217243_ok]
  decide +kernel
def t202331 : CertTree := (.conflictDup 3 7 7 10)
theorem t202331_ok : checkTreeNode 11 72 13 [4,1,0,7,6,3,8,10,12,2] [] [] t202331 = true := by
  decide +kernel
def t202330 : CertTree := (.conflictDup 0 3 4 7)
theorem t202330_ok : checkTreeNode 11 72 13 [4,1,12,7,6,3,8,10,0,2] [] [] t202330 = true := by
  decide +kernel
def t202329 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202329_ok : checkTreeNode 11 72 13 [4,1,0,7,6,3,8,10,0,2] [12] [] t202329 = true := by
  decide +kernel
def t176019 : CertTree := (.branch false t202399 [(2,t202400),(6,t202401)])
theorem t176019_ok : checkTreeNode 11 72 12 [4,1,0,10,8,3,0,6,7,2] [] [] t176019 = true := by
  dsimp only [t176019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202399_ok,t202400_ok,t202401_ok]
  decide +kernel
def t176018 : CertTree := (.branch false t202396 [(2,t202397),(8,t202398)])
theorem t176018_ok : checkTreeNode 11 72 12 [4,1,0,9,8,3,7,6,0,2] [] [] t176018 = true := by
  dsimp only [t176018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202396_ok,t202397_ok,t202398_ok]
  decide +kernel
def t176017 : CertTree := (.conflictDup 6 8 8 10)
theorem t176017_ok : checkTreeNode 11 72 12 [4,1,0,8,9,3,7,6,11,2] [] [] t176017 = true := by
  decide +kernel
def t176016 : CertTree := (.conflictDup 0 3 5 8)
theorem t176016_ok : checkTreeNode 11 72 12 [4,1,11,8,9,3,7,6,0,2] [] [] t176016 = true := by
  decide +kernel
def t176015 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176015_ok : checkTreeNode 11 72 12 [4,1,0,8,9,3,7,6,0,2] [11] [] t176015 = true := by
  decide +kernel
def t176014 : CertTree := (.branch false t202393 [(2,t202394),(8,t202395)])
theorem t176014_ok : checkTreeNode 11 72 12 [4,1,0,9,7,3,8,6,0,2] [] [] t176014 = true := by
  dsimp only [t176014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202393_ok,t202394_ok,t202395_ok]
  decide +kernel
def t176013 : CertTree := (.conflictDup 0 3 8 10)
theorem t176013_ok : checkTreeNode 11 72 12 [4,1,8,0,7,3,0,6,11,2] [] [] t176013 = true := by
  decide +kernel
def t176012 : CertTree := (.branch false t202390 [(3,t202391),(8,t202392)])
theorem t176012_ok : checkTreeNode 11 72 12 [4,1,8,0,7,3,11,6,0,2] [] [] t176012 = true := by
  dsimp only [t176012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202390_ok,t202391_ok,t202392_ok]
  decide +kernel
def t176011 : CertTree := (.branch false t202387 [(6,t202388),(8,t202389)])
theorem t176011_ok : checkTreeNode 11 72 12 [4,1,8,11,7,3,0,6,0,2] [] [] t176011 = true := by
  dsimp only [t176011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202387_ok,t202388_ok,t202389_ok]
  decide +kernel
def t176010 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t176010_ok : checkTreeNode 11 72 12 [4,1,8,0,7,3,0,6,0,2] [11] [] t176010 = true := by
  decide +kernel
def t176009 : CertTree := (.conflictDup 4 6 7 9)
theorem t176009_ok : checkTreeNode 11 72 12 [4,1,0,7,11,3,9,6,8,2] [] [] t176009 = true := by
  decide +kernel
def t176008 : CertTree := (.conflictDup 0 3 7 10)
theorem t176008_ok : checkTreeNode 11 72 12 [4,1,11,7,0,3,9,6,8,2] [] [] t176008 = true := by
  decide +kernel
def t176007 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176007_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,9,6,8,2] [11] [] t176007 = true := by
  decide +kernel
def t176006 : CertTree := (.conflictDup 4 6 8 10)
theorem t176006_ok : checkTreeNode 11 72 12 [4,1,7,9,10,3,0,6,11,2] [] [] t176006 = true := by
  decide +kernel
def t176005 : CertTree := (.conflictDup 1 4 6 8)
theorem t176005_ok : checkTreeNode 11 72 12 [4,1,7,9,10,3,11,6,0,2] [] [] t176005 = true := by
  decide +kernel
def t176004 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t176004_ok : checkTreeNode 11 72 12 [4,1,7,9,10,3,0,6,0,2] [11] [] t176004 = true := by
  decide +kernel
def t176003 : CertTree := (.branch false t202384 [(2,t202385),(8,t202386)])
theorem t176003_ok : checkTreeNode 11 72 12 [4,1,0,10,8,3,6,7,0,2] [] [] t176003 = true := by
  dsimp only [t176003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202384_ok,t202385_ok,t202386_ok]
  decide +kernel
def t176002 : CertTree := (.conflictDup 3 5 7 10)
theorem t176002_ok : checkTreeNode 11 72 12 [4,1,0,8,11,3,6,7,10,2] [] [] t176002 = true := by
  decide +kernel
def t176001 : CertTree := (.conflictDup 1 3 8 10)
theorem t176001_ok : checkTreeNode 11 72 12 [4,1,11,8,0,3,6,7,10,2] [] [] t176001 = true := by
  decide +kernel
def t176000 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176000_ok : checkTreeNode 11 72 12 [4,1,0,8,0,3,6,7,10,2] [11] [] t176000 = true := by
  decide +kernel
def t175999 : CertTree := (.branch false t202381 [(4,t202382),(8,t202383)])
theorem t175999_ok : checkTreeNode 11 72 12 [4,1,10,8,0,3,6,7,0,2] [] [] t175999 = true := by
  dsimp only [t175999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202381_ok,t202382_ok,t202383_ok]
  decide +kernel
def t175998 : CertTree := (.branch false t202378 [(2,t202379),(3,t202380)])
theorem t175998_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,6,8,11,2] [] [] t175998 = true := by
  dsimp only [t175998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202378_ok,t202379_ok,t202380_ok]
  decide +kernel
def t175997 : CertTree := (.branch false t202375 [(2,t202376),(8,t202377)])
theorem t175997_ok : checkTreeNode 11 72 12 [4,1,0,11,7,3,6,8,0,2] [] [] t175997 = true := by
  dsimp only [t175997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202375_ok,t202376_ok,t202377_ok]
  decide +kernel
def t175996 : CertTree := (.conflictDup 0 3 4 7)
theorem t175996_ok : checkTreeNode 11 72 12 [4,1,11,0,7,3,6,8,0,2] [] [] t175996 = true := by
  decide +kernel
def t175995 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t175995_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,6,8,0,2] [11] [] t175995 = true := by
  decide +kernel
def t175994 : CertTree := (.branch false t202372 [(2,t202373),(7,t202374)])
theorem t175994_ok : checkTreeNode 11 72 12 [4,1,0,8,7,3,6,0,11,2] [] [] t175994 = true := by
  dsimp only [t175994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202372_ok,t202373_ok,t202374_ok]
  decide +kernel
def t175993 : CertTree := (.branch false t202369 [(2,t202370),(8,t202371)])
theorem t175993_ok : checkTreeNode 11 72 12 [4,1,0,8,7,3,6,11,0,2] [] [] t175993 = true := by
  dsimp only [t175993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202369_ok,t202370_ok,t202371_ok]
  decide +kernel
def t175992 : CertTree := (.conflictDup 0 3 4 7)
theorem t175992_ok : checkTreeNode 11 72 12 [4,1,11,8,7,3,6,0,0,2] [] [] t175992 = true := by
  decide +kernel
def t175991 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t175991_ok : checkTreeNode 11 72 12 [4,1,0,8,7,3,6,0,0,2] [11] [] t175991 = true := by
  decide +kernel
def t175990 : CertTree := (.branch false t202366 [(2,t202367),(4,t202368)])
theorem t175990_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,6,11,8,2] [] [] t175990 = true := by
  dsimp only [t175990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202366_ok,t202367_ok,t202368_ok]
  decide +kernel
def t175989 : CertTree := (.branch false t202363 [(2,t202364),(7,t202365)])
theorem t175989_ok : checkTreeNode 11 72 12 [4,1,0,7,11,3,6,0,8,2] [] [] t175989 = true := by
  dsimp only [t175989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202363_ok,t202364_ok,t202365_ok]
  decide +kernel
def t175988 : CertTree := (.advance 1 3 t202362)
theorem t175988_ok : checkTreeNode 11 72 12 [4,1,11,7,0,3,6,0,8,2] [] [] t175988 = true := by
  dsimp only [t175988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202362_ok]
  decide +kernel
def t175987 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t175987_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,6,0,8,2] [11] [] t175987 = true := by
  decide +kernel
def t175986 : CertTree := (.conflictDup 4 7 7 10)
theorem t175986_ok : checkTreeNode 11 72 12 [4,1,0,7,11,3,6,8,10,2] [] [] t175986 = true := by
  decide +kernel
def t175985 : CertTree := (.conflictDup 1 3 8 10)
theorem t175985_ok : checkTreeNode 11 72 12 [4,1,11,7,0,3,6,8,10,2] [] [] t175985 = true := by
  decide +kernel
def t175984 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175984_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,6,8,10,2] [11] [] t175984 = true := by
  decide +kernel
def t175983 : CertTree := (.advance 8 10 t202361)
theorem t175983_ok : checkTreeNode 11 72 12 [4,1,0,7,8,3,6,0,10,2] [] [] t175983 = true := by
  dsimp only [t175983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202361_ok]
  decide +kernel
def t175982 : CertTree := (.branch false t202358 [(2,t202359),(8,t202360)])
theorem t175982_ok : checkTreeNode 11 72 12 [4,1,0,7,8,3,6,10,0,2] [] [] t175982 = true := by
  dsimp only [t175982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202358_ok,t202359_ok,t202360_ok]
  decide +kernel
def t175981 : CertTree := (.branch false t202355 [(2,t202356),(3,t202357)])
theorem t175981_ok : checkTreeNode 11 72 12 [4,1,0,0,6,3,11,7,8,2] [] [] t175981 = true := by
  dsimp only [t175981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202355_ok,t202356_ok,t202357_ok]
  decide +kernel
def t175980 : CertTree := (.conflictDup 3 5 7 10)
theorem t175980_ok : checkTreeNode 11 72 12 [4,1,0,11,6,3,0,7,8,2] [] [] t175980 = true := by
  decide +kernel
def t175979 : CertTree := (.advance 1 3 t202354)
theorem t175979_ok : checkTreeNode 11 72 12 [4,1,11,0,6,3,0,7,8,2] [] [] t175979 = true := by
  dsimp only [t175979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202354_ok]
  decide +kernel
def t175978 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t175978_ok : checkTreeNode 11 72 12 [4,1,0,0,6,3,0,7,8,2] [11] [] t175978 = true := by
  decide +kernel
def t175977 : CertTree := (.branch false t202351 [(2,t202352),(8,t202353)])
theorem t175977_ok : checkTreeNode 11 72 12 [4,1,0,10,6,3,8,7,0,2] [] [] t175977 = true := by
  dsimp only [t175977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202351_ok,t202352_ok,t202353_ok]
  decide +kernel
def t175976 : CertTree := (.branch false t202348 [(2,t202349),(3,t202350)])
theorem t175976_ok : checkTreeNode 11 72 12 [4,1,0,0,6,3,7,8,11,2] [] [] t175976 = true := by
  dsimp only [t175976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202348_ok,t202349_ok,t202350_ok]
  decide +kernel
def t175975 : CertTree := (.branch false t202345 [(2,t202346),(8,t202347)])
theorem t175975_ok : checkTreeNode 11 72 12 [4,1,0,11,6,3,7,8,0,2] [] [] t175975 = true := by
  dsimp only [t175975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202345_ok,t202346_ok,t202347_ok]
  decide +kernel
def t175974 : CertTree := (.conflictDup 0 3 4 7)
theorem t175974_ok : checkTreeNode 11 72 12 [4,1,11,0,6,3,7,8,0,2] [] [] t175974 = true := by
  decide +kernel
def t175973 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t175973_ok : checkTreeNode 11 72 12 [4,1,0,0,6,3,7,8,0,2] [11] [] t175973 = true := by
  decide +kernel
def t175972 : CertTree := (.branch false t202342 [(2,t202343),(7,t202344)])
theorem t175972_ok : checkTreeNode 11 72 12 [4,1,0,8,6,3,7,0,11,2] [] [] t175972 = true := by
  dsimp only [t175972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202342_ok,t202343_ok,t202344_ok]
  decide +kernel
def t175971 : CertTree := (.branch false t202339 [(2,t202340),(8,t202341)])
theorem t175971_ok : checkTreeNode 11 72 12 [4,1,0,8,6,3,7,11,0,2] [] [] t175971 = true := by
  dsimp only [t175971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202339_ok,t202340_ok,t202341_ok]
  decide +kernel
def t175970 : CertTree := (.conflictDup 0 3 4 7)
theorem t175970_ok : checkTreeNode 11 72 12 [4,1,11,8,6,3,7,0,0,2] [] [] t175970 = true := by
  decide +kernel
def t175969 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t175969_ok : checkTreeNode 11 72 12 [4,1,0,8,6,3,7,0,0,2] [11] [] t175969 = true := by
  decide +kernel
def t175968 : CertTree := (.branch false t202336 [(2,t202337),(6,t202338)])
theorem t175968_ok : checkTreeNode 11 72 12 [4,1,0,7,6,3,0,11,8,2] [] [] t175968 = true := by
  dsimp only [t175968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202336_ok,t202337_ok,t202338_ok]
  decide +kernel
def t175967 : CertTree := (.branch false t202333 [(2,t202334),(7,t202335)])
theorem t175967_ok : checkTreeNode 11 72 12 [4,1,0,7,6,3,11,0,8,2] [] [] t175967 = true := by
  dsimp only [t175967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202333_ok,t202334_ok,t202335_ok]
  decide +kernel
def t175966 : CertTree := (.conflictDup 0 3 3 6)
theorem t175966_ok : checkTreeNode 11 72 12 [4,1,11,7,6,3,0,0,8,2] [] [] t175966 = true := by
  decide +kernel
def t175965 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t175965_ok : checkTreeNode 11 72 12 [4,1,0,7,6,3,0,0,8,2] [11] [] t175965 = true := by
  decide +kernel
def t175964 : CertTree := (.conflictDup 4 7 7 10)
theorem t175964_ok : checkTreeNode 11 72 12 [4,1,0,7,6,3,11,8,10,2] [] [] t175964 = true := by
  decide +kernel
def t175963 : CertTree := (.conflictDup 1 3 8 10)
theorem t175963_ok : checkTreeNode 11 72 12 [4,1,11,7,6,3,0,8,10,2] [] [] t175963 = true := by
  decide +kernel
def t175962 : CertTree := (.dual 5 [(1,p 0x44839839ca24418818c2)] [])
theorem t175962_ok : checkTreeNode 11 72 12 [4,1,0,7,6,3,0,8,10,2] [11] [] t175962 = true := by
  decide +kernel
def t175961 : CertTree := (.advance 8 10 t202332)
theorem t175961_ok : checkTreeNode 11 72 12 [4,1,0,7,6,3,8,0,10,2] [] [] t175961 = true := by
  dsimp only [t175961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202332_ok]
  decide +kernel
def t175960 : CertTree := (.branch false t202329 [(2,t202330),(8,t202331)])
theorem t175960_ok : checkTreeNode 11 72 12 [4,1,0,7,6,3,8,10,0,2] [] [] t175960 = true := by
  dsimp only [t175960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202329_ok,t202330_ok,t202331_ok]
  decide +kernel
def t141532 : CertTree := (.conflictDup 5 7 7 9)
theorem t141532_ok : checkTreeNode 11 72 11 [4,1,0,0,8,3,10,6,7,2] [] [] t141532 = true := by
  decide +kernel
def t141531 : CertTree := (.advance 4 6 t176019)
theorem t141531_ok : checkTreeNode 11 72 11 [4,1,0,10,8,3,0,6,7,2] [] [] t141531 = true := by
  dsimp only [t141531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176019_ok]
  decide +kernel
def t141530 : CertTree := (.conflictDup 0 3 7 10)
theorem t141530_ok : checkTreeNode 11 72 11 [4,1,10,0,8,3,0,6,7,2] [] [] t141530 = true := by
  decide +kernel
def t141529 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t141529_ok : checkTreeNode 11 72 11 [4,1,0,0,8,3,0,6,7,2] [10] [] t141529 = true := by
  decide +kernel
def t141528 : CertTree := (.conflictDup 5 7 7 9)
theorem t141528_ok : checkTreeNode 11 72 11 [4,1,0,8,0,3,10,6,7,2] [] [] t141528 = true := by
  decide +kernel
def t141527 : CertTree := (.conflictDup 4 6 7 9)
theorem t141527_ok : checkTreeNode 11 72 11 [4,1,0,8,10,3,0,6,7,2] [] [] t141527 = true := by
  decide +kernel
def t141526 : CertTree := (.conflictDup 0 3 7 10)
theorem t141526_ok : checkTreeNode 11 72 11 [4,1,10,8,0,3,0,6,7,2] [] [] t141526 = true := by
  decide +kernel
def t141525 : CertTree := (.dual 16 [(1,p 0x1524e61e314824418820c2),(2,p 0x1120e61a314824418818c2)] [])
theorem t141525_ok : checkTreeNode 11 72 11 [4,1,0,8,0,3,0,6,7,2] [10] [] t141525 = true := by
  decide +kernel
def t141524 : CertTree := (.advance 4 6 t176018)
theorem t141524_ok : checkTreeNode 11 72 11 [4,1,0,9,8,3,7,6,0,2] [] [] t141524 = true := by
  dsimp only [t141524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176018_ok]
  decide +kernel
def t141523 : CertTree := (.branch false t176015 [(2,t176016),(8,t176017)])
theorem t141523_ok : checkTreeNode 11 72 11 [4,1,0,8,9,3,7,6,0,2] [] [] t141523 = true := by
  dsimp only [t141523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176015_ok,t176016_ok,t176017_ok]
  decide +kernel
def t141522 : CertTree := (.advance 5 7 t176014)
theorem t141522_ok : checkTreeNode 11 72 11 [4,1,0,9,7,3,8,6,0,2] [] [] t141522 = true := by
  dsimp only [t141522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176014_ok]
  decide +kernel
def t141521 : CertTree := (.branch false t176010 [(3,t176011),(6,t176012),(8,t176013)])
theorem t141521_ok : checkTreeNode 11 72 11 [4,1,8,0,7,3,0,6,0,2] [] [] t141521 = true := by
  dsimp only [t141521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176010_ok,t176011_ok,t176012_ok,t176013_ok]
  decide +kernel
def t141520 : CertTree := (.branch false t176007 [(2,t176008),(4,t176009)])
theorem t141520_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,9,6,8,2] [] [] t141520 = true := by
  dsimp only [t141520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176007_ok,t176008_ok,t176009_ok]
  decide +kernel
def t141519 : CertTree := (.conflictDup 4 6 8 10)
theorem t141519_ok : checkTreeNode 11 72 11 [4,1,0,7,9,3,8,6,10,2] [] [] t141519 = true := by
  decide +kernel
def t141518 : CertTree := (.conflictDup 2 4 5 8)
theorem t141518_ok : checkTreeNode 11 72 11 [4,1,10,7,9,3,8,6,0,2] [] [] t141518 = true := by
  decide +kernel
def t141517 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141517_ok : checkTreeNode 11 72 11 [4,1,0,7,9,3,8,6,0,2] [10] [] t141517 = true := by
  decide +kernel
def t141516 : CertTree := (.dual 4 [(1,p 0xd24420c2104),(1,p 0x1a2108)] [])
theorem t141516_ok : checkTreeNode 11 72 11 [4,1,7,0,0,3,10,6,9,2] [] [] t141516 = true := by
  decide +kernel
def t141515 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t141515_ok : checkTreeNode 11 72 11 [4,1,7,0,10,3,0,6,9,2] [] [] t141515 = true := by
  decide +kernel
def t141514 : CertTree := (.conflictDup 2 4 7 10)
theorem t141514_ok : checkTreeNode 11 72 11 [4,1,7,10,0,3,0,6,9,2] [] [] t141514 = true := by
  decide +kernel
def t141513 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t141513_ok : checkTreeNode 11 72 11 [4,1,7,0,0,3,0,6,9,2] [10] [] t141513 = true := by
  decide +kernel
def t141512 : CertTree := (.conflictDup 0 3 8 10)
theorem t141512_ok : checkTreeNode 11 72 11 [4,1,7,9,0,3,0,6,10,2] [] [] t141512 = true := by
  decide +kernel
def t141511 : CertTree := (.conflictDup 2 4 6 8)
theorem t141511_ok : checkTreeNode 11 72 11 [4,1,7,9,0,3,10,6,0,2] [] [] t141511 = true := by
  decide +kernel
def t141510 : CertTree := (.branch false t176004 [(6,t176005),(8,t176006)])
theorem t141510_ok : checkTreeNode 11 72 11 [4,1,7,9,10,3,0,6,0,2] [] [] t141510 = true := by
  dsimp only [t141510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176004_ok,t176005_ok,t176006_ok]
  decide +kernel
def t141509 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t141509_ok : checkTreeNode 11 72 11 [4,1,7,9,0,3,0,6,0,2] [10] [] t141509 = true := by
  decide +kernel
def t141508 : CertTree := (.conflictDup 4 7 7 9)
theorem t141508_ok : checkTreeNode 11 72 11 [4,1,0,0,8,3,6,7,10,2] [] [] t141508 = true := by
  decide +kernel
def t141507 : CertTree := (.advance 4 6 t176003)
theorem t141507_ok : checkTreeNode 11 72 11 [4,1,0,10,8,3,6,7,0,2] [] [] t141507 = true := by
  dsimp only [t141507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176003_ok]
  decide +kernel
def t141506 : CertTree := (.conflictDup 1 3 4 6)
theorem t141506_ok : checkTreeNode 11 72 11 [4,1,10,0,8,3,6,7,0,2] [] [] t141506 = true := by
  decide +kernel
def t141505 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141505_ok : checkTreeNode 11 72 11 [4,1,0,0,8,3,6,7,0,2] [10] [] t141505 = true := by
  decide +kernel
def t141504 : CertTree := (.branch false t176000 [(2,t176001),(4,t176002)])
theorem t141504_ok : checkTreeNode 11 72 11 [4,1,0,8,0,3,6,7,10,2] [] [] t141504 = true := by
  dsimp only [t141504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176000_ok,t176001_ok,t176002_ok]
  decide +kernel
def t141503 : CertTree := (.conflictDup 4 6 6 8)
theorem t141503_ok : checkTreeNode 11 72 11 [4,1,0,8,10,3,6,7,0,2] [] [] t141503 = true := by
  decide +kernel
def t141502 : CertTree := (.advance 1 3 t175999)
theorem t141502_ok : checkTreeNode 11 72 11 [4,1,10,8,0,3,6,7,0,2] [] [] t141502 = true := by
  dsimp only [t141502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175999_ok]
  decide +kernel
def t141501 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141501_ok : checkTreeNode 11 72 11 [4,1,0,8,0,3,6,7,0,2] [10] [] t141501 = true := by
  decide +kernel
def t141500 : CertTree := (.branch false t175995 [(2,t175996),(3,t175997),(8,t175998)])
theorem t141500_ok : checkTreeNode 11 72 11 [4,1,0,0,7,3,6,8,0,2] [] [] t141500 = true := by
  dsimp only [t141500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175995_ok,t175996_ok,t175997_ok,t175998_ok]
  decide +kernel
def t141499 : CertTree := (.branch false t175991 [(2,t175992),(7,t175993),(8,t175994)])
theorem t141499_ok : checkTreeNode 11 72 11 [4,1,0,8,7,3,6,0,0,2] [] [] t141499 = true := by
  dsimp only [t141499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175991_ok,t175992_ok,t175993_ok,t175994_ok]
  decide +kernel
def t141498 : CertTree := (.branch false t175987 [(2,t175988),(4,t175989),(7,t175990)])
theorem t141498_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,6,0,8,2] [] [] t141498 = true := by
  dsimp only [t141498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175987_ok,t175988_ok,t175989_ok,t175990_ok]
  decide +kernel
def t141497 : CertTree := (.branch false t175984 [(2,t175985),(4,t175986)])
theorem t141497_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,6,8,10,2] [] [] t141497 = true := by
  dsimp only [t141497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175984_ok,t175985_ok,t175986_ok]
  decide +kernel
def t141496 : CertTree := (.conflictDup 3 5 5 8)
theorem t141496_ok : checkTreeNode 11 72 11 [4,1,0,7,10,3,6,8,0,2] [] [] t141496 = true := by
  decide +kernel
def t141495 : CertTree := (.conflictDup 2 4 5 8)
theorem t141495_ok : checkTreeNode 11 72 11 [4,1,10,7,0,3,6,8,0,2] [] [] t141495 = true := by
  decide +kernel
def t141494 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141494_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,6,8,0,2] [10] [] t141494 = true := by
  decide +kernel
def t141493 : CertTree := (.advance 4 6 t175983)
theorem t141493_ok : checkTreeNode 11 72 11 [4,1,0,7,8,3,6,0,10,2] [] [] t141493 = true := by
  dsimp only [t141493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175983_ok]
  decide +kernel
def t141492 : CertTree := (.advance 4 6 t175982)
theorem t141492_ok : checkTreeNode 11 72 11 [4,1,0,7,8,3,6,10,0,2] [] [] t141492 = true := by
  dsimp only [t141492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175982_ok]
  decide +kernel
def t141491 : CertTree := (.conflictDup 2 4 4 7)
theorem t141491_ok : checkTreeNode 11 72 11 [4,1,10,7,8,3,6,0,0,2] [] [] t141491 = true := by
  decide +kernel
def t141490 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141490_ok : checkTreeNode 11 72 11 [4,1,0,7,8,3,6,0,0,2] [10] [] t141490 = true := by
  decide +kernel
def t141489 : CertTree := (.conflictDup 0 3 8 10)
theorem t141489_ok : checkTreeNode 11 72 11 [4,1,7,0,0,3,6,0,10,2] [] [] t141489 = true := by
  decide +kernel
def t141488 : CertTree := (.dual 4 [(1,p 0x14948d24420c2104),(1,p 0x29291a2108)] [])
theorem t141488_ok : checkTreeNode 11 72 11 [4,1,7,0,0,3,6,10,0,2] [] [] t141488 = true := by
  decide +kernel
def t141487 : CertTree := (.dual 4 [(1,p 0x1544841c420c24420c2104),(1,p 0x5484202108)] [])
theorem t141487_ok : checkTreeNode 11 72 11 [4,1,7,0,10,3,6,0,0,2] [] [] t141487 = true := by
  decide +kernel
def t141486 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t141486_ok : checkTreeNode 11 72 11 [4,1,7,10,0,3,6,0,0,2] [] [] t141486 = true := by
  decide +kernel
def t141485 : CertTree := (.dual 30 [(1,p 0xaaa520e29062278c41852082902),(2,p 0xaaa520e21061e68a41842082102),(2,p 0x1529081a2908),(1,p 0x2929162108)] [])
theorem t141485_ok : checkTreeNode 11 72 11 [4,1,7,0,0,3,6,0,0,2] [10] [] t141485 = true := by
  decide +kernel
def t141484 : CertTree := (.branch false t175978 [(2,t175979),(3,t175980),(6,t175981)])
theorem t141484_ok : checkTreeNode 11 72 11 [4,1,0,0,6,3,0,7,8,2] [] [] t141484 = true := by
  dsimp only [t141484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175978_ok,t175979_ok,t175980_ok,t175981_ok]
  decide +kernel
def t141483 : CertTree := (.conflictDup 4 7 7 9)
theorem t141483_ok : checkTreeNode 11 72 11 [4,1,0,0,6,3,8,7,10,2] [] [] t141483 = true := by
  decide +kernel
def t141482 : CertTree := (.advance 5 7 t175977)
theorem t141482_ok : checkTreeNode 11 72 11 [4,1,0,10,6,3,8,7,0,2] [] [] t141482 = true := by
  dsimp only [t141482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175977_ok]
  decide +kernel
def t141481 : CertTree := (.conflictDup 0 3 6 8)
theorem t141481_ok : checkTreeNode 11 72 11 [4,1,10,0,6,3,8,7,0,2] [] [] t141481 = true := by
  decide +kernel
def t141480 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141480_ok : checkTreeNode 11 72 11 [4,1,0,0,6,3,8,7,0,2] [10] [] t141480 = true := by
  decide +kernel
def t141479 : CertTree := (.conflictDup 3 6 7 9)
theorem t141479_ok : checkTreeNode 11 72 11 [4,1,0,8,6,3,0,7,10,2] [] [] t141479 = true := by
  decide +kernel
def t141478 : CertTree := (.conflictDup 3 6 6 8)
theorem t141478_ok : checkTreeNode 11 72 11 [4,1,0,8,6,3,10,7,0,2] [] [] t141478 = true := by
  decide +kernel
def t141477 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t141477_ok : checkTreeNode 11 72 11 [4,1,10,8,6,3,0,7,0,2] [] [] t141477 = true := by
  decide +kernel
def t141476 : CertTree := (.dual 10006 [(556,p 0x54a4a0a94730a39441c834618830c2),(1111,p 0x1529281e39cc1c318818c2)] [])
theorem t141476_ok : checkTreeNode 11 72 11 [4,1,0,8,6,3,0,7,0,2] [10] [] t141476 = true := by
  decide +kernel
def t141475 : CertTree := (.branch false t175973 [(2,t175974),(3,t175975),(8,t175976)])
theorem t141475_ok : checkTreeNode 11 72 11 [4,1,0,0,6,3,7,8,0,2] [] [] t141475 = true := by
  dsimp only [t141475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175973_ok,t175974_ok,t175975_ok,t175976_ok]
  decide +kernel
def t141474 : CertTree := (.branch false t175969 [(2,t175970),(7,t175971),(8,t175972)])
theorem t141474_ok : checkTreeNode 11 72 11 [4,1,0,8,6,3,7,0,0,2] [] [] t141474 = true := by
  dsimp only [t141474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175969_ok,t175970_ok,t175971_ok,t175972_ok]
  decide +kernel
def t141473 : CertTree := (.branch false t175965 [(2,t175966),(6,t175967),(7,t175968)])
theorem t141473_ok : checkTreeNode 11 72 11 [4,1,0,7,6,3,0,0,8,2] [] [] t141473 = true := by
  dsimp only [t141473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175965_ok,t175966_ok,t175967_ok,t175968_ok]
  decide +kernel
def t141472 : CertTree := (.branch false t175962 [(2,t175963),(6,t175964)])
theorem t141472_ok : checkTreeNode 11 72 11 [4,1,0,7,6,3,0,8,10,2] [] [] t141472 = true := by
  dsimp only [t141472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175962_ok,t175963_ok,t175964_ok]
  decide +kernel
def t141471 : CertTree := (.conflictDup 3 5 5 7)
theorem t141471_ok : checkTreeNode 11 72 11 [4,1,0,7,6,3,10,8,0,2] [] [] t141471 = true := by
  decide +kernel
def t141470 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t141470_ok : checkTreeNode 11 72 11 [4,1,10,7,6,3,0,8,0,2] [] [] t141470 = true := by
  decide +kernel
def t141469 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141469_ok : checkTreeNode 11 72 11 [4,1,0,7,6,3,0,8,0,2] [10] [] t141469 = true := by
  decide +kernel
def t141468 : CertTree := (.advance 5 7 t175961)
theorem t141468_ok : checkTreeNode 11 72 11 [4,1,0,7,6,3,8,0,10,2] [] [] t141468 = true := by
  dsimp only [t141468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175961_ok]
  decide +kernel
def t141467 : CertTree := (.advance 5 7 t175960)
theorem t141467_ok : checkTreeNode 11 72 11 [4,1,0,7,6,3,8,10,0,2] [] [] t141467 = true := by
  dsimp only [t141467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175960_ok]
  decide +kernel
def t141466 : CertTree := (.conflictDup 1 3 5 7)
theorem t141466_ok : checkTreeNode 11 72 11 [4,1,10,7,6,3,8,0,0,2] [] [] t141466 = true := by
  decide +kernel
def t141465 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141465_ok : checkTreeNode 11 72 11 [4,1,0,7,6,3,8,0,0,2] [10] [] t141465 = true := by
  decide +kernel
def t102111 : CertTree := (.branch false t141529 [(2,t141530),(3,t141531),(6,t141532)])
theorem t102111_ok : checkTreeNode 11 72 10 [4,1,0,0,8,3,0,6,7,2] [] [] t102111 = true := by
  dsimp only [t102111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141529_ok,t141530_ok,t141531_ok,t141532_ok]
  decide +kernel
def t102110 : CertTree := (.branch false t141525 [(2,t141526),(4,t141527),(6,t141528)])
theorem t102110_ok : checkTreeNode 11 72 10 [4,1,0,8,0,3,0,6,7,2] [] [] t102110 = true := by
  dsimp only [t102110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141525_ok,t141526_ok,t141527_ok,t141528_ok]
  decide +kernel
def t102109 : CertTree := (.conflictDup 4 6 8 10)
theorem t102109_ok : checkTreeNode 11 72 10 [4,1,0,0,8,3,7,6,9,2] [] [] t102109 = true := by
  decide +kernel
def t102108 : CertTree := (.advance 5 7 t141524)
theorem t102108_ok : checkTreeNode 11 72 10 [4,1,0,9,8,3,7,6,0,2] [] [] t102108 = true := by
  dsimp only [t102108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141524_ok]
  decide +kernel
def t102107 : CertTree := (.conflictDup 1 3 5 7)
theorem t102107_ok : checkTreeNode 11 72 10 [4,1,9,0,8,3,7,6,0,2] [] [] t102107 = true := by
  decide +kernel
def t102106 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102106_ok : checkTreeNode 11 72 10 [4,1,0,0,8,3,7,6,0,2] [9] [] t102106 = true := by
  decide +kernel
def t102105 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t102105_ok : checkTreeNode 11 72 10 [4,1,0,8,0,3,7,6,9,2] [] [] t102105 = true := by
  decide +kernel
def t102104 : CertTree := (.advance 5 7 t141523)
theorem t102104_ok : checkTreeNode 11 72 10 [4,1,0,8,9,3,7,6,0,2] [] [] t102104 = true := by
  dsimp only [t102104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141523_ok]
  decide +kernel
def t102103 : CertTree := (.conflictDup 1 3 5 7)
theorem t102103_ok : checkTreeNode 11 72 10 [4,1,9,8,0,3,7,6,0,2] [] [] t102103 = true := by
  decide +kernel
def t102102 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102102_ok : checkTreeNode 11 72 10 [4,1,0,8,0,3,7,6,0,2] [9] [] t102102 = true := by
  decide +kernel
def t102101 : CertTree := (.conflictDup 5 7 8 10)
theorem t102101_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,8,6,9,2] [] [] t102101 = true := by
  decide +kernel
def t102100 : CertTree := (.advance 4 6 t141522)
theorem t102100_ok : checkTreeNode 11 72 10 [4,1,0,9,7,3,8,6,0,2] [] [] t102100 = true := by
  dsimp only [t102100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141522_ok]
  decide +kernel
def t102099 : CertTree := (.conflictDup 0 3 6 8)
theorem t102099_ok : checkTreeNode 11 72 10 [4,1,9,0,7,3,8,6,0,2] [] [] t102099 = true := by
  decide +kernel
def t102098 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102098_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,8,6,0,2] [9] [] t102098 = true := by
  decide +kernel
def t102097 : CertTree := (.conflictDup 3 5 7 9)
theorem t102097_ok : checkTreeNode 11 72 10 [4,1,0,8,7,3,0,6,9,2] [] [] t102097 = true := by
  decide +kernel
def t102096 : CertTree := (.conflictDup 3 5 6 8)
theorem t102096_ok : checkTreeNode 11 72 10 [4,1,0,8,7,3,9,6,0,2] [] [] t102096 = true := by
  decide +kernel
def t102095 : CertTree := (.conflictDup 1 3 4 6)
theorem t102095_ok : checkTreeNode 11 72 10 [4,1,9,8,7,3,0,6,0,2] [] [] t102095 = true := by
  decide +kernel
def t102094 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102094_ok : checkTreeNode 11 72 10 [4,1,0,8,7,3,0,6,0,2] [9] [] t102094 = true := by
  decide +kernel
def t102093 : CertTree := (.advance 4 6 t141521)
theorem t102093_ok : checkTreeNode 11 72 10 [4,1,8,0,7,3,0,6,0,2] [] [] t102093 = true := by
  dsimp only [t102093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141521_ok]
  decide +kernel
def t102092 : CertTree := (.advance 8 10 t141520)
theorem t102092_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,9,6,8,2] [] [] t102092 = true := by
  dsimp only [t102092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141520_ok]
  decide +kernel
def t102091 : CertTree := (.conflictDup 3 5 7 10)
theorem t102091_ok : checkTreeNode 11 72 10 [4,1,0,7,9,3,0,6,8,2] [] [] t102091 = true := by
  decide +kernel
def t102090 : CertTree := (.conflictDup 1 3 8 10)
theorem t102090_ok : checkTreeNode 11 72 10 [4,1,9,7,0,3,0,6,8,2] [] [] t102090 = true := by
  decide +kernel
def t102089 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t102089_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,0,6,8,2] [9] [] t102089 = true := by
  decide +kernel
def t102088 : CertTree := (.conflictDup 5 7 8 10)
theorem t102088_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,8,6,9,2] [] [] t102088 = true := by
  decide +kernel
def t102087 : CertTree := (.branch false t141517 [(2,t141518),(8,t141519)])
theorem t102087_ok : checkTreeNode 11 72 10 [4,1,0,7,9,3,8,6,0,2] [] [] t102087 = true := by
  dsimp only [t102087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141517_ok,t141518_ok,t141519_ok]
  decide +kernel
def t102086 : CertTree := (.conflictDup 0 3 6 8)
theorem t102086_ok : checkTreeNode 11 72 10 [4,1,9,7,0,3,8,6,0,2] [] [] t102086 = true := by
  decide +kernel
def t102085 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102085_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,8,6,0,2] [9] [] t102085 = true := by
  decide +kernel
def t102084 : CertTree := (.conflictDup 4 6 8 10)
theorem t102084_ok : checkTreeNode 11 72 10 [4,1,0,7,8,3,0,6,9,2] [] [] t102084 = true := by
  decide +kernel
def t102083 : CertTree := (.conflictDup 3 5 6 8)
theorem t102083_ok : checkTreeNode 11 72 10 [4,1,0,7,8,3,9,6,0,2] [] [] t102083 = true := by
  decide +kernel
def t102082 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c8),(833,p 0x1529282239cc)] [])
theorem t102082_ok : checkTreeNode 11 72 10 [4,1,9,7,8,3,0,6,0,2] [] [] t102082 = true := by
  decide +kernel
def t102081 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102081_ok : checkTreeNode 11 72 10 [4,1,0,7,8,3,0,6,0,2] [9] [] t102081 = true := by
  decide +kernel
def t102080 : CertTree := (.branch false t141513 [(3,t141514),(4,t141515),(6,t141516)])
theorem t102080_ok : checkTreeNode 11 72 10 [4,1,7,0,0,3,0,6,9,2] [] [] t102080 = true := by
  dsimp only [t102080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141513_ok,t141514_ok,t141515_ok,t141516_ok]
  decide +kernel
def t102079 : CertTree := (.conflictDup 0 3 5 7)
theorem t102079_ok : checkTreeNode 11 72 10 [4,1,7,0,0,3,9,6,0,2] [] [] t102079 = true := by
  decide +kernel
def t102078 : CertTree := (.conflictDup 0 3 4 6)
theorem t102078_ok : checkTreeNode 11 72 10 [4,1,7,0,9,3,0,6,0,2] [] [] t102078 = true := by
  decide +kernel
def t102077 : CertTree := (.branch false t141509 [(4,t141510),(6,t141511),(8,t141512)])
theorem t102077_ok : checkTreeNode 11 72 10 [4,1,7,9,0,3,0,6,0,2] [] [] t102077 = true := by
  dsimp only [t102077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141509_ok,t141510_ok,t141511_ok,t141512_ok]
  decide +kernel
def t102076 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102076_ok : checkTreeNode 11 72 10 [4,1,7,0,0,3,0,6,0,2] [9] [] t102076 = true := by
  decide +kernel
def t102075 : CertTree := (.branch false t141505 [(2,t141506),(3,t141507),(8,t141508)])
theorem t102075_ok : checkTreeNode 11 72 10 [4,1,0,0,8,3,6,7,0,2] [] [] t102075 = true := by
  dsimp only [t102075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141505_ok,t141506_ok,t141507_ok,t141508_ok]
  decide +kernel
def t102074 : CertTree := (.branch false t141501 [(2,t141502),(4,t141503),(8,t141504)])
theorem t102074_ok : checkTreeNode 11 72 10 [4,1,0,8,0,3,6,7,0,2] [] [] t102074 = true := by
  dsimp only [t102074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141501_ok,t141502_ok,t141503_ok,t141504_ok]
  decide +kernel
def t102073 : CertTree := (.advance 4 6 t141500)
theorem t102073_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,6,8,0,2] [] [] t102073 = true := by
  dsimp only [t102073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141500_ok]
  decide +kernel
def t102072 : CertTree := (.advance 4 6 t141499)
theorem t102072_ok : checkTreeNode 11 72 10 [4,1,0,8,7,3,6,0,0,2] [] [] t102072 = true := by
  dsimp only [t102072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141499_ok]
  decide +kernel
def t102071 : CertTree := (.advance 8 10 t141498)
theorem t102071_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,6,0,8,2] [] [] t102071 = true := by
  dsimp only [t102071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141498_ok]
  decide +kernel
def t102070 : CertTree := (.branch false t141494 [(2,t141495),(4,t141496),(8,t141497)])
theorem t102070_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,6,8,0,2] [] [] t102070 = true := by
  dsimp only [t102070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141494_ok,t141495_ok,t141496_ok,t141497_ok]
  decide +kernel
def t102069 : CertTree := (.branch false t141490 [(2,t141491),(7,t141492),(8,t141493)])
theorem t102069_ok : checkTreeNode 11 72 10 [4,1,0,7,8,3,6,0,0,2] [] [] t102069 = true := by
  dsimp only [t102069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141490_ok,t141491_ok,t141492_ok,t141493_ok]
  decide +kernel
def t102068 : CertTree := (.branch false t141485 [(3,t141486),(4,t141487),(7,t141488),(8,t141489)])
theorem t102068_ok : checkTreeNode 11 72 10 [4,1,7,0,0,3,6,0,0,2] [] [] t102068 = true := by
  dsimp only [t102068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141485_ok,t141486_ok,t141487_ok,t141488_ok,t141489_ok]
  decide +kernel
def t102067 : CertTree := (.advance 8 10 t141484)
theorem t102067_ok : checkTreeNode 11 72 10 [4,1,0,0,6,3,0,7,8,2] [] [] t102067 = true := by
  dsimp only [t102067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141484_ok]
  decide +kernel
def t102066 : CertTree := (.branch false t141480 [(2,t141481),(3,t141482),(8,t141483)])
theorem t102066_ok : checkTreeNode 11 72 10 [4,1,0,0,6,3,8,7,0,2] [] [] t102066 = true := by
  dsimp only [t102066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141480_ok,t141481_ok,t141482_ok,t141483_ok]
  decide +kernel
def t102065 : CertTree := (.branch false t141476 [(2,t141477),(6,t141478),(8,t141479)])
theorem t102065_ok : checkTreeNode 11 72 10 [4,1,0,8,6,3,0,7,0,2] [] [] t102065 = true := by
  dsimp only [t102065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141476_ok,t141477_ok,t141478_ok,t141479_ok]
  decide +kernel
def t102064 : CertTree := (.advance 5 7 t141475)
theorem t102064_ok : checkTreeNode 11 72 10 [4,1,0,0,6,3,7,8,0,2] [] [] t102064 = true := by
  dsimp only [t102064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141475_ok]
  decide +kernel
def t102063 : CertTree := (.advance 5 7 t141474)
theorem t102063_ok : checkTreeNode 11 72 10 [4,1,0,8,6,3,7,0,0,2] [] [] t102063 = true := by
  dsimp only [t102063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141474_ok]
  decide +kernel
def t102062 : CertTree := (.advance 8 10 t141473)
theorem t102062_ok : checkTreeNode 11 72 10 [4,1,0,7,6,3,0,0,8,2] [] [] t102062 = true := by
  dsimp only [t102062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141473_ok]
  decide +kernel
def t102061 : CertTree := (.branch false t141469 [(2,t141470),(6,t141471),(8,t141472)])
theorem t102061_ok : checkTreeNode 11 72 10 [4,1,0,7,6,3,0,8,0,2] [] [] t102061 = true := by
  dsimp only [t102061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141469_ok,t141470_ok,t141471_ok,t141472_ok]
  decide +kernel
def t102060 : CertTree := (.branch false t141465 [(2,t141466),(7,t141467),(8,t141468)])
theorem t102060_ok : checkTreeNode 11 72 10 [4,1,0,7,6,3,8,0,0,2] [] [] t102060 = true := by
  dsimp only [t102060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141465_ok,t141466_ok,t141467_ok,t141468_ok]
  decide +kernel
def t63074 : CertTree := (.dual 2 [(1,p 0x1a48e18c4),(1,p 0x2108)] [])
theorem t63074_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,8,6,7,2] [] [] t63074 = true := by
  decide +kernel
def t63073 : CertTree := (.advance 8 10 t102111)
theorem t63073_ok : checkTreeNode 11 72 9 [4,1,0,0,8,3,0,6,7,2] [] [] t63073 = true := by
  dsimp only [t63073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102111_ok]
  decide +kernel
def t63072 : CertTree := (.advance 8 10 t102110)
theorem t63072_ok : checkTreeNode 11 72 9 [4,1,0,8,0,3,0,6,7,2] [] [] t63072 = true := by
  dsimp only [t63072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102110_ok]
  decide +kernel
def t63071 : CertTree := (.conflictDup 1 3 8 10)
theorem t63071_ok : checkTreeNode 11 72 9 [4,1,8,0,0,3,0,6,7,2] [] [] t63071 = true := by
  decide +kernel
def t63070 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t63070_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,0,6,7,2] [8] [] t63070 = true := by
  decide +kernel
def t63069 : CertTree := (.conflictDup 5 7 8 10)
theorem t63069_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,7,6,8,2] [] [] t63069 = true := by
  decide +kernel
def t63068 : CertTree := (.branch false t102106 [(2,t102107),(3,t102108),(8,t102109)])
theorem t63068_ok : checkTreeNode 11 72 9 [4,1,0,0,8,3,7,6,0,2] [] [] t63068 = true := by
  dsimp only [t63068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102106_ok,t102107_ok,t102108_ok,t102109_ok]
  decide +kernel
def t63067 : CertTree := (.branch false t102102 [(2,t102103),(4,t102104),(8,t102105)])
theorem t63067_ok : checkTreeNode 11 72 9 [4,1,0,8,0,3,7,6,0,2] [] [] t63067 = true := by
  dsimp only [t63067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102102_ok,t102103_ok,t102104_ok,t102105_ok]
  decide +kernel
def t63066 : CertTree := (.conflictDup 0 3 6 8)
theorem t63066_ok : checkTreeNode 11 72 9 [4,1,8,0,0,3,7,6,0,2] [] [] t63066 = true := by
  decide +kernel
def t63065 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63065_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,7,6,0,2] [8] [] t63065 = true := by
  decide +kernel
def t63064 : CertTree := (.conflictDup 4 6 8 10)
theorem t63064_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,0,6,8,2] [] [] t63064 = true := by
  decide +kernel
def t63063 : CertTree := (.branch false t102098 [(2,t102099),(3,t102100),(8,t102101)])
theorem t63063_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,8,6,0,2] [] [] t63063 = true := by
  dsimp only [t63063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102098_ok,t102099_ok,t102100_ok,t102101_ok]
  decide +kernel
def t63062 : CertTree := (.branch false t102094 [(2,t102095),(6,t102096),(8,t102097)])
theorem t63062_ok : checkTreeNode 11 72 9 [4,1,0,8,7,3,0,6,0,2] [] [] t63062 = true := by
  dsimp only [t63062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102094_ok,t102095_ok,t102096_ok,t102097_ok]
  decide +kernel
def t63061 : CertTree := (.advance 1 3 t102093)
theorem t63061_ok : checkTreeNode 11 72 9 [4,1,8,0,7,3,0,6,0,2] [] [] t63061 = true := by
  dsimp only [t63061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102093_ok]
  decide +kernel
def t63060 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63060_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,0,6,0,2] [8] [] t63060 = true := by
  decide +kernel
def t63059 : CertTree := (.branch false t102089 [(2,t102090),(4,t102091),(6,t102092)])
theorem t63059_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,0,6,8,2] [] [] t63059 = true := by
  dsimp only [t63059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102089_ok,t102090_ok,t102091_ok,t102092_ok]
  decide +kernel
def t63058 : CertTree := (.branch false t102085 [(2,t102086),(4,t102087),(8,t102088)])
theorem t63058_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,8,6,0,2] [] [] t63058 = true := by
  dsimp only [t63058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102085_ok,t102086_ok,t102087_ok,t102088_ok]
  decide +kernel
def t63057 : CertTree := (.branch false t102081 [(2,t102082),(6,t102083),(8,t102084)])
theorem t63057_ok : checkTreeNode 11 72 9 [4,1,0,7,8,3,0,6,0,2] [] [] t63057 = true := by
  dsimp only [t63057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102081_ok,t102082_ok,t102083_ok,t102084_ok]
  decide +kernel
def t63056 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t63056_ok : checkTreeNode 11 72 9 [4,1,8,7,0,3,0,6,0,2] [] [] t63056 = true := by
  decide +kernel
def t63055 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63055_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,0,6,0,2] [8] [] t63055 = true := by
  decide +kernel
def t63054 : CertTree := (.branch false t102076 [(3,t102077),(4,t102078),(6,t102079),(8,t102080)])
theorem t63054_ok : checkTreeNode 11 72 9 [4,1,7,0,0,3,0,6,0,2] [] [] t63054 = true := by
  dsimp only [t63054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102076_ok,t102077_ok,t102078_ok,t102079_ok,t102080_ok]
  decide +kernel
def t63053 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t63053_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,6,7,8,2] [] [] t63053 = true := by
  decide +kernel
def t63052 : CertTree := (.advance 5 7 t102075)
theorem t63052_ok : checkTreeNode 11 72 9 [4,1,0,0,8,3,6,7,0,2] [] [] t63052 = true := by
  dsimp only [t63052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102075_ok]
  decide +kernel
def t63051 : CertTree := (.advance 5 7 t102074)
theorem t63051_ok : checkTreeNode 11 72 9 [4,1,0,8,0,3,6,7,0,2] [] [] t63051 = true := by
  dsimp only [t63051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102074_ok]
  decide +kernel
def t63050 : CertTree := (.conflictDup 0 3 6 8)
theorem t63050_ok : checkTreeNode 11 72 9 [4,1,8,0,0,3,6,7,0,2] [] [] t63050 = true := by
  decide +kernel
def t63049 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63049_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,6,7,0,2] [8] [] t63049 = true := by
  decide +kernel
def t63048 : CertTree := (.conflictDup 4 6 8 10)
theorem t63048_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,6,0,8,2] [] [] t63048 = true := by
  decide +kernel
def t63047 : CertTree := (.advance 5 7 t102073)
theorem t63047_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,6,8,0,2] [] [] t63047 = true := by
  dsimp only [t63047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102073_ok]
  decide +kernel
def t63046 : CertTree := (.advance 5 7 t102072)
theorem t63046_ok : checkTreeNode 11 72 9 [4,1,0,8,7,3,6,0,0,2] [] [] t63046 = true := by
  dsimp only [t63046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102072_ok]
  decide +kernel
def t63045 : CertTree := (.conflictDup 1 3 5 7)
theorem t63045_ok : checkTreeNode 11 72 9 [4,1,8,0,7,3,6,0,0,2] [] [] t63045 = true := by
  decide +kernel
def t63044 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t63044_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,6,0,0,2] [8] [] t63044 = true := by
  decide +kernel
def t63043 : CertTree := (.advance 5 7 t102071)
theorem t63043_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,6,0,8,2] [] [] t63043 = true := by
  dsimp only [t63043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102071_ok]
  decide +kernel
def t63042 : CertTree := (.advance 5 7 t102070)
theorem t63042_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,6,8,0,2] [] [] t63042 = true := by
  dsimp only [t63042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102070_ok]
  decide +kernel
def t63041 : CertTree := (.advance 5 7 t102069)
theorem t63041_ok : checkTreeNode 11 72 9 [4,1,0,7,8,3,6,0,0,2] [] [] t63041 = true := by
  dsimp only [t63041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102069_ok]
  decide +kernel
def t63040 : CertTree := (.conflictDup 1 3 5 7)
theorem t63040_ok : checkTreeNode 11 72 9 [4,1,8,7,0,3,6,0,0,2] [] [] t63040 = true := by
  decide +kernel
def t63039 : CertTree := (.dual 10001 [(263,p 0xaaa520e29062239483c718828c2),(1053,p 0xaaa4a0e25061e394824418820c2),(131,p 0x25290e18c4)] [])
theorem t63039_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,6,0,0,2] [8] [] t63039 = true := by
  decide +kernel
def t63038 : CertTree := (.advance 5 7 t102068)
theorem t63038_ok : checkTreeNode 11 72 9 [4,1,7,0,0,3,6,0,0,2] [] [] t63038 = true := by
  dsimp only [t63038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102068_ok]
  decide +kernel
def t63037 : CertTree := (.advance 4 6 t102067)
theorem t63037_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,0,7,8,2] [] [] t63037 = true := by
  dsimp only [t63037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102067_ok]
  decide +kernel
def t63036 : CertTree := (.advance 4 6 t102066)
theorem t63036_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,8,7,0,2] [] [] t63036 = true := by
  dsimp only [t63036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102066_ok]
  decide +kernel
def t63035 : CertTree := (.advance 4 6 t102065)
theorem t63035_ok : checkTreeNode 11 72 9 [4,1,0,8,6,3,0,7,0,2] [] [] t63035 = true := by
  dsimp only [t63035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102065_ok]
  decide +kernel
def t63034 : CertTree := (.conflictDup 1 3 4 6)
theorem t63034_ok : checkTreeNode 11 72 9 [4,1,8,0,6,3,0,7,0,2] [] [] t63034 = true := by
  decide +kernel
def t63033 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63033_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,0,7,0,2] [8] [] t63033 = true := by
  decide +kernel
def t63032 : CertTree := (.conflictDup 5 7 8 10)
theorem t63032_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,7,0,8,2] [] [] t63032 = true := by
  decide +kernel
def t63031 : CertTree := (.advance 4 6 t102064)
theorem t63031_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,7,8,0,2] [] [] t63031 = true := by
  dsimp only [t63031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102064_ok]
  decide +kernel
def t63030 : CertTree := (.advance 4 6 t102063)
theorem t63030_ok : checkTreeNode 11 72 9 [4,1,0,8,6,3,7,0,0,2] [] [] t63030 = true := by
  dsimp only [t63030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102063_ok]
  decide +kernel
def t63029 : CertTree := (.conflictDup 1 3 4 6)
theorem t63029_ok : checkTreeNode 11 72 9 [4,1,8,0,6,3,7,0,0,2] [] [] t63029 = true := by
  decide +kernel
def t63028 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t63028_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,7,0,0,2] [8] [] t63028 = true := by
  decide +kernel
def t63027 : CertTree := (.advance 4 6 t102062)
theorem t63027_ok : checkTreeNode 11 72 9 [4,1,0,7,6,3,0,0,8,2] [] [] t63027 = true := by
  dsimp only [t63027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102062_ok]
  decide +kernel
def t63026 : CertTree := (.advance 4 6 t102061)
theorem t63026_ok : checkTreeNode 11 72 9 [4,1,0,7,6,3,0,8,0,2] [] [] t63026 = true := by
  dsimp only [t63026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102061_ok]
  decide +kernel
def t63025 : CertTree := (.advance 4 6 t102060)
theorem t63025_ok : checkTreeNode 11 72 9 [4,1,0,7,6,3,8,0,0,2] [] [] t63025 = true := by
  dsimp only [t63025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102060_ok]
  decide +kernel
def t63024 : CertTree := (.conflictDup 1 3 4 6)
theorem t63024_ok : checkTreeNode 11 72 9 [4,1,8,7,6,3,0,0,0,2] [] [] t63024 = true := by
  decide +kernel
def t63023 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t63023_ok : checkTreeNode 11 72 9 [4,1,0,7,6,3,0,0,0,2] [8] [] t63023 = true := by
  decide +kernel
def t32186 : CertTree := (.branch false t63070 [(2,t63071),(3,t63072),(4,t63073),(6,t63074)])
theorem t32186_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,6,7,2] [] [] t32186 = true := by
  dsimp only [t32186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63070_ok,t63071_ok,t63072_ok,t63073_ok,t63074_ok]
  decide +kernel
def t32185 : CertTree := (.branch false t63065 [(2,t63066),(3,t63067),(4,t63068),(8,t63069)])
theorem t32185_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,7,6,0,2] [] [] t32185 = true := by
  dsimp only [t32185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63065_ok,t63066_ok,t63067_ok,t63068_ok,t63069_ok]
  decide +kernel
def t32184 : CertTree := (.branch false t63060 [(2,t63061),(3,t63062),(6,t63063),(8,t63064)])
theorem t32184_ok : checkTreeNode 11 72 8 [4,1,0,0,7,3,0,6,0,2] [] [] t32184 = true := by
  dsimp only [t32184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63060_ok,t63061_ok,t63062_ok,t63063_ok,t63064_ok]
  decide +kernel
def t32183 : CertTree := (.branch false t63055 [(2,t63056),(4,t63057),(6,t63058),(8,t63059)])
theorem t32183_ok : checkTreeNode 11 72 8 [4,1,0,7,0,3,0,6,0,2] [] [] t32183 = true := by
  dsimp only [t32183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63055_ok,t63056_ok,t63057_ok,t63058_ok,t63059_ok]
  decide +kernel
def t32182 : CertTree := (.advance 1 3 t63054)
theorem t32182_ok : checkTreeNode 11 72 8 [4,1,7,0,0,3,0,6,0,2] [] [] t32182 = true := by
  dsimp only [t32182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63054_ok]
  decide +kernel
def t32181 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t32181_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,6,0,2] [7] [] t32181 = true := by
  decide +kernel
def t32180 : CertTree := (.conflictDup 5 7 8 10)
theorem t32180_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,6,0,7,2] [] [] t32180 = true := by
  decide +kernel
def t32179 : CertTree := (.branch false t63049 [(2,t63050),(3,t63051),(4,t63052),(8,t63053)])
theorem t32179_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,6,7,0,2] [] [] t32179 = true := by
  dsimp only [t32179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63049_ok,t63050_ok,t63051_ok,t63052_ok,t63053_ok]
  decide +kernel
def t32178 : CertTree := (.branch false t63044 [(2,t63045),(3,t63046),(7,t63047),(8,t63048)])
theorem t32178_ok : checkTreeNode 11 72 8 [4,1,0,0,7,3,6,0,0,2] [] [] t32178 = true := by
  dsimp only [t32178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63044_ok,t63045_ok,t63046_ok,t63047_ok,t63048_ok]
  decide +kernel
def t32177 : CertTree := (.branch false t63039 [(2,t63040),(4,t63041),(7,t63042),(8,t63043)])
theorem t32177_ok : checkTreeNode 11 72 8 [4,1,0,7,0,3,6,0,0,2] [] [] t32177 = true := by
  dsimp only [t32177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63039_ok,t63040_ok,t63041_ok,t63042_ok,t63043_ok]
  decide +kernel
def t32176 : CertTree := (.advance 1 3 t63038)
theorem t32176_ok : checkTreeNode 11 72 8 [4,1,7,0,0,3,6,0,0,2] [] [] t32176 = true := by
  dsimp only [t32176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63038_ok]
  decide +kernel
def t32175 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t32175_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,6,0,0,2] [7] [] t32175 = true := by
  decide +kernel
def t32174 : CertTree := (.conflictDup 4 6 8 10)
theorem t32174_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,0,7,2] [] [] t32174 = true := by
  decide +kernel
def t32173 : CertTree := (.branch false t63033 [(2,t63034),(3,t63035),(6,t63036),(8,t63037)])
theorem t32173_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,7,0,2] [] [] t32173 = true := by
  dsimp only [t32173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63033_ok,t63034_ok,t63035_ok,t63036_ok,t63037_ok]
  decide +kernel
def t32172 : CertTree := (.branch false t63028 [(2,t63029),(3,t63030),(7,t63031),(8,t63032)])
theorem t32172_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,7,0,0,2] [] [] t32172 = true := by
  dsimp only [t32172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63028_ok,t63029_ok,t63030_ok,t63031_ok,t63032_ok]
  decide +kernel
def t32171 : CertTree := (.branch false t63023 [(2,t63024),(6,t63025),(7,t63026),(8,t63027)])
theorem t32171_ok : checkTreeNode 11 72 8 [4,1,0,7,6,3,0,0,0,2] [] [] t32171 = true := by
  dsimp only [t32171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63023_ok,t63024_ok,t63025_ok,t63026_ok,t63027_ok]
  decide +kernel
def t32170 : CertTree := (.dual 10004 [(556,p 0xaaa890730739468c41862082902),(3333,p 0x5513c73982108),(555,p 0x1544739c2108),(3334,p 0x4210)] [])
theorem t32170_ok : checkTreeNode 11 72 8 [4,1,7,0,6,3,0,0,0,2] [] [] t32170 = true := by
  decide +kernel
def t32169 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t32169_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,0,0,2] [7] [] t32169 = true := by
  decide +kernel
def t13556 : CertTree := (.branch false t32181 [(2,t32182),(3,t32183),(4,t32184),(6,t32185),(8,t32186)])
theorem t13556_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,6,0,2] [] [] t13556 = true := by
  dsimp only [t13556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32181_ok,t32182_ok,t32183_ok,t32184_ok,t32185_ok,t32186_ok]
  decide +kernel
def t13555 : CertTree := (.branch false t32175 [(2,t32176),(3,t32177),(4,t32178),(7,t32179),(8,t32180)])
theorem t13555_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,6,0,0,2] [] [] t13555 = true := by
  dsimp only [t13555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32175_ok,t32176_ok,t32177_ok,t32178_ok,t32179_ok,t32180_ok]
  decide +kernel
def t13554 : CertTree := (.branch false t32169 [(2,t32170),(3,t32171),(6,t32172),(7,t32173),(8,t32174)])
theorem t13554_ok : checkTreeNode 11 72 7 [4,1,0,0,6,3,0,0,0,2] [] [] t13554 = true := by
  dsimp only [t13554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32169_ok,t32170_ok,t32171_ok,t32172_ok,t32173_ok,t32174_ok]
  decide +kernel
end Pure11L72
