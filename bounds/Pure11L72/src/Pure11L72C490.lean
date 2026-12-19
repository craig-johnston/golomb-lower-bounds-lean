import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230441 : CertTree := (.conflictDup 0 3 6 10)
theorem t230441_ok : checkTreeNode 11 72 19 [1,6,18,3,5,12,10,4,9,2] [16] [] t230441 = true := by
  decide +kernel
def t230440 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230440_ok : checkTreeNode 11 72 19 [1,6,0,3,5,12,10,4,9,2] [18,16] [] t230440 = true := by
  decide +kernel
def t230061 : CertTree := (.branch false t230440 [(2,t230441)])
theorem t230061_ok : checkTreeNode 11 72 18 [1,6,0,3,5,12,10,4,9,2] [16] [] t230061 = true := by
  dsimp only [t230061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230440_ok,t230441_ok]
  decide +kernel
def t229141 : CertTree := (.conflictDup 1 4 6 10)
theorem t229141_ok : checkTreeNode 11 72 17 [1,6,16,3,5,12,10,4,9,2] [] [] t229141 = true := by
  decide +kernel
def t229140 : CertTree := (.advance 4 6 t230061)
theorem t229140_ok : checkTreeNode 11 72 17 [1,6,0,3,5,12,10,4,9,2] [16] [] t229140 = true := by
  dsimp only [t229140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230061_ok]
  decide +kernel
def t227006 : CertTree := (.branch false t229140 [(2,t229141)])
theorem t227006_ok : checkTreeNode 11 72 16 [1,6,0,3,5,12,10,4,9,2] [] [] t227006 = true := by
  dsimp only [t227006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229140_ok,t229141_ok]
  decide +kernel
def t227005 : CertTree := (.conflictDup 0 3 6 10)
theorem t227005_ok : checkTreeNode 11 72 16 [1,5,15,3,14,10,8,4,7,2] [] [] t227005 = true := by
  decide +kernel
def t227004 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t227004_ok : checkTreeNode 11 72 16 [1,5,0,3,14,10,8,4,7,2] [15] [] t227004 = true := by
  decide +kernel
def t222895 : CertTree := (.advance 7 10 t227006)
theorem t222895_ok : checkTreeNode 11 72 15 [1,6,0,3,5,12,10,4,9,2] [] [] t222895 = true := by
  dsimp only [t222895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227006_ok]
  decide +kernel
def t222894 : CertTree := (.branch false t227004 [(2,t227005)])
theorem t222894_ok : checkTreeNode 11 72 15 [1,5,0,3,14,10,8,4,7,2] [] [] t222894 = true := by
  dsimp only [t222894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227004_ok,t227005_ok]
  decide +kernel
def t222893 : CertTree := (.conflictDup 1 3 6 9)
theorem t222893_ok : checkTreeNode 11 72 15 [1,5,14,3,0,10,8,4,7,2] [] [] t222893 = true := by
  decide +kernel
def t222892 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t222892_ok : checkTreeNode 11 72 15 [1,5,0,3,0,10,8,4,7,2] [14] [] t222892 = true := by
  decide +kernel
def t222891 : CertTree := (.conflictDup 4 6 6 9)
theorem t222891_ok : checkTreeNode 11 72 15 [1,5,0,3,7,14,8,4,9,2] [] [] t222891 = true := by
  decide +kernel
def t222890 : CertTree := (.conflictDup 0 4 6 10)
theorem t222890_ok : checkTreeNode 11 72 15 [1,5,14,3,7,0,8,4,9,2] [] [] t222890 = true := by
  decide +kernel
def t222889 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t222889_ok : checkTreeNode 11 72 15 [1,5,0,3,7,0,8,4,9,2] [14] [] t222889 = true := by
  decide +kernel
def t213301 : CertTree := (.conflictDup 5 8 8 10)
theorem t213301_ok : checkTreeNode 11 72 14 [1,7,9,3,0,5,6,4,13,2] [] [] t213301 = true := by
  decide +kernel
def t213300 : CertTree := (.conflictDup 1 3 3 5)
theorem t213300_ok : checkTreeNode 11 72 14 [1,7,9,3,13,5,6,4,0,2] [] [] t213300 = true := by
  decide +kernel
def t213299 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t213299_ok : checkTreeNode 11 72 14 [1,7,9,3,0,5,6,4,0,2] [13] [] t213299 = true := by
  decide +kernel
def t213298 : CertTree := (.advance 6 8 t222895)
theorem t213298_ok : checkTreeNode 11 72 14 [1,6,0,3,5,12,10,4,9,2] [] [] t213298 = true := by
  dsimp only [t213298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222895_ok]
  decide +kernel
def t213297 : CertTree := (.branch false t222892 [(2,t222893),(4,t222894)])
theorem t213297_ok : checkTreeNode 11 72 14 [1,5,0,3,0,10,8,4,7,2] [] [] t213297 = true := by
  dsimp only [t213297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222892_ok,t222893_ok,t222894_ok]
  decide +kernel
def t213296 : CertTree := (.conflictDup 3 5 5 7)
theorem t213296_ok : checkTreeNode 11 72 14 [1,5,0,3,13,9,7,4,8,2] [] [] t213296 = true := by
  decide +kernel
def t213295 : CertTree := (.conflictDup 1 4 6 10)
theorem t213295_ok : checkTreeNode 11 72 14 [1,5,13,3,0,9,7,4,8,2] [] [] t213295 = true := by
  decide +kernel
def t213294 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t213294_ok : checkTreeNode 11 72 14 [1,5,0,3,0,9,7,4,8,2] [13] [] t213294 = true := by
  decide +kernel
def t213293 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t213293_ok : checkTreeNode 11 72 14 [1,5,0,3,8,7,13,4,10,2] [9] [] t213293 = true := by
  decide +kernel
def t213292 : CertTree := (.conflictDup 2 4 7 10)
theorem t213292_ok : checkTreeNode 11 72 14 [1,5,13,3,8,7,0,4,10,2] [9] [] t213292 = true := by
  decide +kernel
def t213291 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t213291_ok : checkTreeNode 11 72 14 [1,5,0,3,8,7,0,4,10,2] [13,9] [] t213291 = true := by
  decide +kernel
def t213290 : CertTree := (.branch false t222889 [(2,t222890),(5,t222891)])
theorem t213290_ok : checkTreeNode 11 72 14 [1,5,0,3,7,0,8,4,9,2] [] [] t213290 = true := by
  dsimp only [t213290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222889_ok,t222890_ok,t222891_ok]
  decide +kernel
def t194377 : CertTree := (.branch false t213299 [(4,t213300),(8,t213301)])
theorem t194377_ok : checkTreeNode 11 72 13 [1,7,9,3,0,5,6,4,0,2] [] [] t194377 = true := by
  dsimp only [t194377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213299_ok,t213300_ok,t213301_ok]
  decide +kernel
def t194376 : CertTree := (.conflictDup 4 6 6 9)
theorem t194376_ok : checkTreeNode 11 72 13 [1,0,0,3,5,12,6,4,7,2] [] [] t194376 = true := by
  decide +kernel
def t194375 : CertTree := (.dual 4 [(1,p 0xf18c50a1082),(1,p 0x18c60a1082)] [])
theorem t194375_ok : checkTreeNode 11 72 13 [1,0,12,3,5,0,6,4,7,2] [] [] t194375 = true := by
  decide +kernel
def t194374 : CertTree := (.conflictDup 0 2 7 10)
theorem t194374_ok : checkTreeNode 11 72 13 [1,12,0,3,5,0,6,4,7,2] [] [] t194374 = true := by
  decide +kernel
def t194373 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t194373_ok : checkTreeNode 11 72 13 [1,0,0,3,5,0,6,4,7,2] [12] [] t194373 = true := by
  decide +kernel
def t194372 : CertTree := (.advance 7 9 t213298)
theorem t194372_ok : checkTreeNode 11 72 13 [1,6,0,3,5,12,10,4,9,2] [] [] t194372 = true := by
  dsimp only [t194372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213298_ok]
  decide +kernel
def t194371 : CertTree := (.conflictDup 2 4 7 10)
theorem t194371_ok : checkTreeNode 11 72 13 [1,6,12,3,5,0,10,4,9,2] [] [] t194371 = true := by
  decide +kernel
def t194370 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t194370_ok : checkTreeNode 11 72 13 [1,6,0,3,5,0,10,4,9,2] [12] [] t194370 = true := by
  decide +kernel
def t194369 : CertTree := (.conflictDup 3 6 6 9)
theorem t194369_ok : checkTreeNode 11 72 13 [1,0,5,3,12,6,10,4,7,2] [] [] t194369 = true := by
  decide +kernel
def t194368 : CertTree := (.conflictDup 0 2 7 10)
theorem t194368_ok : checkTreeNode 11 72 13 [1,12,5,3,0,6,10,4,7,2] [] [] t194368 = true := by
  decide +kernel
def t194367 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194367_ok : checkTreeNode 11 72 13 [1,0,5,3,0,6,10,4,7,2] [12] [] t194367 = true := by
  decide +kernel
def t194366 : CertTree := (.advance 7 10 t213297)
theorem t194366_ok : checkTreeNode 11 72 13 [1,5,0,3,0,10,8,4,7,2] [] [] t194366 = true := by
  dsimp only [t194366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213297_ok]
  decide +kernel
def t194365 : CertTree := (.conflictDup 3 6 6 10)
theorem t194365_ok : checkTreeNode 11 72 13 [1,5,0,3,12,8,10,4,7,2] [] [] t194365 = true := by
  decide +kernel
def t194364 : CertTree := (.conflictDup 0 4 6 9)
theorem t194364_ok : checkTreeNode 11 72 13 [1,5,12,3,0,8,10,4,7,2] [] [] t194364 = true := by
  decide +kernel
def t194363 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t194363_ok : checkTreeNode 11 72 13 [1,5,0,3,0,8,10,4,7,2] [12] [] t194363 = true := by
  decide +kernel
def t194362 : CertTree := (.branch false t213294 [(2,t213295),(4,t213296)])
theorem t194362_ok : checkTreeNode 11 72 13 [1,5,0,3,0,9,7,4,8,2] [] [] t194362 = true := by
  dsimp only [t194362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213294_ok,t213295_ok,t213296_ok]
  decide +kernel
def t194361 : CertTree := (.branch false t213291 [(2,t213292),(6,t213293)])
theorem t194361_ok : checkTreeNode 11 72 13 [1,5,0,3,8,7,0,4,10,2] [9] [] t194361 = true := by
  dsimp only [t194361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213291_ok,t213292_ok,t213293_ok]
  decide +kernel
def t194360 : CertTree := (.advance 7 9 t213290)
theorem t194360_ok : checkTreeNode 11 72 13 [1,5,0,3,7,0,8,4,9,2] [] [] t194360 = true := by
  dsimp only [t194360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213290_ok]
  decide +kernel
def t165503 : CertTree := (.advance 2 4 t194377)
theorem t165503_ok : checkTreeNode 11 72 12 [1,7,9,3,0,5,6,4,0,2] [] [] t165503 = true := by
  dsimp only [t165503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194377_ok]
  decide +kernel
def t165502 : CertTree := (.branch false t194373 [(1,t194374),(2,t194375),(5,t194376)])
theorem t165502_ok : checkTreeNode 11 72 12 [1,0,0,3,5,0,6,4,7,2] [] [] t165502 = true := by
  dsimp only [t165502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194373_ok,t194374_ok,t194375_ok,t194376_ok]
  decide +kernel
def t165501 : CertTree := (.branch false t194370 [(2,t194371),(5,t194372)])
theorem t165501_ok : checkTreeNode 11 72 12 [1,6,0,3,5,0,10,4,9,2] [] [] t165501 = true := by
  dsimp only [t165501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194370_ok,t194371_ok,t194372_ok]
  decide +kernel
def t165500 : CertTree := (.conflictDup 4 6 7 10)
theorem t165500_ok : checkTreeNode 11 72 12 [1,6,0,3,5,11,9,4,10,2] [] [] t165500 = true := by
  decide +kernel
def t165499 : CertTree := (.conflictDup 2 4 7 9)
theorem t165499_ok : checkTreeNode 11 72 12 [1,6,11,3,5,0,9,4,10,2] [] [] t165499 = true := by
  decide +kernel
def t165498 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t165498_ok : checkTreeNode 11 72 12 [1,6,0,3,5,0,9,4,10,2] [11] [] t165498 = true := by
  decide +kernel
def t165497 : CertTree := (.conflictDup 6 8 8 10)
theorem t165497_ok : checkTreeNode 11 72 12 [1,6,0,3,5,10,9,4,11,2] [] [] t165497 = true := by
  decide +kernel
def t165496 : CertTree := (.conflictDup 2 5 5 7)
theorem t165496_ok : checkTreeNode 11 72 12 [1,6,11,3,5,10,9,4,0,2] [] [] t165496 = true := by
  decide +kernel
def t165495 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165495_ok : checkTreeNode 11 72 12 [1,6,0,3,5,10,9,4,0,2] [11] [] t165495 = true := by
  decide +kernel
def t165494 : CertTree := (.branch false t194367 [(1,t194368),(4,t194369)])
theorem t165494_ok : checkTreeNode 11 72 12 [1,0,5,3,0,6,10,4,7,2] [] [] t165494 = true := by
  dsimp only [t165494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194367_ok,t194368_ok,t194369_ok]
  decide +kernel
def t165493 : CertTree := (.advance 6 8 t194366)
theorem t165493_ok : checkTreeNode 11 72 12 [1,5,0,3,0,10,8,4,7,2] [] [] t165493 = true := by
  dsimp only [t165493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194366_ok]
  decide +kernel
def t165492 : CertTree := (.branch false t194363 [(2,t194364),(4,t194365)])
theorem t165492_ok : checkTreeNode 11 72 12 [1,5,0,3,0,8,10,4,7,2] [] [] t165492 = true := by
  dsimp only [t165492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194363_ok,t194364_ok,t194365_ok]
  decide +kernel
def t165491 : CertTree := (.advance 7 9 t194362)
theorem t165491_ok : checkTreeNode 11 72 12 [1,5,0,3,0,9,7,4,8,2] [] [] t165491 = true := by
  dsimp only [t165491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194362_ok]
  decide +kernel
def t165490 : CertTree := (.conflictDup 3 5 7 10)
theorem t165490_ok : checkTreeNode 11 72 12 [1,5,0,3,11,7,9,4,8,2] [] [] t165490 = true := by
  decide +kernel
def t165489 : CertTree := (.conflictDup 2 4 7 10)
theorem t165489_ok : checkTreeNode 11 72 12 [1,5,11,3,0,7,9,4,8,2] [] [] t165489 = true := by
  decide +kernel
def t165488 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t165488_ok : checkTreeNode 11 72 12 [1,5,0,3,0,7,9,4,8,2] [11] [] t165488 = true := by
  decide +kernel
def t165487 : CertTree := (.advance 8 10 t194361)
theorem t165487_ok : checkTreeNode 11 72 12 [1,5,0,3,8,7,0,4,10,2] [9] [] t165487 = true := by
  dsimp only [t165487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194361_ok]
  decide +kernel
def t165486 : CertTree := (.advance 6 8 t194360)
theorem t165486_ok : checkTreeNode 11 72 12 [1,5,0,3,7,0,8,4,9,2] [] [] t165486 = true := by
  dsimp only [t165486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194360_ok]
  decide +kernel
def t165485 : CertTree := (.conflictDup 5 7 7 10)
theorem t165485_ok : checkTreeNode 11 72 12 [1,5,0,3,7,9,8,4,11,2] [] [] t165485 = true := by
  decide +kernel
def t165484 : CertTree := (.conflictDup 2 5 5 8)
theorem t165484_ok : checkTreeNode 11 72 12 [1,5,11,3,7,9,8,4,0,2] [] [] t165484 = true := by
  decide +kernel
def t165483 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165483_ok : checkTreeNode 11 72 12 [1,5,0,3,7,9,8,4,0,2] [11] [] t165483 = true := by
  decide +kernel
def t165482 : CertTree := (.conflictDup 6 8 8 10)
theorem t165482_ok : checkTreeNode 11 72 12 [1,5,0,3,7,8,9,4,11,2] [] [] t165482 = true := by
  decide +kernel
def t165481 : CertTree := (.conflictDup 2 5 5 8)
theorem t165481_ok : checkTreeNode 11 72 12 [1,5,11,3,7,8,9,4,0,2] [] [] t165481 = true := by
  decide +kernel
def t165480 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165480_ok : checkTreeNode 11 72 12 [1,5,0,3,7,8,9,4,0,2] [11] [] t165480 = true := by
  decide +kernel
def t128946 : CertTree := (.advance 5 7 t165503)
theorem t128946_ok : checkTreeNode 11 72 11 [1,7,9,3,0,5,6,4,0,2] [] [] t128946 = true := by
  dsimp only [t128946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165503_ok]
  decide +kernel
def t128945 : CertTree := (.conflictDup 3 6 7 9)
theorem t128945_ok : checkTreeNode 11 72 11 [1,7,0,3,6,5,0,4,10,2] [] [] t128945 = true := by
  decide +kernel
def t128944 : CertTree := (.conflictDup 3 6 6 8)
theorem t128944_ok : checkTreeNode 11 72 11 [1,7,0,3,6,5,10,4,0,2] [] [] t128944 = true := by
  decide +kernel
def t128943 : CertTree := (.dual 20 [(2,p 0x54a4a0890730839439c8),(3,p 0x1529281e39cc)] [])
theorem t128943_ok : checkTreeNode 11 72 11 [1,7,10,3,6,5,0,4,0,2] [] [] t128943 = true := by
  decide +kernel
def t128942 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t128942_ok : checkTreeNode 11 72 11 [1,7,0,3,6,5,0,4,0,2] [10] [] t128942 = true := by
  decide +kernel
def t128941 : CertTree := (.advance 7 9 t165502)
theorem t128941_ok : checkTreeNode 11 72 11 [1,0,0,3,5,0,6,4,7,2] [] [] t128941 = true := by
  dsimp only [t128941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165502_ok]
  decide +kernel
def t128940 : CertTree := (.conflictDup 2 5 7 9)
theorem t128940_ok : checkTreeNode 11 72 11 [1,0,6,3,5,0,7,4,10,2] [] [] t128940 = true := by
  decide +kernel
def t128939 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t128939_ok : checkTreeNode 11 72 11 [1,0,6,3,5,10,7,4,0,2] [] [] t128939 = true := by
  decide +kernel
def t128938 : CertTree := (.conflictDup 0 2 6 8)
theorem t128938_ok : checkTreeNode 11 72 11 [1,10,6,3,5,0,7,4,0,2] [] [] t128938 = true := by
  decide +kernel
def t128937 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t128937_ok : checkTreeNode 11 72 11 [1,0,6,3,5,0,7,4,0,2] [10] [] t128937 = true := by
  decide +kernel
def t128936 : CertTree := (.conflictDup 4 6 8 10)
theorem t128936_ok : checkTreeNode 11 72 11 [1,0,6,3,5,7,0,4,10,2] [] [] t128936 = true := by
  decide +kernel
def t128935 : CertTree := (.conflictDup 2 5 6 8)
theorem t128935_ok : checkTreeNode 11 72 11 [1,0,6,3,5,7,10,4,0,2] [] [] t128935 = true := by
  decide +kernel
def t128934 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t128934_ok : checkTreeNode 11 72 11 [1,10,6,3,5,7,0,4,0,2] [] [] t128934 = true := by
  decide +kernel
def t128933 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t128933_ok : checkTreeNode 11 72 11 [1,0,6,3,5,7,0,4,0,2] [10] [] t128933 = true := by
  decide +kernel
def t128932 : CertTree := (.advance 8 10 t165501)
theorem t128932_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,10,4,9,2] [] [] t128932 = true := by
  dsimp only [t128932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165501_ok]
  decide +kernel
def t128931 : CertTree := (.conflictDup 4 6 7 10)
theorem t128931_ok : checkTreeNode 11 72 11 [1,6,0,3,5,10,0,4,9,2] [] [] t128931 = true := by
  decide +kernel
def t128930 : CertTree := (.conflictDup 2 4 7 9)
theorem t128930_ok : checkTreeNode 11 72 11 [1,6,10,3,5,0,0,4,9,2] [] [] t128930 = true := by
  decide +kernel
def t128929 : CertTree := (.dual 16 [(1,p 0x153c731431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t128929_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,0,4,9,2] [10] [] t128929 = true := by
  decide +kernel
def t128928 : CertTree := (.branch false t165498 [(2,t165499),(5,t165500)])
theorem t128928_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,9,4,10,2] [] [] t128928 = true := by
  dsimp only [t128928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165498_ok,t165499_ok,t165500_ok]
  decide +kernel
def t128927 : CertTree := (.branch false t165495 [(2,t165496),(8,t165497)])
theorem t128927_ok : checkTreeNode 11 72 11 [1,6,0,3,5,10,9,4,0,2] [] [] t128927 = true := by
  dsimp only [t128927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165495_ok,t165496_ok,t165497_ok]
  decide +kernel
def t128926 : CertTree := (.conflictDup 2 4 6 8)
theorem t128926_ok : checkTreeNode 11 72 11 [1,6,10,3,5,0,9,4,0,2] [] [] t128926 = true := by
  decide +kernel
def t128925 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t128925_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,9,4,0,2] [10] [] t128925 = true := by
  decide +kernel
def t128924 : CertTree := (.conflictDup 4 6 7 9)
theorem t128924_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,0,4,10,2] [] [] t128924 = true := by
  decide +kernel
def t128923 : CertTree := (.conflictDup 4 6 6 8)
theorem t128923_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,10,4,0,2] [] [] t128923 = true := by
  decide +kernel
def t128922 : CertTree := (.conflictDup 0 3 3 6)
theorem t128922_ok : checkTreeNode 11 72 11 [1,6,10,3,5,9,0,4,0,2] [] [] t128922 = true := by
  decide +kernel
def t128921 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t128921_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,0,4,0,2] [10] [] t128921 = true := by
  decide +kernel
def t128920 : CertTree := (.advance 7 9 t165494)
theorem t128920_ok : checkTreeNode 11 72 11 [1,0,5,3,0,6,10,4,7,2] [] [] t128920 = true := by
  dsimp only [t128920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165494_ok]
  decide +kernel
def t128919 : CertTree := (.conflictDup 3 5 7 10)
theorem t128919_ok : checkTreeNode 11 72 11 [1,0,5,3,10,6,0,4,7,2] [] [] t128919 = true := by
  decide +kernel
def t128918 : CertTree := (.conflictDup 0 2 7 9)
theorem t128918_ok : checkTreeNode 11 72 11 [1,10,5,3,0,6,0,4,7,2] [] [] t128918 = true := by
  decide +kernel
def t128917 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128917_ok : checkTreeNode 11 72 11 [1,0,5,3,0,6,0,4,7,2] [10] [] t128917 = true := by
  decide +kernel
def t128916 : CertTree := (.conflictDup 2 5 7 9)
theorem t128916_ok : checkTreeNode 11 72 11 [1,0,5,3,6,0,7,4,10,2] [] [] t128916 = true := by
  decide +kernel
def t128915 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t128915_ok : checkTreeNode 11 72 11 [1,0,5,3,6,10,7,4,0,2] [] [] t128915 = true := by
  decide +kernel
def t128914 : CertTree := (.conflictDup 0 2 6 8)
theorem t128914_ok : checkTreeNode 11 72 11 [1,10,5,3,6,0,7,4,0,2] [] [] t128914 = true := by
  decide +kernel
def t128913 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t128913_ok : checkTreeNode 11 72 11 [1,0,5,3,6,0,7,4,0,2] [10] [] t128913 = true := by
  decide +kernel
def t128912 : CertTree := (.conflictDup 3 6 7 10)
theorem t128912_ok : checkTreeNode 11 72 11 [1,0,5,3,6,7,0,4,10,2] [] [] t128912 = true := by
  decide +kernel
def t128911 : CertTree := (.conflictDup 2 5 6 8)
theorem t128911_ok : checkTreeNode 11 72 11 [1,0,5,3,6,7,10,4,0,2] [] [] t128911 = true := by
  decide +kernel
def t128910 : CertTree := (.conflictDup 0 3 3 6)
theorem t128910_ok : checkTreeNode 11 72 11 [1,10,5,3,6,7,0,4,0,2] [] [] t128910 = true := by
  decide +kernel
def t128909 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t128909_ok : checkTreeNode 11 72 11 [1,0,5,3,6,7,0,4,0,2] [10] [] t128909 = true := by
  decide +kernel
def t128908 : CertTree := (.advance 7 9 t165493)
theorem t128908_ok : checkTreeNode 11 72 11 [1,5,0,3,0,10,8,4,7,2] [] [] t128908 = true := by
  dsimp only [t128908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165493_ok]
  decide +kernel
def t128907 : CertTree := (.conflictDup 3 5 7 10)
theorem t128907_ok : checkTreeNode 11 72 11 [1,5,0,3,10,0,8,4,7,2] [] [] t128907 = true := by
  decide +kernel
def t128906 : CertTree := (.conflictDup 2 4 7 10)
theorem t128906_ok : checkTreeNode 11 72 11 [1,5,10,3,0,0,8,4,7,2] [] [] t128906 = true := by
  decide +kernel
def t128905 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t128905_ok : checkTreeNode 11 72 11 [1,5,0,3,0,0,8,4,7,2] [10] [] t128905 = true := by
  decide +kernel
def t128904 : CertTree := (.advance 7 9 t165492)
theorem t128904_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,10,4,7,2] [] [] t128904 = true := by
  dsimp only [t128904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165492_ok]
  decide +kernel
def t128903 : CertTree := (.conflictDup 3 5 7 10)
theorem t128903_ok : checkTreeNode 11 72 11 [1,5,0,3,10,8,0,4,7,2] [] [] t128903 = true := by
  decide +kernel
def t128902 : CertTree := (.conflictDup 2 4 7 10)
theorem t128902_ok : checkTreeNode 11 72 11 [1,5,10,3,0,8,0,4,7,2] [] [] t128902 = true := by
  decide +kernel
def t128901 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t128901_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,0,4,7,2] [10] [] t128901 = true := by
  decide +kernel
def t128900 : CertTree := (.advance 6 8 t165491)
theorem t128900_ok : checkTreeNode 11 72 11 [1,5,0,3,0,9,7,4,8,2] [] [] t128900 = true := by
  dsimp only [t128900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165491_ok]
  decide +kernel
def t128899 : CertTree := (.conflictDup 3 5 8 10)
theorem t128899_ok : checkTreeNode 11 72 11 [1,5,0,3,9,8,7,4,10,2] [] [] t128899 = true := by
  decide +kernel
def t128898 : CertTree := (.conflictDup 0 4 5 8)
theorem t128898_ok : checkTreeNode 11 72 11 [1,5,10,3,9,8,7,4,0,2] [] [] t128898 = true := by
  decide +kernel
def t128897 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128897_ok : checkTreeNode 11 72 11 [1,5,0,3,9,8,7,4,0,2] [10] [] t128897 = true := by
  decide +kernel
def t128896 : CertTree := (.branch false t165488 [(2,t165489),(4,t165490)])
theorem t128896_ok : checkTreeNode 11 72 11 [1,5,0,3,0,7,9,4,8,2] [] [] t128896 = true := by
  dsimp only [t128896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165488_ok,t165489_ok,t165490_ok]
  decide +kernel
def t128895 : CertTree := (.conflictDup 5 7 7 10)
theorem t128895_ok : checkTreeNode 11 72 11 [1,5,0,3,8,7,9,4,10,2] [] [] t128895 = true := by
  decide +kernel
def t128894 : CertTree := (.conflictDup 2 4 6 8)
theorem t128894_ok : checkTreeNode 11 72 11 [1,5,10,3,8,7,9,4,0,2] [] [] t128894 = true := by
  decide +kernel
def t128893 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128893_ok : checkTreeNode 11 72 11 [1,5,0,3,8,7,9,4,0,2] [10] [] t128893 = true := by
  decide +kernel
def t128892 : CertTree := (.advance 3 5 t165487)
theorem t128892_ok : checkTreeNode 11 72 11 [1,5,0,3,8,7,0,4,10,2] [9] [] t128892 = true := by
  dsimp only [t128892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165487_ok]
  decide +kernel
def t128891 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128891_ok : checkTreeNode 11 72 11 [1,5,0,3,8,7,10,4,0,2] [9] [] t128891 = true := by
  decide +kernel
def t128890 : CertTree := (.conflictDup 1 3 4 6)
theorem t128890_ok : checkTreeNode 11 72 11 [1,5,10,3,8,7,0,4,0,2] [9] [] t128890 = true := by
  decide +kernel
def t128889 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t128889_ok : checkTreeNode 11 72 11 [1,5,0,3,8,7,0,4,0,2] [10,9] [] t128889 = true := by
  decide +kernel
def t128888 : CertTree := (.conflictDup 3 5 8 10)
theorem t128888_ok : checkTreeNode 11 72 11 [1,5,0,3,9,7,0,4,10,2] [8] [] t128888 = true := by
  decide +kernel
def t128887 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128887_ok : checkTreeNode 11 72 11 [1,5,0,3,9,7,10,4,0,2] [8] [] t128887 = true := by
  decide +kernel
def t128886 : CertTree := (.conflictDup 0 3 4 6)
theorem t128886_ok : checkTreeNode 11 72 11 [1,5,10,3,9,7,0,4,0,2] [8] [] t128886 = true := by
  decide +kernel
def t128885 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t128885_ok : checkTreeNode 11 72 11 [1,5,0,3,9,7,0,4,0,2] [10,8] [] t128885 = true := by
  decide +kernel
def t128884 : CertTree := (.advance 8 10 t165486)
theorem t128884_ok : checkTreeNode 11 72 11 [1,5,0,3,7,0,8,4,9,2] [] [] t128884 = true := by
  dsimp only [t128884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165486_ok]
  decide +kernel
def t128883 : CertTree := (.branch false t165483 [(2,t165484),(8,t165485)])
theorem t128883_ok : checkTreeNode 11 72 11 [1,5,0,3,7,9,8,4,0,2] [] [] t128883 = true := by
  dsimp only [t128883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165483_ok,t165484_ok,t165485_ok]
  decide +kernel
def t128882 : CertTree := (.branch false t165480 [(2,t165481),(8,t165482)])
theorem t128882_ok : checkTreeNode 11 72 11 [1,5,0,3,7,8,9,4,0,2] [] [] t128882 = true := by
  dsimp only [t128882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165480_ok,t165481_ok,t165482_ok]
  decide +kernel
def t89445 : CertTree := (.conflictDup 5 7 8 10)
theorem t89445_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,6,4,9,2] [] [] t89445 = true := by
  decide +kernel
def t89444 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e2c418820c2),(714,p 0x5252)] [])
theorem t89444_ok : checkTreeNode 11 72 10 [1,7,0,3,9,5,6,4,0,2] [] [] t89444 = true := by
  decide +kernel
def t89443 : CertTree := (.advance 6 8 t128946)
theorem t89443_ok : checkTreeNode 11 72 10 [1,7,9,3,0,5,6,4,0,2] [] [] t89443 = true := by
  dsimp only [t89443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128946_ok]
  decide +kernel
def t89442 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t89442_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,6,4,0,2] [9] [] t89442 = true := by
  decide +kernel
def t89441 : CertTree := (.branch false t128942 [(2,t128943),(6,t128944),(8,t128945)])
theorem t89441_ok : checkTreeNode 11 72 10 [1,7,0,3,6,5,0,4,0,2] [] [] t89441 = true := by
  dsimp only [t89441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128942_ok,t128943_ok,t128944_ok,t128945_ok]
  decide +kernel
def t89440 : CertTree := (.conflictDup 5 7 7 10)
theorem t89440_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,9,4,8,2] [] [] t89440 = true := by
  decide +kernel
def t89439 : CertTree := (.conflictDup 4 6 7 10)
theorem t89439_ok : checkTreeNode 11 72 10 [1,6,0,3,9,5,0,4,8,2] [] [] t89439 = true := by
  decide +kernel
def t89438 : CertTree := (.conflictDup 2 4 7 9)
theorem t89438_ok : checkTreeNode 11 72 10 [1,6,9,3,0,5,0,4,8,2] [] [] t89438 = true := by
  decide +kernel
def t89437 : CertTree := (.dual 16 [(1,p 0x1520e61a314824418820c2),(1,p 0x1120e61a314824418820c2),(2,p 0x2239cc34629020c6)] [])
theorem t89437_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,0,4,8,2] [9] [] t89437 = true := by
  decide +kernel
def t89436 : CertTree := (.conflictDup 5 7 7 9)
theorem t89436_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,8,4,9,2] [] [] t89436 = true := by
  decide +kernel
def t89435 : CertTree := (.conflictDup 3 5 6 8)
theorem t89435_ok : checkTreeNode 11 72 10 [1,6,0,3,9,5,8,4,0,2] [] [] t89435 = true := by
  decide +kernel
def t89434 : CertTree := (.conflictDup 2 4 6 8)
theorem t89434_ok : checkTreeNode 11 72 10 [1,6,9,3,0,5,8,4,0,2] [] [] t89434 = true := by
  decide +kernel
def t89433 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t89433_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,8,4,0,2] [9] [] t89433 = true := by
  decide +kernel
def t89432 : CertTree := (.conflictDup 3 5 8 10)
theorem t89432_ok : checkTreeNode 11 72 10 [1,6,0,3,8,5,0,4,9,2] [] [] t89432 = true := by
  decide +kernel
def t89431 : CertTree := (.conflictDup 4 6 6 8)
theorem t89431_ok : checkTreeNode 11 72 10 [1,6,0,3,8,5,9,4,0,2] [] [] t89431 = true := by
  decide +kernel
def t89430 : CertTree := (.conflictDup 0 3 3 6)
theorem t89430_ok : checkTreeNode 11 72 10 [1,6,9,3,8,5,0,4,0,2] [] [] t89430 = true := by
  decide +kernel
def t89429 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(1667,p 0x5252)] [])
theorem t89429_ok : checkTreeNode 11 72 10 [1,6,0,3,8,5,0,4,0,2] [9] [] t89429 = true := by
  decide +kernel
def t89428 : CertTree := (.conflictDup 2 4 8 10)
theorem t89428_ok : checkTreeNode 11 72 10 [1,6,8,3,0,5,0,4,9,2] [] [] t89428 = true := by
  decide +kernel
def t89427 : CertTree := (.conflictDup 0 4 5 8)
theorem t89427_ok : checkTreeNode 11 72 10 [1,6,8,3,0,5,9,4,0,2] [] [] t89427 = true := by
  decide +kernel
def t89426 : CertTree := (.conflictDup 1 3 4 6)
theorem t89426_ok : checkTreeNode 11 72 10 [1,6,8,3,9,5,0,4,0,2] [] [] t89426 = true := by
  decide +kernel
def t89425 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t89425_ok : checkTreeNode 11 72 10 [1,6,8,3,0,5,0,4,0,2] [9] [] t89425 = true := by
  decide +kernel
def t89424 : CertTree := (.advance 6 8 t128941)
theorem t89424_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,6,4,7,2] [] [] t89424 = true := by
  dsimp only [t89424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128941_ok]
  decide +kernel
def t89423 : CertTree := (.conflictDup 4 6 8 10)
theorem t89423_ok : checkTreeNode 11 72 10 [1,0,7,3,5,6,0,4,9,2] [] [] t89423 = true := by
  decide +kernel
def t89422 : CertTree := (.conflictDup 2 5 5 7)
theorem t89422_ok : checkTreeNode 11 72 10 [1,0,7,3,5,6,9,4,0,2] [] [] t89422 = true := by
  decide +kernel
def t89421 : CertTree := (.conflictDup 0 2 2 4)
theorem t89421_ok : checkTreeNode 11 72 10 [1,9,7,3,5,6,0,4,0,2] [] [] t89421 = true := by
  decide +kernel
def t89420 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t89420_ok : checkTreeNode 11 72 10 [1,0,7,3,5,6,0,4,0,2] [9] [] t89420 = true := by
  decide +kernel
def t89419 : CertTree := (.branch false t128937 [(1,t128938),(5,t128939),(8,t128940)])
theorem t89419_ok : checkTreeNode 11 72 10 [1,0,6,3,5,0,7,4,0,2] [] [] t89419 = true := by
  dsimp only [t89419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128937_ok,t128938_ok,t128939_ok,t128940_ok]
  decide +kernel
def t89418 : CertTree := (.branch false t128933 [(1,t128934),(6,t128935),(8,t128936)])
theorem t89418_ok : checkTreeNode 11 72 10 [1,0,6,3,5,7,0,4,0,2] [] [] t89418 = true := by
  dsimp only [t89418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128933_ok,t128934_ok,t128935_ok,t128936_ok]
  decide +kernel
def t89417 : CertTree := (.branch false t128929 [(2,t128930),(5,t128931),(6,t128932)])
theorem t89417_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,0,4,9,2] [] [] t89417 = true := by
  dsimp only [t89417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128929_ok,t128930_ok,t128931_ok,t128932_ok]
  decide +kernel
def t89416 : CertTree := (.branch false t128925 [(2,t128926),(5,t128927),(8,t128928)])
theorem t89416_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,9,4,0,2] [] [] t89416 = true := by
  dsimp only [t89416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128925_ok,t128926_ok,t128927_ok,t128928_ok]
  decide +kernel
def t89415 : CertTree := (.branch false t128921 [(2,t128922),(6,t128923),(8,t128924)])
theorem t89415_ok : checkTreeNode 11 72 10 [1,6,0,3,5,9,0,4,0,2] [] [] t89415 = true := by
  dsimp only [t89415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128921_ok,t128922_ok,t128923_ok,t128924_ok]
  decide +kernel
def t89414 : CertTree := (.dual 10000 [(588,p 0x1529282a88e62863103186),(588,p 0xa9494154473143188),(589,p 0xa9494113c63143188)] [])
theorem t89414_ok : checkTreeNode 11 72 10 [1,6,9,3,5,0,0,4,0,2] [] [] t89414 = true := by
  decide +kernel
def t89413 : CertTree := (.dual 10 [(1,p 0xa949415448314398834518828c2),(1,p 0x29291e318c)] [])
theorem t89413_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,0,4,0,2] [9] [] t89413 = true := by
  decide +kernel
def t89412 : CertTree := (.conflictDup 5 7 7 9)
theorem t89412_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,6,4,9,2] [] [] t89412 = true := by
  decide +kernel
def t89411 : CertTree := (.conflictDup 2 5 5 8)
theorem t89411_ok : checkTreeNode 11 72 10 [1,0,5,3,9,7,6,4,0,2] [] [] t89411 = true := by
  decide +kernel
def t89410 : CertTree := (.conflictDup 0 2 6 8)
theorem t89410_ok : checkTreeNode 11 72 10 [1,9,5,3,0,7,6,4,0,2] [] [] t89410 = true := by
  decide +kernel
def t89409 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89409_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,6,4,0,2] [9] [] t89409 = true := by
  decide +kernel
def t89408 : CertTree := (.branch false t128917 [(1,t128918),(4,t128919),(6,t128920)])
theorem t89408_ok : checkTreeNode 11 72 10 [1,0,5,3,0,6,0,4,7,2] [] [] t89408 = true := by
  dsimp only [t89408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128917_ok,t128918_ok,t128919_ok,t128920_ok]
  decide +kernel
def t89407 : CertTree := (.conflictDup 6 8 8 10)
theorem t89407_ok : checkTreeNode 11 72 10 [1,0,5,3,0,6,7,4,9,2] [] [] t89407 = true := by
  decide +kernel
def t89406 : CertTree := (.conflictDup 2 5 5 8)
theorem t89406_ok : checkTreeNode 11 72 10 [1,0,5,3,9,6,7,4,0,2] [] [] t89406 = true := by
  decide +kernel
def t89405 : CertTree := (.conflictDup 1 4 5 8)
theorem t89405_ok : checkTreeNode 11 72 10 [1,9,5,3,0,6,7,4,0,2] [] [] t89405 = true := by
  decide +kernel
def t89404 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89404_ok : checkTreeNode 11 72 10 [1,0,5,3,0,6,7,4,0,2] [9] [] t89404 = true := by
  decide +kernel
def t89403 : CertTree := (.conflictDup 2 5 7 10)
theorem t89403_ok : checkTreeNode 11 72 10 [1,0,5,3,7,6,0,4,9,2] [] [] t89403 = true := by
  decide +kernel
def t89402 : CertTree := (.conflictDup 4 6 6 8)
theorem t89402_ok : checkTreeNode 11 72 10 [1,0,5,3,7,6,9,4,0,2] [] [] t89402 = true := by
  decide +kernel
def t89401 : CertTree := (.conflictDup 0 2 3 5)
theorem t89401_ok : checkTreeNode 11 72 10 [1,9,5,3,7,6,0,4,0,2] [] [] t89401 = true := by
  decide +kernel
def t89400 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t89400_ok : checkTreeNode 11 72 10 [1,0,5,3,7,6,0,4,0,2] [9] [] t89400 = true := by
  decide +kernel
def t89399 : CertTree := (.branch false t128913 [(1,t128914),(5,t128915),(8,t128916)])
theorem t89399_ok : checkTreeNode 11 72 10 [1,0,5,3,6,0,7,4,0,2] [] [] t89399 = true := by
  dsimp only [t89399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128913_ok,t128914_ok,t128915_ok,t128916_ok]
  decide +kernel
def t89398 : CertTree := (.branch false t128909 [(1,t128910),(6,t128911),(8,t128912)])
theorem t89398_ok : checkTreeNode 11 72 10 [1,0,5,3,6,7,0,4,0,2] [] [] t89398 = true := by
  dsimp only [t89398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128909_ok,t128910_ok,t128911_ok,t128912_ok]
  decide +kernel
def t89397 : CertTree := (.branch false t128905 [(2,t128906),(4,t128907),(5,t128908)])
theorem t89397_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,8,4,7,2] [] [] t89397 = true := by
  dsimp only [t89397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128905_ok,t128906_ok,t128907_ok,t128908_ok]
  decide +kernel
def t89396 : CertTree := (.branch false t128901 [(2,t128902),(4,t128903),(6,t128904)])
theorem t89396_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,0,4,7,2] [] [] t89396 = true := by
  dsimp only [t89396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128901_ok,t128902_ok,t128903_ok,t128904_ok]
  decide +kernel
def t89395 : CertTree := (.advance 8 10 t128900)
theorem t89395_ok : checkTreeNode 11 72 10 [1,5,0,3,0,9,7,4,8,2] [] [] t89395 = true := by
  dsimp only [t89395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128900_ok]
  decide +kernel
def t89394 : CertTree := (.conflictDup 3 5 7 9)
theorem t89394_ok : checkTreeNode 11 72 10 [1,5,0,3,9,0,7,4,8,2] [] [] t89394 = true := by
  decide +kernel
def t89393 : CertTree := (.conflictDup 1 3 7 10)
theorem t89393_ok : checkTreeNode 11 72 10 [1,5,9,3,0,0,7,4,8,2] [] [] t89393 = true := by
  decide +kernel
def t89392 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t89392_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,7,4,8,2] [9] [] t89392 = true := by
  decide +kernel
def t89391 : CertTree := (.conflictDup 6 8 8 10)
theorem t89391_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,7,4,9,2] [] [] t89391 = true := by
  decide +kernel
def t89390 : CertTree := (.branch false t128897 [(2,t128898),(8,t128899)])
theorem t89390_ok : checkTreeNode 11 72 10 [1,5,0,3,9,8,7,4,0,2] [] [] t89390 = true := by
  dsimp only [t89390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128897_ok,t128898_ok,t128899_ok]
  decide +kernel
def t89389 : CertTree := (.conflictDup 0 3 5 7)
theorem t89389_ok : checkTreeNode 11 72 10 [1,5,9,3,0,8,7,4,0,2] [] [] t89389 = true := by
  decide +kernel
def t89388 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t89388_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,7,4,0,2] [9] [] t89388 = true := by
  decide +kernel
def t89387 : CertTree := (.advance 8 10 t128896)
theorem t89387_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,9,4,8,2] [] [] t89387 = true := by
  dsimp only [t89387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128896_ok]
  decide +kernel
def t89386 : CertTree := (.conflictDup 3 5 7 9)
theorem t89386_ok : checkTreeNode 11 72 10 [1,5,0,3,9,7,0,4,8,2] [] [] t89386 = true := by
  decide +kernel
def t89385 : CertTree := (.conflictDup 1 3 7 10)
theorem t89385_ok : checkTreeNode 11 72 10 [1,5,9,3,0,7,0,4,8,2] [] [] t89385 = true := by
  decide +kernel
def t89384 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t89384_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,0,4,8,2] [9] [] t89384 = true := by
  decide +kernel
def t89383 : CertTree := (.conflictDup 5 7 7 10)
theorem t89383_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,8,4,9,2] [] [] t89383 = true := by
  decide +kernel
def t89382 : CertTree := (.conflictDup 3 5 6 8)
theorem t89382_ok : checkTreeNode 11 72 10 [1,5,0,3,9,7,8,4,0,2] [] [] t89382 = true := by
  decide +kernel
def t89381 : CertTree := (.conflictDup 2 4 6 8)
theorem t89381_ok : checkTreeNode 11 72 10 [1,5,9,3,0,7,8,4,0,2] [] [] t89381 = true := by
  decide +kernel
def t89380 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t89380_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,8,4,0,2] [9] [] t89380 = true := by
  decide +kernel
def t89379 : CertTree := (.conflictDup 3 5 8 10)
theorem t89379_ok : checkTreeNode 11 72 10 [1,5,0,3,8,7,0,4,9,2] [] [] t89379 = true := by
  decide +kernel
def t89378 : CertTree := (.branch false t128893 [(2,t128894),(8,t128895)])
theorem t89378_ok : checkTreeNode 11 72 10 [1,5,0,3,8,7,9,4,0,2] [] [] t89378 = true := by
  dsimp only [t89378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128893_ok,t128894_ok,t128895_ok]
  decide +kernel
def t89377 : CertTree := (.conflictDup 0 3 4 6)
theorem t89377_ok : checkTreeNode 11 72 10 [1,5,9,3,8,7,0,4,0,2] [] [] t89377 = true := by
  decide +kernel
def t89376 : CertTree := (.branch false t128889 [(2,t128890),(6,t128891),(8,t128892)])
theorem t89376_ok : checkTreeNode 11 72 10 [1,5,0,3,8,7,0,4,0,2] [9] [] t89376 = true := by
  dsimp only [t89376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128889_ok,t128890_ok,t128891_ok,t128892_ok]
  decide +kernel
def t89375 : CertTree := (.conflictDup 2 4 8 10)
theorem t89375_ok : checkTreeNode 11 72 10 [1,5,8,3,0,7,0,4,9,2] [] [] t89375 = true := by
  decide +kernel
def t89374 : CertTree := (.conflictDup 1 3 6 8)
theorem t89374_ok : checkTreeNode 11 72 10 [1,5,8,3,0,7,9,4,0,2] [] [] t89374 = true := by
  decide +kernel
def t89373 : CertTree := (.conflictDup 1 4 4 6)
theorem t89373_ok : checkTreeNode 11 72 10 [1,5,8,3,9,7,0,4,0,2] [] [] t89373 = true := by
  decide +kernel
def t89372 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t89372_ok : checkTreeNode 11 72 10 [1,5,8,3,0,7,0,4,0,2] [9] [] t89372 = true := by
  decide +kernel
def t89371 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t89371_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,0,4,9,2] [8] [] t89371 = true := by
  decide +kernel
def t89370 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t89370_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,9,4,0,2] [8] [] t89370 = true := by
  decide +kernel
def t89369 : CertTree := (.branch false t128885 [(2,t128886),(6,t128887),(8,t128888)])
theorem t89369_ok : checkTreeNode 11 72 10 [1,5,0,3,9,7,0,4,0,2] [8] [] t89369 = true := by
  dsimp only [t89369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128885_ok,t128886_ok,t128887_ok,t128888_ok]
  decide +kernel
def t89368 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t89368_ok : checkTreeNode 11 72 10 [1,5,9,3,0,7,0,4,0,2] [8] [] t89368 = true := by
  decide +kernel
def t89367 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t89367_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,0,4,0,2] [9,8] [] t89367 = true := by
  decide +kernel
def t89366 : CertTree := (.advance 3 5 t128884)
theorem t89366_ok : checkTreeNode 11 72 10 [1,5,0,3,7,0,8,4,9,2] [] [] t89366 = true := by
  dsimp only [t89366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128884_ok]
  decide +kernel
def t89365 : CertTree := (.advance 3 5 t128883)
theorem t89365_ok : checkTreeNode 11 72 10 [1,5,0,3,7,9,8,4,0,2] [] [] t89365 = true := by
  dsimp only [t89365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128883_ok]
  decide +kernel
def t89364 : CertTree := (.conflictDup 2 4 6 8)
theorem t89364_ok : checkTreeNode 11 72 10 [1,5,9,3,7,0,8,4,0,2] [] [] t89364 = true := by
  decide +kernel
def t89363 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t89363_ok : checkTreeNode 11 72 10 [1,5,0,3,7,0,8,4,0,2] [9] [] t89363 = true := by
  decide +kernel
def t89362 : CertTree := (.conflictDup 4 6 7 10)
theorem t89362_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,0,4,9,2] [] [] t89362 = true := by
  decide +kernel
def t89361 : CertTree := (.advance 3 5 t128882)
theorem t89361_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,9,4,0,2] [] [] t89361 = true := by
  dsimp only [t89361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128882_ok]
  decide +kernel
def t89360 : CertTree := (.conflictDup 0 3 4 6)
theorem t89360_ok : checkTreeNode 11 72 10 [1,5,9,3,7,8,0,4,0,2] [] [] t89360 = true := by
  decide +kernel
def t89359 : CertTree := (.dual 20 [(1,p 0x54a4a0a92730839441c834518828c2),(1,p 0x54a4a0a90730839439c834518828c2),(7,p 0x4a52)] [])
theorem t89359_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,0,4,0,2] [9] [] t89359 = true := by
  decide +kernel
def t53769 : CertTree := (.branch false t89442 [(2,t89443),(4,t89444),(8,t89445)])
theorem t53769_ok : checkTreeNode 11 72 9 [1,7,0,3,0,5,6,4,0,2] [] [] t53769 = true := by
  dsimp only [t53769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89442_ok,t89443_ok,t89444_ok,t89445_ok]
  decide +kernel
def t53768 : CertTree := (.conflictDup 2 4 8 10)
theorem t53768_ok : checkTreeNode 11 72 9 [1,0,7,3,6,5,0,4,8,2] [] [] t53768 = true := by
  decide +kernel
def t53767 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t53767_ok : checkTreeNode 11 72 9 [1,0,7,3,6,5,8,4,0,2] [] [] t53767 = true := by
  decide +kernel
def t53766 : CertTree := (.conflictDup 0 2 3 5)
theorem t53766_ok : checkTreeNode 11 72 9 [1,8,7,3,6,5,0,4,0,2] [] [] t53766 = true := by
  decide +kernel
def t53765 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t53765_ok : checkTreeNode 11 72 9 [1,0,7,3,6,5,0,4,0,2] [8] [] t53765 = true := by
  decide +kernel
def t53764 : CertTree := (.advance 3 5 t89441)
theorem t53764_ok : checkTreeNode 11 72 9 [1,7,0,3,6,5,0,4,0,2] [] [] t53764 = true := by
  dsimp only [t53764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89441_ok]
  decide +kernel
def t53763 : CertTree := (.conflictDup 5 7 7 9)
theorem t53763_ok : checkTreeNode 11 72 9 [1,0,6,3,0,5,7,4,8,2] [] [] t53763 = true := by
  decide +kernel
def t53762 : CertTree := (.conflictDup 3 5 6 8)
theorem t53762_ok : checkTreeNode 11 72 9 [1,0,6,3,8,5,7,4,0,2] [] [] t53762 = true := by
  decide +kernel
def t53761 : CertTree := (.conflictDup 0 2 2 4)
theorem t53761_ok : checkTreeNode 11 72 9 [1,8,6,3,0,5,7,4,0,2] [] [] t53761 = true := by
  decide +kernel
def t53760 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53760_ok : checkTreeNode 11 72 9 [1,0,6,3,0,5,7,4,0,2] [8] [] t53760 = true := by
  decide +kernel
def t53759 : CertTree := (.conflictDup 3 5 8 10)
theorem t53759_ok : checkTreeNode 11 72 9 [1,0,6,3,7,5,0,4,8,2] [] [] t53759 = true := by
  decide +kernel
def t53758 : CertTree := (.conflictDup 4 6 6 8)
theorem t53758_ok : checkTreeNode 11 72 9 [1,0,6,3,7,5,8,4,0,2] [] [] t53758 = true := by
  decide +kernel
def t53757 : CertTree := (.conflictDup 0 3 3 6)
theorem t53757_ok : checkTreeNode 11 72 9 [1,8,6,3,7,5,0,4,0,2] [] [] t53757 = true := by
  decide +kernel
def t53756 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t53756_ok : checkTreeNode 11 72 9 [1,0,6,3,7,5,0,4,0,2] [8] [] t53756 = true := by
  decide +kernel
def t53755 : CertTree := (.branch false t89437 [(2,t89438),(4,t89439),(6,t89440)])
theorem t53755_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,0,4,8,2] [] [] t53755 = true := by
  dsimp only [t53755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89437_ok,t89438_ok,t89439_ok,t89440_ok]
  decide +kernel
def t53754 : CertTree := (.branch false t89433 [(2,t89434),(4,t89435),(8,t89436)])
theorem t53754_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,8,4,0,2] [] [] t53754 = true := by
  dsimp only [t53754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89433_ok,t89434_ok,t89435_ok,t89436_ok]
  decide +kernel
def t53753 : CertTree := (.branch false t89429 [(2,t89430),(6,t89431),(8,t89432)])
theorem t53753_ok : checkTreeNode 11 72 9 [1,6,0,3,8,5,0,4,0,2] [] [] t53753 = true := by
  dsimp only [t53753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89429_ok,t89430_ok,t89431_ok,t89432_ok]
  decide +kernel
def t53752 : CertTree := (.branch false t89425 [(4,t89426),(6,t89427),(8,t89428)])
theorem t53752_ok : checkTreeNode 11 72 9 [1,6,8,3,0,5,0,4,0,2] [] [] t53752 = true := by
  dsimp only [t53752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89425_ok,t89426_ok,t89427_ok,t89428_ok]
  decide +kernel
def t53751 : CertTree := (.dual 8 [(1,p 0xa94941120e61a314824418820c2),(1,p 0x1529282241cc34629020c6)] [])
theorem t53751_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,0,4,0,2] [8] [] t53751 = true := by
  decide +kernel
def t53750 : CertTree := (.advance 8 10 t89424)
theorem t53750_ok : checkTreeNode 11 72 9 [1,0,0,3,5,0,6,4,7,2] [] [] t53750 = true := by
  dsimp only [t53750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89424_ok]
  decide +kernel
def t53749 : CertTree := (.branch false t89420 [(1,t89421),(6,t89422),(8,t89423)])
theorem t53749_ok : checkTreeNode 11 72 9 [1,0,7,3,5,6,0,4,0,2] [] [] t53749 = true := by
  dsimp only [t53749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89420_ok,t89421_ok,t89422_ok,t89423_ok]
  decide +kernel
def t53748 : CertTree := (.advance 2 4 t89419)
theorem t53748_ok : checkTreeNode 11 72 9 [1,0,6,3,5,0,7,4,0,2] [] [] t53748 = true := by
  dsimp only [t53748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89419_ok]
  decide +kernel
def t53747 : CertTree := (.advance 2 4 t89418)
theorem t53747_ok : checkTreeNode 11 72 9 [1,0,6,3,5,7,0,4,0,2] [] [] t53747 = true := by
  dsimp only [t53747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89418_ok]
  decide +kernel
def t53746 : CertTree := (.branch false t89413 [(2,t89414),(5,t89415),(6,t89416),(8,t89417)])
theorem t53746_ok : checkTreeNode 11 72 9 [1,6,0,3,5,0,0,4,0,2] [] [] t53746 = true := by
  dsimp only [t53746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89413_ok,t89414_ok,t89415_ok,t89416_ok,t89417_ok]
  decide +kernel
def t53745 : CertTree := (.branch false t89409 [(1,t89410),(4,t89411),(8,t89412)])
theorem t53745_ok : checkTreeNode 11 72 9 [1,0,5,3,0,7,6,4,0,2] [] [] t53745 = true := by
  dsimp only [t53745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89409_ok,t89410_ok,t89411_ok,t89412_ok]
  decide +kernel
def t53744 : CertTree := (.advance 8 10 t89408)
theorem t53744_ok : checkTreeNode 11 72 9 [1,0,5,3,0,6,0,4,7,2] [] [] t53744 = true := by
  dsimp only [t53744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89408_ok]
  decide +kernel
def t53743 : CertTree := (.branch false t89404 [(1,t89405),(4,t89406),(8,t89407)])
theorem t53743_ok : checkTreeNode 11 72 9 [1,0,5,3,0,6,7,4,0,2] [] [] t53743 = true := by
  dsimp only [t53743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89404_ok,t89405_ok,t89406_ok,t89407_ok]
  decide +kernel
def t53742 : CertTree := (.branch false t89400 [(1,t89401),(6,t89402),(8,t89403)])
theorem t53742_ok : checkTreeNode 11 72 9 [1,0,5,3,7,6,0,4,0,2] [] [] t53742 = true := by
  dsimp only [t53742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89400_ok,t89401_ok,t89402_ok,t89403_ok]
  decide +kernel
def t53741 : CertTree := (.advance 3 5 t89399)
theorem t53741_ok : checkTreeNode 11 72 9 [1,0,5,3,6,0,7,4,0,2] [] [] t53741 = true := by
  dsimp only [t53741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89399_ok]
  decide +kernel
def t53740 : CertTree := (.advance 3 5 t89398)
theorem t53740_ok : checkTreeNode 11 72 9 [1,0,5,3,6,7,0,4,0,2] [] [] t53740 = true := by
  dsimp only [t53740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89398_ok]
  decide +kernel
def t53739 : CertTree := (.advance 8 10 t89397)
theorem t53739_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,8,4,7,2] [] [] t53739 = true := by
  dsimp only [t53739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89397_ok]
  decide +kernel
def t53738 : CertTree := (.advance 8 10 t89396)
theorem t53738_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,0,4,7,2] [] [] t53738 = true := by
  dsimp only [t53738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89396_ok]
  decide +kernel
def t53737 : CertTree := (.conflictDup 3 5 7 9)
theorem t53737_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,0,4,7,2] [] [] t53737 = true := by
  decide +kernel
def t53736 : CertTree := (.conflictDup 1 3 7 10)
theorem t53736_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,0,4,7,2] [] [] t53736 = true := by
  decide +kernel
def t53735 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t53735_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,0,4,7,2] [8] [] t53735 = true := by
  decide +kernel
def t53734 : CertTree := (.branch false t89392 [(2,t89393),(4,t89394),(5,t89395)])
theorem t53734_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,7,4,8,2] [] [] t53734 = true := by
  dsimp only [t53734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89392_ok,t89393_ok,t89394_ok,t89395_ok]
  decide +kernel
def t53733 : CertTree := (.branch false t89388 [(2,t89389),(4,t89390),(8,t89391)])
theorem t53733_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,7,4,0,2] [] [] t53733 = true := by
  dsimp only [t53733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89388_ok,t89389_ok,t89390_ok,t89391_ok]
  decide +kernel
def t53732 : CertTree := (.conflictDup 3 5 6 8)
theorem t53732_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,7,4,0,2] [] [] t53732 = true := by
  decide +kernel
def t53731 : CertTree := (.conflictDup 2 4 6 8)
theorem t53731_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,7,4,0,2] [] [] t53731 = true := by
  decide +kernel
def t53730 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t53730_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,7,4,0,2] [8] [] t53730 = true := by
  decide +kernel
def t53729 : CertTree := (.branch false t89384 [(2,t89385),(4,t89386),(6,t89387)])
theorem t53729_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,0,4,8,2] [] [] t53729 = true := by
  dsimp only [t53729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89384_ok,t89385_ok,t89386_ok,t89387_ok]
  decide +kernel
def t53728 : CertTree := (.branch false t89380 [(2,t89381),(4,t89382),(8,t89383)])
theorem t53728_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,8,4,0,2] [] [] t53728 = true := by
  dsimp only [t53728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89380_ok,t89381_ok,t89382_ok,t89383_ok]
  decide +kernel
def t53727 : CertTree := (.branch false t89376 [(2,t89377),(6,t89378),(8,t89379)])
theorem t53727_ok : checkTreeNode 11 72 9 [1,5,0,3,8,7,0,4,0,2] [] [] t53727 = true := by
  dsimp only [t53727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89376_ok,t89377_ok,t89378_ok,t89379_ok]
  decide +kernel
def t53726 : CertTree := (.branch false t89372 [(4,t89373),(6,t89374),(8,t89375)])
theorem t53726_ok : checkTreeNode 11 72 9 [1,5,8,3,0,7,0,4,0,2] [] [] t53726 = true := by
  dsimp only [t53726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89372_ok,t89373_ok,t89374_ok,t89375_ok]
  decide +kernel
def t53725 : CertTree := (.branch false t89367 [(2,t89368),(4,t89369),(6,t89370),(8,t89371)])
theorem t53725_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,0,4,0,2] [8] [] t53725 = true := by
  dsimp only [t53725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89367_ok,t89368_ok,t89369_ok,t89370_ok,t89371_ok]
  decide +kernel
def t53724 : CertTree := (.conflictDup 3 5 8 10)
theorem t53724_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,0,4,8,2] [] [] t53724 = true := by
  decide +kernel
def t53723 : CertTree := (.branch false t89363 [(2,t89364),(5,t89365),(8,t89366)])
theorem t53723_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,8,4,0,2] [] [] t53723 = true := by
  dsimp only [t53723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89363_ok,t89364_ok,t89365_ok,t89366_ok]
  decide +kernel
def t53722 : CertTree := (.branch false t89359 [(2,t89360),(6,t89361),(8,t89362)])
theorem t53722_ok : checkTreeNode 11 72 9 [1,5,0,3,7,8,0,4,0,2] [] [] t53722 = true := by
  dsimp only [t53722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89359_ok,t89360_ok,t89361_ok,t89362_ok]
  decide +kernel
def t53721 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t53721_ok : checkTreeNode 11 72 9 [1,5,8,3,7,0,0,4,0,2] [] [] t53721 = true := by
  decide +kernel
def t53720 : CertTree := (.dual 5001 [(379,p 0xa94941544831439882c518828c2),(227,p 0xa9494113c631431882c418820c2),(909,p 0x29291e318c)] [])
theorem t53720_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,0,4,0,2] [8] [] t53720 = true := by
  decide +kernel
def t27617 : CertTree := (.conflictDup 5 7 7 10)
theorem t27617_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,7,4,6,2] [] [] t27617 = true := by
  decide +kernel
def t27616 : CertTree := (.conflictDup 4 6 7 10)
theorem t27616_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,0,4,6,2] [] [] t27616 = true := by
  decide +kernel
def t27615 : CertTree := (.conflictDup 2 4 7 9)
theorem t27615_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,0,4,6,2] [] [] t27615 = true := by
  decide +kernel
def t27614 : CertTree := (.conflictDup 0 2 8 10)
theorem t27614_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,0,4,6,2] [] [] t27614 = true := by
  decide +kernel
def t27613 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t27613_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,4,6,2] [7] [] t27613 = true := by
  decide +kernel
def t27612 : CertTree := (.conflictDup 5 7 7 9)
theorem t27612_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,6,4,7,2] [] [] t27612 = true := by
  decide +kernel
def t27611 : CertTree := (.conflictDup 3 5 6 8)
theorem t27611_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,6,4,0,2] [] [] t27611 = true := by
  decide +kernel
def t27610 : CertTree := (.conflictDup 2 4 6 8)
theorem t27610_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,6,4,0,2] [] [] t27610 = true := by
  decide +kernel
def t27609 : CertTree := (.advance 0 2 t53769)
theorem t27609_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,6,4,0,2] [] [] t27609 = true := by
  dsimp only [t27609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53769_ok]
  decide +kernel
def t27608 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t27608_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,6,4,0,2] [7] [] t27608 = true := by
  decide +kernel
def t27607 : CertTree := (.conflictDup 3 5 8 10)
theorem t27607_ok : checkTreeNode 11 72 8 [1,0,0,3,6,5,0,4,7,2] [] [] t27607 = true := by
  decide +kernel
def t27606 : CertTree := (.conflictDup 4 6 6 8)
theorem t27606_ok : checkTreeNode 11 72 8 [1,0,0,3,6,5,7,4,0,2] [] [] t27606 = true := by
  decide +kernel
def t27605 : CertTree := (.branch false t53765 [(1,t53766),(6,t53767),(8,t53768)])
theorem t27605_ok : checkTreeNode 11 72 8 [1,0,7,3,6,5,0,4,0,2] [] [] t27605 = true := by
  dsimp only [t27605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53765_ok,t53766_ok,t53767_ok,t53768_ok]
  decide +kernel
def t27604 : CertTree := (.advance 0 2 t53764)
theorem t27604_ok : checkTreeNode 11 72 8 [1,7,0,3,6,5,0,4,0,2] [] [] t27604 = true := by
  dsimp only [t27604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53764_ok]
  decide +kernel
def t27603 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t27603_ok : checkTreeNode 11 72 8 [1,0,0,3,6,5,0,4,0,2] [7] [] t27603 = true := by
  decide +kernel
def t27602 : CertTree := (.conflictDup 2 4 8 10)
theorem t27602_ok : checkTreeNode 11 72 8 [1,0,6,3,0,5,0,4,7,2] [] [] t27602 = true := by
  decide +kernel
def t27601 : CertTree := (.branch false t53760 [(1,t53761),(4,t53762),(8,t53763)])
theorem t27601_ok : checkTreeNode 11 72 8 [1,0,6,3,0,5,7,4,0,2] [] [] t27601 = true := by
  dsimp only [t27601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53760_ok,t53761_ok,t53762_ok,t53763_ok]
  decide +kernel
def t27600 : CertTree := (.branch false t53756 [(1,t53757),(6,t53758),(8,t53759)])
theorem t27600_ok : checkTreeNode 11 72 8 [1,0,6,3,7,5,0,4,0,2] [] [] t27600 = true := by
  dsimp only [t27600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53756_ok,t53757_ok,t53758_ok,t53759_ok]
  decide +kernel
def t27599 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t27599_ok : checkTreeNode 11 72 8 [1,7,6,3,0,5,0,4,0,2] [] [] t27599 = true := by
  decide +kernel
def t27598 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27598_ok : checkTreeNode 11 72 8 [1,0,6,3,0,5,0,4,0,2] [7] [] t27598 = true := by
  decide +kernel
def t27597 : CertTree := (.branch false t53751 [(2,t53752),(4,t53753),(6,t53754),(8,t53755)])
theorem t27597_ok : checkTreeNode 11 72 8 [1,6,0,3,0,5,0,4,0,2] [] [] t27597 = true := by
  dsimp only [t27597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53751_ok,t53752_ok,t53753_ok,t53754_ok,t53755_ok]
  decide +kernel
def t27596 : CertTree := (.advance 3 5 t53750)
theorem t27596_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,6,4,7,2] [] [] t27596 = true := by
  dsimp only [t27596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53750_ok]
  decide +kernel
def t27595 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t27595_ok : checkTreeNode 11 72 8 [1,0,0,3,5,7,6,4,0,2] [] [] t27595 = true := by
  decide +kernel
def t27594 : CertTree := (.conflictDup 2 4 6 8)
theorem t27594_ok : checkTreeNode 11 72 8 [1,0,7,3,5,0,6,4,0,2] [] [] t27594 = true := by
  decide +kernel
def t27593 : CertTree := (.conflictDup 0 2 3 5)
theorem t27593_ok : checkTreeNode 11 72 8 [1,7,0,3,5,0,6,4,0,2] [] [] t27593 = true := by
  decide +kernel
def t27592 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t27592_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,6,4,0,2] [7] [] t27592 = true := by
  decide +kernel
def t27591 : CertTree := (.conflictDup 4 6 7 9)
theorem t27591_ok : checkTreeNode 11 72 8 [1,0,0,3,5,6,0,4,7,2] [] [] t27591 = true := by
  decide +kernel
def t27590 : CertTree := (.conflictDup 4 6 6 8)
theorem t27590_ok : checkTreeNode 11 72 8 [1,0,0,3,5,6,7,4,0,2] [] [] t27590 = true := by
  decide +kernel
def t27589 : CertTree := (.advance 3 5 t53749)
theorem t27589_ok : checkTreeNode 11 72 8 [1,0,7,3,5,6,0,4,0,2] [] [] t27589 = true := by
  dsimp only [t27589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53749_ok]
  decide +kernel
def t27588 : CertTree := (.conflictDup 0 2 3 5)
theorem t27588_ok : checkTreeNode 11 72 8 [1,7,0,3,5,6,0,4,0,2] [] [] t27588 = true := by
  decide +kernel
def t27587 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t27587_ok : checkTreeNode 11 72 8 [1,0,0,3,5,6,0,4,0,2] [7] [] t27587 = true := by
  decide +kernel
def t27586 : CertTree := (.conflictDup 2 4 8 10)
theorem t27586_ok : checkTreeNode 11 72 8 [1,0,6,3,5,0,0,4,7,2] [] [] t27586 = true := by
  decide +kernel
def t27585 : CertTree := (.advance 3 5 t53748)
theorem t27585_ok : checkTreeNode 11 72 8 [1,0,6,3,5,0,7,4,0,2] [] [] t27585 = true := by
  dsimp only [t27585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53748_ok]
  decide +kernel
def t27584 : CertTree := (.advance 3 5 t53747)
theorem t27584_ok : checkTreeNode 11 72 8 [1,0,6,3,5,7,0,4,0,2] [] [] t27584 = true := by
  dsimp only [t27584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53747_ok]
  decide +kernel
def t27583 : CertTree := (.conflictDup 0 2 3 5)
theorem t27583_ok : checkTreeNode 11 72 8 [1,7,6,3,5,0,0,4,0,2] [] [] t27583 = true := by
  decide +kernel
def t27582 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27582_ok : checkTreeNode 11 72 8 [1,0,6,3,5,0,0,4,0,2] [7] [] t27582 = true := by
  decide +kernel
def t27581 : CertTree := (.advance 3 5 t53746)
theorem t27581_ok : checkTreeNode 11 72 8 [1,6,0,3,5,0,0,4,0,2] [] [] t27581 = true := by
  dsimp only [t27581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53746_ok]
  decide +kernel
def t27580 : CertTree := (.dual 10002 [(1667,p 0x89a294814a3122082),(3333,p 0x1a294a)] [])
theorem t27580_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,6,4,7,2] [] [] t27580 = true := by
  decide +kernel
def t27579 : CertTree := (.advance 2 4 t53745)
theorem t27579_ok : checkTreeNode 11 72 8 [1,0,5,3,0,7,6,4,0,2] [] [] t27579 = true := by
  dsimp only [t27579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53745_ok]
  decide +kernel
def t27578 : CertTree := (.conflictDup 3 5 6 8)
theorem t27578_ok : checkTreeNode 11 72 8 [1,0,5,3,7,0,6,4,0,2] [] [] t27578 = true := by
  decide +kernel
def t27577 : CertTree := (.conflictDup 0 2 2 4)
theorem t27577_ok : checkTreeNode 11 72 8 [1,7,5,3,0,0,6,4,0,2] [] [] t27577 = true := by
  decide +kernel
def t27576 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t27576_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,6,4,0,2] [7] [] t27576 = true := by
  decide +kernel
def t27575 : CertTree := (.advance 2 4 t53744)
theorem t27575_ok : checkTreeNode 11 72 8 [1,0,5,3,0,6,0,4,7,2] [] [] t27575 = true := by
  dsimp only [t27575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53744_ok]
  decide +kernel
def t27574 : CertTree := (.advance 2 4 t53743)
theorem t27574_ok : checkTreeNode 11 72 8 [1,0,5,3,0,6,7,4,0,2] [] [] t27574 = true := by
  dsimp only [t27574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53743_ok]
  decide +kernel
def t27573 : CertTree := (.advance 2 4 t53742)
theorem t27573_ok : checkTreeNode 11 72 8 [1,0,5,3,7,6,0,4,0,2] [] [] t27573 = true := by
  dsimp only [t27573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53742_ok]
  decide +kernel
def t27572 : CertTree := (.conflictDup 0 2 2 4)
theorem t27572_ok : checkTreeNode 11 72 8 [1,7,5,3,0,6,0,4,0,2] [] [] t27572 = true := by
  decide +kernel
def t27571 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27571_ok : checkTreeNode 11 72 8 [1,0,5,3,0,6,0,4,0,2] [7] [] t27571 = true := by
  decide +kernel
def t27570 : CertTree := (.conflictDup 3 5 8 10)
theorem t27570_ok : checkTreeNode 11 72 8 [1,0,5,3,6,0,0,4,7,2] [] [] t27570 = true := by
  decide +kernel
def t27569 : CertTree := (.advance 2 4 t53741)
theorem t27569_ok : checkTreeNode 11 72 8 [1,0,5,3,6,0,7,4,0,2] [] [] t27569 = true := by
  dsimp only [t27569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53741_ok]
  decide +kernel
def t27568 : CertTree := (.advance 2 4 t53740)
theorem t27568_ok : checkTreeNode 11 72 8 [1,0,5,3,6,7,0,4,0,2] [] [] t27568 = true := by
  dsimp only [t27568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53740_ok]
  decide +kernel
def t27567 : CertTree := (.conflictDup 0 2 2 4)
theorem t27567_ok : checkTreeNode 11 72 8 [1,7,5,3,6,0,0,4,0,2] [] [] t27567 = true := by
  decide +kernel
def t27566 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27566_ok : checkTreeNode 11 72 8 [1,0,5,3,6,0,0,4,0,2] [7] [] t27566 = true := by
  decide +kernel
def t27565 : CertTree := (.branch false t53735 [(2,t53736),(4,t53737),(5,t53738),(6,t53739)])
theorem t27565_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,0,4,7,2] [] [] t27565 = true := by
  dsimp only [t27565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53735_ok,t53736_ok,t53737_ok,t53738_ok,t53739_ok]
  decide +kernel
def t27564 : CertTree := (.branch false t53730 [(2,t53731),(4,t53732),(5,t53733),(8,t53734)])
theorem t27564_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,7,4,0,2] [] [] t27564 = true := by
  dsimp only [t27564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53730_ok,t53731_ok,t53732_ok,t53733_ok,t53734_ok]
  decide +kernel
def t27563 : CertTree := (.branch false t53725 [(2,t53726),(4,t53727),(6,t53728),(8,t53729)])
theorem t27563_ok : checkTreeNode 11 72 8 [1,5,0,3,0,7,0,4,0,2] [] [] t27563 = true := by
  dsimp only [t27563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53725_ok,t53726_ok,t53727_ok,t53728_ok,t53729_ok]
  decide +kernel
def t27562 : CertTree := (.branch false t53720 [(2,t53721),(5,t53722),(6,t53723),(8,t53724)])
theorem t27562_ok : checkTreeNode 11 72 8 [1,5,0,3,7,0,0,4,0,2] [] [] t27562 = true := by
  dsimp only [t27562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53720_ok,t53721_ok,t53722_ok,t53723_ok,t53724_ok]
  decide +kernel
def t27561 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t27561_ok : checkTreeNode 11 72 8 [1,5,7,3,0,0,0,4,0,2] [] [] t27561 = true := by
  decide +kernel
def t27560 : CertTree := (.dual 10003 [(1429,p 0x1529282a89e31482c418820c2),(714,p 0xa4a46962948)] [])
theorem t27560_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,0,4,0,2] [7] [] t27560 = true := by
  decide +kernel
def t11404 : CertTree := (.branch false t27613 [(1,t27614),(2,t27615),(4,t27616),(6,t27617)])
theorem t11404_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,0,4,6,2] [] [] t11404 = true := by
  dsimp only [t11404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27613_ok,t27614_ok,t27615_ok,t27616_ok,t27617_ok]
  decide +kernel
def t11403 : CertTree := (.branch false t27608 [(1,t27609),(2,t27610),(4,t27611),(8,t27612)])
theorem t11403_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,6,4,0,2] [] [] t11403 = true := by
  dsimp only [t11403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27608_ok,t27609_ok,t27610_ok,t27611_ok,t27612_ok]
  decide +kernel
def t11402 : CertTree := (.branch false t27603 [(1,t27604),(2,t27605),(6,t27606),(8,t27607)])
theorem t11402_ok : checkTreeNode 11 72 7 [1,0,0,3,6,5,0,4,0,2] [] [] t11402 = true := by
  dsimp only [t11402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27603_ok,t27604_ok,t27605_ok,t27606_ok,t27607_ok]
  decide +kernel
def t11401 : CertTree := (.branch false t27598 [(1,t27599),(4,t27600),(6,t27601),(8,t27602)])
theorem t11401_ok : checkTreeNode 11 72 7 [1,0,6,3,0,5,0,4,0,2] [] [] t11401 = true := by
  dsimp only [t11401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27598_ok,t27599_ok,t27600_ok,t27601_ok,t27602_ok]
  decide +kernel
def t11400 : CertTree := (.advance 0 2 t27597)
theorem t11400_ok : checkTreeNode 11 72 7 [1,6,0,3,0,5,0,4,0,2] [] [] t11400 = true := by
  dsimp only [t11400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27597_ok]
  decide +kernel
def t11399 : CertTree := (.dual 10003 [(98,p 0x1529282a51cc4472906962882),(1177,p 0x1529282a41cc3c62905922082),(392,p 0x54a4a039ce34629048a1082),(294,p 0xa4a439ce14a50a1082)] [])
theorem t11399_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,0,4,0,2] [6] [] t11399 = true := by
  decide +kernel
def t11398 : CertTree := (.conflictDup 3 5 8 10)
theorem t11398_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,0,4,6,2] [] [] t11398 = true := by
  decide +kernel
def t11397 : CertTree := (.branch false t27592 [(1,t27593),(2,t27594),(5,t27595),(8,t27596)])
theorem t11397_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,6,4,0,2] [] [] t11397 = true := by
  dsimp only [t11397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27592_ok,t27593_ok,t27594_ok,t27595_ok,t27596_ok]
  decide +kernel
def t11396 : CertTree := (.branch false t27587 [(1,t27588),(2,t27589),(6,t27590),(8,t27591)])
theorem t11396_ok : checkTreeNode 11 72 7 [1,0,0,3,5,6,0,4,0,2] [] [] t11396 = true := by
  dsimp only [t11396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27587_ok,t27588_ok,t27589_ok,t27590_ok,t27591_ok]
  decide +kernel
def t11395 : CertTree := (.branch false t27582 [(1,t27583),(5,t27584),(6,t27585),(8,t27586)])
theorem t11395_ok : checkTreeNode 11 72 7 [1,0,6,3,5,0,0,4,0,2] [] [] t11395 = true := by
  dsimp only [t11395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27582_ok,t27583_ok,t27584_ok,t27585_ok,t27586_ok]
  decide +kernel
def t11394 : CertTree := (.advance 0 2 t27581)
theorem t11394_ok : checkTreeNode 11 72 7 [1,6,0,3,5,0,0,4,0,2] [] [] t11394 = true := by
  dsimp only [t11394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27581_ok]
  decide +kernel
def t11393 : CertTree := (.dual 8 [(1,p 0x1529282a88e62863105922082),(1,p 0x14948f34631438a1082)] [])
theorem t11393_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,0,4,0,2] [6] [] t11393 = true := by
  decide +kernel
def t11392 : CertTree := (.conflictDup 2 4 8 10)
theorem t11392_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,0,4,6,2] [] [] t11392 = true := by
  decide +kernel
def t11391 : CertTree := (.branch false t27576 [(1,t27577),(4,t27578),(5,t27579),(8,t27580)])
theorem t11391_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,6,4,0,2] [] [] t11391 = true := by
  dsimp only [t11391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27576_ok,t27577_ok,t27578_ok,t27579_ok,t27580_ok]
  decide +kernel
def t11390 : CertTree := (.branch false t27571 [(1,t27572),(4,t27573),(6,t27574),(8,t27575)])
theorem t11390_ok : checkTreeNode 11 72 7 [1,0,5,3,0,6,0,4,0,2] [] [] t11390 = true := by
  dsimp only [t11390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27571_ok,t27572_ok,t27573_ok,t27574_ok,t27575_ok]
  decide +kernel
def t11389 : CertTree := (.branch false t27566 [(1,t27567),(5,t27568),(6,t27569),(8,t27570)])
theorem t11389_ok : checkTreeNode 11 72 7 [1,0,5,3,6,0,0,4,0,2] [] [] t11389 = true := by
  dsimp only [t11389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27566_ok,t27567_ok,t27568_ok,t27569_ok,t27570_ok]
  decide +kernel
def t11388 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t11388_ok : checkTreeNode 11 72 7 [1,6,5,3,0,0,0,4,0,2] [] [] t11388 = true := by
  decide +kernel
def t11387 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t11387_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,0,4,0,2] [6] [] t11387 = true := by
  decide +kernel
def t11386 : CertTree := (.branch false t27560 [(2,t27561),(4,t27562),(5,t27563),(6,t27564),(8,t27565)])
theorem t11386_ok : checkTreeNode 11 72 7 [1,5,0,3,0,0,0,4,0,2] [] [] t11386 = true := by
  dsimp only [t11386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27560_ok,t27561_ok,t27562_ok,t27563_ok,t27564_ok,t27565_ok]
  decide +kernel
def t3614 : CertTree := (.branch false t11399 [(1,t11400),(2,t11401),(4,t11402),(6,t11403),(8,t11404)])
theorem t3614_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,0,4,0,2] [] [] t3614 = true := by
  dsimp only [t3614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11399_ok,t11400_ok,t11401_ok,t11402_ok,t11403_ok,t11404_ok]
  decide +kernel
def t3613 : CertTree := (.branch false t11393 [(1,t11394),(2,t11395),(5,t11396),(6,t11397),(8,t11398)])
theorem t3613_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,0,4,0,2] [] [] t3613 = true := by
  dsimp only [t3613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11393_ok,t11394_ok,t11395_ok,t11396_ok,t11397_ok,t11398_ok]
  decide +kernel
def t3612 : CertTree := (.branch false t11387 [(1,t11388),(4,t11389),(5,t11390),(6,t11391),(8,t11392)])
theorem t3612_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,0,4,0,2] [] [] t3612 = true := by
  dsimp only [t3612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11387_ok,t11388_ok,t11389_ok,t11390_ok,t11391_ok,t11392_ok]
  decide +kernel
def t3611 : CertTree := (.advance 0 2 t11386)
theorem t3611_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,0,4,0,2] [] [] t3611 = true := by
  dsimp only [t3611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11386_ok]
  decide +kernel
def t3610 : CertTree := (.dual 9999 [(1304,p 0x2a52505513c62905922082),(435,p 0x2a4a503cd34629048a1082),(435,p 0x52523cd14a50a1082)] [])
theorem t3610_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,4,0,2] [5] [] t3610 = true := by
  decide +kernel
end Pure11L72
