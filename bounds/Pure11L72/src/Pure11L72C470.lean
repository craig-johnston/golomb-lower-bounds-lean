import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230410 : CertTree := (.conflictDup 1 4 5 9)
theorem t230410_ok : checkTreeNode 11 72 19 [1,7,18,3,10,12,5,9,2,4] [] [] t230410 = true := by
  decide +kernel
def t230409 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t230409_ok : checkTreeNode 11 72 19 [1,7,0,3,10,12,5,9,2,4] [18] [] t230409 = true := by
  decide +kernel
def t229964 : CertTree := (.branch false t230409 [(2,t230410)])
theorem t229964_ok : checkTreeNode 11 72 18 [1,7,0,3,10,12,5,9,2,4] [] [] t229964 = true := by
  dsimp only [t229964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230409_ok,t230410_ok]
  decide +kernel
def t228898 : CertTree := (.conflictDup 3 6 7 10)
theorem t228898_ok : checkTreeNode 11 72 17 [1,8,5,12,3,7,11,16,2,4] [] [] t228898 = true := by
  decide +kernel
def t228897 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228897_ok : checkTreeNode 11 72 17 [1,8,5,12,3,7,11,0,2,4] [16] [] t228897 = true := by
  decide +kernel
def t228896 : CertTree := (.conflictDup 2 4 6 9)
theorem t228896_ok : checkTreeNode 11 72 17 [1,7,5,16,3,14,10,9,2,4] [] [] t228896 = true := by
  decide +kernel
def t228895 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228895_ok : checkTreeNode 11 72 17 [1,7,5,0,3,14,10,9,2,4] [16] [] t228895 = true := by
  decide +kernel
def t228891 : CertTree := (.advance 5 7 t229964)
theorem t228891_ok : checkTreeNode 11 72 17 [1,7,0,3,10,12,5,9,2,4] [] [] t228891 = true := by
  dsimp only [t228891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229964_ok]
  decide +kernel
def t226575 : CertTree := (.branch false t228897 [(7,t228898)])
theorem t226575_ok : checkTreeNode 11 72 16 [1,8,5,12,3,7,11,0,2,4] [] [] t226575 = true := by
  dsimp only [t226575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228897_ok,t228898_ok]
  decide +kernel
def t226574 : CertTree := (.branch false t228895 [(3,t228896)])
theorem t226574_ok : checkTreeNode 11 72 16 [1,7,5,0,3,14,10,9,2,4] [] [] t226574 = true := by
  dsimp only [t226574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228895_ok,t228896_ok]
  decide +kernel
def t226567 : CertTree := (.advance 6 9 t228891)
theorem t226567_ok : checkTreeNode 11 72 16 [1,7,0,3,10,12,5,9,2,4] [] [] t226567 = true := by
  dsimp only [t226567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228891_ok]
  decide +kernel
def t222040 : CertTree := (.advance 3 5 t226575)
theorem t222040_ok : checkTreeNode 11 72 15 [1,8,5,12,3,7,11,0,2,4] [] [] t222040 = true := by
  dsimp only [t222040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226575_ok]
  decide +kernel
def t222039 : CertTree := (.advance 7 10 t226574)
theorem t222039_ok : checkTreeNode 11 72 15 [1,7,5,0,3,14,10,9,2,4] [] [] t222039 = true := by
  dsimp only [t222039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226574_ok]
  decide +kernel
def t222038 : CertTree := (.conflictDup 2 4 6 8)
theorem t222038_ok : checkTreeNode 11 72 15 [1,7,5,14,3,0,10,9,2,4] [] [] t222038 = true := by
  decide +kernel
def t222037 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222037_ok : checkTreeNode 11 72 15 [1,7,5,0,3,0,10,9,2,4] [14] [] t222037 = true := by
  decide +kernel
def t222001 : CertTree := (.conflictDup 2 5 5 7)
theorem t222001_ok : checkTreeNode 11 72 15 [1,0,10,3,9,8,14,5,2,4] [] [] t222001 = true := by
  decide +kernel
def t222000 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222000_ok : checkTreeNode 11 72 15 [1,14,10,3,9,8,0,5,2,4] [] [] t222000 = true := by
  decide +kernel
def t221999 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t221999_ok : checkTreeNode 11 72 15 [1,0,10,3,9,8,0,5,2,4] [14] [] t221999 = true := by
  decide +kernel
def t221998 : CertTree := (.conflictDup 3 6 6 9)
theorem t221998_ok : checkTreeNode 11 72 15 [1,0,9,3,10,8,14,5,2,4] [] [] t221998 = true := by
  decide +kernel
def t221997 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t221997_ok : checkTreeNode 11 72 15 [1,14,9,3,10,8,0,5,2,4] [] [] t221997 = true := by
  decide +kernel
def t221996 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t221996_ok : checkTreeNode 11 72 15 [1,0,9,3,10,8,0,5,2,4] [14] [] t221996 = true := by
  decide +kernel
def t221995 : CertTree := (.conflictDup 1 3 6 10)
theorem t221995_ok : checkTreeNode 11 72 15 [1,9,14,3,13,8,12,5,2,4] [] [] t221995 = true := by
  decide +kernel
def t221994 : CertTree := (.dual 1 [] [])
theorem t221994_ok : checkTreeNode 11 72 15 [1,9,0,3,13,8,12,5,2,4] [14] [] t221994 = true := by
  decide +kernel
def t221993 : CertTree := (.advance 7 10 t226567)
theorem t221993_ok : checkTreeNode 11 72 15 [1,7,0,3,10,12,5,9,2,4] [] [] t221993 = true := by
  dsimp only [t221993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226567_ok]
  decide +kernel
def t211413 : CertTree := (.advance 0 3 t222040)
theorem t211413_ok : checkTreeNode 11 72 14 [1,8,5,12,3,7,11,0,2,4] [] [] t211413 = true := by
  dsimp only [t211413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222040_ok]
  decide +kernel
def t211412 : CertTree := (.conflictDup 2 5 7 9)
theorem t211412_ok : checkTreeNode 11 72 14 [1,0,5,7,3,8,9,13,2,4] [] [] t211412 = true := by
  decide +kernel
def t211411 : CertTree := (.conflictDup 1 3 3 6)
theorem t211411_ok : checkTreeNode 11 72 14 [1,13,5,7,3,8,9,0,2,4] [] [] t211411 = true := by
  decide +kernel
def t211410 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t211410_ok : checkTreeNode 11 72 14 [1,0,5,7,3,8,9,0,2,4] [13] [] t211410 = true := by
  decide +kernel
def t211409 : CertTree := (.branch false t222037 [(3,t222038),(5,t222039)])
theorem t211409_ok : checkTreeNode 11 72 14 [1,7,5,0,3,0,10,9,2,4] [] [] t211409 = true := by
  dsimp only [t211409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222037_ok,t222038_ok,t222039_ok]
  decide +kernel
def t211335 : CertTree := (.branch false t221999 [(1,t222000),(6,t222001)])
theorem t211335_ok : checkTreeNode 11 72 14 [1,0,10,3,9,8,0,5,2,4] [] [] t211335 = true := by
  dsimp only [t211335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221999_ok,t222000_ok,t222001_ok]
  decide +kernel
def t211334 : CertTree := (.conflictDup 4 6 6 10)
theorem t211334_ok : checkTreeNode 11 72 14 [1,0,9,3,13,8,10,5,2,4] [] [] t211334 = true := by
  decide +kernel
def t211333 : CertTree := (.conflictDup 1 4 5 9)
theorem t211333_ok : checkTreeNode 11 72 14 [1,13,9,3,0,8,10,5,2,4] [] [] t211333 = true := by
  decide +kernel
def t211332 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t211332_ok : checkTreeNode 11 72 14 [1,0,9,3,0,8,10,5,2,4] [13] [] t211332 = true := by
  decide +kernel
def t211331 : CertTree := (.branch false t221996 [(1,t221997),(6,t221998)])
theorem t211331_ok : checkTreeNode 11 72 14 [1,0,9,3,10,8,0,5,2,4] [] [] t211331 = true := by
  dsimp only [t211331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221996_ok,t221997_ok,t221998_ok]
  decide +kernel
def t211330 : CertTree := (.branch false t221994 [(2,t221995)])
theorem t211330_ok : checkTreeNode 11 72 14 [1,9,0,3,13,8,12,5,2,4] [] [] t211330 = true := by
  dsimp only [t211330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221994_ok,t221995_ok]
  decide +kernel
def t211329 : CertTree := (.conflictDup 0 3 6 10)
theorem t211329_ok : checkTreeNode 11 72 14 [1,9,13,3,0,8,12,5,2,4] [] [] t211329 = true := by
  decide +kernel
def t211328 : CertTree := (.dual 2 [(2,p 0x294a)] [])
theorem t211328_ok : checkTreeNode 11 72 14 [1,9,0,3,0,8,12,5,2,4] [13] [] t211328 = true := by
  decide +kernel
def t211327 : CertTree := (.conflictDup 4 6 6 9)
theorem t211327_ok : checkTreeNode 11 72 14 [1,9,0,3,12,8,13,5,2,4] [] [] t211327 = true := by
  decide +kernel
def t211326 : CertTree := (.conflictDup 0 3 3 6)
theorem t211326_ok : checkTreeNode 11 72 14 [1,9,13,3,12,8,0,5,2,4] [] [] t211326 = true := by
  decide +kernel
def t211325 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211325_ok : checkTreeNode 11 72 14 [1,9,0,3,12,8,0,5,2,4] [13] [] t211325 = true := by
  decide +kernel
def t211324 : CertTree := (.conflictDup 1 4 6 10)
theorem t211324_ok : checkTreeNode 11 72 14 [1,9,12,3,0,8,13,5,2,4] [] [] t211324 = true := by
  decide +kernel
def t211323 : CertTree := (.conflictDup 1 3 4 6)
theorem t211323_ok : checkTreeNode 11 72 14 [1,9,12,3,13,8,0,5,2,4] [] [] t211323 = true := by
  decide +kernel
def t211322 : CertTree := (.dual 1 [] [])
theorem t211322_ok : checkTreeNode 11 72 14 [1,9,12,3,0,8,0,5,2,4] [13] [] t211322 = true := by
  decide +kernel
def t211321 : CertTree := (.conflictDup 4 6 7 9)
theorem t211321_ok : checkTreeNode 11 72 14 [1,9,0,3,8,7,5,13,2,4] [] [] t211321 = true := by
  decide +kernel
def t211320 : CertTree := (.conflictDup 0 3 3 7)
theorem t211320_ok : checkTreeNode 11 72 14 [1,9,13,3,8,7,5,0,2,4] [] [] t211320 = true := by
  decide +kernel
def t211319 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t211319_ok : checkTreeNode 11 72 14 [1,9,0,3,8,7,5,0,2,4] [13] [] t211319 = true := by
  decide +kernel
def t211318 : CertTree := (.conflictDup 1 4 6 9)
theorem t211318_ok : checkTreeNode 11 72 14 [1,9,8,3,0,7,5,13,2,4] [] [] t211318 = true := by
  decide +kernel
def t211317 : CertTree := (.conflictDup 1 4 4 6)
theorem t211317_ok : checkTreeNode 11 72 14 [1,9,8,3,13,7,5,0,2,4] [] [] t211317 = true := by
  decide +kernel
def t211316 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t211316_ok : checkTreeNode 11 72 14 [1,9,8,3,0,7,5,0,2,4] [13] [] t211316 = true := by
  decide +kernel
def t211315 : CertTree := (.conflictDup 0 4 7 10)
theorem t211315_ok : checkTreeNode 11 72 14 [1,8,7,3,11,12,5,13,2,4] [] [] t211315 = true := by
  decide +kernel
def t211314 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211314_ok : checkTreeNode 11 72 14 [1,8,7,3,11,12,5,0,2,4] [13] [] t211314 = true := by
  decide +kernel
def t211313 : CertTree := (.advance 6 8 t221993)
theorem t211313_ok : checkTreeNode 11 72 14 [1,7,0,3,10,12,5,9,2,4] [] [] t211313 = true := by
  dsimp only [t211313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221993_ok]
  decide +kernel
def t211312 : CertTree := (.conflictDup 1 4 7 10)
theorem t211312_ok : checkTreeNode 11 72 14 [1,7,9,3,11,10,5,13,2,4] [] [] t211312 = true := by
  decide +kernel
def t211311 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211311_ok : checkTreeNode 11 72 14 [1,7,9,3,11,10,5,0,2,4] [13] [] t211311 = true := by
  decide +kernel
def t190581 : CertTree := (.conflictDup 3 6 6 10)
theorem t190581_ok : checkTreeNode 11 72 13 [1,0,5,12,3,8,10,7,2,4] [] [] t190581 = true := by
  decide +kernel
def t190580 : CertTree := (.conflictDup 0 2 7 10)
theorem t190580_ok : checkTreeNode 11 72 13 [1,12,5,0,3,8,10,7,2,4] [] [] t190580 = true := by
  decide +kernel
def t190579 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t190579_ok : checkTreeNode 11 72 13 [1,0,5,0,3,8,10,7,2,4] [12] [] t190579 = true := by
  decide +kernel
def t190578 : CertTree := (.conflictDup 1 3 7 9)
theorem t190578_ok : checkTreeNode 11 72 13 [1,9,5,8,3,0,7,12,2,4] [] [] t190578 = true := by
  decide +kernel
def t190577 : CertTree := (.conflictDup 1 4 4 7)
theorem t190577_ok : checkTreeNode 11 72 13 [1,9,5,8,3,12,7,0,2,4] [] [] t190577 = true := by
  decide +kernel
def t190576 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t190576_ok : checkTreeNode 11 72 13 [1,9,5,8,3,0,7,0,2,4] [12] [] t190576 = true := by
  decide +kernel
def t190575 : CertTree := (.conflictDup 5 7 7 10)
theorem t190575_ok : checkTreeNode 11 72 13 [1,8,5,0,3,7,11,12,2,4] [] [] t190575 = true := by
  decide +kernel
def t190574 : CertTree := (.advance 1 3 t211413)
theorem t190574_ok : checkTreeNode 11 72 13 [1,8,5,12,3,7,11,0,2,4] [] [] t190574 = true := by
  dsimp only [t190574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211413_ok]
  decide +kernel
def t190573 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t190573_ok : checkTreeNode 11 72 13 [1,8,5,0,3,7,11,0,2,4] [12] [] t190573 = true := by
  decide +kernel
def t190572 : CertTree := (.branch false t211410 [(1,t211411),(7,t211412)])
theorem t190572_ok : checkTreeNode 11 72 13 [1,0,5,7,3,8,9,0,2,4] [] [] t190572 = true := by
  dsimp only [t190572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211410_ok,t211411_ok,t211412_ok]
  decide +kernel
def t190571 : CertTree := (.advance 0 3 t211409)
theorem t190571_ok : checkTreeNode 11 72 13 [1,7,5,0,3,0,10,9,2,4] [] [] t190571 = true := by
  dsimp only [t190571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211409_ok]
  decide +kernel
def t190428 : CertTree := (.advance 2 4 t211335)
theorem t190428_ok : checkTreeNode 11 72 13 [1,0,10,3,9,8,0,5,2,4] [] [] t190428 = true := by
  dsimp only [t190428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211335_ok]
  decide +kernel
def t190427 : CertTree := (.branch false t211332 [(1,t211333),(4,t211334)])
theorem t190427_ok : checkTreeNode 11 72 13 [1,0,9,3,0,8,10,5,2,4] [] [] t190427 = true := by
  dsimp only [t190427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211332_ok,t211333_ok,t211334_ok]
  decide +kernel
def t190426 : CertTree := (.advance 3 5 t211331)
theorem t190426_ok : checkTreeNode 11 72 13 [1,0,9,3,10,8,0,5,2,4] [] [] t190426 = true := by
  dsimp only [t190426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211331_ok]
  decide +kernel
def t190425 : CertTree := (.branch false t211328 [(2,t211329),(4,t211330)])
theorem t190425_ok : checkTreeNode 11 72 13 [1,9,0,3,0,8,12,5,2,4] [] [] t190425 = true := by
  dsimp only [t190425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211328_ok,t211329_ok,t211330_ok]
  decide +kernel
def t190424 : CertTree := (.branch false t211325 [(2,t211326),(6,t211327)])
theorem t190424_ok : checkTreeNode 11 72 13 [1,9,0,3,12,8,0,5,2,4] [] [] t190424 = true := by
  dsimp only [t190424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211325_ok,t211326_ok,t211327_ok]
  decide +kernel
def t190423 : CertTree := (.branch false t211322 [(4,t211323),(6,t211324)])
theorem t190423_ok : checkTreeNode 11 72 13 [1,9,12,3,0,8,0,5,2,4] [] [] t190423 = true := by
  dsimp only [t190423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211322_ok,t211323_ok,t211324_ok]
  decide +kernel
def t190422 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t190422_ok : checkTreeNode 11 72 13 [1,9,0,3,0,8,0,5,2,4] [12] [] t190422 = true := by
  decide +kernel
def t190421 : CertTree := (.branch false t211319 [(2,t211320),(7,t211321)])
theorem t190421_ok : checkTreeNode 11 72 13 [1,9,0,3,8,7,5,0,2,4] [] [] t190421 = true := by
  dsimp only [t190421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211319_ok,t211320_ok,t211321_ok]
  decide +kernel
def t190420 : CertTree := (.branch false t211316 [(4,t211317),(7,t211318)])
theorem t190420_ok : checkTreeNode 11 72 13 [1,9,8,3,0,7,5,0,2,4] [] [] t190420 = true := by
  dsimp only [t190420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211316_ok,t211317_ok,t211318_ok]
  decide +kernel
def t190419 : CertTree := (.conflictDup 2 5 7 10)
theorem t190419_ok : checkTreeNode 11 72 13 [1,0,8,3,7,9,5,12,2,4] [] [] t190419 = true := by
  decide +kernel
def t190418 : CertTree := (.conflictDup 0 3 4 7)
theorem t190418_ok : checkTreeNode 11 72 13 [1,12,8,3,7,9,5,0,2,4] [] [] t190418 = true := by
  decide +kernel
def t190417 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190417_ok : checkTreeNode 11 72 13 [1,0,8,3,7,9,5,0,2,4] [12] [] t190417 = true := by
  decide +kernel
def t190416 : CertTree := (.conflictDup 5 7 7 10)
theorem t190416_ok : checkTreeNode 11 72 13 [1,8,0,3,7,12,5,11,2,4] [] [] t190416 = true := by
  decide +kernel
def t190415 : CertTree := (.conflictDup 2 5 6 10)
theorem t190415_ok : checkTreeNode 11 72 13 [1,8,12,3,7,0,5,11,2,4] [] [] t190415 = true := by
  decide +kernel
def t190414 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t190414_ok : checkTreeNode 11 72 13 [1,8,0,3,7,0,5,11,2,4] [12] [] t190414 = true := by
  decide +kernel
def t190413 : CertTree := (.conflictDup 4 6 7 10)
theorem t190413_ok : checkTreeNode 11 72 13 [1,8,0,3,7,11,5,12,2,4] [] [] t190413 = true := by
  decide +kernel
def t190412 : CertTree := (.conflictDup 1 4 4 7)
theorem t190412_ok : checkTreeNode 11 72 13 [1,8,12,3,7,11,5,0,2,4] [] [] t190412 = true := by
  decide +kernel
def t190411 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t190411_ok : checkTreeNode 11 72 13 [1,8,0,3,7,11,5,0,2,4] [12] [] t190411 = true := by
  decide +kernel
def t190410 : CertTree := (.conflictDup 2 4 7 9)
theorem t190410_ok : checkTreeNode 11 72 13 [1,8,11,3,7,0,5,12,2,4] [] [] t190410 = true := by
  decide +kernel
def t190409 : CertTree := (.conflictDup 1 3 4 6)
theorem t190409_ok : checkTreeNode 11 72 13 [1,8,11,3,7,12,5,0,2,4] [] [] t190409 = true := by
  decide +kernel
def t190408 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t190408_ok : checkTreeNode 11 72 13 [1,8,11,3,7,0,5,0,2,4] [12] [] t190408 = true := by
  decide +kernel
def t190407 : CertTree := (.conflictDup 2 5 7 10)
theorem t190407_ok : checkTreeNode 11 72 13 [1,0,7,3,8,9,5,12,2,4] [] [] t190407 = true := by
  decide +kernel
def t190406 : CertTree := (.conflictDup 1 4 4 7)
theorem t190406_ok : checkTreeNode 11 72 13 [1,12,7,3,8,9,5,0,2,4] [] [] t190406 = true := by
  decide +kernel
def t190405 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190405_ok : checkTreeNode 11 72 13 [1,0,7,3,8,9,5,0,2,4] [12] [] t190405 = true := by
  decide +kernel
def t190404 : CertTree := (.conflictDup 1 4 7 10)
theorem t190404_ok : checkTreeNode 11 72 13 [1,8,7,3,11,0,5,12,2,4] [] [] t190404 = true := by
  decide +kernel
def t190403 : CertTree := (.branch false t211314 [(7,t211315)])
theorem t190403_ok : checkTreeNode 11 72 13 [1,8,7,3,11,12,5,0,2,4] [] [] t190403 = true := by
  dsimp only [t190403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211314_ok,t211315_ok]
  decide +kernel
def t190402 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t190402_ok : checkTreeNode 11 72 13 [1,8,7,3,11,0,5,0,2,4] [12] [] t190402 = true := by
  decide +kernel
def t190401 : CertTree := (.advance 3 5 t211313)
theorem t190401_ok : checkTreeNode 11 72 13 [1,7,0,3,10,12,5,9,2,4] [] [] t190401 = true := by
  dsimp only [t190401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211313_ok]
  decide +kernel
def t190400 : CertTree := (.conflictDup 2 4 7 10)
theorem t190400_ok : checkTreeNode 11 72 13 [1,7,12,3,10,0,5,9,2,4] [] [] t190400 = true := by
  decide +kernel
def t190399 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190399_ok : checkTreeNode 11 72 13 [1,7,0,3,10,0,5,9,2,4] [12] [] t190399 = true := by
  decide +kernel
def t190398 : CertTree := (.branch false t211311 [(7,t211312)])
theorem t190398_ok : checkTreeNode 11 72 13 [1,7,9,3,11,10,5,0,2,4] [] [] t190398 = true := by
  dsimp only [t190398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211311_ok,t211312_ok]
  decide +kernel
def t160865 : CertTree := (.branch false t190579 [(1,t190580),(3,t190581)])
theorem t160865_ok : checkTreeNode 11 72 12 [1,0,5,0,3,8,10,7,2,4] [] [] t160865 = true := by
  dsimp only [t160865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190579_ok,t190580_ok,t190581_ok]
  decide +kernel
def t160864 : CertTree := (.branch false t190576 [(5,t190577),(7,t190578)])
theorem t160864_ok : checkTreeNode 11 72 12 [1,9,5,8,3,0,7,0,2,4] [] [] t160864 = true := by
  dsimp only [t160864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190576_ok,t190577_ok,t190578_ok]
  decide +kernel
def t160863 : CertTree := (.conflictDup 0 3 4 6)
theorem t160863_ok : checkTreeNode 11 72 12 [1,8,5,0,3,11,7,10,2,4] [] [] t160863 = true := by
  decide +kernel
def t160862 : CertTree := (.conflictDup 2 4 7 10)
theorem t160862_ok : checkTreeNode 11 72 12 [1,8,5,11,3,0,7,10,2,4] [] [] t160862 = true := by
  decide +kernel
def t160861 : CertTree := (.dual 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] [])
theorem t160861_ok : checkTreeNode 11 72 12 [1,8,5,0,3,0,7,10,2,4] [11] [] t160861 = true := by
  decide +kernel
def t160860 : CertTree := (.conflictDup 2 5 7 10)
theorem t160860_ok : checkTreeNode 11 72 12 [1,0,5,9,3,7,8,11,2,4] [] [] t160860 = true := by
  decide +kernel
def t160859 : CertTree := (.conflictDup 0 2 3 5)
theorem t160859_ok : checkTreeNode 11 72 12 [1,11,5,9,3,7,8,0,2,4] [] [] t160859 = true := by
  decide +kernel
def t160858 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160858_ok : checkTreeNode 11 72 12 [1,0,5,9,3,7,8,0,2,4] [11] [] t160858 = true := by
  decide +kernel
def t160857 : CertTree := (.conflictDup 1 3 7 9)
theorem t160857_ok : checkTreeNode 11 72 12 [1,8,5,0,3,7,0,11,2,4] [] [] t160857 = true := by
  decide +kernel
def t160856 : CertTree := (.branch false t190573 [(3,t190574),(7,t190575)])
theorem t160856_ok : checkTreeNode 11 72 12 [1,8,5,0,3,7,11,0,2,4] [] [] t160856 = true := by
  dsimp only [t160856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190573_ok,t190574_ok,t190575_ok]
  decide +kernel
def t160855 : CertTree := (.conflictDup 0 3 3 5)
theorem t160855_ok : checkTreeNode 11 72 12 [1,8,5,11,3,7,0,0,2,4] [] [] t160855 = true := by
  decide +kernel
def t160854 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t160854_ok : checkTreeNode 11 72 12 [1,8,5,0,3,7,0,0,2,4] [11] [] t160854 = true := by
  decide +kernel
def t160853 : CertTree := (.advance 2 4 t190572)
theorem t160853_ok : checkTreeNode 11 72 12 [1,0,5,7,3,8,9,0,2,4] [] [] t160853 = true := by
  dsimp only [t160853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190572_ok]
  decide +kernel
def t160852 : CertTree := (.advance 1 3 t190571)
theorem t160852_ok : checkTreeNode 11 72 12 [1,7,5,0,3,0,10,9,2,4] [] [] t160852 = true := by
  dsimp only [t160852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190571_ok]
  decide +kernel
def t160704 : CertTree := (.advance 3 5 t190428)
theorem t160704_ok : checkTreeNode 11 72 12 [1,0,10,3,9,8,0,5,2,4] [] [] t160704 = true := by
  dsimp only [t160704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190428_ok]
  decide +kernel
def t160703 : CertTree := (.advance 2 4 t190427)
theorem t160703_ok : checkTreeNode 11 72 12 [1,0,9,3,0,8,10,5,2,4] [] [] t160703 = true := by
  dsimp only [t160703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190427_ok]
  decide +kernel
def t160702 : CertTree := (.advance 2 4 t190426)
theorem t160702_ok : checkTreeNode 11 72 12 [1,0,9,3,10,8,0,5,2,4] [] [] t160702 = true := by
  dsimp only [t160702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190426_ok]
  decide +kernel
def t160701 : CertTree := (.branch false t190422 [(2,t190423),(4,t190424),(6,t190425)])
theorem t160701_ok : checkTreeNode 11 72 12 [1,9,0,3,0,8,0,5,2,4] [] [] t160701 = true := by
  dsimp only [t160701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190422_ok,t190423_ok,t190424_ok,t190425_ok]
  decide +kernel
def t160700 : CertTree := (.advance 5 7 t190421)
theorem t160700_ok : checkTreeNode 11 72 12 [1,9,0,3,8,7,5,0,2,4] [] [] t160700 = true := by
  dsimp only [t160700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190421_ok]
  decide +kernel
def t160699 : CertTree := (.advance 5 7 t190420)
theorem t160699_ok : checkTreeNode 11 72 12 [1,9,8,3,0,7,5,0,2,4] [] [] t160699 = true := by
  dsimp only [t160699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190420_ok]
  decide +kernel
def t160698 : CertTree := (.conflictDup 4 6 7 10)
theorem t160698_ok : checkTreeNode 11 72 12 [1,8,0,3,10,7,5,11,2,4] [] [] t160698 = true := by
  decide +kernel
def t160697 : CertTree := (.conflictDup 1 4 4 7)
theorem t160697_ok : checkTreeNode 11 72 12 [1,8,11,3,10,7,5,0,2,4] [] [] t160697 = true := by
  decide +kernel
def t160696 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t160696_ok : checkTreeNode 11 72 12 [1,8,0,3,10,7,5,0,2,4] [11] [] t160696 = true := by
  decide +kernel
def t160695 : CertTree := (.conflictDup 2 4 7 9)
theorem t160695_ok : checkTreeNode 11 72 12 [1,8,10,3,0,7,5,11,2,4] [] [] t160695 = true := by
  decide +kernel
def t160694 : CertTree := (.conflictDup 1 3 4 6)
theorem t160694_ok : checkTreeNode 11 72 12 [1,8,10,3,11,7,5,0,2,4] [] [] t160694 = true := by
  decide +kernel
def t160693 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e3948),(1428,p 0x294a)] [])
theorem t160693_ok : checkTreeNode 11 72 12 [1,8,10,3,0,7,5,0,2,4] [11] [] t160693 = true := by
  decide +kernel
def t160692 : CertTree := (.conflictDup 5 7 7 9)
theorem t160692_ok : checkTreeNode 11 72 12 [1,0,9,3,7,8,5,11,2,4] [] [] t160692 = true := by
  decide +kernel
def t160691 : CertTree := (.conflictDup 1 3 4 7)
theorem t160691_ok : checkTreeNode 11 72 12 [1,11,9,3,7,8,5,0,2,4] [] [] t160691 = true := by
  decide +kernel
def t160690 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160690_ok : checkTreeNode 11 72 12 [1,0,9,3,7,8,5,0,2,4] [11] [] t160690 = true := by
  decide +kernel
def t160689 : CertTree := (.branch false t190417 [(1,t190418),(7,t190419)])
theorem t160689_ok : checkTreeNode 11 72 12 [1,0,8,3,7,9,5,0,2,4] [] [] t160689 = true := by
  dsimp only [t160689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190417_ok,t190418_ok,t190419_ok]
  decide +kernel
def t160688 : CertTree := (.branch false t190414 [(2,t190415),(5,t190416)])
theorem t160688_ok : checkTreeNode 11 72 12 [1,8,0,3,7,0,5,11,2,4] [] [] t160688 = true := by
  dsimp only [t160688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190414_ok,t190415_ok,t190416_ok]
  decide +kernel
def t160687 : CertTree := (.branch false t190411 [(2,t190412),(7,t190413)])
theorem t160687_ok : checkTreeNode 11 72 12 [1,8,0,3,7,11,5,0,2,4] [] [] t160687 = true := by
  dsimp only [t160687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190411_ok,t190412_ok,t190413_ok]
  decide +kernel
def t160686 : CertTree := (.branch false t190408 [(5,t190409),(7,t190410)])
theorem t160686_ok : checkTreeNode 11 72 12 [1,8,11,3,7,0,5,0,2,4] [] [] t160686 = true := by
  dsimp only [t160686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190408_ok,t190409_ok,t190410_ok]
  decide +kernel
def t160685 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t160685_ok : checkTreeNode 11 72 12 [1,8,0,3,7,0,5,0,2,4] [11] [] t160685 = true := by
  decide +kernel
def t160684 : CertTree := (.conflictDup 4 6 7 10)
theorem t160684_ok : checkTreeNode 11 72 12 [1,0,7,3,9,8,5,11,2,4] [] [] t160684 = true := by
  decide +kernel
def t160683 : CertTree := (.conflictDup 0 4 4 7)
theorem t160683_ok : checkTreeNode 11 72 12 [1,11,7,3,9,8,5,0,2,4] [] [] t160683 = true := by
  decide +kernel
def t160682 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160682_ok : checkTreeNode 11 72 12 [1,0,7,3,9,8,5,0,2,4] [11] [] t160682 = true := by
  decide +kernel
def t160681 : CertTree := (.branch false t190405 [(1,t190406),(7,t190407)])
theorem t160681_ok : checkTreeNode 11 72 12 [1,0,7,3,8,9,5,0,2,4] [] [] t160681 = true := by
  dsimp only [t160681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190405_ok,t190406_ok,t190407_ok]
  decide +kernel
def t160680 : CertTree := (.conflictDup 1 4 6 9)
theorem t160680_ok : checkTreeNode 11 72 12 [1,8,7,3,0,0,5,11,2,4] [] [] t160680 = true := by
  decide +kernel
def t160679 : CertTree := (.conflictDup 0 3 5 7)
theorem t160679_ok : checkTreeNode 11 72 12 [1,8,7,3,0,11,5,0,2,4] [] [] t160679 = true := by
  decide +kernel
def t160678 : CertTree := (.branch false t190402 [(5,t190403),(7,t190404)])
theorem t160678_ok : checkTreeNode 11 72 12 [1,8,7,3,11,0,5,0,2,4] [] [] t160678 = true := by
  dsimp only [t160678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190402_ok,t190403_ok,t190404_ok]
  decide +kernel
def t160677 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t160677_ok : checkTreeNode 11 72 12 [1,8,7,3,0,0,5,0,2,4] [11] [] t160677 = true := by
  decide +kernel
def t160676 : CertTree := (.branch false t190399 [(2,t190400),(5,t190401)])
theorem t160676_ok : checkTreeNode 11 72 12 [1,7,0,3,10,0,5,9,2,4] [] [] t160676 = true := by
  dsimp only [t160676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190399_ok,t190400_ok,t190401_ok]
  decide +kernel
def t160675 : CertTree := (.conflictDup 3 5 5 7)
theorem t160675_ok : checkTreeNode 11 72 12 [1,7,0,3,11,9,5,10,2,4] [] [] t160675 = true := by
  decide +kernel
def t160674 : CertTree := (.conflictDup 1 4 6 10)
theorem t160674_ok : checkTreeNode 11 72 12 [1,7,11,3,0,9,5,10,2,4] [] [] t160674 = true := by
  decide +kernel
def t160673 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160673_ok : checkTreeNode 11 72 12 [1,7,0,3,0,9,5,10,2,4] [11] [] t160673 = true := by
  decide +kernel
def t160672 : CertTree := (.conflictDup 3 5 7 9)
theorem t160672_ok : checkTreeNode 11 72 12 [1,7,0,3,10,9,5,11,2,4] [] [] t160672 = true := by
  decide +kernel
def t160671 : CertTree := (.conflictDup 2 4 5 7)
theorem t160671_ok : checkTreeNode 11 72 12 [1,7,11,3,10,9,5,0,2,4] [] [] t160671 = true := by
  decide +kernel
def t160670 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t160670_ok : checkTreeNode 11 72 12 [1,7,0,3,10,9,5,0,2,4] [11] [] t160670 = true := by
  decide +kernel
def t160669 : CertTree := (.conflictDup 1 3 7 10)
theorem t160669_ok : checkTreeNode 11 72 12 [1,7,10,3,0,9,5,11,2,4] [] [] t160669 = true := by
  decide +kernel
def t160668 : CertTree := (.conflictDup 3 5 5 7)
theorem t160668_ok : checkTreeNode 11 72 12 [1,7,10,3,11,9,5,0,2,4] [] [] t160668 = true := by
  decide +kernel
def t160667 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t160667_ok : checkTreeNode 11 72 12 [1,7,10,3,0,9,5,0,2,4] [11] [] t160667 = true := by
  decide +kernel
def t160666 : CertTree := (.conflictDup 3 6 6 10)
theorem t160666_ok : checkTreeNode 11 72 12 [1,7,0,3,9,10,5,11,2,4] [] [] t160666 = true := by
  decide +kernel
def t160665 : CertTree := (.conflictDup 0 3 4 6)
theorem t160665_ok : checkTreeNode 11 72 12 [1,7,11,3,9,10,5,0,2,4] [] [] t160665 = true := by
  decide +kernel
def t160664 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t160664_ok : checkTreeNode 11 72 12 [1,7,0,3,9,10,5,0,2,4] [11] [] t160664 = true := by
  decide +kernel
def t160663 : CertTree := (.conflictDup 1 3 7 10)
theorem t160663_ok : checkTreeNode 11 72 12 [1,7,10,3,9,0,5,11,2,4] [] [] t160663 = true := by
  decide +kernel
def t160662 : CertTree := (.conflictDup 1 4 4 6)
theorem t160662_ok : checkTreeNode 11 72 12 [1,7,10,3,9,11,5,0,2,4] [] [] t160662 = true := by
  decide +kernel
def t160661 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t160661_ok : checkTreeNode 11 72 12 [1,7,10,3,9,0,5,0,2,4] [11] [] t160661 = true := by
  decide +kernel
def t160660 : CertTree := (.conflictDup 0 3 7 10)
theorem t160660_ok : checkTreeNode 11 72 12 [1,7,9,3,0,10,5,11,2,4] [] [] t160660 = true := by
  decide +kernel
def t160659 : CertTree := (.advance 2 4 t190398)
theorem t160659_ok : checkTreeNode 11 72 12 [1,7,9,3,11,10,5,0,2,4] [] [] t160659 = true := by
  dsimp only [t160659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190398_ok]
  decide +kernel
def t160658 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t160658_ok : checkTreeNode 11 72 12 [1,7,9,3,0,10,5,0,2,4] [11] [] t160658 = true := by
  decide +kernel
def t160657 : CertTree := (.conflictDup 0 3 7 10)
theorem t160657_ok : checkTreeNode 11 72 12 [1,7,9,3,10,0,5,11,2,4] [] [] t160657 = true := by
  decide +kernel
def t160656 : CertTree := (.conflictDup 1 3 5 7)
theorem t160656_ok : checkTreeNode 11 72 12 [1,7,9,3,10,11,5,0,2,4] [] [] t160656 = true := by
  decide +kernel
def t160655 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t160655_ok : checkTreeNode 11 72 12 [1,7,9,3,10,0,5,0,2,4] [11] [] t160655 = true := by
  decide +kernel
def t124552 : CertTree := (.conflictDup 4 6 7 10)
theorem t124552_ok : checkTreeNode 11 72 11 [1,0,5,0,3,10,8,7,2,4] [] [] t124552 = true := by
  decide +kernel
def t124551 : CertTree := (.conflictDup 3 5 7 10)
theorem t124551_ok : checkTreeNode 11 72 11 [1,0,5,10,3,0,8,7,2,4] [] [] t124551 = true := by
  decide +kernel
def t124550 : CertTree := (.conflictDup 1 3 6 8)
theorem t124550_ok : checkTreeNode 11 72 11 [1,10,5,0,3,0,8,7,2,4] [] [] t124550 = true := by
  decide +kernel
def t124549 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t124549_ok : checkTreeNode 11 72 11 [1,0,5,0,3,0,8,7,2,4] [10] [] t124549 = true := by
  decide +kernel
def t124548 : CertTree := (.advance 4 6 t160865)
theorem t124548_ok : checkTreeNode 11 72 11 [1,0,5,0,3,8,10,7,2,4] [] [] t124548 = true := by
  dsimp only [t124548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160865_ok]
  decide +kernel
def t124547 : CertTree := (.conflictDup 3 5 7 10)
theorem t124547_ok : checkTreeNode 11 72 11 [1,0,5,10,3,8,0,7,2,4] [] [] t124547 = true := by
  decide +kernel
def t124546 : CertTree := (.conflictDup 0 2 4 6)
theorem t124546_ok : checkTreeNode 11 72 11 [1,10,5,0,3,8,0,7,2,4] [] [] t124546 = true := by
  decide +kernel
def t124545 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t124545_ok : checkTreeNode 11 72 11 [1,0,5,0,3,8,0,7,2,4] [10] [] t124545 = true := by
  decide +kernel
def t124544 : CertTree := (.conflictDup 3 5 7 9)
theorem t124544_ok : checkTreeNode 11 72 11 [1,0,5,9,3,8,7,10,2,4] [] [] t124544 = true := by
  decide +kernel
def t124543 : CertTree := (.conflictDup 1 3 5 7)
theorem t124543_ok : checkTreeNode 11 72 11 [1,10,5,9,3,8,7,0,2,4] [] [] t124543 = true := by
  decide +kernel
def t124542 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t124542_ok : checkTreeNode 11 72 11 [1,0,5,9,3,8,7,0,2,4] [10] [] t124542 = true := by
  decide +kernel
def t124541 : CertTree := (.advance 3 5 t160864)
theorem t124541_ok : checkTreeNode 11 72 11 [1,9,5,8,3,0,7,0,2,4] [] [] t124541 = true := by
  dsimp only [t124541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160864_ok]
  decide +kernel
def t124540 : CertTree := (.branch false t160861 [(3,t160862),(5,t160863)])
theorem t124540_ok : checkTreeNode 11 72 11 [1,8,5,0,3,0,7,10,2,4] [] [] t124540 = true := by
  dsimp only [t124540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160861_ok,t160862_ok,t160863_ok]
  decide +kernel
def t124539 : CertTree := (.conflictDup 1 3 4 6)
theorem t124539_ok : checkTreeNode 11 72 11 [1,8,5,0,3,10,7,0,2,4] [] [] t124539 = true := by
  decide +kernel
def t124538 : CertTree := (.conflictDup 1 3 3 5)
theorem t124538_ok : checkTreeNode 11 72 11 [1,8,5,10,3,0,7,0,2,4] [] [] t124538 = true := by
  decide +kernel
def t124537 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t124537_ok : checkTreeNode 11 72 11 [1,8,5,0,3,0,7,0,2,4] [10] [] t124537 = true := by
  decide +kernel
def t124536 : CertTree := (.branch false t160858 [(1,t160859),(7,t160860)])
theorem t124536_ok : checkTreeNode 11 72 11 [1,0,5,9,3,7,8,0,2,4] [] [] t124536 = true := by
  dsimp only [t124536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160858_ok,t160859_ok,t160860_ok]
  decide +kernel
def t124535 : CertTree := (.branch false t160854 [(3,t160855),(6,t160856),(7,t160857)])
theorem t124535_ok : checkTreeNode 11 72 11 [1,8,5,0,3,7,0,0,2,4] [] [] t124535 = true := by
  dsimp only [t124535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160854_ok,t160855_ok,t160856_ok,t160857_ok]
  decide +kernel
def t124534 : CertTree := (.advance 4 6 t160853)
theorem t124534_ok : checkTreeNode 11 72 11 [1,0,5,7,3,8,9,0,2,4] [] [] t124534 = true := by
  dsimp only [t124534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160853_ok]
  decide +kernel
def t124533 : CertTree := (.advance 7 9 t160852)
theorem t124533_ok : checkTreeNode 11 72 11 [1,7,5,0,3,0,10,9,2,4] [] [] t124533 = true := by
  dsimp only [t124533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160852_ok]
  decide +kernel
def t124532 : CertTree := (.conflictDup 0 3 4 6)
theorem t124532_ok : checkTreeNode 11 72 11 [1,7,5,0,3,10,0,9,2,4] [] [] t124532 = true := by
  decide +kernel
def t124531 : CertTree := (.conflictDup 2 4 7 10)
theorem t124531_ok : checkTreeNode 11 72 11 [1,7,5,10,3,0,0,9,2,4] [] [] t124531 = true := by
  decide +kernel
def t124530 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t124530_ok : checkTreeNode 11 72 11 [1,7,5,0,3,0,0,9,2,4] [10] [] t124530 = true := by
  decide +kernel
def t124529 : CertTree := (.conflictDup 1 3 7 9)
theorem t124529_ok : checkTreeNode 11 72 11 [1,7,5,0,3,0,9,10,2,4] [] [] t124529 = true := by
  decide +kernel
def t124528 : CertTree := (.conflictDup 0 3 4 6)
theorem t124528_ok : checkTreeNode 11 72 11 [1,7,5,0,3,10,9,0,2,4] [] [] t124528 = true := by
  decide +kernel
def t124527 : CertTree := (.conflictDup 0 3 3 5)
theorem t124527_ok : checkTreeNode 11 72 11 [1,7,5,10,3,0,9,0,2,4] [] [] t124527 = true := by
  decide +kernel
def t124526 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t124526_ok : checkTreeNode 11 72 11 [1,7,5,0,3,0,9,0,2,4] [10] [] t124526 = true := by
  decide +kernel
def t124375 : CertTree := (.conflictDup 4 6 6 9)
theorem t124375_ok : checkTreeNode 11 72 11 [1,0,0,3,9,8,10,5,2,4] [] [] t124375 = true := by
  decide +kernel
def t124374 : CertTree := (.advance 7 10 t160704)
theorem t124374_ok : checkTreeNode 11 72 11 [1,0,10,3,9,8,0,5,2,4] [] [] t124374 = true := by
  dsimp only [t124374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160704_ok]
  decide +kernel
def t124373 : CertTree := (.conflictDup 0 2 7 10)
theorem t124373_ok : checkTreeNode 11 72 11 [1,10,0,3,9,8,0,5,2,4] [] [] t124373 = true := by
  decide +kernel
def t124372 : CertTree := (.dual 10004 [(78,p 0x1528e612728939069a2882),(310,p 0xa9273073945922082),(620,p 0x5493985922082),(310,p 0x5483985922082),(232,p 0x739c48a1082),(698,p 0xa1082)] [])
theorem t124372_ok : checkTreeNode 11 72 11 [1,0,0,3,9,8,0,5,2,4] [10] [] t124372 = true := by
  decide +kernel
def t124371 : CertTree := (.advance 7 10 t160703)
theorem t124371_ok : checkTreeNode 11 72 11 [1,0,9,3,0,8,10,5,2,4] [] [] t124371 = true := by
  dsimp only [t124371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160703_ok]
  decide +kernel
def t124370 : CertTree := (.advance 7 10 t160702)
theorem t124370_ok : checkTreeNode 11 72 11 [1,0,9,3,10,8,0,5,2,4] [] [] t124370 = true := by
  dsimp only [t124370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160702_ok]
  decide +kernel
def t124369 : CertTree := (.conflictDup 0 2 7 10)
theorem t124369_ok : checkTreeNode 11 72 11 [1,10,9,3,0,8,0,5,2,4] [] [] t124369 = true := by
  decide +kernel
def t124368 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124368_ok : checkTreeNode 11 72 11 [1,0,9,3,0,8,0,5,2,4] [10] [] t124368 = true := by
  decide +kernel
def t124367 : CertTree := (.advance 7 10 t160701)
theorem t124367_ok : checkTreeNode 11 72 11 [1,9,0,3,0,8,0,5,2,4] [] [] t124367 = true := by
  dsimp only [t124367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160701_ok]
  decide +kernel
def t124366 : CertTree := (.advance 3 5 t160700)
theorem t124366_ok : checkTreeNode 11 72 11 [1,9,0,3,8,7,5,0,2,4] [] [] t124366 = true := by
  dsimp only [t124366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160700_ok]
  decide +kernel
def t124365 : CertTree := (.advance 2 4 t160699)
theorem t124365_ok : checkTreeNode 11 72 11 [1,9,8,3,0,7,5,0,2,4] [] [] t124365 = true := by
  dsimp only [t124365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160699_ok]
  decide +kernel
def t124364 : CertTree := (.conflictDup 5 7 7 9)
theorem t124364_ok : checkTreeNode 11 72 11 [1,8,0,3,0,7,5,10,2,4] [] [] t124364 = true := by
  decide +kernel
def t124363 : CertTree := (.branch false t160696 [(2,t160697),(7,t160698)])
theorem t124363_ok : checkTreeNode 11 72 11 [1,8,0,3,10,7,5,0,2,4] [] [] t124363 = true := by
  dsimp only [t124363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160696_ok,t160697_ok,t160698_ok]
  decide +kernel
def t124362 : CertTree := (.branch false t160693 [(4,t160694),(7,t160695)])
theorem t124362_ok : checkTreeNode 11 72 11 [1,8,10,3,0,7,5,0,2,4] [] [] t124362 = true := by
  dsimp only [t124362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160693_ok,t160694_ok,t160695_ok]
  decide +kernel
def t124361 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t124361_ok : checkTreeNode 11 72 11 [1,8,0,3,0,7,5,0,2,4] [10] [] t124361 = true := by
  decide +kernel
def t124360 : CertTree := (.branch false t160690 [(1,t160691),(7,t160692)])
theorem t124360_ok : checkTreeNode 11 72 11 [1,0,9,3,7,8,5,0,2,4] [] [] t124360 = true := by
  dsimp only [t124360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160690_ok,t160691_ok,t160692_ok]
  decide +kernel
def t124359 : CertTree := (.advance 2 4 t160689)
theorem t124359_ok : checkTreeNode 11 72 11 [1,0,8,3,7,9,5,0,2,4] [] [] t124359 = true := by
  dsimp only [t124359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160689_ok]
  decide +kernel
def t124358 : CertTree := (.branch false t160685 [(2,t160686),(5,t160687),(7,t160688)])
theorem t124358_ok : checkTreeNode 11 72 11 [1,8,0,3,7,0,5,0,2,4] [] [] t124358 = true := by
  dsimp only [t124358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160685_ok,t160686_ok,t160687_ok,t160688_ok]
  decide +kernel
def t124357 : CertTree := (.branch false t160682 [(1,t160683),(7,t160684)])
theorem t124357_ok : checkTreeNode 11 72 11 [1,0,7,3,9,8,5,0,2,4] [] [] t124357 = true := by
  dsimp only [t124357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160682_ok,t160683_ok,t160684_ok]
  decide +kernel
def t124356 : CertTree := (.advance 3 5 t160681)
theorem t124356_ok : checkTreeNode 11 72 11 [1,0,7,3,8,9,5,0,2,4] [] [] t124356 = true := by
  dsimp only [t124356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160681_ok]
  decide +kernel
def t124355 : CertTree := (.branch false t160677 [(4,t160678),(5,t160679),(7,t160680)])
theorem t124355_ok : checkTreeNode 11 72 11 [1,8,7,3,0,0,5,0,2,4] [] [] t124355 = true := by
  dsimp only [t124355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160677_ok,t160678_ok,t160679_ok,t160680_ok]
  decide +kernel
def t124354 : CertTree := (.conflictDup 5 7 7 10)
theorem t124354_ok : checkTreeNode 11 72 11 [1,7,0,3,0,10,5,9,2,4] [] [] t124354 = true := by
  decide +kernel
def t124353 : CertTree := (.advance 7 9 t160676)
theorem t124353_ok : checkTreeNode 11 72 11 [1,7,0,3,10,0,5,9,2,4] [] [] t124353 = true := by
  dsimp only [t124353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160676_ok]
  decide +kernel
def t124352 : CertTree := (.conflictDup 1 4 6 10)
theorem t124352_ok : checkTreeNode 11 72 11 [1,7,10,3,0,0,5,9,2,4] [] [] t124352 = true := by
  decide +kernel
def t124351 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124351_ok : checkTreeNode 11 72 11 [1,7,0,3,0,0,5,9,2,4] [10] [] t124351 = true := by
  decide +kernel
def t124350 : CertTree := (.branch false t160673 [(2,t160674),(4,t160675)])
theorem t124350_ok : checkTreeNode 11 72 11 [1,7,0,3,0,9,5,10,2,4] [] [] t124350 = true := by
  dsimp only [t124350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160673_ok,t160674_ok,t160675_ok]
  decide +kernel
def t124349 : CertTree := (.branch false t160670 [(2,t160671),(7,t160672)])
theorem t124349_ok : checkTreeNode 11 72 11 [1,7,0,3,10,9,5,0,2,4] [] [] t124349 = true := by
  dsimp only [t124349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160670_ok,t160671_ok,t160672_ok]
  decide +kernel
def t124348 : CertTree := (.branch false t160667 [(4,t160668),(7,t160669)])
theorem t124348_ok : checkTreeNode 11 72 11 [1,7,10,3,0,9,5,0,2,4] [] [] t124348 = true := by
  dsimp only [t124348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160667_ok,t160668_ok,t160669_ok]
  decide +kernel
def t124347 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t124347_ok : checkTreeNode 11 72 11 [1,7,0,3,0,9,5,0,2,4] [10] [] t124347 = true := by
  decide +kernel
def t124346 : CertTree := (.conflictDup 3 5 7 9)
theorem t124346_ok : checkTreeNode 11 72 11 [1,7,0,3,9,0,5,10,2,4] [] [] t124346 = true := by
  decide +kernel
def t124345 : CertTree := (.branch false t160664 [(2,t160665),(7,t160666)])
theorem t124345_ok : checkTreeNode 11 72 11 [1,7,0,3,9,10,5,0,2,4] [] [] t124345 = true := by
  dsimp only [t124345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160664_ok,t160665_ok,t160666_ok]
  decide +kernel
def t124344 : CertTree := (.branch false t160661 [(5,t160662),(7,t160663)])
theorem t124344_ok : checkTreeNode 11 72 11 [1,7,10,3,9,0,5,0,2,4] [] [] t124344 = true := by
  dsimp only [t124344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160661_ok,t160662_ok,t160663_ok]
  decide +kernel
def t124343 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t124343_ok : checkTreeNode 11 72 11 [1,7,0,3,9,0,5,0,2,4] [10] [] t124343 = true := by
  decide +kernel
def t124342 : CertTree := (.conflictDup 1 3 7 10)
theorem t124342_ok : checkTreeNode 11 72 11 [1,7,9,3,0,0,5,10,2,4] [] [] t124342 = true := by
  decide +kernel
def t124341 : CertTree := (.branch false t160658 [(4,t160659),(7,t160660)])
theorem t124341_ok : checkTreeNode 11 72 11 [1,7,9,3,0,10,5,0,2,4] [] [] t124341 = true := by
  dsimp only [t124341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160658_ok,t160659_ok,t160660_ok]
  decide +kernel
def t124340 : CertTree := (.branch false t160655 [(5,t160656),(7,t160657)])
theorem t124340_ok : checkTreeNode 11 72 11 [1,7,9,3,10,0,5,0,2,4] [] [] t124340 = true := by
  dsimp only [t124340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160655_ok,t160656_ok,t160657_ok]
  decide +kernel
def t124339 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t124339_ok : checkTreeNode 11 72 11 [1,7,9,3,0,0,5,0,2,4] [10] [] t124339 = true := by
  decide +kernel
def t85682 : CertTree := (.branch false t124549 [(1,t124550),(3,t124551),(5,t124552)])
theorem t85682_ok : checkTreeNode 11 72 10 [1,0,5,0,3,0,8,7,2,4] [] [] t85682 = true := by
  dsimp only [t85682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124549_ok,t124550_ok,t124551_ok,t124552_ok]
  decide +kernel
def t85681 : CertTree := (.branch false t124545 [(1,t124546),(3,t124547),(6,t124548)])
theorem t85681_ok : checkTreeNode 11 72 10 [1,0,5,0,3,8,0,7,2,4] [] [] t85681 = true := by
  dsimp only [t85681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124545_ok,t124546_ok,t124547_ok,t124548_ok]
  decide +kernel
def t85680 : CertTree := (.dual 8 [(2,p 0xb14830e1882)] [])
theorem t85680_ok : checkTreeNode 11 72 10 [1,0,5,0,3,9,7,8,2,4] [] [] t85680 = true := by
  decide +kernel
def t85679 : CertTree := (.conflictDup 2 4 7 10)
theorem t85679_ok : checkTreeNode 11 72 10 [1,0,5,9,3,0,7,8,2,4] [] [] t85679 = true := by
  decide +kernel
def t85678 : CertTree := (.conflictDup 1 3 7 10)
theorem t85678_ok : checkTreeNode 11 72 10 [1,9,5,0,3,0,7,8,2,4] [] [] t85678 = true := by
  decide +kernel
def t85677 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t85677_ok : checkTreeNode 11 72 10 [1,0,5,0,3,0,7,8,2,4] [9] [] t85677 = true := by
  decide +kernel
def t85676 : CertTree := (.conflictDup 5 7 7 10)
theorem t85676_ok : checkTreeNode 11 72 10 [1,0,5,0,3,8,7,9,2,4] [] [] t85676 = true := by
  decide +kernel
def t85675 : CertTree := (.branch false t124542 [(1,t124543),(7,t124544)])
theorem t85675_ok : checkTreeNode 11 72 10 [1,0,5,9,3,8,7,0,2,4] [] [] t85675 = true := by
  dsimp only [t85675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124542_ok,t124543_ok,t124544_ok]
  decide +kernel
def t85674 : CertTree := (.conflictDup 0 3 5 7)
theorem t85674_ok : checkTreeNode 11 72 10 [1,9,5,0,3,8,7,0,2,4] [] [] t85674 = true := by
  decide +kernel
def t85673 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85673_ok : checkTreeNode 11 72 10 [1,0,5,0,3,8,7,0,2,4] [9] [] t85673 = true := by
  decide +kernel
def t85672 : CertTree := (.conflictDup 3 5 7 9)
theorem t85672_ok : checkTreeNode 11 72 10 [1,0,5,8,3,0,7,9,2,4] [] [] t85672 = true := by
  decide +kernel
def t85671 : CertTree := (.conflictDup 2 5 5 7)
theorem t85671_ok : checkTreeNode 11 72 10 [1,0,5,8,3,9,7,0,2,4] [] [] t85671 = true := by
  decide +kernel
def t85670 : CertTree := (.advance 0 2 t124541)
theorem t85670_ok : checkTreeNode 11 72 10 [1,9,5,8,3,0,7,0,2,4] [] [] t85670 = true := by
  dsimp only [t85670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124541_ok]
  decide +kernel
def t85669 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85669_ok : checkTreeNode 11 72 10 [1,0,5,8,3,0,7,0,2,4] [9] [] t85669 = true := by
  decide +kernel
def t85668 : CertTree := (.branch false t124537 [(3,t124538),(5,t124539),(7,t124540)])
theorem t85668_ok : checkTreeNode 11 72 10 [1,8,5,0,3,0,7,0,2,4] [] [] t85668 = true := by
  dsimp only [t85668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124537_ok,t124538_ok,t124539_ok,t124540_ok]
  decide +kernel
def t85667 : CertTree := (.conflictDup 5 7 7 10)
theorem t85667_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,8,9,2,4] [] [] t85667 = true := by
  decide +kernel
def t85666 : CertTree := (.advance 4 6 t124536)
theorem t85666_ok : checkTreeNode 11 72 10 [1,0,5,9,3,7,8,0,2,4] [] [] t85666 = true := by
  dsimp only [t85666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124536_ok]
  decide +kernel
def t85665 : CertTree := (.conflictDup 0 3 5 7)
theorem t85665_ok : checkTreeNode 11 72 10 [1,9,5,0,3,7,8,0,2,4] [] [] t85665 = true := by
  decide +kernel
def t85664 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85664_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,8,0,2,4] [9] [] t85664 = true := by
  decide +kernel
def t85663 : CertTree := (.conflictDup 3 5 7 9)
theorem t85663_ok : checkTreeNode 11 72 10 [1,0,5,8,3,7,0,9,2,4] [] [] t85663 = true := by
  decide +kernel
def t85662 : CertTree := (.conflictDup 2 5 5 7)
theorem t85662_ok : checkTreeNode 11 72 10 [1,0,5,8,3,7,9,0,2,4] [] [] t85662 = true := by
  decide +kernel
def t85661 : CertTree := (.conflictDup 0 2 4 6)
theorem t85661_ok : checkTreeNode 11 72 10 [1,9,5,8,3,7,0,0,2,4] [] [] t85661 = true := by
  decide +kernel
def t85660 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85660_ok : checkTreeNode 11 72 10 [1,0,5,8,3,7,0,0,2,4] [9] [] t85660 = true := by
  decide +kernel
def t85659 : CertTree := (.advance 4 6 t124535)
theorem t85659_ok : checkTreeNode 11 72 10 [1,8,5,0,3,7,0,0,2,4] [] [] t85659 = true := by
  dsimp only [t85659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124535_ok]
  decide +kernel
def t85658 : CertTree := (.conflictDup 2 5 7 10)
theorem t85658_ok : checkTreeNode 11 72 10 [1,0,5,7,3,0,8,9,2,4] [] [] t85658 = true := by
  decide +kernel
def t85657 : CertTree := (.conflictDup 2 4 4 6)
theorem t85657_ok : checkTreeNode 11 72 10 [1,0,5,7,3,9,8,0,2,4] [] [] t85657 = true := by
  decide +kernel
def t85656 : CertTree := (.conflictDup 0 2 3 5)
theorem t85656_ok : checkTreeNode 11 72 10 [1,9,5,7,3,0,8,0,2,4] [] [] t85656 = true := by
  decide +kernel
def t85655 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85655_ok : checkTreeNode 11 72 10 [1,0,5,7,3,0,8,0,2,4] [9] [] t85655 = true := by
  decide +kernel
def t85654 : CertTree := (.conflictDup 2 5 7 10)
theorem t85654_ok : checkTreeNode 11 72 10 [1,0,5,7,3,8,0,9,2,4] [] [] t85654 = true := by
  decide +kernel
def t85653 : CertTree := (.advance 3 5 t124534)
theorem t85653_ok : checkTreeNode 11 72 10 [1,0,5,7,3,8,9,0,2,4] [] [] t85653 = true := by
  dsimp only [t85653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124534_ok]
  decide +kernel
def t85652 : CertTree := (.conflictDup 0 2 3 5)
theorem t85652_ok : checkTreeNode 11 72 10 [1,9,5,7,3,8,0,0,2,4] [] [] t85652 = true := by
  decide +kernel
def t85651 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85651_ok : checkTreeNode 11 72 10 [1,0,5,7,3,8,0,0,2,4] [9] [] t85651 = true := by
  decide +kernel
def t85650 : CertTree := (.branch false t124530 [(3,t124531),(5,t124532),(6,t124533)])
theorem t85650_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,0,9,2,4] [] [] t85650 = true := by
  dsimp only [t85650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124530_ok,t124531_ok,t124532_ok,t124533_ok]
  decide +kernel
def t85649 : CertTree := (.branch false t124526 [(3,t124527),(5,t124528),(7,t124529)])
theorem t85649_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,9,0,2,4] [] [] t85649 = true := by
  dsimp only [t85649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124526_ok,t124527_ok,t124528_ok,t124529_ok]
  decide +kernel
def t85648 : CertTree := (.conflictDup 1 3 4 6)
theorem t85648_ok : checkTreeNode 11 72 10 [1,7,5,0,3,9,0,0,2,4] [] [] t85648 = true := by
  decide +kernel
def t85647 : CertTree := (.conflictDup 1 3 3 5)
theorem t85647_ok : checkTreeNode 11 72 10 [1,7,5,9,3,0,0,0,2,4] [] [] t85647 = true := by
  decide +kernel
def t85646 : CertTree := (.dual 5 [(1,p 0x153cf18c5162106),(1,p 0x4cf3463142908)] [])
theorem t85646_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,0,0,2,4] [9] [] t85646 = true := by
  decide +kernel
def t85498 : CertTree := (.dual 2 [(1,p 0x2c529048a1082)] [])
theorem t85498_ok : checkTreeNode 11 72 10 [1,0,0,3,0,8,9,5,2,4] [] [] t85498 = true := by
  decide +kernel
def t85497 : CertTree := (.branch false t124372 [(1,t124373),(2,t124374),(6,t124375)])
theorem t85497_ok : checkTreeNode 11 72 10 [1,0,0,3,9,8,0,5,2,4] [] [] t85497 = true := by
  dsimp only [t85497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124372_ok,t124373_ok,t124374_ok,t124375_ok]
  decide +kernel
def t85496 : CertTree := (.branch false t124368 [(1,t124369),(4,t124370),(6,t124371)])
theorem t85496_ok : checkTreeNode 11 72 10 [1,0,9,3,0,8,0,5,2,4] [] [] t85496 = true := by
  dsimp only [t85496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124368_ok,t124369_ok,t124370_ok,t124371_ok]
  decide +kernel
def t85495 : CertTree := (.advance 0 2 t124367)
theorem t85495_ok : checkTreeNode 11 72 10 [1,9,0,3,0,8,0,5,2,4] [] [] t85495 = true := by
  dsimp only [t85495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124367_ok]
  decide +kernel
def t85494 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t85494_ok : checkTreeNode 11 72 10 [1,0,0,3,0,8,0,5,2,4] [9] [] t85494 = true := by
  decide +kernel
def t85493 : CertTree := (.conflictDup 4 6 7 10)
theorem t85493_ok : checkTreeNode 11 72 10 [1,0,0,3,8,7,5,9,2,4] [] [] t85493 = true := by
  decide +kernel
def t85492 : CertTree := (.conflictDup 2 4 5 7)
theorem t85492_ok : checkTreeNode 11 72 10 [1,0,9,3,8,7,5,0,2,4] [] [] t85492 = true := by
  decide +kernel
def t85491 : CertTree := (.advance 0 2 t124366)
theorem t85491_ok : checkTreeNode 11 72 10 [1,9,0,3,8,7,5,0,2,4] [] [] t85491 = true := by
  dsimp only [t85491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124366_ok]
  decide +kernel
def t85490 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85490_ok : checkTreeNode 11 72 10 [1,0,0,3,8,7,5,0,2,4] [9] [] t85490 = true := by
  decide +kernel
def t85489 : CertTree := (.conflictDup 2 4 7 9)
theorem t85489_ok : checkTreeNode 11 72 10 [1,0,8,3,0,7,5,9,2,4] [] [] t85489 = true := by
  decide +kernel
def t85488 : CertTree := (.conflictDup 3 5 5 7)
theorem t85488_ok : checkTreeNode 11 72 10 [1,0,8,3,9,7,5,0,2,4] [] [] t85488 = true := by
  decide +kernel
def t85487 : CertTree := (.advance 0 2 t124365)
theorem t85487_ok : checkTreeNode 11 72 10 [1,9,8,3,0,7,5,0,2,4] [] [] t85487 = true := by
  dsimp only [t85487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124365_ok]
  decide +kernel
def t85486 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85486_ok : checkTreeNode 11 72 10 [1,0,8,3,0,7,5,0,2,4] [9] [] t85486 = true := by
  decide +kernel
def t85485 : CertTree := (.branch false t124361 [(2,t124362),(4,t124363),(7,t124364)])
theorem t85485_ok : checkTreeNode 11 72 10 [1,8,0,3,0,7,5,0,2,4] [] [] t85485 = true := by
  dsimp only [t85485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124361_ok,t124362_ok,t124363_ok,t124364_ok]
  decide +kernel
def t85484 : CertTree := (.conflictDup 4 6 7 10)
theorem t85484_ok : checkTreeNode 11 72 10 [1,0,0,3,7,8,5,9,2,4] [] [] t85484 = true := by
  decide +kernel
def t85483 : CertTree := (.advance 3 5 t124360)
theorem t85483_ok : checkTreeNode 11 72 10 [1,0,9,3,7,8,5,0,2,4] [] [] t85483 = true := by
  dsimp only [t85483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124360_ok]
  decide +kernel
def t85482 : CertTree := (.conflictDup 0 2 3 5)
theorem t85482_ok : checkTreeNode 11 72 10 [1,9,0,3,7,8,5,0,2,4] [] [] t85482 = true := by
  decide +kernel
def t85481 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85481_ok : checkTreeNode 11 72 10 [1,0,0,3,7,8,5,0,2,4] [9] [] t85481 = true := by
  decide +kernel
def t85480 : CertTree := (.conflictDup 2 4 7 9)
theorem t85480_ok : checkTreeNode 11 72 10 [1,0,8,3,7,0,5,9,2,4] [] [] t85480 = true := by
  decide +kernel
def t85479 : CertTree := (.advance 3 5 t124359)
theorem t85479_ok : checkTreeNode 11 72 10 [1,0,8,3,7,9,5,0,2,4] [] [] t85479 = true := by
  dsimp only [t85479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124359_ok]
  decide +kernel
def t85478 : CertTree := (.conflictDup 0 2 3 5)
theorem t85478_ok : checkTreeNode 11 72 10 [1,9,8,3,7,0,5,0,2,4] [] [] t85478 = true := by
  decide +kernel
def t85477 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85477_ok : checkTreeNode 11 72 10 [1,0,8,3,7,0,5,0,2,4] [9] [] t85477 = true := by
  decide +kernel
def t85476 : CertTree := (.advance 3 5 t124358)
theorem t85476_ok : checkTreeNode 11 72 10 [1,8,0,3,7,0,5,0,2,4] [] [] t85476 = true := by
  dsimp only [t85476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124358_ok]
  decide +kernel
def t85475 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t85475_ok : checkTreeNode 11 72 10 [1,0,7,3,0,8,5,9,2,4] [] [] t85475 = true := by
  decide +kernel
def t85474 : CertTree := (.advance 2 4 t124357)
theorem t85474_ok : checkTreeNode 11 72 10 [1,0,7,3,9,8,5,0,2,4] [] [] t85474 = true := by
  dsimp only [t85474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124357_ok]
  decide +kernel
def t85473 : CertTree := (.conflictDup 0 2 2 4)
theorem t85473_ok : checkTreeNode 11 72 10 [1,9,7,3,0,8,5,0,2,4] [] [] t85473 = true := by
  decide +kernel
def t85472 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85472_ok : checkTreeNode 11 72 10 [1,0,7,3,0,8,5,0,2,4] [9] [] t85472 = true := by
  decide +kernel
def t85471 : CertTree := (.conflictDup 3 5 7 9)
theorem t85471_ok : checkTreeNode 11 72 10 [1,0,7,3,8,0,5,9,2,4] [] [] t85471 = true := by
  decide +kernel
def t85470 : CertTree := (.advance 2 4 t124356)
theorem t85470_ok : checkTreeNode 11 72 10 [1,0,7,3,8,9,5,0,2,4] [] [] t85470 = true := by
  dsimp only [t85470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124356_ok]
  decide +kernel
def t85469 : CertTree := (.conflictDup 0 2 2 4)
theorem t85469_ok : checkTreeNode 11 72 10 [1,9,7,3,8,0,5,0,2,4] [] [] t85469 = true := by
  decide +kernel
def t85468 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85468_ok : checkTreeNode 11 72 10 [1,0,7,3,8,0,5,0,2,4] [9] [] t85468 = true := by
  decide +kernel
def t85467 : CertTree := (.advance 2 4 t124355)
theorem t85467_ok : checkTreeNode 11 72 10 [1,8,7,3,0,0,5,0,2,4] [] [] t85467 = true := by
  dsimp only [t85467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124355_ok]
  decide +kernel
def t85466 : CertTree := (.branch false t124351 [(2,t124352),(4,t124353),(5,t124354)])
theorem t85466_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,5,9,2,4] [] [] t85466 = true := by
  dsimp only [t85466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124351_ok,t124352_ok,t124353_ok,t124354_ok]
  decide +kernel
def t85465 : CertTree := (.branch false t124347 [(2,t124348),(4,t124349),(7,t124350)])
theorem t85465_ok : checkTreeNode 11 72 10 [1,7,0,3,0,9,5,0,2,4] [] [] t85465 = true := by
  dsimp only [t85465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124347_ok,t124348_ok,t124349_ok,t124350_ok]
  decide +kernel
def t85464 : CertTree := (.branch false t124343 [(2,t124344),(5,t124345),(7,t124346)])
theorem t85464_ok : checkTreeNode 11 72 10 [1,7,0,3,9,0,5,0,2,4] [] [] t85464 = true := by
  dsimp only [t85464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124343_ok,t124344_ok,t124345_ok,t124346_ok]
  decide +kernel
def t85463 : CertTree := (.branch false t124339 [(4,t124340),(5,t124341),(7,t124342)])
theorem t85463_ok : checkTreeNode 11 72 10 [1,7,9,3,0,0,5,0,2,4] [] [] t85463 = true := by
  dsimp only [t85463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124339_ok,t124340_ok,t124341_ok,t124342_ok]
  decide +kernel
def t85462 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t85462_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,5,0,2,4] [9] [] t85462 = true := by
  decide +kernel
def t51365 : CertTree := (.advance 7 9 t85682)
theorem t51365_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,8,7,2,4] [] [] t51365 = true := by
  dsimp only [t51365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85682_ok]
  decide +kernel
def t51364 : CertTree := (.advance 7 9 t85681)
theorem t51364_ok : checkTreeNode 11 72 9 [1,0,5,0,3,8,0,7,2,4] [] [] t51364 = true := by
  dsimp only [t51364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85681_ok]
  decide +kernel
def t51363 : CertTree := (.conflictDup 2 4 7 10)
theorem t51363_ok : checkTreeNode 11 72 9 [1,0,5,8,3,0,0,7,2,4] [] [] t51363 = true := by
  decide +kernel
def t51362 : CertTree := (.conflictDup 1 3 7 10)
theorem t51362_ok : checkTreeNode 11 72 9 [1,8,5,0,3,0,0,7,2,4] [] [] t51362 = true := by
  decide +kernel
def t51361 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t51361_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,0,7,2,4] [8] [] t51361 = true := by
  decide +kernel
def t51360 : CertTree := (.branch false t85677 [(1,t85678),(3,t85679),(5,t85680)])
theorem t51360_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,7,8,2,4] [] [] t51360 = true := by
  dsimp only [t51360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85677_ok,t85678_ok,t85679_ok,t85680_ok]
  decide +kernel
def t51359 : CertTree := (.branch false t85673 [(1,t85674),(3,t85675),(7,t85676)])
theorem t51359_ok : checkTreeNode 11 72 9 [1,0,5,0,3,8,7,0,2,4] [] [] t51359 = true := by
  dsimp only [t51359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85673_ok,t85674_ok,t85675_ok,t85676_ok]
  decide +kernel
def t51358 : CertTree := (.branch false t85669 [(1,t85670),(5,t85671),(7,t85672)])
theorem t51358_ok : checkTreeNode 11 72 9 [1,0,5,8,3,0,7,0,2,4] [] [] t51358 = true := by
  dsimp only [t51358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85669_ok,t85670_ok,t85671_ok,t85672_ok]
  decide +kernel
def t51357 : CertTree := (.advance 0 2 t85668)
theorem t51357_ok : checkTreeNode 11 72 9 [1,8,5,0,3,0,7,0,2,4] [] [] t51357 = true := by
  dsimp only [t51357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85668_ok]
  decide +kernel
def t51356 : CertTree := (.dual 10001 [(714,p 0x54a41c88e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0x44841c78e628b10830e1882)] [])
theorem t51356_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,7,0,2,4] [8] [] t51356 = true := by
  decide +kernel
def t51355 : CertTree := (.conflictDup 4 6 7 9)
theorem t51355_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,0,8,2,4] [] [] t51355 = true := by
  decide +kernel
def t51354 : CertTree := (.branch false t85664 [(1,t85665),(3,t85666),(7,t85667)])
theorem t51354_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,8,0,2,4] [] [] t51354 = true := by
  dsimp only [t51354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85664_ok,t85665_ok,t85666_ok,t85667_ok]
  decide +kernel
def t51353 : CertTree := (.branch false t85660 [(1,t85661),(6,t85662),(7,t85663)])
theorem t51353_ok : checkTreeNode 11 72 9 [1,0,5,8,3,7,0,0,2,4] [] [] t51353 = true := by
  dsimp only [t51353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85660_ok,t85661_ok,t85662_ok,t85663_ok]
  decide +kernel
def t51352 : CertTree := (.advance 0 2 t85659)
theorem t51352_ok : checkTreeNode 11 72 9 [1,8,5,0,3,7,0,0,2,4] [] [] t51352 = true := by
  dsimp only [t51352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85659_ok]
  decide +kernel
def t51351 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t51351_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,0,0,2,4] [8] [] t51351 = true := by
  decide +kernel
def t51350 : CertTree := (.conflictDup 3 5 7 9)
theorem t51350_ok : checkTreeNode 11 72 9 [1,0,5,7,3,0,0,8,2,4] [] [] t51350 = true := by
  decide +kernel
def t51349 : CertTree := (.branch false t85655 [(1,t85656),(5,t85657),(7,t85658)])
theorem t51349_ok : checkTreeNode 11 72 9 [1,0,5,7,3,0,8,0,2,4] [] [] t51349 = true := by
  dsimp only [t51349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85655_ok,t85656_ok,t85657_ok,t85658_ok]
  decide +kernel
def t51348 : CertTree := (.branch false t85651 [(1,t85652),(6,t85653),(7,t85654)])
theorem t51348_ok : checkTreeNode 11 72 9 [1,0,5,7,3,8,0,0,2,4] [] [] t51348 = true := by
  dsimp only [t51348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85651_ok,t85652_ok,t85653_ok,t85654_ok]
  decide +kernel
def t51347 : CertTree := (.dual 3 [(1,p 0x2a79e318a)] [])
theorem t51347_ok : checkTreeNode 11 72 9 [1,8,5,7,3,0,0,0,2,4] [] [] t51347 = true := by
  decide +kernel
def t51346 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t51346_ok : checkTreeNode 11 72 9 [1,0,5,7,3,0,0,0,2,4] [8] [] t51346 = true := by
  decide +kernel
def t51345 : CertTree := (.branch false t85646 [(3,t85647),(5,t85648),(6,t85649),(7,t85650)])
theorem t51345_ok : checkTreeNode 11 72 9 [1,7,5,0,3,0,0,0,2,4] [] [] t51345 = true := by
  dsimp only [t51345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85646_ok,t85647_ok,t85648_ok,t85649_ok,t85650_ok]
  decide +kernel
def t51174 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082)] [])
theorem t51174_ok : checkTreeNode 11 72 9 [1,0,0,3,0,0,8,5,2,4] [] [] t51174 = true := by
  decide +kernel
def t51173 : CertTree := (.branch false t85494 [(1,t85495),(2,t85496),(4,t85497),(6,t85498)])
theorem t51173_ok : checkTreeNode 11 72 9 [1,0,0,3,0,8,0,5,2,4] [] [] t51173 = true := by
  dsimp only [t51173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85494_ok,t85495_ok,t85496_ok,t85497_ok,t85498_ok]
  decide +kernel
def t51172 : CertTree := (.conflictDup 3 5 7 10)
theorem t51172_ok : checkTreeNode 11 72 9 [1,0,0,3,8,0,0,5,2,4] [] [] t51172 = true := by
  decide +kernel
def t51171 : CertTree := (.conflictDup 2 4 7 10)
theorem t51171_ok : checkTreeNode 11 72 9 [1,0,8,3,0,0,0,5,2,4] [] [] t51171 = true := by
  decide +kernel
def t51170 : CertTree := (.dual 1 [(1,p 0xf34529418c6)] [])
theorem t51170_ok : checkTreeNode 11 72 9 [1,8,0,3,0,0,0,5,2,4] [] [] t51170 = true := by
  decide +kernel
def t51169 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t51169_ok : checkTreeNode 11 72 9 [1,0,0,3,0,0,0,5,2,4] [8] [] t51169 = true := by
  decide +kernel
def t51168 : CertTree := (.dual 2 [(1,p 0x2c529048a1082)] [])
theorem t51168_ok : checkTreeNode 11 72 9 [1,0,0,3,0,7,5,8,2,4] [] [] t51168 = true := by
  decide +kernel
def t51167 : CertTree := (.branch false t85490 [(1,t85491),(2,t85492),(7,t85493)])
theorem t51167_ok : checkTreeNode 11 72 9 [1,0,0,3,8,7,5,0,2,4] [] [] t51167 = true := by
  dsimp only [t51167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85490_ok,t85491_ok,t85492_ok,t85493_ok]
  decide +kernel
def t51166 : CertTree := (.branch false t85486 [(1,t85487),(4,t85488),(7,t85489)])
theorem t51166_ok : checkTreeNode 11 72 9 [1,0,8,3,0,7,5,0,2,4] [] [] t51166 = true := by
  dsimp only [t51166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85486_ok,t85487_ok,t85488_ok,t85489_ok]
  decide +kernel
def t51165 : CertTree := (.advance 0 2 t85485)
theorem t51165_ok : checkTreeNode 11 72 9 [1,8,0,3,0,7,5,0,2,4] [] [] t51165 = true := by
  dsimp only [t51165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85485_ok]
  decide +kernel
def t51164 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t51164_ok : checkTreeNode 11 72 9 [1,0,0,3,0,7,5,0,2,4] [8] [] t51164 = true := by
  decide +kernel
def t51163 : CertTree := (.conflictDup 3 5 7 9)
theorem t51163_ok : checkTreeNode 11 72 9 [1,0,0,3,7,0,5,8,2,4] [] [] t51163 = true := by
  decide +kernel
def t51162 : CertTree := (.branch false t85481 [(1,t85482),(2,t85483),(7,t85484)])
theorem t51162_ok : checkTreeNode 11 72 9 [1,0,0,3,7,8,5,0,2,4] [] [] t51162 = true := by
  dsimp only [t51162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85481_ok,t85482_ok,t85483_ok,t85484_ok]
  decide +kernel
def t51161 : CertTree := (.branch false t85477 [(1,t85478),(5,t85479),(7,t85480)])
theorem t51161_ok : checkTreeNode 11 72 9 [1,0,8,3,7,0,5,0,2,4] [] [] t51161 = true := by
  dsimp only [t51161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85477_ok,t85478_ok,t85479_ok,t85480_ok]
  decide +kernel
def t51160 : CertTree := (.advance 0 2 t85476)
theorem t51160_ok : checkTreeNode 11 72 9 [1,8,0,3,7,0,5,0,2,4] [] [] t51160 = true := by
  dsimp only [t51160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85476_ok]
  decide +kernel
def t51159 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t51159_ok : checkTreeNode 11 72 9 [1,0,0,3,7,0,5,0,2,4] [8] [] t51159 = true := by
  decide +kernel
def t51158 : CertTree := (.conflictDup 2 4 7 9)
theorem t51158_ok : checkTreeNode 11 72 9 [1,0,7,3,0,0,5,8,2,4] [] [] t51158 = true := by
  decide +kernel
def t51157 : CertTree := (.branch false t85472 [(1,t85473),(4,t85474),(7,t85475)])
theorem t51157_ok : checkTreeNode 11 72 9 [1,0,7,3,0,8,5,0,2,4] [] [] t51157 = true := by
  dsimp only [t51157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85472_ok,t85473_ok,t85474_ok,t85475_ok]
  decide +kernel
def t51156 : CertTree := (.branch false t85468 [(1,t85469),(5,t85470),(7,t85471)])
theorem t51156_ok : checkTreeNode 11 72 9 [1,0,7,3,8,0,5,0,2,4] [] [] t51156 = true := by
  dsimp only [t51156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85468_ok,t85469_ok,t85470_ok,t85471_ok]
  decide +kernel
def t51155 : CertTree := (.advance 0 2 t85467)
theorem t51155_ok : checkTreeNode 11 72 9 [1,8,7,3,0,0,5,0,2,4] [] [] t51155 = true := by
  dsimp only [t51155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85467_ok]
  decide +kernel
def t51154 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t51154_ok : checkTreeNode 11 72 9 [1,0,7,3,0,0,5,0,2,4] [8] [] t51154 = true := by
  decide +kernel
def t51153 : CertTree := (.branch false t85462 [(2,t85463),(4,t85464),(5,t85465),(7,t85466)])
theorem t51153_ok : checkTreeNode 11 72 9 [1,7,0,3,0,0,5,0,2,4] [] [] t51153 = true := by
  dsimp only [t51153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85462_ok,t85463_ok,t85464_ok,t85465_ok,t85466_ok]
  decide +kernel
def t26333 : CertTree := (.branch false t51361 [(1,t51362),(3,t51363),(5,t51364),(6,t51365)])
theorem t26333_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,7,2,4] [] [] t26333 = true := by
  dsimp only [t26333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51361_ok,t51362_ok,t51363_ok,t51364_ok,t51365_ok]
  decide +kernel
def t26332 : CertTree := (.branch false t51356 [(1,t51357),(3,t51358),(5,t51359),(7,t51360)])
theorem t26332_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,7,0,2,4] [] [] t26332 = true := by
  dsimp only [t26332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51356_ok,t51357_ok,t51358_ok,t51359_ok,t51360_ok]
  decide +kernel
def t26331 : CertTree := (.branch false t51351 [(1,t51352),(3,t51353),(6,t51354),(7,t51355)])
theorem t26331_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,0,0,2,4] [] [] t26331 = true := by
  dsimp only [t26331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51351_ok,t51352_ok,t51353_ok,t51354_ok,t51355_ok]
  decide +kernel
def t26330 : CertTree := (.branch false t51346 [(1,t51347),(5,t51348),(6,t51349),(7,t51350)])
theorem t26330_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,0,0,2,4] [] [] t26330 = true := by
  dsimp only [t26330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51346_ok,t51347_ok,t51348_ok,t51349_ok,t51350_ok]
  decide +kernel
def t26329 : CertTree := (.advance 0 2 t51345)
theorem t26329_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,0,0,2,4] [] [] t26329 = true := by
  dsimp only [t26329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51345_ok]
  decide +kernel
def t26328 : CertTree := (.dual 10002 [(217,p 0xaaaa90628f1883162882),(653,p 0xaaa88e628d1483122082),(434,p 0xa9e78e628b14830e1882),(653,p 0x2a79e318a14840e1882)] [])
theorem t26328_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,0,2,4] [7] [] t26328 = true := by
  decide +kernel
def t26231 : CertTree := (.branch false t51169 [(1,t51170),(2,t51171),(4,t51172),(5,t51173),(6,t51174)])
theorem t26231_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,0,5,2,4] [] [] t26231 = true := by
  dsimp only [t26231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51169_ok,t51170_ok,t51171_ok,t51172_ok,t51173_ok,t51174_ok]
  decide +kernel
def t26230 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t26230_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,5,7,2,4] [] [] t26230 = true := by
  decide +kernel
def t26229 : CertTree := (.branch false t51164 [(1,t51165),(2,t51166),(4,t51167),(7,t51168)])
theorem t26229_ok : checkTreeNode 11 72 8 [1,0,0,3,0,7,5,0,2,4] [] [] t26229 = true := by
  dsimp only [t26229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51164_ok,t51165_ok,t51166_ok,t51167_ok,t51168_ok]
  decide +kernel
def t26228 : CertTree := (.branch false t51159 [(1,t51160),(2,t51161),(5,t51162),(7,t51163)])
theorem t26228_ok : checkTreeNode 11 72 8 [1,0,0,3,7,0,5,0,2,4] [] [] t26228 = true := by
  dsimp only [t26228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51159_ok,t51160_ok,t51161_ok,t51162_ok,t51163_ok]
  decide +kernel
def t26227 : CertTree := (.branch false t51154 [(1,t51155),(4,t51156),(5,t51157),(7,t51158)])
theorem t26227_ok : checkTreeNode 11 72 8 [1,0,7,3,0,0,5,0,2,4] [] [] t26227 = true := by
  dsimp only [t26227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51154_ok,t51155_ok,t51156_ok,t51157_ok,t51158_ok]
  decide +kernel
def t26226 : CertTree := (.advance 0 2 t51153)
theorem t26226_ok : checkTreeNode 11 72 8 [1,7,0,3,0,0,5,0,2,4] [] [] t26226 = true := by
  dsimp only [t26226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51153_ok]
  decide +kernel
def t26225 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t26225_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,5,0,2,4] [7] [] t26225 = true := by
  decide +kernel
def t10797 : CertTree := (.branch false t26328 [(1,t26329),(3,t26330),(5,t26331),(6,t26332),(7,t26333)])
theorem t10797_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,0,0,2,4] [] [] t10797 = true := by
  dsimp only [t10797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26328_ok,t26329_ok,t26330_ok,t26331_ok,t26332_ok,t26333_ok]
  decide +kernel
def t10728 : CertTree := (.advance 7 9 t26231)
theorem t10728_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,0,5,2,4] [] [] t10728 = true := by
  dsimp only [t10728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26231_ok]
  decide +kernel
def t10727 : CertTree := (.branch false t26225 [(1,t26226),(2,t26227),(4,t26228),(5,t26229),(7,t26230)])
theorem t10727_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,5,0,2,4] [] [] t10727 = true := by
  dsimp only [t10727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26225_ok,t26226_ok,t26227_ok,t26228_ok,t26229_ok,t26230_ok]
  decide +kernel
def t3435 : CertTree := (.advance 8 10 t10797)
theorem t3435_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,0,0,2,4] [] [] t3435 = true := by
  dsimp only [t3435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10797_ok]
  decide +kernel
def t3434 : CertTree := (.conflictDup 0 2 8 10)
theorem t3434_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,0,0,2,4] [] [] t3434 = true := by
  decide +kernel
def t3433 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t3433_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,0,2,4] [5] [] t3433 = true := by
  decide +kernel
def t3396 : CertTree := (.advance 8 10 t10728)
theorem t3396_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,5,2,4] [] [] t3396 = true := by
  dsimp only [t3396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10728_ok]
  decide +kernel
def t3395 : CertTree := (.advance 8 10 t10727)
theorem t3395_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,5,0,2,4] [] [] t3395 = true := by
  dsimp only [t3395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10727_ok]
  decide +kernel
end Pure11L72
