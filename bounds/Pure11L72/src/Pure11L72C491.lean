import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222904 : CertTree := (.conflictDup 2 4 7 9)
theorem t222904_ok : checkTreeNode 11 72 15 [1,10,14,3,5,7,9,13,4,2] [] [] t222904 = true := by
  decide +kernel
def t222903 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222903_ok : checkTreeNode 11 72 15 [1,10,0,3,5,7,9,13,4,2] [14] [] t222903 = true := by
  decide +kernel
def t222902 : CertTree := (.conflictDup 2 4 7 9)
theorem t222902_ok : checkTreeNode 11 72 15 [1,9,14,3,5,7,11,13,4,2] [] [] t222902 = true := by
  decide +kernel
def t222901 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t222901_ok : checkTreeNode 11 72 15 [1,9,0,3,5,7,11,13,4,2] [14] [] t222901 = true := by
  decide +kernel
def t222900 : CertTree := (.conflictDup 2 6 6 10)
theorem t222900_ok : checkTreeNode 11 72 15 [1,0,5,3,9,10,14,7,4,2] [] [] t222900 = true := by
  decide +kernel
def t222899 : CertTree := (.conflictDup 1 3 4 6)
theorem t222899_ok : checkTreeNode 11 72 15 [1,14,5,3,9,10,0,7,4,2] [] [] t222899 = true := by
  decide +kernel
def t222898 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t222898_ok : checkTreeNode 11 72 15 [1,0,5,3,9,10,0,7,4,2] [14] [] t222898 = true := by
  decide +kernel
def t222897 : CertTree := (.conflictDup 5 7 7 10)
theorem t222897_ok : checkTreeNode 11 72 15 [1,10,5,3,9,13,7,14,4,2] [] [] t222897 = true := by
  decide +kernel
def t222896 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222896_ok : checkTreeNode 11 72 15 [1,10,5,3,9,13,7,0,4,2] [14] [] t222896 = true := by
  decide +kernel
def t213344 : CertTree := (.conflictDup 3 6 7 9)
theorem t213344_ok : checkTreeNode 11 72 14 [1,10,12,3,5,9,7,13,4,2] [] [] t213344 = true := by
  decide +kernel
def t213343 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t213343_ok : checkTreeNode 11 72 14 [1,10,12,3,5,9,7,0,4,2] [13] [] t213343 = true := by
  decide +kernel
def t213342 : CertTree := (.conflictDup 3 6 7 9)
theorem t213342_ok : checkTreeNode 11 72 14 [1,10,0,3,5,9,7,13,4,2] [12] [] t213342 = true := by
  decide +kernel
def t213341 : CertTree := (.conflictDup 2 4 5 7)
theorem t213341_ok : checkTreeNode 11 72 14 [1,10,13,3,5,9,7,0,4,2] [12] [] t213341 = true := by
  decide +kernel
def t213340 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213340_ok : checkTreeNode 11 72 14 [1,10,0,3,5,9,7,0,4,2] [13,12] [] t213340 = true := by
  decide +kernel
def t213339 : CertTree := (.conflictDup 1 3 7 10)
theorem t213339_ok : checkTreeNode 11 72 14 [1,10,9,3,5,0,7,13,4,2] [] [] t213339 = true := by
  decide +kernel
def t213338 : CertTree := (.conflictDup 0 3 5 7)
theorem t213338_ok : checkTreeNode 11 72 14 [1,10,9,3,5,13,7,0,4,2] [] [] t213338 = true := by
  decide +kernel
def t213337 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t213337_ok : checkTreeNode 11 72 14 [1,10,9,3,5,0,7,0,4,2] [13] [] t213337 = true := by
  decide +kernel
def t213336 : CertTree := (.conflictDup 4 6 6 8)
theorem t213336_ok : checkTreeNode 11 72 14 [1,9,0,3,5,13,7,11,4,2] [12] [] t213336 = true := by
  decide +kernel
def t213335 : CertTree := (.conflictDup 1 3 6 9)
theorem t213335_ok : checkTreeNode 11 72 14 [1,9,13,3,5,0,7,11,4,2] [12] [] t213335 = true := by
  decide +kernel
def t213334 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213334_ok : checkTreeNode 11 72 14 [1,9,0,3,5,0,7,11,4,2] [13,12] [] t213334 = true := by
  decide +kernel
def t213333 : CertTree := (.conflictDup 3 6 7 10)
theorem t213333_ok : checkTreeNode 11 72 14 [1,9,12,3,5,11,7,13,4,2] [] [] t213333 = true := by
  decide +kernel
def t213332 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t213332_ok : checkTreeNode 11 72 14 [1,9,12,3,5,11,7,0,4,2] [13] [] t213332 = true := by
  decide +kernel
def t213331 : CertTree := (.conflictDup 3 6 7 10)
theorem t213331_ok : checkTreeNode 11 72 14 [1,9,0,3,5,11,7,13,4,2] [12] [] t213331 = true := by
  decide +kernel
def t213330 : CertTree := (.conflictDup 0 3 4 7)
theorem t213330_ok : checkTreeNode 11 72 14 [1,9,13,3,5,11,7,0,4,2] [12] [] t213330 = true := by
  decide +kernel
def t213329 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213329_ok : checkTreeNode 11 72 14 [1,9,0,3,5,11,7,0,4,2] [13,12] [] t213329 = true := by
  decide +kernel
def t213328 : CertTree := (.branch false t222903 [(2,t222904)])
theorem t213328_ok : checkTreeNode 11 72 14 [1,10,0,3,5,7,9,13,4,2] [] [] t213328 = true := by
  dsimp only [t213328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222903_ok,t222904_ok]
  decide +kernel
def t213327 : CertTree := (.conflictDup 2 4 5 7)
theorem t213327_ok : checkTreeNode 11 72 14 [1,10,13,3,5,7,9,0,4,2] [] [] t213327 = true := by
  decide +kernel
def t213326 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t213326_ok : checkTreeNode 11 72 14 [1,10,0,3,5,7,9,0,4,2] [13] [] t213326 = true := by
  decide +kernel
def t213325 : CertTree := (.branch false t222901 [(2,t222902)])
theorem t213325_ok : checkTreeNode 11 72 14 [1,9,0,3,5,7,11,13,4,2] [] [] t213325 = true := by
  dsimp only [t213325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222901_ok,t222902_ok]
  decide +kernel
def t213324 : CertTree := (.conflictDup 0 3 4 7)
theorem t213324_ok : checkTreeNode 11 72 14 [1,9,13,3,5,7,11,0,4,2] [] [] t213324 = true := by
  decide +kernel
def t213323 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t213323_ok : checkTreeNode 11 72 14 [1,9,0,3,5,7,11,0,4,2] [13] [] t213323 = true := by
  decide +kernel
def t213322 : CertTree := (.conflictDup 2 5 7 10)
theorem t213322_ok : checkTreeNode 11 72 14 [1,9,11,3,5,7,0,13,4,2] [] [] t213322 = true := by
  decide +kernel
def t213321 : CertTree := (.conflictDup 1 3 5 7)
theorem t213321_ok : checkTreeNode 11 72 14 [1,9,11,3,5,7,13,0,4,2] [] [] t213321 = true := by
  decide +kernel
def t213320 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t213320_ok : checkTreeNode 11 72 14 [1,9,11,3,5,7,0,0,4,2] [13] [] t213320 = true := by
  decide +kernel
def t213319 : CertTree := (.conflictDup 0 3 7 10)
theorem t213319_ok : checkTreeNode 11 72 14 [1,11,7,3,5,0,9,13,4,2] [] [] t213319 = true := by
  decide +kernel
def t213318 : CertTree := (.conflictDup 0 4 5 7)
theorem t213318_ok : checkTreeNode 11 72 14 [1,11,7,3,5,13,9,0,4,2] [] [] t213318 = true := by
  decide +kernel
def t213317 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t213317_ok : checkTreeNode 11 72 14 [1,11,7,3,5,0,9,0,4,2] [13] [] t213317 = true := by
  decide +kernel
def t213316 : CertTree := (.conflictDup 0 5 6 10)
theorem t213316_ok : checkTreeNode 11 72 14 [1,13,7,3,5,9,11,12,4,2] [] [] t213316 = true := by
  decide +kernel
def t213315 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t213315_ok : checkTreeNode 11 72 14 [1,0,7,3,5,9,11,12,4,2] [13] [] t213315 = true := by
  decide +kernel
def t213314 : CertTree := (.branch false t222898 [(1,t222899),(6,t222900)])
theorem t213314_ok : checkTreeNode 11 72 14 [1,0,5,3,9,10,0,7,4,2] [] [] t213314 = true := by
  dsimp only [t213314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222898_ok,t222899_ok,t222900_ok]
  decide +kernel
def t213313 : CertTree := (.conflictDup 0 4 7 10)
theorem t213313_ok : checkTreeNode 11 72 14 [1,10,5,3,9,0,7,13,4,2] [] [] t213313 = true := by
  decide +kernel
def t213312 : CertTree := (.branch false t222896 [(7,t222897)])
theorem t213312_ok : checkTreeNode 11 72 14 [1,10,5,3,9,13,7,0,4,2] [] [] t213312 = true := by
  dsimp only [t213312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222896_ok,t222897_ok]
  decide +kernel
def t213311 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t213311_ok : checkTreeNode 11 72 14 [1,10,5,3,9,0,7,0,4,2] [13] [] t213311 = true := by
  decide +kernel
def t213310 : CertTree := (.conflictDup 1 4 7 10)
theorem t213310_ok : checkTreeNode 11 72 14 [1,11,5,3,7,0,9,13,4,2] [] [] t213310 = true := by
  decide +kernel
def t213309 : CertTree := (.conflictDup 0 4 4 6)
theorem t213309_ok : checkTreeNode 11 72 14 [1,11,5,3,7,13,9,0,4,2] [] [] t213309 = true := by
  decide +kernel
def t213308 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t213308_ok : checkTreeNode 11 72 14 [1,11,5,3,7,0,9,0,4,2] [13] [] t213308 = true := by
  decide +kernel
def t213307 : CertTree := (.conflictDup 3 5 5 7)
theorem t213307_ok : checkTreeNode 11 72 14 [1,6,0,3,13,11,5,4,8,2] [] [] t213307 = true := by
  decide +kernel
def t213306 : CertTree := (.conflictDup 1 3 6 10)
theorem t213306_ok : checkTreeNode 11 72 14 [1,6,13,3,0,11,5,4,8,2] [] [] t213306 = true := by
  decide +kernel
def t213305 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t213305_ok : checkTreeNode 11 72 14 [1,6,0,3,0,11,5,4,8,2] [13] [] t213305 = true := by
  decide +kernel
def t213304 : CertTree := (.conflictDup 4 6 6 10)
theorem t213304_ok : checkTreeNode 11 72 14 [1,6,0,3,8,13,5,4,10,2] [] [] t213304 = true := by
  decide +kernel
def t213303 : CertTree := (.conflictDup 2 4 7 10)
theorem t213303_ok : checkTreeNode 11 72 14 [1,6,13,3,8,0,5,4,10,2] [] [] t213303 = true := by
  decide +kernel
def t213302 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t213302_ok : checkTreeNode 11 72 14 [1,6,0,3,8,0,5,4,10,2] [13] [] t213302 = true := by
  decide +kernel
def t194434 : CertTree := (.conflictDup 2 5 6 9)
theorem t194434_ok : checkTreeNode 11 72 13 [1,0,12,3,5,10,9,7,4,2] [] [] t194434 = true := by
  decide +kernel
def t194433 : CertTree := (.conflictDup 0 2 7 10)
theorem t194433_ok : checkTreeNode 11 72 13 [1,12,0,3,5,10,9,7,4,2] [] [] t194433 = true := by
  decide +kernel
def t194432 : CertTree := (.dual 30 [(1,p 0x6962882),(2,p 0x5922082),(2,p 0x38e1882),(1,p 0xa1082)] [])
theorem t194432_ok : checkTreeNode 11 72 13 [1,0,0,3,5,10,9,7,4,2] [12] [] t194432 = true := by
  decide +kernel
def t194431 : CertTree := (.conflictDup 3 6 6 9)
theorem t194431_ok : checkTreeNode 11 72 13 [1,10,0,3,5,12,7,9,4,2] [] [] t194431 = true := by
  decide +kernel
def t194430 : CertTree := (.conflictDup 2 4 7 10)
theorem t194430_ok : checkTreeNode 11 72 13 [1,10,12,3,5,0,7,9,4,2] [] [] t194430 = true := by
  decide +kernel
def t194429 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t194429_ok : checkTreeNode 11 72 13 [1,10,0,3,5,0,7,9,4,2] [12] [] t194429 = true := by
  decide +kernel
def t194428 : CertTree := (.conflictDup 5 7 7 9)
theorem t194428_ok : checkTreeNode 11 72 13 [1,10,0,3,5,9,7,12,4,2] [] [] t194428 = true := by
  decide +kernel
def t194427 : CertTree := (.branch false t213343 [(7,t213344)])
theorem t194427_ok : checkTreeNode 11 72 13 [1,10,12,3,5,9,7,0,4,2] [] [] t194427 = true := by
  dsimp only [t194427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213343_ok,t213344_ok]
  decide +kernel
def t194426 : CertTree := (.branch false t213340 [(2,t213341),(7,t213342)])
theorem t194426_ok : checkTreeNode 11 72 13 [1,10,0,3,5,9,7,0,4,2] [12] [] t194426 = true := by
  dsimp only [t194426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213340_ok,t213341_ok,t213342_ok]
  decide +kernel
def t194425 : CertTree := (.branch false t213337 [(5,t213338),(7,t213339)])
theorem t194425_ok : checkTreeNode 11 72 13 [1,10,9,3,5,0,7,0,4,2] [] [] t194425 = true := by
  dsimp only [t194425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213337_ok,t213338_ok,t213339_ok]
  decide +kernel
def t194424 : CertTree := (.conflictDup 4 6 7 10)
theorem t194424_ok : checkTreeNode 11 72 13 [1,9,0,3,5,12,7,11,4,2] [] [] t194424 = true := by
  decide +kernel
def t194423 : CertTree := (.conflictDup 2 4 7 9)
theorem t194423_ok : checkTreeNode 11 72 13 [1,9,12,3,5,0,7,11,4,2] [] [] t194423 = true := by
  decide +kernel
def t194422 : CertTree := (.branch false t213334 [(2,t213335),(5,t213336)])
theorem t194422_ok : checkTreeNode 11 72 13 [1,9,0,3,5,0,7,11,4,2] [12] [] t194422 = true := by
  dsimp only [t194422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213334_ok,t213335_ok,t213336_ok]
  decide +kernel
def t194421 : CertTree := (.conflictDup 5 7 7 10)
theorem t194421_ok : checkTreeNode 11 72 13 [1,9,0,3,5,11,7,12,4,2] [] [] t194421 = true := by
  decide +kernel
def t194420 : CertTree := (.branch false t213332 [(7,t213333)])
theorem t194420_ok : checkTreeNode 11 72 13 [1,9,12,3,5,11,7,0,4,2] [] [] t194420 = true := by
  dsimp only [t194420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213332_ok,t213333_ok]
  decide +kernel
def t194419 : CertTree := (.branch false t213329 [(2,t213330),(7,t213331)])
theorem t194419_ok : checkTreeNode 11 72 13 [1,9,0,3,5,11,7,0,4,2] [12] [] t194419 = true := by
  dsimp only [t194419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213329_ok,t213330_ok,t213331_ok]
  decide +kernel
def t194418 : CertTree := (.conflictDup 1 4 6 9)
theorem t194418_ok : checkTreeNode 11 72 13 [1,9,11,3,5,0,7,12,4,2] [] [] t194418 = true := by
  decide +kernel
def t194417 : CertTree := (.conflictDup 2 5 5 7)
theorem t194417_ok : checkTreeNode 11 72 13 [1,9,11,3,5,12,7,0,4,2] [] [] t194417 = true := by
  decide +kernel
def t194416 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t194416_ok : checkTreeNode 11 72 13 [1,9,11,3,5,0,7,0,4,2] [12] [] t194416 = true := by
  decide +kernel
def t194415 : CertTree := (.branch false t213326 [(2,t213327),(7,t213328)])
theorem t194415_ok : checkTreeNode 11 72 13 [1,10,0,3,5,7,9,0,4,2] [] [] t194415 = true := by
  dsimp only [t194415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213326_ok,t213327_ok,t213328_ok]
  decide +kernel
def t194414 : CertTree := (.branch false t213323 [(2,t213324),(7,t213325)])
theorem t194414_ok : checkTreeNode 11 72 13 [1,9,0,3,5,7,11,0,4,2] [] [] t194414 = true := by
  dsimp only [t194414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213323_ok,t213324_ok,t213325_ok]
  decide +kernel
def t194413 : CertTree := (.branch false t213320 [(6,t213321),(7,t213322)])
theorem t194413_ok : checkTreeNode 11 72 13 [1,9,11,3,5,7,0,0,4,2] [] [] t194413 = true := by
  dsimp only [t194413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213320_ok,t213321_ok,t213322_ok]
  decide +kernel
def t194412 : CertTree := (.conflictDup 4 6 7 9)
theorem t194412_ok : checkTreeNode 11 72 13 [1,0,7,3,5,11,9,12,4,2] [] [] t194412 = true := by
  decide +kernel
def t194411 : CertTree := (.conflictDup 0 3 5 7)
theorem t194411_ok : checkTreeNode 11 72 13 [1,12,7,3,5,11,9,0,4,2] [] [] t194411 = true := by
  decide +kernel
def t194410 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194410_ok : checkTreeNode 11 72 13 [1,0,7,3,5,11,9,0,4,2] [12] [] t194410 = true := by
  decide +kernel
def t194409 : CertTree := (.branch false t213317 [(5,t213318),(7,t213319)])
theorem t194409_ok : checkTreeNode 11 72 13 [1,11,7,3,5,0,9,0,4,2] [] [] t194409 = true := by
  dsimp only [t194409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213317_ok,t213318_ok,t213319_ok]
  decide +kernel
def t194408 : CertTree := (.branch false t213315 [(1,t213316)])
theorem t194408_ok : checkTreeNode 11 72 13 [1,0,7,3,5,9,11,12,4,2] [] [] t194408 = true := by
  dsimp only [t194408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213315_ok,t213316_ok]
  decide +kernel
def t194407 : CertTree := (.conflictDup 0 3 5 7)
theorem t194407_ok : checkTreeNode 11 72 13 [1,12,7,3,5,9,11,0,4,2] [] [] t194407 = true := by
  decide +kernel
def t194406 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194406_ok : checkTreeNode 11 72 13 [1,0,7,3,5,9,11,0,4,2] [12] [] t194406 = true := by
  decide +kernel
def t194405 : CertTree := (.conflictDup 4 6 6 10)
theorem t194405_ok : checkTreeNode 11 72 13 [1,0,5,3,12,10,9,7,4,2] [] [] t194405 = true := by
  decide +kernel
def t194404 : CertTree := (.conflictDup 0 2 7 10)
theorem t194404_ok : checkTreeNode 11 72 13 [1,12,5,3,0,10,9,7,4,2] [] [] t194404 = true := by
  decide +kernel
def t194403 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194403_ok : checkTreeNode 11 72 13 [1,0,5,3,0,10,9,7,4,2] [12] [] t194403 = true := by
  decide +kernel
def t194402 : CertTree := (.conflictDup 4 6 6 9)
theorem t194402_ok : checkTreeNode 11 72 13 [1,0,5,3,12,9,10,7,4,2] [] [] t194402 = true := by
  decide +kernel
def t194401 : CertTree := (.conflictDup 0 2 7 10)
theorem t194401_ok : checkTreeNode 11 72 13 [1,12,5,3,0,9,10,7,4,2] [] [] t194401 = true := by
  decide +kernel
def t194400 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194400_ok : checkTreeNode 11 72 13 [1,0,5,3,0,9,10,7,4,2] [12] [] t194400 = true := by
  decide +kernel
def t194399 : CertTree := (.advance 7 10 t213314)
theorem t194399_ok : checkTreeNode 11 72 13 [1,0,5,3,9,10,0,7,4,2] [] [] t194399 = true := by
  dsimp only [t194399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213314_ok]
  decide +kernel
def t194398 : CertTree := (.conflictDup 0 2 7 9)
theorem t194398_ok : checkTreeNode 11 72 13 [1,12,5,3,11,10,7,9,4,2] [] [] t194398 = true := by
  decide +kernel
def t194397 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t194397_ok : checkTreeNode 11 72 13 [1,0,5,3,11,10,7,9,4,2] [12] [] t194397 = true := by
  decide +kernel
def t194396 : CertTree := (.branch false t213311 [(5,t213312),(7,t213313)])
theorem t194396_ok : checkTreeNode 11 72 13 [1,10,5,3,9,0,7,0,4,2] [] [] t194396 = true := by
  dsimp only [t194396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213311_ok,t213312_ok,t213313_ok]
  decide +kernel
def t194395 : CertTree := (.conflictDup 4 6 7 10)
theorem t194395_ok : checkTreeNode 11 72 13 [1,0,5,3,7,11,9,12,4,2] [] [] t194395 = true := by
  decide +kernel
def t194394 : CertTree := (.conflictDup 1 4 5 7)
theorem t194394_ok : checkTreeNode 11 72 13 [1,12,5,3,7,11,9,0,4,2] [] [] t194394 = true := by
  decide +kernel
def t194393 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194393_ok : checkTreeNode 11 72 13 [1,0,5,3,7,11,9,0,4,2] [12] [] t194393 = true := by
  decide +kernel
def t194392 : CertTree := (.branch false t213308 [(5,t213309),(7,t213310)])
theorem t194392_ok : checkTreeNode 11 72 13 [1,11,5,3,7,0,9,0,4,2] [] [] t194392 = true := by
  dsimp only [t194392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213308_ok,t213309_ok,t213310_ok]
  decide +kernel
def t194391 : CertTree := (.conflictDup 4 6 7 9)
theorem t194391_ok : checkTreeNode 11 72 13 [1,0,5,3,7,9,11,12,4,2] [] [] t194391 = true := by
  decide +kernel
def t194390 : CertTree := (.conflictDup 1 4 5 7)
theorem t194390_ok : checkTreeNode 11 72 13 [1,12,5,3,7,9,11,0,4,2] [] [] t194390 = true := by
  decide +kernel
def t194389 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194389_ok : checkTreeNode 11 72 13 [1,0,5,3,7,9,11,0,4,2] [12] [] t194389 = true := by
  decide +kernel
def t194388 : CertTree := (.conflictDup 0 3 7 10)
theorem t194388_ok : checkTreeNode 11 72 13 [1,7,10,3,0,6,5,4,12,2] [] [] t194388 = true := by
  decide +kernel
def t194387 : CertTree := (.conflictDup 3 5 5 8)
theorem t194387_ok : checkTreeNode 11 72 13 [1,7,10,3,12,6,5,4,0,2] [] [] t194387 = true := by
  decide +kernel
def t194386 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t194386_ok : checkTreeNode 11 72 13 [1,7,10,3,0,6,5,4,0,2] [12] [] t194386 = true := by
  decide +kernel
def t194385 : CertTree := (.branch false t213305 [(2,t213306),(4,t213307)])
theorem t194385_ok : checkTreeNode 11 72 13 [1,6,0,3,0,11,5,4,8,2] [] [] t194385 = true := by
  dsimp only [t194385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213305_ok,t213306_ok,t213307_ok]
  decide +kernel
def t194384 : CertTree := (.branch false t213302 [(2,t213303),(5,t213304)])
theorem t194384_ok : checkTreeNode 11 72 13 [1,6,0,3,8,0,5,4,10,2] [] [] t194384 = true := by
  dsimp only [t194384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213302_ok,t213303_ok,t213304_ok]
  decide +kernel
def t194383 : CertTree := (.conflictDup 4 6 7 10)
theorem t194383_ok : checkTreeNode 11 72 13 [1,6,0,3,8,10,5,4,12,2] [] [] t194383 = true := by
  decide +kernel
def t194382 : CertTree := (.conflictDup 0 3 5 8)
theorem t194382_ok : checkTreeNode 11 72 13 [1,6,12,3,8,10,5,4,0,2] [] [] t194382 = true := by
  decide +kernel
def t194381 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194381_ok : checkTreeNode 11 72 13 [1,6,0,3,8,10,5,4,0,2] [12] [] t194381 = true := by
  decide +kernel
def t194380 : CertTree := (.conflictDup 1 3 7 9)
theorem t194380_ok : checkTreeNode 11 72 13 [1,6,10,3,8,0,5,4,12,2] [] [] t194380 = true := by
  decide +kernel
def t194379 : CertTree := (.conflictDup 2 5 5 8)
theorem t194379_ok : checkTreeNode 11 72 13 [1,6,10,3,8,12,5,4,0,2] [] [] t194379 = true := by
  decide +kernel
def t194378 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t194378_ok : checkTreeNode 11 72 13 [1,6,10,3,8,0,5,4,0,2] [12] [] t194378 = true := by
  decide +kernel
def t165573 : CertTree := (.branch false t194432 [(1,t194433),(2,t194434)])
theorem t165573_ok : checkTreeNode 11 72 12 [1,0,0,3,5,10,9,7,4,2] [] [] t165573 = true := by
  dsimp only [t165573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194432_ok,t194433_ok,t194434_ok]
  decide +kernel
def t165572 : CertTree := (.branch false t194429 [(2,t194430),(5,t194431)])
theorem t165572_ok : checkTreeNode 11 72 12 [1,10,0,3,5,0,7,9,4,2] [] [] t165572 = true := by
  dsimp only [t165572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194429_ok,t194430_ok,t194431_ok]
  decide +kernel
def t165571 : CertTree := (.conflictDup 3 6 7 10)
theorem t165571_ok : checkTreeNode 11 72 12 [1,0,10,3,5,9,7,11,4,2] [] [] t165571 = true := by
  decide +kernel
def t165570 : CertTree := (.conflictDup 1 3 4 7)
theorem t165570_ok : checkTreeNode 11 72 12 [1,11,10,3,5,9,7,0,4,2] [] [] t165570 = true := by
  decide +kernel
def t165569 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165569_ok : checkTreeNode 11 72 12 [1,0,10,3,5,9,7,0,4,2] [11] [] t165569 = true := by
  decide +kernel
def t165568 : CertTree := (.branch false t194426 [(2,t194427),(7,t194428)])
theorem t165568_ok : checkTreeNode 11 72 12 [1,10,0,3,5,9,7,0,4,2] [] [] t165568 = true := by
  dsimp only [t165568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194426_ok,t194427_ok,t194428_ok]
  decide +kernel
def t165567 : CertTree := (.advance 2 4 t194425)
theorem t165567_ok : checkTreeNode 11 72 12 [1,10,9,3,5,0,7,0,4,2] [] [] t165567 = true := by
  dsimp only [t165567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194425_ok]
  decide +kernel
def t165566 : CertTree := (.branch false t194422 [(2,t194423),(5,t194424)])
theorem t165566_ok : checkTreeNode 11 72 12 [1,9,0,3,5,0,7,11,4,2] [] [] t165566 = true := by
  dsimp only [t165566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194422_ok,t194423_ok,t194424_ok]
  decide +kernel
def t165565 : CertTree := (.branch false t194419 [(2,t194420),(7,t194421)])
theorem t165565_ok : checkTreeNode 11 72 12 [1,9,0,3,5,11,7,0,4,2] [] [] t165565 = true := by
  dsimp only [t165565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194419_ok,t194420_ok,t194421_ok]
  decide +kernel
def t165564 : CertTree := (.branch false t194416 [(5,t194417),(7,t194418)])
theorem t165564_ok : checkTreeNode 11 72 12 [1,9,11,3,5,0,7,0,4,2] [] [] t165564 = true := by
  dsimp only [t165564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194416_ok,t194417_ok,t194418_ok]
  decide +kernel
def t165563 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t165563_ok : checkTreeNode 11 72 12 [1,9,0,3,5,0,7,0,4,2] [11] [] t165563 = true := by
  decide +kernel
def t165562 : CertTree := (.conflictDup 3 6 7 9)
theorem t165562_ok : checkTreeNode 11 72 12 [1,0,10,3,5,7,9,11,4,2] [] [] t165562 = true := by
  decide +kernel
def t165561 : CertTree := (.conflictDup 1 3 4 7)
theorem t165561_ok : checkTreeNode 11 72 12 [1,11,10,3,5,7,9,0,4,2] [] [] t165561 = true := by
  decide +kernel
def t165560 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165560_ok : checkTreeNode 11 72 12 [1,0,10,3,5,7,9,0,4,2] [11] [] t165560 = true := by
  decide +kernel
def t165559 : CertTree := (.advance 4 6 t194415)
theorem t165559_ok : checkTreeNode 11 72 12 [1,10,0,3,5,7,9,0,4,2] [] [] t165559 = true := by
  dsimp only [t165559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194415_ok]
  decide +kernel
def t165558 : CertTree := (.conflictDup 3 6 7 9)
theorem t165558_ok : checkTreeNode 11 72 12 [1,9,0,3,5,7,0,11,4,2] [] [] t165558 = true := by
  decide +kernel
def t165557 : CertTree := (.advance 4 6 t194414)
theorem t165557_ok : checkTreeNode 11 72 12 [1,9,0,3,5,7,11,0,4,2] [] [] t165557 = true := by
  dsimp only [t165557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194414_ok]
  decide +kernel
def t165556 : CertTree := (.advance 4 6 t194413)
theorem t165556_ok : checkTreeNode 11 72 12 [1,9,11,3,5,7,0,0,4,2] [] [] t165556 = true := by
  dsimp only [t165556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194413_ok]
  decide +kernel
def t165555 : CertTree := (.dual 9 [(1,p 0xa9e39cc2c318818c2),(2,p 0x54739c20c6)] [])
theorem t165555_ok : checkTreeNode 11 72 12 [1,9,0,3,5,7,0,0,4,2] [11] [] t165555 = true := by
  decide +kernel
def t165554 : CertTree := (.conflictDup 2 5 7 9)
theorem t165554_ok : checkTreeNode 11 72 12 [1,0,7,3,5,0,9,11,4,2] [] [] t165554 = true := by
  decide +kernel
def t165553 : CertTree := (.branch false t194410 [(1,t194411),(7,t194412)])
theorem t165553_ok : checkTreeNode 11 72 12 [1,0,7,3,5,11,9,0,4,2] [] [] t165553 = true := by
  dsimp only [t165553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194410_ok,t194411_ok,t194412_ok]
  decide +kernel
def t165552 : CertTree := (.advance 0 2 t194409)
theorem t165552_ok : checkTreeNode 11 72 12 [1,11,7,3,5,0,9,0,4,2] [] [] t165552 = true := by
  dsimp only [t165552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194409_ok]
  decide +kernel
def t165551 : CertTree := (.dual 10000 [(385,p 0x2a520e4c731439881cc3162882),(1153,p 0x15250722318a18c4122082),(385,p 0x318c)] [])
theorem t165551_ok : checkTreeNode 11 72 12 [1,0,7,3,5,0,9,0,4,2] [11] [] t165551 = true := by
  decide +kernel
def t165550 : CertTree := (.conflictDup 3 6 7 10)
theorem t165550_ok : checkTreeNode 11 72 12 [1,0,7,3,5,9,0,11,4,2] [] [] t165550 = true := by
  decide +kernel
def t165549 : CertTree := (.branch false t194406 [(1,t194407),(7,t194408)])
theorem t165549_ok : checkTreeNode 11 72 12 [1,0,7,3,5,9,11,0,4,2] [] [] t165549 = true := by
  dsimp only [t165549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194406_ok,t194407_ok,t194408_ok]
  decide +kernel
def t165548 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t165548_ok : checkTreeNode 11 72 12 [1,11,7,3,5,9,0,0,4,2] [] [] t165548 = true := by
  decide +kernel
def t165547 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t165547_ok : checkTreeNode 11 72 12 [1,0,7,3,5,9,0,0,4,2] [11] [] t165547 = true := by
  decide +kernel
def t165546 : CertTree := (.branch false t194403 [(1,t194404),(4,t194405)])
theorem t165546_ok : checkTreeNode 11 72 12 [1,0,5,3,0,10,9,7,4,2] [] [] t165546 = true := by
  dsimp only [t165546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194403_ok,t194404_ok,t194405_ok]
  decide +kernel
def t165545 : CertTree := (.branch false t194400 [(1,t194401),(4,t194402)])
theorem t165545_ok : checkTreeNode 11 72 12 [1,0,5,3,0,9,10,7,4,2] [] [] t165545 = true := by
  dsimp only [t165545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194400_ok,t194401_ok,t194402_ok]
  decide +kernel
def t165544 : CertTree := (.advance 3 5 t194399)
theorem t165544_ok : checkTreeNode 11 72 12 [1,0,5,3,9,10,0,7,4,2] [] [] t165544 = true := by
  dsimp only [t165544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194399_ok]
  decide +kernel
def t165543 : CertTree := (.branch false t194397 [(1,t194398)])
theorem t165543_ok : checkTreeNode 11 72 12 [1,0,5,3,11,10,7,9,4,2] [] [] t165543 = true := by
  dsimp only [t165543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194397_ok,t194398_ok]
  decide +kernel
def t165542 : CertTree := (.conflictDup 0 4 6 9)
theorem t165542_ok : checkTreeNode 11 72 12 [1,11,5,3,0,10,7,9,4,2] [] [] t165542 = true := by
  decide +kernel
def t165541 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165541_ok : checkTreeNode 11 72 12 [1,0,5,3,0,10,7,9,4,2] [11] [] t165541 = true := by
  decide +kernel
def t165540 : CertTree := (.conflictDup 3 6 6 9)
theorem t165540_ok : checkTreeNode 11 72 12 [1,0,5,3,10,9,7,11,4,2] [] [] t165540 = true := by
  decide +kernel
def t165539 : CertTree := (.conflictDup 1 3 5 7)
theorem t165539_ok : checkTreeNode 11 72 12 [1,11,5,3,10,9,7,0,4,2] [] [] t165539 = true := by
  decide +kernel
def t165538 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165538_ok : checkTreeNode 11 72 12 [1,0,5,3,10,9,7,0,4,2] [11] [] t165538 = true := by
  decide +kernel
def t165537 : CertTree := (.advance 3 5 t194396)
theorem t165537_ok : checkTreeNode 11 72 12 [1,10,5,3,9,0,7,0,4,2] [] [] t165537 = true := by
  dsimp only [t165537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194396_ok]
  decide +kernel
def t165536 : CertTree := (.conflictDup 1 4 7 10)
theorem t165536_ok : checkTreeNode 11 72 12 [1,9,5,3,0,0,7,11,4,2] [] [] t165536 = true := by
  decide +kernel
def t165535 : CertTree := (.conflictDup 0 4 5 7)
theorem t165535_ok : checkTreeNode 11 72 12 [1,9,5,3,0,11,7,0,4,2] [] [] t165535 = true := by
  decide +kernel
def t165534 : CertTree := (.conflictDup 1 3 3 5)
theorem t165534_ok : checkTreeNode 11 72 12 [1,9,5,3,11,0,7,0,4,2] [] [] t165534 = true := by
  decide +kernel
def t165533 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t165533_ok : checkTreeNode 11 72 12 [1,9,5,3,0,0,7,0,4,2] [11] [] t165533 = true := by
  decide +kernel
def t165532 : CertTree := (.conflictDup 2 5 6 8)
theorem t165532_ok : checkTreeNode 11 72 12 [1,0,5,3,11,7,10,9,4,2] [] [] t165532 = true := by
  decide +kernel
def t165531 : CertTree := (.conflictDup 1 4 6 8)
theorem t165531_ok : checkTreeNode 11 72 12 [1,11,5,3,0,7,10,9,4,2] [] [] t165531 = true := by
  decide +kernel
def t165530 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165530_ok : checkTreeNode 11 72 12 [1,0,5,3,0,7,10,9,4,2] [11] [] t165530 = true := by
  decide +kernel
def t165529 : CertTree := (.conflictDup 4 6 7 10)
theorem t165529_ok : checkTreeNode 11 72 12 [1,0,5,3,10,7,9,11,4,2] [] [] t165529 = true := by
  decide +kernel
def t165528 : CertTree := (.conflictDup 1 3 5 7)
theorem t165528_ok : checkTreeNode 11 72 12 [1,11,5,3,10,7,9,0,4,2] [] [] t165528 = true := by
  decide +kernel
def t165527 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165527_ok : checkTreeNode 11 72 12 [1,0,5,3,10,7,9,0,4,2] [11] [] t165527 = true := by
  decide +kernel
def t165526 : CertTree := (.conflictDup 1 4 7 10)
theorem t165526_ok : checkTreeNode 11 72 12 [1,9,5,3,0,7,0,11,4,2] [] [] t165526 = true := by
  decide +kernel
def t165525 : CertTree := (.conflictDup 0 4 5 7)
theorem t165525_ok : checkTreeNode 11 72 12 [1,9,5,3,0,7,11,0,4,2] [] [] t165525 = true := by
  decide +kernel
def t165524 : CertTree := (.conflictDup 0 4 4 6)
theorem t165524_ok : checkTreeNode 11 72 12 [1,9,5,3,11,7,0,0,4,2] [] [] t165524 = true := by
  decide +kernel
def t165523 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t165523_ok : checkTreeNode 11 72 12 [1,9,5,3,0,7,0,0,4,2] [11] [] t165523 = true := by
  decide +kernel
def t165522 : CertTree := (.conflictDup 2 5 7 9)
theorem t165522_ok : checkTreeNode 11 72 12 [1,0,5,3,7,0,9,11,4,2] [] [] t165522 = true := by
  decide +kernel
def t165521 : CertTree := (.branch false t194393 [(1,t194394),(7,t194395)])
theorem t165521_ok : checkTreeNode 11 72 12 [1,0,5,3,7,11,9,0,4,2] [] [] t165521 = true := by
  dsimp only [t165521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194393_ok,t194394_ok,t194395_ok]
  decide +kernel
def t165520 : CertTree := (.advance 0 2 t194392)
theorem t165520_ok : checkTreeNode 11 72 12 [1,11,5,3,7,0,9,0,4,2] [] [] t165520 = true := by
  dsimp only [t165520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194392_ok]
  decide +kernel
def t165519 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t165519_ok : checkTreeNode 11 72 12 [1,0,5,3,7,0,9,0,4,2] [11] [] t165519 = true := by
  decide +kernel
def t165518 : CertTree := (.conflictDup 2 5 7 9)
theorem t165518_ok : checkTreeNode 11 72 12 [1,0,5,3,7,9,0,11,4,2] [] [] t165518 = true := by
  decide +kernel
def t165517 : CertTree := (.branch false t194389 [(1,t194390),(7,t194391)])
theorem t165517_ok : checkTreeNode 11 72 12 [1,0,5,3,7,9,11,0,4,2] [] [] t165517 = true := by
  dsimp only [t165517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194389_ok,t194390_ok,t194391_ok]
  decide +kernel
def t165516 : CertTree := (.conflictDup 1 3 4 6)
theorem t165516_ok : checkTreeNode 11 72 12 [1,11,5,3,7,9,0,0,4,2] [] [] t165516 = true := by
  decide +kernel
def t165515 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t165515_ok : checkTreeNode 11 72 12 [1,0,5,3,7,9,0,0,4,2] [11] [] t165515 = true := by
  decide +kernel
def t165514 : CertTree := (.branch false t194386 [(4,t194387),(8,t194388)])
theorem t165514_ok : checkTreeNode 11 72 12 [1,7,10,3,0,6,5,4,0,2] [] [] t165514 = true := by
  dsimp only [t165514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194386_ok,t194387_ok,t194388_ok]
  decide +kernel
def t165513 : CertTree := (.advance 7 9 t194385)
theorem t165513_ok : checkTreeNode 11 72 12 [1,6,0,3,0,11,5,4,8,2] [] [] t165513 = true := by
  dsimp only [t165513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194385_ok]
  decide +kernel
def t165512 : CertTree := (.conflictDup 3 5 7 10)
theorem t165512_ok : checkTreeNode 11 72 12 [1,6,0,3,11,0,5,4,8,2] [] [] t165512 = true := by
  decide +kernel
def t165511 : CertTree := (.conflictDup 2 4 7 10)
theorem t165511_ok : checkTreeNode 11 72 12 [1,6,11,3,0,0,5,4,8,2] [] [] t165511 = true := by
  decide +kernel
def t165510 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t165510_ok : checkTreeNode 11 72 12 [1,6,0,3,0,0,5,4,8,2] [11] [] t165510 = true := by
  decide +kernel
def t165509 : CertTree := (.conflictDup 3 5 7 9)
theorem t165509_ok : checkTreeNode 11 72 12 [1,6,0,3,11,8,5,4,10,2] [] [] t165509 = true := by
  decide +kernel
def t165508 : CertTree := (.conflictDup 2 4 7 9)
theorem t165508_ok : checkTreeNode 11 72 12 [1,6,11,3,0,8,5,4,10,2] [] [] t165508 = true := by
  decide +kernel
def t165507 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t165507_ok : checkTreeNode 11 72 12 [1,6,0,3,0,8,5,4,10,2] [11] [] t165507 = true := by
  decide +kernel
def t165506 : CertTree := (.advance 8 10 t194384)
theorem t165506_ok : checkTreeNode 11 72 12 [1,6,0,3,8,0,5,4,10,2] [] [] t165506 = true := by
  dsimp only [t165506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194384_ok]
  decide +kernel
def t165505 : CertTree := (.branch false t194381 [(2,t194382),(8,t194383)])
theorem t165505_ok : checkTreeNode 11 72 12 [1,6,0,3,8,10,5,4,0,2] [] [] t165505 = true := by
  dsimp only [t165505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194381_ok,t194382_ok,t194383_ok]
  decide +kernel
def t165504 : CertTree := (.branch false t194378 [(5,t194379),(8,t194380)])
theorem t165504_ok : checkTreeNode 11 72 12 [1,6,10,3,8,0,5,4,0,2] [] [] t165504 = true := by
  dsimp only [t165504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194378_ok,t194379_ok,t194380_ok]
  decide +kernel
def t129035 : CertTree := (.advance 7 9 t165573)
theorem t129035_ok : checkTreeNode 11 72 11 [1,0,0,3,5,10,9,7,4,2] [] [] t129035 = true := by
  dsimp only [t129035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165573_ok]
  decide +kernel
def t129034 : CertTree := (.conflictDup 2 4 7 10)
theorem t129034_ok : checkTreeNode 11 72 11 [1,0,10,3,5,0,9,7,4,2] [] [] t129034 = true := by
  decide +kernel
def t129033 : CertTree := (.conflictDup 0 2 7 9)
theorem t129033_ok : checkTreeNode 11 72 11 [1,10,0,3,5,0,9,7,4,2] [] [] t129033 = true := by
  decide +kernel
def t129032 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t129032_ok : checkTreeNode 11 72 11 [1,0,0,3,5,0,9,7,4,2] [10] [] t129032 = true := by
  decide +kernel
def t129031 : CertTree := (.conflictDup 3 6 6 8)
theorem t129031_ok : checkTreeNode 11 72 11 [1,0,0,3,5,9,10,7,4,2] [] [] t129031 = true := by
  decide +kernel
def t129030 : CertTree := (.conflictDup 2 4 7 10)
theorem t129030_ok : checkTreeNode 11 72 11 [1,0,10,3,5,9,0,7,4,2] [] [] t129030 = true := by
  decide +kernel
def t129029 : CertTree := (.conflictDup 0 2 7 9)
theorem t129029_ok : checkTreeNode 11 72 11 [1,10,0,3,5,9,0,7,4,2] [] [] t129029 = true := by
  decide +kernel
def t129028 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t129028_ok : checkTreeNode 11 72 11 [1,0,0,3,5,9,0,7,4,2] [10] [] t129028 = true := by
  decide +kernel
def t129027 : CertTree := (.conflictDup 2 5 6 8)
theorem t129027_ok : checkTreeNode 11 72 11 [1,0,9,3,5,0,10,7,4,2] [] [] t129027 = true := by
  decide +kernel
def t129026 : CertTree := (.dual 2 [(1,p 0x1ce70a1082),(1,p 0x39ce)] [])
theorem t129026_ok : checkTreeNode 11 72 11 [1,0,9,3,5,10,0,7,4,2] [] [] t129026 = true := by
  decide +kernel
def t129025 : CertTree := (.conflictDup 0 2 7 9)
theorem t129025_ok : checkTreeNode 11 72 11 [1,10,9,3,5,0,0,7,4,2] [] [] t129025 = true := by
  decide +kernel
def t129024 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t129024_ok : checkTreeNode 11 72 11 [1,0,9,3,5,0,0,7,4,2] [10] [] t129024 = true := by
  decide +kernel
def t129023 : CertTree := (.conflictDup 4 6 7 10)
theorem t129023_ok : checkTreeNode 11 72 11 [1,0,0,3,5,10,7,9,4,2] [] [] t129023 = true := by
  decide +kernel
def t129022 : CertTree := (.conflictDup 2 4 7 9)
theorem t129022_ok : checkTreeNode 11 72 11 [1,0,10,3,5,0,7,9,4,2] [] [] t129022 = true := by
  decide +kernel
def t129021 : CertTree := (.advance 0 2 t165572)
theorem t129021_ok : checkTreeNode 11 72 11 [1,10,0,3,5,0,7,9,4,2] [] [] t129021 = true := by
  dsimp only [t129021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165572_ok]
  decide +kernel
def t129020 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t129020_ok : checkTreeNode 11 72 11 [1,0,0,3,5,0,7,9,4,2] [10] [] t129020 = true := by
  decide +kernel
def t129019 : CertTree := (.conflictDup 5 7 7 10)
theorem t129019_ok : checkTreeNode 11 72 11 [1,0,0,3,5,9,7,10,4,2] [] [] t129019 = true := by
  decide +kernel
def t129018 : CertTree := (.branch false t165569 [(1,t165570),(7,t165571)])
theorem t129018_ok : checkTreeNode 11 72 11 [1,0,10,3,5,9,7,0,4,2] [] [] t129018 = true := by
  dsimp only [t129018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165569_ok,t165570_ok,t165571_ok]
  decide +kernel
def t129017 : CertTree := (.advance 0 2 t165568)
theorem t129017_ok : checkTreeNode 11 72 11 [1,10,0,3,5,9,7,0,4,2] [] [] t129017 = true := by
  dsimp only [t129017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165568_ok]
  decide +kernel
def t129016 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t129016_ok : checkTreeNode 11 72 11 [1,0,0,3,5,9,7,0,4,2] [10] [] t129016 = true := by
  decide +kernel
def t129015 : CertTree := (.conflictDup 2 5 6 8)
theorem t129015_ok : checkTreeNode 11 72 11 [1,0,9,3,5,0,7,10,4,2] [] [] t129015 = true := by
  decide +kernel
def t129014 : CertTree := (.conflictDup 2 5 5 7)
theorem t129014_ok : checkTreeNode 11 72 11 [1,0,9,3,5,10,7,0,4,2] [] [] t129014 = true := by
  decide +kernel
def t129013 : CertTree := (.advance 0 2 t165567)
theorem t129013_ok : checkTreeNode 11 72 11 [1,10,9,3,5,0,7,0,4,2] [] [] t129013 = true := by
  dsimp only [t129013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165567_ok]
  decide +kernel
def t129012 : CertTree := (.dual 9999 [(667,p 0x15290726398a1cc4162082),(666,p 0x15290722398a1cc4122082),(1334,p 0x1084)] [])
theorem t129012_ok : checkTreeNode 11 72 11 [1,0,9,3,5,0,7,0,4,2] [10] [] t129012 = true := by
  decide +kernel
def t129011 : CertTree := (.branch false t165563 [(2,t165564),(5,t165565),(7,t165566)])
theorem t129011_ok : checkTreeNode 11 72 11 [1,9,0,3,5,0,7,0,4,2] [] [] t129011 = true := by
  dsimp only [t129011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165563_ok,t165564_ok,t165565_ok,t165566_ok]
  decide +kernel
def t129010 : CertTree := (.conflictDup 5 7 7 10)
theorem t129010_ok : checkTreeNode 11 72 11 [1,0,0,3,5,7,9,10,4,2] [] [] t129010 = true := by
  decide +kernel
def t129009 : CertTree := (.branch false t165560 [(1,t165561),(7,t165562)])
theorem t129009_ok : checkTreeNode 11 72 11 [1,0,10,3,5,7,9,0,4,2] [] [] t129009 = true := by
  dsimp only [t129009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165560_ok,t165561_ok,t165562_ok]
  decide +kernel
def t129008 : CertTree := (.advance 0 2 t165559)
theorem t129008_ok : checkTreeNode 11 72 11 [1,10,0,3,5,7,9,0,4,2] [] [] t129008 = true := by
  dsimp only [t129008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165559_ok]
  decide +kernel
def t129007 : CertTree := (.dual 8 [(1,p 0xa9483884185922082),(1,p 0x842038a1082)] [])
theorem t129007_ok : checkTreeNode 11 72 11 [1,0,0,3,5,7,9,0,4,2] [10] [] t129007 = true := by
  decide +kernel
def t129006 : CertTree := (.branch false t165555 [(2,t165556),(6,t165557),(7,t165558)])
theorem t129006_ok : checkTreeNode 11 72 11 [1,9,0,3,5,7,0,0,4,2] [] [] t129006 = true := by
  dsimp only [t129006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165555_ok,t165556_ok,t165557_ok,t165558_ok]
  decide +kernel
def t129005 : CertTree := (.branch false t165551 [(1,t165552),(5,t165553),(7,t165554)])
theorem t129005_ok : checkTreeNode 11 72 11 [1,0,7,3,5,0,9,0,4,2] [] [] t129005 = true := by
  dsimp only [t129005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165551_ok,t165552_ok,t165553_ok,t165554_ok]
  decide +kernel
def t129004 : CertTree := (.branch false t165547 [(1,t165548),(6,t165549),(7,t165550)])
theorem t129004_ok : checkTreeNode 11 72 11 [1,0,7,3,5,9,0,0,4,2] [] [] t129004 = true := by
  dsimp only [t129004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165547_ok,t165548_ok,t165549_ok,t165550_ok]
  decide +kernel
def t129003 : CertTree := (.advance 7 9 t165546)
theorem t129003_ok : checkTreeNode 11 72 11 [1,0,5,3,0,10,9,7,4,2] [] [] t129003 = true := by
  dsimp only [t129003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165546_ok]
  decide +kernel
def t129002 : CertTree := (.conflictDup 3 5 7 10)
theorem t129002_ok : checkTreeNode 11 72 11 [1,0,5,3,10,0,9,7,4,2] [] [] t129002 = true := by
  decide +kernel
def t129001 : CertTree := (.conflictDup 0 2 7 9)
theorem t129001_ok : checkTreeNode 11 72 11 [1,10,5,3,0,0,9,7,4,2] [] [] t129001 = true := by
  decide +kernel
def t129000 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t129000_ok : checkTreeNode 11 72 11 [1,0,5,3,0,0,9,7,4,2] [10] [] t129000 = true := by
  decide +kernel
def t128999 : CertTree := (.advance 7 9 t165545)
theorem t128999_ok : checkTreeNode 11 72 11 [1,0,5,3,0,9,10,7,4,2] [] [] t128999 = true := by
  dsimp only [t128999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165545_ok]
  decide +kernel
def t128998 : CertTree := (.conflictDup 3 5 7 10)
theorem t128998_ok : checkTreeNode 11 72 11 [1,0,5,3,10,9,0,7,4,2] [] [] t128998 = true := by
  decide +kernel
def t128997 : CertTree := (.conflictDup 0 2 7 9)
theorem t128997_ok : checkTreeNode 11 72 11 [1,10,5,3,0,9,0,7,4,2] [] [] t128997 = true := by
  decide +kernel
def t128996 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128996_ok : checkTreeNode 11 72 11 [1,0,5,3,0,9,0,7,4,2] [10] [] t128996 = true := by
  decide +kernel
def t128995 : CertTree := (.conflictDup 2 5 6 8)
theorem t128995_ok : checkTreeNode 11 72 11 [1,0,5,3,9,0,10,7,4,2] [] [] t128995 = true := by
  decide +kernel
def t128994 : CertTree := (.advance 7 9 t165544)
theorem t128994_ok : checkTreeNode 11 72 11 [1,0,5,3,9,10,0,7,4,2] [] [] t128994 = true := by
  dsimp only [t128994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165544_ok]
  decide +kernel
def t128993 : CertTree := (.conflictDup 0 2 7 9)
theorem t128993_ok : checkTreeNode 11 72 11 [1,10,5,3,9,0,0,7,4,2] [] [] t128993 = true := by
  decide +kernel
def t128992 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t128992_ok : checkTreeNode 11 72 11 [1,0,5,3,9,0,0,7,4,2] [10] [] t128992 = true := by
  decide +kernel
def t128991 : CertTree := (.branch false t165541 [(1,t165542),(4,t165543)])
theorem t128991_ok : checkTreeNode 11 72 11 [1,0,5,3,0,10,7,9,4,2] [] [] t128991 = true := by
  dsimp only [t128991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165541_ok,t165542_ok,t165543_ok]
  decide +kernel
def t128990 : CertTree := (.conflictDup 3 5 7 9)
theorem t128990_ok : checkTreeNode 11 72 11 [1,0,5,3,10,0,7,9,4,2] [] [] t128990 = true := by
  decide +kernel
def t128989 : CertTree := (.conflictDup 1 3 7 10)
theorem t128989_ok : checkTreeNode 11 72 11 [1,10,5,3,0,0,7,9,4,2] [] [] t128989 = true := by
  decide +kernel
def t128988 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128988_ok : checkTreeNode 11 72 11 [1,0,5,3,0,0,7,9,4,2] [10] [] t128988 = true := by
  decide +kernel
def t128987 : CertTree := (.conflictDup 5 7 7 10)
theorem t128987_ok : checkTreeNode 11 72 11 [1,0,5,3,0,9,7,10,4,2] [] [] t128987 = true := by
  decide +kernel
def t128986 : CertTree := (.branch false t165538 [(1,t165539),(7,t165540)])
theorem t128986_ok : checkTreeNode 11 72 11 [1,0,5,3,10,9,7,0,4,2] [] [] t128986 = true := by
  dsimp only [t128986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165538_ok,t165539_ok,t165540_ok]
  decide +kernel
def t128985 : CertTree := (.conflictDup 0 3 5 7)
theorem t128985_ok : checkTreeNode 11 72 11 [1,10,5,3,0,9,7,0,4,2] [] [] t128985 = true := by
  decide +kernel
def t128984 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128984_ok : checkTreeNode 11 72 11 [1,0,5,3,0,9,7,0,4,2] [10] [] t128984 = true := by
  decide +kernel
def t128983 : CertTree := (.conflictDup 2 5 6 8)
theorem t128983_ok : checkTreeNode 11 72 11 [1,0,5,3,9,0,7,10,4,2] [] [] t128983 = true := by
  decide +kernel
def t128982 : CertTree := (.conflictDup 2 5 5 7)
theorem t128982_ok : checkTreeNode 11 72 11 [1,0,5,3,9,10,7,0,4,2] [] [] t128982 = true := by
  decide +kernel
def t128981 : CertTree := (.advance 0 2 t165537)
theorem t128981_ok : checkTreeNode 11 72 11 [1,10,5,3,9,0,7,0,4,2] [] [] t128981 = true := by
  dsimp only [t128981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165537_ok]
  decide +kernel
def t128980 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128980_ok : checkTreeNode 11 72 11 [1,0,5,3,9,0,7,0,4,2] [10] [] t128980 = true := by
  decide +kernel
def t128979 : CertTree := (.branch false t165533 [(4,t165534),(5,t165535),(7,t165536)])
theorem t128979_ok : checkTreeNode 11 72 11 [1,9,5,3,0,0,7,0,4,2] [] [] t128979 = true := by
  dsimp only [t128979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165533_ok,t165534_ok,t165535_ok,t165536_ok]
  decide +kernel
def t128978 : CertTree := (.branch false t165530 [(1,t165531),(4,t165532)])
theorem t128978_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,10,9,4,2] [] [] t128978 = true := by
  dsimp only [t128978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165530_ok,t165531_ok,t165532_ok]
  decide +kernel
def t128977 : CertTree := (.conflictDup 3 5 7 9)
theorem t128977_ok : checkTreeNode 11 72 11 [1,0,5,3,10,7,0,9,4,2] [] [] t128977 = true := by
  decide +kernel
def t128976 : CertTree := (.conflictDup 1 3 7 10)
theorem t128976_ok : checkTreeNode 11 72 11 [1,10,5,3,0,7,0,9,4,2] [] [] t128976 = true := by
  decide +kernel
def t128975 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128975_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,0,9,4,2] [10] [] t128975 = true := by
  decide +kernel
def t128974 : CertTree := (.conflictDup 5 7 7 10)
theorem t128974_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,9,10,4,2] [] [] t128974 = true := by
  decide +kernel
def t128973 : CertTree := (.branch false t165527 [(1,t165528),(7,t165529)])
theorem t128973_ok : checkTreeNode 11 72 11 [1,0,5,3,10,7,9,0,4,2] [] [] t128973 = true := by
  dsimp only [t128973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165527_ok,t165528_ok,t165529_ok]
  decide +kernel
def t128972 : CertTree := (.conflictDup 0 3 5 7)
theorem t128972_ok : checkTreeNode 11 72 11 [1,10,5,3,0,7,9,0,4,2] [] [] t128972 = true := by
  decide +kernel
def t128971 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128971_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,9,0,4,2] [10] [] t128971 = true := by
  decide +kernel
def t128970 : CertTree := (.conflictDup 4 6 7 10)
theorem t128970_ok : checkTreeNode 11 72 11 [1,0,5,3,9,7,0,10,4,2] [] [] t128970 = true := by
  decide +kernel
def t128969 : CertTree := (.conflictDup 2 5 5 7)
theorem t128969_ok : checkTreeNode 11 72 11 [1,0,5,3,9,7,10,0,4,2] [] [] t128969 = true := by
  decide +kernel
def t128968 : CertTree := (.conflictDup 0 3 4 6)
theorem t128968_ok : checkTreeNode 11 72 11 [1,10,5,3,9,7,0,0,4,2] [] [] t128968 = true := by
  decide +kernel
def t128967 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t128967_ok : checkTreeNode 11 72 11 [1,0,5,3,9,7,0,0,4,2] [10] [] t128967 = true := by
  decide +kernel
def t128966 : CertTree := (.branch false t165523 [(4,t165524),(6,t165525),(7,t165526)])
theorem t128966_ok : checkTreeNode 11 72 11 [1,9,5,3,0,7,0,0,4,2] [] [] t128966 = true := by
  dsimp only [t128966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165523_ok,t165524_ok,t165525_ok,t165526_ok]
  decide +kernel
def t128965 : CertTree := (.branch false t165519 [(1,t165520),(5,t165521),(7,t165522)])
theorem t128965_ok : checkTreeNode 11 72 11 [1,0,5,3,7,0,9,0,4,2] [] [] t128965 = true := by
  dsimp only [t128965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165519_ok,t165520_ok,t165521_ok,t165522_ok]
  decide +kernel
def t128964 : CertTree := (.branch false t165515 [(1,t165516),(6,t165517),(7,t165518)])
theorem t128964_ok : checkTreeNode 11 72 11 [1,0,5,3,7,9,0,0,4,2] [] [] t128964 = true := by
  dsimp only [t128964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165515_ok,t165516_ok,t165517_ok,t165518_ok]
  decide +kernel
def t128963 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t128963_ok : checkTreeNode 11 72 11 [1,7,0,3,0,6,5,4,10,2] [] [] t128963 = true := by
  decide +kernel
def t128962 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t128962_ok : checkTreeNode 11 72 11 [1,7,0,3,10,6,5,4,0,2] [] [] t128962 = true := by
  decide +kernel
def t128961 : CertTree := (.advance 5 7 t165514)
theorem t128961_ok : checkTreeNode 11 72 11 [1,7,10,3,0,6,5,4,0,2] [] [] t128961 = true := by
  dsimp only [t128961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165514_ok]
  decide +kernel
def t128960 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t128960_ok : checkTreeNode 11 72 11 [1,7,0,3,0,6,5,4,0,2] [10] [] t128960 = true := by
  decide +kernel
def t128959 : CertTree := (.branch false t165510 [(2,t165511),(4,t165512),(5,t165513)])
theorem t128959_ok : checkTreeNode 11 72 11 [1,6,0,3,0,0,5,4,8,2] [] [] t128959 = true := by
  dsimp only [t128959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165510_ok,t165511_ok,t165512_ok,t165513_ok]
  decide +kernel
def t128958 : CertTree := (.branch false t165507 [(2,t165508),(4,t165509)])
theorem t128958_ok : checkTreeNode 11 72 11 [1,6,0,3,0,8,5,4,10,2] [] [] t128958 = true := by
  dsimp only [t128958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165507_ok,t165508_ok,t165509_ok]
  decide +kernel
def t128957 : CertTree := (.conflictDup 3 5 5 7)
theorem t128957_ok : checkTreeNode 11 72 11 [1,6,0,3,10,8,5,4,0,2] [] [] t128957 = true := by
  decide +kernel
def t128956 : CertTree := (.conflictDup 0 3 5 8)
theorem t128956_ok : checkTreeNode 11 72 11 [1,6,10,3,0,8,5,4,0,2] [] [] t128956 = true := by
  decide +kernel
def t128955 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t128955_ok : checkTreeNode 11 72 11 [1,6,0,3,0,8,5,4,0,2] [10] [] t128955 = true := by
  decide +kernel
def t128954 : CertTree := (.advance 3 5 t165506)
theorem t128954_ok : checkTreeNode 11 72 11 [1,6,0,3,8,0,5,4,10,2] [] [] t128954 = true := by
  dsimp only [t128954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165506_ok]
  decide +kernel
def t128953 : CertTree := (.advance 3 5 t165505)
theorem t128953_ok : checkTreeNode 11 72 11 [1,6,0,3,8,10,5,4,0,2] [] [] t128953 = true := by
  dsimp only [t128953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165505_ok]
  decide +kernel
def t128952 : CertTree := (.advance 3 5 t165504)
theorem t128952_ok : checkTreeNode 11 72 11 [1,6,10,3,8,0,5,4,0,2] [] [] t128952 = true := by
  dsimp only [t128952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165504_ok]
  decide +kernel
def t128951 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t128951_ok : checkTreeNode 11 72 11 [1,6,0,3,8,0,5,4,0,2] [10] [] t128951 = true := by
  decide +kernel
def t128950 : CertTree := (.conflictDup 1 3 7 9)
theorem t128950_ok : checkTreeNode 11 72 11 [1,6,8,3,0,0,5,4,10,2] [] [] t128950 = true := by
  decide +kernel
def t128949 : CertTree := (.conflictDup 0 3 5 7)
theorem t128949_ok : checkTreeNode 11 72 11 [1,6,8,3,0,10,5,4,0,2] [] [] t128949 = true := by
  decide +kernel
def t128948 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t128948_ok : checkTreeNode 11 72 11 [1,6,8,3,10,0,5,4,0,2] [] [] t128948 = true := by
  decide +kernel
def t128947 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t128947_ok : checkTreeNode 11 72 11 [1,6,8,3,0,0,5,4,0,2] [10] [] t128947 = true := by
  decide +kernel
def t89490 : CertTree := (.branch false t129032 [(1,t129033),(2,t129034),(5,t129035)])
theorem t89490_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,9,7,4,2] [] [] t89490 = true := by
  dsimp only [t89490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129032_ok,t129033_ok,t129034_ok,t129035_ok]
  decide +kernel
def t89489 : CertTree := (.branch false t129028 [(1,t129029),(2,t129030),(6,t129031)])
theorem t89489_ok : checkTreeNode 11 72 10 [1,0,0,3,5,9,0,7,4,2] [] [] t89489 = true := by
  dsimp only [t89489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129028_ok,t129029_ok,t129030_ok,t129031_ok]
  decide +kernel
def t89488 : CertTree := (.branch false t129024 [(1,t129025),(5,t129026),(6,t129027)])
theorem t89488_ok : checkTreeNode 11 72 10 [1,0,9,3,5,0,0,7,4,2] [] [] t89488 = true := by
  dsimp only [t89488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129024_ok,t129025_ok,t129026_ok,t129027_ok]
  decide +kernel
def t89487 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t89487_ok : checkTreeNode 11 72 10 [1,9,0,3,5,0,0,7,4,2] [] [] t89487 = true := by
  decide +kernel
def t89486 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t89486_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,0,7,4,2] [9] [] t89486 = true := by
  decide +kernel
def t89485 : CertTree := (.branch false t129020 [(1,t129021),(2,t129022),(5,t129023)])
theorem t89485_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,7,9,4,2] [] [] t89485 = true := by
  dsimp only [t89485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129020_ok,t129021_ok,t129022_ok,t129023_ok]
  decide +kernel
def t89484 : CertTree := (.branch false t129016 [(1,t129017),(2,t129018),(7,t129019)])
theorem t89484_ok : checkTreeNode 11 72 10 [1,0,0,3,5,9,7,0,4,2] [] [] t89484 = true := by
  dsimp only [t89484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129016_ok,t129017_ok,t129018_ok,t129019_ok]
  decide +kernel
def t89483 : CertTree := (.branch false t129012 [(1,t129013),(5,t129014),(7,t129015)])
theorem t89483_ok : checkTreeNode 11 72 10 [1,0,9,3,5,0,7,0,4,2] [] [] t89483 = true := by
  dsimp only [t89483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129012_ok,t129013_ok,t129014_ok,t129015_ok]
  decide +kernel
def t89482 : CertTree := (.advance 0 2 t129011)
theorem t89482_ok : checkTreeNode 11 72 10 [1,9,0,3,5,0,7,0,4,2] [] [] t89482 = true := by
  dsimp only [t89482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129011_ok]
  decide +kernel
def t89481 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t89481_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,7,0,4,2] [9] [] t89481 = true := by
  decide +kernel
def t89480 : CertTree := (.conflictDup 3 6 7 10)
theorem t89480_ok : checkTreeNode 11 72 10 [1,0,0,3,5,7,0,9,4,2] [] [] t89480 = true := by
  decide +kernel
def t89479 : CertTree := (.branch false t129007 [(1,t129008),(2,t129009),(7,t129010)])
theorem t89479_ok : checkTreeNode 11 72 10 [1,0,0,3,5,7,9,0,4,2] [] [] t89479 = true := by
  dsimp only [t89479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129007_ok,t129008_ok,t129009_ok,t129010_ok]
  decide +kernel
def t89478 : CertTree := (.conflictDup 2 4 4 6)
theorem t89478_ok : checkTreeNode 11 72 10 [1,0,9,3,5,7,0,0,4,2] [] [] t89478 = true := by
  decide +kernel
def t89477 : CertTree := (.advance 0 2 t129006)
theorem t89477_ok : checkTreeNode 11 72 10 [1,9,0,3,5,7,0,0,4,2] [] [] t89477 = true := by
  dsimp only [t89477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129006_ok]
  decide +kernel
def t89476 : CertTree := (.dual 16 [(1,p 0x55520e60e72873906962882),(3,p 0x54739c48a1082),(1,p 0x1ce70a1082)] [])
theorem t89476_ok : checkTreeNode 11 72 10 [1,0,0,3,5,7,0,0,4,2] [9] [] t89476 = true := by
  decide +kernel
def t89475 : CertTree := (.conflictDup 2 5 7 10)
theorem t89475_ok : checkTreeNode 11 72 10 [1,0,7,3,5,0,0,9,4,2] [] [] t89475 = true := by
  decide +kernel
def t89474 : CertTree := (.advance 2 4 t129005)
theorem t89474_ok : checkTreeNode 11 72 10 [1,0,7,3,5,0,9,0,4,2] [] [] t89474 = true := by
  dsimp only [t89474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129005_ok]
  decide +kernel
def t89473 : CertTree := (.advance 2 4 t129004)
theorem t89473_ok : checkTreeNode 11 72 10 [1,0,7,3,5,9,0,0,4,2] [] [] t89473 = true := by
  dsimp only [t89473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129004_ok]
  decide +kernel
def t89472 : CertTree := (.conflictDup 0 2 2 4)
theorem t89472_ok : checkTreeNode 11 72 10 [1,9,7,3,5,0,0,0,4,2] [] [] t89472 = true := by
  decide +kernel
def t89471 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t89471_ok : checkTreeNode 11 72 10 [1,0,7,3,5,0,0,0,4,2] [9] [] t89471 = true := by
  decide +kernel
def t89470 : CertTree := (.branch false t129000 [(1,t129001),(4,t129002),(5,t129003)])
theorem t89470_ok : checkTreeNode 11 72 10 [1,0,5,3,0,0,9,7,4,2] [] [] t89470 = true := by
  dsimp only [t89470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129000_ok,t129001_ok,t129002_ok,t129003_ok]
  decide +kernel
def t89469 : CertTree := (.branch false t128996 [(1,t128997),(4,t128998),(6,t128999)])
theorem t89469_ok : checkTreeNode 11 72 10 [1,0,5,3,0,9,0,7,4,2] [] [] t89469 = true := by
  dsimp only [t89469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128996_ok,t128997_ok,t128998_ok,t128999_ok]
  decide +kernel
def t89468 : CertTree := (.branch false t128992 [(1,t128993),(5,t128994),(6,t128995)])
theorem t89468_ok : checkTreeNode 11 72 10 [1,0,5,3,9,0,0,7,4,2] [] [] t89468 = true := by
  dsimp only [t89468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128992_ok,t128993_ok,t128994_ok,t128995_ok]
  decide +kernel
def t89467 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t89467_ok : checkTreeNode 11 72 10 [1,9,5,3,0,0,0,7,4,2] [] [] t89467 = true := by
  decide +kernel
def t89466 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t89466_ok : checkTreeNode 11 72 10 [1,0,5,3,0,0,0,7,4,2] [9] [] t89466 = true := by
  decide +kernel
def t89465 : CertTree := (.branch false t128988 [(1,t128989),(4,t128990),(5,t128991)])
theorem t89465_ok : checkTreeNode 11 72 10 [1,0,5,3,0,0,7,9,4,2] [] [] t89465 = true := by
  dsimp only [t89465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128988_ok,t128989_ok,t128990_ok,t128991_ok]
  decide +kernel
def t89464 : CertTree := (.branch false t128984 [(1,t128985),(4,t128986),(7,t128987)])
theorem t89464_ok : checkTreeNode 11 72 10 [1,0,5,3,0,9,7,0,4,2] [] [] t89464 = true := by
  dsimp only [t89464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128984_ok,t128985_ok,t128986_ok,t128987_ok]
  decide +kernel
def t89463 : CertTree := (.branch false t128980 [(1,t128981),(5,t128982),(7,t128983)])
theorem t89463_ok : checkTreeNode 11 72 10 [1,0,5,3,9,0,7,0,4,2] [] [] t89463 = true := by
  dsimp only [t89463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128980_ok,t128981_ok,t128982_ok,t128983_ok]
  decide +kernel
def t89462 : CertTree := (.advance 0 2 t128979)
theorem t89462_ok : checkTreeNode 11 72 10 [1,9,5,3,0,0,7,0,4,2] [] [] t89462 = true := by
  dsimp only [t89462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128979_ok]
  decide +kernel
def t89461 : CertTree := (.dual 10000 [(385,p 0x54a41c99e39481ca3162882),(1153,p 0x54941c89a314814a3122082),(385,p 0x318c)] [])
theorem t89461_ok : checkTreeNode 11 72 10 [1,0,5,3,0,0,7,0,4,2] [9] [] t89461 = true := by
  decide +kernel
def t89460 : CertTree := (.branch false t128975 [(1,t128976),(4,t128977),(6,t128978)])
theorem t89460_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,0,9,4,2] [] [] t89460 = true := by
  dsimp only [t89460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128975_ok,t128976_ok,t128977_ok,t128978_ok]
  decide +kernel
def t89459 : CertTree := (.branch false t128971 [(1,t128972),(4,t128973),(7,t128974)])
theorem t89459_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,9,0,4,2] [] [] t89459 = true := by
  dsimp only [t89459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128971_ok,t128972_ok,t128973_ok,t128974_ok]
  decide +kernel
def t89458 : CertTree := (.branch false t128967 [(1,t128968),(6,t128969),(7,t128970)])
theorem t89458_ok : checkTreeNode 11 72 10 [1,0,5,3,9,7,0,0,4,2] [] [] t89458 = true := by
  dsimp only [t89458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128967_ok,t128968_ok,t128969_ok,t128970_ok]
  decide +kernel
def t89457 : CertTree := (.advance 0 2 t128966)
theorem t89457_ok : checkTreeNode 11 72 10 [1,9,5,3,0,7,0,0,4,2] [] [] t89457 = true := by
  dsimp only [t89457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128966_ok]
  decide +kernel
def t89456 : CertTree := (.dual 10000 [(385,p 0x55524e61e39481ca3162882),(1153,p 0x55320e61a314814a3122082),(385,p 0x39ce)] [])
theorem t89456_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,0,0,4,2] [9] [] t89456 = true := by
  decide +kernel
def t89455 : CertTree := (.conflictDup 2 5 7 10)
theorem t89455_ok : checkTreeNode 11 72 10 [1,0,5,3,7,0,0,9,4,2] [] [] t89455 = true := by
  decide +kernel
def t89454 : CertTree := (.advance 3 5 t128965)
theorem t89454_ok : checkTreeNode 11 72 10 [1,0,5,3,7,0,9,0,4,2] [] [] t89454 = true := by
  dsimp only [t89454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128965_ok]
  decide +kernel
def t89453 : CertTree := (.advance 3 5 t128964)
theorem t89453_ok : checkTreeNode 11 72 10 [1,0,5,3,7,9,0,0,4,2] [] [] t89453 = true := by
  dsimp only [t89453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128964_ok]
  decide +kernel
def t89452 : CertTree := (.conflictDup 0 2 3 5)
theorem t89452_ok : checkTreeNode 11 72 10 [1,9,5,3,7,0,0,0,4,2] [] [] t89452 = true := by
  decide +kernel
def t89451 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t89451_ok : checkTreeNode 11 72 10 [1,0,5,3,7,0,0,0,4,2] [9] [] t89451 = true := by
  decide +kernel
def t89450 : CertTree := (.branch false t128960 [(2,t128961),(4,t128962),(8,t128963)])
theorem t89450_ok : checkTreeNode 11 72 10 [1,7,0,3,0,6,5,4,0,2] [] [] t89450 = true := by
  dsimp only [t89450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128960_ok,t128961_ok,t128962_ok,t128963_ok]
  decide +kernel
def t89449 : CertTree := (.advance 8 10 t128959)
theorem t89449_ok : checkTreeNode 11 72 10 [1,6,0,3,0,0,5,4,8,2] [] [] t89449 = true := by
  dsimp only [t89449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128959_ok]
  decide +kernel
def t89448 : CertTree := (.branch false t128955 [(2,t128956),(4,t128957),(8,t128958)])
theorem t89448_ok : checkTreeNode 11 72 10 [1,6,0,3,0,8,5,4,0,2] [] [] t89448 = true := by
  dsimp only [t89448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128955_ok,t128956_ok,t128957_ok,t128958_ok]
  decide +kernel
def t89447 : CertTree := (.branch false t128951 [(2,t128952),(5,t128953),(8,t128954)])
theorem t89447_ok : checkTreeNode 11 72 10 [1,6,0,3,8,0,5,4,0,2] [] [] t89447 = true := by
  dsimp only [t89447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128951_ok,t128952_ok,t128953_ok,t128954_ok]
  decide +kernel
def t89446 : CertTree := (.branch false t128947 [(4,t128948),(5,t128949),(8,t128950)])
theorem t89446_ok : checkTreeNode 11 72 10 [1,6,8,3,0,0,5,4,0,2] [] [] t89446 = true := by
  dsimp only [t89446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128947_ok,t128948_ok,t128949_ok,t128950_ok]
  decide +kernel
def t53792 : CertTree := (.branch false t89486 [(1,t89487),(2,t89488),(5,t89489),(6,t89490)])
theorem t53792_ok : checkTreeNode 11 72 9 [1,0,0,3,5,0,0,7,4,2] [] [] t53792 = true := by
  dsimp only [t53792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89486_ok,t89487_ok,t89488_ok,t89489_ok,t89490_ok]
  decide +kernel
def t53791 : CertTree := (.branch false t89481 [(1,t89482),(2,t89483),(5,t89484),(7,t89485)])
theorem t53791_ok : checkTreeNode 11 72 9 [1,0,0,3,5,0,7,0,4,2] [] [] t53791 = true := by
  dsimp only [t53791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89481_ok,t89482_ok,t89483_ok,t89484_ok,t89485_ok]
  decide +kernel
def t53790 : CertTree := (.branch false t89476 [(1,t89477),(2,t89478),(6,t89479),(7,t89480)])
theorem t53790_ok : checkTreeNode 11 72 9 [1,0,0,3,5,7,0,0,4,2] [] [] t53790 = true := by
  dsimp only [t53790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89476_ok,t89477_ok,t89478_ok,t89479_ok,t89480_ok]
  decide +kernel
def t53789 : CertTree := (.branch false t89471 [(1,t89472),(5,t89473),(6,t89474),(7,t89475)])
theorem t53789_ok : checkTreeNode 11 72 9 [1,0,7,3,5,0,0,0,4,2] [] [] t53789 = true := by
  dsimp only [t53789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89471_ok,t89472_ok,t89473_ok,t89474_ok,t89475_ok]
  decide +kernel
def t53788 : CertTree := (.branch false t89466 [(1,t89467),(4,t89468),(5,t89469),(6,t89470)])
theorem t53788_ok : checkTreeNode 11 72 9 [1,0,5,3,0,0,0,7,4,2] [] [] t53788 = true := by
  dsimp only [t53788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89466_ok,t89467_ok,t89468_ok,t89469_ok,t89470_ok]
  decide +kernel
def t53787 : CertTree := (.branch false t89461 [(1,t89462),(4,t89463),(5,t89464),(7,t89465)])
theorem t53787_ok : checkTreeNode 11 72 9 [1,0,5,3,0,0,7,0,4,2] [] [] t53787 = true := by
  dsimp only [t53787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89461_ok,t89462_ok,t89463_ok,t89464_ok,t89465_ok]
  decide +kernel
def t53786 : CertTree := (.branch false t89456 [(1,t89457),(4,t89458),(6,t89459),(7,t89460)])
theorem t53786_ok : checkTreeNode 11 72 9 [1,0,5,3,0,7,0,0,4,2] [] [] t53786 = true := by
  dsimp only [t53786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89456_ok,t89457_ok,t89458_ok,t89459_ok,t89460_ok]
  decide +kernel
def t53785 : CertTree := (.branch false t89451 [(1,t89452),(5,t89453),(6,t89454),(7,t89455)])
theorem t53785_ok : checkTreeNode 11 72 9 [1,0,5,3,7,0,0,0,4,2] [] [] t53785 = true := by
  dsimp only [t53785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89451_ok,t89452_ok,t89453_ok,t89454_ok,t89455_ok]
  decide +kernel
def t53784 : CertTree := (.dual 8 [(1,p 0x3462904922082),(1,p 0x34629048a1082)] [])
theorem t53784_ok : checkTreeNode 11 72 9 [1,0,0,3,0,6,8,4,5,2] [] [] t53784 = true := by
  decide +kernel
def t53783 : CertTree := (.conflictDup 3 5 7 10)
theorem t53783_ok : checkTreeNode 11 72 9 [1,0,0,3,8,6,0,4,5,2] [] [] t53783 = true := by
  decide +kernel
def t53782 : CertTree := (.conflictDup 2 4 7 10)
theorem t53782_ok : checkTreeNode 11 72 9 [1,0,8,3,0,6,0,4,5,2] [] [] t53782 = true := by
  decide +kernel
def t53781 : CertTree := (.conflictDup 0 2 7 9)
theorem t53781_ok : checkTreeNode 11 72 9 [1,8,0,3,0,6,0,4,5,2] [] [] t53781 = true := by
  decide +kernel
def t53780 : CertTree := (.dual 8 [(1,p 0x2a49cc3462904922082),(1,p 0x39ce34629048a1082)] [])
theorem t53780_ok : checkTreeNode 11 72 9 [1,0,0,3,0,6,0,4,5,2] [8] [] t53780 = true := by
  decide +kernel
def t53779 : CertTree := (.conflictDup 2 4 8 10)
theorem t53779_ok : checkTreeNode 11 72 9 [1,0,7,3,0,6,5,4,8,2] [] [] t53779 = true := by
  decide +kernel
def t53778 : CertTree := (.conflictDup 3 5 5 7)
theorem t53778_ok : checkTreeNode 11 72 9 [1,0,7,3,8,6,5,4,0,2] [] [] t53778 = true := by
  decide +kernel
def t53777 : CertTree := (.conflictDup 0 2 6 8)
theorem t53777_ok : checkTreeNode 11 72 9 [1,8,7,3,0,6,5,4,0,2] [] [] t53777 = true := by
  decide +kernel
def t53776 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53776_ok : checkTreeNode 11 72 9 [1,0,7,3,0,6,5,4,0,2] [8] [] t53776 = true := by
  decide +kernel
def t53775 : CertTree := (.advance 6 8 t89450)
theorem t53775_ok : checkTreeNode 11 72 9 [1,7,0,3,0,6,5,4,0,2] [] [] t53775 = true := by
  dsimp only [t53775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89450_ok]
  decide +kernel
def t53774 : CertTree := (.advance 6 8 t89449)
theorem t53774_ok : checkTreeNode 11 72 9 [1,6,0,3,0,0,5,4,8,2] [] [] t53774 = true := by
  dsimp only [t53774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89449_ok]
  decide +kernel
def t53773 : CertTree := (.advance 6 8 t89448)
theorem t53773_ok : checkTreeNode 11 72 9 [1,6,0,3,0,8,5,4,0,2] [] [] t53773 = true := by
  dsimp only [t53773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89448_ok]
  decide +kernel
def t53772 : CertTree := (.advance 6 8 t89447)
theorem t53772_ok : checkTreeNode 11 72 9 [1,6,0,3,8,0,5,4,0,2] [] [] t53772 = true := by
  dsimp only [t53772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89447_ok]
  decide +kernel
def t53771 : CertTree := (.advance 6 8 t89446)
theorem t53771_ok : checkTreeNode 11 72 9 [1,6,8,3,0,0,5,4,0,2] [] [] t53771 = true := by
  dsimp only [t53771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89446_ok]
  decide +kernel
def t53770 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t53770_ok : checkTreeNode 11 72 9 [1,6,0,3,0,0,5,4,0,2] [8] [] t53770 = true := by
  decide +kernel
def t27636 : CertTree := (.advance 3 5 t53792)
theorem t27636_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,0,7,4,2] [] [] t27636 = true := by
  dsimp only [t27636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53792_ok]
  decide +kernel
def t27635 : CertTree := (.advance 3 5 t53791)
theorem t27635_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,7,0,4,2] [] [] t27635 = true := by
  dsimp only [t27635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53791_ok]
  decide +kernel
def t27634 : CertTree := (.advance 3 5 t53790)
theorem t27634_ok : checkTreeNode 11 72 8 [1,0,0,3,5,7,0,0,4,2] [] [] t27634 = true := by
  dsimp only [t27634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53790_ok]
  decide +kernel
def t27633 : CertTree := (.advance 3 5 t53789)
theorem t27633_ok : checkTreeNode 11 72 8 [1,0,7,3,5,0,0,0,4,2] [] [] t27633 = true := by
  dsimp only [t27633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53789_ok]
  decide +kernel
def t27632 : CertTree := (.conflictDup 0 2 3 5)
theorem t27632_ok : checkTreeNode 11 72 8 [1,7,0,3,5,0,0,0,4,2] [] [] t27632 = true := by
  decide +kernel
def t27631 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t27631_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,0,0,4,2] [7] [] t27631 = true := by
  decide +kernel
def t27630 : CertTree := (.advance 2 4 t53788)
theorem t27630_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,0,7,4,2] [] [] t27630 = true := by
  dsimp only [t27630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53788_ok]
  decide +kernel
def t27629 : CertTree := (.advance 2 4 t53787)
theorem t27629_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,7,0,4,2] [] [] t27629 = true := by
  dsimp only [t27629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53787_ok]
  decide +kernel
def t27628 : CertTree := (.advance 2 4 t53786)
theorem t27628_ok : checkTreeNode 11 72 8 [1,0,5,3,0,7,0,0,4,2] [] [] t27628 = true := by
  dsimp only [t27628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53786_ok]
  decide +kernel
def t27627 : CertTree := (.advance 2 4 t53785)
theorem t27627_ok : checkTreeNode 11 72 8 [1,0,5,3,7,0,0,0,4,2] [] [] t27627 = true := by
  dsimp only [t27627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53785_ok]
  decide +kernel
def t27626 : CertTree := (.conflictDup 0 2 2 4)
theorem t27626_ok : checkTreeNode 11 72 8 [1,7,5,3,0,0,0,0,4,2] [] [] t27626 = true := by
  decide +kernel
def t27625 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t27625_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,0,0,4,2] [7] [] t27625 = true := by
  decide +kernel
def t27624 : CertTree := (.branch false t53780 [(1,t53781),(2,t53782),(4,t53783),(6,t53784)])
theorem t27624_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,0,4,5,2] [] [] t27624 = true := by
  dsimp only [t27624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53780_ok,t53781_ok,t53782_ok,t53783_ok,t53784_ok]
  decide +kernel
def t27623 : CertTree := (.conflictDup 6 8 8 10)
theorem t27623_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,5,4,7,2] [] [] t27623 = true := by
  decide +kernel
def t27622 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t27622_ok : checkTreeNode 11 72 8 [1,0,0,3,7,6,5,4,0,2] [] [] t27622 = true := by
  decide +kernel
def t27621 : CertTree := (.branch false t53776 [(1,t53777),(4,t53778),(8,t53779)])
theorem t27621_ok : checkTreeNode 11 72 8 [1,0,7,3,0,6,5,4,0,2] [] [] t27621 = true := by
  dsimp only [t27621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53776_ok,t53777_ok,t53778_ok,t53779_ok]
  decide +kernel
def t27620 : CertTree := (.advance 0 2 t53775)
theorem t27620_ok : checkTreeNode 11 72 8 [1,7,0,3,0,6,5,4,0,2] [] [] t27620 = true := by
  dsimp only [t27620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53775_ok]
  decide +kernel
def t27619 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t27619_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,5,4,0,2] [7] [] t27619 = true := by
  decide +kernel
def t27618 : CertTree := (.branch false t53770 [(2,t53771),(4,t53772),(5,t53773),(8,t53774)])
theorem t27618_ok : checkTreeNode 11 72 8 [1,6,0,3,0,0,5,4,0,2] [] [] t27618 = true := by
  dsimp only [t27618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53770_ok,t53771_ok,t53772_ok,t53773_ok,t53774_ok]
  decide +kernel
def t11418 : CertTree := (.branch false t27631 [(1,t27632),(2,t27633),(5,t27634),(6,t27635),(7,t27636)])
theorem t11418_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,0,0,4,2] [] [] t11418 = true := by
  dsimp only [t11418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27631_ok,t27632_ok,t27633_ok,t27634_ok,t27635_ok,t27636_ok]
  decide +kernel
def t11417 : CertTree := (.branch false t27625 [(1,t27626),(4,t27627),(5,t27628),(6,t27629),(7,t27630)])
theorem t11417_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,0,0,4,2] [] [] t11417 = true := by
  dsimp only [t11417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27625_ok,t27626_ok,t27627_ok,t27628_ok,t27629_ok,t27630_ok]
  decide +kernel
def t11416 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t11416_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,6,4,5,2] [] [] t11416 = true := by
  decide +kernel
def t11415 : CertTree := (.advance 8 10 t27624)
theorem t11415_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,0,4,5,2] [] [] t11415 = true := by
  dsimp only [t11415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27624_ok]
  decide +kernel
def t11414 : CertTree := (.conflictDup 3 5 7 9)
theorem t11414_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,0,4,5,2] [] [] t11414 = true := by
  decide +kernel
def t11413 : CertTree := (.conflictDup 2 4 7 9)
theorem t11413_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,0,4,5,2] [] [] t11413 = true := by
  decide +kernel
def t11412 : CertTree := (.conflictDup 0 2 8 10)
theorem t11412_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,0,4,5,2] [] [] t11412 = true := by
  decide +kernel
def t11411 : CertTree := (.dual 10000 [(57,p 0x5554472906962882),(1150,p 0x5513c62905922082),(230,p 0x3cf34629048e1882),(230,p 0x3cd34629048a1082),(632,p 0x3cd14a50a1082)] [])
theorem t11411_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,0,4,5,2] [6] [] t11411 = true := by
  decide +kernel
def t11410 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t11410_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,5,4,6,2] [] [] t11410 = true := by
  decide +kernel
def t11409 : CertTree := (.branch false t27619 [(1,t27620),(2,t27621),(4,t27622),(8,t27623)])
theorem t11409_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,5,4,0,2] [] [] t11409 = true := by
  dsimp only [t11409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27619_ok,t27620_ok,t27621_ok,t27622_ok,t27623_ok]
  decide +kernel
def t11408 : CertTree := (.conflictDup 3 5 6 8)
theorem t11408_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,5,4,0,2] [] [] t11408 = true := by
  decide +kernel
def t11407 : CertTree := (.conflictDup 2 4 6 8)
theorem t11407_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,5,4,0,2] [] [] t11407 = true := by
  decide +kernel
def t11406 : CertTree := (.advance 0 2 t27618)
theorem t11406_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,5,4,0,2] [] [] t11406 = true := by
  dsimp only [t11406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27618_ok]
  decide +kernel
def t11405 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11405_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,5,4,0,2] [6] [] t11405 = true := by
  decide +kernel
def t3620 : CertTree := (.advance 8 10 t11418)
theorem t3620_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,0,0,4,2] [] [] t3620 = true := by
  dsimp only [t3620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11418_ok]
  decide +kernel
def t3619 : CertTree := (.advance 8 10 t11417)
theorem t3619_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,0,0,4,2] [] [] t3619 = true := by
  dsimp only [t3619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11417_ok]
  decide +kernel
def t3618 : CertTree := (.conflictDup 0 2 8 10)
theorem t3618_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,0,0,4,2] [] [] t3618 = true := by
  decide +kernel
def t3617 : CertTree := (.dual 250 [(1,p 0x155554472906962882),(30,p 0x155513c62905922082),(2,p 0x153cf3462905922082),(8,p 0x153cd34629048a1082),(17,p 0x3cd14a50a1082)] [])
theorem t3617_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,0,4,2] [5] [] t3617 = true := by
  decide +kernel
def t3616 : CertTree := (.branch false t11411 [(1,t11412),(2,t11413),(4,t11414),(5,t11415),(6,t11416)])
theorem t3616_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,4,5,2] [] [] t3616 = true := by
  dsimp only [t3616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11411_ok,t11412_ok,t11413_ok,t11414_ok,t11415_ok,t11416_ok]
  decide +kernel
def t3615 : CertTree := (.branch false t11405 [(1,t11406),(2,t11407),(4,t11408),(5,t11409),(8,t11410)])
theorem t3615_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,5,4,0,2] [] [] t3615 = true := by
  dsimp only [t3615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11405_ok,t11406_ok,t11407_ok,t11408_ok,t11409_ok,t11410_ok]
  decide +kernel
end Pure11L72
