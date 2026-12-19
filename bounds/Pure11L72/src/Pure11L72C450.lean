import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230400 : CertTree := (.conflictDup 2 5 5 9)
theorem t230400_ok : checkTreeNode 11 72 19 [1,8,18,5,6,14,2,10,3,4] [] [] t230400 = true := by
  decide +kernel
def t230399 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230399_ok : checkTreeNode 11 72 19 [1,8,0,5,6,14,2,10,3,4] [18] [] t230399 = true := by
  decide +kernel
def t229934 : CertTree := (.branch false t230399 [(2,t230400)])
theorem t229934_ok : checkTreeNode 11 72 18 [1,8,0,5,6,14,2,10,3,4] [] [] t229934 = true := by
  dsimp only [t229934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230399_ok,t230400_ok]
  decide +kernel
def t228787 : CertTree := (.conflictDup 1 4 5 8)
theorem t228787_ok : checkTreeNode 11 72 17 [1,8,14,6,5,16,2,10,3,4] [] [] t228787 = true := by
  decide +kernel
def t228786 : CertTree := (.dual 10000 [(833,p 0x4483143988),(834,p 0x1e398a)] [])
theorem t228786_ok : checkTreeNode 11 72 17 [1,8,14,6,5,0,2,10,3,4] [16] [] t228786 = true := by
  decide +kernel
def t228785 : CertTree := (.advance 7 10 t229934)
theorem t228785_ok : checkTreeNode 11 72 17 [1,8,0,5,6,14,2,10,3,4] [] [] t228785 = true := by
  dsimp only [t228785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229934_ok]
  decide +kernel
def t228784 : CertTree := (.conflictDup 4 6 7 10)
theorem t228784_ok : checkTreeNode 11 72 17 [1,8,6,5,13,10,2,16,3,4] [] [] t228784 = true := by
  decide +kernel
def t228783 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228783_ok : checkTreeNode 11 72 17 [1,8,6,5,13,10,2,0,3,4] [16] [] t228783 = true := by
  decide +kernel
def t228782 : CertTree := (.conflictDup 1 4 7 9)
theorem t228782_ok : checkTreeNode 11 72 17 [1,8,5,6,15,10,2,16,3,4] [] [] t228782 = true := by
  decide +kernel
def t228781 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228781_ok : checkTreeNode 11 72 17 [1,8,5,6,15,10,2,0,3,4] [16] [] t228781 = true := by
  decide +kernel
def t226368 : CertTree := (.conflictDup 0 4 7 9)
theorem t226368_ok : checkTreeNode 11 72 16 [1,5,4,13,7,12,2,15,8,3] [] [] t226368 = true := by
  decide +kernel
def t226367 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t226367_ok : checkTreeNode 11 72 16 [1,5,4,13,7,12,2,0,8,3] [15] [] t226367 = true := by
  decide +kernel
def t226358 : CertTree := (.conflictDup 0 3 7 10)
theorem t226358_ok : checkTreeNode 11 72 16 [1,9,12,14,5,6,2,15,3,4] [] [] t226358 = true := by
  decide +kernel
def t226357 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226357_ok : checkTreeNode 11 72 16 [1,9,12,14,5,6,2,0,3,4] [15] [] t226357 = true := by
  decide +kernel
def t226356 : CertTree := (.branch false t228786 [(5,t228787)])
theorem t226356_ok : checkTreeNode 11 72 16 [1,8,14,6,5,0,2,10,3,4] [] [] t226356 = true := by
  dsimp only [t226356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228786_ok,t228787_ok]
  decide +kernel
def t226355 : CertTree := (.advance 5 7 t228785)
theorem t226355_ok : checkTreeNode 11 72 16 [1,8,0,5,6,14,2,10,3,4] [] [] t226355 = true := by
  dsimp only [t226355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228785_ok]
  decide +kernel
def t226354 : CertTree := (.branch false t228783 [(7,t228784)])
theorem t226354_ok : checkTreeNode 11 72 16 [1,8,6,5,13,10,2,0,3,4] [] [] t226354 = true := by
  dsimp only [t226354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228783_ok,t228784_ok]
  decide +kernel
def t226353 : CertTree := (.conflictDup 0 4 6 9)
theorem t226353_ok : checkTreeNode 11 72 16 [1,8,5,6,0,10,2,15,3,4] [] [] t226353 = true := by
  decide +kernel
def t226352 : CertTree := (.branch false t228781 [(7,t228782)])
theorem t226352_ok : checkTreeNode 11 72 16 [1,8,5,6,15,10,2,0,3,4] [] [] t226352 = true := by
  dsimp only [t226352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228781_ok,t228782_ok]
  decide +kernel
def t226351 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t226351_ok : checkTreeNode 11 72 16 [1,8,5,6,0,10,2,0,3,4] [15] [] t226351 = true := by
  decide +kernel
def t221516 : CertTree := (.branch false t226367 [(7,t226368)])
theorem t221516_ok : checkTreeNode 11 72 15 [1,5,4,13,7,12,2,0,8,3] [] [] t221516 = true := by
  dsimp only [t221516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226367_ok,t226368_ok]
  decide +kernel
def t221501 : CertTree := (.conflictDup 3 5 7 9)
theorem t221501_ok : checkTreeNode 11 72 15 [1,9,0,12,5,6,2,14,3,4] [] [] t221501 = true := by
  decide +kernel
def t221500 : CertTree := (.conflictDup 1 3 3 6)
theorem t221500_ok : checkTreeNode 11 72 15 [1,9,14,12,5,6,2,0,3,4] [] [] t221500 = true := by
  decide +kernel
def t221499 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t221499_ok : checkTreeNode 11 72 15 [1,9,0,12,5,6,2,0,3,4] [14] [] t221499 = true := by
  decide +kernel
def t221498 : CertTree := (.conflictDup 1 3 7 10)
theorem t221498_ok : checkTreeNode 11 72 15 [1,9,12,0,5,6,2,14,3,4] [] [] t221498 = true := by
  decide +kernel
def t221497 : CertTree := (.branch false t226357 [(7,t226358)])
theorem t221497_ok : checkTreeNode 11 72 15 [1,9,12,14,5,6,2,0,3,4] [] [] t221497 = true := by
  dsimp only [t221497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226357_ok,t226358_ok]
  decide +kernel
def t221496 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221496_ok : checkTreeNode 11 72 15 [1,9,12,0,5,6,2,0,3,4] [14] [] t221496 = true := by
  decide +kernel
def t221495 : CertTree := (.conflictDup 4 6 6 10)
theorem t221495_ok : checkTreeNode 11 72 15 [1,8,0,6,5,14,2,10,3,4] [] [] t221495 = true := by
  decide +kernel
def t221494 : CertTree := (.advance 6 9 t226356)
theorem t221494_ok : checkTreeNode 11 72 15 [1,8,14,6,5,0,2,10,3,4] [] [] t221494 = true := by
  dsimp only [t221494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226356_ok]
  decide +kernel
def t221493 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t221493_ok : checkTreeNode 11 72 15 [1,8,0,6,5,0,2,10,3,4] [14] [] t221493 = true := by
  decide +kernel
def t221492 : CertTree := (.advance 6 9 t226355)
theorem t221492_ok : checkTreeNode 11 72 15 [1,8,0,5,6,14,2,10,3,4] [] [] t221492 = true := by
  dsimp only [t221492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226355_ok]
  decide +kernel
def t221491 : CertTree := (.conflictDup 2 4 6 10)
theorem t221491_ok : checkTreeNode 11 72 15 [1,8,14,5,6,0,2,10,3,4] [] [] t221491 = true := by
  decide +kernel
def t221490 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t221490_ok : checkTreeNode 11 72 15 [1,8,0,5,6,0,2,10,3,4] [14] [] t221490 = true := by
  decide +kernel
def t221489 : CertTree := (.advance 0 3 t226354)
theorem t221489_ok : checkTreeNode 11 72 15 [1,8,6,5,13,10,2,0,3,4] [] [] t221489 = true := by
  dsimp only [t221489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226354_ok]
  decide +kernel
def t221488 : CertTree := (.branch false t226351 [(4,t226352),(7,t226353)])
theorem t221488_ok : checkTreeNode 11 72 15 [1,8,5,6,0,10,2,0,3,4] [] [] t221488 = true := by
  dsimp only [t221488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226351_ok,t226352_ok,t226353_ok]
  decide +kernel
def t210368 : CertTree := (.conflictDup 4 6 7 9)
theorem t210368_ok : checkTreeNode 11 72 14 [1,5,4,0,7,13,2,12,8,3] [] [] t210368 = true := by
  decide +kernel
def t210367 : CertTree := (.conflictDup 0 4 7 10)
theorem t210367_ok : checkTreeNode 11 72 14 [1,5,4,13,7,0,2,12,8,3] [] [] t210367 = true := by
  decide +kernel
def t210366 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t210366_ok : checkTreeNode 11 72 14 [1,5,4,0,7,0,2,12,8,3] [13] [] t210366 = true := by
  decide +kernel
def t210365 : CertTree := (.conflictDup 4 7 7 9)
theorem t210365_ok : checkTreeNode 11 72 14 [1,5,4,0,7,12,2,13,8,3] [] [] t210365 = true := by
  decide +kernel
def t210364 : CertTree := (.advance 5 7 t221516)
theorem t210364_ok : checkTreeNode 11 72 14 [1,5,4,13,7,12,2,0,8,3] [] [] t210364 = true := by
  dsimp only [t210364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221516_ok]
  decide +kernel
def t210363 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t210363_ok : checkTreeNode 11 72 14 [1,5,4,0,7,12,2,0,8,3] [13] [] t210363 = true := by
  decide +kernel
def t210362 : CertTree := (.conflictDup 1 4 7 9)
theorem t210362_ok : checkTreeNode 11 72 14 [1,5,4,12,7,0,2,13,8,3] [] [] t210362 = true := by
  decide +kernel
def t210361 : CertTree := (.conflictDup 0 4 4 7)
theorem t210361_ok : checkTreeNode 11 72 14 [1,5,4,12,7,13,2,0,8,3] [] [] t210361 = true := by
  decide +kernel
def t210360 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t210360_ok : checkTreeNode 11 72 14 [1,5,4,12,7,0,2,0,8,3] [13] [] t210360 = true := by
  decide +kernel
def t210298 : CertTree := (.branch false t221499 [(2,t221500),(7,t221501)])
theorem t210298_ok : checkTreeNode 11 72 14 [1,9,0,12,5,6,2,0,3,4] [] [] t210298 = true := by
  dsimp only [t210298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221499_ok,t221500_ok,t221501_ok]
  decide +kernel
def t210297 : CertTree := (.branch false t221496 [(3,t221497),(7,t221498)])
theorem t210297_ok : checkTreeNode 11 72 14 [1,9,12,0,5,6,2,0,3,4] [] [] t210297 = true := by
  dsimp only [t210297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221496_ok,t221497_ok,t221498_ok]
  decide +kernel
def t210296 : CertTree := (.branch false t221493 [(2,t221494),(5,t221495)])
theorem t210296_ok : checkTreeNode 11 72 14 [1,8,0,6,5,0,2,10,3,4] [] [] t210296 = true := by
  dsimp only [t210296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221493_ok,t221494_ok,t221495_ok]
  decide +kernel
def t210295 : CertTree := (.conflictDup 4 6 6 8)
theorem t210295_ok : checkTreeNode 11 72 14 [1,8,0,6,5,10,2,13,3,4] [] [] t210295 = true := by
  decide +kernel
def t210294 : CertTree := (.conflictDup 1 3 3 6)
theorem t210294_ok : checkTreeNode 11 72 14 [1,8,13,6,5,10,2,0,3,4] [] [] t210294 = true := by
  decide +kernel
def t210293 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t210293_ok : checkTreeNode 11 72 14 [1,8,0,6,5,10,2,0,3,4] [13] [] t210293 = true := by
  decide +kernel
def t210292 : CertTree := (.branch false t221490 [(2,t221491),(5,t221492)])
theorem t210292_ok : checkTreeNode 11 72 14 [1,8,0,5,6,0,2,10,3,4] [] [] t210292 = true := by
  dsimp only [t210292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221490_ok,t221491_ok,t221492_ok]
  decide +kernel
def t210291 : CertTree := (.conflictDup 4 6 7 9)
theorem t210291_ok : checkTreeNode 11 72 14 [1,8,0,5,6,10,2,13,3,4] [] [] t210291 = true := by
  decide +kernel
def t210290 : CertTree := (.conflictDup 2 4 4 7)
theorem t210290_ok : checkTreeNode 11 72 14 [1,8,13,5,6,10,2,0,3,4] [] [] t210290 = true := by
  decide +kernel
def t210289 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t210289_ok : checkTreeNode 11 72 14 [1,8,0,5,6,10,2,0,3,4] [13] [] t210289 = true := by
  decide +kernel
def t210288 : CertTree := (.conflictDup 0 4 7 10)
theorem t210288_ok : checkTreeNode 11 72 14 [1,8,6,5,0,10,2,13,3,4] [] [] t210288 = true := by
  decide +kernel
def t210287 : CertTree := (.advance 1 3 t221489)
theorem t210287_ok : checkTreeNode 11 72 14 [1,8,6,5,13,10,2,0,3,4] [] [] t210287 = true := by
  dsimp only [t210287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221489_ok]
  decide +kernel
def t210286 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t210286_ok : checkTreeNode 11 72 14 [1,8,6,5,0,10,2,0,3,4] [13] [] t210286 = true := by
  decide +kernel
def t210285 : CertTree := (.conflictDup 4 7 7 10)
theorem t210285_ok : checkTreeNode 11 72 14 [1,10,5,9,12,6,2,13,3,4] [] [] t210285 = true := by
  decide +kernel
def t210284 : CertTree := (.dual 9997 [(833,p 0x54a41c520c),(2500,p 0x4210)] [])
theorem t210284_ok : checkTreeNode 11 72 14 [1,10,5,9,12,6,2,0,3,4] [13] [] t210284 = true := by
  decide +kernel
def t210283 : CertTree := (.conflictDup 4 7 7 10)
theorem t210283_ok : checkTreeNode 11 72 14 [1,9,5,11,12,6,2,13,3,4] [] [] t210283 = true := by
  decide +kernel
def t210282 : CertTree := (.dual 10 [(1,p 0x54a41c520c),(1,p 0x4210)] [])
theorem t210282_ok : checkTreeNode 11 72 14 [1,9,5,11,12,6,2,0,3,4] [13] [] t210282 = true := by
  decide +kernel
def t210281 : CertTree := (.advance 0 3 t221488)
theorem t210281_ok : checkTreeNode 11 72 14 [1,8,5,6,0,10,2,0,3,4] [] [] t210281 = true := by
  dsimp only [t210281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221488_ok]
  decide +kernel
def t188684 : CertTree := (.branch false t210366 [(3,t210367),(5,t210368)])
theorem t188684_ok : checkTreeNode 11 72 13 [1,5,4,0,7,0,2,12,8,3] [] [] t188684 = true := by
  dsimp only [t188684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210366_ok,t210367_ok,t210368_ok]
  decide +kernel
def t188683 : CertTree := (.branch false t210363 [(3,t210364),(7,t210365)])
theorem t188683_ok : checkTreeNode 11 72 13 [1,5,4,0,7,12,2,0,8,3] [] [] t188683 = true := by
  dsimp only [t188683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210363_ok,t210364_ok,t210365_ok]
  decide +kernel
def t188682 : CertTree := (.branch false t210360 [(5,t210361),(7,t210362)])
theorem t188682_ok : checkTreeNode 11 72 13 [1,5,4,12,7,0,2,0,8,3] [] [] t188682 = true := by
  dsimp only [t188682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210360_ok,t210361_ok,t210362_ok]
  decide +kernel
def t188681 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t188681_ok : checkTreeNode 11 72 13 [1,5,4,0,7,0,2,0,8,3] [12] [] t188681 = true := by
  decide +kernel
def t188544 : CertTree := (.conflictDup 2 4 7 10)
theorem t188544_ok : checkTreeNode 11 72 13 [1,0,9,10,5,6,2,12,3,4] [] [] t188544 = true := by
  decide +kernel
def t188543 : CertTree := (.conflictDup 0 2 4 7)
theorem t188543_ok : checkTreeNode 11 72 13 [1,12,9,10,5,6,2,0,3,4] [] [] t188543 = true := by
  decide +kernel
def t188542 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188542_ok : checkTreeNode 11 72 13 [1,0,9,10,5,6,2,0,3,4] [12] [] t188542 = true := by
  decide +kernel
def t188541 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t188541_ok : checkTreeNode 11 72 13 [1,9,0,0,5,6,2,12,3,4] [] [] t188541 = true := by
  decide +kernel
def t188540 : CertTree := (.advance 4 7 t210298)
theorem t188540_ok : checkTreeNode 11 72 13 [1,9,0,12,5,6,2,0,3,4] [] [] t188540 = true := by
  dsimp only [t188540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210298_ok]
  decide +kernel
def t188539 : CertTree := (.advance 4 7 t210297)
theorem t188539_ok : checkTreeNode 11 72 13 [1,9,12,0,5,6,2,0,3,4] [] [] t188539 = true := by
  dsimp only [t188539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210297_ok]
  decide +kernel
def t188538 : CertTree := (.dual 11 [(1,p 0x2a520e290610828f34518828c2)] [])
theorem t188538_ok : checkTreeNode 11 72 13 [1,9,0,0,5,6,2,0,3,4] [12] [] t188538 = true := by
  decide +kernel
def t188537 : CertTree := (.conflictDup 2 5 7 10)
theorem t188537_ok : checkTreeNode 11 72 13 [1,9,8,6,5,0,2,12,3,4] [] [] t188537 = true := by
  decide +kernel
def t188536 : CertTree := (.conflictDup 2 4 5 7)
theorem t188536_ok : checkTreeNode 11 72 13 [1,9,8,6,5,12,2,0,3,4] [] [] t188536 = true := by
  decide +kernel
def t188535 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t188535_ok : checkTreeNode 11 72 13 [1,9,8,6,5,0,2,0,3,4] [12] [] t188535 = true := by
  decide +kernel
def t188534 : CertTree := (.advance 7 9 t210296)
theorem t188534_ok : checkTreeNode 11 72 13 [1,8,0,6,5,0,2,10,3,4] [] [] t188534 = true := by
  dsimp only [t188534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210296_ok]
  decide +kernel
def t188533 : CertTree := (.branch false t210293 [(2,t210294),(7,t210295)])
theorem t188533_ok : checkTreeNode 11 72 13 [1,8,0,6,5,10,2,0,3,4] [] [] t188533 = true := by
  dsimp only [t188533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210293_ok,t210294_ok,t210295_ok]
  decide +kernel
def t188532 : CertTree := (.conflictDup 0 3 7 10)
theorem t188532_ok : checkTreeNode 11 72 13 [1,8,10,6,5,0,2,12,3,4] [] [] t188532 = true := by
  decide +kernel
def t188531 : CertTree := (.conflictDup 0 3 4 7)
theorem t188531_ok : checkTreeNode 11 72 13 [1,8,10,6,5,12,2,0,3,4] [] [] t188531 = true := by
  decide +kernel
def t188530 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t188530_ok : checkTreeNode 11 72 13 [1,8,10,6,5,0,2,0,3,4] [12] [] t188530 = true := by
  decide +kernel
def t188529 : CertTree := (.conflictDup 4 6 7 9)
theorem t188529_ok : checkTreeNode 11 72 13 [1,10,0,5,9,6,2,12,3,4] [] [] t188529 = true := by
  decide +kernel
def t188528 : CertTree := (.conflictDup 2 4 4 7)
theorem t188528_ok : checkTreeNode 11 72 13 [1,10,12,5,9,6,2,0,3,4] [] [] t188528 = true := by
  decide +kernel
def t188527 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188527_ok : checkTreeNode 11 72 13 [1,10,0,5,9,6,2,0,3,4] [12] [] t188527 = true := by
  decide +kernel
def t188526 : CertTree := (.conflictDup 1 3 7 10)
theorem t188526_ok : checkTreeNode 11 72 13 [1,10,9,5,0,6,2,12,3,4] [] [] t188526 = true := by
  decide +kernel
def t188525 : CertTree := (.conflictDup 0 3 4 7)
theorem t188525_ok : checkTreeNode 11 72 13 [1,10,9,5,12,6,2,0,3,4] [] [] t188525 = true := by
  decide +kernel
def t188524 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188524_ok : checkTreeNode 11 72 13 [1,10,9,5,0,6,2,0,3,4] [12] [] t188524 = true := by
  decide +kernel
def t188523 : CertTree := (.conflictDup 4 7 7 10)
theorem t188523_ok : checkTreeNode 11 72 13 [1,9,0,5,11,6,2,12,3,4] [] [] t188523 = true := by
  decide +kernel
def t188522 : CertTree := (.conflictDup 2 4 4 6)
theorem t188522_ok : checkTreeNode 11 72 13 [1,9,12,5,11,6,2,0,3,4] [] [] t188522 = true := by
  decide +kernel
def t188521 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188521_ok : checkTreeNode 11 72 13 [1,9,0,5,11,6,2,0,3,4] [12] [] t188521 = true := by
  decide +kernel
def t188520 : CertTree := (.conflictDup 0 3 6 10)
theorem t188520_ok : checkTreeNode 11 72 13 [1,9,11,5,0,6,2,12,3,4] [] [] t188520 = true := by
  decide +kernel
def t188519 : CertTree := (.conflictDup 1 3 4 7)
theorem t188519_ok : checkTreeNode 11 72 13 [1,9,11,5,12,6,2,0,3,4] [] [] t188519 = true := by
  decide +kernel
def t188518 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188518_ok : checkTreeNode 11 72 13 [1,9,11,5,0,6,2,0,3,4] [12] [] t188518 = true := by
  decide +kernel
def t188517 : CertTree := (.conflictDup 2 5 7 10)
theorem t188517_ok : checkTreeNode 11 72 13 [1,9,8,5,6,0,2,12,3,4] [] [] t188517 = true := by
  decide +kernel
def t188516 : CertTree := (.conflictDup 0 3 4 6)
theorem t188516_ok : checkTreeNode 11 72 13 [1,9,8,5,6,12,2,0,3,4] [] [] t188516 = true := by
  decide +kernel
def t188515 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188515_ok : checkTreeNode 11 72 13 [1,9,8,5,6,0,2,0,3,4] [12] [] t188515 = true := by
  decide +kernel
def t188514 : CertTree := (.advance 7 9 t210292)
theorem t188514_ok : checkTreeNode 11 72 13 [1,8,0,5,6,0,2,10,3,4] [] [] t188514 = true := by
  dsimp only [t188514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210292_ok]
  decide +kernel
def t188513 : CertTree := (.branch false t210289 [(2,t210290),(7,t210291)])
theorem t188513_ok : checkTreeNode 11 72 13 [1,8,0,5,6,10,2,0,3,4] [] [] t188513 = true := by
  dsimp only [t188513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210289_ok,t210290_ok,t210291_ok]
  decide +kernel
def t188512 : CertTree := (.conflictDup 0 3 7 10)
theorem t188512_ok : checkTreeNode 11 72 13 [1,8,10,5,6,0,2,12,3,4] [] [] t188512 = true := by
  decide +kernel
def t188511 : CertTree := (.conflictDup 1 3 4 6)
theorem t188511_ok : checkTreeNode 11 72 13 [1,8,10,5,6,12,2,0,3,4] [] [] t188511 = true := by
  decide +kernel
def t188510 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t188510_ok : checkTreeNode 11 72 13 [1,8,10,5,6,0,2,0,3,4] [12] [] t188510 = true := by
  decide +kernel
def t188509 : CertTree := (.conflictDup 4 7 7 10)
theorem t188509_ok : checkTreeNode 11 72 13 [1,0,6,5,9,8,2,12,3,4] [] [] t188509 = true := by
  decide +kernel
def t188508 : CertTree := (.conflictDup 0 3 4 7)
theorem t188508_ok : checkTreeNode 11 72 13 [1,12,6,5,9,8,2,0,3,4] [] [] t188508 = true := by
  decide +kernel
def t188507 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188507_ok : checkTreeNode 11 72 13 [1,0,6,5,9,8,2,0,3,4] [12] [] t188507 = true := by
  decide +kernel
def t188506 : CertTree := (.conflictDup 2 5 7 10)
theorem t188506_ok : checkTreeNode 11 72 13 [1,9,6,5,8,0,2,12,3,4] [] [] t188506 = true := by
  decide +kernel
def t188505 : CertTree := (.conflictDup 1 4 4 6)
theorem t188505_ok : checkTreeNode 11 72 13 [1,9,6,5,8,12,2,0,3,4] [] [] t188505 = true := by
  decide +kernel
def t188504 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188504_ok : checkTreeNode 11 72 13 [1,9,6,5,8,0,2,0,3,4] [12] [] t188504 = true := by
  decide +kernel
def t188503 : CertTree := (.branch false t210286 [(4,t210287),(7,t210288)])
theorem t188503_ok : checkTreeNode 11 72 13 [1,8,6,5,0,10,2,0,3,4] [] [] t188503 = true := by
  dsimp only [t188503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210286_ok,t210287_ok,t210288_ok]
  decide +kernel
def t188502 : CertTree := (.conflictDup 1 3 7 9)
theorem t188502_ok : checkTreeNode 11 72 13 [1,10,5,9,0,6,2,12,3,4] [] [] t188502 = true := by
  decide +kernel
def t188501 : CertTree := (.branch false t210284 [(7,t210285)])
theorem t188501_ok : checkTreeNode 11 72 13 [1,10,5,9,12,6,2,0,3,4] [] [] t188501 = true := by
  dsimp only [t188501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210284_ok,t210285_ok]
  decide +kernel
def t188500 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188500_ok : checkTreeNode 11 72 13 [1,10,5,9,0,6,2,0,3,4] [12] [] t188500 = true := by
  decide +kernel
def t188499 : CertTree := (.conflictDup 4 7 7 10)
theorem t188499_ok : checkTreeNode 11 72 13 [1,9,5,0,11,6,2,12,3,4] [] [] t188499 = true := by
  decide +kernel
def t188498 : CertTree := (.conflictDup 2 4 4 6)
theorem t188498_ok : checkTreeNode 11 72 13 [1,9,5,12,11,6,2,0,3,4] [] [] t188498 = true := by
  decide +kernel
def t188497 : CertTree := (.dual 9 [(1,p 0xa94838a41878a41842082102)] [])
theorem t188497_ok : checkTreeNode 11 72 13 [1,9,5,0,11,6,2,0,3,4] [12] [] t188497 = true := by
  decide +kernel
def t188496 : CertTree := (.conflictDup 0 3 7 9)
theorem t188496_ok : checkTreeNode 11 72 13 [1,9,5,11,0,6,2,12,3,4] [] [] t188496 = true := by
  decide +kernel
def t188495 : CertTree := (.branch false t210282 [(7,t210283)])
theorem t188495_ok : checkTreeNode 11 72 13 [1,9,5,11,12,6,2,0,3,4] [] [] t188495 = true := by
  dsimp only [t188495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210282_ok,t210283_ok]
  decide +kernel
def t188494 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188494_ok : checkTreeNode 11 72 13 [1,9,5,11,0,6,2,0,3,4] [12] [] t188494 = true := by
  decide +kernel
def t188493 : CertTree := (.conflictDup 4 7 7 10)
theorem t188493_ok : checkTreeNode 11 72 13 [1,0,5,6,9,8,2,12,3,4] [] [] t188493 = true := by
  decide +kernel
def t188492 : CertTree := (.conflictDup 1 3 4 6)
theorem t188492_ok : checkTreeNode 11 72 13 [1,12,5,6,9,8,2,0,3,4] [] [] t188492 = true := by
  decide +kernel
def t188491 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188491_ok : checkTreeNode 11 72 13 [1,0,5,6,9,8,2,0,3,4] [12] [] t188491 = true := by
  decide +kernel
def t188490 : CertTree := (.advance 1 3 t210281)
theorem t188490_ok : checkTreeNode 11 72 13 [1,8,5,6,0,10,2,0,3,4] [] [] t188490 = true := by
  dsimp only [t188490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210281_ok]
  decide +kernel
def t188489 : CertTree := (.conflictDup 1 4 7 10)
theorem t188489_ok : checkTreeNode 11 72 13 [1,8,5,6,10,0,2,12,3,4] [] [] t188489 = true := by
  decide +kernel
def t188488 : CertTree := (.conflictDup 0 3 5 7)
theorem t188488_ok : checkTreeNode 11 72 13 [1,8,5,6,10,12,2,0,3,4] [] [] t188488 = true := by
  decide +kernel
def t188487 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188487_ok : checkTreeNode 11 72 13 [1,8,5,6,10,0,2,0,3,4] [12] [] t188487 = true := by
  decide +kernel
def t158268 : CertTree := (.branch false t188681 [(3,t188682),(5,t188683),(7,t188684)])
theorem t158268_ok : checkTreeNode 11 72 12 [1,5,4,0,7,0,2,0,8,3] [] [] t158268 = true := by
  dsimp only [t158268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188681_ok,t188682_ok,t188683_ok,t188684_ok]
  decide +kernel
def t158068 : CertTree := (.branch false t188542 [(1,t188543),(7,t188544)])
theorem t158068_ok : checkTreeNode 11 72 12 [1,0,9,10,5,6,2,0,3,4] [] [] t158068 = true := by
  dsimp only [t158068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188542_ok,t188543_ok,t188544_ok]
  decide +kernel
def t158067 : CertTree := (.branch false t188538 [(2,t188539),(3,t188540),(7,t188541)])
theorem t158067_ok : checkTreeNode 11 72 12 [1,9,0,0,5,6,2,0,3,4] [] [] t158067 = true := by
  dsimp only [t158067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188538_ok,t188539_ok,t188540_ok,t188541_ok]
  decide +kernel
def t158066 : CertTree := (.branch false t188535 [(5,t188536),(7,t188537)])
theorem t158066_ok : checkTreeNode 11 72 12 [1,9,8,6,5,0,2,0,3,4] [] [] t158066 = true := by
  dsimp only [t158066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188535_ok,t188536_ok,t188537_ok]
  decide +kernel
def t158065 : CertTree := (.advance 6 8 t188534)
theorem t158065_ok : checkTreeNode 11 72 12 [1,8,0,6,5,0,2,10,3,4] [] [] t158065 = true := by
  dsimp only [t158065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188534_ok]
  decide +kernel
def t158064 : CertTree := (.advance 5 7 t188533)
theorem t158064_ok : checkTreeNode 11 72 12 [1,8,0,6,5,10,2,0,3,4] [] [] t158064 = true := by
  dsimp only [t158064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188533_ok]
  decide +kernel
def t158063 : CertTree := (.branch false t188530 [(5,t188531),(7,t188532)])
theorem t158063_ok : checkTreeNode 11 72 12 [1,8,10,6,5,0,2,0,3,4] [] [] t158063 = true := by
  dsimp only [t158063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188530_ok,t188531_ok,t188532_ok]
  decide +kernel
def t158062 : CertTree := (.conflictDup 2 4 7 9)
theorem t158062_ok : checkTreeNode 11 72 12 [1,9,6,8,5,0,2,11,3,4] [] [] t158062 = true := by
  decide +kernel
def t158061 : CertTree := (.conflictDup 3 5 5 7)
theorem t158061_ok : checkTreeNode 11 72 12 [1,9,6,8,5,11,2,0,3,4] [] [] t158061 = true := by
  decide +kernel
def t158060 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t158060_ok : checkTreeNode 11 72 12 [1,9,6,8,5,0,2,0,3,4] [11] [] t158060 = true := by
  decide +kernel
def t158059 : CertTree := (.branch false t188527 [(2,t188528),(7,t188529)])
theorem t158059_ok : checkTreeNode 11 72 12 [1,10,0,5,9,6,2,0,3,4] [] [] t158059 = true := by
  dsimp only [t158059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188527_ok,t188528_ok,t188529_ok]
  decide +kernel
def t158058 : CertTree := (.conflictDup 4 7 7 10)
theorem t158058_ok : checkTreeNode 11 72 12 [1,0,9,5,10,6,2,11,3,4] [] [] t158058 = true := by
  decide +kernel
def t158057 : CertTree := (.conflictDup 0 3 3 6)
theorem t158057_ok : checkTreeNode 11 72 12 [1,11,9,5,10,6,2,0,3,4] [] [] t158057 = true := by
  decide +kernel
def t158056 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158056_ok : checkTreeNode 11 72 12 [1,0,9,5,10,6,2,0,3,4] [11] [] t158056 = true := by
  decide +kernel
def t158055 : CertTree := (.branch false t188524 [(4,t188525),(7,t188526)])
theorem t158055_ok : checkTreeNode 11 72 12 [1,10,9,5,0,6,2,0,3,4] [] [] t158055 = true := by
  dsimp only [t158055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188524_ok,t188525_ok,t188526_ok]
  decide +kernel
def t158054 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t158054_ok : checkTreeNode 11 72 12 [1,9,0,5,0,6,2,11,3,4] [] [] t158054 = true := by
  decide +kernel
def t158053 : CertTree := (.branch false t188521 [(2,t188522),(7,t188523)])
theorem t158053_ok : checkTreeNode 11 72 12 [1,9,0,5,11,6,2,0,3,4] [] [] t158053 = true := by
  dsimp only [t158053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188521_ok,t188522_ok,t188523_ok]
  decide +kernel
def t158052 : CertTree := (.branch false t188518 [(4,t188519),(7,t188520)])
theorem t158052_ok : checkTreeNode 11 72 12 [1,9,11,5,0,6,2,0,3,4] [] [] t158052 = true := by
  dsimp only [t158052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188518_ok,t188519_ok,t188520_ok]
  decide +kernel
def t158051 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t158051_ok : checkTreeNode 11 72 12 [1,9,0,5,0,6,2,0,3,4] [11] [] t158051 = true := by
  decide +kernel
def t158050 : CertTree := (.branch false t188515 [(5,t188516),(7,t188517)])
theorem t158050_ok : checkTreeNode 11 72 12 [1,9,8,5,6,0,2,0,3,4] [] [] t158050 = true := by
  dsimp only [t158050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188515_ok,t188516_ok,t188517_ok]
  decide +kernel
def t158049 : CertTree := (.advance 6 8 t188514)
theorem t158049_ok : checkTreeNode 11 72 12 [1,8,0,5,6,0,2,10,3,4] [] [] t158049 = true := by
  dsimp only [t158049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188514_ok]
  decide +kernel
def t158048 : CertTree := (.advance 5 7 t188513)
theorem t158048_ok : checkTreeNode 11 72 12 [1,8,0,5,6,10,2,0,3,4] [] [] t158048 = true := by
  dsimp only [t158048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188513_ok]
  decide +kernel
def t158047 : CertTree := (.branch false t188510 [(5,t188511),(7,t188512)])
theorem t158047_ok : checkTreeNode 11 72 12 [1,8,10,5,6,0,2,0,3,4] [] [] t158047 = true := by
  dsimp only [t158047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188510_ok,t188511_ok,t188512_ok]
  decide +kernel
def t158046 : CertTree := (.branch false t188507 [(1,t188508),(7,t188509)])
theorem t158046_ok : checkTreeNode 11 72 12 [1,0,6,5,9,8,2,0,3,4] [] [] t158046 = true := by
  dsimp only [t158046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188507_ok,t188508_ok,t188509_ok]
  decide +kernel
def t158045 : CertTree := (.branch false t188504 [(5,t188505),(7,t188506)])
theorem t158045_ok : checkTreeNode 11 72 12 [1,9,6,5,8,0,2,0,3,4] [] [] t158045 = true := by
  dsimp only [t158045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188504_ok,t188505_ok,t188506_ok]
  decide +kernel
def t158044 : CertTree := (.advance 5 7 t188503)
theorem t158044_ok : checkTreeNode 11 72 12 [1,8,6,5,0,10,2,0,3,4] [] [] t158044 = true := by
  dsimp only [t158044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188503_ok]
  decide +kernel
def t158043 : CertTree := (.conflictDup 4 7 7 10)
theorem t158043_ok : checkTreeNode 11 72 12 [1,0,5,9,10,6,2,11,3,4] [] [] t158043 = true := by
  decide +kernel
def t158042 : CertTree := (.conflictDup 1 3 4 6)
theorem t158042_ok : checkTreeNode 11 72 12 [1,11,5,9,10,6,2,0,3,4] [] [] t158042 = true := by
  decide +kernel
def t158041 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158041_ok : checkTreeNode 11 72 12 [1,0,5,9,10,6,2,0,3,4] [11] [] t158041 = true := by
  decide +kernel
def t158040 : CertTree := (.branch false t188500 [(4,t188501),(7,t188502)])
theorem t158040_ok : checkTreeNode 11 72 12 [1,10,5,9,0,6,2,0,3,4] [] [] t158040 = true := by
  dsimp only [t158040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188500_ok,t188501_ok,t188502_ok]
  decide +kernel
def t158039 : CertTree := (.conflictDup 1 3 7 9)
theorem t158039_ok : checkTreeNode 11 72 12 [1,9,5,0,0,6,2,11,3,4] [] [] t158039 = true := by
  decide +kernel
def t158038 : CertTree := (.branch false t188497 [(3,t188498),(7,t188499)])
theorem t158038_ok : checkTreeNode 11 72 12 [1,9,5,0,11,6,2,0,3,4] [] [] t158038 = true := by
  dsimp only [t158038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188497_ok,t188498_ok,t188499_ok]
  decide +kernel
def t158037 : CertTree := (.branch false t188494 [(4,t188495),(7,t188496)])
theorem t158037_ok : checkTreeNode 11 72 12 [1,9,5,11,0,6,2,0,3,4] [] [] t158037 = true := by
  dsimp only [t158037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188494_ok,t188495_ok,t188496_ok]
  decide +kernel
def t158036 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t158036_ok : checkTreeNode 11 72 12 [1,9,5,0,0,6,2,0,3,4] [11] [] t158036 = true := by
  decide +kernel
def t158035 : CertTree := (.conflictDup 4 7 7 10)
theorem t158035_ok : checkTreeNode 11 72 12 [1,8,5,0,6,10,2,11,3,4] [] [] t158035 = true := by
  decide +kernel
def t158034 : CertTree := (.conflictDup 2 4 4 6)
theorem t158034_ok : checkTreeNode 11 72 12 [1,8,5,11,6,10,2,0,3,4] [] [] t158034 = true := by
  decide +kernel
def t158033 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t158033_ok : checkTreeNode 11 72 12 [1,8,5,0,6,10,2,0,3,4] [11] [] t158033 = true := by
  decide +kernel
def t158032 : CertTree := (.conflictDup 0 3 7 9)
theorem t158032_ok : checkTreeNode 11 72 12 [1,8,5,10,6,0,2,11,3,4] [] [] t158032 = true := by
  decide +kernel
def t158031 : CertTree := (.conflictDup 1 3 5 7)
theorem t158031_ok : checkTreeNode 11 72 12 [1,8,5,10,6,11,2,0,3,4] [] [] t158031 = true := by
  decide +kernel
def t158030 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158030_ok : checkTreeNode 11 72 12 [1,8,5,10,6,0,2,0,3,4] [11] [] t158030 = true := by
  decide +kernel
def t158029 : CertTree := (.branch false t188491 [(1,t188492),(7,t188493)])
theorem t158029_ok : checkTreeNode 11 72 12 [1,0,5,6,9,8,2,0,3,4] [] [] t158029 = true := by
  dsimp only [t158029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188491_ok,t188492_ok,t188493_ok]
  decide +kernel
def t158028 : CertTree := (.advance 5 7 t188490)
theorem t158028_ok : checkTreeNode 11 72 12 [1,8,5,6,0,10,2,0,3,4] [] [] t158028 = true := by
  dsimp only [t158028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188490_ok]
  decide +kernel
def t158027 : CertTree := (.branch false t188487 [(5,t188488),(7,t188489)])
theorem t158027_ok : checkTreeNode 11 72 12 [1,8,5,6,10,0,2,0,3,4] [] [] t158027 = true := by
  dsimp only [t158027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188487_ok,t188488_ok,t188489_ok]
  decide +kernel
def t121323 : CertTree := (.advance 8 10 t158268)
theorem t121323_ok : checkTreeNode 11 72 11 [1,5,4,0,7,0,2,0,8,3] [] [] t121323 = true := by
  dsimp only [t121323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158268_ok]
  decide +kernel
def t121131 : CertTree := (.conflictDup 4 7 7 9)
theorem t121131_ok : checkTreeNode 11 72 11 [1,0,0,9,5,6,2,10,3,4] [] [] t121131 = true := by
  decide +kernel
def t121130 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a2104162882),(1923,p 0xa1082)] [])
theorem t121130_ok : checkTreeNode 11 72 11 [1,0,10,9,5,6,2,0,3,4] [] [] t121130 = true := by
  decide +kernel
def t121129 : CertTree := (.conflictDup 0 2 4 6)
theorem t121129_ok : checkTreeNode 11 72 11 [1,10,0,9,5,6,2,0,3,4] [] [] t121129 = true := by
  decide +kernel
def t121128 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t121128_ok : checkTreeNode 11 72 11 [1,0,0,9,5,6,2,0,3,4] [10] [] t121128 = true := by
  decide +kernel
def t121127 : CertTree := (.conflictDup 4 7 7 9)
theorem t121127_ok : checkTreeNode 11 72 11 [1,0,9,0,5,6,2,10,3,4] [] [] t121127 = true := by
  decide +kernel
def t121126 : CertTree := (.advance 4 6 t158068)
theorem t121126_ok : checkTreeNode 11 72 11 [1,0,9,10,5,6,2,0,3,4] [] [] t121126 = true := by
  dsimp only [t121126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158068_ok]
  decide +kernel
def t121125 : CertTree := (.conflictDup 0 2 4 6)
theorem t121125_ok : checkTreeNode 11 72 11 [1,10,9,0,5,6,2,0,3,4] [] [] t121125 = true := by
  decide +kernel
def t121124 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t121124_ok : checkTreeNode 11 72 11 [1,0,9,0,5,6,2,0,3,4] [10] [] t121124 = true := by
  decide +kernel
def t121123 : CertTree := (.advance 4 6 t158067)
theorem t121123_ok : checkTreeNode 11 72 11 [1,9,0,0,5,6,2,0,3,4] [] [] t121123 = true := by
  dsimp only [t121123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158067_ok]
  decide +kernel
def t121122 : CertTree := (.advance 3 5 t158066)
theorem t121122_ok : checkTreeNode 11 72 11 [1,9,8,6,5,0,2,0,3,4] [] [] t121122 = true := by
  dsimp only [t121122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158066_ok]
  decide +kernel
def t121121 : CertTree := (.advance 3 5 t158065)
theorem t121121_ok : checkTreeNode 11 72 11 [1,8,0,6,5,0,2,10,3,4] [] [] t121121 = true := by
  dsimp only [t121121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158065_ok]
  decide +kernel
def t121120 : CertTree := (.advance 3 5 t158064)
theorem t121120_ok : checkTreeNode 11 72 11 [1,8,0,6,5,10,2,0,3,4] [] [] t121120 = true := by
  dsimp only [t121120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158064_ok]
  decide +kernel
def t121119 : CertTree := (.advance 3 5 t158063)
theorem t121119_ok : checkTreeNode 11 72 11 [1,8,10,6,5,0,2,0,3,4] [] [] t121119 = true := by
  dsimp only [t121119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158063_ok]
  decide +kernel
def t121118 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t121118_ok : checkTreeNode 11 72 11 [1,8,0,6,5,0,2,0,3,4] [10] [] t121118 = true := by
  decide +kernel
def t121117 : CertTree := (.branch false t158060 [(5,t158061),(7,t158062)])
theorem t121117_ok : checkTreeNode 11 72 11 [1,9,6,8,5,0,2,0,3,4] [] [] t121117 = true := by
  dsimp only [t121117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158060_ok,t158061_ok,t158062_ok]
  decide +kernel
def t121116 : CertTree := (.conflictDup 0 3 6 9)
theorem t121116_ok : checkTreeNode 11 72 11 [1,8,6,0,5,0,2,10,3,4] [] [] t121116 = true := by
  decide +kernel
def t121115 : CertTree := (.conflictDup 0 3 4 6)
theorem t121115_ok : checkTreeNode 11 72 11 [1,8,6,0,5,10,2,0,3,4] [] [] t121115 = true := by
  decide +kernel
def t121114 : CertTree := (.conflictDup 0 3 3 5)
theorem t121114_ok : checkTreeNode 11 72 11 [1,8,6,10,5,0,2,0,3,4] [] [] t121114 = true := by
  decide +kernel
def t121113 : CertTree := (.dual 13 [(1,p 0x2a520e4c831478a41852082902),(1,p 0x992838f1cc5162106)] [])
theorem t121113_ok : checkTreeNode 11 72 11 [1,8,6,0,5,0,2,0,3,4] [10] [] t121113 = true := by
  decide +kernel
def t121112 : CertTree := (.conflictDup 4 7 7 10)
theorem t121112_ok : checkTreeNode 11 72 11 [1,0,0,5,9,6,2,10,3,4] [] [] t121112 = true := by
  decide +kernel
def t121111 : CertTree := (.conflictDup 2 4 4 6)
theorem t121111_ok : checkTreeNode 11 72 11 [1,0,10,5,9,6,2,0,3,4] [] [] t121111 = true := by
  decide +kernel
def t121110 : CertTree := (.advance 0 2 t158059)
theorem t121110_ok : checkTreeNode 11 72 11 [1,10,0,5,9,6,2,0,3,4] [] [] t121110 = true := by
  dsimp only [t121110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158059_ok]
  decide +kernel
def t121109 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t121109_ok : checkTreeNode 11 72 11 [1,0,0,5,9,6,2,0,3,4] [10] [] t121109 = true := by
  decide +kernel
def t121108 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t121108_ok : checkTreeNode 11 72 11 [1,0,9,5,0,6,2,10,3,4] [] [] t121108 = true := by
  decide +kernel
def t121107 : CertTree := (.branch false t158056 [(1,t158057),(7,t158058)])
theorem t121107_ok : checkTreeNode 11 72 11 [1,0,9,5,10,6,2,0,3,4] [] [] t121107 = true := by
  dsimp only [t121107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158056_ok,t158057_ok,t158058_ok]
  decide +kernel
def t121106 : CertTree := (.advance 0 2 t158055)
theorem t121106_ok : checkTreeNode 11 72 11 [1,10,9,5,0,6,2,0,3,4] [] [] t121106 = true := by
  dsimp only [t121106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158055_ok]
  decide +kernel
def t121105 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t121105_ok : checkTreeNode 11 72 11 [1,0,9,5,0,6,2,0,3,4] [10] [] t121105 = true := by
  decide +kernel
def t121104 : CertTree := (.branch false t158051 [(2,t158052),(4,t158053),(7,t158054)])
theorem t121104_ok : checkTreeNode 11 72 11 [1,9,0,5,0,6,2,0,3,4] [] [] t121104 = true := by
  dsimp only [t121104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158051_ok,t158052_ok,t158053_ok,t158054_ok]
  decide +kernel
def t121103 : CertTree := (.advance 3 5 t158050)
theorem t121103_ok : checkTreeNode 11 72 11 [1,9,8,5,6,0,2,0,3,4] [] [] t121103 = true := by
  dsimp only [t121103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158050_ok]
  decide +kernel
def t121102 : CertTree := (.advance 3 5 t158049)
theorem t121102_ok : checkTreeNode 11 72 11 [1,8,0,5,6,0,2,10,3,4] [] [] t121102 = true := by
  dsimp only [t121102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158049_ok]
  decide +kernel
def t121101 : CertTree := (.advance 3 5 t158048)
theorem t121101_ok : checkTreeNode 11 72 11 [1,8,0,5,6,10,2,0,3,4] [] [] t121101 = true := by
  dsimp only [t121101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158048_ok]
  decide +kernel
def t121100 : CertTree := (.advance 3 5 t158047)
theorem t121100_ok : checkTreeNode 11 72 11 [1,8,10,5,6,0,2,0,3,4] [] [] t121100 = true := by
  dsimp only [t121100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158047_ok]
  decide +kernel
def t121099 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t121099_ok : checkTreeNode 11 72 11 [1,8,0,5,6,0,2,0,3,4] [10] [] t121099 = true := by
  decide +kernel
def t121098 : CertTree := (.advance 2 4 t158046)
theorem t121098_ok : checkTreeNode 11 72 11 [1,0,6,5,9,8,2,0,3,4] [] [] t121098 = true := by
  dsimp only [t121098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158046_ok]
  decide +kernel
def t121097 : CertTree := (.advance 2 4 t158045)
theorem t121097_ok : checkTreeNode 11 72 11 [1,9,6,5,8,0,2,0,3,4] [] [] t121097 = true := by
  dsimp only [t121097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158045_ok]
  decide +kernel
def t121096 : CertTree := (.conflictDup 1 4 6 10)
theorem t121096_ok : checkTreeNode 11 72 11 [1,8,6,5,0,0,2,10,3,4] [] [] t121096 = true := by
  decide +kernel
def t121095 : CertTree := (.advance 2 4 t158044)
theorem t121095_ok : checkTreeNode 11 72 11 [1,8,6,5,0,10,2,0,3,4] [] [] t121095 = true := by
  dsimp only [t121095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158044_ok]
  decide +kernel
def t121094 : CertTree := (.conflictDup 0 3 3 5)
theorem t121094_ok : checkTreeNode 11 72 11 [1,8,6,5,10,0,2,0,3,4] [] [] t121094 = true := by
  decide +kernel
def t121093 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t121093_ok : checkTreeNode 11 72 11 [1,8,6,5,0,0,2,0,3,4] [10] [] t121093 = true := by
  decide +kernel
def t121092 : CertTree := (.conflictDup 4 7 7 10)
theorem t121092_ok : checkTreeNode 11 72 11 [1,0,5,0,9,6,2,10,3,4] [] [] t121092 = true := by
  decide +kernel
def t121091 : CertTree := (.conflictDup 2 4 4 6)
theorem t121091_ok : checkTreeNode 11 72 11 [1,0,5,10,9,6,2,0,3,4] [] [] t121091 = true := by
  decide +kernel
def t121090 : CertTree := (.conflictDup 1 3 4 6)
theorem t121090_ok : checkTreeNode 11 72 11 [1,10,5,0,9,6,2,0,3,4] [] [] t121090 = true := by
  decide +kernel
def t121089 : CertTree := (.dual 7 [(1,p 0x15290710830d1483122082)] [])
theorem t121089_ok : checkTreeNode 11 72 11 [1,0,5,0,9,6,2,0,3,4] [10] [] t121089 = true := by
  decide +kernel
def t121088 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t121088_ok : checkTreeNode 11 72 11 [1,0,5,9,0,6,2,10,3,4] [] [] t121088 = true := by
  decide +kernel
def t121087 : CertTree := (.branch false t158041 [(1,t158042),(7,t158043)])
theorem t121087_ok : checkTreeNode 11 72 11 [1,0,5,9,10,6,2,0,3,4] [] [] t121087 = true := by
  dsimp only [t121087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158041_ok,t158042_ok,t158043_ok]
  decide +kernel
def t121086 : CertTree := (.advance 0 2 t158040)
theorem t121086_ok : checkTreeNode 11 72 11 [1,10,5,9,0,6,2,0,3,4] [] [] t121086 = true := by
  dsimp only [t121086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158040_ok]
  decide +kernel
def t121085 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t121085_ok : checkTreeNode 11 72 11 [1,0,5,9,0,6,2,0,3,4] [10] [] t121085 = true := by
  decide +kernel
def t121084 : CertTree := (.branch false t158036 [(3,t158037),(4,t158038),(7,t158039)])
theorem t121084_ok : checkTreeNode 11 72 11 [1,9,5,0,0,6,2,0,3,4] [] [] t121084 = true := by
  dsimp only [t121084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158036_ok,t158037_ok,t158038_ok,t158039_ok]
  decide +kernel
def t121083 : CertTree := (.conflictDup 4 7 7 10)
theorem t121083_ok : checkTreeNode 11 72 11 [1,0,5,8,6,9,2,10,3,4] [] [] t121083 = true := by
  decide +kernel
def t121082 : CertTree := (.conflictDup 0 2 5 7)
theorem t121082_ok : checkTreeNode 11 72 11 [1,10,5,8,6,9,2,0,3,4] [] [] t121082 = true := by
  decide +kernel
def t121081 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t121081_ok : checkTreeNode 11 72 11 [1,0,5,8,6,9,2,0,3,4] [10] [] t121081 = true := by
  decide +kernel
def t121080 : CertTree := (.conflictDup 1 3 7 9)
theorem t121080_ok : checkTreeNode 11 72 11 [1,8,5,0,6,0,2,10,3,4] [] [] t121080 = true := by
  decide +kernel
def t121079 : CertTree := (.branch false t158033 [(3,t158034),(7,t158035)])
theorem t121079_ok : checkTreeNode 11 72 11 [1,8,5,0,6,10,2,0,3,4] [] [] t121079 = true := by
  dsimp only [t121079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158033_ok,t158034_ok,t158035_ok]
  decide +kernel
def t121078 : CertTree := (.branch false t158030 [(5,t158031),(7,t158032)])
theorem t121078_ok : checkTreeNode 11 72 11 [1,8,5,10,6,0,2,0,3,4] [] [] t121078 = true := by
  dsimp only [t121078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158030_ok,t158031_ok,t158032_ok]
  decide +kernel
def t121077 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t121077_ok : checkTreeNode 11 72 11 [1,8,5,0,6,0,2,0,3,4] [10] [] t121077 = true := by
  decide +kernel
def t121076 : CertTree := (.advance 2 4 t158029)
theorem t121076_ok : checkTreeNode 11 72 11 [1,0,5,6,9,8,2,0,3,4] [] [] t121076 = true := by
  dsimp only [t121076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158029_ok]
  decide +kernel
def t121075 : CertTree := (.conflictDup 1 3 7 9)
theorem t121075_ok : checkTreeNode 11 72 11 [1,8,5,6,0,0,2,10,3,4] [] [] t121075 = true := by
  decide +kernel
def t121074 : CertTree := (.advance 2 4 t158028)
theorem t121074_ok : checkTreeNode 11 72 11 [1,8,5,6,0,10,2,0,3,4] [] [] t121074 = true := by
  dsimp only [t121074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158028_ok]
  decide +kernel
def t121073 : CertTree := (.advance 2 4 t158027)
theorem t121073_ok : checkTreeNode 11 72 11 [1,8,5,6,10,0,2,0,3,4] [] [] t121073 = true := by
  dsimp only [t121073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158027_ok]
  decide +kernel
def t121072 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t121072_ok : checkTreeNode 11 72 11 [1,8,5,6,0,0,2,0,3,4] [10] [] t121072 = true := by
  decide +kernel
def t82686 : CertTree := (.advance 0 3 t121323)
theorem t82686_ok : checkTreeNode 11 72 10 [1,5,4,0,7,0,2,0,8,3] [] [] t82686 = true := by
  dsimp only [t82686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121323_ok]
  decide +kernel
def t82564 : CertTree := (.conflictDup 4 6 6 8)
theorem t82564_ok : checkTreeNode 11 72 10 [1,0,0,0,5,6,2,9,3,4] [] [] t82564 = true := by
  decide +kernel
def t82563 : CertTree := (.branch false t121128 [(1,t121129),(2,t121130),(7,t121131)])
theorem t82563_ok : checkTreeNode 11 72 10 [1,0,0,9,5,6,2,0,3,4] [] [] t82563 = true := by
  dsimp only [t82563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121128_ok,t121129_ok,t121130_ok,t121131_ok]
  decide +kernel
def t82562 : CertTree := (.branch false t121124 [(1,t121125),(3,t121126),(7,t121127)])
theorem t82562_ok : checkTreeNode 11 72 10 [1,0,9,0,5,6,2,0,3,4] [] [] t82562 = true := by
  dsimp only [t82562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121124_ok,t121125_ok,t121126_ok,t121127_ok]
  decide +kernel
def t82561 : CertTree := (.advance 0 2 t121123)
theorem t82561_ok : checkTreeNode 11 72 10 [1,9,0,0,5,6,2,0,3,4] [] [] t82561 = true := by
  dsimp only [t82561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121123_ok]
  decide +kernel
def t82560 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t82560_ok : checkTreeNode 11 72 10 [1,0,0,0,5,6,2,0,3,4] [9] [] t82560 = true := by
  decide +kernel
def t82559 : CertTree := (.conflictDup 3 5 6 8)
theorem t82559_ok : checkTreeNode 11 72 10 [1,0,0,6,5,8,2,9,3,4] [] [] t82559 = true := by
  decide +kernel
def t82558 : CertTree := (.conflictDup 2 4 4 7)
theorem t82558_ok : checkTreeNode 11 72 10 [1,0,9,6,5,8,2,0,3,4] [] [] t82558 = true := by
  decide +kernel
def t82557 : CertTree := (.conflictDup 0 2 5 7)
theorem t82557_ok : checkTreeNode 11 72 10 [1,9,0,6,5,8,2,0,3,4] [] [] t82557 = true := by
  decide +kernel
def t82556 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t82556_ok : checkTreeNode 11 72 10 [1,0,0,6,5,8,2,0,3,4] [9] [] t82556 = true := by
  decide +kernel
def t82555 : CertTree := (.conflictDup 2 4 6 9)
theorem t82555_ok : checkTreeNode 11 72 10 [1,0,8,6,5,0,2,9,3,4] [] [] t82555 = true := by
  decide +kernel
def t82554 : CertTree := (.conflictDup 3 5 5 7)
theorem t82554_ok : checkTreeNode 11 72 10 [1,0,8,6,5,9,2,0,3,4] [] [] t82554 = true := by
  decide +kernel
def t82553 : CertTree := (.advance 0 2 t121122)
theorem t82553_ok : checkTreeNode 11 72 10 [1,9,8,6,5,0,2,0,3,4] [] [] t82553 = true := by
  dsimp only [t82553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121122_ok]
  decide +kernel
def t82552 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82552_ok : checkTreeNode 11 72 10 [1,0,8,6,5,0,2,0,3,4] [9] [] t82552 = true := by
  decide +kernel
def t82551 : CertTree := (.branch false t121118 [(2,t121119),(5,t121120),(7,t121121)])
theorem t82551_ok : checkTreeNode 11 72 10 [1,8,0,6,5,0,2,0,3,4] [] [] t82551 = true := by
  dsimp only [t82551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121118_ok,t121119_ok,t121120_ok,t121121_ok]
  decide +kernel
def t82550 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t82550_ok : checkTreeNode 11 72 10 [1,0,6,0,5,8,2,9,3,4] [] [] t82550 = true := by
  decide +kernel
def t82549 : CertTree := (.conflictDup 2 4 4 7)
theorem t82549_ok : checkTreeNode 11 72 10 [1,0,6,9,5,8,2,0,3,4] [] [] t82549 = true := by
  decide +kernel
def t82548 : CertTree := (.conflictDup 0 2 5 7)
theorem t82548_ok : checkTreeNode 11 72 10 [1,9,6,0,5,8,2,0,3,4] [] [] t82548 = true := by
  decide +kernel
def t82547 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t82547_ok : checkTreeNode 11 72 10 [1,0,6,0,5,8,2,0,3,4] [9] [] t82547 = true := by
  decide +kernel
def t82546 : CertTree := (.conflictDup 2 4 6 9)
theorem t82546_ok : checkTreeNode 11 72 10 [1,0,6,8,5,0,2,9,3,4] [] [] t82546 = true := by
  decide +kernel
def t82545 : CertTree := (.conflictDup 2 4 4 6)
theorem t82545_ok : checkTreeNode 11 72 10 [1,0,6,8,5,9,2,0,3,4] [] [] t82545 = true := by
  decide +kernel
def t82544 : CertTree := (.advance 0 2 t121117)
theorem t82544_ok : checkTreeNode 11 72 10 [1,9,6,8,5,0,2,0,3,4] [] [] t82544 = true := by
  dsimp only [t82544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121117_ok]
  decide +kernel
def t82543 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82543_ok : checkTreeNode 11 72 10 [1,0,6,8,5,0,2,0,3,4] [9] [] t82543 = true := by
  decide +kernel
def t82542 : CertTree := (.branch false t121113 [(3,t121114),(5,t121115),(7,t121116)])
theorem t82542_ok : checkTreeNode 11 72 10 [1,8,6,0,5,0,2,0,3,4] [] [] t82542 = true := by
  dsimp only [t82542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121113_ok,t121114_ok,t121115_ok,t121116_ok]
  decide +kernel
def t82541 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c629048e1882)] [])
theorem t82541_ok : checkTreeNode 11 72 10 [1,0,0,5,0,6,2,9,3,4] [] [] t82541 = true := by
  decide +kernel
def t82540 : CertTree := (.branch false t121109 [(1,t121110),(2,t121111),(7,t121112)])
theorem t82540_ok : checkTreeNode 11 72 10 [1,0,0,5,9,6,2,0,3,4] [] [] t82540 = true := by
  dsimp only [t82540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121109_ok,t121110_ok,t121111_ok,t121112_ok]
  decide +kernel
def t82539 : CertTree := (.branch false t121105 [(1,t121106),(4,t121107),(7,t121108)])
theorem t82539_ok : checkTreeNode 11 72 10 [1,0,9,5,0,6,2,0,3,4] [] [] t82539 = true := by
  dsimp only [t82539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121105_ok,t121106_ok,t121107_ok,t121108_ok]
  decide +kernel
def t82538 : CertTree := (.advance 0 2 t121104)
theorem t82538_ok : checkTreeNode 11 72 10 [1,9,0,5,0,6,2,0,3,4] [] [] t82538 = true := by
  dsimp only [t82538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121104_ok]
  decide +kernel
def t82537 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t82537_ok : checkTreeNode 11 72 10 [1,0,0,5,0,6,2,0,3,4] [9] [] t82537 = true := by
  decide +kernel
def t82536 : CertTree := (.conflictDup 4 7 7 10)
theorem t82536_ok : checkTreeNode 11 72 10 [1,0,0,5,6,8,2,9,3,4] [] [] t82536 = true := by
  decide +kernel
def t82535 : CertTree := (.conflictDup 2 4 4 6)
theorem t82535_ok : checkTreeNode 11 72 10 [1,0,9,5,6,8,2,0,3,4] [] [] t82535 = true := by
  decide +kernel
def t82534 : CertTree := (.conflictDup 0 2 5 7)
theorem t82534_ok : checkTreeNode 11 72 10 [1,9,0,5,6,8,2,0,3,4] [] [] t82534 = true := by
  decide +kernel
def t82533 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t82533_ok : checkTreeNode 11 72 10 [1,0,0,5,6,8,2,0,3,4] [9] [] t82533 = true := by
  decide +kernel
def t82532 : CertTree := (.conflictDup 3 5 6 8)
theorem t82532_ok : checkTreeNode 11 72 10 [1,0,8,5,6,0,2,9,3,4] [] [] t82532 = true := by
  decide +kernel
def t82531 : CertTree := (.conflictDup 3 5 5 7)
theorem t82531_ok : checkTreeNode 11 72 10 [1,0,8,5,6,9,2,0,3,4] [] [] t82531 = true := by
  decide +kernel
def t82530 : CertTree := (.advance 0 2 t121103)
theorem t82530_ok : checkTreeNode 11 72 10 [1,9,8,5,6,0,2,0,3,4] [] [] t82530 = true := by
  dsimp only [t82530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121103_ok]
  decide +kernel
def t82529 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82529_ok : checkTreeNode 11 72 10 [1,0,8,5,6,0,2,0,3,4] [9] [] t82529 = true := by
  decide +kernel
def t82528 : CertTree := (.branch false t121099 [(2,t121100),(5,t121101),(7,t121102)])
theorem t82528_ok : checkTreeNode 11 72 10 [1,8,0,5,6,0,2,0,3,4] [] [] t82528 = true := by
  dsimp only [t82528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121099_ok,t121100_ok,t121101_ok,t121102_ok]
  decide +kernel
def t82527 : CertTree := (.conflictDup 2 4 6 8)
theorem t82527_ok : checkTreeNode 11 72 10 [1,0,6,5,0,8,2,9,3,4] [] [] t82527 = true := by
  decide +kernel
def t82526 : CertTree := (.advance 5 7 t121098)
theorem t82526_ok : checkTreeNode 11 72 10 [1,0,6,5,9,8,2,0,3,4] [] [] t82526 = true := by
  dsimp only [t82526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121098_ok]
  decide +kernel
def t82525 : CertTree := (.conflictDup 0 2 5 7)
theorem t82525_ok : checkTreeNode 11 72 10 [1,9,6,5,0,8,2,0,3,4] [] [] t82525 = true := by
  decide +kernel
def t82524 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82524_ok : checkTreeNode 11 72 10 [1,0,6,5,0,8,2,0,3,4] [9] [] t82524 = true := by
  decide +kernel
def t82523 : CertTree := (.conflictDup 2 4 6 8)
theorem t82523_ok : checkTreeNode 11 72 10 [1,0,6,5,8,0,2,9,3,4] [] [] t82523 = true := by
  decide +kernel
def t82522 : CertTree := (.conflictDup 2 4 5 7)
theorem t82522_ok : checkTreeNode 11 72 10 [1,0,6,5,8,9,2,0,3,4] [] [] t82522 = true := by
  decide +kernel
def t82521 : CertTree := (.advance 0 2 t121097)
theorem t82521_ok : checkTreeNode 11 72 10 [1,9,6,5,8,0,2,0,3,4] [] [] t82521 = true := by
  dsimp only [t82521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121097_ok]
  decide +kernel
def t82520 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82520_ok : checkTreeNode 11 72 10 [1,0,6,5,8,0,2,0,3,4] [9] [] t82520 = true := by
  decide +kernel
def t82519 : CertTree := (.branch false t121093 [(4,t121094),(5,t121095),(7,t121096)])
theorem t82519_ok : checkTreeNode 11 72 10 [1,8,6,5,0,0,2,0,3,4] [] [] t82519 = true := by
  dsimp only [t82519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121093_ok,t121094_ok,t121095_ok,t121096_ok]
  decide +kernel
def t82518 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t82518_ok : checkTreeNode 11 72 10 [1,0,5,0,0,6,2,9,3,4] [] [] t82518 = true := by
  decide +kernel
def t82517 : CertTree := (.branch false t121089 [(1,t121090),(3,t121091),(7,t121092)])
theorem t82517_ok : checkTreeNode 11 72 10 [1,0,5,0,9,6,2,0,3,4] [] [] t82517 = true := by
  dsimp only [t82517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121089_ok,t121090_ok,t121091_ok,t121092_ok]
  decide +kernel
def t82516 : CertTree := (.branch false t121085 [(1,t121086),(4,t121087),(7,t121088)])
theorem t82516_ok : checkTreeNode 11 72 10 [1,0,5,9,0,6,2,0,3,4] [] [] t82516 = true := by
  dsimp only [t82516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121085_ok,t121086_ok,t121087_ok,t121088_ok]
  decide +kernel
def t82515 : CertTree := (.advance 0 2 t121084)
theorem t82515_ok : checkTreeNode 11 72 10 [1,9,5,0,0,6,2,0,3,4] [] [] t82515 = true := by
  dsimp only [t82515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121084_ok]
  decide +kernel
def t82514 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cf1883122082),(682,p 0x4a1034910830e1882),(454,p 0x10840d10840a1082),(455,p 0x14a50a1082)] [])
theorem t82514_ok : checkTreeNode 11 72 10 [1,0,5,0,0,6,2,0,3,4] [9] [] t82514 = true := by
  decide +kernel
def t82513 : CertTree := (.conflictDup 4 7 7 10)
theorem t82513_ok : checkTreeNode 11 72 10 [1,0,5,0,6,8,2,9,3,4] [] [] t82513 = true := by
  decide +kernel
def t82512 : CertTree := (.conflictDup 2 4 4 6)
theorem t82512_ok : checkTreeNode 11 72 10 [1,0,5,9,6,8,2,0,3,4] [] [] t82512 = true := by
  decide +kernel
def t82511 : CertTree := (.conflictDup 0 2 5 7)
theorem t82511_ok : checkTreeNode 11 72 10 [1,9,5,0,6,8,2,0,3,4] [] [] t82511 = true := by
  decide +kernel
def t82510 : CertTree := (.dual 10000 [(909,p 0x15290714830f1883122082),(682,p 0x12840910830e1882),(454,p 0x421010840a1082),(455,p 0xa1082)] [])
theorem t82510_ok : checkTreeNode 11 72 10 [1,0,5,0,6,8,2,0,3,4] [9] [] t82510 = true := by
  decide +kernel
def t82509 : CertTree := (.conflictDup 3 5 6 9)
theorem t82509_ok : checkTreeNode 11 72 10 [1,0,5,8,6,0,2,9,3,4] [] [] t82509 = true := by
  decide +kernel
def t82508 : CertTree := (.branch false t121081 [(1,t121082),(7,t121083)])
theorem t82508_ok : checkTreeNode 11 72 10 [1,0,5,8,6,9,2,0,3,4] [] [] t82508 = true := by
  dsimp only [t82508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121081_ok,t121082_ok,t121083_ok]
  decide +kernel
def t82507 : CertTree := (.conflictDup 1 3 3 5)
theorem t82507_ok : checkTreeNode 11 72 10 [1,9,5,8,6,0,2,0,3,4] [] [] t82507 = true := by
  decide +kernel
def t82506 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82506_ok : checkTreeNode 11 72 10 [1,0,5,8,6,0,2,0,3,4] [9] [] t82506 = true := by
  decide +kernel
def t82505 : CertTree := (.branch false t121077 [(3,t121078),(5,t121079),(7,t121080)])
theorem t82505_ok : checkTreeNode 11 72 10 [1,8,5,0,6,0,2,0,3,4] [] [] t82505 = true := by
  dsimp only [t82505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121077_ok,t121078_ok,t121079_ok,t121080_ok]
  decide +kernel
def t82504 : CertTree := (.conflictDup 2 4 6 8)
theorem t82504_ok : checkTreeNode 11 72 10 [1,0,5,6,0,8,2,9,3,4] [] [] t82504 = true := by
  decide +kernel
def t82503 : CertTree := (.advance 5 7 t121076)
theorem t82503_ok : checkTreeNode 11 72 10 [1,0,5,6,9,8,2,0,3,4] [] [] t82503 = true := by
  dsimp only [t82503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121076_ok]
  decide +kernel
def t82502 : CertTree := (.conflictDup 0 2 5 7)
theorem t82502_ok : checkTreeNode 11 72 10 [1,9,5,6,0,8,2,0,3,4] [] [] t82502 = true := by
  decide +kernel
def t82501 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82501_ok : checkTreeNode 11 72 10 [1,0,5,6,0,8,2,0,3,4] [9] [] t82501 = true := by
  decide +kernel
def t82500 : CertTree := (.conflictDup 3 5 6 9)
theorem t82500_ok : checkTreeNode 11 72 10 [1,0,5,6,8,0,2,9,3,4] [] [] t82500 = true := by
  decide +kernel
def t82499 : CertTree := (.conflictDup 2 4 5 7)
theorem t82499_ok : checkTreeNode 11 72 10 [1,0,5,6,8,9,2,0,3,4] [] [] t82499 = true := by
  decide +kernel
def t82498 : CertTree := (.conflictDup 1 3 3 5)
theorem t82498_ok : checkTreeNode 11 72 10 [1,9,5,6,8,0,2,0,3,4] [] [] t82498 = true := by
  decide +kernel
def t82497 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82497_ok : checkTreeNode 11 72 10 [1,0,5,6,8,0,2,0,3,4] [9] [] t82497 = true := by
  decide +kernel
def t82496 : CertTree := (.branch false t121072 [(4,t121073),(5,t121074),(7,t121075)])
theorem t82496_ok : checkTreeNode 11 72 10 [1,8,5,6,0,0,2,0,3,4] [] [] t82496 = true := by
  dsimp only [t82496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121072_ok,t121073_ok,t121074_ok,t121075_ok]
  decide +kernel
def t48760 : CertTree := (.advance 1 3 t82686)
theorem t48760_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,2,0,8,3] [] [] t48760 = true := by
  dsimp only [t48760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82686_ok]
  decide +kernel
def t48759 : CertTree := (.conflictDup 0 3 6 8)
theorem t48759_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,2,8,0,3] [] [] t48759 = true := by
  decide +kernel
def t48758 : CertTree := (.conflictDup 0 3 5 7)
theorem t48758_ok : checkTreeNode 11 72 9 [1,5,4,0,7,8,2,0,0,3] [] [] t48758 = true := by
  decide +kernel
def t48757 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t48757_ok : checkTreeNode 11 72 9 [1,5,4,8,7,0,2,0,0,3] [] [] t48757 = true := by
  decide +kernel
def t48756 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t48756_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,2,0,0,3] [8] [] t48756 = true := by
  decide +kernel
def t48671 : CertTree := (.branch false t82560 [(1,t82561),(2,t82562),(3,t82563),(7,t82564)])
theorem t48671_ok : checkTreeNode 11 72 9 [1,0,0,0,5,6,2,0,3,4] [] [] t48671 = true := by
  dsimp only [t48671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82560_ok,t82561_ok,t82562_ok,t82563_ok,t82564_ok]
  decide +kernel
def t48670 : CertTree := (.conflictDup 3 5 7 9)
theorem t48670_ok : checkTreeNode 11 72 9 [1,0,0,6,5,0,2,8,3,4] [] [] t48670 = true := by
  decide +kernel
def t48669 : CertTree := (.branch false t82556 [(1,t82557),(2,t82558),(7,t82559)])
theorem t48669_ok : checkTreeNode 11 72 9 [1,0,0,6,5,8,2,0,3,4] [] [] t48669 = true := by
  dsimp only [t48669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82556_ok,t82557_ok,t82558_ok,t82559_ok]
  decide +kernel
def t48668 : CertTree := (.branch false t82552 [(1,t82553),(5,t82554),(7,t82555)])
theorem t48668_ok : checkTreeNode 11 72 9 [1,0,8,6,5,0,2,0,3,4] [] [] t48668 = true := by
  dsimp only [t48668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82552_ok,t82553_ok,t82554_ok,t82555_ok]
  decide +kernel
def t48667 : CertTree := (.advance 0 2 t82551)
theorem t48667_ok : checkTreeNode 11 72 9 [1,8,0,6,5,0,2,0,3,4] [] [] t48667 = true := by
  dsimp only [t48667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82551_ok]
  decide +kernel
def t48666 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t48666_ok : checkTreeNode 11 72 9 [1,0,0,6,5,0,2,0,3,4] [8] [] t48666 = true := by
  decide +kernel
def t48665 : CertTree := (.dual 8 [(1,p 0x98e628b14830e1882),(1,p 0xe630b14830e1882)] [])
theorem t48665_ok : checkTreeNode 11 72 9 [1,0,6,0,5,0,2,8,3,4] [] [] t48665 = true := by
  decide +kernel
def t48664 : CertTree := (.branch false t82547 [(1,t82548),(3,t82549),(7,t82550)])
theorem t48664_ok : checkTreeNode 11 72 9 [1,0,6,0,5,8,2,0,3,4] [] [] t48664 = true := by
  dsimp only [t48664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82547_ok,t82548_ok,t82549_ok,t82550_ok]
  decide +kernel
def t48663 : CertTree := (.branch false t82543 [(1,t82544),(5,t82545),(7,t82546)])
theorem t48663_ok : checkTreeNode 11 72 9 [1,0,6,8,5,0,2,0,3,4] [] [] t48663 = true := by
  dsimp only [t48663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82543_ok,t82544_ok,t82545_ok,t82546_ok]
  decide +kernel
def t48662 : CertTree := (.advance 0 2 t82542)
theorem t48662_ok : checkTreeNode 11 72 9 [1,8,6,0,5,0,2,0,3,4] [] [] t48662 = true := by
  dsimp only [t48662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82542_ok]
  decide +kernel
def t48661 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t48661_ok : checkTreeNode 11 72 9 [1,0,6,0,5,0,2,0,3,4] [8] [] t48661 = true := by
  decide +kernel
def t48660 : CertTree := (.branch false t82537 [(1,t82538),(2,t82539),(4,t82540),(7,t82541)])
theorem t48660_ok : checkTreeNode 11 72 9 [1,0,0,5,0,6,2,0,3,4] [] [] t48660 = true := by
  dsimp only [t48660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82537_ok,t82538_ok,t82539_ok,t82540_ok,t82541_ok]
  decide +kernel
def t48659 : CertTree := (.conflictDup 3 5 7 9)
theorem t48659_ok : checkTreeNode 11 72 9 [1,0,0,5,6,0,2,8,3,4] [] [] t48659 = true := by
  decide +kernel
def t48658 : CertTree := (.branch false t82533 [(1,t82534),(2,t82535),(7,t82536)])
theorem t48658_ok : checkTreeNode 11 72 9 [1,0,0,5,6,8,2,0,3,4] [] [] t48658 = true := by
  dsimp only [t48658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82533_ok,t82534_ok,t82535_ok,t82536_ok]
  decide +kernel
def t48657 : CertTree := (.branch false t82529 [(1,t82530),(5,t82531),(7,t82532)])
theorem t48657_ok : checkTreeNode 11 72 9 [1,0,8,5,6,0,2,0,3,4] [] [] t48657 = true := by
  dsimp only [t48657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82529_ok,t82530_ok,t82531_ok,t82532_ok]
  decide +kernel
def t48656 : CertTree := (.advance 0 2 t82528)
theorem t48656_ok : checkTreeNode 11 72 9 [1,8,0,5,6,0,2,0,3,4] [] [] t48656 = true := by
  dsimp only [t48656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82528_ok]
  decide +kernel
def t48655 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t48655_ok : checkTreeNode 11 72 9 [1,0,0,5,6,0,2,0,3,4] [8] [] t48655 = true := by
  decide +kernel
def t48654 : CertTree := (.conflictDup 2 4 7 9)
theorem t48654_ok : checkTreeNode 11 72 9 [1,0,6,5,0,0,2,8,3,4] [] [] t48654 = true := by
  decide +kernel
def t48653 : CertTree := (.branch false t82524 [(1,t82525),(4,t82526),(7,t82527)])
theorem t48653_ok : checkTreeNode 11 72 9 [1,0,6,5,0,8,2,0,3,4] [] [] t48653 = true := by
  dsimp only [t48653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82524_ok,t82525_ok,t82526_ok,t82527_ok]
  decide +kernel
def t48652 : CertTree := (.branch false t82520 [(1,t82521),(5,t82522),(7,t82523)])
theorem t48652_ok : checkTreeNode 11 72 9 [1,0,6,5,8,0,2,0,3,4] [] [] t48652 = true := by
  dsimp only [t48652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82520_ok,t82521_ok,t82522_ok,t82523_ok]
  decide +kernel
def t48651 : CertTree := (.advance 0 2 t82519)
theorem t48651_ok : checkTreeNode 11 72 9 [1,8,6,5,0,0,2,0,3,4] [] [] t48651 = true := by
  dsimp only [t48651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82519_ok]
  decide +kernel
def t48650 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48650_ok : checkTreeNode 11 72 9 [1,0,6,5,0,0,2,0,3,4] [8] [] t48650 = true := by
  decide +kernel
def t48649 : CertTree := (.branch false t82514 [(1,t82515),(3,t82516),(4,t82517),(7,t82518)])
theorem t48649_ok : checkTreeNode 11 72 9 [1,0,5,0,0,6,2,0,3,4] [] [] t48649 = true := by
  dsimp only [t48649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82514_ok,t82515_ok,t82516_ok,t82517_ok,t82518_ok]
  decide +kernel
def t48648 : CertTree := (.dual 8 [(1,p 0x98e628b14830e1882),(1,p 0xe630b14830e1882)] [])
theorem t48648_ok : checkTreeNode 11 72 9 [1,0,5,0,6,0,2,8,3,4] [] [] t48648 = true := by
  decide +kernel
def t48647 : CertTree := (.branch false t82510 [(1,t82511),(3,t82512),(7,t82513)])
theorem t48647_ok : checkTreeNode 11 72 9 [1,0,5,0,6,8,2,0,3,4] [] [] t48647 = true := by
  dsimp only [t48647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82510_ok,t82511_ok,t82512_ok,t82513_ok]
  decide +kernel
def t48646 : CertTree := (.branch false t82506 [(1,t82507),(5,t82508),(7,t82509)])
theorem t48646_ok : checkTreeNode 11 72 9 [1,0,5,8,6,0,2,0,3,4] [] [] t48646 = true := by
  dsimp only [t48646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82506_ok,t82507_ok,t82508_ok,t82509_ok]
  decide +kernel
def t48645 : CertTree := (.advance 0 2 t82505)
theorem t48645_ok : checkTreeNode 11 72 9 [1,8,5,0,6,0,2,0,3,4] [] [] t48645 = true := by
  dsimp only [t48645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82505_ok]
  decide +kernel
def t48644 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t48644_ok : checkTreeNode 11 72 9 [1,0,5,0,6,0,2,0,3,4] [8] [] t48644 = true := by
  decide +kernel
def t48643 : CertTree := (.conflictDup 2 4 7 9)
theorem t48643_ok : checkTreeNode 11 72 9 [1,0,5,6,0,0,2,8,3,4] [] [] t48643 = true := by
  decide +kernel
def t48642 : CertTree := (.branch false t82501 [(1,t82502),(4,t82503),(7,t82504)])
theorem t48642_ok : checkTreeNode 11 72 9 [1,0,5,6,0,8,2,0,3,4] [] [] t48642 = true := by
  dsimp only [t48642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82501_ok,t82502_ok,t82503_ok,t82504_ok]
  decide +kernel
def t48641 : CertTree := (.branch false t82497 [(1,t82498),(5,t82499),(7,t82500)])
theorem t48641_ok : checkTreeNode 11 72 9 [1,0,5,6,8,0,2,0,3,4] [] [] t48641 = true := by
  dsimp only [t48641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82497_ok,t82498_ok,t82499_ok,t82500_ok]
  decide +kernel
def t48640 : CertTree := (.advance 0 2 t82496)
theorem t48640_ok : checkTreeNode 11 72 9 [1,8,5,6,0,0,2,0,3,4] [] [] t48640 = true := by
  dsimp only [t48640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82496_ok]
  decide +kernel
def t48639 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48639_ok : checkTreeNode 11 72 9 [1,0,5,6,0,0,2,0,3,4] [8] [] t48639 = true := by
  decide +kernel
def t24639 : CertTree := (.conflictDup 0 3 8 10)
theorem t24639_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,2,0,7,3] [] [] t24639 = true := by
  decide +kernel
def t24638 : CertTree := (.conflictDup 1 3 6 8)
theorem t24638_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,2,7,0,3] [] [] t24638 = true := by
  decide +kernel
def t24637 : CertTree := (.conflictDup 1 3 5 7)
theorem t24637_ok : checkTreeNode 11 72 8 [1,5,4,0,0,7,2,0,0,3] [] [] t24637 = true := by
  decide +kernel
def t24636 : CertTree := (.branch false t48756 [(3,t48757),(5,t48758),(7,t48759),(8,t48760)])
theorem t24636_ok : checkTreeNode 11 72 8 [1,5,4,0,7,0,2,0,0,3] [] [] t24636 = true := by
  dsimp only [t24636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48756_ok,t48757_ok,t48758_ok,t48759_ok,t48760_ok]
  decide +kernel
def t24635 : CertTree := (.dual 10000 [(323,p 0x2aa9283913452902946),(322,p 0x2aa92838f3452902946),(323,p 0x154c941c79a2948),(1613,p 0x1544841c79a2948),(645,p 0x1544841c7962948),(322,p 0x55121071e294a)] [])
theorem t24635_ok : checkTreeNode 11 72 8 [1,5,4,7,0,0,2,0,0,3] [] [] t24635 = true := by
  decide +kernel
def t24634 : CertTree := (.dual 16 [(2,p 0xaaa520e44f2c520c2904),(1,p 0xaa2420e3cf24420c2104),(1,p 0xa4a47962108)] [])
theorem t24634_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,2,0,0,3] [7] [] t24634 = true := by
  decide +kernel
def t24597 : CertTree := (.advance 5 7 t48671)
theorem t24597_ok : checkTreeNode 11 72 8 [1,0,0,0,5,6,2,0,3,4] [] [] t24597 = true := by
  dsimp only [t24597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48671_ok]
  decide +kernel
def t24596 : CertTree := (.branch false t48666 [(1,t48667),(2,t48668),(5,t48669),(7,t48670)])
theorem t24596_ok : checkTreeNode 11 72 8 [1,0,0,6,5,0,2,0,3,4] [] [] t24596 = true := by
  dsimp only [t24596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48666_ok,t48667_ok,t48668_ok,t48669_ok,t48670_ok]
  decide +kernel
def t24595 : CertTree := (.branch false t48661 [(1,t48662),(3,t48663),(5,t48664),(7,t48665)])
theorem t24595_ok : checkTreeNode 11 72 8 [1,0,6,0,5,0,2,0,3,4] [] [] t24595 = true := by
  dsimp only [t24595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48661_ok,t48662_ok,t48663_ok,t48664_ok,t48665_ok]
  decide +kernel
def t24594 : CertTree := (.advance 5 7 t48660)
theorem t24594_ok : checkTreeNode 11 72 8 [1,0,0,5,0,6,2,0,3,4] [] [] t24594 = true := by
  dsimp only [t24594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48660_ok]
  decide +kernel
def t24593 : CertTree := (.branch false t48655 [(1,t48656),(2,t48657),(5,t48658),(7,t48659)])
theorem t24593_ok : checkTreeNode 11 72 8 [1,0,0,5,6,0,2,0,3,4] [] [] t24593 = true := by
  dsimp only [t24593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48655_ok,t48656_ok,t48657_ok,t48658_ok,t48659_ok]
  decide +kernel
def t24592 : CertTree := (.branch false t48650 [(1,t48651),(4,t48652),(5,t48653),(7,t48654)])
theorem t24592_ok : checkTreeNode 11 72 8 [1,0,6,5,0,0,2,0,3,4] [] [] t24592 = true := by
  dsimp only [t24592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48650_ok,t48651_ok,t48652_ok,t48653_ok,t48654_ok]
  decide +kernel
def t24591 : CertTree := (.advance 5 7 t48649)
theorem t24591_ok : checkTreeNode 11 72 8 [1,0,5,0,0,6,2,0,3,4] [] [] t24591 = true := by
  dsimp only [t24591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48649_ok]
  decide +kernel
def t24590 : CertTree := (.branch false t48644 [(1,t48645),(3,t48646),(5,t48647),(7,t48648)])
theorem t24590_ok : checkTreeNode 11 72 8 [1,0,5,0,6,0,2,0,3,4] [] [] t24590 = true := by
  dsimp only [t24590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48644_ok,t48645_ok,t48646_ok,t48647_ok,t48648_ok]
  decide +kernel
def t24589 : CertTree := (.branch false t48639 [(1,t48640),(4,t48641),(5,t48642),(7,t48643)])
theorem t24589_ok : checkTreeNode 11 72 8 [1,0,5,6,0,0,2,0,3,4] [] [] t24589 = true := by
  dsimp only [t24589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48639_ok,t48640_ok,t48641_ok,t48642_ok,t48643_ok]
  decide +kernel
def t9892 : CertTree := (.branch false t24634 [(3,t24635),(4,t24636),(5,t24637),(7,t24638),(8,t24639)])
theorem t9892_ok : checkTreeNode 11 72 7 [1,5,4,0,0,0,2,0,0,3] [] [] t9892 = true := by
  dsimp only [t9892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24634_ok,t24635_ok,t24636_ok,t24637_ok,t24638_ok,t24639_ok]
  decide +kernel
def t9884 : CertTree := (.dual 10000 [(833,p 0x111cc51658e1882),(834,p 0xf18c51648e1882),(833,p 0x1cc61648a1082),(833,p 0x1cc61638a1082)] [])
theorem t9884_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,2,6,3,4] [] [] t9884 = true := by
  decide +kernel
def t9883 : CertTree := (.advance 8 10 t24597)
theorem t9883_ok : checkTreeNode 11 72 7 [1,0,0,0,5,6,2,0,3,4] [] [] t9883 = true := by
  dsimp only [t9883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24597_ok]
  decide +kernel
def t9882 : CertTree := (.advance 8 10 t24596)
theorem t9882_ok : checkTreeNode 11 72 7 [1,0,0,6,5,0,2,0,3,4] [] [] t9882 = true := by
  dsimp only [t9882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24596_ok]
  decide +kernel
def t9881 : CertTree := (.advance 8 10 t24595)
theorem t9881_ok : checkTreeNode 11 72 7 [1,0,6,0,5,0,2,0,3,4] [] [] t9881 = true := by
  dsimp only [t9881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24595_ok]
  decide +kernel
def t9880 : CertTree := (.conflictDup 0 2 8 10)
theorem t9880_ok : checkTreeNode 11 72 7 [1,6,0,0,5,0,2,0,3,4] [] [] t9880 = true := by
  decide +kernel
def t9879 : CertTree := (.dual 10000 [(333,p 0xa94839520c51e6962882),(1334,p 0xa92838f1cc51658e1882),(1000,p 0x318c10840a1082)] [])
theorem t9879_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,2,0,3,4] [6] [] t9879 = true := by
  decide +kernel
def t9878 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t9878_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,2,6,3,4] [] [] t9878 = true := by
  decide +kernel
def t9877 : CertTree := (.advance 8 10 t24594)
theorem t9877_ok : checkTreeNode 11 72 7 [1,0,0,5,0,6,2,0,3,4] [] [] t9877 = true := by
  dsimp only [t9877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24594_ok]
  decide +kernel
def t9876 : CertTree := (.advance 8 10 t24593)
theorem t9876_ok : checkTreeNode 11 72 7 [1,0,0,5,6,0,2,0,3,4] [] [] t9876 = true := by
  dsimp only [t9876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24593_ok]
  decide +kernel
def t9875 : CertTree := (.advance 8 10 t24592)
theorem t9875_ok : checkTreeNode 11 72 7 [1,0,6,5,0,0,2,0,3,4] [] [] t9875 = true := by
  dsimp only [t9875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24592_ok]
  decide +kernel
def t9874 : CertTree := (.conflictDup 0 2 8 10)
theorem t9874_ok : checkTreeNode 11 72 7 [1,6,0,5,0,0,2,0,3,4] [] [] t9874 = true := by
  decide +kernel
def t9873 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t9873_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,2,0,3,4] [6] [] t9873 = true := by
  decide +kernel
def t9872 : CertTree := (.dual 10000 [(833,p 0x113cb14830e1882),(834,p 0xf34b10830e1882),(833,p 0xf2cb10830a1082),(833,p 0x3cb14840a1082)] [])
theorem t9872_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,2,6,3,4] [] [] t9872 = true := by
  decide +kernel
def t9871 : CertTree := (.advance 8 10 t24591)
theorem t9871_ok : checkTreeNode 11 72 7 [1,0,5,0,0,6,2,0,3,4] [] [] t9871 = true := by
  dsimp only [t9871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24591_ok]
  decide +kernel
def t9870 : CertTree := (.advance 8 10 t24590)
theorem t9870_ok : checkTreeNode 11 72 7 [1,0,5,0,6,0,2,0,3,4] [] [] t9870 = true := by
  dsimp only [t9870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24590_ok]
  decide +kernel
def t9869 : CertTree := (.advance 8 10 t24589)
theorem t9869_ok : checkTreeNode 11 72 7 [1,0,5,6,0,0,2,0,3,4] [] [] t9869 = true := by
  dsimp only [t9869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24589_ok]
  decide +kernel
def t9868 : CertTree := (.conflictDup 0 2 8 10)
theorem t9868_ok : checkTreeNode 11 72 7 [1,6,5,0,0,0,2,0,3,4] [] [] t9868 = true := by
  decide +kernel
def t9867 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t9867_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,2,0,3,4] [6] [] t9867 = true := by
  decide +kernel
def t3063 : CertTree := (.advance 0 2 t9892)
theorem t3063_ok : checkTreeNode 11 72 6 [1,5,4,0,0,0,2,0,0,3] [] [] t3063 = true := by
  dsimp only [t3063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9892_ok]
  decide +kernel
def t3062 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t3062_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,2,0,0,3] [5] [] t3062 = true := by
  decide +kernel
def t3060 : CertTree := (.conflictDup 6 8 8 10)
theorem t3060_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,2,5,3,4] [] [] t3060 = true := by
  decide +kernel
def t3059 : CertTree := (.conflictDup 5 7 8 10)
theorem t3059_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,2,0,3,4] [] [] t3059 = true := by
  decide +kernel
def t3058 : CertTree := (.branch false t9879 [(1,t9880),(2,t9881),(3,t9882),(5,t9883),(7,t9884)])
theorem t3058_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,2,0,3,4] [] [] t3058 = true := by
  dsimp only [t3058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9879_ok,t9880_ok,t9881_ok,t9882_ok,t9883_ok,t9884_ok]
  decide +kernel
def t3057 : CertTree := (.branch false t9873 [(1,t9874),(2,t9875),(4,t9876),(5,t9877),(7,t9878)])
theorem t3057_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,2,0,3,4] [] [] t3057 = true := by
  dsimp only [t3057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9873_ok,t9874_ok,t9875_ok,t9876_ok,t9877_ok,t9878_ok]
  decide +kernel
def t3056 : CertTree := (.branch false t9867 [(1,t9868),(3,t9869),(4,t9870),(5,t9871),(7,t9872)])
theorem t3056_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,2,0,3,4] [] [] t3056 = true := by
  dsimp only [t3056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9867_ok,t9868_ok,t9869_ok,t9870_ok,t9871_ok,t9872_ok]
  decide +kernel
end Pure11L72
