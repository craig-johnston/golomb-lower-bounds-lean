import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230177 : CertTree := (.conflictDup 0 4 7 10)
theorem t230177_ok : checkTreeNode 11 72 18 [3,1,12,10,5,6,8,17,2,7] [] [] t230177 = true := by
  decide +kernel
def t230176 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230176_ok : checkTreeNode 11 72 18 [3,1,12,10,5,6,8,0,2,7] [17] [] t230176 = true := by
  decide +kernel
def t229483 : CertTree := (.branch false t230176 [(7,t230177)])
theorem t229483_ok : checkTreeNode 11 72 17 [3,1,12,10,5,6,8,0,2,7] [] [] t229483 = true := by
  dsimp only [t229483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230176_ok,t230177_ok]
  decide +kernel
def t227682 : CertTree := (.advance 0 3 t229483)
theorem t227682_ok : checkTreeNode 11 72 16 [3,1,12,10,5,6,8,0,2,7] [] [] t227682 = true := by
  dsimp only [t227682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229483_ok]
  decide +kernel
def t227681 : CertTree := (.conflictDup 2 4 7 10)
theorem t227681_ok : checkTreeNode 11 72 16 [3,1,15,6,5,8,10,12,2,7] [] [] t227681 = true := by
  decide +kernel
def t227680 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227680_ok : checkTreeNode 11 72 16 [3,1,0,6,5,8,10,12,2,7] [15] [] t227680 = true := by
  decide +kernel
def t224293 : CertTree := (.advance 3 5 t227682)
theorem t224293_ok : checkTreeNode 11 72 15 [3,1,12,10,5,6,8,0,2,7] [] [] t224293 = true := by
  dsimp only [t224293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227682_ok]
  decide +kernel
def t224292 : CertTree := (.conflictDup 0 5 6 10)
theorem t224292_ok : checkTreeNode 11 72 15 [3,1,14,6,5,13,12,8,2,7] [] [] t224292 = true := by
  decide +kernel
def t224291 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224291_ok : checkTreeNode 11 72 15 [3,1,0,6,5,13,12,8,2,7] [14] [] t224291 = true := by
  decide +kernel
def t224290 : CertTree := (.branch false t227680 [(2,t227681)])
theorem t224290_ok : checkTreeNode 11 72 15 [3,1,0,6,5,8,10,12,2,7] [] [] t224290 = true := by
  dsimp only [t224290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227680_ok,t227681_ok]
  decide +kernel
def t224289 : CertTree := (.conflictDup 0 5 6 10)
theorem t224289_ok : checkTreeNode 11 72 15 [3,1,14,6,5,13,12,7,2,8] [] [] t224289 = true := by
  decide +kernel
def t224288 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224288_ok : checkTreeNode 11 72 15 [3,1,0,6,5,13,12,7,2,8] [14] [] t224288 = true := by
  decide +kernel
def t224287 : CertTree := (.conflictDup 1 3 7 9)
theorem t224287_ok : checkTreeNode 11 72 15 [3,1,14,6,5,7,9,13,2,8] [] [] t224287 = true := by
  decide +kernel
def t224286 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224286_ok : checkTreeNode 11 72 15 [3,1,0,6,5,7,9,13,2,8] [14] [] t224286 = true := by
  decide +kernel
def t224285 : CertTree := (.conflictDup 1 5 6 10)
theorem t224285_ok : checkTreeNode 11 72 15 [3,1,14,5,7,13,10,9,2,6] [] [] t224285 = true := by
  decide +kernel
def t224284 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224284_ok : checkTreeNode 11 72 15 [3,1,0,5,7,13,10,9,2,6] [14] [] t224284 = true := by
  decide +kernel
def t216468 : CertTree := (.conflictDup 3 5 5 7)
theorem t216468_ok : checkTreeNode 11 72 14 [3,1,0,13,5,6,12,8,2,7] [] [] t216468 = true := by
  decide +kernel
def t216467 : CertTree := (.conflictDup 0 3 7 10)
theorem t216467_ok : checkTreeNode 11 72 14 [3,1,13,0,5,6,12,8,2,7] [] [] t216467 = true := by
  decide +kernel
def t216466 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216466_ok : checkTreeNode 11 72 14 [3,1,0,0,5,6,12,8,2,7] [13] [] t216466 = true := by
  decide +kernel
def t216465 : CertTree := (.advance 5 7 t224293)
theorem t216465_ok : checkTreeNode 11 72 14 [3,1,12,10,5,6,8,0,2,7] [] [] t216465 = true := by
  dsimp only [t216465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224293_ok]
  decide +kernel
def t216464 : CertTree := (.conflictDup 3 5 5 7)
theorem t216464_ok : checkTreeNode 11 72 14 [3,1,0,13,5,6,12,7,2,8] [] [] t216464 = true := by
  decide +kernel
def t216463 : CertTree := (.conflictDup 0 3 7 10)
theorem t216463_ok : checkTreeNode 11 72 14 [3,1,13,0,5,6,12,7,2,8] [] [] t216463 = true := by
  decide +kernel
def t216462 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216462_ok : checkTreeNode 11 72 14 [3,1,0,0,5,6,12,7,2,8] [13] [] t216462 = true := by
  decide +kernel
def t216461 : CertTree := (.conflictDup 5 7 7 9)
theorem t216461_ok : checkTreeNode 11 72 14 [3,1,0,7,5,6,9,13,2,8] [] [] t216461 = true := by
  decide +kernel
def t216460 : CertTree := (.conflictDup 2 4 4 7)
theorem t216460_ok : checkTreeNode 11 72 14 [3,1,13,7,5,6,9,0,2,8] [] [] t216460 = true := by
  decide +kernel
def t216459 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216459_ok : checkTreeNode 11 72 14 [3,1,0,7,5,6,9,0,2,8] [13] [] t216459 = true := by
  decide +kernel
def t216458 : CertTree := (.branch false t224291 [(2,t224292)])
theorem t216458_ok : checkTreeNode 11 72 14 [3,1,0,6,5,13,12,8,2,7] [] [] t216458 = true := by
  dsimp only [t216458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224291_ok,t224292_ok]
  decide +kernel
def t216457 : CertTree := (.conflictDup 0 3 7 10)
theorem t216457_ok : checkTreeNode 11 72 14 [3,1,13,6,5,0,12,8,2,7] [] [] t216457 = true := by
  decide +kernel
def t216456 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216456_ok : checkTreeNode 11 72 14 [3,1,0,6,5,0,12,8,2,7] [13] [] t216456 = true := by
  decide +kernel
def t216455 : CertTree := (.conflictDup 4 6 6 8)
theorem t216455_ok : checkTreeNode 11 72 14 [3,1,0,6,5,13,8,10,2,7] [] [] t216455 = true := by
  decide +kernel
def t216454 : CertTree := (.conflictDup 2 4 7 10)
theorem t216454_ok : checkTreeNode 11 72 14 [3,1,13,6,5,0,8,10,2,7] [] [] t216454 = true := by
  decide +kernel
def t216453 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216453_ok : checkTreeNode 11 72 14 [3,1,0,6,5,0,8,10,2,7] [13] [] t216453 = true := by
  decide +kernel
def t216452 : CertTree := (.advance 7 9 t224290)
theorem t216452_ok : checkTreeNode 11 72 14 [3,1,0,6,5,8,10,12,2,7] [] [] t216452 = true := by
  dsimp only [t216452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224290_ok]
  decide +kernel
def t216451 : CertTree := (.branch false t224288 [(2,t224289)])
theorem t216451_ok : checkTreeNode 11 72 14 [3,1,0,6,5,13,12,7,2,8] [] [] t216451 = true := by
  dsimp only [t216451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224288_ok,t224289_ok]
  decide +kernel
def t216450 : CertTree := (.conflictDup 0 3 7 10)
theorem t216450_ok : checkTreeNode 11 72 14 [3,1,13,6,5,0,12,7,2,8] [] [] t216450 = true := by
  decide +kernel
def t216449 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216449_ok : checkTreeNode 11 72 14 [3,1,0,6,5,0,12,7,2,8] [13] [] t216449 = true := by
  decide +kernel
def t216448 : CertTree := (.branch false t224286 [(2,t224287)])
theorem t216448_ok : checkTreeNode 11 72 14 [3,1,0,6,5,7,9,13,2,8] [] [] t216448 = true := by
  dsimp only [t216448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224286_ok,t224287_ok]
  decide +kernel
def t216447 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216447_ok : checkTreeNode 11 72 14 [3,1,13,6,5,7,9,0,2,8] [] [] t216447 = true := by
  decide +kernel
def t216446 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216446_ok : checkTreeNode 11 72 14 [3,1,0,6,5,7,9,0,2,8] [13] [] t216446 = true := by
  decide +kernel
def t216445 : CertTree := (.conflictDup 2 4 6 8)
theorem t216445_ok : checkTreeNode 11 72 14 [3,1,13,5,12,10,11,7,2,6] [] [] t216445 = true := by
  decide +kernel
def t216444 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216444_ok : checkTreeNode 11 72 14 [3,1,0,5,12,10,11,7,2,6] [13] [] t216444 = true := by
  decide +kernel
def t216443 : CertTree := (.conflictDup 0 3 7 10)
theorem t216443_ok : checkTreeNode 11 72 14 [3,1,13,5,10,12,7,9,2,6] [] [] t216443 = true := by
  decide +kernel
def t216442 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216442_ok : checkTreeNode 11 72 14 [3,1,0,5,10,12,7,9,2,6] [13] [] t216442 = true := by
  decide +kernel
def t216441 : CertTree := (.branch false t224284 [(2,t224285)])
theorem t216441_ok : checkTreeNode 11 72 14 [3,1,0,5,7,13,10,9,2,6] [] [] t216441 = true := by
  dsimp only [t216441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224284_ok,t224285_ok]
  decide +kernel
def t216440 : CertTree := (.conflictDup 0 3 7 10)
theorem t216440_ok : checkTreeNode 11 72 14 [3,1,13,5,7,0,10,9,2,6] [] [] t216440 = true := by
  decide +kernel
def t216439 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216439_ok : checkTreeNode 11 72 14 [3,1,0,5,7,0,10,9,2,6] [13] [] t216439 = true := by
  decide +kernel
def t200310 : CertTree := (.branch false t216466 [(2,t216467),(3,t216468)])
theorem t200310_ok : checkTreeNode 11 72 13 [3,1,0,0,5,6,12,8,2,7] [] [] t200310 = true := by
  dsimp only [t200310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216466_ok,t216467_ok,t216468_ok]
  decide +kernel
def t200309 : CertTree := (.conflictDup 3 5 7 10)
theorem t200309_ok : checkTreeNode 11 72 13 [3,1,0,12,5,6,0,8,2,7] [] [] t200309 = true := by
  decide +kernel
def t200308 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t200308_ok : checkTreeNode 11 72 13 [3,1,12,0,5,6,0,8,2,7] [] [] t200308 = true := by
  decide +kernel
def t200307 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t200307_ok : checkTreeNode 11 72 13 [3,1,0,0,5,6,0,8,2,7] [12] [] t200307 = true := by
  decide +kernel
def t200306 : CertTree := (.conflictDup 3 6 7 10)
theorem t200306_ok : checkTreeNode 11 72 13 [3,1,0,10,5,6,8,12,2,7] [] [] t200306 = true := by
  decide +kernel
def t200305 : CertTree := (.advance 1 3 t216465)
theorem t200305_ok : checkTreeNode 11 72 13 [3,1,12,10,5,6,8,0,2,7] [] [] t200305 = true := by
  dsimp only [t200305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216465_ok]
  decide +kernel
def t200304 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200304_ok : checkTreeNode 11 72 13 [3,1,0,10,5,6,8,0,2,7] [12] [] t200304 = true := by
  decide +kernel
def t200303 : CertTree := (.conflictDup 4 7 7 10)
theorem t200303_ok : checkTreeNode 11 72 13 [3,1,0,8,5,6,10,12,2,7] [] [] t200303 = true := by
  decide +kernel
def t200302 : CertTree := (.conflictDup 0 3 5 7)
theorem t200302_ok : checkTreeNode 11 72 13 [3,1,12,8,5,6,10,0,2,7] [] [] t200302 = true := by
  decide +kernel
def t200301 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200301_ok : checkTreeNode 11 72 13 [3,1,0,8,5,6,10,0,2,7] [12] [] t200301 = true := by
  decide +kernel
def t200300 : CertTree := (.branch false t216462 [(2,t216463),(3,t216464)])
theorem t200300_ok : checkTreeNode 11 72 13 [3,1,0,0,5,6,12,7,2,8] [] [] t200300 = true := by
  dsimp only [t200300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216462_ok,t216463_ok,t216464_ok]
  decide +kernel
def t200299 : CertTree := (.conflictDup 3 5 7 10)
theorem t200299_ok : checkTreeNode 11 72 13 [3,1,0,12,5,6,0,7,2,8] [] [] t200299 = true := by
  decide +kernel
def t200298 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t200298_ok : checkTreeNode 11 72 13 [3,1,12,0,5,6,0,7,2,8] [] [] t200298 = true := by
  decide +kernel
def t200297 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t200297_ok : checkTreeNode 11 72 13 [3,1,0,0,5,6,0,7,2,8] [12] [] t200297 = true := by
  decide +kernel
def t200296 : CertTree := (.conflictDup 3 5 7 9)
theorem t200296_ok : checkTreeNode 11 72 13 [3,1,0,9,5,6,7,12,2,8] [] [] t200296 = true := by
  decide +kernel
def t200295 : CertTree := (.conflictDup 1 3 5 7)
theorem t200295_ok : checkTreeNode 11 72 13 [3,1,12,9,5,6,7,0,2,8] [] [] t200295 = true := by
  decide +kernel
def t200294 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200294_ok : checkTreeNode 11 72 13 [3,1,0,9,5,6,7,0,2,8] [12] [] t200294 = true := by
  decide +kernel
def t200293 : CertTree := (.branch false t216459 [(2,t216460),(7,t216461)])
theorem t200293_ok : checkTreeNode 11 72 13 [3,1,0,7,5,6,9,0,2,8] [] [] t200293 = true := by
  dsimp only [t200293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216459_ok,t216460_ok,t216461_ok]
  decide +kernel
def t200292 : CertTree := (.branch false t216456 [(2,t216457),(5,t216458)])
theorem t200292_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,12,8,2,7] [] [] t200292 = true := by
  dsimp only [t200292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216456_ok,t216457_ok,t216458_ok]
  decide +kernel
def t200291 : CertTree := (.conflictDup 4 6 7 10)
theorem t200291_ok : checkTreeNode 11 72 13 [3,1,0,6,5,12,0,8,2,7] [] [] t200291 = true := by
  decide +kernel
def t200290 : CertTree := (.dual 4 [(1,p 0x133c63143188)] [])
theorem t200290_ok : checkTreeNode 11 72 13 [3,1,12,6,5,0,0,8,2,7] [] [] t200290 = true := by
  decide +kernel
def t200289 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t200289_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,0,8,2,7] [12] [] t200289 = true := by
  decide +kernel
def t200288 : CertTree := (.branch false t216453 [(2,t216454),(5,t216455)])
theorem t200288_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,8,10,2,7] [] [] t200288 = true := by
  dsimp only [t200288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216453_ok,t216454_ok,t216455_ok]
  decide +kernel
def t200287 : CertTree := (.conflictDup 3 6 7 10)
theorem t200287_ok : checkTreeNode 11 72 13 [3,1,0,6,5,10,8,12,2,7] [] [] t200287 = true := by
  decide +kernel
def t200286 : CertTree := (.conflictDup 2 4 5 7)
theorem t200286_ok : checkTreeNode 11 72 13 [3,1,12,6,5,10,8,0,2,7] [] [] t200286 = true := by
  decide +kernel
def t200285 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200285_ok : checkTreeNode 11 72 13 [3,1,0,6,5,10,8,0,2,7] [12] [] t200285 = true := by
  decide +kernel
def t200284 : CertTree := (.advance 4 6 t216452)
theorem t200284_ok : checkTreeNode 11 72 13 [3,1,0,6,5,8,10,12,2,7] [] [] t200284 = true := by
  dsimp only [t200284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216452_ok]
  decide +kernel
def t200283 : CertTree := (.conflictDup 2 4 5 7)
theorem t200283_ok : checkTreeNode 11 72 13 [3,1,12,6,5,8,10,0,2,7] [] [] t200283 = true := by
  decide +kernel
def t200282 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200282_ok : checkTreeNode 11 72 13 [3,1,0,6,5,8,10,0,2,7] [12] [] t200282 = true := by
  decide +kernel
def t200281 : CertTree := (.branch false t216449 [(2,t216450),(5,t216451)])
theorem t200281_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,12,7,2,8] [] [] t200281 = true := by
  dsimp only [t200281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216449_ok,t216450_ok,t216451_ok]
  decide +kernel
def t200280 : CertTree := (.conflictDup 4 6 7 10)
theorem t200280_ok : checkTreeNode 11 72 13 [3,1,0,6,5,12,0,7,2,8] [] [] t200280 = true := by
  decide +kernel
def t200279 : CertTree := (.dual 4 [(1,p 0x133c63143188)] [])
theorem t200279_ok : checkTreeNode 11 72 13 [3,1,12,6,5,0,0,7,2,8] [] [] t200279 = true := by
  decide +kernel
def t200278 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t200278_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,0,7,2,8] [12] [] t200278 = true := by
  decide +kernel
def t200277 : CertTree := (.conflictDup 4 6 7 9)
theorem t200277_ok : checkTreeNode 11 72 13 [3,1,0,6,5,9,7,12,2,8] [] [] t200277 = true := by
  decide +kernel
def t200276 : CertTree := (.conflictDup 0 3 5 7)
theorem t200276_ok : checkTreeNode 11 72 13 [3,1,12,6,5,9,7,0,2,8] [] [] t200276 = true := by
  decide +kernel
def t200275 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200275_ok : checkTreeNode 11 72 13 [3,1,0,6,5,9,7,0,2,8] [12] [] t200275 = true := by
  decide +kernel
def t200274 : CertTree := (.branch false t216446 [(2,t216447),(7,t216448)])
theorem t200274_ok : checkTreeNode 11 72 13 [3,1,0,6,5,7,9,0,2,8] [] [] t200274 = true := by
  dsimp only [t200274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216446_ok,t216447_ok,t216448_ok]
  decide +kernel
def t200273 : CertTree := (.branch false t216444 [(2,t216445)])
theorem t200273_ok : checkTreeNode 11 72 13 [3,1,0,5,12,10,11,7,2,6] [] [] t200273 = true := by
  dsimp only [t200273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216444_ok,t216445_ok]
  decide +kernel
def t200272 : CertTree := (.conflictDup 1 4 6 8)
theorem t200272_ok : checkTreeNode 11 72 13 [3,1,12,5,0,10,11,7,2,6] [] [] t200272 = true := by
  decide +kernel
def t200271 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200271_ok : checkTreeNode 11 72 13 [3,1,0,5,0,10,11,7,2,6] [12] [] t200271 = true := by
  decide +kernel
def t200270 : CertTree := (.conflictDup 4 6 6 9)
theorem t200270_ok : checkTreeNode 11 72 13 [3,1,0,5,11,10,12,7,2,6] [] [] t200270 = true := by
  decide +kernel
def t200269 : CertTree := (.conflictDup 0 4 4 6)
theorem t200269_ok : checkTreeNode 11 72 13 [3,1,12,5,11,10,0,7,2,6] [] [] t200269 = true := by
  decide +kernel
def t200268 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200268_ok : checkTreeNode 11 72 13 [3,1,0,5,11,10,0,7,2,6] [12] [] t200268 = true := by
  decide +kernel
def t200267 : CertTree := (.branch false t216442 [(2,t216443)])
theorem t200267_ok : checkTreeNode 11 72 13 [3,1,0,5,10,12,7,9,2,6] [] [] t200267 = true := by
  dsimp only [t200267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216442_ok,t216443_ok]
  decide +kernel
def t200266 : CertTree := (.conflictDup 2 4 7 10)
theorem t200266_ok : checkTreeNode 11 72 13 [3,1,12,5,10,0,7,9,2,6] [] [] t200266 = true := by
  decide +kernel
def t200265 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200265_ok : checkTreeNode 11 72 13 [3,1,0,5,10,0,7,9,2,6] [12] [] t200265 = true := by
  decide +kernel
def t200264 : CertTree := (.branch false t216439 [(2,t216440),(5,t216441)])
theorem t200264_ok : checkTreeNode 11 72 13 [3,1,0,5,7,0,10,9,2,6] [] [] t200264 = true := by
  dsimp only [t200264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216439_ok,t216440_ok,t216441_ok]
  decide +kernel
def t173309 : CertTree := (.branch false t200307 [(2,t200308),(3,t200309),(6,t200310)])
theorem t173309_ok : checkTreeNode 11 72 12 [3,1,0,0,5,6,0,8,2,7] [] [] t173309 = true := by
  dsimp only [t173309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200307_ok,t200308_ok,t200309_ok,t200310_ok]
  decide +kernel
def t173308 : CertTree := (.branch false t200304 [(2,t200305),(7,t200306)])
theorem t173308_ok : checkTreeNode 11 72 12 [3,1,0,10,5,6,8,0,2,7] [] [] t173308 = true := by
  dsimp only [t173308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200304_ok,t200305_ok,t200306_ok]
  decide +kernel
def t173307 : CertTree := (.branch false t200301 [(2,t200302),(7,t200303)])
theorem t173307_ok : checkTreeNode 11 72 12 [3,1,0,8,5,6,10,0,2,7] [] [] t173307 = true := by
  dsimp only [t173307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200301_ok,t200302_ok,t200303_ok]
  decide +kernel
def t173306 : CertTree := (.branch false t200297 [(2,t200298),(3,t200299),(6,t200300)])
theorem t173306_ok : checkTreeNode 11 72 12 [3,1,0,0,5,6,0,7,2,8] [] [] t173306 = true := by
  dsimp only [t173306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200297_ok,t200298_ok,t200299_ok,t200300_ok]
  decide +kernel
def t173305 : CertTree := (.branch false t200294 [(2,t200295),(7,t200296)])
theorem t173305_ok : checkTreeNode 11 72 12 [3,1,0,9,5,6,7,0,2,8] [] [] t173305 = true := by
  dsimp only [t173305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200294_ok,t200295_ok,t200296_ok]
  decide +kernel
def t173304 : CertTree := (.advance 3 5 t200293)
theorem t173304_ok : checkTreeNode 11 72 12 [3,1,0,7,5,6,9,0,2,8] [] [] t173304 = true := by
  dsimp only [t173304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200293_ok]
  decide +kernel
def t173303 : CertTree := (.branch false t200289 [(2,t200290),(5,t200291),(6,t200292)])
theorem t173303_ok : checkTreeNode 11 72 12 [3,1,0,6,5,0,0,8,2,7] [] [] t173303 = true := by
  dsimp only [t173303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200289_ok,t200290_ok,t200291_ok,t200292_ok]
  decide +kernel
def t173302 : CertTree := (.advance 7 9 t200288)
theorem t173302_ok : checkTreeNode 11 72 12 [3,1,0,6,5,0,8,10,2,7] [] [] t173302 = true := by
  dsimp only [t173302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200288_ok]
  decide +kernel
def t173301 : CertTree := (.branch false t200285 [(2,t200286),(7,t200287)])
theorem t173301_ok : checkTreeNode 11 72 12 [3,1,0,6,5,10,8,0,2,7] [] [] t173301 = true := by
  dsimp only [t173301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200285_ok,t200286_ok,t200287_ok]
  decide +kernel
def t173300 : CertTree := (.branch false t200282 [(2,t200283),(7,t200284)])
theorem t173300_ok : checkTreeNode 11 72 12 [3,1,0,6,5,8,10,0,2,7] [] [] t173300 = true := by
  dsimp only [t173300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200282_ok,t200283_ok,t200284_ok]
  decide +kernel
def t173299 : CertTree := (.branch false t200278 [(2,t200279),(5,t200280),(6,t200281)])
theorem t173299_ok : checkTreeNode 11 72 12 [3,1,0,6,5,0,0,7,2,8] [] [] t173299 = true := by
  dsimp only [t173299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200278_ok,t200279_ok,t200280_ok,t200281_ok]
  decide +kernel
def t173298 : CertTree := (.branch false t200275 [(2,t200276),(7,t200277)])
theorem t173298_ok : checkTreeNode 11 72 12 [3,1,0,6,5,9,7,0,2,8] [] [] t173298 = true := by
  dsimp only [t173298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200275_ok,t200276_ok,t200277_ok]
  decide +kernel
def t173297 : CertTree := (.advance 4 6 t200274)
theorem t173297_ok : checkTreeNode 11 72 12 [3,1,0,6,5,7,9,0,2,8] [] [] t173297 = true := by
  dsimp only [t173297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200274_ok]
  decide +kernel
def t173296 : CertTree := (.branch false t200271 [(2,t200272),(4,t200273)])
theorem t173296_ok : checkTreeNode 11 72 12 [3,1,0,5,0,10,11,7,2,6] [] [] t173296 = true := by
  dsimp only [t173296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200271_ok,t200272_ok,t200273_ok]
  decide +kernel
def t173295 : CertTree := (.branch false t200268 [(2,t200269),(6,t200270)])
theorem t173295_ok : checkTreeNode 11 72 12 [3,1,0,5,11,10,0,7,2,6] [] [] t173295 = true := by
  dsimp only [t173295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200268_ok,t200269_ok,t200270_ok]
  decide +kernel
def t173294 : CertTree := (.conflictDup 0 3 7 10)
theorem t173294_ok : checkTreeNode 11 72 12 [3,1,11,5,0,10,0,7,2,6] [] [] t173294 = true := by
  decide +kernel
def t173293 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173293_ok : checkTreeNode 11 72 12 [3,1,0,5,0,10,0,7,2,6] [11] [] t173293 = true := by
  decide +kernel
def t173292 : CertTree := (.branch false t200265 [(2,t200266),(5,t200267)])
theorem t173292_ok : checkTreeNode 11 72 12 [3,1,0,5,10,0,7,9,2,6] [] [] t173292 = true := by
  dsimp only [t173292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200265_ok,t200266_ok,t200267_ok]
  decide +kernel
def t173291 : CertTree := (.conflictDup 3 6 6 10)
theorem t173291_ok : checkTreeNode 11 72 12 [3,1,0,5,11,9,7,10,2,6] [] [] t173291 = true := by
  decide +kernel
def t173290 : CertTree := (.conflictDup 1 3 7 9)
theorem t173290_ok : checkTreeNode 11 72 12 [3,1,11,5,0,9,7,10,2,6] [] [] t173290 = true := by
  decide +kernel
def t173289 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173289_ok : checkTreeNode 11 72 12 [3,1,0,5,0,9,7,10,2,6] [11] [] t173289 = true := by
  decide +kernel
def t173288 : CertTree := (.conflictDup 4 6 7 10)
theorem t173288_ok : checkTreeNode 11 72 12 [3,1,0,5,10,9,7,11,2,6] [] [] t173288 = true := by
  decide +kernel
def t173287 : CertTree := (.conflictDup 2 4 5 7)
theorem t173287_ok : checkTreeNode 11 72 12 [3,1,11,5,10,9,7,0,2,6] [] [] t173287 = true := by
  decide +kernel
def t173286 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173286_ok : checkTreeNode 11 72 12 [3,1,0,5,10,9,7,0,2,6] [11] [] t173286 = true := by
  decide +kernel
def t173285 : CertTree := (.conflictDup 5 7 7 10)
theorem t173285_ok : checkTreeNode 11 72 12 [3,1,0,5,9,11,7,10,2,6] [] [] t173285 = true := by
  decide +kernel
def t173284 : CertTree := (.conflictDup 1 3 7 9)
theorem t173284_ok : checkTreeNode 11 72 12 [3,1,11,5,9,0,7,10,2,6] [] [] t173284 = true := by
  decide +kernel
def t173283 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173283_ok : checkTreeNode 11 72 12 [3,1,0,5,9,0,7,10,2,6] [11] [] t173283 = true := by
  decide +kernel
def t173282 : CertTree := (.conflictDup 4 6 7 10)
theorem t173282_ok : checkTreeNode 11 72 12 [3,1,0,5,9,10,7,11,2,6] [] [] t173282 = true := by
  decide +kernel
def t173281 : CertTree := (.conflictDup 1 4 5 7)
theorem t173281_ok : checkTreeNode 11 72 12 [3,1,11,5,9,10,7,0,2,6] [] [] t173281 = true := by
  decide +kernel
def t173280 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173280_ok : checkTreeNode 11 72 12 [3,1,0,5,9,10,7,0,2,6] [11] [] t173280 = true := by
  decide +kernel
def t173279 : CertTree := (.conflictDup 4 6 7 10)
theorem t173279_ok : checkTreeNode 11 72 12 [3,1,0,5,11,7,9,10,2,6] [] [] t173279 = true := by
  decide +kernel
def t173278 : CertTree := (.conflictDup 1 3 7 9)
theorem t173278_ok : checkTreeNode 11 72 12 [3,1,11,5,0,7,9,10,2,6] [] [] t173278 = true := by
  decide +kernel
def t173277 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173277_ok : checkTreeNode 11 72 12 [3,1,0,5,0,7,9,10,2,6] [11] [] t173277 = true := by
  decide +kernel
def t173276 : CertTree := (.conflictDup 3 6 6 9)
theorem t173276_ok : checkTreeNode 11 72 12 [3,1,0,5,10,7,9,11,2,6] [] [] t173276 = true := by
  decide +kernel
def t173275 : CertTree := (.conflictDup 2 4 5 7)
theorem t173275_ok : checkTreeNode 11 72 12 [3,1,11,5,10,7,9,0,2,6] [] [] t173275 = true := by
  decide +kernel
def t173274 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173274_ok : checkTreeNode 11 72 12 [3,1,0,5,10,7,9,0,2,6] [11] [] t173274 = true := by
  decide +kernel
def t173273 : CertTree := (.conflictDup 5 7 7 10)
theorem t173273_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,11,10,2,6] [] [] t173273 = true := by
  decide +kernel
def t173272 : CertTree := (.conflictDup 1 3 7 9)
theorem t173272_ok : checkTreeNode 11 72 12 [3,1,11,5,9,7,0,10,2,6] [] [] t173272 = true := by
  decide +kernel
def t173271 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173271_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,0,10,2,6] [11] [] t173271 = true := by
  decide +kernel
def t173270 : CertTree := (.conflictDup 3 6 6 8)
theorem t173270_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,10,11,2,6] [] [] t173270 = true := by
  decide +kernel
def t173269 : CertTree := (.conflictDup 1 4 5 7)
theorem t173269_ok : checkTreeNode 11 72 12 [3,1,11,5,9,7,10,0,2,6] [] [] t173269 = true := by
  decide +kernel
def t173268 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173268_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,10,0,2,6] [11] [] t173268 = true := by
  decide +kernel
def t173267 : CertTree := (.advance 3 5 t200264)
theorem t173267_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,10,9,2,6] [] [] t173267 = true := by
  dsimp only [t173267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200264_ok]
  decide +kernel
def t173266 : CertTree := (.conflictDup 5 7 7 10)
theorem t173266_ok : checkTreeNode 11 72 12 [3,1,0,5,7,10,9,11,2,6] [] [] t173266 = true := by
  decide +kernel
def t173265 : CertTree := (.conflictDup 1 4 4 6)
theorem t173265_ok : checkTreeNode 11 72 12 [3,1,11,5,7,10,9,0,2,6] [] [] t173265 = true := by
  decide +kernel
def t173264 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173264_ok : checkTreeNode 11 72 12 [3,1,0,5,7,10,9,0,2,6] [11] [] t173264 = true := by
  decide +kernel
def t173263 : CertTree := (.conflictDup 5 7 7 10)
theorem t173263_ok : checkTreeNode 11 72 12 [3,1,0,5,7,9,10,11,2,6] [] [] t173263 = true := by
  decide +kernel
def t173262 : CertTree := (.conflictDup 2 4 4 6)
theorem t173262_ok : checkTreeNode 11 72 12 [3,1,11,5,7,9,10,0,2,6] [] [] t173262 = true := by
  decide +kernel
def t173261 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173261_ok : checkTreeNode 11 72 12 [3,1,0,5,7,9,10,0,2,6] [11] [] t173261 = true := by
  decide +kernel
def t138565 : CertTree := (.advance 4 6 t173309)
theorem t138565_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,0,8,2,7] [] [] t138565 = true := by
  dsimp only [t138565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173309_ok]
  decide +kernel
def t138564 : CertTree := (.conflictDup 4 7 7 10)
theorem t138564_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,8,10,2,7] [] [] t138564 = true := by
  decide +kernel
def t138563 : CertTree := (.advance 4 6 t173308)
theorem t138563_ok : checkTreeNode 11 72 11 [3,1,0,10,5,6,8,0,2,7] [] [] t138563 = true := by
  dsimp only [t138563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173308_ok]
  decide +kernel
def t138562 : CertTree := (.conflictDup 0 3 5 7)
theorem t138562_ok : checkTreeNode 11 72 11 [3,1,10,0,5,6,8,0,2,7] [] [] t138562 = true := by
  decide +kernel
def t138561 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138561_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,8,0,2,7] [10] [] t138561 = true := by
  decide +kernel
def t138560 : CertTree := (.conflictDup 3 6 7 10)
theorem t138560_ok : checkTreeNode 11 72 11 [3,1,0,8,5,6,0,10,2,7] [] [] t138560 = true := by
  decide +kernel
def t138559 : CertTree := (.advance 4 6 t173307)
theorem t138559_ok : checkTreeNode 11 72 11 [3,1,0,8,5,6,10,0,2,7] [] [] t138559 = true := by
  dsimp only [t138559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173307_ok]
  decide +kernel
def t138558 : CertTree := (.conflictDup 1 3 4 6)
theorem t138558_ok : checkTreeNode 11 72 11 [3,1,10,8,5,6,0,0,2,7] [] [] t138558 = true := by
  decide +kernel
def t138557 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138557_ok : checkTreeNode 11 72 11 [3,1,0,8,5,6,0,0,2,7] [10] [] t138557 = true := by
  decide +kernel
def t138556 : CertTree := (.advance 4 6 t173306)
theorem t138556_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,0,7,2,8] [] [] t138556 = true := by
  dsimp only [t138556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173306_ok]
  decide +kernel
def t138555 : CertTree := (.advance 4 6 t173305)
theorem t138555_ok : checkTreeNode 11 72 11 [3,1,0,9,5,6,7,0,2,8] [] [] t138555 = true := by
  dsimp only [t138555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173305_ok]
  decide +kernel
def t138554 : CertTree := (.advance 4 6 t173304)
theorem t138554_ok : checkTreeNode 11 72 11 [3,1,0,7,5,6,9,0,2,8] [] [] t138554 = true := by
  dsimp only [t138554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173304_ok]
  decide +kernel
def t138553 : CertTree := (.advance 3 5 t173303)
theorem t138553_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,0,8,2,7] [] [] t138553 = true := by
  dsimp only [t138553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173303_ok]
  decide +kernel
def t138552 : CertTree := (.advance 3 5 t173302)
theorem t138552_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,8,10,2,7] [] [] t138552 = true := by
  dsimp only [t138552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173302_ok]
  decide +kernel
def t138551 : CertTree := (.advance 3 5 t173301)
theorem t138551_ok : checkTreeNode 11 72 11 [3,1,0,6,5,10,8,0,2,7] [] [] t138551 = true := by
  dsimp only [t138551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173301_ok]
  decide +kernel
def t138550 : CertTree := (.conflictDup 1 3 3 5)
theorem t138550_ok : checkTreeNode 11 72 11 [3,1,10,6,5,0,8,0,2,7] [] [] t138550 = true := by
  decide +kernel
def t138549 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138549_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,8,0,2,7] [10] [] t138549 = true := by
  decide +kernel
def t138548 : CertTree := (.conflictDup 3 6 7 10)
theorem t138548_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,0,10,2,7] [] [] t138548 = true := by
  decide +kernel
def t138547 : CertTree := (.advance 3 5 t173300)
theorem t138547_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,10,0,2,7] [] [] t138547 = true := by
  dsimp only [t138547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173300_ok]
  decide +kernel
def t138546 : CertTree := (.conflictDup 1 3 3 5)
theorem t138546_ok : checkTreeNode 11 72 11 [3,1,10,6,5,8,0,0,2,7] [] [] t138546 = true := by
  decide +kernel
def t138545 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138545_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,0,0,2,7] [10] [] t138545 = true := by
  decide +kernel
def t138544 : CertTree := (.advance 3 5 t173299)
theorem t138544_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,0,7,2,8] [] [] t138544 = true := by
  dsimp only [t138544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173299_ok]
  decide +kernel
def t138543 : CertTree := (.advance 3 5 t173298)
theorem t138543_ok : checkTreeNode 11 72 11 [3,1,0,6,5,9,7,0,2,8] [] [] t138543 = true := by
  dsimp only [t138543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173298_ok]
  decide +kernel
def t138542 : CertTree := (.advance 3 5 t173297)
theorem t138542_ok : checkTreeNode 11 72 11 [3,1,0,6,5,7,9,0,2,8] [] [] t138542 = true := by
  dsimp only [t138542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173297_ok]
  decide +kernel
def t138541 : CertTree := (.dual 10002 [(1667,p 0x79a294824418820c2),(5000,p 0x1a294a)] [])
theorem t138541_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,10,7,2,6] [] [] t138541 = true := by
  decide +kernel
def t138540 : CertTree := (.branch false t173293 [(2,t173294),(4,t173295),(6,t173296)])
theorem t138540_ok : checkTreeNode 11 72 11 [3,1,0,5,0,10,0,7,2,6] [] [] t138540 = true := by
  dsimp only [t138540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173293_ok,t173294_ok,t173295_ok,t173296_ok]
  decide +kernel
def t138539 : CertTree := (.conflictDup 3 5 7 10)
theorem t138539_ok : checkTreeNode 11 72 11 [3,1,0,5,10,0,0,7,2,6] [] [] t138539 = true := by
  decide +kernel
def t138538 : CertTree := (.conflictDup 2 4 7 10)
theorem t138538_ok : checkTreeNode 11 72 11 [3,1,10,5,0,0,0,7,2,6] [] [] t138538 = true := by
  decide +kernel
def t138537 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t138537_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,0,7,2,6] [10] [] t138537 = true := by
  decide +kernel
def t138536 : CertTree := (.conflictDup 5 7 7 10)
theorem t138536_ok : checkTreeNode 11 72 11 [3,1,0,5,0,10,7,9,2,6] [] [] t138536 = true := by
  decide +kernel
def t138535 : CertTree := (.advance 7 9 t173292)
theorem t138535_ok : checkTreeNode 11 72 11 [3,1,0,5,10,0,7,9,2,6] [] [] t138535 = true := by
  dsimp only [t138535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173292_ok]
  decide +kernel
def t138534 : CertTree := (.conflictDup 1 3 7 9)
theorem t138534_ok : checkTreeNode 11 72 11 [3,1,10,5,0,0,7,9,2,6] [] [] t138534 = true := by
  decide +kernel
def t138533 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t138533_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,7,9,2,6] [10] [] t138533 = true := by
  decide +kernel
def t138532 : CertTree := (.branch false t173289 [(2,t173290),(4,t173291)])
theorem t138532_ok : checkTreeNode 11 72 11 [3,1,0,5,0,9,7,10,2,6] [] [] t138532 = true := by
  dsimp only [t138532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173289_ok,t173290_ok,t173291_ok]
  decide +kernel
def t138531 : CertTree := (.branch false t173286 [(2,t173287),(7,t173288)])
theorem t138531_ok : checkTreeNode 11 72 11 [3,1,0,5,10,9,7,0,2,6] [] [] t138531 = true := by
  dsimp only [t138531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173286_ok,t173287_ok,t173288_ok]
  decide +kernel
def t138530 : CertTree := (.conflictDup 1 4 5 7)
theorem t138530_ok : checkTreeNode 11 72 11 [3,1,10,5,0,9,7,0,2,6] [] [] t138530 = true := by
  decide +kernel
def t138529 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138529_ok : checkTreeNode 11 72 11 [3,1,0,5,0,9,7,0,2,6] [10] [] t138529 = true := by
  decide +kernel
def t138528 : CertTree := (.branch false t173283 [(2,t173284),(5,t173285)])
theorem t138528_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,7,10,2,6] [] [] t138528 = true := by
  dsimp only [t138528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173283_ok,t173284_ok,t173285_ok]
  decide +kernel
def t138527 : CertTree := (.branch false t173280 [(2,t173281),(7,t173282)])
theorem t138527_ok : checkTreeNode 11 72 11 [3,1,0,5,9,10,7,0,2,6] [] [] t138527 = true := by
  dsimp only [t138527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173280_ok,t173281_ok,t173282_ok]
  decide +kernel
def t138526 : CertTree := (.conflictDup 0 3 3 5)
theorem t138526_ok : checkTreeNode 11 72 11 [3,1,10,5,9,0,7,0,2,6] [] [] t138526 = true := by
  decide +kernel
def t138525 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138525_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,7,0,2,6] [10] [] t138525 = true := by
  decide +kernel
def t138524 : CertTree := (.conflictDup 5 7 7 10)
theorem t138524_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,10,9,2,6] [] [] t138524 = true := by
  decide +kernel
def t138523 : CertTree := (.conflictDup 4 6 7 10)
theorem t138523_ok : checkTreeNode 11 72 11 [3,1,0,5,10,7,0,9,2,6] [] [] t138523 = true := by
  decide +kernel
def t138522 : CertTree := (.conflictDup 1 3 7 9)
theorem t138522_ok : checkTreeNode 11 72 11 [3,1,10,5,0,7,0,9,2,6] [] [] t138522 = true := by
  decide +kernel
def t138521 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138521_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,0,9,2,6] [10] [] t138521 = true := by
  decide +kernel
def t138520 : CertTree := (.branch false t173277 [(2,t173278),(4,t173279)])
theorem t138520_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,9,10,2,6] [] [] t138520 = true := by
  dsimp only [t138520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173277_ok,t173278_ok,t173279_ok]
  decide +kernel
def t138519 : CertTree := (.branch false t173274 [(2,t173275),(7,t173276)])
theorem t138519_ok : checkTreeNode 11 72 11 [3,1,0,5,10,7,9,0,2,6] [] [] t138519 = true := by
  dsimp only [t138519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173274_ok,t173275_ok,t173276_ok]
  decide +kernel
def t138518 : CertTree := (.conflictDup 1 4 5 7)
theorem t138518_ok : checkTreeNode 11 72 11 [3,1,10,5,0,7,9,0,2,6] [] [] t138518 = true := by
  decide +kernel
def t138517 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138517_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,9,0,2,6] [10] [] t138517 = true := by
  decide +kernel
def t138516 : CertTree := (.branch false t173271 [(2,t173272),(6,t173273)])
theorem t138516_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,0,10,2,6] [] [] t138516 = true := by
  dsimp only [t138516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173271_ok,t173272_ok,t173273_ok]
  decide +kernel
def t138515 : CertTree := (.branch false t173268 [(2,t173269),(7,t173270)])
theorem t138515_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,10,0,2,6] [] [] t138515 = true := by
  dsimp only [t138515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173268_ok,t173269_ok,t173270_ok]
  decide +kernel
def t138514 : CertTree := (.conflictDup 1 4 4 6)
theorem t138514_ok : checkTreeNode 11 72 11 [3,1,10,5,9,7,0,0,2,6] [] [] t138514 = true := by
  decide +kernel
def t138513 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138513_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,0,0,2,6] [10] [] t138513 = true := by
  decide +kernel
def t138512 : CertTree := (.advance 7 9 t173267)
theorem t138512_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,10,9,2,6] [] [] t138512 = true := by
  dsimp only [t138512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173267_ok]
  decide +kernel
def t138511 : CertTree := (.conflictDup 4 6 7 10)
theorem t138511_ok : checkTreeNode 11 72 11 [3,1,0,5,7,10,0,9,2,6] [] [] t138511 = true := by
  decide +kernel
def t138510 : CertTree := (.conflictDup 1 3 7 9)
theorem t138510_ok : checkTreeNode 11 72 11 [3,1,10,5,7,0,0,9,2,6] [] [] t138510 = true := by
  decide +kernel
def t138509 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138509_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,0,9,2,6] [10] [] t138509 = true := by
  decide +kernel
def t138508 : CertTree := (.conflictDup 3 5 7 9)
theorem t138508_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,9,10,2,6] [] [] t138508 = true := by
  decide +kernel
def t138507 : CertTree := (.branch false t173264 [(2,t173265),(7,t173266)])
theorem t138507_ok : checkTreeNode 11 72 11 [3,1,0,5,7,10,9,0,2,6] [] [] t138507 = true := by
  dsimp only [t138507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173264_ok,t173265_ok,t173266_ok]
  decide +kernel
def t138506 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t138506_ok : checkTreeNode 11 72 11 [3,1,10,5,7,0,9,0,2,6] [] [] t138506 = true := by
  decide +kernel
def t138505 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138505_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,9,0,2,6] [10] [] t138505 = true := by
  decide +kernel
def t138504 : CertTree := (.conflictDup 3 5 7 9)
theorem t138504_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,0,10,2,6] [] [] t138504 = true := by
  decide +kernel
def t138503 : CertTree := (.branch false t173261 [(2,t173262),(7,t173263)])
theorem t138503_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,10,0,2,6] [] [] t138503 = true := by
  dsimp only [t138503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173261_ok,t173262_ok,t173263_ok]
  decide +kernel
def t138502 : CertTree := (.conflictDup 1 4 4 6)
theorem t138502_ok : checkTreeNode 11 72 11 [3,1,10,5,7,9,0,0,2,6] [] [] t138502 = true := by
  decide +kernel
def t138501 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138501_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,0,0,2,6] [10] [] t138501 = true := by
  decide +kernel
def t99796 : CertTree := (.advance 7 9 t138565)
theorem t99796_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,0,8,2,7] [] [] t99796 = true := by
  dsimp only [t99796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138565_ok]
  decide +kernel
def t99795 : CertTree := (.branch false t138561 [(2,t138562),(3,t138563),(7,t138564)])
theorem t99795_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,8,0,2,7] [] [] t99795 = true := by
  dsimp only [t99795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138561_ok,t138562_ok,t138563_ok,t138564_ok]
  decide +kernel
def t99794 : CertTree := (.branch false t138557 [(2,t138558),(6,t138559),(7,t138560)])
theorem t99794_ok : checkTreeNode 11 72 10 [3,1,0,8,5,6,0,0,2,7] [] [] t99794 = true := by
  dsimp only [t99794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138557_ok,t138558_ok,t138559_ok,t138560_ok]
  decide +kernel
def t99793 : CertTree := (.advance 8 10 t138556)
theorem t99793_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,0,7,2,8] [] [] t99793 = true := by
  dsimp only [t99793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138556_ok]
  decide +kernel
def t99792 : CertTree := (.conflictDup 4 6 7 9)
theorem t99792_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,7,9,2,8] [] [] t99792 = true := by
  decide +kernel
def t99791 : CertTree := (.advance 8 10 t138555)
theorem t99791_ok : checkTreeNode 11 72 10 [3,1,0,9,5,6,7,0,2,8] [] [] t99791 = true := by
  dsimp only [t99791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138555_ok]
  decide +kernel
def t99790 : CertTree := (.conflictDup 1 3 8 10)
theorem t99790_ok : checkTreeNode 11 72 10 [3,1,9,0,5,6,7,0,2,8] [] [] t99790 = true := by
  decide +kernel
def t99789 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t99789_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,7,0,2,8] [9] [] t99789 = true := by
  decide +kernel
def t99788 : CertTree := (.conflictDup 4 6 7 9)
theorem t99788_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,0,9,2,8] [] [] t99788 = true := by
  decide +kernel
def t99787 : CertTree := (.advance 8 10 t138554)
theorem t99787_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,9,0,2,8] [] [] t99787 = true := by
  dsimp only [t99787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138554_ok]
  decide +kernel
def t99786 : CertTree := (.conflictDup 1 3 8 10)
theorem t99786_ok : checkTreeNode 11 72 10 [3,1,9,7,5,6,0,0,2,8] [] [] t99786 = true := by
  decide +kernel
def t99785 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t99785_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,0,0,2,8] [9] [] t99785 = true := by
  decide +kernel
def t99784 : CertTree := (.advance 7 9 t138553)
theorem t99784_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,0,8,2,7] [] [] t99784 = true := by
  dsimp only [t99784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138553_ok]
  decide +kernel
def t99783 : CertTree := (.branch false t138549 [(2,t138550),(5,t138551),(7,t138552)])
theorem t99783_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,8,0,2,7] [] [] t99783 = true := by
  dsimp only [t99783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138549_ok,t138550_ok,t138551_ok,t138552_ok]
  decide +kernel
def t99782 : CertTree := (.branch false t138545 [(2,t138546),(6,t138547),(7,t138548)])
theorem t99782_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,0,0,2,7] [] [] t99782 = true := by
  dsimp only [t99782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138545_ok,t138546_ok,t138547_ok,t138548_ok]
  decide +kernel
def t99781 : CertTree := (.advance 8 10 t138544)
theorem t99781_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,0,7,2,8] [] [] t99781 = true := by
  dsimp only [t99781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138544_ok]
  decide +kernel
def t99780 : CertTree := (.conflictDup 3 5 7 9)
theorem t99780_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,7,9,2,8] [] [] t99780 = true := by
  decide +kernel
def t99779 : CertTree := (.advance 8 10 t138543)
theorem t99779_ok : checkTreeNode 11 72 10 [3,1,0,6,5,9,7,0,2,8] [] [] t99779 = true := by
  dsimp only [t99779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138543_ok]
  decide +kernel
def t99778 : CertTree := (.conflictDup 1 3 8 10)
theorem t99778_ok : checkTreeNode 11 72 10 [3,1,9,6,5,0,7,0,2,8] [] [] t99778 = true := by
  decide +kernel
def t99777 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t99777_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,7,0,2,8] [9] [] t99777 = true := by
  decide +kernel
def t99776 : CertTree := (.conflictDup 3 5 8 10)
theorem t99776_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,7,0,2,9] [] [] t99776 = true := by
  decide +kernel
def t99775 : CertTree := (.conflictDup 3 5 7 9)
theorem t99775_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,7,9,2,0] [] [] t99775 = true := by
  decide +kernel
def t99774 : CertTree := (.conflictDup 2 4 5 7)
theorem t99774_ok : checkTreeNode 11 72 10 [3,1,9,6,5,8,7,0,2,0] [] [] t99774 = true := by
  decide +kernel
def t99773 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99773_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,7,0,2,0] [9] [] t99773 = true := by
  decide +kernel
def t99772 : CertTree := (.conflictDup 3 5 7 9)
theorem t99772_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,0,9,2,8] [] [] t99772 = true := by
  decide +kernel
def t99771 : CertTree := (.advance 8 10 t138542)
theorem t99771_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,9,0,2,8] [] [] t99771 = true := by
  dsimp only [t99771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138542_ok]
  decide +kernel
def t99770 : CertTree := (.conflictDup 1 3 8 10)
theorem t99770_ok : checkTreeNode 11 72 10 [3,1,9,6,5,7,0,0,2,8] [] [] t99770 = true := by
  decide +kernel
def t99769 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t99769_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,0,0,2,8] [9] [] t99769 = true := by
  decide +kernel
def t99768 : CertTree := (.branch false t138537 [(2,t138538),(4,t138539),(5,t138540),(6,t138541)])
theorem t99768_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,0,7,2,6] [] [] t99768 = true := by
  dsimp only [t99768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138537_ok,t138538_ok,t138539_ok,t138540_ok,t138541_ok]
  decide +kernel
def t99767 : CertTree := (.branch false t138533 [(2,t138534),(4,t138535),(5,t138536)])
theorem t99767_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,7,9,2,6] [] [] t99767 = true := by
  dsimp only [t99767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138533_ok,t138534_ok,t138535_ok,t138536_ok]
  decide +kernel
def t99766 : CertTree := (.branch false t138529 [(2,t138530),(4,t138531),(7,t138532)])
theorem t99766_ok : checkTreeNode 11 72 10 [3,1,0,5,0,9,7,0,2,6] [] [] t99766 = true := by
  dsimp only [t99766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138529_ok,t138530_ok,t138531_ok,t138532_ok]
  decide +kernel
def t99765 : CertTree := (.branch false t138525 [(2,t138526),(5,t138527),(7,t138528)])
theorem t99765_ok : checkTreeNode 11 72 10 [3,1,0,5,9,0,7,0,2,6] [] [] t99765 = true := by
  dsimp only [t99765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138525_ok,t138526_ok,t138527_ok,t138528_ok]
  decide +kernel
def t99764 : CertTree := (.dual 8 [(1,p 0x54941c7962948),(3,p 0x84207962948)] [])
theorem t99764_ok : checkTreeNode 11 72 10 [3,1,9,5,0,0,7,0,2,6] [] [] t99764 = true := by
  decide +kernel
def t99763 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99763_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,7,0,2,6] [9] [] t99763 = true := by
  decide +kernel
def t99762 : CertTree := (.branch false t138521 [(2,t138522),(4,t138523),(6,t138524)])
theorem t99762_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,0,9,2,6] [] [] t99762 = true := by
  dsimp only [t99762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138521_ok,t138522_ok,t138523_ok,t138524_ok]
  decide +kernel
def t99761 : CertTree := (.branch false t138517 [(2,t138518),(4,t138519),(7,t138520)])
theorem t99761_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,9,0,2,6] [] [] t99761 = true := by
  dsimp only [t99761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138517_ok,t138518_ok,t138519_ok,t138520_ok]
  decide +kernel
def t99760 : CertTree := (.branch false t138513 [(2,t138514),(6,t138515),(7,t138516)])
theorem t99760_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,0,0,2,6] [] [] t99760 = true := by
  dsimp only [t99760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138513_ok,t138514_ok,t138515_ok,t138516_ok]
  decide +kernel
def t99759 : CertTree := (.dual 2 [(2,p 0x44739c294a)] [])
theorem t99759_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,0,0,2,6] [] [] t99759 = true := by
  decide +kernel
def t99758 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99758_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,0,0,2,6] [9] [] t99758 = true := by
  decide +kernel
def t99757 : CertTree := (.branch false t138509 [(2,t138510),(5,t138511),(6,t138512)])
theorem t99757_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,0,9,2,6] [] [] t99757 = true := by
  dsimp only [t99757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138509_ok,t138510_ok,t138511_ok,t138512_ok]
  decide +kernel
def t99756 : CertTree := (.branch false t138505 [(2,t138506),(5,t138507),(7,t138508)])
theorem t99756_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,9,0,2,6] [] [] t99756 = true := by
  dsimp only [t99756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138505_ok,t138506_ok,t138507_ok,t138508_ok]
  decide +kernel
def t99755 : CertTree := (.branch false t138501 [(2,t138502),(6,t138503),(7,t138504)])
theorem t99755_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,0,0,2,6] [] [] t99755 = true := by
  dsimp only [t99755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138501_ok,t138502_ok,t138503_ok,t138504_ok]
  decide +kernel
def t99754 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t99754_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,0,0,2,6] [] [] t99754 = true := by
  decide +kernel
def t99753 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99753_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,0,0,2,6] [9] [] t99753 = true := by
  decide +kernel
def t61560 : CertTree := (.advance 8 10 t99796)
theorem t61560_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,8,2,7] [] [] t61560 = true := by
  dsimp only [t61560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99796_ok]
  decide +kernel
def t61559 : CertTree := (.advance 8 10 t99795)
theorem t61559_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,8,0,2,7] [] [] t61559 = true := by
  dsimp only [t61559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99795_ok]
  decide +kernel
def t61558 : CertTree := (.advance 8 10 t99794)
theorem t61558_ok : checkTreeNode 11 72 9 [3,1,0,8,5,6,0,0,2,7] [] [] t61558 = true := by
  dsimp only [t61558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99794_ok]
  decide +kernel
def t61557 : CertTree := (.conflictDup 1 3 8 10)
theorem t61557_ok : checkTreeNode 11 72 9 [3,1,8,0,5,6,0,0,2,7] [] [] t61557 = true := by
  decide +kernel
def t61556 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t61556_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,0,2,7] [8] [] t61556 = true := by
  decide +kernel
def t61555 : CertTree := (.advance 7 9 t99793)
theorem t61555_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,7,2,8] [] [] t61555 = true := by
  dsimp only [t61555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99793_ok]
  decide +kernel
def t61554 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61554_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,8,7,2,0] [] [] t61554 = true := by
  decide +kernel
def t61553 : CertTree := (.dual 5002 [(278,p 0xa94a48a520a92730939439c834618830c2),(833,p 0x2a52921ce70e18c4),(1111,p 0x54a52439ce)] [])
theorem t61553_ok : checkTreeNode 11 72 9 [3,1,0,8,5,6,0,7,2,0] [] [] t61553 = true := by
  decide +kernel
def t61552 : CertTree := (.conflictDup 1 3 7 9)
theorem t61552_ok : checkTreeNode 11 72 9 [3,1,8,0,5,6,0,7,2,0] [] [] t61552 = true := by
  decide +kernel
def t61551 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t61551_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,7,2,0] [8] [] t61551 = true := by
  decide +kernel
def t61550 : CertTree := (.branch false t99789 [(2,t99790),(3,t99791),(7,t99792)])
theorem t61550_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,7,0,2,8] [] [] t61550 = true := by
  dsimp only [t61550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99789_ok,t99790_ok,t99791_ok,t99792_ok]
  decide +kernel
def t61549 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61549_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,7,8,2,0] [] [] t61549 = true := by
  decide +kernel
def t61548 : CertTree := (.conflictDup 3 5 5 7)
theorem t61548_ok : checkTreeNode 11 72 9 [3,1,0,8,5,6,7,0,2,0] [] [] t61548 = true := by
  decide +kernel
def t61547 : CertTree := (.dual 10000 [(357,p 0xa94a495290712830941478c41862083102),(1072,p 0x2a52924c841c2908),(3214,p 0xa94a4884202108)] [])
theorem t61547_ok : checkTreeNode 11 72 9 [3,1,8,0,5,6,7,0,2,0] [] [] t61547 = true := by
  decide +kernel
def t61546 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61546_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,7,0,2,0] [8] [] t61546 = true := by
  decide +kernel
def t61545 : CertTree := (.branch false t99785 [(2,t99786),(6,t99787),(7,t99788)])
theorem t61545_ok : checkTreeNode 11 72 9 [3,1,0,7,5,6,0,0,2,8] [] [] t61545 = true := by
  dsimp only [t61545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99785_ok,t99786_ok,t99787_ok,t99788_ok]
  decide +kernel
def t61544 : CertTree := (.dual 5002 [(278,p 0xa94a48a520a92730939439c834618830c2),(833,p 0x2a52921ce70e18c4),(1111,p 0x54a52439ce)] [])
theorem t61544_ok : checkTreeNode 11 72 9 [3,1,0,7,5,6,0,8,2,0] [] [] t61544 = true := by
  decide +kernel
def t61543 : CertTree := (.dual 23 [(1,p 0xa94a49529071483094144a0834618830c2),(1,p 0x54a524a9483894184a0a34618828c2)] [])
theorem t61543_ok : checkTreeNode 11 72 9 [3,1,0,7,5,6,8,0,2,0] [] [] t61543 = true := by
  decide +kernel
def t61542 : CertTree := (.conflictDup 0 3 3 5)
theorem t61542_ok : checkTreeNode 11 72 9 [3,1,8,7,5,6,0,0,2,0] [] [] t61542 = true := by
  decide +kernel
def t61541 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61541_ok : checkTreeNode 11 72 9 [3,1,0,7,5,6,0,0,2,0] [8] [] t61541 = true := by
  decide +kernel
def t61540 : CertTree := (.advance 8 10 t99784)
theorem t61540_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,8,2,7] [] [] t61540 = true := by
  dsimp only [t61540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99784_ok]
  decide +kernel
def t61539 : CertTree := (.advance 8 10 t99783)
theorem t61539_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,8,0,2,7] [] [] t61539 = true := by
  dsimp only [t61539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99783_ok]
  decide +kernel
def t61538 : CertTree := (.advance 8 10 t99782)
theorem t61538_ok : checkTreeNode 11 72 9 [3,1,0,6,5,8,0,0,2,7] [] [] t61538 = true := by
  dsimp only [t61538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99782_ok]
  decide +kernel
def t61537 : CertTree := (.conflictDup 1 3 8 10)
theorem t61537_ok : checkTreeNode 11 72 9 [3,1,8,6,5,0,0,0,2,7] [] [] t61537 = true := by
  decide +kernel
def t61536 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t61536_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,0,2,7] [8] [] t61536 = true := by
  decide +kernel
def t61535 : CertTree := (.advance 7 9 t99781)
theorem t61535_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,7,2,8] [] [] t61535 = true := by
  dsimp only [t61535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99781_ok]
  decide +kernel
def t61534 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(1667,p 0x2a5292)] [])
theorem t61534_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,8,7,2,0] [] [] t61534 = true := by
  decide +kernel
def t61533 : CertTree := (.dual 5002 [(278,p 0xa94a48a520a92730939439c834618830c2),(833,p 0x2a52921ce70e18c4),(1111,p 0x54a52439ce)] [])
theorem t61533_ok : checkTreeNode 11 72 9 [3,1,0,6,5,8,0,7,2,0] [] [] t61533 = true := by
  decide +kernel
def t61532 : CertTree := (.conflictDup 1 3 7 9)
theorem t61532_ok : checkTreeNode 11 72 9 [3,1,8,6,5,0,0,7,2,0] [] [] t61532 = true := by
  decide +kernel
def t61531 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t61531_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,7,2,0] [8] [] t61531 = true := by
  decide +kernel
def t61530 : CertTree := (.branch false t99777 [(2,t99778),(5,t99779),(7,t99780)])
theorem t61530_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,7,0,2,8] [] [] t61530 = true := by
  dsimp only [t61530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99777_ok,t99778_ok,t99779_ok,t99780_ok]
  decide +kernel
def t61529 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(1667,p 0x2a5292)] [])
theorem t61529_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,7,8,2,0] [] [] t61529 = true := by
  decide +kernel
def t61528 : CertTree := (.branch false t99773 [(2,t99774),(7,t99775),(9,t99776)])
theorem t61528_ok : checkTreeNode 11 72 9 [3,1,0,6,5,8,7,0,2,0] [] [] t61528 = true := by
  dsimp only [t61528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99773_ok,t99774_ok,t99775_ok,t99776_ok]
  decide +kernel
def t61527 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61527_ok : checkTreeNode 11 72 9 [3,1,8,6,5,0,7,0,2,0] [] [] t61527 = true := by
  decide +kernel
def t61526 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61526_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,7,0,2,0] [8] [] t61526 = true := by
  decide +kernel
def t61525 : CertTree := (.branch false t99769 [(2,t99770),(6,t99771),(7,t99772)])
theorem t61525_ok : checkTreeNode 11 72 9 [3,1,0,6,5,7,0,0,2,8] [] [] t61525 = true := by
  dsimp only [t61525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99769_ok,t99770_ok,t99771_ok,t99772_ok]
  decide +kernel
def t61524 : CertTree := (.dual 5002 [(278,p 0xa94a48a520a92730939439c834618830c2),(833,p 0x2a52921ce70e18c4),(1111,p 0x54a52439ce)] [])
theorem t61524_ok : checkTreeNode 11 72 9 [3,1,0,6,5,7,0,8,2,0] [] [] t61524 = true := by
  decide +kernel
def t61523 : CertTree := (.dual 23 [(1,p 0xa94a49529071483094144a0834618830c2),(1,p 0x54a524a9483894184a0a34618828c2)] [])
theorem t61523_ok : checkTreeNode 11 72 9 [3,1,0,6,5,7,8,0,2,0] [] [] t61523 = true := by
  decide +kernel
def t61522 : CertTree := (.conflictDup 0 3 4 6)
theorem t61522_ok : checkTreeNode 11 72 9 [3,1,8,6,5,7,0,0,2,0] [] [] t61522 = true := by
  decide +kernel
def t61521 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61521_ok : checkTreeNode 11 72 9 [3,1,0,6,5,7,0,0,2,0] [8] [] t61521 = true := by
  decide +kernel
def t61520 : CertTree := (.advance 7 9 t99768)
theorem t61520_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,0,7,2,6] [] [] t61520 = true := by
  dsimp only [t61520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99768_ok]
  decide +kernel
def t61519 : CertTree := (.branch false t99763 [(2,t99764),(4,t99765),(5,t99766),(7,t99767)])
theorem t61519_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,7,0,2,6] [] [] t61519 = true := by
  dsimp only [t61519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99763_ok,t99764_ok,t99765_ok,t99766_ok,t99767_ok]
  decide +kernel
def t61518 : CertTree := (.branch false t99758 [(2,t99759),(4,t99760),(6,t99761),(7,t99762)])
theorem t61518_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,0,0,2,6] [] [] t61518 = true := by
  dsimp only [t61518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99758_ok,t99759_ok,t99760_ok,t99761_ok,t99762_ok]
  decide +kernel
def t61517 : CertTree := (.branch false t99753 [(2,t99754),(5,t99755),(6,t99756),(7,t99757)])
theorem t61517_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,0,0,2,6] [] [] t61517 = true := by
  dsimp only [t61517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99753_ok,t99754_ok,t99755_ok,t99756_ok,t99757_ok]
  decide +kernel
def t31391 : CertTree := (.branch false t61556 [(2,t61557),(3,t61558),(6,t61559),(7,t61560)])
theorem t31391_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,0,2,7] [] [] t31391 = true := by
  dsimp only [t31391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61556_ok,t61557_ok,t61558_ok,t61559_ok,t61560_ok]
  decide +kernel
def t31390 : CertTree := (.branch false t61551 [(2,t61552),(3,t61553),(6,t61554),(9,t61555)])
theorem t31390_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,7,2,0] [] [] t31390 = true := by
  dsimp only [t31390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61551_ok,t61552_ok,t61553_ok,t61554_ok,t61555_ok]
  decide +kernel
def t31389 : CertTree := (.branch false t61546 [(2,t61547),(3,t61548),(7,t61549),(9,t61550)])
theorem t31389_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,7,0,2,0] [] [] t31389 = true := by
  dsimp only [t31389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61546_ok,t61547_ok,t61548_ok,t61549_ok,t61550_ok]
  decide +kernel
def t31388 : CertTree := (.branch false t61541 [(2,t61542),(6,t61543),(7,t61544),(9,t61545)])
theorem t31388_ok : checkTreeNode 11 72 8 [3,1,0,7,5,6,0,0,2,0] [] [] t31388 = true := by
  dsimp only [t31388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61541_ok,t61542_ok,t61543_ok,t61544_ok,t61545_ok]
  decide +kernel
def t31387 : CertTree := (.conflictDup 0 3 4 6)
theorem t31387_ok : checkTreeNode 11 72 8 [3,1,7,0,5,6,0,0,2,0] [] [] t31387 = true := by
  decide +kernel
def t31386 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t31386_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,0,2,0] [7] [] t31386 = true := by
  decide +kernel
def t31385 : CertTree := (.branch false t61536 [(2,t61537),(5,t61538),(6,t61539),(7,t61540)])
theorem t31385_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,0,2,7] [] [] t31385 = true := by
  dsimp only [t31385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61536_ok,t61537_ok,t61538_ok,t61539_ok,t61540_ok]
  decide +kernel
def t31384 : CertTree := (.branch false t61531 [(2,t61532),(5,t61533),(6,t61534),(9,t61535)])
theorem t31384_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,7,2,0] [] [] t31384 = true := by
  dsimp only [t31384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61531_ok,t61532_ok,t61533_ok,t61534_ok,t61535_ok]
  decide +kernel
def t31383 : CertTree := (.branch false t61526 [(2,t61527),(5,t61528),(7,t61529),(9,t61530)])
theorem t31383_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,7,0,2,0] [] [] t31383 = true := by
  dsimp only [t31383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61526_ok,t61527_ok,t61528_ok,t61529_ok,t61530_ok]
  decide +kernel
def t31382 : CertTree := (.branch false t61521 [(2,t61522),(6,t61523),(7,t61524),(9,t61525)])
theorem t31382_ok : checkTreeNode 11 72 8 [3,1,0,6,5,7,0,0,2,0] [] [] t31382 = true := by
  dsimp only [t31382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61521_ok,t61522_ok,t61523_ok,t61524_ok,t61525_ok]
  decide +kernel
def t31381 : CertTree := (.conflictDup 0 3 3 5)
theorem t31381_ok : checkTreeNode 11 72 8 [3,1,7,6,5,0,0,0,2,0] [] [] t31381 = true := by
  decide +kernel
def t31380 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t31380_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,0,2,0] [7] [] t31380 = true := by
  decide +kernel
def t31379 : CertTree := (.advance 8 10 t61520)
theorem t31379_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,7,2,6] [] [] t31379 = true := by
  dsimp only [t31379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61520_ok]
  decide +kernel
def t31378 : CertTree := (.advance 8 10 t61519)
theorem t31378_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,7,0,2,6] [] [] t31378 = true := by
  dsimp only [t31378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61519_ok]
  decide +kernel
def t31377 : CertTree := (.advance 8 10 t61518)
theorem t31377_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,0,0,2,6] [] [] t31377 = true := by
  dsimp only [t31377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61518_ok]
  decide +kernel
def t31376 : CertTree := (.advance 8 10 t61517)
theorem t31376_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,0,0,2,6] [] [] t31376 = true := by
  dsimp only [t31376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61517_ok]
  decide +kernel
def t31375 : CertTree := (.conflictDup 1 3 8 10)
theorem t31375_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,0,0,2,6] [] [] t31375 = true := by
  decide +kernel
def t31374 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t31374_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,0,2,6] [7] [] t31374 = true := by
  decide +kernel
def t13189 : CertTree := (.branch false t31386 [(2,t31387),(3,t31388),(6,t31389),(7,t31390),(9,t31391)])
theorem t13189_ok : checkTreeNode 11 72 7 [3,1,0,0,5,6,0,0,2,0] [] [] t13189 = true := by
  dsimp only [t13189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31386_ok,t31387_ok,t31388_ok,t31389_ok,t31390_ok,t31391_ok]
  decide +kernel
def t13188 : CertTree := (.branch false t31380 [(2,t31381),(5,t31382),(6,t31383),(7,t31384),(9,t31385)])
theorem t13188_ok : checkTreeNode 11 72 7 [3,1,0,6,5,0,0,0,2,0] [] [] t13188 = true := by
  dsimp only [t13188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31380_ok,t31381_ok,t31382_ok,t31383_ok,t31384_ok,t31385_ok]
  decide +kernel
def t13187 : CertTree := (.dual 20 [(2,p 0x2a52925533c731458a41852082102),(2,p 0x2a52924cf3c63142108),(3,p 0xa94a4933c63182108),(1,p 0x2a52923c63182108),(2,p 0x294a1e318c)] [])
theorem t13187_ok : checkTreeNode 11 72 7 [3,1,6,0,5,0,0,0,2,0] [] [] t13187 = true := by
  decide +kernel
def t13186 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t13186_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,0,2,0] [6] [] t13186 = true := by
  decide +kernel
def t13185 : CertTree := (.branch false t31374 [(2,t31375),(4,t31376),(5,t31377),(6,t31378),(7,t31379)])
theorem t13185_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,0,2,6] [] [] t13185 = true := by
  dsimp only [t13185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31374_ok,t31375_ok,t31376_ok,t31377_ok,t31378_ok,t31379_ok]
  decide +kernel
end Pure11L72
