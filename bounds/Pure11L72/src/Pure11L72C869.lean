import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227795 : CertTree := (.conflictDup 2 4 7 10)
theorem t227795_ok : checkTreeNode 11 72 16 [3,1,13,10,9,7,5,15,6,2] [11] [] t227795 = true := by
  decide +kernel
def t227794 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227794_ok : checkTreeNode 11 72 16 [3,1,13,10,9,7,5,0,6,2] [15,11] [] t227794 = true := by
  decide +kernel
def t227793 : CertTree := (.conflictDup 2 4 7 10)
theorem t227793_ok : checkTreeNode 11 72 16 [3,1,10,13,9,7,5,15,6,2] [] [] t227793 = true := by
  decide +kernel
def t227792 : CertTree := (.dual 1 [] [])
theorem t227792_ok : checkTreeNode 11 72 16 [3,1,10,13,9,7,5,0,6,2] [15] [] t227792 = true := by
  decide +kernel
def t227791 : CertTree := (.conflictDup 4 7 7 10)
theorem t227791_ok : checkTreeNode 11 72 16 [3,1,9,12,7,11,5,15,6,2] [14] [] t227791 = true := by
  decide +kernel
def t227790 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227790_ok : checkTreeNode 11 72 16 [3,1,9,12,7,11,5,0,6,2] [15,14] [] t227790 = true := by
  decide +kernel
def t224505 : CertTree := (.conflictDup 1 3 7 10)
theorem t224505_ok : checkTreeNode 11 72 15 [3,1,14,9,10,11,5,7,6,2] [] [] t224505 = true := by
  decide +kernel
def t224504 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t224504_ok : checkTreeNode 11 72 15 [3,1,0,9,10,11,5,7,6,2] [14] [] t224504 = true := by
  decide +kernel
def t224503 : CertTree := (.branch false t227794 [(7,t227795)])
theorem t224503_ok : checkTreeNode 11 72 15 [3,1,13,10,9,7,5,0,6,2] [11] [] t224503 = true := by
  dsimp only [t224503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227794_ok,t227795_ok]
  decide +kernel
def t224502 : CertTree := (.branch false t227792 [(7,t227793)])
theorem t224502_ok : checkTreeNode 11 72 15 [3,1,10,13,9,7,5,0,6,2] [] [] t224502 = true := by
  dsimp only [t224502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227792_ok,t227793_ok]
  decide +kernel
def t224501 : CertTree := (.conflictDup 1 4 7 10)
theorem t224501_ok : checkTreeNode 11 72 15 [3,1,9,12,7,11,5,14,6,2] [] [] t224501 = true := by
  decide +kernel
def t224500 : CertTree := (.branch false t227790 [(7,t227791)])
theorem t224500_ok : checkTreeNode 11 72 15 [3,1,9,12,7,11,5,0,6,2] [14] [] t224500 = true := by
  dsimp only [t224500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227790_ok,t227791_ok]
  decide +kernel
def t224499 : CertTree := (.conflictDup 4 7 7 10)
theorem t224499_ok : checkTreeNode 11 72 15 [3,1,12,11,7,10,5,14,6,2] [9] [] t224499 = true := by
  decide +kernel
def t224498 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224498_ok : checkTreeNode 11 72 15 [3,1,12,11,7,10,5,0,6,2] [14,9] [] t224498 = true := by
  decide +kernel
def t216974 : CertTree := (.branch false t224504 [(2,t224505)])
theorem t216974_ok : checkTreeNode 11 72 14 [3,1,0,9,10,11,5,7,6,2] [] [] t216974 = true := by
  dsimp only [t216974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224504_ok,t224505_ok]
  decide +kernel
def t216973 : CertTree := (.conflictDup 4 7 7 10)
theorem t216973_ok : checkTreeNode 11 72 14 [3,1,0,10,9,7,5,13,6,2] [11] [] t216973 = true := by
  decide +kernel
def t216972 : CertTree := (.advance 1 3 t224503)
theorem t216972_ok : checkTreeNode 11 72 14 [3,1,13,10,9,7,5,0,6,2] [11] [] t216972 = true := by
  dsimp only [t216972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224503_ok]
  decide +kernel
def t216971 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216971_ok : checkTreeNode 11 72 14 [3,1,0,10,9,7,5,0,6,2] [13,11] [] t216971 = true := by
  decide +kernel
def t216970 : CertTree := (.conflictDup 4 7 7 10)
theorem t216970_ok : checkTreeNode 11 72 14 [3,1,10,0,9,7,5,13,6,2] [] [] t216970 = true := by
  decide +kernel
def t216969 : CertTree := (.advance 0 3 t224502)
theorem t216969_ok : checkTreeNode 11 72 14 [3,1,10,13,9,7,5,0,6,2] [] [] t216969 = true := by
  dsimp only [t216969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224502_ok]
  decide +kernel
def t216968 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216968_ok : checkTreeNode 11 72 14 [3,1,10,0,9,7,5,0,6,2] [13] [] t216968 = true := by
  decide +kernel
def t216967 : CertTree := (.conflictDup 4 7 7 10)
theorem t216967_ok : checkTreeNode 11 72 14 [3,1,0,11,9,7,5,13,6,2] [10] [] t216967 = true := by
  decide +kernel
def t216966 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216966_ok : checkTreeNode 11 72 14 [3,1,13,11,9,7,5,0,6,2] [10] [] t216966 = true := by
  decide +kernel
def t216965 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216965_ok : checkTreeNode 11 72 14 [3,1,0,11,9,7,5,0,6,2] [13,10] [] t216965 = true := by
  decide +kernel
def t216964 : CertTree := (.conflictDup 3 5 7 9)
theorem t216964_ok : checkTreeNode 11 72 14 [3,1,0,9,10,7,5,13,6,2] [11] [] t216964 = true := by
  decide +kernel
def t216963 : CertTree := (.conflictDup 2 4 4 7)
theorem t216963_ok : checkTreeNode 11 72 14 [3,1,13,9,10,7,5,0,6,2] [11] [] t216963 = true := by
  decide +kernel
def t216962 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216962_ok : checkTreeNode 11 72 14 [3,1,0,9,10,7,5,0,6,2] [13,11] [] t216962 = true := by
  decide +kernel
def t216961 : CertTree := (.conflictDup 2 4 7 9)
theorem t216961_ok : checkTreeNode 11 72 14 [3,1,10,9,0,7,5,13,6,2] [] [] t216961 = true := by
  decide +kernel
def t216960 : CertTree := (.conflictDup 1 4 4 6)
theorem t216960_ok : checkTreeNode 11 72 14 [3,1,10,9,13,7,5,0,6,2] [] [] t216960 = true := by
  decide +kernel
def t216959 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216959_ok : checkTreeNode 11 72 14 [3,1,10,9,0,7,5,0,6,2] [13] [] t216959 = true := by
  decide +kernel
def t216958 : CertTree := (.branch false t224500 [(7,t224501)])
theorem t216958_ok : checkTreeNode 11 72 14 [3,1,9,12,7,11,5,0,6,2] [] [] t216958 = true := by
  dsimp only [t216958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224500_ok,t224501_ok]
  decide +kernel
def t216957 : CertTree := (.branch false t224498 [(7,t224499)])
theorem t216957_ok : checkTreeNode 11 72 14 [3,1,12,11,7,10,5,0,6,2] [9] [] t216957 = true := by
  dsimp only [t216957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224498_ok,t224499_ok]
  decide +kernel
def t216956 : CertTree := (.conflictDup 2 4 7 10)
theorem t216956_ok : checkTreeNode 11 72 14 [3,1,13,7,9,10,5,12,6,2] [11] [] t216956 = true := by
  decide +kernel
def t216955 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216955_ok : checkTreeNode 11 72 14 [3,1,0,7,9,10,5,12,6,2] [13,11] [] t216955 = true := by
  decide +kernel
def t201513 : CertTree := (.conflictDup 5 7 7 9)
theorem t201513_ok : checkTreeNode 11 72 13 [3,1,6,0,11,9,8,5,12,2] [] [] t201513 = true := by
  decide +kernel
def t201512 : CertTree := (.conflictDup 0 4 5 8)
theorem t201512_ok : checkTreeNode 11 72 13 [3,1,6,12,11,9,8,5,0,2] [] [] t201512 = true := by
  decide +kernel
def t201511 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201511_ok : checkTreeNode 11 72 13 [3,1,6,0,11,9,8,5,0,2] [12] [] t201511 = true := by
  decide +kernel
def t201510 : CertTree := (.conflictDup 5 7 7 10)
theorem t201510_ok : checkTreeNode 11 72 13 [3,1,6,0,9,11,8,5,12,2] [] [] t201510 = true := by
  decide +kernel
def t201509 : CertTree := (.conflictDup 1 4 5 7)
theorem t201509_ok : checkTreeNode 11 72 13 [3,1,6,12,9,11,8,5,0,2] [] [] t201509 = true := by
  decide +kernel
def t201508 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201508_ok : checkTreeNode 11 72 13 [3,1,6,0,9,11,8,5,0,2] [12] [] t201508 = true := by
  decide +kernel
def t201507 : CertTree := (.conflictDup 2 4 7 9)
theorem t201507_ok : checkTreeNode 11 72 13 [3,1,6,11,9,0,8,5,12,2] [] [] t201507 = true := by
  decide +kernel
def t201506 : CertTree := (.conflictDup 3 5 5 7)
theorem t201506_ok : checkTreeNode 11 72 13 [3,1,6,11,9,12,8,5,0,2] [] [] t201506 = true := by
  decide +kernel
def t201505 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201505_ok : checkTreeNode 11 72 13 [3,1,6,11,9,0,8,5,0,2] [12] [] t201505 = true := by
  decide +kernel
def t201504 : CertTree := (.conflictDup 6 8 8 10)
theorem t201504_ok : checkTreeNode 11 72 13 [3,1,6,0,11,8,9,5,12,2] [] [] t201504 = true := by
  decide +kernel
def t201503 : CertTree := (.conflictDup 0 4 5 8)
theorem t201503_ok : checkTreeNode 11 72 13 [3,1,6,12,11,8,9,5,0,2] [] [] t201503 = true := by
  decide +kernel
def t201502 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201502_ok : checkTreeNode 11 72 13 [3,1,6,0,11,8,9,5,0,2] [12] [] t201502 = true := by
  decide +kernel
def t201501 : CertTree := (.conflictDup 4 6 6 8)
theorem t201501_ok : checkTreeNode 11 72 13 [3,1,6,0,9,8,12,5,11,2] [] [] t201501 = true := by
  decide +kernel
def t201500 : CertTree := (.conflictDup 2 4 7 10)
theorem t201500_ok : checkTreeNode 11 72 13 [3,1,6,12,9,8,0,5,11,2] [] [] t201500 = true := by
  decide +kernel
def t201499 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t201499_ok : checkTreeNode 11 72 13 [3,1,6,0,9,8,0,5,11,2] [12] [] t201499 = true := by
  decide +kernel
def t201498 : CertTree := (.conflictDup 5 7 7 10)
theorem t201498_ok : checkTreeNode 11 72 13 [3,1,6,0,9,8,11,5,12,2] [] [] t201498 = true := by
  decide +kernel
def t201497 : CertTree := (.conflictDup 1 4 5 7)
theorem t201497_ok : checkTreeNode 11 72 13 [3,1,6,12,9,8,11,5,0,2] [] [] t201497 = true := by
  decide +kernel
def t201496 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t201496_ok : checkTreeNode 11 72 13 [3,1,6,0,9,8,11,5,0,2] [12] [] t201496 = true := by
  decide +kernel
def t201495 : CertTree := (.conflictDup 6 8 8 10)
theorem t201495_ok : checkTreeNode 11 72 13 [3,1,6,0,8,11,9,5,12,2] [] [] t201495 = true := by
  decide +kernel
def t201494 : CertTree := (.conflictDup 3 5 5 7)
theorem t201494_ok : checkTreeNode 11 72 13 [3,1,6,12,8,11,9,5,0,2] [] [] t201494 = true := by
  decide +kernel
def t201493 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201493_ok : checkTreeNode 11 72 13 [3,1,6,0,8,11,9,5,0,2] [12] [] t201493 = true := by
  decide +kernel
def t201492 : CertTree := (.conflictDup 6 8 8 10)
theorem t201492_ok : checkTreeNode 11 72 13 [3,1,6,11,8,0,9,5,12,2] [] [] t201492 = true := by
  decide +kernel
def t201491 : CertTree := (.conflictDup 1 5 5 8)
theorem t201491_ok : checkTreeNode 11 72 13 [3,1,6,11,8,12,9,5,0,2] [] [] t201491 = true := by
  decide +kernel
def t201490 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201490_ok : checkTreeNode 11 72 13 [3,1,6,11,8,0,9,5,0,2] [12] [] t201490 = true := by
  decide +kernel
def t201489 : CertTree := (.conflictDup 4 6 6 8)
theorem t201489_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,12,5,11,2] [] [] t201489 = true := by
  decide +kernel
def t201488 : CertTree := (.conflictDup 2 4 7 10)
theorem t201488_ok : checkTreeNode 11 72 13 [3,1,6,12,8,9,0,5,11,2] [] [] t201488 = true := by
  decide +kernel
def t201487 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t201487_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,0,5,11,2] [12] [] t201487 = true := by
  decide +kernel
def t201486 : CertTree := (.conflictDup 4 6 7 9)
theorem t201486_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,11,5,12,2] [] [] t201486 = true := by
  decide +kernel
def t201485 : CertTree := (.conflictDup 3 5 5 7)
theorem t201485_ok : checkTreeNode 11 72 13 [3,1,6,12,8,9,11,5,0,2] [] [] t201485 = true := by
  decide +kernel
def t201484 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t201484_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,11,5,0,2] [12] [] t201484 = true := by
  decide +kernel
def t201483 : CertTree := (.advance 7 9 t216974)
theorem t201483_ok : checkTreeNode 11 72 13 [3,1,0,9,10,11,5,7,6,2] [] [] t201483 = true := by
  dsimp only [t201483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216974_ok]
  decide +kernel
def t201482 : CertTree := (.branch false t216971 [(2,t216972),(7,t216973)])
theorem t201482_ok : checkTreeNode 11 72 13 [3,1,0,10,9,7,5,0,6,2] [11] [] t201482 = true := by
  dsimp only [t201482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216971_ok,t216972_ok,t216973_ok]
  decide +kernel
def t201481 : CertTree := (.branch false t216968 [(3,t216969),(7,t216970)])
theorem t201481_ok : checkTreeNode 11 72 13 [3,1,10,0,9,7,5,0,6,2] [] [] t201481 = true := by
  dsimp only [t201481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216968_ok,t216969_ok,t216970_ok]
  decide +kernel
def t201480 : CertTree := (.branch false t216965 [(2,t216966),(7,t216967)])
theorem t201480_ok : checkTreeNode 11 72 13 [3,1,0,11,9,7,5,0,6,2] [10] [] t201480 = true := by
  dsimp only [t201480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216965_ok,t216966_ok,t216967_ok]
  decide +kernel
def t201479 : CertTree := (.branch false t216962 [(2,t216963),(7,t216964)])
theorem t201479_ok : checkTreeNode 11 72 13 [3,1,0,9,10,7,5,0,6,2] [11] [] t201479 = true := by
  dsimp only [t201479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216962_ok,t216963_ok,t216964_ok]
  decide +kernel
def t201478 : CertTree := (.branch false t216959 [(4,t216960),(7,t216961)])
theorem t201478_ok : checkTreeNode 11 72 13 [3,1,10,9,0,7,5,0,6,2] [] [] t201478 = true := by
  dsimp only [t201478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216959_ok,t216960_ok,t216961_ok]
  decide +kernel
def t201477 : CertTree := (.conflictDup 3 5 6 8)
theorem t201477_ok : checkTreeNode 11 72 13 [3,1,0,10,7,9,5,12,6,2] [11] [] t201477 = true := by
  decide +kernel
def t201476 : CertTree := (.conflictDup 0 3 4 6)
theorem t201476_ok : checkTreeNode 11 72 13 [3,1,12,10,7,9,5,0,6,2] [11] [] t201476 = true := by
  decide +kernel
def t201475 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201475_ok : checkTreeNode 11 72 13 [3,1,0,10,7,9,5,0,6,2] [12,11] [] t201475 = true := by
  decide +kernel
def t201474 : CertTree := (.conflictDup 3 5 7 9)
theorem t201474_ok : checkTreeNode 11 72 13 [3,1,0,11,7,9,5,12,6,2] [10] [] t201474 = true := by
  decide +kernel
def t201473 : CertTree := (.conflictDup 0 3 4 6)
theorem t201473_ok : checkTreeNode 11 72 13 [3,1,12,11,7,9,5,0,6,2] [10] [] t201473 = true := by
  decide +kernel
def t201472 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201472_ok : checkTreeNode 11 72 13 [3,1,0,11,7,9,5,0,6,2] [12,10] [] t201472 = true := by
  decide +kernel
def t201471 : CertTree := (.conflictDup 4 6 6 8)
theorem t201471_ok : checkTreeNode 11 72 13 [3,1,0,9,7,10,5,12,6,2] [11] [] t201471 = true := by
  decide +kernel
def t201470 : CertTree := (.conflictDup 1 4 4 7)
theorem t201470_ok : checkTreeNode 11 72 13 [3,1,12,9,7,10,5,0,6,2] [11] [] t201470 = true := by
  decide +kernel
def t201469 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201469_ok : checkTreeNode 11 72 13 [3,1,0,9,7,10,5,0,6,2] [12,11] [] t201469 = true := by
  decide +kernel
def t201468 : CertTree := (.conflictDup 1 4 7 10)
theorem t201468_ok : checkTreeNode 11 72 13 [3,1,10,9,7,0,5,12,6,2] [] [] t201468 = true := by
  decide +kernel
def t201467 : CertTree := (.conflictDup 2 4 4 6)
theorem t201467_ok : checkTreeNode 11 72 13 [3,1,10,9,7,12,5,0,6,2] [] [] t201467 = true := by
  decide +kernel
def t201466 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t201466_ok : checkTreeNode 11 72 13 [3,1,10,9,7,0,5,0,6,2] [12] [] t201466 = true := by
  decide +kernel
def t201465 : CertTree := (.conflictDup 4 6 7 10)
theorem t201465_ok : checkTreeNode 11 72 13 [3,1,9,0,7,12,5,11,6,2] [] [] t201465 = true := by
  decide +kernel
def t201464 : CertTree := (.conflictDup 3 5 7 10)
theorem t201464_ok : checkTreeNode 11 72 13 [3,1,9,12,7,0,5,11,6,2] [] [] t201464 = true := by
  decide +kernel
def t201463 : CertTree := (.dual 10000 [(294,p 0x3c731458a41852082102),(1471,p 0x1e398a2c420c2104),(588,p 0x1e318a24420c2104),(294,p 0x63182108),(882,p 0x318c)] [])
theorem t201463_ok : checkTreeNode 11 72 13 [3,1,9,0,7,0,5,11,6,2] [12] [] t201463 = true := by
  decide +kernel
def t201462 : CertTree := (.conflictDup 4 6 7 9)
theorem t201462_ok : checkTreeNode 11 72 13 [3,1,9,0,7,11,5,12,6,2] [] [] t201462 = true := by
  decide +kernel
def t201461 : CertTree := (.advance 0 3 t216958)
theorem t201461_ok : checkTreeNode 11 72 13 [3,1,9,12,7,11,5,0,6,2] [] [] t201461 = true := by
  dsimp only [t201461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216958_ok]
  decide +kernel
def t201460 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t201460_ok : checkTreeNode 11 72 13 [3,1,9,0,7,11,5,0,6,2] [12] [] t201460 = true := by
  decide +kernel
def t201459 : CertTree := (.conflictDup 2 4 7 10)
theorem t201459_ok : checkTreeNode 11 72 13 [3,1,9,11,7,0,5,12,6,2] [] [] t201459 = true := by
  decide +kernel
def t201458 : CertTree := (.conflictDup 0 4 4 7)
theorem t201458_ok : checkTreeNode 11 72 13 [3,1,9,11,7,12,5,0,6,2] [] [] t201458 = true := by
  decide +kernel
def t201457 : CertTree := (.dual 8 [(1,p 0x1521071e318a),(1,p 0x1121071e318a),(2,p 0x8420318c)] [])
theorem t201457_ok : checkTreeNode 11 72 13 [3,1,9,11,7,0,5,0,6,2] [12] [] t201457 = true := by
  decide +kernel
def t201456 : CertTree := (.conflictDup 3 5 7 9)
theorem t201456_ok : checkTreeNode 11 72 13 [3,1,0,11,7,10,5,12,6,2] [9] [] t201456 = true := by
  decide +kernel
def t201455 : CertTree := (.advance 1 3 t216957)
theorem t201455_ok : checkTreeNode 11 72 13 [3,1,12,11,7,10,5,0,6,2] [9] [] t201455 = true := by
  dsimp only [t201455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216957_ok]
  decide +kernel
def t201454 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201454_ok : checkTreeNode 11 72 13 [3,1,0,11,7,10,5,0,6,2] [12,9] [] t201454 = true := by
  decide +kernel
def t201453 : CertTree := (.conflictDup 4 6 7 9)
theorem t201453_ok : checkTreeNode 11 72 13 [3,1,0,10,7,11,5,12,6,2] [9] [] t201453 = true := by
  decide +kernel
def t201452 : CertTree := (.conflictDup 0 3 5 7)
theorem t201452_ok : checkTreeNode 11 72 13 [3,1,12,10,7,11,5,0,6,2] [9] [] t201452 = true := by
  decide +kernel
def t201451 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201451_ok : checkTreeNode 11 72 13 [3,1,0,10,7,11,5,0,6,2] [12,9] [] t201451 = true := by
  decide +kernel
def t201450 : CertTree := (.conflictDup 3 5 6 8)
theorem t201450_ok : checkTreeNode 11 72 13 [3,1,0,7,10,9,5,12,6,2] [11] [] t201450 = true := by
  decide +kernel
def t201449 : CertTree := (.conflictDup 2 4 4 6)
theorem t201449_ok : checkTreeNode 11 72 13 [3,1,12,7,10,9,5,0,6,2] [11] [] t201449 = true := by
  decide +kernel
def t201448 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201448_ok : checkTreeNode 11 72 13 [3,1,0,7,10,9,5,0,6,2] [12,11] [] t201448 = true := by
  decide +kernel
def t201447 : CertTree := (.conflictDup 4 6 7 10)
theorem t201447_ok : checkTreeNode 11 72 13 [3,1,0,7,11,9,5,12,6,2] [10] [] t201447 = true := by
  decide +kernel
def t201446 : CertTree := (.conflictDup 1 4 4 6)
theorem t201446_ok : checkTreeNode 11 72 13 [3,1,12,7,11,9,5,0,6,2] [10] [] t201446 = true := by
  decide +kernel
def t201445 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201445_ok : checkTreeNode 11 72 13 [3,1,0,7,11,9,5,0,6,2] [12,10] [] t201445 = true := by
  decide +kernel
def t201444 : CertTree := (.branch false t216955 [(2,t216956)])
theorem t201444_ok : checkTreeNode 11 72 13 [3,1,0,7,9,10,5,12,6,2] [11] [] t201444 = true := by
  dsimp only [t201444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216955_ok,t216956_ok]
  decide +kernel
def t201443 : CertTree := (.conflictDup 2 4 4 6)
theorem t201443_ok : checkTreeNode 11 72 13 [3,1,12,7,9,10,5,0,6,2] [11] [] t201443 = true := by
  decide +kernel
def t201442 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201442_ok : checkTreeNode 11 72 13 [3,1,0,7,9,10,5,0,6,2] [12,11] [] t201442 = true := by
  decide +kernel
def t201441 : CertTree := (.conflictDup 1 4 7 9)
theorem t201441_ok : checkTreeNode 11 72 13 [3,1,10,7,9,0,5,12,6,2] [] [] t201441 = true := by
  decide +kernel
def t201440 : CertTree := (.conflictDup 2 4 5 7)
theorem t201440_ok : checkTreeNode 11 72 13 [3,1,10,7,9,12,5,0,6,2] [] [] t201440 = true := by
  decide +kernel
def t201439 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t201439_ok : checkTreeNode 11 72 13 [3,1,10,7,9,0,5,0,6,2] [12] [] t201439 = true := by
  decide +kernel
def t201438 : CertTree := (.conflictDup 0 4 7 10)
theorem t201438_ok : checkTreeNode 11 72 13 [3,1,9,7,11,0,5,12,6,2] [] [] t201438 = true := by
  decide +kernel
def t201437 : CertTree := (.conflictDup 1 4 5 7)
theorem t201437_ok : checkTreeNode 11 72 13 [3,1,9,7,11,12,5,0,6,2] [] [] t201437 = true := by
  decide +kernel
def t201436 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t201436_ok : checkTreeNode 11 72 13 [3,1,9,7,11,0,5,0,6,2] [12] [] t201436 = true := by
  decide +kernel
def t175001 : CertTree := (.conflictDup 6 8 8 10)
theorem t175001_ok : checkTreeNode 11 72 12 [3,1,6,0,0,9,8,5,11,2] [] [] t175001 = true := by
  decide +kernel
def t175000 : CertTree := (.branch false t201511 [(3,t201512),(8,t201513)])
theorem t175000_ok : checkTreeNode 11 72 12 [3,1,6,0,11,9,8,5,0,2] [] [] t175000 = true := by
  dsimp only [t175000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201511_ok,t201512_ok,t201513_ok]
  decide +kernel
def t174999 : CertTree := (.conflictDup 2 4 5 7)
theorem t174999_ok : checkTreeNode 11 72 12 [3,1,6,11,0,9,8,5,0,2] [] [] t174999 = true := by
  decide +kernel
def t174998 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t174998_ok : checkTreeNode 11 72 12 [3,1,6,0,0,9,8,5,0,2] [11] [] t174998 = true := by
  decide +kernel
def t174997 : CertTree := (.conflictDup 6 8 8 10)
theorem t174997_ok : checkTreeNode 11 72 12 [3,1,6,0,9,0,8,5,11,2] [] [] t174997 = true := by
  decide +kernel
def t174996 : CertTree := (.branch false t201508 [(3,t201509),(8,t201510)])
theorem t174996_ok : checkTreeNode 11 72 12 [3,1,6,0,9,11,8,5,0,2] [] [] t174996 = true := by
  dsimp only [t174996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201508_ok,t201509_ok,t201510_ok]
  decide +kernel
def t174995 : CertTree := (.branch false t201505 [(5,t201506),(8,t201507)])
theorem t174995_ok : checkTreeNode 11 72 12 [3,1,6,11,9,0,8,5,0,2] [] [] t174995 = true := by
  dsimp only [t174995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201505_ok,t201506_ok,t201507_ok]
  decide +kernel
def t174994 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t174994_ok : checkTreeNode 11 72 12 [3,1,6,0,9,0,8,5,0,2] [11] [] t174994 = true := by
  decide +kernel
def t174993 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t174993_ok : checkTreeNode 11 72 12 [3,1,6,0,0,8,9,5,11,2] [] [] t174993 = true := by
  decide +kernel
def t174992 : CertTree := (.branch false t201502 [(3,t201503),(8,t201504)])
theorem t174992_ok : checkTreeNode 11 72 12 [3,1,6,0,11,8,9,5,0,2] [] [] t174992 = true := by
  dsimp only [t174992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201502_ok,t201503_ok,t201504_ok]
  decide +kernel
def t174991 : CertTree := (.conflictDup 2 4 5 7)
theorem t174991_ok : checkTreeNode 11 72 12 [3,1,6,11,0,8,9,5,0,2] [] [] t174991 = true := by
  decide +kernel
def t174990 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t174990_ok : checkTreeNode 11 72 12 [3,1,6,0,0,8,9,5,0,2] [11] [] t174990 = true := by
  decide +kernel
def t174989 : CertTree := (.branch false t201499 [(3,t201500),(6,t201501)])
theorem t174989_ok : checkTreeNode 11 72 12 [3,1,6,0,9,8,0,5,11,2] [] [] t174989 = true := by
  dsimp only [t174989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201499_ok,t201500_ok,t201501_ok]
  decide +kernel
def t174988 : CertTree := (.branch false t201496 [(3,t201497),(8,t201498)])
theorem t174988_ok : checkTreeNode 11 72 12 [3,1,6,0,9,8,11,5,0,2] [] [] t174988 = true := by
  dsimp only [t174988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201496_ok,t201497_ok,t201498_ok]
  decide +kernel
def t174987 : CertTree := (.conflictDup 2 4 4 6)
theorem t174987_ok : checkTreeNode 11 72 12 [3,1,6,11,9,8,0,5,0,2] [] [] t174987 = true := by
  decide +kernel
def t174986 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t174986_ok : checkTreeNode 11 72 12 [3,1,6,0,9,8,0,5,0,2] [11] [] t174986 = true := by
  decide +kernel
def t174985 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t174985_ok : checkTreeNode 11 72 12 [3,1,6,0,8,0,9,5,11,2] [] [] t174985 = true := by
  decide +kernel
def t174984 : CertTree := (.branch false t201493 [(3,t201494),(8,t201495)])
theorem t174984_ok : checkTreeNode 11 72 12 [3,1,6,0,8,11,9,5,0,2] [] [] t174984 = true := by
  dsimp only [t174984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201493_ok,t201494_ok,t201495_ok]
  decide +kernel
def t174983 : CertTree := (.branch false t201490 [(5,t201491),(8,t201492)])
theorem t174983_ok : checkTreeNode 11 72 12 [3,1,6,11,8,0,9,5,0,2] [] [] t174983 = true := by
  dsimp only [t174983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201490_ok,t201491_ok,t201492_ok]
  decide +kernel
def t174982 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t174982_ok : checkTreeNode 11 72 12 [3,1,6,0,8,0,9,5,0,2] [11] [] t174982 = true := by
  decide +kernel
def t174981 : CertTree := (.branch false t201487 [(3,t201488),(6,t201489)])
theorem t174981_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,0,5,11,2] [] [] t174981 = true := by
  dsimp only [t174981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201487_ok,t201488_ok,t201489_ok]
  decide +kernel
def t174980 : CertTree := (.branch false t201484 [(3,t201485),(8,t201486)])
theorem t174980_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,11,5,0,2] [] [] t174980 = true := by
  dsimp only [t174980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201484_ok,t201485_ok,t201486_ok]
  decide +kernel
def t174979 : CertTree := (.conflictDup 2 4 4 6)
theorem t174979_ok : checkTreeNode 11 72 12 [3,1,6,11,8,9,0,5,0,2] [] [] t174979 = true := by
  decide +kernel
def t174978 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t174978_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,0,5,0,2] [11] [] t174978 = true := by
  decide +kernel
def t174977 : CertTree := (.conflictDup 4 6 6 10)
theorem t174977_ok : checkTreeNode 11 72 12 [3,1,0,10,11,9,5,7,6,2] [] [] t174977 = true := by
  decide +kernel
def t174976 : CertTree := (.conflictDup 0 3 7 10)
theorem t174976_ok : checkTreeNode 11 72 12 [3,1,11,10,0,9,5,7,6,2] [] [] t174976 = true := by
  decide +kernel
def t174975 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174975_ok : checkTreeNode 11 72 12 [3,1,0,10,0,9,5,7,6,2] [11] [] t174975 = true := by
  decide +kernel
def t174974 : CertTree := (.conflictDup 4 6 6 10)
theorem t174974_ok : checkTreeNode 11 72 12 [3,1,0,10,9,11,5,7,6,2] [] [] t174974 = true := by
  decide +kernel
def t174973 : CertTree := (.conflictDup 0 3 7 10)
theorem t174973_ok : checkTreeNode 11 72 12 [3,1,11,10,9,0,5,7,6,2] [] [] t174973 = true := by
  decide +kernel
def t174972 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174972_ok : checkTreeNode 11 72 12 [3,1,0,10,9,0,5,7,6,2] [11] [] t174972 = true := by
  decide +kernel
def t174971 : CertTree := (.advance 6 8 t201483)
theorem t174971_ok : checkTreeNode 11 72 12 [3,1,0,9,10,11,5,7,6,2] [] [] t174971 = true := by
  dsimp only [t174971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201483_ok]
  decide +kernel
def t174970 : CertTree := (.conflictDup 0 3 7 10)
theorem t174970_ok : checkTreeNode 11 72 12 [3,1,11,9,10,0,5,7,6,2] [] [] t174970 = true := by
  decide +kernel
def t174969 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174969_ok : checkTreeNode 11 72 12 [3,1,0,9,10,0,5,7,6,2] [11] [] t174969 = true := by
  decide +kernel
def t174968 : CertTree := (.conflictDup 3 5 5 8)
theorem t174968_ok : checkTreeNode 11 72 12 [3,1,0,10,11,7,5,9,6,2] [] [] t174968 = true := by
  decide +kernel
def t174967 : CertTree := (.conflictDup 0 3 7 9)
theorem t174967_ok : checkTreeNode 11 72 12 [3,1,11,10,0,7,5,9,6,2] [] [] t174967 = true := by
  decide +kernel
def t174966 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174966_ok : checkTreeNode 11 72 12 [3,1,0,10,0,7,5,9,6,2] [11] [] t174966 = true := by
  decide +kernel
def t174965 : CertTree := (.conflictDup 3 5 7 10)
theorem t174965_ok : checkTreeNode 11 72 12 [3,1,0,10,9,7,5,11,6,2] [] [] t174965 = true := by
  decide +kernel
def t174964 : CertTree := (.conflictDup 1 3 5 7)
theorem t174964_ok : checkTreeNode 11 72 12 [3,1,11,10,9,7,5,0,6,2] [] [] t174964 = true := by
  decide +kernel
def t174963 : CertTree := (.advance 5 7 t201482)
theorem t174963_ok : checkTreeNode 11 72 12 [3,1,0,10,9,7,5,0,6,2] [11] [] t174963 = true := by
  dsimp only [t174963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201482_ok]
  decide +kernel
def t174962 : CertTree := (.advance 5 7 t201481)
theorem t174962_ok : checkTreeNode 11 72 12 [3,1,10,0,9,7,5,0,6,2] [] [] t174962 = true := by
  dsimp only [t174962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201481_ok]
  decide +kernel
def t174961 : CertTree := (.conflictDup 4 6 6 8)
theorem t174961_ok : checkTreeNode 11 72 12 [3,1,0,0,9,7,5,11,6,2] [10] [] t174961 = true := by
  decide +kernel
def t174960 : CertTree := (.advance 5 7 t201480)
theorem t174960_ok : checkTreeNode 11 72 12 [3,1,0,11,9,7,5,0,6,2] [10] [] t174960 = true := by
  dsimp only [t174960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201480_ok]
  decide +kernel
def t174959 : CertTree := (.conflictDup 1 3 5 7)
theorem t174959_ok : checkTreeNode 11 72 12 [3,1,11,0,9,7,5,0,6,2] [10] [] t174959 = true := by
  decide +kernel
def t174958 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174958_ok : checkTreeNode 11 72 12 [3,1,0,0,9,7,5,0,6,2] [11,10] [] t174958 = true := by
  decide +kernel
def t174957 : CertTree := (.conflictDup 4 6 7 10)
theorem t174957_ok : checkTreeNode 11 72 12 [3,1,0,9,11,7,5,10,6,2] [] [] t174957 = true := by
  decide +kernel
def t174956 : CertTree := (.conflictDup 1 4 6 9)
theorem t174956_ok : checkTreeNode 11 72 12 [3,1,11,9,0,7,5,10,6,2] [] [] t174956 = true := by
  decide +kernel
def t174955 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174955_ok : checkTreeNode 11 72 12 [3,1,0,9,0,7,5,10,6,2] [11] [] t174955 = true := by
  decide +kernel
def t174954 : CertTree := (.conflictDup 3 5 7 10)
theorem t174954_ok : checkTreeNode 11 72 12 [3,1,0,9,10,7,5,11,6,2] [] [] t174954 = true := by
  decide +kernel
def t174953 : CertTree := (.conflictDup 1 3 5 7)
theorem t174953_ok : checkTreeNode 11 72 12 [3,1,11,9,10,7,5,0,6,2] [] [] t174953 = true := by
  decide +kernel
def t174952 : CertTree := (.advance 5 7 t201479)
theorem t174952_ok : checkTreeNode 11 72 12 [3,1,0,9,10,7,5,0,6,2] [11] [] t174952 = true := by
  dsimp only [t174952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201479_ok]
  decide +kernel
def t174951 : CertTree := (.advance 5 7 t201478)
theorem t174951_ok : checkTreeNode 11 72 12 [3,1,10,9,0,7,5,0,6,2] [] [] t174951 = true := by
  dsimp only [t174951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201478_ok]
  decide +kernel
def t174950 : CertTree := (.conflictDup 3 5 7 9)
theorem t174950_ok : checkTreeNode 11 72 12 [3,1,0,10,7,9,5,11,6,2] [] [] t174950 = true := by
  decide +kernel
def t174949 : CertTree := (.conflictDup 2 4 4 7)
theorem t174949_ok : checkTreeNode 11 72 12 [3,1,11,10,7,9,5,0,6,2] [] [] t174949 = true := by
  decide +kernel
def t174948 : CertTree := (.branch false t201475 [(2,t201476),(7,t201477)])
theorem t174948_ok : checkTreeNode 11 72 12 [3,1,0,10,7,9,5,0,6,2] [11] [] t174948 = true := by
  dsimp only [t174948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201475_ok,t201476_ok,t201477_ok]
  decide +kernel
def t174947 : CertTree := (.conflictDup 4 6 6 8)
theorem t174947_ok : checkTreeNode 11 72 12 [3,1,0,0,7,9,5,11,6,2] [10] [] t174947 = true := by
  decide +kernel
def t174946 : CertTree := (.branch false t201472 [(2,t201473),(7,t201474)])
theorem t174946_ok : checkTreeNode 11 72 12 [3,1,0,11,7,9,5,0,6,2] [10] [] t174946 = true := by
  dsimp only [t174946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201472_ok,t201473_ok,t201474_ok]
  decide +kernel
def t174945 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t174945_ok : checkTreeNode 11 72 12 [3,1,11,0,7,9,5,0,6,2] [10] [] t174945 = true := by
  decide +kernel
def t174944 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174944_ok : checkTreeNode 11 72 12 [3,1,0,0,7,9,5,0,6,2] [11,10] [] t174944 = true := by
  decide +kernel
def t174943 : CertTree := (.conflictDup 4 6 7 9)
theorem t174943_ok : checkTreeNode 11 72 12 [3,1,0,9,7,10,5,11,6,2] [] [] t174943 = true := by
  decide +kernel
def t174942 : CertTree := (.conflictDup 0 3 5 7)
theorem t174942_ok : checkTreeNode 11 72 12 [3,1,11,9,7,10,5,0,6,2] [] [] t174942 = true := by
  decide +kernel
def t174941 : CertTree := (.branch false t201469 [(2,t201470),(7,t201471)])
theorem t174941_ok : checkTreeNode 11 72 12 [3,1,0,9,7,10,5,0,6,2] [11] [] t174941 = true := by
  dsimp only [t174941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201469_ok,t201470_ok,t201471_ok]
  decide +kernel
def t174940 : CertTree := (.branch false t201466 [(5,t201467),(7,t201468)])
theorem t174940_ok : checkTreeNode 11 72 12 [3,1,10,9,7,0,5,0,6,2] [] [] t174940 = true := by
  dsimp only [t174940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201466_ok,t201467_ok,t201468_ok]
  decide +kernel
def t174939 : CertTree := (.conflictDup 3 5 6 8)
theorem t174939_ok : checkTreeNode 11 72 12 [3,1,0,9,7,0,5,11,6,2] [10] [] t174939 = true := by
  decide +kernel
def t174938 : CertTree := (.conflictDup 3 5 5 7)
theorem t174938_ok : checkTreeNode 11 72 12 [3,1,0,9,7,11,5,0,6,2] [10] [] t174938 = true := by
  decide +kernel
def t174937 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t174937_ok : checkTreeNode 11 72 12 [3,1,11,9,7,0,5,0,6,2] [10] [] t174937 = true := by
  decide +kernel
def t174936 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174936_ok : checkTreeNode 11 72 12 [3,1,0,9,7,0,5,0,6,2] [11,10] [] t174936 = true := by
  decide +kernel
def t174935 : CertTree := (.branch false t201463 [(3,t201464),(5,t201465)])
theorem t174935_ok : checkTreeNode 11 72 12 [3,1,9,0,7,0,5,11,6,2] [] [] t174935 = true := by
  dsimp only [t174935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201463_ok,t201464_ok,t201465_ok]
  decide +kernel
def t174934 : CertTree := (.branch false t201460 [(3,t201461),(7,t201462)])
theorem t174934_ok : checkTreeNode 11 72 12 [3,1,9,0,7,11,5,0,6,2] [] [] t174934 = true := by
  dsimp only [t174934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201460_ok,t201461_ok,t201462_ok]
  decide +kernel
def t174933 : CertTree := (.branch false t201457 [(5,t201458),(7,t201459)])
theorem t174933_ok : checkTreeNode 11 72 12 [3,1,9,11,7,0,5,0,6,2] [] [] t174933 = true := by
  dsimp only [t174933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201457_ok,t201458_ok,t201459_ok]
  decide +kernel
def t174932 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t174932_ok : checkTreeNode 11 72 12 [3,1,9,0,7,0,5,0,6,2] [11] [] t174932 = true := by
  decide +kernel
def t174931 : CertTree := (.conflictDup 4 6 7 9)
theorem t174931_ok : checkTreeNode 11 72 12 [3,1,0,0,7,10,5,11,6,2] [9] [] t174931 = true := by
  decide +kernel
def t174930 : CertTree := (.branch false t201454 [(2,t201455),(7,t201456)])
theorem t174930_ok : checkTreeNode 11 72 12 [3,1,0,11,7,10,5,0,6,2] [9] [] t174930 = true := by
  dsimp only [t174930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201454_ok,t201455_ok,t201456_ok]
  decide +kernel
def t174929 : CertTree := (.conflictDup 0 3 5 7)
theorem t174929_ok : checkTreeNode 11 72 12 [3,1,11,0,7,10,5,0,6,2] [9] [] t174929 = true := by
  decide +kernel
def t174928 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174928_ok : checkTreeNode 11 72 12 [3,1,0,0,7,10,5,0,6,2] [11,9] [] t174928 = true := by
  decide +kernel
def t174927 : CertTree := (.conflictDup 3 5 7 9)
theorem t174927_ok : checkTreeNode 11 72 12 [3,1,0,10,7,0,5,11,6,2] [9] [] t174927 = true := by
  decide +kernel
def t174926 : CertTree := (.branch false t201451 [(2,t201452),(7,t201453)])
theorem t174926_ok : checkTreeNode 11 72 12 [3,1,0,10,7,11,5,0,6,2] [9] [] t174926 = true := by
  dsimp only [t174926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201451_ok,t201452_ok,t201453_ok]
  decide +kernel
def t174925 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t174925_ok : checkTreeNode 11 72 12 [3,1,11,10,7,0,5,0,6,2] [9] [] t174925 = true := by
  decide +kernel
def t174924 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174924_ok : checkTreeNode 11 72 12 [3,1,0,10,7,0,5,0,6,2] [11,9] [] t174924 = true := by
  decide +kernel
def t174923 : CertTree := (.conflictDup 3 5 7 10)
theorem t174923_ok : checkTreeNode 11 72 12 [3,1,0,7,11,9,5,10,6,2] [] [] t174923 = true := by
  decide +kernel
def t174922 : CertTree := (.conflictDup 2 4 7 10)
theorem t174922_ok : checkTreeNode 11 72 12 [3,1,11,7,0,9,5,10,6,2] [] [] t174922 = true := by
  decide +kernel
def t174921 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174921_ok : checkTreeNode 11 72 12 [3,1,0,7,0,9,5,10,6,2] [11] [] t174921 = true := by
  decide +kernel
def t174920 : CertTree := (.conflictDup 4 6 7 10)
theorem t174920_ok : checkTreeNode 11 72 12 [3,1,0,7,10,9,5,11,6,2] [] [] t174920 = true := by
  decide +kernel
def t174919 : CertTree := (.conflictDup 1 4 4 6)
theorem t174919_ok : checkTreeNode 11 72 12 [3,1,11,7,10,9,5,0,6,2] [] [] t174919 = true := by
  decide +kernel
def t174918 : CertTree := (.branch false t201448 [(2,t201449),(7,t201450)])
theorem t174918_ok : checkTreeNode 11 72 12 [3,1,0,7,10,9,5,0,6,2] [11] [] t174918 = true := by
  dsimp only [t174918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201448_ok,t201449_ok,t201450_ok]
  decide +kernel
def t174917 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174917_ok : checkTreeNode 11 72 12 [3,1,0,7,0,9,5,11,6,2] [10] [] t174917 = true := by
  decide +kernel
def t174916 : CertTree := (.branch false t201445 [(2,t201446),(7,t201447)])
theorem t174916_ok : checkTreeNode 11 72 12 [3,1,0,7,11,9,5,0,6,2] [10] [] t174916 = true := by
  dsimp only [t174916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201445_ok,t201446_ok,t201447_ok]
  decide +kernel
def t174915 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t174915_ok : checkTreeNode 11 72 12 [3,1,11,7,0,9,5,0,6,2] [10] [] t174915 = true := by
  decide +kernel
def t174914 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174914_ok : checkTreeNode 11 72 12 [3,1,0,7,0,9,5,0,6,2] [11,10] [] t174914 = true := by
  decide +kernel
def t174913 : CertTree := (.conflictDup 4 6 7 10)
theorem t174913_ok : checkTreeNode 11 72 12 [3,1,0,7,9,10,5,11,6,2] [] [] t174913 = true := by
  decide +kernel
def t174912 : CertTree := (.conflictDup 0 3 5 7)
theorem t174912_ok : checkTreeNode 11 72 12 [3,1,11,7,9,10,5,0,6,2] [] [] t174912 = true := by
  decide +kernel
def t174911 : CertTree := (.branch false t201442 [(2,t201443),(7,t201444)])
theorem t174911_ok : checkTreeNode 11 72 12 [3,1,0,7,9,10,5,0,6,2] [11] [] t174911 = true := by
  dsimp only [t174911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201442_ok,t201443_ok,t201444_ok]
  decide +kernel
def t174910 : CertTree := (.branch false t201439 [(5,t201440),(7,t201441)])
theorem t174910_ok : checkTreeNode 11 72 12 [3,1,10,7,9,0,5,0,6,2] [] [] t174910 = true := by
  dsimp only [t174910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201439_ok,t201440_ok,t201441_ok]
  decide +kernel
def t174909 : CertTree := (.conflictDup 3 5 6 8)
theorem t174909_ok : checkTreeNode 11 72 12 [3,1,0,7,9,0,5,11,6,2] [10] [] t174909 = true := by
  decide +kernel
def t174908 : CertTree := (.conflictDup 3 5 5 7)
theorem t174908_ok : checkTreeNode 11 72 12 [3,1,0,7,9,11,5,0,6,2] [10] [] t174908 = true := by
  decide +kernel
def t174907 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t174907_ok : checkTreeNode 11 72 12 [3,1,11,7,9,0,5,0,6,2] [10] [] t174907 = true := by
  decide +kernel
def t174906 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174906_ok : checkTreeNode 11 72 12 [3,1,0,7,9,0,5,0,6,2] [11,10] [] t174906 = true := by
  decide +kernel
def t174905 : CertTree := (.conflictDup 1 4 7 9)
theorem t174905_ok : checkTreeNode 11 72 12 [3,1,9,7,0,0,5,11,6,2] [] [] t174905 = true := by
  decide +kernel
def t174904 : CertTree := (.conflictDup 2 4 5 7)
theorem t174904_ok : checkTreeNode 11 72 12 [3,1,9,7,0,11,5,0,6,2] [] [] t174904 = true := by
  decide +kernel
def t174903 : CertTree := (.branch false t201436 [(5,t201437),(7,t201438)])
theorem t174903_ok : checkTreeNode 11 72 12 [3,1,9,7,11,0,5,0,6,2] [] [] t174903 = true := by
  dsimp only [t174903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201436_ok,t201437_ok,t201438_ok]
  decide +kernel
def t174902 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t174902_ok : checkTreeNode 11 72 12 [3,1,9,7,0,0,5,0,6,2] [11] [] t174902 = true := by
  decide +kernel
def t140352 : CertTree := (.branch false t174998 [(3,t174999),(4,t175000),(8,t175001)])
theorem t140352_ok : checkTreeNode 11 72 11 [3,1,6,0,0,9,8,5,0,2] [] [] t140352 = true := by
  dsimp only [t140352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174998_ok,t174999_ok,t175000_ok,t175001_ok]
  decide +kernel
def t140351 : CertTree := (.branch false t174994 [(3,t174995),(5,t174996),(8,t174997)])
theorem t140351_ok : checkTreeNode 11 72 11 [3,1,6,0,9,0,8,5,0,2] [] [] t140351 = true := by
  dsimp only [t140351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174994_ok,t174995_ok,t174996_ok,t174997_ok]
  decide +kernel
def t140350 : CertTree := (.branch false t174990 [(3,t174991),(4,t174992),(8,t174993)])
theorem t140350_ok : checkTreeNode 11 72 11 [3,1,6,0,0,8,9,5,0,2] [] [] t140350 = true := by
  dsimp only [t140350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174990_ok,t174991_ok,t174992_ok,t174993_ok]
  decide +kernel
def t140349 : CertTree := (.branch false t174986 [(3,t174987),(6,t174988),(8,t174989)])
theorem t140349_ok : checkTreeNode 11 72 11 [3,1,6,0,9,8,0,5,0,2] [] [] t140349 = true := by
  dsimp only [t140349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174986_ok,t174987_ok,t174988_ok,t174989_ok]
  decide +kernel
def t140348 : CertTree := (.branch false t174982 [(3,t174983),(5,t174984),(8,t174985)])
theorem t140348_ok : checkTreeNode 11 72 11 [3,1,6,0,8,0,9,5,0,2] [] [] t140348 = true := by
  dsimp only [t140348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174982_ok,t174983_ok,t174984_ok,t174985_ok]
  decide +kernel
def t140347 : CertTree := (.branch false t174978 [(3,t174979),(6,t174980),(8,t174981)])
theorem t140347_ok : checkTreeNode 11 72 11 [3,1,6,0,8,9,0,5,0,2] [] [] t140347 = true := by
  dsimp only [t140347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174978_ok,t174979_ok,t174980_ok,t174981_ok]
  decide +kernel
def t140346 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t140346_ok : checkTreeNode 11 72 11 [3,1,0,0,10,9,5,7,6,2] [] [] t140346 = true := by
  decide +kernel
def t140345 : CertTree := (.branch false t174975 [(2,t174976),(4,t174977)])
theorem t140345_ok : checkTreeNode 11 72 11 [3,1,0,10,0,9,5,7,6,2] [] [] t140345 = true := by
  dsimp only [t140345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174975_ok,t174976_ok,t174977_ok]
  decide +kernel
def t140344 : CertTree := (.conflictDup 0 3 5 7)
theorem t140344_ok : checkTreeNode 11 72 11 [3,1,10,0,0,9,5,7,6,2] [] [] t140344 = true := by
  decide +kernel
def t140343 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140343_ok : checkTreeNode 11 72 11 [3,1,0,0,0,9,5,7,6,2] [10] [] t140343 = true := by
  decide +kernel
def t140342 : CertTree := (.conflictDup 5 7 7 10)
theorem t140342_ok : checkTreeNode 11 72 11 [3,1,0,0,9,10,5,7,6,2] [] [] t140342 = true := by
  decide +kernel
def t140341 : CertTree := (.branch false t174972 [(2,t174973),(5,t174974)])
theorem t140341_ok : checkTreeNode 11 72 11 [3,1,0,10,9,0,5,7,6,2] [] [] t140341 = true := by
  dsimp only [t140341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174972_ok,t174973_ok,t174974_ok]
  decide +kernel
def t140340 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t140340_ok : checkTreeNode 11 72 11 [3,1,10,0,9,0,5,7,6,2] [] [] t140340 = true := by
  decide +kernel
def t140339 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140339_ok : checkTreeNode 11 72 11 [3,1,0,0,9,0,5,7,6,2] [10] [] t140339 = true := by
  decide +kernel
def t140338 : CertTree := (.conflictDup 5 7 7 10)
theorem t140338_ok : checkTreeNode 11 72 11 [3,1,0,9,0,10,5,7,6,2] [] [] t140338 = true := by
  decide +kernel
def t140337 : CertTree := (.branch false t174969 [(2,t174970),(5,t174971)])
theorem t140337_ok : checkTreeNode 11 72 11 [3,1,0,9,10,0,5,7,6,2] [] [] t140337 = true := by
  dsimp only [t140337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174969_ok,t174970_ok,t174971_ok]
  decide +kernel
def t140336 : CertTree := (.conflictDup 1 4 6 10)
theorem t140336_ok : checkTreeNode 11 72 11 [3,1,10,9,0,0,5,7,6,2] [] [] t140336 = true := by
  decide +kernel
def t140335 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140335_ok : checkTreeNode 11 72 11 [3,1,0,9,0,0,5,7,6,2] [10] [] t140335 = true := by
  decide +kernel
def t140334 : CertTree := (.conflictDup 4 6 7 10)
theorem t140334_ok : checkTreeNode 11 72 11 [3,1,0,0,10,7,5,9,6,2] [] [] t140334 = true := by
  decide +kernel
def t140333 : CertTree := (.branch false t174966 [(2,t174967),(4,t174968)])
theorem t140333_ok : checkTreeNode 11 72 11 [3,1,0,10,0,7,5,9,6,2] [] [] t140333 = true := by
  dsimp only [t140333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174966_ok,t174967_ok,t174968_ok]
  decide +kernel
def t140332 : CertTree := (.conflictDup 0 3 6 8)
theorem t140332_ok : checkTreeNode 11 72 11 [3,1,10,0,0,7,5,9,6,2] [] [] t140332 = true := by
  decide +kernel
def t140331 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140331_ok : checkTreeNode 11 72 11 [3,1,0,0,0,7,5,9,6,2] [10] [] t140331 = true := by
  decide +kernel
def t140330 : CertTree := (.conflictDup 4 6 7 9)
theorem t140330_ok : checkTreeNode 11 72 11 [3,1,0,0,9,7,5,10,6,2] [] [] t140330 = true := by
  decide +kernel
def t140329 : CertTree := (.branch false t174963 [(2,t174964),(7,t174965)])
theorem t140329_ok : checkTreeNode 11 72 11 [3,1,0,10,9,7,5,0,6,2] [] [] t140329 = true := by
  dsimp only [t140329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174963_ok,t174964_ok,t174965_ok]
  decide +kernel
def t140328 : CertTree := (.advance 1 3 t174962)
theorem t140328_ok : checkTreeNode 11 72 11 [3,1,10,0,9,7,5,0,6,2] [] [] t140328 = true := by
  dsimp only [t140328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174962_ok]
  decide +kernel
def t140327 : CertTree := (.branch false t174958 [(2,t174959),(3,t174960),(7,t174961)])
theorem t140327_ok : checkTreeNode 11 72 11 [3,1,0,0,9,7,5,0,6,2] [10] [] t140327 = true := by
  dsimp only [t140327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174958_ok,t174959_ok,t174960_ok,t174961_ok]
  decide +kernel
def t140326 : CertTree := (.branch false t174955 [(2,t174956),(4,t174957)])
theorem t140326_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,5,10,6,2] [] [] t140326 = true := by
  dsimp only [t140326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174955_ok,t174956_ok,t174957_ok]
  decide +kernel
def t140325 : CertTree := (.branch false t174952 [(2,t174953),(7,t174954)])
theorem t140325_ok : checkTreeNode 11 72 11 [3,1,0,9,10,7,5,0,6,2] [] [] t140325 = true := by
  dsimp only [t140325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174952_ok,t174953_ok,t174954_ok]
  decide +kernel
def t140324 : CertTree := (.advance 1 3 t174951)
theorem t140324_ok : checkTreeNode 11 72 11 [3,1,10,9,0,7,5,0,6,2] [] [] t140324 = true := by
  dsimp only [t140324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174951_ok]
  decide +kernel
def t140323 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t140323_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,5,0,6,2] [10] [] t140323 = true := by
  decide +kernel
def t140322 : CertTree := (.conflictDup 4 6 7 10)
theorem t140322_ok : checkTreeNode 11 72 11 [3,1,0,0,7,10,5,9,6,2] [] [] t140322 = true := by
  decide +kernel
def t140321 : CertTree := (.conflictDup 3 5 7 10)
theorem t140321_ok : checkTreeNode 11 72 11 [3,1,0,10,7,0,5,9,6,2] [] [] t140321 = true := by
  decide +kernel
def t140320 : CertTree := (.conflictDup 0 3 6 8)
theorem t140320_ok : checkTreeNode 11 72 11 [3,1,10,0,7,0,5,9,6,2] [] [] t140320 = true := by
  decide +kernel
def t140319 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t140319_ok : checkTreeNode 11 72 11 [3,1,0,0,7,0,5,9,6,2] [10] [] t140319 = true := by
  decide +kernel
def t140318 : CertTree := (.conflictDup 4 6 7 9)
theorem t140318_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,5,10,6,2] [] [] t140318 = true := by
  decide +kernel
def t140317 : CertTree := (.branch false t174948 [(2,t174949),(7,t174950)])
theorem t140317_ok : checkTreeNode 11 72 11 [3,1,0,10,7,9,5,0,6,2] [] [] t140317 = true := by
  dsimp only [t140317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174948_ok,t174949_ok,t174950_ok]
  decide +kernel
def t140316 : CertTree := (.conflictDup 0 3 5 7)
theorem t140316_ok : checkTreeNode 11 72 11 [3,1,10,0,7,9,5,0,6,2] [] [] t140316 = true := by
  decide +kernel
def t140315 : CertTree := (.branch false t174944 [(2,t174945),(3,t174946),(7,t174947)])
theorem t140315_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,5,0,6,2] [10] [] t140315 = true := by
  dsimp only [t140315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174944_ok,t174945_ok,t174946_ok,t174947_ok]
  decide +kernel
def t140314 : CertTree := (.conflictDup 3 5 7 9)
theorem t140314_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,5,10,6,2] [] [] t140314 = true := by
  decide +kernel
def t140313 : CertTree := (.branch false t174941 [(2,t174942),(7,t174943)])
theorem t140313_ok : checkTreeNode 11 72 11 [3,1,0,9,7,10,5,0,6,2] [] [] t140313 = true := by
  dsimp only [t140313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174941_ok,t174942_ok,t174943_ok]
  decide +kernel
def t140312 : CertTree := (.advance 1 3 t174940)
theorem t140312_ok : checkTreeNode 11 72 11 [3,1,10,9,7,0,5,0,6,2] [] [] t140312 = true := by
  dsimp only [t140312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174940_ok]
  decide +kernel
def t140311 : CertTree := (.branch false t174936 [(2,t174937),(5,t174938),(7,t174939)])
theorem t140311_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,5,0,6,2] [10] [] t140311 = true := by
  dsimp only [t140311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174936_ok,t174937_ok,t174938_ok,t174939_ok]
  decide +kernel
def t140310 : CertTree := (.branch false t174932 [(3,t174933),(5,t174934),(7,t174935)])
theorem t140310_ok : checkTreeNode 11 72 11 [3,1,9,0,7,0,5,0,6,2] [] [] t140310 = true := by
  dsimp only [t140310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174932_ok,t174933_ok,t174934_ok,t174935_ok]
  decide +kernel
def t140309 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t140309_ok : checkTreeNode 11 72 11 [3,1,0,0,7,0,5,10,6,2] [9] [] t140309 = true := by
  decide +kernel
def t140308 : CertTree := (.branch false t174928 [(2,t174929),(3,t174930),(7,t174931)])
theorem t140308_ok : checkTreeNode 11 72 11 [3,1,0,0,7,10,5,0,6,2] [9] [] t140308 = true := by
  dsimp only [t140308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174928_ok,t174929_ok,t174930_ok,t174931_ok]
  decide +kernel
def t140307 : CertTree := (.branch false t174924 [(2,t174925),(5,t174926),(7,t174927)])
theorem t140307_ok : checkTreeNode 11 72 11 [3,1,0,10,7,0,5,0,6,2] [9] [] t140307 = true := by
  dsimp only [t140307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174924_ok,t174925_ok,t174926_ok,t174927_ok]
  decide +kernel
def t140306 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t140306_ok : checkTreeNode 11 72 11 [3,1,10,0,7,0,5,0,6,2] [9] [] t140306 = true := by
  decide +kernel
def t140305 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140305_ok : checkTreeNode 11 72 11 [3,1,0,0,7,0,5,0,6,2] [10,9] [] t140305 = true := by
  decide +kernel
def t140304 : CertTree := (.conflictDup 5 7 7 9)
theorem t140304_ok : checkTreeNode 11 72 11 [3,1,0,7,0,10,5,9,6,2] [] [] t140304 = true := by
  decide +kernel
def t140303 : CertTree := (.conflictDup 3 5 7 10)
theorem t140303_ok : checkTreeNode 11 72 11 [3,1,0,7,10,0,5,9,6,2] [] [] t140303 = true := by
  decide +kernel
def t140302 : CertTree := (.conflictDup 2 4 7 10)
theorem t140302_ok : checkTreeNode 11 72 11 [3,1,10,7,0,0,5,9,6,2] [] [] t140302 = true := by
  decide +kernel
def t140301 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t140301_ok : checkTreeNode 11 72 11 [3,1,0,7,0,0,5,9,6,2] [10] [] t140301 = true := by
  decide +kernel
def t140300 : CertTree := (.branch false t174921 [(2,t174922),(4,t174923)])
theorem t140300_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,5,10,6,2] [] [] t140300 = true := by
  dsimp only [t140300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174921_ok,t174922_ok,t174923_ok]
  decide +kernel
def t140299 : CertTree := (.branch false t174918 [(2,t174919),(7,t174920)])
theorem t140299_ok : checkTreeNode 11 72 11 [3,1,0,7,10,9,5,0,6,2] [] [] t140299 = true := by
  dsimp only [t140299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174918_ok,t174919_ok,t174920_ok]
  decide +kernel
def t140298 : CertTree := (.conflictDup 0 3 5 7)
theorem t140298_ok : checkTreeNode 11 72 11 [3,1,10,7,0,9,5,0,6,2] [] [] t140298 = true := by
  decide +kernel
def t140297 : CertTree := (.branch false t174914 [(2,t174915),(4,t174916),(7,t174917)])
theorem t140297_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,5,0,6,2] [10] [] t140297 = true := by
  dsimp only [t140297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174914_ok,t174915_ok,t174916_ok,t174917_ok]
  decide +kernel
def t140296 : CertTree := (.conflictDup 3 5 7 9)
theorem t140296_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,5,10,6,2] [] [] t140296 = true := by
  decide +kernel
def t140295 : CertTree := (.branch false t174911 [(2,t174912),(7,t174913)])
theorem t140295_ok : checkTreeNode 11 72 11 [3,1,0,7,9,10,5,0,6,2] [] [] t140295 = true := by
  dsimp only [t140295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174911_ok,t174912_ok,t174913_ok]
  decide +kernel
def t140294 : CertTree := (.advance 1 3 t174910)
theorem t140294_ok : checkTreeNode 11 72 11 [3,1,10,7,9,0,5,0,6,2] [] [] t140294 = true := by
  dsimp only [t140294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174910_ok]
  decide +kernel
def t140293 : CertTree := (.branch false t174906 [(2,t174907),(5,t174908),(7,t174909)])
theorem t140293_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,5,0,6,2] [10] [] t140293 = true := by
  dsimp only [t140293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174906_ok,t174907_ok,t174908_ok,t174909_ok]
  decide +kernel
def t140292 : CertTree := (.branch false t174902 [(4,t174903),(5,t174904),(7,t174905)])
theorem t140292_ok : checkTreeNode 11 72 11 [3,1,9,7,0,0,5,0,6,2] [] [] t140292 = true := by
  dsimp only [t140292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174902_ok,t174903_ok,t174904_ok,t174905_ok]
  decide +kernel
def t101156 : CertTree := (.dual 8 [(1,p 0x79a58a41842082102),(1,p 0x1e6922106),(2,p 0x1a294a)] [])
theorem t101156_ok : checkTreeNode 11 72 10 [3,1,6,0,0,0,8,5,9,2] [] [] t101156 = true := by
  decide +kernel
def t101155 : CertTree := (.advance 0 3 t140352)
theorem t101155_ok : checkTreeNode 11 72 10 [3,1,6,0,0,9,8,5,0,2] [] [] t101155 = true := by
  dsimp only [t101155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140352_ok]
  decide +kernel
def t101154 : CertTree := (.advance 0 3 t140351)
theorem t101154_ok : checkTreeNode 11 72 10 [3,1,6,0,9,0,8,5,0,2] [] [] t101154 = true := by
  dsimp only [t101154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140351_ok]
  decide +kernel
def t101153 : CertTree := (.dual 2 [(1,p 0x29291a294a),(1,p 0x1a294a)] [])
theorem t101153_ok : checkTreeNode 11 72 10 [3,1,6,9,0,0,8,5,0,2] [] [] t101153 = true := by
  decide +kernel
def t101152 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t101152_ok : checkTreeNode 11 72 10 [3,1,6,0,0,0,8,5,0,2] [9] [] t101152 = true := by
  decide +kernel
def t101151 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t101151_ok : checkTreeNode 11 72 10 [3,1,6,0,0,8,0,5,9,2] [] [] t101151 = true := by
  decide +kernel
def t101150 : CertTree := (.advance 0 3 t140350)
theorem t101150_ok : checkTreeNode 11 72 10 [3,1,6,0,0,8,9,5,0,2] [] [] t101150 = true := by
  dsimp only [t101150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140350_ok]
  decide +kernel
def t101149 : CertTree := (.advance 0 3 t140349)
theorem t101149_ok : checkTreeNode 11 72 10 [3,1,6,0,9,8,0,5,0,2] [] [] t101149 = true := by
  dsimp only [t101149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140349_ok]
  decide +kernel
def t101148 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t101148_ok : checkTreeNode 11 72 10 [3,1,6,9,0,8,0,5,0,2] [] [] t101148 = true := by
  decide +kernel
def t101147 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t101147_ok : checkTreeNode 11 72 10 [3,1,6,0,0,8,0,5,0,2] [9] [] t101147 = true := by
  decide +kernel
def t101146 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t101146_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,0,5,9,2] [] [] t101146 = true := by
  decide +kernel
def t101145 : CertTree := (.advance 0 3 t140348)
theorem t101145_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,9,5,0,2] [] [] t101145 = true := by
  dsimp only [t101145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140348_ok]
  decide +kernel
def t101144 : CertTree := (.advance 0 3 t140347)
theorem t101144_ok : checkTreeNode 11 72 10 [3,1,6,0,8,9,0,5,0,2] [] [] t101144 = true := by
  dsimp only [t101144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140347_ok]
  decide +kernel
def t101143 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x318c)] [])
theorem t101143_ok : checkTreeNode 11 72 10 [3,1,6,9,8,0,0,5,0,2] [] [] t101143 = true := by
  decide +kernel
def t101142 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101142_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,0,5,0,2] [9] [] t101142 = true := by
  decide +kernel
def t101141 : CertTree := (.branch false t140343 [(2,t140344),(3,t140345),(4,t140346)])
theorem t101141_ok : checkTreeNode 11 72 10 [3,1,0,0,0,9,5,7,6,2] [] [] t101141 = true := by
  dsimp only [t101141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140343_ok,t140344_ok,t140345_ok,t140346_ok]
  decide +kernel
def t101140 : CertTree := (.branch false t140339 [(2,t140340),(3,t140341),(5,t140342)])
theorem t101140_ok : checkTreeNode 11 72 10 [3,1,0,0,9,0,5,7,6,2] [] [] t101140 = true := by
  dsimp only [t101140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140339_ok,t140340_ok,t140341_ok,t140342_ok]
  decide +kernel
def t101139 : CertTree := (.branch false t140335 [(2,t140336),(4,t140337),(5,t140338)])
theorem t101139_ok : checkTreeNode 11 72 10 [3,1,0,9,0,0,5,7,6,2] [] [] t101139 = true := by
  dsimp only [t101139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140335_ok,t140336_ok,t140337_ok,t140338_ok]
  decide +kernel
def t101138 : CertTree := (.conflictDup 0 3 7 9)
theorem t101138_ok : checkTreeNode 11 72 10 [3,1,9,0,0,0,5,7,6,2] [] [] t101138 = true := by
  decide +kernel
def t101137 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t101137_ok : checkTreeNode 11 72 10 [3,1,0,0,0,0,5,7,6,2] [9] [] t101137 = true := by
  decide +kernel
def t101136 : CertTree := (.branch false t140331 [(2,t140332),(3,t140333),(4,t140334)])
theorem t101136_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,5,9,6,2] [] [] t101136 = true := by
  dsimp only [t101136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140331_ok,t140332_ok,t140333_ok,t140334_ok]
  decide +kernel
def t101135 : CertTree := (.branch false t140327 [(2,t140328),(3,t140329),(7,t140330)])
theorem t101135_ok : checkTreeNode 11 72 10 [3,1,0,0,9,7,5,0,6,2] [] [] t101135 = true := by
  dsimp only [t101135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140327_ok,t140328_ok,t140329_ok,t140330_ok]
  decide +kernel
def t101134 : CertTree := (.branch false t140323 [(2,t140324),(4,t140325),(7,t140326)])
theorem t101134_ok : checkTreeNode 11 72 10 [3,1,0,9,0,7,5,0,6,2] [] [] t101134 = true := by
  dsimp only [t101134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140323_ok,t140324_ok,t140325_ok,t140326_ok]
  decide +kernel
def t101133 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t101133_ok : checkTreeNode 11 72 10 [3,1,9,0,0,7,5,0,6,2] [] [] t101133 = true := by
  decide +kernel
def t101132 : CertTree := (.dual 9999 [(833,p 0x54a41c4a0c3cd24418820c2),(2500,p 0x21081a48e18c4),(834,p 0x2108162108)] [])
theorem t101132_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,5,0,6,2] [9] [] t101132 = true := by
  decide +kernel
def t101131 : CertTree := (.branch false t140319 [(2,t140320),(3,t140321),(5,t140322)])
theorem t101131_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,5,9,6,2] [] [] t101131 = true := by
  dsimp only [t101131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140319_ok,t140320_ok,t140321_ok,t140322_ok]
  decide +kernel
def t101130 : CertTree := (.branch false t140315 [(2,t140316),(3,t140317),(7,t140318)])
theorem t101130_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,5,0,6,2] [] [] t101130 = true := by
  dsimp only [t101130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140315_ok,t140316_ok,t140317_ok,t140318_ok]
  decide +kernel
def t101129 : CertTree := (.branch false t140311 [(2,t140312),(5,t140313),(7,t140314)])
theorem t101129_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,5,0,6,2] [] [] t101129 = true := by
  dsimp only [t101129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140311_ok,t140312_ok,t140313_ok,t140314_ok]
  decide +kernel
def t101128 : CertTree := (.advance 1 3 t140310)
theorem t101128_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,5,0,6,2] [] [] t101128 = true := by
  dsimp only [t101128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140310_ok]
  decide +kernel
def t101127 : CertTree := (.branch false t140305 [(2,t140306),(3,t140307),(5,t140308),(7,t140309)])
theorem t101127_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,5,0,6,2] [9] [] t101127 = true := by
  dsimp only [t101127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140305_ok,t140306_ok,t140307_ok,t140308_ok,t140309_ok]
  decide +kernel
def t101126 : CertTree := (.branch false t140301 [(2,t140302),(4,t140303),(5,t140304)])
theorem t101126_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,5,9,6,2] [] [] t101126 = true := by
  dsimp only [t101126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140301_ok,t140302_ok,t140303_ok,t140304_ok]
  decide +kernel
def t101125 : CertTree := (.branch false t140297 [(2,t140298),(4,t140299),(7,t140300)])
theorem t101125_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,5,0,6,2] [] [] t101125 = true := by
  dsimp only [t101125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140297_ok,t140298_ok,t140299_ok,t140300_ok]
  decide +kernel
def t101124 : CertTree := (.branch false t140293 [(2,t140294),(5,t140295),(7,t140296)])
theorem t101124_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,5,0,6,2] [] [] t101124 = true := by
  dsimp only [t101124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140293_ok,t140294_ok,t140295_ok,t140296_ok]
  decide +kernel
def t101123 : CertTree := (.advance 1 3 t140292)
theorem t101123_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,5,0,6,2] [] [] t101123 = true := by
  dsimp only [t101123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140292_ok]
  decide +kernel
def t101122 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t101122_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,5,0,6,2] [9] [] t101122 = true := by
  decide +kernel
def t62419 : CertTree := (.conflictDup 0 3 8 10)
theorem t62419_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,0,5,8,2] [] [] t62419 = true := by
  decide +kernel
def t62418 : CertTree := (.branch false t101152 [(3,t101153),(4,t101154),(5,t101155),(8,t101156)])
theorem t62418_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,8,5,0,2] [] [] t62418 = true := by
  dsimp only [t62418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101152_ok,t101153_ok,t101154_ok,t101155_ok,t101156_ok]
  decide +kernel
def t62417 : CertTree := (.branch false t101147 [(3,t101148),(4,t101149),(6,t101150),(8,t101151)])
theorem t62417_ok : checkTreeNode 11 72 9 [3,1,6,0,0,8,0,5,0,2] [] [] t62417 = true := by
  dsimp only [t62417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101147_ok,t101148_ok,t101149_ok,t101150_ok,t101151_ok]
  decide +kernel
def t62416 : CertTree := (.branch false t101142 [(3,t101143),(5,t101144),(6,t101145),(8,t101146)])
theorem t62416_ok : checkTreeNode 11 72 9 [3,1,6,0,8,0,0,5,0,2] [] [] t62416 = true := by
  dsimp only [t62416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101142_ok,t101143_ok,t101144_ok,t101145_ok,t101146_ok]
  decide +kernel
def t62415 : CertTree := (.dual 4 [(1,p 0x1529282279a2948),(1,p 0x79a294a)] [])
theorem t62415_ok : checkTreeNode 11 72 9 [3,1,6,8,0,0,0,5,0,2] [] [] t62415 = true := by
  decide +kernel
def t62414 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t62414_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,0,5,0,2] [8] [] t62414 = true := by
  decide +kernel
def t62413 : CertTree := (.branch false t101137 [(2,t101138),(3,t101139),(4,t101140),(5,t101141)])
theorem t62413_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,5,7,6,2] [] [] t62413 = true := by
  dsimp only [t62413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101137_ok,t101138_ok,t101139_ok,t101140_ok,t101141_ok]
  decide +kernel
def t62412 : CertTree := (.branch false t101132 [(2,t101133),(3,t101134),(4,t101135),(7,t101136)])
theorem t62412_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,5,0,6,2] [] [] t62412 = true := by
  dsimp only [t62412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101132_ok,t101133_ok,t101134_ok,t101135_ok,t101136_ok]
  decide +kernel
def t62411 : CertTree := (.branch false t101127 [(2,t101128),(3,t101129),(5,t101130),(7,t101131)])
theorem t62411_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,5,0,6,2] [] [] t62411 = true := by
  dsimp only [t62411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101127_ok,t101128_ok,t101129_ok,t101130_ok,t101131_ok]
  decide +kernel
def t62410 : CertTree := (.branch false t101122 [(2,t101123),(4,t101124),(5,t101125),(7,t101126)])
theorem t62410_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,5,0,6,2] [] [] t62410 = true := by
  dsimp only [t62410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101122_ok,t101123_ok,t101124_ok,t101125_ok,t101126_ok]
  decide +kernel
def t31871 : CertTree := (.branch false t62414 [(3,t62415),(4,t62416),(5,t62417),(6,t62418),(8,t62419)])
theorem t31871_ok : checkTreeNode 11 72 8 [3,1,6,0,0,0,0,5,0,2] [] [] t31871 = true := by
  dsimp only [t31871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62414_ok,t62415_ok,t62416_ok,t62417_ok,t62418_ok,t62419_ok]
  decide +kernel
def t31870 : CertTree := (.advance 8 10 t62413)
theorem t31870_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,5,7,6,2] [] [] t31870 = true := by
  dsimp only [t31870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62413_ok]
  decide +kernel
def t31869 : CertTree := (.advance 8 10 t62412)
theorem t31869_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,5,0,6,2] [] [] t31869 = true := by
  dsimp only [t31869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62412_ok]
  decide +kernel
def t31868 : CertTree := (.advance 8 10 t62411)
theorem t31868_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,5,0,6,2] [] [] t31868 = true := by
  dsimp only [t31868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62411_ok]
  decide +kernel
def t31867 : CertTree := (.advance 8 10 t62410)
theorem t31867_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,5,0,6,2] [] [] t31867 = true := by
  dsimp only [t31867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62410_ok]
  decide +kernel
def t31866 : CertTree := (.conflictDup 1 3 8 10)
theorem t31866_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,5,0,6,2] [] [] t31866 = true := by
  decide +kernel
def t31865 : CertTree := (.dual 10 [(1,p 0xa9483913cd2c418820c2),(1,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t31865_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,5,0,6,2] [7] [] t31865 = true := by
  decide +kernel
def t13345 : CertTree := (.advance 1 3 t31871)
theorem t13345_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,0,5,0,2] [] [] t13345 = true := by
  dsimp only [t13345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31871_ok]
  decide +kernel
def t13344 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t13344_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,5,0,2] [6] [] t13344 = true := by
  decide +kernel
def t13343 : CertTree := (.branch false t31865 [(2,t31866),(3,t31867),(4,t31868),(5,t31869),(7,t31870)])
theorem t13343_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,5,0,6,2] [] [] t13343 = true := by
  dsimp only [t13343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31865_ok,t31866_ok,t31867_ok,t31868_ok,t31869_ok,t31870_ok]
  decide +kernel
end Pure11L72
