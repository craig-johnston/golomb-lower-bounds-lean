import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228341 : CertTree := (.conflictDup 3 6 7 10)
theorem t228341_ok : checkTreeNode 11 72 16 [3,2,9,15,1,6,13,10,8,4] [] [] t228341 = true := by
  decide +kernel
def t228340 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228340_ok : checkTreeNode 11 72 16 [3,2,9,0,1,6,13,10,8,4] [15] [] t228340 = true := by
  decide +kernel
def t225504 : CertTree := (.conflictDup 2 5 7 10)
theorem t225504_ok : checkTreeNode 11 72 15 [3,2,14,10,1,6,9,13,8,4] [] [] t225504 = true := by
  decide +kernel
def t225503 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225503_ok : checkTreeNode 11 72 15 [3,2,0,10,1,6,9,13,8,4] [14] [] t225503 = true := by
  decide +kernel
def t225502 : CertTree := (.conflictDup 1 4 7 10)
theorem t225502_ok : checkTreeNode 11 72 15 [3,2,14,9,1,6,11,13,8,4] [] [] t225502 = true := by
  decide +kernel
def t225501 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225501_ok : checkTreeNode 11 72 15 [3,2,0,9,1,6,11,13,8,4] [14] [] t225501 = true := by
  decide +kernel
def t225500 : CertTree := (.branch false t228340 [(3,t228341)])
theorem t225500_ok : checkTreeNode 11 72 15 [3,2,9,0,1,6,13,10,8,4] [] [] t225500 = true := by
  dsimp only [t225500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228340_ok,t228341_ok]
  decide +kernel
def t225499 : CertTree := (.conflictDup 3 5 8 10)
theorem t225499_ok : checkTreeNode 11 72 15 [3,2,8,14,1,6,12,9,11,4] [] [] t225499 = true := by
  decide +kernel
def t225498 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225498_ok : checkTreeNode 11 72 15 [3,2,8,0,1,6,12,9,11,4] [14] [] t225498 = true := by
  decide +kernel
def t225497 : CertTree := (.conflictDup 1 5 7 10)
theorem t225497_ok : checkTreeNode 11 72 15 [3,2,8,14,1,6,11,9,12,4] [] [] t225497 = true := by
  decide +kernel
def t225496 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225496_ok : checkTreeNode 11 72 15 [3,2,8,0,1,6,11,9,12,4] [14] [] t225496 = true := by
  decide +kernel
def t225495 : CertTree := (.conflictDup 0 4 7 10)
theorem t225495_ok : checkTreeNode 11 72 15 [3,2,14,6,1,10,9,13,8,4] [] [] t225495 = true := by
  decide +kernel
def t225494 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225494_ok : checkTreeNode 11 72 15 [3,2,0,6,1,10,9,13,8,4] [14] [] t225494 = true := by
  decide +kernel
def t219591 : CertTree := (.branch false t225503 [(2,t225504)])
theorem t219591_ok : checkTreeNode 11 72 14 [3,2,0,10,1,6,9,13,8,4] [] [] t219591 = true := by
  dsimp only [t219591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225503_ok,t225504_ok]
  decide +kernel
def t219590 : CertTree := (.conflictDup 1 3 5 7)
theorem t219590_ok : checkTreeNode 11 72 14 [3,2,13,10,1,6,9,0,8,4] [] [] t219590 = true := by
  decide +kernel
def t219589 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219589_ok : checkTreeNode 11 72 14 [3,2,0,10,1,6,9,0,8,4] [13] [] t219589 = true := by
  decide +kernel
def t219588 : CertTree := (.conflictDup 5 7 7 9)
theorem t219588_ok : checkTreeNode 11 72 14 [3,2,0,9,1,6,13,11,8,4] [] [] t219588 = true := by
  decide +kernel
def t219587 : CertTree := (.conflictDup 2 5 7 10)
theorem t219587_ok : checkTreeNode 11 72 14 [3,2,13,9,1,6,0,11,8,4] [] [] t219587 = true := by
  decide +kernel
def t219586 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t219586_ok : checkTreeNode 11 72 14 [3,2,0,9,1,6,0,11,8,4] [13] [] t219586 = true := by
  decide +kernel
def t219585 : CertTree := (.branch false t225501 [(2,t225502)])
theorem t219585_ok : checkTreeNode 11 72 14 [3,2,0,9,1,6,11,13,8,4] [] [] t219585 = true := by
  dsimp only [t219585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225501_ok,t225502_ok]
  decide +kernel
def t219584 : CertTree := (.conflictDup 0 3 4 7)
theorem t219584_ok : checkTreeNode 11 72 14 [3,2,13,9,1,6,11,0,8,4] [] [] t219584 = true := by
  decide +kernel
def t219583 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219583_ok : checkTreeNode 11 72 14 [3,2,0,9,1,6,11,0,8,4] [13] [] t219583 = true := by
  decide +kernel
def t219582 : CertTree := (.advance 0 3 t225500)
theorem t219582_ok : checkTreeNode 11 72 14 [3,2,9,0,1,6,13,10,8,4] [] [] t219582 = true := by
  dsimp only [t219582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225500_ok]
  decide +kernel
def t219581 : CertTree := (.conflictDup 2 4 7 10)
theorem t219581_ok : checkTreeNode 11 72 14 [3,2,9,13,1,6,0,10,8,4] [] [] t219581 = true := by
  decide +kernel
def t219580 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t219580_ok : checkTreeNode 11 72 14 [3,2,9,0,1,6,0,10,8,4] [13] [] t219580 = true := by
  decide +kernel
def t219579 : CertTree := (.branch false t225498 [(3,t225499)])
theorem t219579_ok : checkTreeNode 11 72 14 [3,2,8,0,1,6,12,9,11,4] [] [] t219579 = true := by
  dsimp only [t219579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225498_ok,t225499_ok]
  decide +kernel
def t219578 : CertTree := (.branch false t225496 [(3,t225497)])
theorem t219578_ok : checkTreeNode 11 72 14 [3,2,8,0,1,6,11,9,12,4] [] [] t219578 = true := by
  dsimp only [t219578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225496_ok,t225497_ok]
  decide +kernel
def t219577 : CertTree := (.branch false t225494 [(2,t225495)])
theorem t219577_ok : checkTreeNode 11 72 14 [3,2,0,6,1,10,9,13,8,4] [] [] t219577 = true := by
  dsimp only [t219577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225494_ok,t225495_ok]
  decide +kernel
def t219576 : CertTree := (.conflictDup 2 4 5 7)
theorem t219576_ok : checkTreeNode 11 72 14 [3,2,13,6,1,10,9,0,8,4] [] [] t219576 = true := by
  decide +kernel
def t219575 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219575_ok : checkTreeNode 11 72 14 [3,2,0,6,1,10,9,0,8,4] [13] [] t219575 = true := by
  decide +kernel
def t206460 : CertTree := (.branch false t219589 [(2,t219590),(7,t219591)])
theorem t206460_ok : checkTreeNode 11 72 13 [3,2,0,10,1,6,9,0,8,4] [] [] t206460 = true := by
  dsimp only [t206460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219589_ok,t219590_ok,t219591_ok]
  decide +kernel
def t206459 : CertTree := (.branch false t219586 [(2,t219587),(6,t219588)])
theorem t206459_ok : checkTreeNode 11 72 13 [3,2,0,9,1,6,0,11,8,4] [] [] t206459 = true := by
  dsimp only [t206459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219586_ok,t219587_ok,t219588_ok]
  decide +kernel
def t206458 : CertTree := (.branch false t219583 [(2,t219584),(7,t219585)])
theorem t206458_ok : checkTreeNode 11 72 13 [3,2,0,9,1,6,11,0,8,4] [] [] t206458 = true := by
  dsimp only [t206458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219583_ok,t219584_ok,t219585_ok]
  decide +kernel
def t206457 : CertTree := (.branch false t219580 [(3,t219581),(6,t219582)])
theorem t206457_ok : checkTreeNode 11 72 13 [3,2,9,0,1,6,0,10,8,4] [] [] t206457 = true := by
  dsimp only [t206457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219580_ok,t219581_ok,t219582_ok]
  decide +kernel
def t206456 : CertTree := (.conflictDup 5 7 8 10)
theorem t206456_ok : checkTreeNode 11 72 13 [3,2,9,0,1,6,10,8,12,4] [] [] t206456 = true := by
  decide +kernel
def t206455 : CertTree := (.conflictDup 1 5 5 8)
theorem t206455_ok : checkTreeNode 11 72 13 [3,2,9,12,1,6,10,8,0,4] [] [] t206455 = true := by
  decide +kernel
def t206454 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206454_ok : checkTreeNode 11 72 13 [3,2,9,0,1,6,10,8,0,4] [12] [] t206454 = true := by
  decide +kernel
def t206453 : CertTree := (.conflictDup 3 7 7 10)
theorem t206453_ok : checkTreeNode 11 72 13 [3,2,0,10,1,6,8,12,9,4] [] [] t206453 = true := by
  decide +kernel
def t206452 : CertTree := (.conflictDup 1 3 5 7)
theorem t206452_ok : checkTreeNode 11 72 13 [3,2,12,10,1,6,8,0,9,4] [] [] t206452 = true := by
  decide +kernel
def t206451 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206451_ok : checkTreeNode 11 72 13 [3,2,0,10,1,6,8,0,9,4] [12] [] t206451 = true := by
  decide +kernel
def t206450 : CertTree := (.advance 0 3 t219579)
theorem t206450_ok : checkTreeNode 11 72 13 [3,2,8,0,1,6,12,9,11,4] [] [] t206450 = true := by
  dsimp only [t206450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219579_ok]
  decide +kernel
def t206449 : CertTree := (.conflictDup 2 4 7 9)
theorem t206449_ok : checkTreeNode 11 72 13 [3,2,8,12,1,6,0,9,11,4] [] [] t206449 = true := by
  decide +kernel
def t206448 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206448_ok : checkTreeNode 11 72 13 [3,2,8,0,1,6,0,9,11,4] [12] [] t206448 = true := by
  decide +kernel
def t206447 : CertTree := (.advance 0 3 t219578)
theorem t206447_ok : checkTreeNode 11 72 13 [3,2,8,0,1,6,11,9,12,4] [] [] t206447 = true := by
  dsimp only [t206447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219578_ok]
  decide +kernel
def t206446 : CertTree := (.conflictDup 2 4 6 8)
theorem t206446_ok : checkTreeNode 11 72 13 [3,2,8,12,1,6,11,9,0,4] [] [] t206446 = true := by
  decide +kernel
def t206445 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206445_ok : checkTreeNode 11 72 13 [3,2,8,0,1,6,11,9,0,4] [12] [] t206445 = true := by
  decide +kernel
def t206444 : CertTree := (.branch false t219575 [(2,t219576),(7,t219577)])
theorem t206444_ok : checkTreeNode 11 72 13 [3,2,0,6,1,10,9,0,8,4] [] [] t206444 = true := by
  dsimp only [t206444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219575_ok,t219576_ok,t219577_ok]
  decide +kernel
def t206443 : CertTree := (.conflictDup 3 7 7 10)
theorem t206443_ok : checkTreeNode 11 72 13 [3,2,0,6,1,10,8,12,9,4] [] [] t206443 = true := by
  decide +kernel
def t206442 : CertTree := (.conflictDup 2 4 5 7)
theorem t206442_ok : checkTreeNode 11 72 13 [3,2,12,6,1,10,8,0,9,4] [] [] t206442 = true := by
  decide +kernel
def t206441 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206441_ok : checkTreeNode 11 72 13 [3,2,0,6,1,10,8,0,9,4] [12] [] t206441 = true := by
  decide +kernel
def t206440 : CertTree := (.conflictDup 4 6 8 10)
theorem t206440_ok : checkTreeNode 11 72 13 [3,2,6,0,1,12,10,7,9,4] [] [] t206440 = true := by
  decide +kernel
def t206439 : CertTree := (.conflictDup 3 5 8 10)
theorem t206439_ok : checkTreeNode 11 72 13 [3,2,6,12,1,0,10,7,9,4] [] [] t206439 = true := by
  decide +kernel
def t206438 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206438_ok : checkTreeNode 11 72 13 [3,2,6,0,1,0,10,7,9,4] [12] [] t206438 = true := by
  decide +kernel
def t206437 : CertTree := (.conflictDup 5 7 7 10)
theorem t206437_ok : checkTreeNode 11 72 13 [3,2,6,0,1,12,9,7,10,4] [] [] t206437 = true := by
  decide +kernel
def t206436 : CertTree := (.conflictDup 1 5 7 10)
theorem t206436_ok : checkTreeNode 11 72 13 [3,2,6,12,1,0,9,7,10,4] [] [] t206436 = true := by
  decide +kernel
def t206435 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206435_ok : checkTreeNode 11 72 13 [3,2,6,0,1,0,9,7,10,4] [12] [] t206435 = true := by
  decide +kernel
def t206434 : CertTree := (.conflictDup 4 6 8 10)
theorem t206434_ok : checkTreeNode 11 72 13 [3,2,6,0,1,12,7,10,9,4] [] [] t206434 = true := by
  decide +kernel
def t206433 : CertTree := (.conflictDup 3 5 8 10)
theorem t206433_ok : checkTreeNode 11 72 13 [3,2,6,12,1,0,7,10,9,4] [] [] t206433 = true := by
  decide +kernel
def t206432 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206432_ok : checkTreeNode 11 72 13 [3,2,6,0,1,0,7,10,9,4] [12] [] t206432 = true := by
  decide +kernel
def t206431 : CertTree := (.conflictDup 5 7 7 9)
theorem t206431_ok : checkTreeNode 11 72 13 [3,2,6,0,1,12,7,9,10,4] [] [] t206431 = true := by
  decide +kernel
def t206430 : CertTree := (.conflictDup 0 4 7 10)
theorem t206430_ok : checkTreeNode 11 72 13 [3,2,6,12,1,0,7,9,10,4] [] [] t206430 = true := by
  decide +kernel
def t206429 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206429_ok : checkTreeNode 11 72 13 [3,2,6,0,1,0,7,9,10,4] [12] [] t206429 = true := by
  decide +kernel
def t181757 : CertTree := (.conflictDup 3 5 8 10)
theorem t181757_ok : checkTreeNode 11 72 12 [3,2,0,11,1,6,9,10,8,4] [] [] t181757 = true := by
  decide +kernel
def t181756 : CertTree := (.conflictDup 0 3 4 7)
theorem t181756_ok : checkTreeNode 11 72 12 [3,2,11,0,1,6,9,10,8,4] [] [] t181756 = true := by
  decide +kernel
def t181755 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t181755_ok : checkTreeNode 11 72 12 [3,2,0,0,1,6,9,10,8,4] [11] [] t181755 = true := by
  decide +kernel
def t181754 : CertTree := (.advance 8 10 t206460)
theorem t181754_ok : checkTreeNode 11 72 12 [3,2,0,10,1,6,9,0,8,4] [] [] t181754 = true := by
  dsimp only [t181754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206460_ok]
  decide +kernel
def t181753 : CertTree := (.advance 8 10 t206459)
theorem t181753_ok : checkTreeNode 11 72 12 [3,2,0,9,1,6,0,11,8,4] [] [] t181753 = true := by
  dsimp only [t181753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206459_ok]
  decide +kernel
def t181752 : CertTree := (.advance 8 10 t206458)
theorem t181752_ok : checkTreeNode 11 72 12 [3,2,0,9,1,6,11,0,8,4] [] [] t181752 = true := by
  dsimp only [t181752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206458_ok]
  decide +kernel
def t181751 : CertTree := (.conflictDup 0 3 3 6)
theorem t181751_ok : checkTreeNode 11 72 12 [3,2,11,9,1,6,0,0,8,4] [] [] t181751 = true := by
  decide +kernel
def t181750 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t181750_ok : checkTreeNode 11 72 12 [3,2,0,9,1,6,0,0,8,4] [11] [] t181750 = true := by
  decide +kernel
def t181749 : CertTree := (.advance 8 10 t206457)
theorem t181749_ok : checkTreeNode 11 72 12 [3,2,9,0,1,6,0,10,8,4] [] [] t181749 = true := by
  dsimp only [t181749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206457_ok]
  decide +kernel
def t181748 : CertTree := (.conflictDup 5 7 7 9)
theorem t181748_ok : checkTreeNode 11 72 12 [3,2,10,0,1,6,11,8,9,4] [] [] t181748 = true := by
  decide +kernel
def t181747 : CertTree := (.conflictDup 2 4 7 10)
theorem t181747_ok : checkTreeNode 11 72 12 [3,2,10,11,1,6,0,8,9,4] [] [] t181747 = true := by
  decide +kernel
def t181746 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t181746_ok : checkTreeNode 11 72 12 [3,2,10,0,1,6,0,8,9,4] [11] [] t181746 = true := by
  decide +kernel
def t181745 : CertTree := (.conflictDup 3 6 7 9)
theorem t181745_ok : checkTreeNode 11 72 12 [3,2,0,11,1,6,9,8,10,4] [] [] t181745 = true := by
  decide +kernel
def t181744 : CertTree := (.conflictDup 0 3 4 7)
theorem t181744_ok : checkTreeNode 11 72 12 [3,2,11,0,1,6,9,8,10,4] [] [] t181744 = true := by
  decide +kernel
def t181743 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t181743_ok : checkTreeNode 11 72 12 [3,2,0,0,1,6,9,8,10,4] [11] [] t181743 = true := by
  decide +kernel
def t181742 : CertTree := (.branch false t206454 [(3,t206455),(8,t206456)])
theorem t181742_ok : checkTreeNode 11 72 12 [3,2,9,0,1,6,10,8,0,4] [] [] t181742 = true := by
  dsimp only [t181742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206454_ok,t206455_ok,t206456_ok]
  decide +kernel
def t181741 : CertTree := (.conflictDup 3 6 6 8)
theorem t181741_ok : checkTreeNode 11 72 12 [3,2,0,11,1,6,8,10,9,4] [] [] t181741 = true := by
  decide +kernel
def t181740 : CertTree := (.conflictDup 1 3 8 10)
theorem t181740_ok : checkTreeNode 11 72 12 [3,2,11,0,1,6,8,10,9,4] [] [] t181740 = true := by
  decide +kernel
def t181739 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t181739_ok : checkTreeNode 11 72 12 [3,2,0,0,1,6,8,10,9,4] [11] [] t181739 = true := by
  decide +kernel
def t181738 : CertTree := (.branch false t206451 [(2,t206452),(7,t206453)])
theorem t181738_ok : checkTreeNode 11 72 12 [3,2,0,10,1,6,8,0,9,4] [] [] t181738 = true := by
  dsimp only [t181738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206451_ok,t206452_ok,t206453_ok]
  decide +kernel
def t181737 : CertTree := (.branch false t206448 [(3,t206449),(6,t206450)])
theorem t181737_ok : checkTreeNode 11 72 12 [3,2,8,0,1,6,0,9,11,4] [] [] t181737 = true := by
  dsimp only [t181737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206448_ok,t206449_ok,t206450_ok]
  decide +kernel
def t181736 : CertTree := (.branch false t206445 [(3,t206446),(8,t206447)])
theorem t181736_ok : checkTreeNode 11 72 12 [3,2,8,0,1,6,11,9,0,4] [] [] t181736 = true := by
  dsimp only [t181736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206445_ok,t206446_ok,t206447_ok]
  decide +kernel
def t181735 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t181735_ok : checkTreeNode 11 72 12 [3,2,8,11,1,6,0,9,0,4] [] [] t181735 = true := by
  decide +kernel
def t181734 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t181734_ok : checkTreeNode 11 72 12 [3,2,8,0,1,6,0,9,0,4] [11] [] t181734 = true := by
  decide +kernel
def t181733 : CertTree := (.conflictDup 4 6 8 10)
theorem t181733_ok : checkTreeNode 11 72 12 [3,2,0,6,1,11,10,9,8,4] [] [] t181733 = true := by
  decide +kernel
def t181732 : CertTree := (.conflictDup 2 4 7 9)
theorem t181732_ok : checkTreeNode 11 72 12 [3,2,11,6,1,0,10,9,8,4] [] [] t181732 = true := by
  decide +kernel
def t181731 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181731_ok : checkTreeNode 11 72 12 [3,2,0,6,1,0,10,9,8,4] [11] [] t181731 = true := by
  decide +kernel
def t181730 : CertTree := (.conflictDup 4 6 8 10)
theorem t181730_ok : checkTreeNode 11 72 12 [3,2,0,6,1,11,9,10,8,4] [] [] t181730 = true := by
  decide +kernel
def t181729 : CertTree := (.conflictDup 0 4 7 10)
theorem t181729_ok : checkTreeNode 11 72 12 [3,2,11,6,1,0,9,10,8,4] [] [] t181729 = true := by
  decide +kernel
def t181728 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181728_ok : checkTreeNode 11 72 12 [3,2,0,6,1,0,9,10,8,4] [11] [] t181728 = true := by
  decide +kernel
def t181727 : CertTree := (.advance 8 10 t206444)
theorem t181727_ok : checkTreeNode 11 72 12 [3,2,0,6,1,10,9,0,8,4] [] [] t181727 = true := by
  dsimp only [t181727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206444_ok]
  decide +kernel
def t181726 : CertTree := (.conflictDup 5 7 7 10)
theorem t181726_ok : checkTreeNode 11 72 12 [3,2,0,6,1,11,10,8,9,4] [] [] t181726 = true := by
  decide +kernel
def t181725 : CertTree := (.conflictDup 1 3 8 10)
theorem t181725_ok : checkTreeNode 11 72 12 [3,2,11,6,1,0,10,8,9,4] [] [] t181725 = true := by
  decide +kernel
def t181724 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181724_ok : checkTreeNode 11 72 12 [3,2,0,6,1,0,10,8,9,4] [11] [] t181724 = true := by
  decide +kernel
def t181723 : CertTree := (.conflictDup 3 6 7 9)
theorem t181723_ok : checkTreeNode 11 72 12 [3,2,0,6,1,11,9,8,10,4] [] [] t181723 = true := by
  decide +kernel
def t181722 : CertTree := (.conflictDup 0 4 7 10)
theorem t181722_ok : checkTreeNode 11 72 12 [3,2,11,6,1,0,9,8,10,4] [] [] t181722 = true := by
  decide +kernel
def t181721 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181721_ok : checkTreeNode 11 72 12 [3,2,0,6,1,0,9,8,10,4] [11] [] t181721 = true := by
  decide +kernel
def t181720 : CertTree := (.conflictDup 5 7 7 9)
theorem t181720_ok : checkTreeNode 11 72 12 [3,2,0,6,1,11,8,10,9,4] [] [] t181720 = true := by
  decide +kernel
def t181719 : CertTree := (.conflictDup 1 3 8 10)
theorem t181719_ok : checkTreeNode 11 72 12 [3,2,11,6,1,0,8,10,9,4] [] [] t181719 = true := by
  decide +kernel
def t181718 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181718_ok : checkTreeNode 11 72 12 [3,2,0,6,1,0,8,10,9,4] [11] [] t181718 = true := by
  decide +kernel
def t181717 : CertTree := (.branch false t206441 [(2,t206442),(7,t206443)])
theorem t181717_ok : checkTreeNode 11 72 12 [3,2,0,6,1,10,8,0,9,4] [] [] t181717 = true := by
  dsimp only [t181717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206441_ok,t206442_ok,t206443_ok]
  decide +kernel
def t181716 : CertTree := (.conflictDup 5 7 7 9)
theorem t181716_ok : checkTreeNode 11 72 12 [3,2,0,6,1,11,8,9,10,4] [] [] t181716 = true := by
  decide +kernel
def t181715 : CertTree := (.conflictDup 0 5 7 10)
theorem t181715_ok : checkTreeNode 11 72 12 [3,2,11,6,1,0,8,9,10,4] [] [] t181715 = true := by
  decide +kernel
def t181714 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181714_ok : checkTreeNode 11 72 12 [3,2,0,6,1,0,8,9,10,4] [11] [] t181714 = true := by
  decide +kernel
def t181713 : CertTree := (.branch false t206438 [(3,t206439),(5,t206440)])
theorem t181713_ok : checkTreeNode 11 72 12 [3,2,6,0,1,0,10,7,9,4] [] [] t181713 = true := by
  dsimp only [t181713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206438_ok,t206439_ok,t206440_ok]
  decide +kernel
def t181712 : CertTree := (.branch false t206435 [(3,t206436),(5,t206437)])
theorem t181712_ok : checkTreeNode 11 72 12 [3,2,6,0,1,0,9,7,10,4] [] [] t181712 = true := by
  dsimp only [t181712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206435_ok,t206436_ok,t206437_ok]
  decide +kernel
def t181711 : CertTree := (.branch false t206432 [(3,t206433),(5,t206434)])
theorem t181711_ok : checkTreeNode 11 72 12 [3,2,6,0,1,0,7,10,9,4] [] [] t181711 = true := by
  dsimp only [t181711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206432_ok,t206433_ok,t206434_ok]
  decide +kernel
def t181710 : CertTree := (.branch false t206429 [(3,t206430),(5,t206431)])
theorem t181710_ok : checkTreeNode 11 72 12 [3,2,6,0,1,0,7,9,10,4] [] [] t181710 = true := by
  dsimp only [t181710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206429_ok,t206430_ok,t206431_ok]
  decide +kernel
def t148396 : CertTree := (.conflictDup 4 7 7 9)
theorem t148396_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,10,9,8,4] [] [] t148396 = true := by
  decide +kernel
def t148395 : CertTree := (.conflictDup 3 6 7 9)
theorem t148395_ok : checkTreeNode 11 72 11 [3,2,0,10,1,6,0,9,8,4] [] [] t148395 = true := by
  decide +kernel
def t148394 : CertTree := (.conflictDup 1 3 8 10)
theorem t148394_ok : checkTreeNode 11 72 11 [3,2,10,0,1,6,0,9,8,4] [] [] t148394 = true := by
  decide +kernel
def t148393 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148393_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,0,9,8,4] [10] [] t148393 = true := by
  decide +kernel
def t148392 : CertTree := (.branch false t181755 [(2,t181756),(3,t181757)])
theorem t148392_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,9,10,8,4] [] [] t148392 = true := by
  dsimp only [t148392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181755_ok,t181756_ok,t181757_ok]
  decide +kernel
def t148391 : CertTree := (.advance 3 5 t181754)
theorem t148391_ok : checkTreeNode 11 72 11 [3,2,0,10,1,6,9,0,8,4] [] [] t148391 = true := by
  dsimp only [t148391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181754_ok]
  decide +kernel
def t148390 : CertTree := (.conflictDup 1 3 8 10)
theorem t148390_ok : checkTreeNode 11 72 11 [3,2,10,0,1,6,9,0,8,4] [] [] t148390 = true := by
  decide +kernel
def t148389 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t148389_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,9,0,8,4] [10] [] t148389 = true := by
  decide +kernel
def t148388 : CertTree := (.branch false t181750 [(2,t181751),(6,t181752),(7,t181753)])
theorem t148388_ok : checkTreeNode 11 72 11 [3,2,0,9,1,6,0,0,8,4] [] [] t148388 = true := by
  dsimp only [t148388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181750_ok,t181751_ok,t181752_ok,t181753_ok]
  decide +kernel
def t148387 : CertTree := (.advance 1 3 t181749)
theorem t148387_ok : checkTreeNode 11 72 11 [3,2,9,0,1,6,0,10,8,4] [] [] t148387 = true := by
  dsimp only [t148387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181749_ok]
  decide +kernel
def t148386 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t148386_ok : checkTreeNode 11 72 11 [3,2,9,0,1,6,10,0,8,4] [] [] t148386 = true := by
  decide +kernel
def t148385 : CertTree := (.conflictDup 1 3 3 5)
theorem t148385_ok : checkTreeNode 11 72 11 [3,2,9,10,1,6,0,0,8,4] [] [] t148385 = true := by
  decide +kernel
def t148384 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t148384_ok : checkTreeNode 11 72 11 [3,2,9,0,1,6,0,0,8,4] [10] [] t148384 = true := by
  decide +kernel
def t148383 : CertTree := (.conflictDup 4 7 7 9)
theorem t148383_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,10,8,9,4] [] [] t148383 = true := by
  decide +kernel
def t148382 : CertTree := (.conflictDup 3 6 7 9)
theorem t148382_ok : checkTreeNode 11 72 11 [3,2,0,10,1,6,0,8,9,4] [] [] t148382 = true := by
  decide +kernel
def t148381 : CertTree := (.branch false t181746 [(3,t181747),(6,t181748)])
theorem t148381_ok : checkTreeNode 11 72 11 [3,2,10,0,1,6,0,8,9,4] [] [] t148381 = true := by
  dsimp only [t148381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181746_ok,t181747_ok,t181748_ok]
  decide +kernel
def t148380 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148380_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,0,8,9,4] [10] [] t148380 = true := by
  decide +kernel
def t148379 : CertTree := (.branch false t181743 [(2,t181744),(3,t181745)])
theorem t148379_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,9,8,10,4] [] [] t148379 = true := by
  dsimp only [t148379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181743_ok,t181744_ok,t181745_ok]
  decide +kernel
def t148378 : CertTree := (.conflictDup 3 6 6 8)
theorem t148378_ok : checkTreeNode 11 72 11 [3,2,0,10,1,6,9,8,0,4] [] [] t148378 = true := by
  decide +kernel
def t148377 : CertTree := (.conflictDup 0 3 5 7)
theorem t148377_ok : checkTreeNode 11 72 11 [3,2,10,0,1,6,9,8,0,4] [] [] t148377 = true := by
  decide +kernel
def t148376 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t148376_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,9,8,0,4] [10] [] t148376 = true := by
  decide +kernel
def t148375 : CertTree := (.conflictDup 0 3 8 10)
theorem t148375_ok : checkTreeNode 11 72 11 [3,2,9,0,1,6,0,8,10,4] [] [] t148375 = true := by
  decide +kernel
def t148374 : CertTree := (.advance 1 3 t181742)
theorem t148374_ok : checkTreeNode 11 72 11 [3,2,9,0,1,6,10,8,0,4] [] [] t148374 = true := by
  dsimp only [t148374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181742_ok]
  decide +kernel
def t148373 : CertTree := (.conflictDup 1 3 3 5)
theorem t148373_ok : checkTreeNode 11 72 11 [3,2,9,10,1,6,0,8,0,4] [] [] t148373 = true := by
  decide +kernel
def t148372 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148372_ok : checkTreeNode 11 72 11 [3,2,9,0,1,6,0,8,0,4] [10] [] t148372 = true := by
  decide +kernel
def t148371 : CertTree := (.branch false t181739 [(2,t181740),(3,t181741)])
theorem t148371_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,8,10,9,4] [] [] t148371 = true := by
  dsimp only [t148371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181739_ok,t181740_ok,t181741_ok]
  decide +kernel
def t148370 : CertTree := (.advance 3 5 t181738)
theorem t148370_ok : checkTreeNode 11 72 11 [3,2,0,10,1,6,8,0,9,4] [] [] t148370 = true := by
  dsimp only [t148370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181738_ok]
  decide +kernel
def t148369 : CertTree := (.conflictDup 0 3 4 7)
theorem t148369_ok : checkTreeNode 11 72 11 [3,2,10,0,1,6,8,0,9,4] [] [] t148369 = true := by
  decide +kernel
def t148368 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t148368_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,8,0,9,4] [10] [] t148368 = true := by
  decide +kernel
def t148367 : CertTree := (.conflictDup 5 7 8 10)
theorem t148367_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,8,9,10,4] [] [] t148367 = true := by
  decide +kernel
def t148366 : CertTree := (.conflictDup 3 6 6 8)
theorem t148366_ok : checkTreeNode 11 72 11 [3,2,0,10,1,6,8,9,0,4] [] [] t148366 = true := by
  decide +kernel
def t148365 : CertTree := (.conflictDup 0 3 4 7)
theorem t148365_ok : checkTreeNode 11 72 11 [3,2,10,0,1,6,8,9,0,4] [] [] t148365 = true := by
  decide +kernel
def t148364 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t148364_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,8,9,0,4] [10] [] t148364 = true := by
  decide +kernel
def t148363 : CertTree := (.branch false t181734 [(3,t181735),(6,t181736),(8,t181737)])
theorem t148363_ok : checkTreeNode 11 72 11 [3,2,8,0,1,6,0,9,0,4] [] [] t148363 = true := by
  dsimp only [t148363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181734_ok,t181735_ok,t181736_ok,t181737_ok]
  decide +kernel
def t148362 : CertTree := (.branch false t181731 [(2,t181732),(5,t181733)])
theorem t148362_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,10,9,8,4] [] [] t148362 = true := by
  dsimp only [t148362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181731_ok,t181732_ok,t181733_ok]
  decide +kernel
def t148361 : CertTree := (.conflictDup 3 6 7 9)
theorem t148361_ok : checkTreeNode 11 72 11 [3,2,0,6,1,10,0,9,8,4] [] [] t148361 = true := by
  decide +kernel
def t148360 : CertTree := (.conflictDup 1 3 8 10)
theorem t148360_ok : checkTreeNode 11 72 11 [3,2,10,6,1,0,0,9,8,4] [] [] t148360 = true := by
  decide +kernel
def t148359 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148359_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,0,9,8,4] [10] [] t148359 = true := by
  decide +kernel
def t148358 : CertTree := (.branch false t181728 [(2,t181729),(5,t181730)])
theorem t148358_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,9,10,8,4] [] [] t148358 = true := by
  dsimp only [t148358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181728_ok,t181729_ok,t181730_ok]
  decide +kernel
def t148357 : CertTree := (.advance 4 6 t181727)
theorem t148357_ok : checkTreeNode 11 72 11 [3,2,0,6,1,10,9,0,8,4] [] [] t148357 = true := by
  dsimp only [t148357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181727_ok]
  decide +kernel
def t148356 : CertTree := (.conflictDup 1 3 8 10)
theorem t148356_ok : checkTreeNode 11 72 11 [3,2,10,6,1,0,9,0,8,4] [] [] t148356 = true := by
  decide +kernel
def t148355 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t148355_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,9,0,8,4] [10] [] t148355 = true := by
  decide +kernel
def t148354 : CertTree := (.branch false t181724 [(2,t181725),(5,t181726)])
theorem t148354_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,10,8,9,4] [] [] t148354 = true := by
  dsimp only [t148354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181724_ok,t181725_ok,t181726_ok]
  decide +kernel
def t148353 : CertTree := (.conflictDup 3 6 7 9)
theorem t148353_ok : checkTreeNode 11 72 11 [3,2,0,6,1,10,0,8,9,4] [] [] t148353 = true := by
  decide +kernel
def t148352 : CertTree := (.conflictDup 0 4 7 10)
theorem t148352_ok : checkTreeNode 11 72 11 [3,2,10,6,1,0,0,8,9,4] [] [] t148352 = true := by
  decide +kernel
def t148351 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148351_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,0,8,9,4] [10] [] t148351 = true := by
  decide +kernel
def t148350 : CertTree := (.branch false t181721 [(2,t181722),(5,t181723)])
theorem t148350_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,9,8,10,4] [] [] t148350 = true := by
  dsimp only [t148350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181721_ok,t181722_ok,t181723_ok]
  decide +kernel
def t148349 : CertTree := (.conflictDup 3 6 6 8)
theorem t148349_ok : checkTreeNode 11 72 11 [3,2,0,6,1,10,9,8,0,4] [] [] t148349 = true := by
  decide +kernel
def t148348 : CertTree := (.conflictDup 2 5 6 8)
theorem t148348_ok : checkTreeNode 11 72 11 [3,2,10,6,1,0,9,8,0,4] [] [] t148348 = true := by
  decide +kernel
def t148347 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148347_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,9,8,0,4] [10] [] t148347 = true := by
  decide +kernel
def t148346 : CertTree := (.branch false t181718 [(2,t181719),(5,t181720)])
theorem t148346_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,8,10,9,4] [] [] t148346 = true := by
  dsimp only [t148346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181718_ok,t181719_ok,t181720_ok]
  decide +kernel
def t148345 : CertTree := (.advance 4 6 t181717)
theorem t148345_ok : checkTreeNode 11 72 11 [3,2,0,6,1,10,8,0,9,4] [] [] t148345 = true := by
  dsimp only [t148345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181717_ok]
  decide +kernel
def t148344 : CertTree := (.dual 10003 [(556,p 0x2a520e4483143988),(1111,p 0x1525071e398a)] [])
theorem t148344_ok : checkTreeNode 11 72 11 [3,2,10,6,1,0,8,0,9,4] [] [] t148344 = true := by
  decide +kernel
def t148343 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t148343_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,8,0,9,4] [10] [] t148343 = true := by
  decide +kernel
def t148342 : CertTree := (.branch false t181714 [(2,t181715),(5,t181716)])
theorem t148342_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,8,9,10,4] [] [] t148342 = true := by
  dsimp only [t148342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181714_ok,t181715_ok,t181716_ok]
  decide +kernel
def t148341 : CertTree := (.conflictDup 3 6 6 8)
theorem t148341_ok : checkTreeNode 11 72 11 [3,2,0,6,1,10,8,9,0,4] [] [] t148341 = true := by
  decide +kernel
def t148340 : CertTree := (.conflictDup 2 5 6 8)
theorem t148340_ok : checkTreeNode 11 72 11 [3,2,10,6,1,0,8,9,0,4] [] [] t148340 = true := by
  decide +kernel
def t148339 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148339_ok : checkTreeNode 11 72 11 [3,2,0,6,1,0,8,9,0,4] [10] [] t148339 = true := by
  decide +kernel
def t148338 : CertTree := (.advance 0 3 t181713)
theorem t148338_ok : checkTreeNode 11 72 11 [3,2,6,0,1,0,10,7,9,4] [] [] t148338 = true := by
  dsimp only [t148338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181713_ok]
  decide +kernel
def t148337 : CertTree := (.conflictDup 0 3 4 6)
theorem t148337_ok : checkTreeNode 11 72 11 [3,2,6,0,1,10,0,7,9,4] [] [] t148337 = true := by
  decide +kernel
def t148336 : CertTree := (.conflictDup 2 4 7 9)
theorem t148336_ok : checkTreeNode 11 72 11 [3,2,6,10,1,0,0,7,9,4] [] [] t148336 = true := by
  decide +kernel
def t148335 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t148335_ok : checkTreeNode 11 72 11 [3,2,6,0,1,0,0,7,9,4] [10] [] t148335 = true := by
  decide +kernel
def t148334 : CertTree := (.advance 0 3 t181712)
theorem t148334_ok : checkTreeNode 11 72 11 [3,2,6,0,1,0,9,7,10,4] [] [] t148334 = true := by
  dsimp only [t148334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181712_ok]
  decide +kernel
def t148333 : CertTree := (.conflictDup 0 3 4 6)
theorem t148333_ok : checkTreeNode 11 72 11 [3,2,6,0,1,10,9,7,0,4] [] [] t148333 = true := by
  decide +kernel
def t148332 : CertTree := (.conflictDup 2 4 6 8)
theorem t148332_ok : checkTreeNode 11 72 11 [3,2,6,10,1,0,9,7,0,4] [] [] t148332 = true := by
  decide +kernel
def t148331 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148331_ok : checkTreeNode 11 72 11 [3,2,6,0,1,0,9,7,0,4] [10] [] t148331 = true := by
  decide +kernel
def t148330 : CertTree := (.advance 0 3 t181711)
theorem t148330_ok : checkTreeNode 11 72 11 [3,2,6,0,1,0,7,10,9,4] [] [] t148330 = true := by
  dsimp only [t148330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181711_ok]
  decide +kernel
def t148329 : CertTree := (.conflictDup 0 3 4 6)
theorem t148329_ok : checkTreeNode 11 72 11 [3,2,6,0,1,10,7,0,9,4] [] [] t148329 = true := by
  decide +kernel
def t148328 : CertTree := (.conflictDup 0 3 3 5)
theorem t148328_ok : checkTreeNode 11 72 11 [3,2,6,10,1,0,7,0,9,4] [] [] t148328 = true := by
  decide +kernel
def t148327 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148327_ok : checkTreeNode 11 72 11 [3,2,6,0,1,0,7,0,9,4] [10] [] t148327 = true := by
  decide +kernel
def t148326 : CertTree := (.advance 0 3 t181710)
theorem t148326_ok : checkTreeNode 11 72 11 [3,2,6,0,1,0,7,9,10,4] [] [] t148326 = true := by
  dsimp only [t148326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181710_ok]
  decide +kernel
def t148325 : CertTree := (.conflictDup 0 3 4 6)
theorem t148325_ok : checkTreeNode 11 72 11 [3,2,6,0,1,10,7,9,0,4] [] [] t148325 = true := by
  decide +kernel
def t148324 : CertTree := (.conflictDup 2 4 6 8)
theorem t148324_ok : checkTreeNode 11 72 11 [3,2,6,10,1,0,7,9,0,4] [] [] t148324 = true := by
  decide +kernel
def t148323 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148323_ok : checkTreeNode 11 72 11 [3,2,6,0,1,0,7,9,0,4] [10] [] t148323 = true := by
  decide +kernel
def t109068 : CertTree := (.branch false t148393 [(2,t148394),(3,t148395),(6,t148396)])
theorem t109068_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,0,9,8,4] [] [] t109068 = true := by
  dsimp only [t109068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148393_ok,t148394_ok,t148395_ok,t148396_ok]
  decide +kernel
def t109067 : CertTree := (.branch false t148389 [(2,t148390),(3,t148391),(7,t148392)])
theorem t109067_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,9,0,8,4] [] [] t109067 = true := by
  dsimp only [t109067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148389_ok,t148390_ok,t148391_ok,t148392_ok]
  decide +kernel
def t109066 : CertTree := (.advance 3 5 t148388)
theorem t109066_ok : checkTreeNode 11 72 10 [3,2,0,9,1,6,0,0,8,4] [] [] t109066 = true := by
  dsimp only [t109066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148388_ok]
  decide +kernel
def t109065 : CertTree := (.branch false t148384 [(3,t148385),(6,t148386),(7,t148387)])
theorem t109065_ok : checkTreeNode 11 72 10 [3,2,9,0,1,6,0,0,8,4] [] [] t109065 = true := by
  dsimp only [t109065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148384_ok,t148385_ok,t148386_ok,t148387_ok]
  decide +kernel
def t109064 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109064_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,0,0,8,4] [9] [] t109064 = true := by
  decide +kernel
def t109063 : CertTree := (.branch false t148380 [(2,t148381),(3,t148382),(6,t148383)])
theorem t109063_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,0,8,9,4] [] [] t109063 = true := by
  dsimp only [t109063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148380_ok,t148381_ok,t148382_ok,t148383_ok]
  decide +kernel
def t109062 : CertTree := (.branch false t148376 [(2,t148377),(3,t148378),(8,t148379)])
theorem t109062_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,9,8,0,4] [] [] t109062 = true := by
  dsimp only [t109062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148376_ok,t148377_ok,t148378_ok,t148379_ok]
  decide +kernel
def t109061 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t109061_ok : checkTreeNode 11 72 10 [3,2,0,9,1,6,0,8,0,4] [] [] t109061 = true := by
  decide +kernel
def t109060 : CertTree := (.branch false t148372 [(3,t148373),(6,t148374),(8,t148375)])
theorem t109060_ok : checkTreeNode 11 72 10 [3,2,9,0,1,6,0,8,0,4] [] [] t109060 = true := by
  dsimp only [t109060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148372_ok,t148373_ok,t148374_ok,t148375_ok]
  decide +kernel
def t109059 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t109059_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,0,8,0,4] [9] [] t109059 = true := by
  decide +kernel
def t109058 : CertTree := (.branch false t148368 [(2,t148369),(3,t148370),(7,t148371)])
theorem t109058_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,8,0,9,4] [] [] t109058 = true := by
  dsimp only [t109058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148368_ok,t148369_ok,t148370_ok,t148371_ok]
  decide +kernel
def t109057 : CertTree := (.branch false t148364 [(2,t148365),(3,t148366),(8,t148367)])
theorem t109057_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,8,9,0,4] [] [] t109057 = true := by
  dsimp only [t109057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148364_ok,t148365_ok,t148366_ok,t148367_ok]
  decide +kernel
def t109056 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t109056_ok : checkTreeNode 11 72 10 [3,2,0,9,1,6,8,0,0,4] [] [] t109056 = true := by
  decide +kernel
def t109055 : CertTree := (.conflictDup 0 3 5 7)
theorem t109055_ok : checkTreeNode 11 72 10 [3,2,9,0,1,6,8,0,0,4] [] [] t109055 = true := by
  decide +kernel
def t109054 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t109054_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,8,0,0,4] [9] [] t109054 = true := by
  decide +kernel
def t109053 : CertTree := (.conflictDup 0 3 8 10)
theorem t109053_ok : checkTreeNode 11 72 10 [3,2,8,0,1,6,0,0,9,4] [] [] t109053 = true := by
  decide +kernel
def t109052 : CertTree := (.advance 1 3 t148363)
theorem t109052_ok : checkTreeNode 11 72 10 [3,2,8,0,1,6,0,9,0,4] [] [] t109052 = true := by
  dsimp only [t109052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148363_ok]
  decide +kernel
def t109051 : CertTree := (.dual 2 [(1,p 0x5484202908)] [])
theorem t109051_ok : checkTreeNode 11 72 10 [3,2,8,0,1,6,9,0,0,4] [] [] t109051 = true := by
  decide +kernel
def t109050 : CertTree := (.conflictDup 1 3 3 5)
theorem t109050_ok : checkTreeNode 11 72 10 [3,2,8,9,1,6,0,0,0,4] [] [] t109050 = true := by
  decide +kernel
def t109049 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t109049_ok : checkTreeNode 11 72 10 [3,2,8,0,1,6,0,0,0,4] [9] [] t109049 = true := by
  decide +kernel
def t109048 : CertTree := (.branch false t148359 [(2,t148360),(5,t148361),(6,t148362)])
theorem t109048_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,0,9,8,4] [] [] t109048 = true := by
  dsimp only [t109048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148359_ok,t148360_ok,t148361_ok,t148362_ok]
  decide +kernel
def t109047 : CertTree := (.branch false t148355 [(2,t148356),(5,t148357),(7,t148358)])
theorem t109047_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,9,0,8,4] [] [] t109047 = true := by
  dsimp only [t109047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148355_ok,t148356_ok,t148357_ok,t148358_ok]
  decide +kernel
def t109046 : CertTree := (.dual 10000 [(1111,p 0x1544739839ca2c518828c2),(5556,p 0x2239ce)] [])
theorem t109046_ok : checkTreeNode 11 72 10 [3,2,0,6,1,9,0,0,8,4] [] [] t109046 = true := by
  decide +kernel
def t109045 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t109045_ok : checkTreeNode 11 72 10 [3,2,9,6,1,0,0,0,8,4] [] [] t109045 = true := by
  decide +kernel
def t109044 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109044_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,0,0,8,4] [9] [] t109044 = true := by
  decide +kernel
def t109043 : CertTree := (.branch false t148351 [(2,t148352),(5,t148353),(6,t148354)])
theorem t109043_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,0,8,9,4] [] [] t109043 = true := by
  dsimp only [t109043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148351_ok,t148352_ok,t148353_ok,t148354_ok]
  decide +kernel
def t109042 : CertTree := (.branch false t148347 [(2,t148348),(5,t148349),(8,t148350)])
theorem t109042_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,9,8,0,4] [] [] t109042 = true := by
  dsimp only [t109042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148347_ok,t148348_ok,t148349_ok,t148350_ok]
  decide +kernel
def t109041 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t109041_ok : checkTreeNode 11 72 10 [3,2,0,6,1,9,0,8,0,4] [] [] t109041 = true := by
  decide +kernel
def t109040 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109040_ok : checkTreeNode 11 72 10 [3,2,9,6,1,0,0,8,0,4] [] [] t109040 = true := by
  decide +kernel
def t109039 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t109039_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,0,8,0,4] [9] [] t109039 = true := by
  decide +kernel
def t109038 : CertTree := (.branch false t148343 [(2,t148344),(5,t148345),(7,t148346)])
theorem t109038_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,8,0,9,4] [] [] t109038 = true := by
  dsimp only [t109038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148343_ok,t148344_ok,t148345_ok,t148346_ok]
  decide +kernel
def t109037 : CertTree := (.branch false t148339 [(2,t148340),(5,t148341),(8,t148342)])
theorem t109037_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,8,9,0,4] [] [] t109037 = true := by
  dsimp only [t109037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148339_ok,t148340_ok,t148341_ok,t148342_ok]
  decide +kernel
def t109036 : CertTree := (.dual 11 [(1,p 0x5552907108308414420834618828c2),(2,p 0x264210)] [])
theorem t109036_ok : checkTreeNode 11 72 10 [3,2,0,6,1,9,8,0,0,4] [] [] t109036 = true := by
  decide +kernel
def t109035 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t109035_ok : checkTreeNode 11 72 10 [3,2,9,6,1,0,8,0,0,4] [] [] t109035 = true := by
  decide +kernel
def t109034 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t109034_ok : checkTreeNode 11 72 10 [3,2,0,6,1,0,8,0,0,4] [9] [] t109034 = true := by
  decide +kernel
def t109033 : CertTree := (.branch false t148335 [(3,t148336),(5,t148337),(6,t148338)])
theorem t109033_ok : checkTreeNode 11 72 10 [3,2,6,0,1,0,0,7,9,4] [] [] t109033 = true := by
  dsimp only [t109033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148335_ok,t148336_ok,t148337_ok,t148338_ok]
  decide +kernel
def t109032 : CertTree := (.branch false t148331 [(3,t148332),(5,t148333),(8,t148334)])
theorem t109032_ok : checkTreeNode 11 72 10 [3,2,6,0,1,0,9,7,0,4] [] [] t109032 = true := by
  dsimp only [t109032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148331_ok,t148332_ok,t148333_ok,t148334_ok]
  decide +kernel
def t109031 : CertTree := (.dual 9999 [(833,p 0x54a4a0990730839468c41852082902),(1667,p 0x14948739c2108),(2500,p 0x94a439ce)] [])
theorem t109031_ok : checkTreeNode 11 72 10 [3,2,6,0,1,9,0,7,0,4] [] [] t109031 = true := by
  decide +kernel
def t109030 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109030_ok : checkTreeNode 11 72 10 [3,2,6,9,1,0,0,7,0,4] [] [] t109030 = true := by
  decide +kernel
def t109029 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t109029_ok : checkTreeNode 11 72 10 [3,2,6,0,1,0,0,7,0,4] [9] [] t109029 = true := by
  decide +kernel
def t109028 : CertTree := (.branch false t148327 [(3,t148328),(5,t148329),(7,t148330)])
theorem t109028_ok : checkTreeNode 11 72 10 [3,2,6,0,1,0,7,0,9,4] [] [] t109028 = true := by
  dsimp only [t109028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148327_ok,t148328_ok,t148329_ok,t148330_ok]
  decide +kernel
def t109027 : CertTree := (.branch false t148323 [(3,t148324),(5,t148325),(8,t148326)])
theorem t109027_ok : checkTreeNode 11 72 10 [3,2,6,0,1,0,7,9,0,4] [] [] t109027 = true := by
  dsimp only [t109027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148323_ok,t148324_ok,t148325_ok,t148326_ok]
  decide +kernel
def t109026 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t109026_ok : checkTreeNode 11 72 10 [3,2,6,0,1,9,7,0,0,4] [] [] t109026 = true := by
  decide +kernel
def t109025 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t109025_ok : checkTreeNode 11 72 10 [3,2,6,9,1,0,7,0,0,4] [] [] t109025 = true := by
  decide +kernel
def t109024 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t109024_ok : checkTreeNode 11 72 10 [3,2,6,0,1,0,7,0,0,4] [9] [] t109024 = true := by
  decide +kernel
def t69487 : CertTree := (.branch false t109064 [(2,t109065),(3,t109066),(6,t109067),(7,t109068)])
theorem t69487_ok : checkTreeNode 11 72 9 [3,2,0,0,1,6,0,0,8,4] [] [] t69487 = true := by
  dsimp only [t69487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109064_ok,t109065_ok,t109066_ok,t109067_ok,t109068_ok]
  decide +kernel
def t69486 : CertTree := (.branch false t109059 [(2,t109060),(3,t109061),(6,t109062),(8,t109063)])
theorem t69486_ok : checkTreeNode 11 72 9 [3,2,0,0,1,6,0,8,0,4] [] [] t69486 = true := by
  dsimp only [t69486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109059_ok,t109060_ok,t109061_ok,t109062_ok,t109063_ok]
  decide +kernel
def t69485 : CertTree := (.branch false t109054 [(2,t109055),(3,t109056),(7,t109057),(8,t109058)])
theorem t69485_ok : checkTreeNode 11 72 9 [3,2,0,0,1,6,8,0,0,4] [] [] t69485 = true := by
  dsimp only [t69485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109054_ok,t109055_ok,t109056_ok,t109057_ok,t109058_ok]
  decide +kernel
def t69484 : CertTree := (.dual 9999 [(833,p 0xaaa990730839439c834618830c2),(3334,p 0x9a239ce),(833,p 0x264210),(1667,p 0x4a52)] [])
theorem t69484_ok : checkTreeNode 11 72 9 [3,2,0,8,1,6,0,0,0,4] [] [] t69484 = true := by
  decide +kernel
def t69483 : CertTree := (.branch false t109049 [(3,t109050),(6,t109051),(7,t109052),(8,t109053)])
theorem t69483_ok : checkTreeNode 11 72 9 [3,2,8,0,1,6,0,0,0,4] [] [] t69483 = true := by
  dsimp only [t69483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109049_ok,t109050_ok,t109051_ok,t109052_ok,t109053_ok]
  decide +kernel
def t69482 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t69482_ok : checkTreeNode 11 72 9 [3,2,0,0,1,6,0,0,0,4] [8] [] t69482 = true := by
  decide +kernel
def t69481 : CertTree := (.branch false t109044 [(2,t109045),(5,t109046),(6,t109047),(7,t109048)])
theorem t69481_ok : checkTreeNode 11 72 9 [3,2,0,6,1,0,0,0,8,4] [] [] t69481 = true := by
  dsimp only [t69481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109044_ok,t109045_ok,t109046_ok,t109047_ok,t109048_ok]
  decide +kernel
def t69480 : CertTree := (.branch false t109039 [(2,t109040),(5,t109041),(6,t109042),(8,t109043)])
theorem t69480_ok : checkTreeNode 11 72 9 [3,2,0,6,1,0,0,8,0,4] [] [] t69480 = true := by
  dsimp only [t69480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109039_ok,t109040_ok,t109041_ok,t109042_ok,t109043_ok]
  decide +kernel
def t69479 : CertTree := (.branch false t109034 [(2,t109035),(5,t109036),(7,t109037),(8,t109038)])
theorem t69479_ok : checkTreeNode 11 72 9 [3,2,0,6,1,0,8,0,0,4] [] [] t69479 = true := by
  dsimp only [t69479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109034_ok,t109035_ok,t109036_ok,t109037_ok,t109038_ok]
  decide +kernel
def t69478 : CertTree := (.dual 9999 [(833,p 0xaaa990730839439c834618830c2),(3334,p 0x9a239ce),(833,p 0x264210),(1667,p 0x4a52)] [])
theorem t69478_ok : checkTreeNode 11 72 9 [3,2,0,6,1,8,0,0,0,4] [] [] t69478 = true := by
  decide +kernel
def t69477 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t69477_ok : checkTreeNode 11 72 9 [3,2,8,6,1,0,0,0,0,4] [] [] t69477 = true := by
  decide +kernel
def t69476 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t69476_ok : checkTreeNode 11 72 9 [3,2,0,6,1,0,0,0,0,4] [8] [] t69476 = true := by
  decide +kernel
def t69475 : CertTree := (.branch false t109029 [(3,t109030),(5,t109031),(6,t109032),(8,t109033)])
theorem t69475_ok : checkTreeNode 11 72 9 [3,2,6,0,1,0,0,7,0,4] [] [] t69475 = true := by
  dsimp only [t69475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109029_ok,t109030_ok,t109031_ok,t109032_ok,t109033_ok]
  decide +kernel
def t69474 : CertTree := (.branch false t109024 [(3,t109025),(5,t109026),(7,t109027),(8,t109028)])
theorem t69474_ok : checkTreeNode 11 72 9 [3,2,6,0,1,0,7,0,0,4] [] [] t69474 = true := by
  dsimp only [t69474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109024_ok,t109025_ok,t109026_ok,t109027_ok,t109028_ok]
  decide +kernel
def t37646 : CertTree := (.branch false t69482 [(2,t69483),(3,t69484),(6,t69485),(7,t69486),(8,t69487)])
theorem t37646_ok : checkTreeNode 11 72 8 [3,2,0,0,1,6,0,0,0,4] [] [] t37646 = true := by
  dsimp only [t37646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69482_ok,t69483_ok,t69484_ok,t69485_ok,t69486_ok,t69487_ok]
  decide +kernel
def t37645 : CertTree := (.branch false t69476 [(2,t69477),(5,t69478),(6,t69479),(7,t69480),(8,t69481)])
theorem t37645_ok : checkTreeNode 11 72 8 [3,2,0,6,1,0,0,0,0,4] [] [] t37645 = true := by
  dsimp only [t37645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69476_ok,t69477_ok,t69478_ok,t69479_ok,t69480_ok,t69481_ok]
  decide +kernel
def t37644 : CertTree := (.conflictDup 0 3 8 10)
theorem t37644_ok : checkTreeNode 11 72 8 [3,2,6,0,1,0,0,0,7,4] [] [] t37644 = true := by
  decide +kernel
def t37643 : CertTree := (.advance 1 3 t69475)
theorem t37643_ok : checkTreeNode 11 72 8 [3,2,6,0,1,0,0,7,0,4] [] [] t37643 = true := by
  dsimp only [t37643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69475_ok]
  decide +kernel
def t37642 : CertTree := (.advance 1 3 t69474)
theorem t37642_ok : checkTreeNode 11 72 8 [3,2,6,0,1,0,7,0,0,4] [] [] t37642 = true := by
  dsimp only [t37642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69474_ok]
  decide +kernel
def t37641 : CertTree := (.conflictDup 1 3 4 6)
theorem t37641_ok : checkTreeNode 11 72 8 [3,2,6,0,1,7,0,0,0,4] [] [] t37641 = true := by
  decide +kernel
def t37640 : CertTree := (.conflictDup 1 3 3 5)
theorem t37640_ok : checkTreeNode 11 72 8 [3,2,6,7,1,0,0,0,0,4] [] [] t37640 = true := by
  decide +kernel
def t37639 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37639_ok : checkTreeNode 11 72 8 [3,2,6,0,1,0,0,0,0,4] [7] [] t37639 = true := by
  decide +kernel
def t17665 : CertTree := (.advance 4 6 t37646)
theorem t17665_ok : checkTreeNode 11 72 7 [3,2,0,0,1,6,0,0,0,4] [] [] t17665 = true := by
  dsimp only [t17665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37646_ok]
  decide +kernel
def t17664 : CertTree := (.advance 3 5 t37645)
theorem t17664_ok : checkTreeNode 11 72 7 [3,2,0,6,1,0,0,0,0,4] [] [] t17664 = true := by
  dsimp only [t17664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37645_ok]
  decide +kernel
def t17663 : CertTree := (.branch false t37639 [(3,t37640),(5,t37641),(6,t37642),(7,t37643),(8,t37644)])
theorem t17663_ok : checkTreeNode 11 72 7 [3,2,6,0,1,0,0,0,0,4] [] [] t17663 = true := by
  dsimp only [t17663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37639_ok,t37640_ok,t37641_ok,t37642_ok,t37643_ok,t37644_ok]
  decide +kernel
end Pure11L72
