import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221550 : CertTree := (.conflictDup 4 7 7 10)
theorem t221550_ok : checkTreeNode 11 72 15 [1,7,5,0,10,9,2,4,14,3] [] [] t221550 = true := by
  decide +kernel
def t221549 : CertTree := (.conflictDup 2 4 4 6)
theorem t221549_ok : checkTreeNode 11 72 15 [1,7,5,14,10,9,2,4,0,3] [] [] t221549 = true := by
  decide +kernel
def t221548 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221548_ok : checkTreeNode 11 72 15 [1,7,5,0,10,9,2,4,0,3] [14] [] t221548 = true := by
  decide +kernel
def t210462 : CertTree := (.branch false t221548 [(3,t221549),(8,t221550)])
theorem t210462_ok : checkTreeNode 11 72 14 [1,7,5,0,10,9,2,4,0,3] [] [] t210462 = true := by
  dsimp only [t210462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221548_ok,t221549_ok,t221550_ok]
  decide +kernel
def t188849 : CertTree := (.conflictDup 5 8 8 10)
theorem t188849_ok : checkTreeNode 11 72 13 [1,7,10,0,5,9,2,4,12,3] [] [] t188849 = true := by
  decide +kernel
def t188848 : CertTree := (.conflictDup 1 3 3 5)
theorem t188848_ok : checkTreeNode 11 72 13 [1,7,10,12,5,9,2,4,0,3] [] [] t188848 = true := by
  decide +kernel
def t188847 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t188847_ok : checkTreeNode 11 72 13 [1,7,10,0,5,9,2,4,0,3] [12] [] t188847 = true := by
  decide +kernel
def t188846 : CertTree := (.advance 0 3 t210462)
theorem t188846_ok : checkTreeNode 11 72 13 [1,7,5,0,10,9,2,4,0,3] [] [] t188846 = true := by
  dsimp only [t188846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210462_ok]
  decide +kernel
def t158534 : CertTree := (.conflictDup 0 3 7 10)
theorem t158534_ok : checkTreeNode 11 72 12 [1,9,8,7,5,0,2,4,11,3] [] [] t158534 = true := by
  decide +kernel
def t158533 : CertTree := (.conflictDup 1 3 5 8)
theorem t158533_ok : checkTreeNode 11 72 12 [1,9,8,7,5,11,2,4,0,3] [] [] t158533 = true := by
  decide +kernel
def t158532 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158532_ok : checkTreeNode 11 72 12 [1,9,8,7,5,0,2,4,0,3] [11] [] t158532 = true := by
  decide +kernel
def t158531 : CertTree := (.conflictDup 5 7 8 10)
theorem t158531_ok : checkTreeNode 11 72 12 [1,8,0,7,5,11,2,4,10,3] [] [] t158531 = true := by
  decide +kernel
def t158530 : CertTree := (.conflictDup 1 3 6 10)
theorem t158530_ok : checkTreeNode 11 72 12 [1,8,11,7,5,0,2,4,10,3] [] [] t158530 = true := by
  decide +kernel
def t158529 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158529_ok : checkTreeNode 11 72 12 [1,8,0,7,5,0,2,4,10,3] [11] [] t158529 = true := by
  decide +kernel
def t158528 : CertTree := (.conflictDup 1 3 7 10)
theorem t158528_ok : checkTreeNode 11 72 12 [1,8,10,7,5,0,2,4,11,3] [] [] t158528 = true := by
  decide +kernel
def t158527 : CertTree := (.conflictDup 2 4 5 8)
theorem t158527_ok : checkTreeNode 11 72 12 [1,8,10,7,5,11,2,4,0,3] [] [] t158527 = true := by
  decide +kernel
def t158526 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158526_ok : checkTreeNode 11 72 12 [1,8,10,7,5,0,2,4,0,3] [11] [] t158526 = true := by
  decide +kernel
def t158525 : CertTree := (.conflictDup 2 4 7 9)
theorem t158525_ok : checkTreeNode 11 72 12 [1,9,7,8,5,0,2,4,11,3] [] [] t158525 = true := by
  decide +kernel
def t158524 : CertTree := (.conflictDup 0 3 5 8)
theorem t158524_ok : checkTreeNode 11 72 12 [1,9,7,8,5,11,2,4,0,3] [] [] t158524 = true := by
  decide +kernel
def t158523 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158523_ok : checkTreeNode 11 72 12 [1,9,7,8,5,0,2,4,0,3] [11] [] t158523 = true := by
  decide +kernel
def t158522 : CertTree := (.branch false t188847 [(3,t188848),(8,t188849)])
theorem t158522_ok : checkTreeNode 11 72 12 [1,7,10,0,5,9,2,4,0,3] [] [] t158522 = true := by
  dsimp only [t158522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188847_ok,t188848_ok,t188849_ok]
  decide +kernel
def t158521 : CertTree := (.conflictDup 3 5 8 10)
theorem t158521_ok : checkTreeNode 11 72 12 [1,7,10,9,5,0,2,4,11,3] [] [] t158521 = true := by
  decide +kernel
def t158520 : CertTree := (.conflictDup 1 3 5 8)
theorem t158520_ok : checkTreeNode 11 72 12 [1,7,10,9,5,11,2,4,0,3] [] [] t158520 = true := by
  decide +kernel
def t158519 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158519_ok : checkTreeNode 11 72 12 [1,7,10,9,5,0,2,4,0,3] [11] [] t158519 = true := by
  decide +kernel
def t158518 : CertTree := (.conflictDup 3 5 7 9)
theorem t158518_ok : checkTreeNode 11 72 12 [1,7,9,10,5,0,2,4,11,3] [] [] t158518 = true := by
  decide +kernel
def t158517 : CertTree := (.conflictDup 0 3 5 8)
theorem t158517_ok : checkTreeNode 11 72 12 [1,7,9,10,5,11,2,4,0,3] [] [] t158517 = true := by
  decide +kernel
def t158516 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158516_ok : checkTreeNode 11 72 12 [1,7,9,10,5,0,2,4,0,3] [11] [] t158516 = true := by
  decide +kernel
def t158515 : CertTree := (.conflictDup 0 3 7 10)
theorem t158515_ok : checkTreeNode 11 72 12 [1,9,8,5,7,0,2,4,11,3] [] [] t158515 = true := by
  decide +kernel
def t158514 : CertTree := (.conflictDup 1 3 5 8)
theorem t158514_ok : checkTreeNode 11 72 12 [1,9,8,5,7,11,2,4,0,3] [] [] t158514 = true := by
  decide +kernel
def t158513 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158513_ok : checkTreeNode 11 72 12 [1,9,8,5,7,0,2,4,0,3] [11] [] t158513 = true := by
  decide +kernel
def t158512 : CertTree := (.conflictDup 5 7 8 10)
theorem t158512_ok : checkTreeNode 11 72 12 [1,8,0,5,7,11,2,4,10,3] [] [] t158512 = true := by
  decide +kernel
def t158511 : CertTree := (.conflictDup 1 3 6 10)
theorem t158511_ok : checkTreeNode 11 72 12 [1,8,11,5,7,0,2,4,10,3] [] [] t158511 = true := by
  decide +kernel
def t158510 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158510_ok : checkTreeNode 11 72 12 [1,8,0,5,7,0,2,4,10,3] [11] [] t158510 = true := by
  decide +kernel
def t158509 : CertTree := (.conflictDup 1 3 7 10)
theorem t158509_ok : checkTreeNode 11 72 12 [1,8,10,5,7,0,2,4,11,3] [] [] t158509 = true := by
  decide +kernel
def t158508 : CertTree := (.conflictDup 0 4 4 8)
theorem t158508_ok : checkTreeNode 11 72 12 [1,8,10,5,7,11,2,4,0,3] [] [] t158508 = true := by
  decide +kernel
def t158507 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158507_ok : checkTreeNode 11 72 12 [1,8,10,5,7,0,2,4,0,3] [11] [] t158507 = true := by
  decide +kernel
def t158506 : CertTree := (.conflictDup 3 5 8 10)
theorem t158506_ok : checkTreeNode 11 72 12 [1,7,10,5,9,0,2,4,11,3] [] [] t158506 = true := by
  decide +kernel
def t158505 : CertTree := (.conflictDup 1 3 5 8)
theorem t158505_ok : checkTreeNode 11 72 12 [1,7,10,5,9,11,2,4,0,3] [] [] t158505 = true := by
  decide +kernel
def t158504 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158504_ok : checkTreeNode 11 72 12 [1,7,10,5,9,0,2,4,0,3] [11] [] t158504 = true := by
  decide +kernel
def t158503 : CertTree := (.conflictDup 2 4 8 10)
theorem t158503_ok : checkTreeNode 11 72 12 [1,7,9,5,10,0,2,4,11,3] [] [] t158503 = true := by
  decide +kernel
def t158502 : CertTree := (.conflictDup 0 3 5 8)
theorem t158502_ok : checkTreeNode 11 72 12 [1,7,9,5,10,11,2,4,0,3] [] [] t158502 = true := by
  decide +kernel
def t158501 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158501_ok : checkTreeNode 11 72 12 [1,7,9,5,10,0,2,4,0,3] [11] [] t158501 = true := by
  decide +kernel
def t158500 : CertTree := (.conflictDup 0 3 8 10)
theorem t158500_ok : checkTreeNode 11 72 12 [1,8,5,0,7,10,2,4,11,3] [] [] t158500 = true := by
  decide +kernel
def t158499 : CertTree := (.conflictDup 2 4 5 8)
theorem t158499_ok : checkTreeNode 11 72 12 [1,8,5,11,7,10,2,4,0,3] [] [] t158499 = true := by
  decide +kernel
def t158498 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t158498_ok : checkTreeNode 11 72 12 [1,8,5,0,7,10,2,4,0,3] [11] [] t158498 = true := by
  decide +kernel
def t158497 : CertTree := (.conflictDup 0 3 8 10)
theorem t158497_ok : checkTreeNode 11 72 12 [1,8,5,10,7,0,2,4,11,3] [] [] t158497 = true := by
  decide +kernel
def t158496 : CertTree := (.conflictDup 3 5 5 8)
theorem t158496_ok : checkTreeNode 11 72 12 [1,8,5,10,7,11,2,4,0,3] [] [] t158496 = true := by
  decide +kernel
def t158495 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158495_ok : checkTreeNode 11 72 12 [1,8,5,10,7,0,2,4,0,3] [11] [] t158495 = true := by
  decide +kernel
def t158494 : CertTree := (.advance 1 3 t188846)
theorem t158494_ok : checkTreeNode 11 72 12 [1,7,5,0,10,9,2,4,0,3] [] [] t158494 = true := by
  dsimp only [t158494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188846_ok]
  decide +kernel
def t158493 : CertTree := (.conflictDup 2 4 7 9)
theorem t158493_ok : checkTreeNode 11 72 12 [1,7,5,10,9,0,2,4,11,3] [] [] t158493 = true := by
  decide +kernel
def t158492 : CertTree := (.conflictDup 0 3 5 7)
theorem t158492_ok : checkTreeNode 11 72 12 [1,7,5,10,9,11,2,4,0,3] [] [] t158492 = true := by
  decide +kernel
def t158491 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158491_ok : checkTreeNode 11 72 12 [1,7,5,10,9,0,2,4,0,3] [11] [] t158491 = true := by
  decide +kernel
def t158490 : CertTree := (.conflictDup 2 4 8 10)
theorem t158490_ok : checkTreeNode 11 72 12 [1,7,5,9,10,0,2,4,11,3] [] [] t158490 = true := by
  decide +kernel
def t158489 : CertTree := (.conflictDup 0 3 5 7)
theorem t158489_ok : checkTreeNode 11 72 12 [1,7,5,9,10,11,2,4,0,3] [] [] t158489 = true := by
  decide +kernel
def t158488 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158488_ok : checkTreeNode 11 72 12 [1,7,5,9,10,0,2,4,0,3] [11] [] t158488 = true := by
  decide +kernel
def t121618 : CertTree := (.branch false t158532 [(5,t158533),(8,t158534)])
theorem t121618_ok : checkTreeNode 11 72 11 [1,9,8,7,5,0,2,4,0,3] [] [] t121618 = true := by
  dsimp only [t121618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158532_ok,t158533_ok,t158534_ok]
  decide +kernel
def t121617 : CertTree := (.branch false t158529 [(2,t158530),(5,t158531)])
theorem t121617_ok : checkTreeNode 11 72 11 [1,8,0,7,5,0,2,4,10,3] [] [] t121617 = true := by
  dsimp only [t121617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158529_ok,t158530_ok,t158531_ok]
  decide +kernel
def t121616 : CertTree := (.conflictDup 3 5 5 7)
theorem t121616_ok : checkTreeNode 11 72 11 [1,8,0,7,5,10,2,4,0,3] [] [] t121616 = true := by
  decide +kernel
def t121615 : CertTree := (.branch false t158526 [(5,t158527),(8,t158528)])
theorem t121615_ok : checkTreeNode 11 72 11 [1,8,10,7,5,0,2,4,0,3] [] [] t121615 = true := by
  dsimp only [t121615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158526_ok,t158527_ok,t158528_ok]
  decide +kernel
def t121614 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121614_ok : checkTreeNode 11 72 11 [1,8,0,7,5,0,2,4,0,3] [10] [] t121614 = true := by
  decide +kernel
def t121613 : CertTree := (.branch false t158523 [(5,t158524),(8,t158525)])
theorem t121613_ok : checkTreeNode 11 72 11 [1,9,7,8,5,0,2,4,0,3] [] [] t121613 = true := by
  dsimp only [t121613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158523_ok,t158524_ok,t158525_ok]
  decide +kernel
def t121612 : CertTree := (.conflictDup 0 3 6 9)
theorem t121612_ok : checkTreeNode 11 72 11 [1,8,7,0,5,0,2,4,10,3] [] [] t121612 = true := by
  decide +kernel
def t121611 : CertTree := (.conflictDup 0 3 5 8)
theorem t121611_ok : checkTreeNode 11 72 11 [1,8,7,0,5,10,2,4,0,3] [] [] t121611 = true := by
  decide +kernel
def t121610 : CertTree := (.conflictDup 1 3 3 5)
theorem t121610_ok : checkTreeNode 11 72 11 [1,8,7,10,5,0,2,4,0,3] [] [] t121610 = true := by
  decide +kernel
def t121609 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121609_ok : checkTreeNode 11 72 11 [1,8,7,0,5,0,2,4,0,3] [10] [] t121609 = true := by
  decide +kernel
def t121608 : CertTree := (.conflictDup 5 7 8 10)
theorem t121608_ok : checkTreeNode 11 72 11 [1,7,0,0,5,10,2,4,9,3] [] [] t121608 = true := by
  decide +kernel
def t121607 : CertTree := (.conflictDup 3 5 6 9)
theorem t121607_ok : checkTreeNode 11 72 11 [1,7,0,10,5,0,2,4,9,3] [] [] t121607 = true := by
  decide +kernel
def t121606 : CertTree := (.conflictDup 0 3 6 10)
theorem t121606_ok : checkTreeNode 11 72 11 [1,7,10,0,5,0,2,4,9,3] [] [] t121606 = true := by
  decide +kernel
def t121605 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121605_ok : checkTreeNode 11 72 11 [1,7,0,0,5,0,2,4,9,3] [10] [] t121605 = true := by
  decide +kernel
def t121604 : CertTree := (.conflictDup 4 6 7 9)
theorem t121604_ok : checkTreeNode 11 72 11 [1,7,0,0,5,9,2,4,10,3] [] [] t121604 = true := by
  decide +kernel
def t121603 : CertTree := (.conflictDup 3 5 5 8)
theorem t121603_ok : checkTreeNode 11 72 11 [1,7,0,10,5,9,2,4,0,3] [] [] t121603 = true := by
  decide +kernel
def t121602 : CertTree := (.advance 5 7 t158522)
theorem t121602_ok : checkTreeNode 11 72 11 [1,7,10,0,5,9,2,4,0,3] [] [] t121602 = true := by
  dsimp only [t121602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158522_ok]
  decide +kernel
def t121601 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t121601_ok : checkTreeNode 11 72 11 [1,7,0,0,5,9,2,4,0,3] [10] [] t121601 = true := by
  decide +kernel
def t121600 : CertTree := (.conflictDup 3 5 7 9)
theorem t121600_ok : checkTreeNode 11 72 11 [1,7,0,9,5,0,2,4,10,3] [] [] t121600 = true := by
  decide +kernel
def t121599 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t121599_ok : checkTreeNode 11 72 11 [1,7,0,9,5,10,2,4,0,3] [] [] t121599 = true := by
  decide +kernel
def t121598 : CertTree := (.branch false t158519 [(5,t158520),(8,t158521)])
theorem t121598_ok : checkTreeNode 11 72 11 [1,7,10,9,5,0,2,4,0,3] [] [] t121598 = true := by
  dsimp only [t121598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158519_ok,t158520_ok,t158521_ok]
  decide +kernel
def t121597 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121597_ok : checkTreeNode 11 72 11 [1,7,0,9,5,0,2,4,0,3] [10] [] t121597 = true := by
  decide +kernel
def t121596 : CertTree := (.conflictDup 0 3 7 10)
theorem t121596_ok : checkTreeNode 11 72 11 [1,7,9,0,5,0,2,4,10,3] [] [] t121596 = true := by
  decide +kernel
def t121595 : CertTree := (.conflictDup 1 3 5 8)
theorem t121595_ok : checkTreeNode 11 72 11 [1,7,9,0,5,10,2,4,0,3] [] [] t121595 = true := by
  decide +kernel
def t121594 : CertTree := (.branch false t158516 [(5,t158517),(8,t158518)])
theorem t121594_ok : checkTreeNode 11 72 11 [1,7,9,10,5,0,2,4,0,3] [] [] t121594 = true := by
  dsimp only [t121594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158516_ok,t158517_ok,t158518_ok]
  decide +kernel
def t121593 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121593_ok : checkTreeNode 11 72 11 [1,7,9,0,5,0,2,4,0,3] [10] [] t121593 = true := by
  decide +kernel
def t121592 : CertTree := (.branch false t158513 [(5,t158514),(8,t158515)])
theorem t121592_ok : checkTreeNode 11 72 11 [1,9,8,5,7,0,2,4,0,3] [] [] t121592 = true := by
  dsimp only [t121592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158513_ok,t158514_ok,t158515_ok]
  decide +kernel
def t121591 : CertTree := (.branch false t158510 [(2,t158511),(5,t158512)])
theorem t121591_ok : checkTreeNode 11 72 11 [1,8,0,5,7,0,2,4,10,3] [] [] t121591 = true := by
  dsimp only [t121591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158510_ok,t158511_ok,t158512_ok]
  decide +kernel
def t121590 : CertTree := (.conflictDup 3 5 5 7)
theorem t121590_ok : checkTreeNode 11 72 11 [1,8,0,5,7,10,2,4,0,3] [] [] t121590 = true := by
  decide +kernel
def t121589 : CertTree := (.branch false t158507 [(5,t158508),(8,t158509)])
theorem t121589_ok : checkTreeNode 11 72 11 [1,8,10,5,7,0,2,4,0,3] [] [] t121589 = true := by
  dsimp only [t121589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158507_ok,t158508_ok,t158509_ok]
  decide +kernel
def t121588 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121588_ok : checkTreeNode 11 72 11 [1,8,0,5,7,0,2,4,0,3] [10] [] t121588 = true := by
  decide +kernel
def t121587 : CertTree := (.conflictDup 0 3 6 9)
theorem t121587_ok : checkTreeNode 11 72 11 [1,8,7,5,0,0,2,4,10,3] [] [] t121587 = true := by
  decide +kernel
def t121586 : CertTree := (.conflictDup 0 3 5 8)
theorem t121586_ok : checkTreeNode 11 72 11 [1,8,7,5,0,10,2,4,0,3] [] [] t121586 = true := by
  decide +kernel
def t121585 : CertTree := (.conflictDup 1 3 3 5)
theorem t121585_ok : checkTreeNode 11 72 11 [1,8,7,5,10,0,2,4,0,3] [] [] t121585 = true := by
  decide +kernel
def t121584 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t121584_ok : checkTreeNode 11 72 11 [1,8,7,5,0,0,2,4,0,3] [10] [] t121584 = true := by
  decide +kernel
def t121583 : CertTree := (.conflictDup 5 7 8 10)
theorem t121583_ok : checkTreeNode 11 72 11 [1,7,0,5,0,10,2,4,9,3] [] [] t121583 = true := by
  decide +kernel
def t121582 : CertTree := (.conflictDup 3 5 6 9)
theorem t121582_ok : checkTreeNode 11 72 11 [1,7,0,5,10,0,2,4,9,3] [] [] t121582 = true := by
  decide +kernel
def t121581 : CertTree := (.conflictDup 0 3 6 10)
theorem t121581_ok : checkTreeNode 11 72 11 [1,7,10,5,0,0,2,4,9,3] [] [] t121581 = true := by
  decide +kernel
def t121580 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121580_ok : checkTreeNode 11 72 11 [1,7,0,5,0,0,2,4,9,3] [10] [] t121580 = true := by
  decide +kernel
def t121579 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t121579_ok : checkTreeNode 11 72 11 [1,7,0,5,0,9,2,4,10,3] [] [] t121579 = true := by
  decide +kernel
def t121578 : CertTree := (.conflictDup 3 5 5 8)
theorem t121578_ok : checkTreeNode 11 72 11 [1,7,0,5,10,9,2,4,0,3] [] [] t121578 = true := by
  decide +kernel
def t121577 : CertTree := (.conflictDup 2 4 5 8)
theorem t121577_ok : checkTreeNode 11 72 11 [1,7,10,5,0,9,2,4,0,3] [] [] t121577 = true := by
  decide +kernel
def t121576 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t121576_ok : checkTreeNode 11 72 11 [1,7,0,5,0,9,2,4,0,3] [10] [] t121576 = true := by
  decide +kernel
def t121575 : CertTree := (.conflictDup 3 5 7 9)
theorem t121575_ok : checkTreeNode 11 72 11 [1,7,0,5,9,0,2,4,10,3] [] [] t121575 = true := by
  decide +kernel
def t121574 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t121574_ok : checkTreeNode 11 72 11 [1,7,0,5,9,10,2,4,0,3] [] [] t121574 = true := by
  decide +kernel
def t121573 : CertTree := (.branch false t158504 [(5,t158505),(8,t158506)])
theorem t121573_ok : checkTreeNode 11 72 11 [1,7,10,5,9,0,2,4,0,3] [] [] t121573 = true := by
  dsimp only [t121573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158504_ok,t158505_ok,t158506_ok]
  decide +kernel
def t121572 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121572_ok : checkTreeNode 11 72 11 [1,7,0,5,9,0,2,4,0,3] [10] [] t121572 = true := by
  decide +kernel
def t121571 : CertTree := (.conflictDup 0 3 7 10)
theorem t121571_ok : checkTreeNode 11 72 11 [1,7,9,5,0,0,2,4,10,3] [] [] t121571 = true := by
  decide +kernel
def t121570 : CertTree := (.conflictDup 1 3 5 8)
theorem t121570_ok : checkTreeNode 11 72 11 [1,7,9,5,0,10,2,4,0,3] [] [] t121570 = true := by
  decide +kernel
def t121569 : CertTree := (.branch false t158501 [(5,t158502),(8,t158503)])
theorem t121569_ok : checkTreeNode 11 72 11 [1,7,9,5,10,0,2,4,0,3] [] [] t121569 = true := by
  dsimp only [t121569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158501_ok,t158502_ok,t158503_ok]
  decide +kernel
def t121568 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t121568_ok : checkTreeNode 11 72 11 [1,7,9,5,0,0,2,4,0,3] [10] [] t121568 = true := by
  decide +kernel
def t121567 : CertTree := (.conflictDup 1 3 8 10)
theorem t121567_ok : checkTreeNode 11 72 11 [1,8,5,0,7,0,2,4,10,3] [] [] t121567 = true := by
  decide +kernel
def t121566 : CertTree := (.branch false t158498 [(3,t158499),(8,t158500)])
theorem t121566_ok : checkTreeNode 11 72 11 [1,8,5,0,7,10,2,4,0,3] [] [] t121566 = true := by
  dsimp only [t121566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158498_ok,t158499_ok,t158500_ok]
  decide +kernel
def t121565 : CertTree := (.branch false t158495 [(5,t158496),(8,t158497)])
theorem t121565_ok : checkTreeNode 11 72 11 [1,8,5,10,7,0,2,4,0,3] [] [] t121565 = true := by
  dsimp only [t121565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158495_ok,t158496_ok,t158497_ok]
  decide +kernel
def t121564 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121564_ok : checkTreeNode 11 72 11 [1,8,5,0,7,0,2,4,0,3] [10] [] t121564 = true := by
  decide +kernel
def t121563 : CertTree := (.conflictDup 1 3 8 10)
theorem t121563_ok : checkTreeNode 11 72 11 [1,8,5,7,0,0,2,4,10,3] [] [] t121563 = true := by
  decide +kernel
def t121562 : CertTree := (.conflictDup 2 4 5 7)
theorem t121562_ok : checkTreeNode 11 72 11 [1,8,5,7,0,10,2,4,0,3] [] [] t121562 = true := by
  decide +kernel
def t121561 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t121561_ok : checkTreeNode 11 72 11 [1,8,5,7,10,0,2,4,0,3] [] [] t121561 = true := by
  decide +kernel
def t121560 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t121560_ok : checkTreeNode 11 72 11 [1,8,5,7,0,0,2,4,0,3] [10] [] t121560 = true := by
  decide +kernel
def t121559 : CertTree := (.conflictDup 0 3 8 10)
theorem t121559_ok : checkTreeNode 11 72 11 [1,7,5,0,0,9,2,4,10,3] [] [] t121559 = true := by
  decide +kernel
def t121558 : CertTree := (.advance 5 7 t158494)
theorem t121558_ok : checkTreeNode 11 72 11 [1,7,5,0,10,9,2,4,0,3] [] [] t121558 = true := by
  dsimp only [t121558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158494_ok]
  decide +kernel
def t121557 : CertTree := (.conflictDup 2 4 5 8)
theorem t121557_ok : checkTreeNode 11 72 11 [1,7,5,10,0,9,2,4,0,3] [] [] t121557 = true := by
  decide +kernel
def t121556 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t121556_ok : checkTreeNode 11 72 11 [1,7,5,0,0,9,2,4,0,3] [10] [] t121556 = true := by
  decide +kernel
def t121555 : CertTree := (.conflictDup 0 3 8 10)
theorem t121555_ok : checkTreeNode 11 72 11 [1,7,5,0,9,0,2,4,10,3] [] [] t121555 = true := by
  decide +kernel
def t121554 : CertTree := (.conflictDup 1 3 5 7)
theorem t121554_ok : checkTreeNode 11 72 11 [1,7,5,0,9,10,2,4,0,3] [] [] t121554 = true := by
  decide +kernel
def t121553 : CertTree := (.branch false t158491 [(5,t158492),(8,t158493)])
theorem t121553_ok : checkTreeNode 11 72 11 [1,7,5,10,9,0,2,4,0,3] [] [] t121553 = true := by
  dsimp only [t121553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158491_ok,t158492_ok,t158493_ok]
  decide +kernel
def t121552 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121552_ok : checkTreeNode 11 72 11 [1,7,5,0,9,0,2,4,0,3] [10] [] t121552 = true := by
  decide +kernel
def t121551 : CertTree := (.conflictDup 0 3 8 10)
theorem t121551_ok : checkTreeNode 11 72 11 [1,7,5,9,0,0,2,4,10,3] [] [] t121551 = true := by
  decide +kernel
def t121550 : CertTree := (.conflictDup 1 3 5 7)
theorem t121550_ok : checkTreeNode 11 72 11 [1,7,5,9,0,10,2,4,0,3] [] [] t121550 = true := by
  decide +kernel
def t121549 : CertTree := (.branch false t158488 [(5,t158489),(8,t158490)])
theorem t121549_ok : checkTreeNode 11 72 11 [1,7,5,9,10,0,2,4,0,3] [] [] t121549 = true := by
  dsimp only [t121549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158488_ok,t158489_ok,t158490_ok]
  decide +kernel
def t121548 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t121548_ok : checkTreeNode 11 72 11 [1,7,5,9,0,0,2,4,0,3] [10] [] t121548 = true := by
  decide +kernel
def t82963 : CertTree := (.conflictDup 3 5 8 10)
theorem t82963_ok : checkTreeNode 11 72 10 [1,0,8,7,5,0,2,4,9,3] [] [] t82963 = true := by
  decide +kernel
def t82962 : CertTree := (.conflictDup 2 4 5 8)
theorem t82962_ok : checkTreeNode 11 72 10 [1,0,8,7,5,9,2,4,0,3] [] [] t82962 = true := by
  decide +kernel
def t82961 : CertTree := (.advance 0 2 t121618)
theorem t82961_ok : checkTreeNode 11 72 10 [1,9,8,7,5,0,2,4,0,3] [] [] t82961 = true := by
  dsimp only [t82961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121618_ok]
  decide +kernel
def t82960 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82960_ok : checkTreeNode 11 72 10 [1,0,8,7,5,0,2,4,0,3] [9] [] t82960 = true := by
  decide +kernel
def t82959 : CertTree := (.branch false t121614 [(2,t121615),(5,t121616),(8,t121617)])
theorem t82959_ok : checkTreeNode 11 72 10 [1,8,0,7,5,0,2,4,0,3] [] [] t82959 = true := by
  dsimp only [t82959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121614_ok,t121615_ok,t121616_ok,t121617_ok]
  decide +kernel
def t82958 : CertTree := (.conflictDup 3 5 7 9)
theorem t82958_ok : checkTreeNode 11 72 10 [1,0,7,8,5,0,2,4,9,3] [] [] t82958 = true := by
  decide +kernel
def t82957 : CertTree := (.conflictDup 2 4 5 8)
theorem t82957_ok : checkTreeNode 11 72 10 [1,0,7,8,5,9,2,4,0,3] [] [] t82957 = true := by
  decide +kernel
def t82956 : CertTree := (.advance 0 2 t121613)
theorem t82956_ok : checkTreeNode 11 72 10 [1,9,7,8,5,0,2,4,0,3] [] [] t82956 = true := by
  dsimp only [t82956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121613_ok]
  decide +kernel
def t82955 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82955_ok : checkTreeNode 11 72 10 [1,0,7,8,5,0,2,4,0,3] [9] [] t82955 = true := by
  decide +kernel
def t82954 : CertTree := (.branch false t121609 [(3,t121610),(5,t121611),(8,t121612)])
theorem t82954_ok : checkTreeNode 11 72 10 [1,8,7,0,5,0,2,4,0,3] [] [] t82954 = true := by
  dsimp only [t82954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121609_ok,t121610_ok,t121611_ok,t121612_ok]
  decide +kernel
def t82953 : CertTree := (.branch false t121605 [(2,t121606),(3,t121607),(5,t121608)])
theorem t82953_ok : checkTreeNode 11 72 10 [1,7,0,0,5,0,2,4,9,3] [] [] t82953 = true := by
  dsimp only [t82953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121605_ok,t121606_ok,t121607_ok,t121608_ok]
  decide +kernel
def t82952 : CertTree := (.branch false t121601 [(2,t121602),(3,t121603),(8,t121604)])
theorem t82952_ok : checkTreeNode 11 72 10 [1,7,0,0,5,9,2,4,0,3] [] [] t82952 = true := by
  dsimp only [t82952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121601_ok,t121602_ok,t121603_ok,t121604_ok]
  decide +kernel
def t82951 : CertTree := (.branch false t121597 [(2,t121598),(5,t121599),(8,t121600)])
theorem t82951_ok : checkTreeNode 11 72 10 [1,7,0,9,5,0,2,4,0,3] [] [] t82951 = true := by
  dsimp only [t82951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121597_ok,t121598_ok,t121599_ok,t121600_ok]
  decide +kernel
def t82950 : CertTree := (.branch false t121593 [(3,t121594),(5,t121595),(8,t121596)])
theorem t82950_ok : checkTreeNode 11 72 10 [1,7,9,0,5,0,2,4,0,3] [] [] t82950 = true := by
  dsimp only [t82950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121593_ok,t121594_ok,t121595_ok,t121596_ok]
  decide +kernel
def t82949 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t82949_ok : checkTreeNode 11 72 10 [1,7,0,0,5,0,2,4,0,3] [9] [] t82949 = true := by
  decide +kernel
def t82948 : CertTree := (.conflictDup 3 5 8 10)
theorem t82948_ok : checkTreeNode 11 72 10 [1,0,8,5,7,0,2,4,9,3] [] [] t82948 = true := by
  decide +kernel
def t82947 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t82947_ok : checkTreeNode 11 72 10 [1,0,8,5,7,9,2,4,0,3] [] [] t82947 = true := by
  decide +kernel
def t82946 : CertTree := (.advance 0 2 t121592)
theorem t82946_ok : checkTreeNode 11 72 10 [1,9,8,5,7,0,2,4,0,3] [] [] t82946 = true := by
  dsimp only [t82946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121592_ok]
  decide +kernel
def t82945 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82945_ok : checkTreeNode 11 72 10 [1,0,8,5,7,0,2,4,0,3] [9] [] t82945 = true := by
  decide +kernel
def t82944 : CertTree := (.branch false t121588 [(2,t121589),(5,t121590),(8,t121591)])
theorem t82944_ok : checkTreeNode 11 72 10 [1,8,0,5,7,0,2,4,0,3] [] [] t82944 = true := by
  dsimp only [t82944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121588_ok,t121589_ok,t121590_ok,t121591_ok]
  decide +kernel
def t82943 : CertTree := (.conflictDup 2 4 8 10)
theorem t82943_ok : checkTreeNode 11 72 10 [1,0,7,5,8,0,2,4,9,3] [] [] t82943 = true := by
  decide +kernel
def t82942 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t82942_ok : checkTreeNode 11 72 10 [1,0,7,5,8,9,2,4,0,3] [] [] t82942 = true := by
  decide +kernel
def t82941 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t82941_ok : checkTreeNode 11 72 10 [1,9,7,5,8,0,2,4,0,3] [] [] t82941 = true := by
  decide +kernel
def t82940 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82940_ok : checkTreeNode 11 72 10 [1,0,7,5,8,0,2,4,0,3] [9] [] t82940 = true := by
  decide +kernel
def t82939 : CertTree := (.branch false t121584 [(4,t121585),(5,t121586),(8,t121587)])
theorem t82939_ok : checkTreeNode 11 72 10 [1,8,7,5,0,0,2,4,0,3] [] [] t82939 = true := by
  dsimp only [t82939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121584_ok,t121585_ok,t121586_ok,t121587_ok]
  decide +kernel
def t82938 : CertTree := (.branch false t121580 [(2,t121581),(4,t121582),(5,t121583)])
theorem t82938_ok : checkTreeNode 11 72 10 [1,7,0,5,0,0,2,4,9,3] [] [] t82938 = true := by
  dsimp only [t82938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121580_ok,t121581_ok,t121582_ok,t121583_ok]
  decide +kernel
def t82937 : CertTree := (.branch false t121576 [(2,t121577),(4,t121578),(8,t121579)])
theorem t82937_ok : checkTreeNode 11 72 10 [1,7,0,5,0,9,2,4,0,3] [] [] t82937 = true := by
  dsimp only [t82937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121576_ok,t121577_ok,t121578_ok,t121579_ok]
  decide +kernel
def t82936 : CertTree := (.branch false t121572 [(2,t121573),(5,t121574),(8,t121575)])
theorem t82936_ok : checkTreeNode 11 72 10 [1,7,0,5,9,0,2,4,0,3] [] [] t82936 = true := by
  dsimp only [t82936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121572_ok,t121573_ok,t121574_ok,t121575_ok]
  decide +kernel
def t82935 : CertTree := (.branch false t121568 [(4,t121569),(5,t121570),(8,t121571)])
theorem t82935_ok : checkTreeNode 11 72 10 [1,7,9,5,0,0,2,4,0,3] [] [] t82935 = true := by
  dsimp only [t82935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121568_ok,t121569_ok,t121570_ok,t121571_ok]
  decide +kernel
def t82934 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t82934_ok : checkTreeNode 11 72 10 [1,7,0,5,0,0,2,4,0,3] [9] [] t82934 = true := by
  decide +kernel
def t82933 : CertTree := (.conflictDup 2 4 7 9)
theorem t82933_ok : checkTreeNode 11 72 10 [1,0,5,8,7,0,2,4,9,3] [] [] t82933 = true := by
  decide +kernel
def t82932 : CertTree := (.conflictDup 3 5 5 8)
theorem t82932_ok : checkTreeNode 11 72 10 [1,0,5,8,7,9,2,4,0,3] [] [] t82932 = true := by
  decide +kernel
def t82931 : CertTree := (.conflictDup 0 3 3 5)
theorem t82931_ok : checkTreeNode 11 72 10 [1,9,5,8,7,0,2,4,0,3] [] [] t82931 = true := by
  decide +kernel
def t82930 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82930_ok : checkTreeNode 11 72 10 [1,0,5,8,7,0,2,4,0,3] [9] [] t82930 = true := by
  decide +kernel
def t82929 : CertTree := (.branch false t121564 [(3,t121565),(5,t121566),(8,t121567)])
theorem t82929_ok : checkTreeNode 11 72 10 [1,8,5,0,7,0,2,4,0,3] [] [] t82929 = true := by
  dsimp only [t82929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121564_ok,t121565_ok,t121566_ok,t121567_ok]
  decide +kernel
def t82928 : CertTree := (.conflictDup 2 4 8 10)
theorem t82928_ok : checkTreeNode 11 72 10 [1,0,5,7,8,0,2,4,9,3] [] [] t82928 = true := by
  decide +kernel
def t82927 : CertTree := (.conflictDup 3 5 5 8)
theorem t82927_ok : checkTreeNode 11 72 10 [1,0,5,7,8,9,2,4,0,3] [] [] t82927 = true := by
  decide +kernel
def t82926 : CertTree := (.conflictDup 0 3 3 5)
theorem t82926_ok : checkTreeNode 11 72 10 [1,9,5,7,8,0,2,4,0,3] [] [] t82926 = true := by
  decide +kernel
def t82925 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82925_ok : checkTreeNode 11 72 10 [1,0,5,7,8,0,2,4,0,3] [9] [] t82925 = true := by
  decide +kernel
def t82924 : CertTree := (.branch false t121560 [(4,t121561),(5,t121562),(8,t121563)])
theorem t82924_ok : checkTreeNode 11 72 10 [1,8,5,7,0,0,2,4,0,3] [] [] t82924 = true := by
  dsimp only [t82924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121560_ok,t121561_ok,t121562_ok,t121563_ok]
  decide +kernel
def t82923 : CertTree := (.conflictDup 1 3 8 10)
theorem t82923_ok : checkTreeNode 11 72 10 [1,7,5,0,0,0,2,4,9,3] [] [] t82923 = true := by
  decide +kernel
def t82922 : CertTree := (.branch false t121556 [(3,t121557),(4,t121558),(8,t121559)])
theorem t82922_ok : checkTreeNode 11 72 10 [1,7,5,0,0,9,2,4,0,3] [] [] t82922 = true := by
  dsimp only [t82922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121556_ok,t121557_ok,t121558_ok,t121559_ok]
  decide +kernel
def t82921 : CertTree := (.branch false t121552 [(3,t121553),(5,t121554),(8,t121555)])
theorem t82921_ok : checkTreeNode 11 72 10 [1,7,5,0,9,0,2,4,0,3] [] [] t82921 = true := by
  dsimp only [t82921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121552_ok,t121553_ok,t121554_ok,t121555_ok]
  decide +kernel
def t82920 : CertTree := (.branch false t121548 [(4,t121549),(5,t121550),(8,t121551)])
theorem t82920_ok : checkTreeNode 11 72 10 [1,7,5,9,0,0,2,4,0,3] [] [] t82920 = true := by
  dsimp only [t82920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121548_ok,t121549_ok,t121550_ok,t121551_ok]
  decide +kernel
def t82919 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t82919_ok : checkTreeNode 11 72 10 [1,7,5,0,0,0,2,4,0,3] [9] [] t82919 = true := by
  decide +kernel
def t48998 : CertTree := (.conflictDup 3 5 7 9)
theorem t48998_ok : checkTreeNode 11 72 9 [1,0,0,7,5,0,2,4,8,3] [] [] t48998 = true := by
  decide +kernel
def t48997 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t48997_ok : checkTreeNode 11 72 9 [1,0,0,7,5,8,2,4,0,3] [] [] t48997 = true := by
  decide +kernel
def t48996 : CertTree := (.branch false t82960 [(1,t82961),(5,t82962),(8,t82963)])
theorem t48996_ok : checkTreeNode 11 72 9 [1,0,8,7,5,0,2,4,0,3] [] [] t48996 = true := by
  dsimp only [t48996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82960_ok,t82961_ok,t82962_ok,t82963_ok]
  decide +kernel
def t48995 : CertTree := (.advance 0 2 t82959)
theorem t48995_ok : checkTreeNode 11 72 9 [1,8,0,7,5,0,2,4,0,3] [] [] t48995 = true := by
  dsimp only [t48995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82959_ok]
  decide +kernel
def t48994 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48994_ok : checkTreeNode 11 72 9 [1,0,0,7,5,0,2,4,0,3] [8] [] t48994 = true := by
  decide +kernel
def t48993 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t48993_ok : checkTreeNode 11 72 9 [1,0,7,0,5,0,2,4,8,3] [] [] t48993 = true := by
  decide +kernel
def t48992 : CertTree := (.dual 10002 [(476,p 0x54a4a0524e29261292911c83162882),(953,p 0x15292814938b14830e1882),(1190,p 0xa1082)] [])
theorem t48992_ok : checkTreeNode 11 72 9 [1,0,7,0,5,8,2,4,0,3] [] [] t48992 = true := by
  decide +kernel
def t48991 : CertTree := (.branch false t82955 [(1,t82956),(5,t82957),(8,t82958)])
theorem t48991_ok : checkTreeNode 11 72 9 [1,0,7,8,5,0,2,4,0,3] [] [] t48991 = true := by
  dsimp only [t48991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82955_ok,t82956_ok,t82957_ok,t82958_ok]
  decide +kernel
def t48990 : CertTree := (.advance 0 2 t82954)
theorem t48990_ok : checkTreeNode 11 72 9 [1,8,7,0,5,0,2,4,0,3] [] [] t48990 = true := by
  dsimp only [t48990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82954_ok]
  decide +kernel
def t48989 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t48989_ok : checkTreeNode 11 72 9 [1,0,7,0,5,0,2,4,0,3] [8] [] t48989 = true := by
  decide +kernel
def t48988 : CertTree := (.branch false t82949 [(2,t82950),(3,t82951),(5,t82952),(8,t82953)])
theorem t48988_ok : checkTreeNode 11 72 9 [1,7,0,0,5,0,2,4,0,3] [] [] t48988 = true := by
  dsimp only [t48988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82949_ok,t82950_ok,t82951_ok,t82952_ok,t82953_ok]
  decide +kernel
def t48987 : CertTree := (.conflictDup 3 5 7 9)
theorem t48987_ok : checkTreeNode 11 72 9 [1,0,0,5,7,0,2,4,8,3] [] [] t48987 = true := by
  decide +kernel
def t48986 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t48986_ok : checkTreeNode 11 72 9 [1,0,0,5,7,8,2,4,0,3] [] [] t48986 = true := by
  decide +kernel
def t48985 : CertTree := (.branch false t82945 [(1,t82946),(5,t82947),(8,t82948)])
theorem t48985_ok : checkTreeNode 11 72 9 [1,0,8,5,7,0,2,4,0,3] [] [] t48985 = true := by
  dsimp only [t48985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82945_ok,t82946_ok,t82947_ok,t82948_ok]
  decide +kernel
def t48984 : CertTree := (.advance 0 2 t82944)
theorem t48984_ok : checkTreeNode 11 72 9 [1,8,0,5,7,0,2,4,0,3] [] [] t48984 = true := by
  dsimp only [t48984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82944_ok]
  decide +kernel
def t48983 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48983_ok : checkTreeNode 11 72 9 [1,0,0,5,7,0,2,4,0,3] [8] [] t48983 = true := by
  decide +kernel
def t48982 : CertTree := (.conflictDup 2 4 7 9)
theorem t48982_ok : checkTreeNode 11 72 9 [1,0,7,5,0,0,2,4,8,3] [] [] t48982 = true := by
  decide +kernel
def t48981 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e252622314814a3122082),(714,p 0xa1082)] [])
theorem t48981_ok : checkTreeNode 11 72 9 [1,0,7,5,0,8,2,4,0,3] [] [] t48981 = true := by
  decide +kernel
def t48980 : CertTree := (.branch false t82940 [(1,t82941),(5,t82942),(8,t82943)])
theorem t48980_ok : checkTreeNode 11 72 9 [1,0,7,5,8,0,2,4,0,3] [] [] t48980 = true := by
  dsimp only [t48980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82940_ok,t82941_ok,t82942_ok,t82943_ok]
  decide +kernel
def t48979 : CertTree := (.advance 0 2 t82939)
theorem t48979_ok : checkTreeNode 11 72 9 [1,8,7,5,0,0,2,4,0,3] [] [] t48979 = true := by
  dsimp only [t48979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82939_ok]
  decide +kernel
def t48978 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t48978_ok : checkTreeNode 11 72 9 [1,0,7,5,0,0,2,4,0,3] [8] [] t48978 = true := by
  decide +kernel
def t48977 : CertTree := (.branch false t82934 [(2,t82935),(4,t82936),(5,t82937),(8,t82938)])
theorem t48977_ok : checkTreeNode 11 72 9 [1,7,0,5,0,0,2,4,0,3] [] [] t48977 = true := by
  dsimp only [t48977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82934_ok,t82935_ok,t82936_ok,t82937_ok,t82938_ok]
  decide +kernel
def t48976 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t48976_ok : checkTreeNode 11 72 9 [1,0,5,0,7,0,2,4,8,3] [] [] t48976 = true := by
  decide +kernel
def t48975 : CertTree := (.dual 10002 [(476,p 0x54a4a0524e29261292911c83162882),(953,p 0x15292814938b14830e1882),(1190,p 0xa1082)] [])
theorem t48975_ok : checkTreeNode 11 72 9 [1,0,5,0,7,8,2,4,0,3] [] [] t48975 = true := by
  decide +kernel
def t48974 : CertTree := (.branch false t82930 [(1,t82931),(5,t82932),(8,t82933)])
theorem t48974_ok : checkTreeNode 11 72 9 [1,0,5,8,7,0,2,4,0,3] [] [] t48974 = true := by
  dsimp only [t48974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82930_ok,t82931_ok,t82932_ok,t82933_ok]
  decide +kernel
def t48973 : CertTree := (.advance 0 2 t82929)
theorem t48973_ok : checkTreeNode 11 72 9 [1,8,5,0,7,0,2,4,0,3] [] [] t48973 = true := by
  dsimp only [t48973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82929_ok]
  decide +kernel
def t48972 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t48972_ok : checkTreeNode 11 72 9 [1,0,5,0,7,0,2,4,0,3] [8] [] t48972 = true := by
  decide +kernel
def t48971 : CertTree := (.conflictDup 2 4 7 9)
theorem t48971_ok : checkTreeNode 11 72 9 [1,0,5,7,0,0,2,4,8,3] [] [] t48971 = true := by
  decide +kernel
def t48970 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e252622314814a3122082),(714,p 0xa1082)] [])
theorem t48970_ok : checkTreeNode 11 72 9 [1,0,5,7,0,8,2,4,0,3] [] [] t48970 = true := by
  decide +kernel
def t48969 : CertTree := (.branch false t82925 [(1,t82926),(5,t82927),(8,t82928)])
theorem t48969_ok : checkTreeNode 11 72 9 [1,0,5,7,8,0,2,4,0,3] [] [] t48969 = true := by
  dsimp only [t48969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82925_ok,t82926_ok,t82927_ok,t82928_ok]
  decide +kernel
def t48968 : CertTree := (.advance 0 2 t82924)
theorem t48968_ok : checkTreeNode 11 72 9 [1,8,5,7,0,0,2,4,0,3] [] [] t48968 = true := by
  dsimp only [t48968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82924_ok]
  decide +kernel
def t48967 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t48967_ok : checkTreeNode 11 72 9 [1,0,5,7,0,0,2,4,0,3] [8] [] t48967 = true := by
  decide +kernel
def t48966 : CertTree := (.branch false t82919 [(3,t82920),(4,t82921),(5,t82922),(8,t82923)])
theorem t48966_ok : checkTreeNode 11 72 9 [1,7,5,0,0,0,2,4,0,3] [] [] t48966 = true := by
  dsimp only [t48966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82919_ok,t82920_ok,t82921_ok,t82922_ok,t82923_ok]
  decide +kernel
def t24832 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t24832_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,2,4,7,3] [] [] t24832 = true := by
  decide +kernel
def t24831 : CertTree := (.dual 10000 [(98,p 0xa94940a49c524c2925226962882),(588,p 0x54a4a0524e29261e6962882),(98,p 0x54a4a0524e29261e58e1882),(883,p 0x1529281638e1882)] [])
theorem t24831_ok : checkTreeNode 11 72 8 [1,0,0,0,5,7,2,4,0,3] [] [] t24831 = true := by
  decide +kernel
def t24830 : CertTree := (.branch false t48994 [(1,t48995),(2,t48996),(5,t48997),(8,t48998)])
theorem t24830_ok : checkTreeNode 11 72 8 [1,0,0,7,5,0,2,4,0,3] [] [] t24830 = true := by
  dsimp only [t24830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48994_ok,t48995_ok,t48996_ok,t48997_ok,t48998_ok]
  decide +kernel
def t24829 : CertTree := (.branch false t48989 [(1,t48990),(3,t48991),(5,t48992),(8,t48993)])
theorem t24829_ok : checkTreeNode 11 72 8 [1,0,7,0,5,0,2,4,0,3] [] [] t24829 = true := by
  dsimp only [t24829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48989_ok,t48990_ok,t48991_ok,t48992_ok,t48993_ok]
  decide +kernel
def t24828 : CertTree := (.advance 0 2 t48988)
theorem t24828_ok : checkTreeNode 11 72 8 [1,7,0,0,5,0,2,4,0,3] [] [] t24828 = true := by
  dsimp only [t24828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48988_ok]
  decide +kernel
def t24827 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t24827_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,2,4,0,3] [7] [] t24827 = true := by
  decide +kernel
def t24826 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t24826_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,2,4,7,3] [] [] t24826 = true := by
  decide +kernel
def t24825 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t24825_ok : checkTreeNode 11 72 8 [1,0,0,5,0,7,2,4,0,3] [] [] t24825 = true := by
  decide +kernel
def t24824 : CertTree := (.branch false t48983 [(1,t48984),(2,t48985),(5,t48986),(8,t48987)])
theorem t24824_ok : checkTreeNode 11 72 8 [1,0,0,5,7,0,2,4,0,3] [] [] t24824 = true := by
  dsimp only [t24824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48983_ok,t48984_ok,t48985_ok,t48986_ok,t48987_ok]
  decide +kernel
def t24823 : CertTree := (.branch false t48978 [(1,t48979),(4,t48980),(5,t48981),(8,t48982)])
theorem t24823_ok : checkTreeNode 11 72 8 [1,0,7,5,0,0,2,4,0,3] [] [] t24823 = true := by
  dsimp only [t24823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48978_ok,t48979_ok,t48980_ok,t48981_ok,t48982_ok]
  decide +kernel
def t24822 : CertTree := (.advance 0 2 t48977)
theorem t24822_ok : checkTreeNode 11 72 8 [1,7,0,5,0,0,2,4,0,3] [] [] t24822 = true := by
  dsimp only [t24822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48977_ok]
  decide +kernel
def t24821 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t24821_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,2,4,0,3] [7] [] t24821 = true := by
  decide +kernel
def t24820 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t24820_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,2,4,7,3] [] [] t24820 = true := by
  decide +kernel
def t24819 : CertTree := (.dual 10003 [(1071,p 0xa94940a49c4a4c44d1483122082),(358,p 0xa94940a49c4a4c44b1483122082),(357,p 0xb10840e1882)] [])
theorem t24819_ok : checkTreeNode 11 72 8 [1,0,5,0,0,7,2,4,0,3] [] [] t24819 = true := by
  decide +kernel
def t24818 : CertTree := (.branch false t48972 [(1,t48973),(3,t48974),(5,t48975),(8,t48976)])
theorem t24818_ok : checkTreeNode 11 72 8 [1,0,5,0,7,0,2,4,0,3] [] [] t24818 = true := by
  dsimp only [t24818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48972_ok,t48973_ok,t48974_ok,t48975_ok,t48976_ok]
  decide +kernel
def t24817 : CertTree := (.branch false t48967 [(1,t48968),(4,t48969),(5,t48970),(8,t48971)])
theorem t24817_ok : checkTreeNode 11 72 8 [1,0,5,7,0,0,2,4,0,3] [] [] t24817 = true := by
  dsimp only [t24817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48967_ok,t48968_ok,t48969_ok,t48970_ok,t48971_ok]
  decide +kernel
def t24816 : CertTree := (.advance 0 2 t48966)
theorem t24816_ok : checkTreeNode 11 72 8 [1,7,5,0,0,0,2,4,0,3] [] [] t24816 = true := by
  dsimp only [t24816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48966_ok]
  decide +kernel
def t24815 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t24815_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,2,4,0,3] [7] [] t24815 = true := by
  decide +kernel
def t9991 : CertTree := (.branch false t24827 [(1,t24828),(2,t24829),(3,t24830),(5,t24831),(8,t24832)])
theorem t9991_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,2,4,0,3] [] [] t9991 = true := by
  dsimp only [t9991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24827_ok,t24828_ok,t24829_ok,t24830_ok,t24831_ok,t24832_ok]
  decide +kernel
def t9990 : CertTree := (.branch false t24821 [(1,t24822),(2,t24823),(4,t24824),(5,t24825),(8,t24826)])
theorem t9990_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,2,4,0,3] [] [] t9990 = true := by
  dsimp only [t9990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24821_ok,t24822_ok,t24823_ok,t24824_ok,t24825_ok,t24826_ok]
  decide +kernel
def t9989 : CertTree := (.branch false t24815 [(1,t24816),(3,t24817),(4,t24818),(5,t24819),(8,t24820)])
theorem t9989_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,2,4,0,3] [] [] t9989 = true := by
  dsimp only [t9989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24815_ok,t24816_ok,t24817_ok,t24818_ok,t24819_ok,t24820_ok]
  decide +kernel
def t3096 : CertTree := (.dual 40 [(1,p 0x2a79648e1882),(4,p 0x1e69648e1882),(1,p 0x1e69648a1082),(4,p 0x1e59648a1082),(5,p 0x1e59638a1082)] [])
theorem t3096_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,2,4,5,3] [] [] t3096 = true := by
  decide +kernel
def t3095 : CertTree := (.dual 10001 [(435,p 0x15292814938a4988a26922082),(652,p 0x15292814938a49889a4922082),(435,p 0x5494a069248e1882),(869,p 0x59238a1082)] [])
theorem t3095_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,2,4,0,3] [] [] t3095 = true := by
  decide +kernel
def t3094 : CertTree := (.advance 6 8 t9991)
theorem t3094_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,2,4,0,3] [] [] t3094 = true := by
  dsimp only [t3094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9991_ok]
  decide +kernel
def t3093 : CertTree := (.advance 6 8 t9990)
theorem t3093_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,2,4,0,3] [] [] t3093 = true := by
  dsimp only [t3093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9990_ok]
  decide +kernel
def t3092 : CertTree := (.advance 6 8 t9989)
theorem t3092_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,2,4,0,3] [] [] t3092 = true := by
  dsimp only [t3092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9989_ok]
  decide +kernel
def t3091 : CertTree := (.conflictDup 0 2 6 8)
theorem t3091_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,2,4,0,3] [] [] t3091 = true := by
  decide +kernel
def t3090 : CertTree := (.dual 30 [(1,p 0x2a525029272a89e6962882),(2,p 0x2a525029272279a5922082),(2,p 0x1529281e69638e1882),(1,p 0x525234b10840a1082)] [])
theorem t3090_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,2,4,0,3] [5] [] t3090 = true := by
  decide +kernel
def t679 : CertTree := (.dual 10002 [(833,p 0x55529282a89e314818a3122082),(834,p 0x55529282689a314814a3122082),(416,p 0xaa64a50)] [])
theorem t679_ok : checkTreeNode 11 72 5 [1,0,3,4,0,0,0,2,0,0] [] [] t679 = true := by
  decide +kernel
def t678 : CertTree := (.dual 10002 [(1429,p 0x55529282689a58a41842082102),(1428,p 0x5532528226962108),(2857,p 0x294a1a294a),(1429,p 0x5294)] [])
theorem t678_ok : checkTreeNode 11 72 5 [1,4,3,0,0,0,0,2,0,0] [] [] t678 = true := by
  decide +kernel
def t677 : CertTree := (.dual 30 [(1,p 0xaaa525055544f1883162882),(2,p 0xaaa52505513cd1483122082),(2,p 0x2aa94940f3cd14840e1882),(1,p 0xa94948f34b10840a1082),(9,p 0x5294)] [])
theorem t677_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,0,2,0,0] [4] [] t677 = true := by
  decide +kernel
def t674 : CertTree := (.branch false t3090 [(1,t3091),(2,t3092),(3,t3093),(4,t3094),(5,t3095),(8,t3096)])
theorem t674_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,2,4,0,3] [] [] t674 = true := by
  dsimp only [t674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3090_ok,t3091_ok,t3092_ok,t3093_ok,t3094_ok,t3095_ok,t3096_ok]
  decide +kernel
end Pure11L72
