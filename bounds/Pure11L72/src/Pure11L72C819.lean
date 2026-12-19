import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229431 : CertTree := (.conflictDup 2 5 6 10)
theorem t229431_ok : checkTreeNode 11 72 17 [2,1,8,16,7,6,12,5,10,4] [] [] t229431 = true := by
  decide +kernel
def t229430 : CertTree := (.dual 1 [] [])
theorem t229430_ok : checkTreeNode 11 72 17 [2,1,8,0,7,6,12,5,10,4] [16] [] t229430 = true := by
  decide +kernel
def t229429 : CertTree := (.conflictDup 1 4 6 8)
theorem t229429_ok : checkTreeNode 11 72 17 [2,1,8,12,6,7,16,5,10,4] [] [] t229429 = true := by
  decide +kernel
def t229428 : CertTree := (.dual 1 [] [])
theorem t229428_ok : checkTreeNode 11 72 17 [2,1,8,12,6,7,0,5,10,4] [16] [] t229428 = true := by
  decide +kernel
def t227548 : CertTree := (.branch false t229430 [(3,t229431)])
theorem t227548_ok : checkTreeNode 11 72 16 [2,1,8,0,7,6,12,5,10,4] [] [] t227548 = true := by
  dsimp only [t227548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229430_ok,t229431_ok]
  decide +kernel
def t227547 : CertTree := (.branch false t229428 [(6,t229429)])
theorem t227547_ok : checkTreeNode 11 72 16 [2,1,8,12,6,7,0,5,10,4] [] [] t227547 = true := by
  dsimp only [t227547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229428_ok,t229429_ok]
  decide +kernel
def t223995 : CertTree := (.advance 7 9 t227548)
theorem t223995_ok : checkTreeNode 11 72 15 [2,1,8,0,7,6,12,5,10,4] [] [] t223995 = true := by
  dsimp only [t223995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227548_ok]
  decide +kernel
def t223994 : CertTree := (.advance 7 9 t227547)
theorem t223994_ok : checkTreeNode 11 72 15 [2,1,8,12,6,7,0,5,10,4] [] [] t223994 = true := by
  dsimp only [t223994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227547_ok]
  decide +kernel
def t215627 : CertTree := (.advance 8 10 t223995)
theorem t215627_ok : checkTreeNode 11 72 14 [2,1,8,0,7,6,12,5,10,4] [] [] t215627 = true := by
  dsimp only [t215627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223995_ok]
  decide +kernel
def t215626 : CertTree := (.conflictDup 5 7 8 10)
theorem t215626_ok : checkTreeNode 11 72 14 [2,1,8,0,6,10,7,5,13,4] [] [] t215626 = true := by
  decide +kernel
def t215625 : CertTree := (.conflictDup 1 4 5 8)
theorem t215625_ok : checkTreeNode 11 72 14 [2,1,8,13,6,10,7,5,0,4] [] [] t215625 = true := by
  decide +kernel
def t215624 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215624_ok : checkTreeNode 11 72 14 [2,1,8,0,6,10,7,5,0,4] [13] [] t215624 = true := by
  decide +kernel
def t215623 : CertTree := (.conflictDup 2 4 7 9)
theorem t215623_ok : checkTreeNode 11 72 14 [2,1,8,10,6,0,7,5,13,4] [] [] t215623 = true := by
  decide +kernel
def t215622 : CertTree := (.conflictDup 1 5 5 8)
theorem t215622_ok : checkTreeNode 11 72 14 [2,1,8,10,6,13,7,5,0,4] [] [] t215622 = true := by
  decide +kernel
def t215621 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t215621_ok : checkTreeNode 11 72 14 [2,1,8,10,6,0,7,5,0,4] [13] [] t215621 = true := by
  decide +kernel
def t215620 : CertTree := (.advance 8 10 t223994)
theorem t215620_ok : checkTreeNode 11 72 14 [2,1,8,12,6,7,0,5,10,4] [] [] t215620 = true := by
  dsimp only [t215620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223994_ok]
  decide +kernel
def t215619 : CertTree := (.conflictDup 2 4 7 10)
theorem t215619_ok : checkTreeNode 11 72 14 [2,1,7,13,6,12,9,5,11,4] [] [] t215619 = true := by
  decide +kernel
def t215618 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215618_ok : checkTreeNode 11 72 14 [2,1,7,0,6,12,9,5,11,4] [13] [] t215618 = true := by
  decide +kernel
def t198620 : CertTree := (.advance 4 6 t215627)
theorem t198620_ok : checkTreeNode 11 72 13 [2,1,8,0,7,6,12,5,10,4] [] [] t198620 = true := by
  dsimp only [t198620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215627_ok]
  decide +kernel
def t198619 : CertTree := (.conflictDup 3 5 7 10)
theorem t198619_ok : checkTreeNode 11 72 13 [2,1,8,12,7,6,0,5,10,4] [] [] t198619 = true := by
  decide +kernel
def t198618 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t198618_ok : checkTreeNode 11 72 13 [2,1,8,0,7,6,0,5,10,4] [12] [] t198618 = true := by
  decide +kernel
def t198617 : CertTree := (.conflictDup 5 7 8 10)
theorem t198617_ok : checkTreeNode 11 72 13 [2,1,8,0,7,6,10,5,12,4] [] [] t198617 = true := by
  decide +kernel
def t198616 : CertTree := (.conflictDup 1 4 5 8)
theorem t198616_ok : checkTreeNode 11 72 13 [2,1,8,12,7,6,10,5,0,4] [] [] t198616 = true := by
  decide +kernel
def t198615 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198615_ok : checkTreeNode 11 72 13 [2,1,8,0,7,6,10,5,0,4] [12] [] t198615 = true := by
  decide +kernel
def t198614 : CertTree := (.conflictDup 0 4 7 10)
theorem t198614_ok : checkTreeNode 11 72 13 [2,1,8,10,7,6,0,5,12,4] [] [] t198614 = true := by
  decide +kernel
def t198613 : CertTree := (.conflictDup 3 5 6 8)
theorem t198613_ok : checkTreeNode 11 72 13 [2,1,8,10,7,6,12,5,0,4] [] [] t198613 = true := by
  decide +kernel
def t198612 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198612_ok : checkTreeNode 11 72 13 [2,1,8,10,7,6,0,5,0,4] [12] [] t198612 = true := by
  decide +kernel
def t198611 : CertTree := (.conflictDup 4 6 7 9)
theorem t198611_ok : checkTreeNode 11 72 13 [2,1,7,0,11,6,9,5,12,4] [] [] t198611 = true := by
  decide +kernel
def t198610 : CertTree := (.conflictDup 1 4 5 8)
theorem t198610_ok : checkTreeNode 11 72 13 [2,1,7,12,11,6,9,5,0,4] [] [] t198610 = true := by
  decide +kernel
def t198609 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198609_ok : checkTreeNode 11 72 13 [2,1,7,0,11,6,9,5,0,4] [12] [] t198609 = true := by
  decide +kernel
def t198608 : CertTree := (.conflictDup 0 4 7 10)
theorem t198608_ok : checkTreeNode 11 72 13 [2,1,7,11,0,6,9,5,12,4] [] [] t198608 = true := by
  decide +kernel
def t198607 : CertTree := (.conflictDup 2 4 4 6)
theorem t198607_ok : checkTreeNode 11 72 13 [2,1,7,11,12,6,9,5,0,4] [] [] t198607 = true := by
  decide +kernel
def t198606 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t198606_ok : checkTreeNode 11 72 13 [2,1,7,11,0,6,9,5,0,4] [12] [] t198606 = true := by
  decide +kernel
def t198605 : CertTree := (.conflictDup 6 8 8 10)
theorem t198605_ok : checkTreeNode 11 72 13 [2,1,7,0,9,6,11,5,12,4] [] [] t198605 = true := by
  decide +kernel
def t198604 : CertTree := (.conflictDup 0 4 5 8)
theorem t198604_ok : checkTreeNode 11 72 13 [2,1,7,12,9,6,11,5,0,4] [] [] t198604 = true := by
  decide +kernel
def t198603 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198603_ok : checkTreeNode 11 72 13 [2,1,7,0,9,6,11,5,0,4] [12] [] t198603 = true := by
  decide +kernel
def t198602 : CertTree := (.conflictDup 0 4 7 10)
theorem t198602_ok : checkTreeNode 11 72 13 [2,1,7,11,9,6,0,5,12,4] [] [] t198602 = true := by
  decide +kernel
def t198601 : CertTree := (.conflictDup 2 4 5 7)
theorem t198601_ok : checkTreeNode 11 72 13 [2,1,7,11,9,6,12,5,0,4] [] [] t198601 = true := by
  decide +kernel
def t198600 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198600_ok : checkTreeNode 11 72 13 [2,1,7,11,9,6,0,5,0,4] [12] [] t198600 = true := by
  decide +kernel
def t198599 : CertTree := (.branch false t215624 [(3,t215625),(8,t215626)])
theorem t198599_ok : checkTreeNode 11 72 13 [2,1,8,0,6,10,7,5,0,4] [] [] t198599 = true := by
  dsimp only [t198599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215624_ok,t215625_ok,t215626_ok]
  decide +kernel
def t198598 : CertTree := (.branch false t215621 [(5,t215622),(8,t215623)])
theorem t198598_ok : checkTreeNode 11 72 13 [2,1,8,10,6,0,7,5,0,4] [] [] t198598 = true := by
  dsimp only [t198598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215621_ok,t215622_ok,t215623_ok]
  decide +kernel
def t198597 : CertTree := (.conflictDup 5 7 7 10)
theorem t198597_ok : checkTreeNode 11 72 13 [2,1,8,0,6,7,12,5,10,4] [] [] t198597 = true := by
  decide +kernel
def t198596 : CertTree := (.advance 4 6 t215620)
theorem t198596_ok : checkTreeNode 11 72 13 [2,1,8,12,6,7,0,5,10,4] [] [] t198596 = true := by
  dsimp only [t198596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215620_ok]
  decide +kernel
def t198595 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t198595_ok : checkTreeNode 11 72 13 [2,1,8,0,6,7,0,5,10,4] [12] [] t198595 = true := by
  decide +kernel
def t198594 : CertTree := (.conflictDup 5 7 7 9)
theorem t198594_ok : checkTreeNode 11 72 13 [2,1,8,0,6,7,10,5,12,4] [] [] t198594 = true := by
  decide +kernel
def t198593 : CertTree := (.conflictDup 0 4 4 7)
theorem t198593_ok : checkTreeNode 11 72 13 [2,1,8,12,6,7,10,5,0,4] [] [] t198593 = true := by
  decide +kernel
def t198592 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198592_ok : checkTreeNode 11 72 13 [2,1,8,0,6,7,10,5,0,4] [12] [] t198592 = true := by
  decide +kernel
def t198591 : CertTree := (.conflictDup 3 5 8 10)
theorem t198591_ok : checkTreeNode 11 72 13 [2,1,8,10,6,7,0,5,12,4] [] [] t198591 = true := by
  decide +kernel
def t198590 : CertTree := (.conflictDup 2 5 5 8)
theorem t198590_ok : checkTreeNode 11 72 13 [2,1,8,10,6,7,12,5,0,4] [] [] t198590 = true := by
  decide +kernel
def t198589 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198589_ok : checkTreeNode 11 72 13 [2,1,8,10,6,7,0,5,0,4] [12] [] t198589 = true := by
  decide +kernel
def t198588 : CertTree := (.branch false t215618 [(3,t215619)])
theorem t198588_ok : checkTreeNode 11 72 13 [2,1,7,0,6,12,9,5,11,4] [] [] t198588 = true := by
  dsimp only [t198588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215618_ok,t215619_ok]
  decide +kernel
def t198587 : CertTree := (.conflictDup 1 4 7 10)
theorem t198587_ok : checkTreeNode 11 72 13 [2,1,7,12,6,0,9,5,11,4] [] [] t198587 = true := by
  decide +kernel
def t198586 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198586_ok : checkTreeNode 11 72 13 [2,1,7,0,6,0,9,5,11,4] [12] [] t198586 = true := by
  decide +kernel
def t198585 : CertTree := (.conflictDup 4 6 7 9)
theorem t198585_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,9,5,12,4] [] [] t198585 = true := by
  decide +kernel
def t198584 : CertTree := (.conflictDup 2 5 5 8)
theorem t198584_ok : checkTreeNode 11 72 13 [2,1,7,12,6,11,9,5,0,4] [] [] t198584 = true := by
  decide +kernel
def t198583 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198583_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,9,5,0,4] [12] [] t198583 = true := by
  decide +kernel
def t198582 : CertTree := (.conflictDup 0 4 7 10)
theorem t198582_ok : checkTreeNode 11 72 13 [2,1,7,11,6,0,9,5,12,4] [] [] t198582 = true := by
  decide +kernel
def t198581 : CertTree := (.conflictDup 0 4 5 7)
theorem t198581_ok : checkTreeNode 11 72 13 [2,1,7,11,6,12,9,5,0,4] [] [] t198581 = true := by
  decide +kernel
def t198580 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t198580_ok : checkTreeNode 11 72 13 [2,1,7,11,6,0,9,5,0,4] [12] [] t198580 = true := by
  decide +kernel
def t198579 : CertTree := (.conflictDup 6 8 8 10)
theorem t198579_ok : checkTreeNode 11 72 13 [2,1,7,0,6,9,11,5,12,4] [] [] t198579 = true := by
  decide +kernel
def t198578 : CertTree := (.conflictDup 2 5 5 8)
theorem t198578_ok : checkTreeNode 11 72 13 [2,1,7,12,6,9,11,5,0,4] [] [] t198578 = true := by
  decide +kernel
def t198577 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198577_ok : checkTreeNode 11 72 13 [2,1,7,0,6,9,11,5,0,4] [12] [] t198577 = true := by
  decide +kernel
def t198576 : CertTree := (.conflictDup 0 4 7 10)
theorem t198576_ok : checkTreeNode 11 72 13 [2,1,7,11,6,9,0,5,12,4] [] [] t198576 = true := by
  decide +kernel
def t198575 : CertTree := (.conflictDup 3 5 6 8)
theorem t198575_ok : checkTreeNode 11 72 13 [2,1,7,11,6,9,12,5,0,4] [] [] t198575 = true := by
  decide +kernel
def t198574 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198574_ok : checkTreeNode 11 72 13 [2,1,7,11,6,9,0,5,0,4] [12] [] t198574 = true := by
  decide +kernel
def t171127 : CertTree := (.branch false t198618 [(3,t198619),(6,t198620)])
theorem t171127_ok : checkTreeNode 11 72 12 [2,1,8,0,7,6,0,5,10,4] [] [] t171127 = true := by
  dsimp only [t171127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198618_ok,t198619_ok,t198620_ok]
  decide +kernel
def t171126 : CertTree := (.branch false t198615 [(3,t198616),(8,t198617)])
theorem t171126_ok : checkTreeNode 11 72 12 [2,1,8,0,7,6,10,5,0,4] [] [] t171126 = true := by
  dsimp only [t171126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198615_ok,t198616_ok,t198617_ok]
  decide +kernel
def t171125 : CertTree := (.branch false t198612 [(6,t198613),(8,t198614)])
theorem t171125_ok : checkTreeNode 11 72 12 [2,1,8,10,7,6,0,5,0,4] [] [] t171125 = true := by
  dsimp only [t171125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198612_ok,t198613_ok,t198614_ok]
  decide +kernel
def t171124 : CertTree := (.conflictDup 5 7 8 10)
theorem t171124_ok : checkTreeNode 11 72 12 [2,1,7,0,0,6,9,5,11,4] [] [] t171124 = true := by
  decide +kernel
def t171123 : CertTree := (.branch false t198609 [(3,t198610),(8,t198611)])
theorem t171123_ok : checkTreeNode 11 72 12 [2,1,7,0,11,6,9,5,0,4] [] [] t171123 = true := by
  dsimp only [t171123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198609_ok,t198610_ok,t198611_ok]
  decide +kernel
def t171122 : CertTree := (.branch false t198606 [(4,t198607),(8,t198608)])
theorem t171122_ok : checkTreeNode 11 72 12 [2,1,7,11,0,6,9,5,0,4] [] [] t171122 = true := by
  dsimp only [t171122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198606_ok,t198607_ok,t198608_ok]
  decide +kernel
def t171121 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t171121_ok : checkTreeNode 11 72 12 [2,1,7,0,0,6,9,5,0,4] [11] [] t171121 = true := by
  decide +kernel
def t171120 : CertTree := (.conflictDup 4 6 8 10)
theorem t171120_ok : checkTreeNode 11 72 12 [2,1,7,0,9,6,0,5,11,4] [] [] t171120 = true := by
  decide +kernel
def t171119 : CertTree := (.branch false t198603 [(3,t198604),(8,t198605)])
theorem t171119_ok : checkTreeNode 11 72 12 [2,1,7,0,9,6,11,5,0,4] [] [] t171119 = true := by
  dsimp only [t171119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198603_ok,t198604_ok,t198605_ok]
  decide +kernel
def t171118 : CertTree := (.branch false t198600 [(6,t198601),(8,t198602)])
theorem t171118_ok : checkTreeNode 11 72 12 [2,1,7,11,9,6,0,5,0,4] [] [] t171118 = true := by
  dsimp only [t171118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198600_ok,t198601_ok,t198602_ok]
  decide +kernel
def t171117 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t171117_ok : checkTreeNode 11 72 12 [2,1,7,0,9,6,0,5,0,4] [11] [] t171117 = true := by
  decide +kernel
def t171116 : CertTree := (.advance 6 8 t198599)
theorem t171116_ok : checkTreeNode 11 72 12 [2,1,8,0,6,10,7,5,0,4] [] [] t171116 = true := by
  dsimp only [t171116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198599_ok]
  decide +kernel
def t171115 : CertTree := (.advance 6 8 t198598)
theorem t171115_ok : checkTreeNode 11 72 12 [2,1,8,10,6,0,7,5,0,4] [] [] t171115 = true := by
  dsimp only [t171115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198598_ok]
  decide +kernel
def t171114 : CertTree := (.branch false t198595 [(3,t198596),(6,t198597)])
theorem t171114_ok : checkTreeNode 11 72 12 [2,1,8,0,6,7,0,5,10,4] [] [] t171114 = true := by
  dsimp only [t171114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198595_ok,t198596_ok,t198597_ok]
  decide +kernel
def t171113 : CertTree := (.branch false t198592 [(3,t198593),(8,t198594)])
theorem t171113_ok : checkTreeNode 11 72 12 [2,1,8,0,6,7,10,5,0,4] [] [] t171113 = true := by
  dsimp only [t171113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198592_ok,t198593_ok,t198594_ok]
  decide +kernel
def t171112 : CertTree := (.branch false t198589 [(6,t198590),(8,t198591)])
theorem t171112_ok : checkTreeNode 11 72 12 [2,1,8,10,6,7,0,5,0,4] [] [] t171112 = true := by
  dsimp only [t171112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198589_ok,t198590_ok,t198591_ok]
  decide +kernel
def t171111 : CertTree := (.branch false t198586 [(3,t198587),(5,t198588)])
theorem t171111_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,9,5,11,4] [] [] t171111 = true := by
  dsimp only [t171111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198586_ok,t198587_ok,t198588_ok]
  decide +kernel
def t171110 : CertTree := (.branch false t198583 [(3,t198584),(8,t198585)])
theorem t171110_ok : checkTreeNode 11 72 12 [2,1,7,0,6,11,9,5,0,4] [] [] t171110 = true := by
  dsimp only [t171110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198583_ok,t198584_ok,t198585_ok]
  decide +kernel
def t171109 : CertTree := (.branch false t198580 [(5,t198581),(8,t198582)])
theorem t171109_ok : checkTreeNode 11 72 12 [2,1,7,11,6,0,9,5,0,4] [] [] t171109 = true := by
  dsimp only [t171109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198580_ok,t198581_ok,t198582_ok]
  decide +kernel
def t171108 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t171108_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,9,5,0,4] [11] [] t171108 = true := by
  decide +kernel
def t171107 : CertTree := (.conflictDup 4 6 8 10)
theorem t171107_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,0,5,11,4] [] [] t171107 = true := by
  decide +kernel
def t171106 : CertTree := (.branch false t198577 [(3,t198578),(8,t198579)])
theorem t171106_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,11,5,0,4] [] [] t171106 = true := by
  dsimp only [t171106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198577_ok,t198578_ok,t198579_ok]
  decide +kernel
def t171105 : CertTree := (.branch false t198574 [(6,t198575),(8,t198576)])
theorem t171105_ok : checkTreeNode 11 72 12 [2,1,7,11,6,9,0,5,0,4] [] [] t171105 = true := by
  dsimp only [t171105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198574_ok,t198575_ok,t198576_ok]
  decide +kernel
def t171104 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t171104_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,0,5,0,4] [11] [] t171104 = true := by
  decide +kernel
def t135462 : CertTree := (.conflictDup 3 5 5 8)
theorem t135462_ok : checkTreeNode 11 72 11 [2,1,0,10,9,6,8,5,7,4] [] [] t135462 = true := by
  decide +kernel
def t135461 : CertTree := (.conflictDup 1 3 8 10)
theorem t135461_ok : checkTreeNode 11 72 11 [2,1,10,0,9,6,8,5,7,4] [] [] t135461 = true := by
  decide +kernel
def t135460 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135460_ok : checkTreeNode 11 72 11 [2,1,0,0,9,6,8,5,7,4] [10] [] t135460 = true := by
  decide +kernel
def t135459 : CertTree := (.conflictDup 4 6 7 10)
theorem t135459_ok : checkTreeNode 11 72 11 [2,1,0,9,10,6,8,5,7,4] [] [] t135459 = true := by
  decide +kernel
def t135458 : CertTree := (.conflictDup 1 3 8 10)
theorem t135458_ok : checkTreeNode 11 72 11 [2,1,10,9,0,6,8,5,7,4] [] [] t135458 = true := by
  decide +kernel
def t135457 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135457_ok : checkTreeNode 11 72 11 [2,1,0,9,0,6,8,5,7,4] [10] [] t135457 = true := by
  decide +kernel
def t135456 : CertTree := (.conflictDup 5 7 7 10)
theorem t135456_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,10,5,7,4] [] [] t135456 = true := by
  decide +kernel
def t135455 : CertTree := (.conflictDup 1 3 8 10)
theorem t135455_ok : checkTreeNode 11 72 11 [2,1,10,9,8,6,0,5,7,4] [] [] t135455 = true := by
  decide +kernel
def t135454 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t135454_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,0,5,7,4] [10] [] t135454 = true := by
  decide +kernel
def t135453 : CertTree := (.conflictDup 4 6 7 10)
theorem t135453_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,9,5,7,4] [] [] t135453 = true := by
  decide +kernel
def t135452 : CertTree := (.conflictDup 1 3 8 10)
theorem t135452_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,9,5,7,4] [] [] t135452 = true := by
  decide +kernel
def t135451 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135451_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,9,5,7,4] [10] [] t135451 = true := by
  decide +kernel
def t135450 : CertTree := (.conflictDup 5 7 7 10)
theorem t135450_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,10,5,7,4] [] [] t135450 = true := by
  decide +kernel
def t135449 : CertTree := (.conflictDup 1 3 8 10)
theorem t135449_ok : checkTreeNode 11 72 11 [2,1,10,8,9,6,0,5,7,4] [] [] t135449 = true := by
  decide +kernel
def t135448 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t135448_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,0,5,7,4] [10] [] t135448 = true := by
  decide +kernel
def t135447 : CertTree := (.conflictDup 4 6 8 10)
theorem t135447_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,7,5,10,4] [] [] t135447 = true := by
  decide +kernel
def t135446 : CertTree := (.conflictDup 0 3 5 7)
theorem t135446_ok : checkTreeNode 11 72 11 [2,1,10,9,8,6,7,5,0,4] [] [] t135446 = true := by
  decide +kernel
def t135445 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135445_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,7,5,0,4] [10] [] t135445 = true := by
  decide +kernel
def t135444 : CertTree := (.conflictDup 4 6 7 9)
theorem t135444_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,7,5,10,4] [] [] t135444 = true := by
  decide +kernel
def t135443 : CertTree := (.conflictDup 2 4 5 8)
theorem t135443_ok : checkTreeNode 11 72 11 [2,1,10,8,9,6,7,5,0,4] [] [] t135443 = true := by
  decide +kernel
def t135442 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135442_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,7,5,0,4] [10] [] t135442 = true := by
  decide +kernel
def t135441 : CertTree := (.advance 0 3 t171127)
theorem t135441_ok : checkTreeNode 11 72 11 [2,1,8,0,7,6,0,5,10,4] [] [] t135441 = true := by
  dsimp only [t135441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171127_ok]
  decide +kernel
def t135440 : CertTree := (.advance 0 3 t171126)
theorem t135440_ok : checkTreeNode 11 72 11 [2,1,8,0,7,6,10,5,0,4] [] [] t135440 = true := by
  dsimp only [t135440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171126_ok]
  decide +kernel
def t135439 : CertTree := (.advance 0 3 t171125)
theorem t135439_ok : checkTreeNode 11 72 11 [2,1,8,10,7,6,0,5,0,4] [] [] t135439 = true := by
  dsimp only [t135439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171125_ok]
  decide +kernel
def t135438 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t135438_ok : checkTreeNode 11 72 11 [2,1,8,0,7,6,0,5,0,4] [10] [] t135438 = true := by
  decide +kernel
def t135437 : CertTree := (.conflictDup 3 5 7 10)
theorem t135437_ok : checkTreeNode 11 72 11 [2,1,0,7,10,6,9,5,8,4] [] [] t135437 = true := by
  decide +kernel
def t135436 : CertTree := (.conflictDup 2 4 7 10)
theorem t135436_ok : checkTreeNode 11 72 11 [2,1,10,7,0,6,9,5,8,4] [] [] t135436 = true := by
  decide +kernel
def t135435 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135435_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,9,5,8,4] [10] [] t135435 = true := by
  decide +kernel
def t135434 : CertTree := (.conflictDup 4 6 6 8)
theorem t135434_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,10,5,8,4] [] [] t135434 = true := by
  decide +kernel
def t135433 : CertTree := (.conflictDup 2 4 7 10)
theorem t135433_ok : checkTreeNode 11 72 11 [2,1,10,7,9,6,0,5,8,4] [] [] t135433 = true := by
  decide +kernel
def t135432 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t135432_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,0,5,8,4] [10] [] t135432 = true := by
  decide +kernel
def t135431 : CertTree := (.conflictDup 5 7 8 10)
theorem t135431_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,8,5,10,4] [] [] t135431 = true := by
  decide +kernel
def t135430 : CertTree := (.conflictDup 0 3 6 8)
theorem t135430_ok : checkTreeNode 11 72 11 [2,1,10,7,9,6,8,5,0,4] [] [] t135430 = true := by
  decide +kernel
def t135429 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135429_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,8,5,0,4] [10] [] t135429 = true := by
  decide +kernel
def t135428 : CertTree := (.branch false t171121 [(3,t171122),(4,t171123),(8,t171124)])
theorem t135428_ok : checkTreeNode 11 72 11 [2,1,7,0,0,6,9,5,0,4] [] [] t135428 = true := by
  dsimp only [t135428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171121_ok,t171122_ok,t171123_ok,t171124_ok]
  decide +kernel
def t135427 : CertTree := (.branch false t171117 [(3,t171118),(6,t171119),(8,t171120)])
theorem t135427_ok : checkTreeNode 11 72 11 [2,1,7,0,9,6,0,5,0,4] [] [] t135427 = true := by
  dsimp only [t135427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171117_ok,t171118_ok,t171119_ok,t171120_ok]
  decide +kernel
def t135426 : CertTree := (.conflictDup 3 5 7 10)
theorem t135426_ok : checkTreeNode 11 72 11 [2,1,0,10,6,9,8,5,7,4] [] [] t135426 = true := by
  decide +kernel
def t135425 : CertTree := (.conflictDup 1 3 8 10)
theorem t135425_ok : checkTreeNode 11 72 11 [2,1,10,0,6,9,8,5,7,4] [] [] t135425 = true := by
  decide +kernel
def t135424 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135424_ok : checkTreeNode 11 72 11 [2,1,0,0,6,9,8,5,7,4] [10] [] t135424 = true := by
  decide +kernel
def t135423 : CertTree := (.conflictDup 4 6 7 10)
theorem t135423_ok : checkTreeNode 11 72 11 [2,1,0,9,6,10,8,5,7,4] [] [] t135423 = true := by
  decide +kernel
def t135422 : CertTree := (.conflictDup 1 3 8 10)
theorem t135422_ok : checkTreeNode 11 72 11 [2,1,10,9,6,0,8,5,7,4] [] [] t135422 = true := by
  decide +kernel
def t135421 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135421_ok : checkTreeNode 11 72 11 [2,1,0,9,6,0,8,5,7,4] [10] [] t135421 = true := by
  decide +kernel
def t135420 : CertTree := (.conflictDup 3 5 6 8)
theorem t135420_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,10,5,7,4] [] [] t135420 = true := by
  decide +kernel
def t135419 : CertTree := (.conflictDup 1 3 8 10)
theorem t135419_ok : checkTreeNode 11 72 11 [2,1,10,9,6,8,0,5,7,4] [] [] t135419 = true := by
  decide +kernel
def t135418 : CertTree := (.dual 9999 [(3333,p 0x39ce1c318818c2),(3334,p 0x39ce)] [])
theorem t135418_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,0,5,7,4] [10] [] t135418 = true := by
  decide +kernel
def t135417 : CertTree := (.conflictDup 4 6 6 8)
theorem t135417_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,10,5,7,4] [] [] t135417 = true := by
  decide +kernel
def t135416 : CertTree := (.conflictDup 1 3 8 10)
theorem t135416_ok : checkTreeNode 11 72 11 [2,1,10,8,6,9,0,5,7,4] [] [] t135416 = true := by
  decide +kernel
def t135415 : CertTree := (.dual 9999 [(3333,p 0x39ce1c318818c2),(3334,p 0x39ce)] [])
theorem t135415_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,0,5,7,4] [10] [] t135415 = true := by
  decide +kernel
def t135414 : CertTree := (.conflictDup 3 5 8 10)
theorem t135414_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,7,5,10,4] [] [] t135414 = true := by
  decide +kernel
def t135413 : CertTree := (.conflictDup 0 4 5 8)
theorem t135413_ok : checkTreeNode 11 72 11 [2,1,10,8,6,9,7,5,0,4] [] [] t135413 = true := by
  decide +kernel
def t135412 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135412_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,7,5,0,4] [10] [] t135412 = true := by
  decide +kernel
def t135411 : CertTree := (.dual 2 [(2,p 0x63182108)] [])
theorem t135411_ok : checkTreeNode 11 72 11 [2,1,8,0,6,0,7,5,10,4] [] [] t135411 = true := by
  decide +kernel
def t135410 : CertTree := (.advance 0 3 t171116)
theorem t135410_ok : checkTreeNode 11 72 11 [2,1,8,0,6,10,7,5,0,4] [] [] t135410 = true := by
  dsimp only [t135410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171116_ok]
  decide +kernel
def t135409 : CertTree := (.advance 0 3 t171115)
theorem t135409_ok : checkTreeNode 11 72 11 [2,1,8,10,6,0,7,5,0,4] [] [] t135409 = true := by
  dsimp only [t135409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171115_ok]
  decide +kernel
def t135408 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t135408_ok : checkTreeNode 11 72 11 [2,1,8,0,6,0,7,5,0,4] [10] [] t135408 = true := by
  decide +kernel
def t135407 : CertTree := (.advance 0 3 t171114)
theorem t135407_ok : checkTreeNode 11 72 11 [2,1,8,0,6,7,0,5,10,4] [] [] t135407 = true := by
  dsimp only [t135407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171114_ok]
  decide +kernel
def t135406 : CertTree := (.advance 0 3 t171113)
theorem t135406_ok : checkTreeNode 11 72 11 [2,1,8,0,6,7,10,5,0,4] [] [] t135406 = true := by
  dsimp only [t135406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171113_ok]
  decide +kernel
def t135405 : CertTree := (.advance 0 3 t171112)
theorem t135405_ok : checkTreeNode 11 72 11 [2,1,8,10,6,7,0,5,0,4] [] [] t135405 = true := by
  dsimp only [t135405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171112_ok]
  decide +kernel
def t135404 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t135404_ok : checkTreeNode 11 72 11 [2,1,8,0,6,7,0,5,0,4] [10] [] t135404 = true := by
  decide +kernel
def t135403 : CertTree := (.branch false t171108 [(3,t171109),(5,t171110),(8,t171111)])
theorem t135403_ok : checkTreeNode 11 72 11 [2,1,7,0,6,0,9,5,0,4] [] [] t135403 = true := by
  dsimp only [t135403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171108_ok,t171109_ok,t171110_ok,t171111_ok]
  decide +kernel
def t135402 : CertTree := (.branch false t171104 [(3,t171105),(6,t171106),(8,t171107)])
theorem t135402_ok : checkTreeNode 11 72 11 [2,1,7,0,6,9,0,5,0,4] [] [] t135402 = true := by
  dsimp only [t135402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171104_ok,t171105_ok,t171106_ok,t171107_ok]
  decide +kernel
def t96646 : CertTree := (.branch false t135460 [(2,t135461),(3,t135462)])
theorem t96646_ok : checkTreeNode 11 72 10 [2,1,0,0,9,6,8,5,7,4] [] [] t96646 = true := by
  dsimp only [t96646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135460_ok,t135461_ok,t135462_ok]
  decide +kernel
def t96645 : CertTree := (.branch false t135457 [(2,t135458),(4,t135459)])
theorem t96645_ok : checkTreeNode 11 72 10 [2,1,0,9,0,6,8,5,7,4] [] [] t96645 = true := by
  dsimp only [t96645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135457_ok,t135458_ok,t135459_ok]
  decide +kernel
def t96644 : CertTree := (.conflictDup 0 3 7 9)
theorem t96644_ok : checkTreeNode 11 72 10 [2,1,9,0,0,6,8,5,7,4] [] [] t96644 = true := by
  decide +kernel
def t96643 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t96643_ok : checkTreeNode 11 72 10 [2,1,0,0,0,6,8,5,7,4] [9] [] t96643 = true := by
  decide +kernel
def t96642 : CertTree := (.conflictDup 4 6 6 8)
theorem t96642_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,9,5,7,4] [] [] t96642 = true := by
  decide +kernel
def t96641 : CertTree := (.branch false t135454 [(2,t135455),(6,t135456)])
theorem t96641_ok : checkTreeNode 11 72 10 [2,1,0,9,8,6,0,5,7,4] [] [] t96641 = true := by
  dsimp only [t96641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135454_ok,t135455_ok,t135456_ok]
  decide +kernel
def t96640 : CertTree := (.conflictDup 0 3 7 9)
theorem t96640_ok : checkTreeNode 11 72 10 [2,1,9,0,8,6,0,5,7,4] [] [] t96640 = true := by
  decide +kernel
def t96639 : CertTree := (.dual 9 [(1,p 0x890730b1c318818c2),(1,p 0x78e730b1c318818c2),(1,p 0x78e73091c318818c2),(1,p 0x739c2108)] [])
theorem t96639_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,0,5,7,4] [9] [] t96639 = true := by
  decide +kernel
def t96638 : CertTree := (.branch false t135451 [(2,t135452),(4,t135453)])
theorem t96638_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,9,5,7,4] [] [] t96638 = true := by
  dsimp only [t96638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135451_ok,t135452_ok,t135453_ok]
  decide +kernel
def t96637 : CertTree := (.branch false t135448 [(2,t135449),(6,t135450)])
theorem t96637_ok : checkTreeNode 11 72 10 [2,1,0,8,9,6,0,5,7,4] [] [] t96637 = true := by
  dsimp only [t96637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135448_ok,t135449_ok,t135450_ok]
  decide +kernel
def t96636 : CertTree := (.conflictDup 0 3 7 9)
theorem t96636_ok : checkTreeNode 11 72 10 [2,1,9,8,0,6,0,5,7,4] [] [] t96636 = true := by
  decide +kernel
def t96635 : CertTree := (.dual 9 [(1,p 0x1120e61a29481c318818c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x3c7398314a1c318818c2),(1,p 0x739c294a)] [])
theorem t96635_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,0,5,7,4] [9] [] t96635 = true := by
  decide +kernel
def t96634 : CertTree := (.conflictDup 5 7 8 10)
theorem t96634_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,7,5,9,4] [] [] t96634 = true := by
  decide +kernel
def t96633 : CertTree := (.branch false t135445 [(2,t135446),(8,t135447)])
theorem t96633_ok : checkTreeNode 11 72 10 [2,1,0,9,8,6,7,5,0,4] [] [] t96633 = true := by
  dsimp only [t96633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135445_ok,t135446_ok,t135447_ok]
  decide +kernel
def t96632 : CertTree := (.conflictDup 0 3 6 8)
theorem t96632_ok : checkTreeNode 11 72 10 [2,1,9,0,8,6,7,5,0,4] [] [] t96632 = true := by
  decide +kernel
def t96631 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96631_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,7,5,0,4] [9] [] t96631 = true := by
  decide +kernel
def t96630 : CertTree := (.conflictDup 5 7 8 10)
theorem t96630_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,7,5,9,4] [] [] t96630 = true := by
  decide +kernel
def t96629 : CertTree := (.branch false t135442 [(2,t135443),(8,t135444)])
theorem t96629_ok : checkTreeNode 11 72 10 [2,1,0,8,9,6,7,5,0,4] [] [] t96629 = true := by
  dsimp only [t96629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135442_ok,t135443_ok,t135444_ok]
  decide +kernel
def t96628 : CertTree := (.conflictDup 0 3 6 8)
theorem t96628_ok : checkTreeNode 11 72 10 [2,1,9,8,0,6,7,5,0,4] [] [] t96628 = true := by
  decide +kernel
def t96627 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96627_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,7,5,0,4] [9] [] t96627 = true := by
  decide +kernel
def t96626 : CertTree := (.conflictDup 4 6 8 10)
theorem t96626_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,0,5,9,4] [] [] t96626 = true := by
  decide +kernel
def t96625 : CertTree := (.conflictDup 3 5 5 7)
theorem t96625_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,9,5,0,4] [] [] t96625 = true := by
  decide +kernel
def t96624 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t96624_ok : checkTreeNode 11 72 10 [2,1,9,8,7,6,0,5,0,4] [] [] t96624 = true := by
  decide +kernel
def t96623 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t96623_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,0,5,0,4] [9] [] t96623 = true := by
  decide +kernel
def t96622 : CertTree := (.branch false t135438 [(3,t135439),(6,t135440),(8,t135441)])
theorem t96622_ok : checkTreeNode 11 72 10 [2,1,8,0,7,6,0,5,0,4] [] [] t96622 = true := by
  dsimp only [t96622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135438_ok,t135439_ok,t135440_ok,t135441_ok]
  decide +kernel
def t96621 : CertTree := (.branch false t135435 [(2,t135436),(4,t135437)])
theorem t96621_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,9,5,8,4] [] [] t96621 = true := by
  dsimp only [t96621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135435_ok,t135436_ok,t135437_ok]
  decide +kernel
def t96620 : CertTree := (.branch false t135432 [(2,t135433),(6,t135434)])
theorem t96620_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,0,5,8,4] [] [] t96620 = true := by
  dsimp only [t96620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135432_ok,t135433_ok,t135434_ok]
  decide +kernel
def t96619 : CertTree := (.conflictDup 0 3 8 10)
theorem t96619_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,0,5,8,4] [] [] t96619 = true := by
  decide +kernel
def t96618 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96618_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,0,5,8,4] [9] [] t96618 = true := by
  decide +kernel
def t96617 : CertTree := (.conflictDup 6 8 8 10)
theorem t96617_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,8,5,9,4] [] [] t96617 = true := by
  decide +kernel
def t96616 : CertTree := (.branch false t135429 [(2,t135430),(8,t135431)])
theorem t96616_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,8,5,0,4] [] [] t96616 = true := by
  dsimp only [t96616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135429_ok,t135430_ok,t135431_ok]
  decide +kernel
def t96615 : CertTree := (.conflictDup 0 4 5 8)
theorem t96615_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,8,5,0,4] [] [] t96615 = true := by
  decide +kernel
def t96614 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96614_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,8,5,0,4] [9] [] t96614 = true := by
  decide +kernel
def t96613 : CertTree := (.conflictDup 4 6 7 9)
theorem t96613_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,0,5,9,4] [] [] t96613 = true := by
  decide +kernel
def t96612 : CertTree := (.conflictDup 4 6 6 8)
theorem t96612_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,9,5,0,4] [] [] t96612 = true := by
  decide +kernel
def t96611 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t96611_ok : checkTreeNode 11 72 10 [2,1,9,7,8,6,0,5,0,4] [] [] t96611 = true := by
  decide +kernel
def t96610 : CertTree := (.dual 20 [(1,p 0x54a4a0a92730839441c834518828c2),(1,p 0x54a4a0a90730839439c834518828c2),(7,p 0x4a52)] [])
theorem t96610_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,0,5,0,4] [9] [] t96610 = true := by
  decide +kernel
def t96609 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t96609_ok : checkTreeNode 11 72 10 [2,1,7,0,0,6,0,5,9,4] [] [] t96609 = true := by
  decide +kernel
def t96608 : CertTree := (.advance 0 3 t135428)
theorem t96608_ok : checkTreeNode 11 72 10 [2,1,7,0,0,6,9,5,0,4] [] [] t96608 = true := by
  dsimp only [t96608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135428_ok]
  decide +kernel
def t96607 : CertTree := (.advance 0 3 t135427)
theorem t96607_ok : checkTreeNode 11 72 10 [2,1,7,0,9,6,0,5,0,4] [] [] t96607 = true := by
  dsimp only [t96607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135427_ok]
  decide +kernel
def t96606 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t96606_ok : checkTreeNode 11 72 10 [2,1,7,9,0,6,0,5,0,4] [] [] t96606 = true := by
  decide +kernel
def t96605 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t96605_ok : checkTreeNode 11 72 10 [2,1,7,0,0,6,0,5,0,4] [9] [] t96605 = true := by
  decide +kernel
def t96604 : CertTree := (.branch false t135424 [(2,t135425),(3,t135426)])
theorem t96604_ok : checkTreeNode 11 72 10 [2,1,0,0,6,9,8,5,7,4] [] [] t96604 = true := by
  dsimp only [t96604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135424_ok,t135425_ok,t135426_ok]
  decide +kernel
def t96603 : CertTree := (.branch false t135421 [(2,t135422),(5,t135423)])
theorem t96603_ok : checkTreeNode 11 72 10 [2,1,0,9,6,0,8,5,7,4] [] [] t96603 = true := by
  dsimp only [t96603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135421_ok,t135422_ok,t135423_ok]
  decide +kernel
def t96602 : CertTree := (.conflictDup 0 3 7 9)
theorem t96602_ok : checkTreeNode 11 72 10 [2,1,9,0,6,0,8,5,7,4] [] [] t96602 = true := by
  decide +kernel
def t96601 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96601_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,8,5,7,4] [9] [] t96601 = true := by
  decide +kernel
def t96600 : CertTree := (.conflictDup 4 6 6 8)
theorem t96600_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,9,5,7,4] [] [] t96600 = true := by
  decide +kernel
def t96599 : CertTree := (.branch false t135418 [(2,t135419),(6,t135420)])
theorem t96599_ok : checkTreeNode 11 72 10 [2,1,0,9,6,8,0,5,7,4] [] [] t96599 = true := by
  dsimp only [t96599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135418_ok,t135419_ok,t135420_ok]
  decide +kernel
def t96598 : CertTree := (.conflictDup 0 3 7 9)
theorem t96598_ok : checkTreeNode 11 72 10 [2,1,9,0,6,8,0,5,7,4] [] [] t96598 = true := by
  decide +kernel
def t96597 : CertTree := (.dual 9 [(1,p 0x890730b1c318818c2),(1,p 0x78e730b1c318818c2),(1,p 0x78e73091c318818c2),(1,p 0x739c2108)] [])
theorem t96597_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,0,5,7,4] [9] [] t96597 = true := by
  decide +kernel
def t96596 : CertTree := (.conflictDup 3 5 6 8)
theorem t96596_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,9,5,7,4] [] [] t96596 = true := by
  decide +kernel
def t96595 : CertTree := (.branch false t135415 [(2,t135416),(6,t135417)])
theorem t96595_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,0,5,7,4] [] [] t96595 = true := by
  dsimp only [t96595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135415_ok,t135416_ok,t135417_ok]
  decide +kernel
def t96594 : CertTree := (.conflictDup 0 3 7 9)
theorem t96594_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,0,5,7,4] [] [] t96594 = true := by
  decide +kernel
def t96593 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t96593_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,0,5,7,4] [9] [] t96593 = true := by
  decide +kernel
def t96592 : CertTree := (.conflictDup 4 6 7 9)
theorem t96592_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,7,5,9,4] [] [] t96592 = true := by
  decide +kernel
def t96591 : CertTree := (.conflictDup 3 5 5 7)
theorem t96591_ok : checkTreeNode 11 72 10 [2,1,0,9,6,8,7,5,0,4] [] [] t96591 = true := by
  decide +kernel
def t96590 : CertTree := (.conflictDup 0 3 6 8)
theorem t96590_ok : checkTreeNode 11 72 10 [2,1,9,0,6,8,7,5,0,4] [] [] t96590 = true := by
  decide +kernel
def t96589 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96589_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,7,5,0,4] [9] [] t96589 = true := by
  decide +kernel
def t96588 : CertTree := (.conflictDup 3 5 7 9)
theorem t96588_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,7,5,9,4] [] [] t96588 = true := by
  decide +kernel
def t96587 : CertTree := (.branch false t135412 [(2,t135413),(8,t135414)])
theorem t96587_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,7,5,0,4] [] [] t96587 = true := by
  dsimp only [t96587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135412_ok,t135413_ok,t135414_ok]
  decide +kernel
def t96586 : CertTree := (.conflictDup 0 3 6 8)
theorem t96586_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,7,5,0,4] [] [] t96586 = true := by
  decide +kernel
def t96585 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96585_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,7,5,0,4] [9] [] t96585 = true := by
  decide +kernel
def t96584 : CertTree := (.branch false t135408 [(3,t135409),(5,t135410),(8,t135411)])
theorem t96584_ok : checkTreeNode 11 72 10 [2,1,8,0,6,0,7,5,0,4] [] [] t96584 = true := by
  dsimp only [t96584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135408_ok,t135409_ok,t135410_ok,t135411_ok]
  decide +kernel
def t96583 : CertTree := (.conflictDup 4 6 8 10)
theorem t96583_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,0,5,9,4] [] [] t96583 = true := by
  decide +kernel
def t96582 : CertTree := (.conflictDup 3 5 6 8)
theorem t96582_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,9,5,0,4] [] [] t96582 = true := by
  decide +kernel
def t96581 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t96581_ok : checkTreeNode 11 72 10 [2,1,9,8,6,7,0,5,0,4] [] [] t96581 = true := by
  decide +kernel
def t96580 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t96580_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,0,5,0,4] [9] [] t96580 = true := by
  decide +kernel
def t96579 : CertTree := (.branch false t135404 [(3,t135405),(6,t135406),(8,t135407)])
theorem t96579_ok : checkTreeNode 11 72 10 [2,1,8,0,6,7,0,5,0,4] [] [] t96579 = true := by
  dsimp only [t96579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135404_ok,t135405_ok,t135406_ok,t135407_ok]
  decide +kernel
def t96578 : CertTree := (.conflictDup 3 5 8 10)
theorem t96578_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,0,5,9,4] [] [] t96578 = true := by
  decide +kernel
def t96577 : CertTree := (.conflictDup 4 6 6 8)
theorem t96577_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,9,5,0,4] [] [] t96577 = true := by
  decide +kernel
def t96576 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t96576_ok : checkTreeNode 11 72 10 [2,1,9,7,6,8,0,5,0,4] [] [] t96576 = true := by
  decide +kernel
def t96575 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t96575_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,0,5,0,4] [9] [] t96575 = true := by
  decide +kernel
def t96574 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t96574_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,0,5,9,4] [] [] t96574 = true := by
  decide +kernel
def t96573 : CertTree := (.advance 0 3 t135403)
theorem t96573_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,9,5,0,4] [] [] t96573 = true := by
  dsimp only [t96573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135403_ok]
  decide +kernel
def t96572 : CertTree := (.advance 0 3 t135402)
theorem t96572_ok : checkTreeNode 11 72 10 [2,1,7,0,6,9,0,5,0,4] [] [] t96572 = true := by
  dsimp only [t96572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135402_ok]
  decide +kernel
def t96571 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t96571_ok : checkTreeNode 11 72 10 [2,1,7,9,6,0,0,5,0,4] [] [] t96571 = true := by
  decide +kernel
def t96570 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t96570_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,0,5,0,4] [9] [] t96570 = true := by
  decide +kernel
def t59017 : CertTree := (.branch false t96643 [(2,t96644),(3,t96645),(4,t96646)])
theorem t59017_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,8,5,7,4] [] [] t59017 = true := by
  dsimp only [t59017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96643_ok,t96644_ok,t96645_ok,t96646_ok]
  decide +kernel
def t59016 : CertTree := (.branch false t96639 [(2,t96640),(3,t96641),(6,t96642)])
theorem t59016_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,0,5,7,4] [] [] t59016 = true := by
  dsimp only [t59016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96639_ok,t96640_ok,t96641_ok,t96642_ok]
  decide +kernel
def t59015 : CertTree := (.branch false t96635 [(2,t96636),(4,t96637),(6,t96638)])
theorem t59015_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,0,5,7,4] [] [] t59015 = true := by
  dsimp only [t59015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96635_ok,t96636_ok,t96637_ok,t96638_ok]
  decide +kernel
def t59014 : CertTree := (.conflictDup 0 3 8 10)
theorem t59014_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,0,5,7,4] [] [] t59014 = true := by
  decide +kernel
def t59013 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t59013_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,0,5,7,4] [8] [] t59013 = true := by
  decide +kernel
def t59012 : CertTree := (.conflictDup 6 8 8 10)
theorem t59012_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,7,5,8,4] [] [] t59012 = true := by
  decide +kernel
def t59011 : CertTree := (.branch false t96631 [(2,t96632),(3,t96633),(8,t96634)])
theorem t59011_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,7,5,0,4] [] [] t59011 = true := by
  dsimp only [t59011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96631_ok,t96632_ok,t96633_ok,t96634_ok]
  decide +kernel
def t59010 : CertTree := (.branch false t96627 [(2,t96628),(4,t96629),(8,t96630)])
theorem t59010_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,7,5,0,4] [] [] t59010 = true := by
  dsimp only [t59010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96627_ok,t96628_ok,t96629_ok,t96630_ok]
  decide +kernel
def t59009 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t59009_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,7,5,0,4] [] [] t59009 = true := by
  decide +kernel
def t59008 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t59008_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,7,5,0,4] [8] [] t59008 = true := by
  decide +kernel
def t59007 : CertTree := (.conflictDup 4 6 7 9)
theorem t59007_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,5,8,4] [] [] t59007 = true := by
  decide +kernel
def t59006 : CertTree := (.conflictDup 4 6 6 8)
theorem t59006_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,8,5,0,4] [] [] t59006 = true := by
  decide +kernel
def t59005 : CertTree := (.branch false t96623 [(2,t96624),(6,t96625),(8,t96626)])
theorem t59005_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,0,5,0,4] [] [] t59005 = true := by
  dsimp only [t59005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96623_ok,t96624_ok,t96625_ok,t96626_ok]
  decide +kernel
def t59004 : CertTree := (.advance 1 3 t96622)
theorem t59004_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,0,5,0,4] [] [] t59004 = true := by
  dsimp only [t59004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96622_ok]
  decide +kernel
def t59003 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t59003_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,5,0,4] [8] [] t59003 = true := by
  decide +kernel
def t59002 : CertTree := (.branch false t96618 [(2,t96619),(4,t96620),(6,t96621)])
theorem t59002_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,5,8,4] [] [] t59002 = true := by
  dsimp only [t59002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96618_ok,t96619_ok,t96620_ok,t96621_ok]
  decide +kernel
def t59001 : CertTree := (.branch false t96614 [(2,t96615),(4,t96616),(8,t96617)])
theorem t59001_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,8,5,0,4] [] [] t59001 = true := by
  dsimp only [t59001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96614_ok,t96615_ok,t96616_ok,t96617_ok]
  decide +kernel
def t59000 : CertTree := (.branch false t96610 [(2,t96611),(6,t96612),(8,t96613)])
theorem t59000_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,0,5,0,4] [] [] t59000 = true := by
  dsimp only [t59000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96610_ok,t96611_ok,t96612_ok,t96613_ok]
  decide +kernel
def t58999 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t58999_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,0,5,0,4] [] [] t58999 = true := by
  decide +kernel
def t58998 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t58998_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,5,0,4] [8] [] t58998 = true := by
  decide +kernel
def t58997 : CertTree := (.branch false t96605 [(3,t96606),(4,t96607),(6,t96608),(8,t96609)])
theorem t58997_ok : checkTreeNode 11 72 9 [2,1,7,0,0,6,0,5,0,4] [] [] t58997 = true := by
  dsimp only [t58997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96605_ok,t96606_ok,t96607_ok,t96608_ok,t96609_ok]
  decide +kernel
def t58996 : CertTree := (.branch false t96601 [(2,t96602),(3,t96603),(5,t96604)])
theorem t58996_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,8,5,7,4] [] [] t58996 = true := by
  dsimp only [t58996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96601_ok,t96602_ok,t96603_ok,t96604_ok]
  decide +kernel
def t58995 : CertTree := (.branch false t96597 [(2,t96598),(3,t96599),(6,t96600)])
theorem t58995_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,0,5,7,4] [] [] t58995 = true := by
  dsimp only [t58995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96597_ok,t96598_ok,t96599_ok,t96600_ok]
  decide +kernel
def t58994 : CertTree := (.branch false t96593 [(2,t96594),(5,t96595),(6,t96596)])
theorem t58994_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,0,5,7,4] [] [] t58994 = true := by
  dsimp only [t58994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96593_ok,t96594_ok,t96595_ok,t96596_ok]
  decide +kernel
def t58993 : CertTree := (.conflictDup 0 3 8 10)
theorem t58993_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,0,5,7,4] [] [] t58993 = true := by
  decide +kernel
def t58992 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58992_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,0,5,7,4] [8] [] t58992 = true := by
  decide +kernel
def t58991 : CertTree := (.conflictDup 6 8 8 10)
theorem t58991_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,7,5,8,4] [] [] t58991 = true := by
  decide +kernel
def t58990 : CertTree := (.branch false t96589 [(2,t96590),(3,t96591),(8,t96592)])
theorem t58990_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,7,5,0,4] [] [] t58990 = true := by
  dsimp only [t58990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96589_ok,t96590_ok,t96591_ok,t96592_ok]
  decide +kernel
def t58989 : CertTree := (.branch false t96585 [(2,t96586),(5,t96587),(8,t96588)])
theorem t58989_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,7,5,0,4] [] [] t58989 = true := by
  dsimp only [t58989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96585_ok,t96586_ok,t96587_ok,t96588_ok]
  decide +kernel
def t58988 : CertTree := (.advance 1 3 t96584)
theorem t58988_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,7,5,0,4] [] [] t58988 = true := by
  dsimp only [t58988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96584_ok]
  decide +kernel
def t58987 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t58987_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,7,5,0,4] [8] [] t58987 = true := by
  decide +kernel
def t58986 : CertTree := (.conflictDup 4 6 7 9)
theorem t58986_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,5,8,4] [] [] t58986 = true := by
  decide +kernel
def t58985 : CertTree := (.conflictDup 4 6 6 8)
theorem t58985_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,8,5,0,4] [] [] t58985 = true := by
  decide +kernel
def t58984 : CertTree := (.branch false t96580 [(2,t96581),(6,t96582),(8,t96583)])
theorem t58984_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,0,5,0,4] [] [] t58984 = true := by
  dsimp only [t58984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96580_ok,t96581_ok,t96582_ok,t96583_ok]
  decide +kernel
def t58983 : CertTree := (.advance 1 3 t96579)
theorem t58983_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,0,5,0,4] [] [] t58983 = true := by
  dsimp only [t58983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96579_ok]
  decide +kernel
def t58982 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t58982_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,5,0,4] [8] [] t58982 = true := by
  decide +kernel
def t58981 : CertTree := (.conflictDup 3 5 7 9)
theorem t58981_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,5,8,4] [] [] t58981 = true := by
  decide +kernel
def t58980 : CertTree := (.conflictDup 3 5 6 8)
theorem t58980_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,8,5,0,4] [] [] t58980 = true := by
  decide +kernel
def t58979 : CertTree := (.branch false t96575 [(2,t96576),(6,t96577),(8,t96578)])
theorem t58979_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,0,5,0,4] [] [] t58979 = true := by
  dsimp only [t58979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96575_ok,t96576_ok,t96577_ok,t96578_ok]
  decide +kernel
def t58978 : CertTree := (.dual 10000 [(1081,p 0xa9494154473143188),(270,p 0xa9494134463143188),(541,p 0x54a4a089a318a)] [])
theorem t58978_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,0,5,0,4] [] [] t58978 = true := by
  decide +kernel
def t58977 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t58977_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,5,0,4] [8] [] t58977 = true := by
  decide +kernel
def t58976 : CertTree := (.branch false t96570 [(3,t96571),(5,t96572),(6,t96573),(8,t96574)])
theorem t58976_ok : checkTreeNode 11 72 9 [2,1,7,0,6,0,0,5,0,4] [] [] t58976 = true := by
  dsimp only [t58976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96570_ok,t96571_ok,t96572_ok,t96573_ok,t96574_ok]
  decide +kernel
def t30053 : CertTree := (.branch false t59013 [(2,t59014),(3,t59015),(4,t59016),(6,t59017)])
theorem t30053_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,5,7,4] [] [] t30053 = true := by
  dsimp only [t30053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59013_ok,t59014_ok,t59015_ok,t59016_ok,t59017_ok]
  decide +kernel
def t30052 : CertTree := (.branch false t59008 [(2,t59009),(3,t59010),(4,t59011),(8,t59012)])
theorem t30052_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,7,5,0,4] [] [] t30052 = true := by
  dsimp only [t30052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59008_ok,t59009_ok,t59010_ok,t59011_ok,t59012_ok]
  decide +kernel
def t30051 : CertTree := (.branch false t59003 [(2,t59004),(3,t59005),(6,t59006),(8,t59007)])
theorem t30051_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,0,5,0,4] [] [] t30051 = true := by
  dsimp only [t30051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59003_ok,t59004_ok,t59005_ok,t59006_ok,t59007_ok]
  decide +kernel
def t30050 : CertTree := (.branch false t58998 [(2,t58999),(4,t59000),(6,t59001),(8,t59002)])
theorem t30050_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,0,5,0,4] [] [] t30050 = true := by
  dsimp only [t30050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58998_ok,t58999_ok,t59000_ok,t59001_ok,t59002_ok]
  decide +kernel
def t30049 : CertTree := (.advance 1 3 t58997)
theorem t30049_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,0,5,0,4] [] [] t30049 = true := by
  dsimp only [t30049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58997_ok]
  decide +kernel
def t30048 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t30048_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,5,0,4] [7] [] t30048 = true := by
  decide +kernel
def t30047 : CertTree := (.branch false t58992 [(2,t58993),(3,t58994),(5,t58995),(6,t58996)])
theorem t30047_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,5,7,4] [] [] t30047 = true := by
  dsimp only [t30047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58992_ok,t58993_ok,t58994_ok,t58995_ok,t58996_ok]
  decide +kernel
def t30046 : CertTree := (.branch false t58987 [(2,t58988),(3,t58989),(5,t58990),(8,t58991)])
theorem t30046_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,7,5,0,4] [] [] t30046 = true := by
  dsimp only [t30046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58987_ok,t58988_ok,t58989_ok,t58990_ok,t58991_ok]
  decide +kernel
def t30045 : CertTree := (.branch false t58982 [(2,t58983),(3,t58984),(6,t58985),(8,t58986)])
theorem t30045_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,0,5,0,4] [] [] t30045 = true := by
  dsimp only [t30045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58982_ok,t58983_ok,t58984_ok,t58985_ok,t58986_ok]
  decide +kernel
def t30044 : CertTree := (.branch false t58977 [(2,t58978),(5,t58979),(6,t58980),(8,t58981)])
theorem t30044_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,0,5,0,4] [] [] t30044 = true := by
  dsimp only [t30044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58977_ok,t58978_ok,t58979_ok,t58980_ok,t58981_ok]
  decide +kernel
def t30043 : CertTree := (.advance 1 3 t58976)
theorem t30043_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,0,5,0,4] [] [] t30043 = true := by
  dsimp only [t30043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58976_ok]
  decide +kernel
def t30042 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t30042_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,5,0,4] [7] [] t30042 = true := by
  decide +kernel
def t12372 : CertTree := (.branch false t30048 [(2,t30049),(3,t30050),(4,t30051),(6,t30052),(8,t30053)])
theorem t12372_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,0,5,0,4] [] [] t12372 = true := by
  dsimp only [t12372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30048_ok,t30049_ok,t30050_ok,t30051_ok,t30052_ok,t30053_ok]
  decide +kernel
def t12371 : CertTree := (.branch false t30042 [(2,t30043),(3,t30044),(5,t30045),(6,t30046),(8,t30047)])
theorem t12371_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,0,5,0,4] [] [] t12371 = true := by
  dsimp only [t12371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30042_ok,t30043_ok,t30044_ok,t30045_ok,t30046_ok,t30047_ok]
  decide +kernel
end Pure11L72
