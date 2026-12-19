import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220499 : CertTree := (.conflictDup 2 4 7 9)
theorem t220499_ok : checkTreeNode 11 72 15 [1,6,2,14,3,10,12,5,11,4] [] [] t220499 = true := by
  decide +kernel
def t220498 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220498_ok : checkTreeNode 11 72 15 [1,6,2,0,3,10,12,5,11,4] [14] [] t220498 = true := by
  decide +kernel
def t208083 : CertTree := (.conflictDup 4 6 8 10)
theorem t208083_ok : checkTreeNode 11 72 14 [1,7,2,0,3,13,6,5,12,4] [] [] t208083 = true := by
  decide +kernel
def t208082 : CertTree := (.conflictDup 3 5 8 10)
theorem t208082_ok : checkTreeNode 11 72 14 [1,7,2,13,3,0,6,5,12,4] [] [] t208082 = true := by
  decide +kernel
def t208081 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208081_ok : checkTreeNode 11 72 14 [1,7,2,0,3,0,6,5,12,4] [13] [] t208081 = true := by
  decide +kernel
def t208080 : CertTree := (.conflictDup 5 7 7 9)
theorem t208080_ok : checkTreeNode 11 72 14 [1,7,2,0,3,12,6,5,13,4] [] [] t208080 = true := by
  decide +kernel
def t208079 : CertTree := (.conflictDup 0 4 5 8)
theorem t208079_ok : checkTreeNode 11 72 14 [1,7,2,13,3,12,6,5,0,4] [] [] t208079 = true := by
  decide +kernel
def t208078 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208078_ok : checkTreeNode 11 72 14 [1,7,2,0,3,12,6,5,0,4] [13] [] t208078 = true := by
  decide +kernel
def t208077 : CertTree := (.branch false t220498 [(3,t220499)])
theorem t208077_ok : checkTreeNode 11 72 14 [1,6,2,0,3,10,12,5,11,4] [] [] t208077 = true := by
  dsimp only [t208077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220498_ok,t220499_ok]
  decide +kernel
def t208076 : CertTree := (.conflictDup 4 6 8 10)
theorem t208076_ok : checkTreeNode 11 72 14 [1,7,2,0,3,13,5,6,12,4] [] [] t208076 = true := by
  decide +kernel
def t208075 : CertTree := (.conflictDup 3 5 8 10)
theorem t208075_ok : checkTreeNode 11 72 14 [1,7,2,13,3,0,5,6,12,4] [] [] t208075 = true := by
  decide +kernel
def t208074 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208074_ok : checkTreeNode 11 72 14 [1,7,2,0,3,0,5,6,12,4] [13] [] t208074 = true := by
  decide +kernel
def t208073 : CertTree := (.conflictDup 5 7 8 10)
theorem t208073_ok : checkTreeNode 11 72 14 [1,7,2,0,3,12,5,6,13,4] [] [] t208073 = true := by
  decide +kernel
def t208072 : CertTree := (.conflictDup 0 4 5 8)
theorem t208072_ok : checkTreeNode 11 72 14 [1,7,2,13,3,12,5,6,0,4] [] [] t208072 = true := by
  decide +kernel
def t208071 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208071_ok : checkTreeNode 11 72 14 [1,7,2,0,3,12,5,6,0,4] [13] [] t208071 = true := by
  decide +kernel
def t208070 : CertTree := (.conflictDup 0 5 7 10)
theorem t208070_ok : checkTreeNode 11 72 14 [1,6,2,13,3,12,5,11,10,4] [] [] t208070 = true := by
  decide +kernel
def t208069 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t208069_ok : checkTreeNode 11 72 14 [1,6,2,0,3,12,5,11,10,4] [13] [] t208069 = true := by
  decide +kernel
def t184647 : CertTree := (.branch false t208081 [(3,t208082),(5,t208083)])
theorem t184647_ok : checkTreeNode 11 72 13 [1,7,2,0,3,0,6,5,12,4] [] [] t184647 = true := by
  dsimp only [t184647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208081_ok,t208082_ok,t208083_ok]
  decide +kernel
def t184646 : CertTree := (.branch false t208078 [(3,t208079),(8,t208080)])
theorem t184646_ok : checkTreeNode 11 72 13 [1,7,2,0,3,12,6,5,0,4] [] [] t184646 = true := by
  dsimp only [t184646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208078_ok,t208079_ok,t208080_ok]
  decide +kernel
def t184645 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t184645_ok : checkTreeNode 11 72 13 [1,7,2,12,3,0,6,5,0,4] [] [] t184645 = true := by
  decide +kernel
def t184644 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t184644_ok : checkTreeNode 11 72 13 [1,7,2,0,3,0,6,5,0,4] [12] [] t184644 = true := by
  decide +kernel
def t184643 : CertTree := (.conflictDup 4 6 7 9)
theorem t184643_ok : checkTreeNode 11 72 13 [1,6,2,0,3,12,11,5,10,4] [] [] t184643 = true := by
  decide +kernel
def t184642 : CertTree := (.conflictDup 2 4 8 10)
theorem t184642_ok : checkTreeNode 11 72 13 [1,6,2,12,3,0,11,5,10,4] [] [] t184642 = true := by
  decide +kernel
def t184641 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184641_ok : checkTreeNode 11 72 13 [1,6,2,0,3,0,11,5,10,4] [12] [] t184641 = true := by
  decide +kernel
def t184640 : CertTree := (.conflictDup 5 7 7 10)
theorem t184640_ok : checkTreeNode 11 72 13 [1,6,2,0,3,11,10,5,12,4] [] [] t184640 = true := by
  decide +kernel
def t184639 : CertTree := (.conflictDup 3 5 6 8)
theorem t184639_ok : checkTreeNode 11 72 13 [1,6,2,12,3,11,10,5,0,4] [] [] t184639 = true := by
  decide +kernel
def t184638 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184638_ok : checkTreeNode 11 72 13 [1,6,2,0,3,11,10,5,0,4] [12] [] t184638 = true := by
  decide +kernel
def t184637 : CertTree := (.advance 4 6 t208077)
theorem t184637_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,12,5,11,4] [] [] t184637 = true := by
  dsimp only [t184637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208077_ok]
  decide +kernel
def t184636 : CertTree := (.conflictDup 3 5 8 10)
theorem t184636_ok : checkTreeNode 11 72 13 [1,6,2,12,3,10,0,5,11,4] [] [] t184636 = true := by
  decide +kernel
def t184635 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t184635_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,0,5,11,4] [12] [] t184635 = true := by
  decide +kernel
def t184634 : CertTree := (.conflictDup 6 8 8 10)
theorem t184634_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,11,5,12,4] [] [] t184634 = true := by
  decide +kernel
def t184633 : CertTree := (.conflictDup 0 4 5 7)
theorem t184633_ok : checkTreeNode 11 72 13 [1,6,2,12,3,10,11,5,0,4] [] [] t184633 = true := by
  decide +kernel
def t184632 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184632_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,11,5,0,4] [12] [] t184632 = true := by
  decide +kernel
def t184631 : CertTree := (.branch false t208074 [(3,t208075),(5,t208076)])
theorem t184631_ok : checkTreeNode 11 72 13 [1,7,2,0,3,0,5,6,12,4] [] [] t184631 = true := by
  dsimp only [t184631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208074_ok,t208075_ok,t208076_ok]
  decide +kernel
def t184630 : CertTree := (.branch false t208071 [(3,t208072),(8,t208073)])
theorem t184630_ok : checkTreeNode 11 72 13 [1,7,2,0,3,12,5,6,0,4] [] [] t184630 = true := by
  dsimp only [t184630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208071_ok,t208072_ok,t208073_ok]
  decide +kernel
def t184629 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t184629_ok : checkTreeNode 11 72 13 [1,7,2,12,3,0,5,6,0,4] [] [] t184629 = true := by
  decide +kernel
def t184628 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t184628_ok : checkTreeNode 11 72 13 [1,7,2,0,3,0,5,6,0,4] [12] [] t184628 = true := by
  decide +kernel
def t184627 : CertTree := (.branch false t208069 [(3,t208070)])
theorem t184627_ok : checkTreeNode 11 72 13 [1,6,2,0,3,12,5,11,10,4] [] [] t184627 = true := by
  dsimp only [t184627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208069_ok,t208070_ok]
  decide +kernel
def t184626 : CertTree := (.conflictDup 2 4 8 10)
theorem t184626_ok : checkTreeNode 11 72 13 [1,6,2,12,3,0,5,11,10,4] [] [] t184626 = true := by
  decide +kernel
def t184625 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184625_ok : checkTreeNode 11 72 13 [1,6,2,0,3,0,5,11,10,4] [12] [] t184625 = true := by
  decide +kernel
def t184624 : CertTree := (.conflictDup 5 7 8 10)
theorem t184624_ok : checkTreeNode 11 72 13 [1,6,2,0,3,11,5,10,12,4] [] [] t184624 = true := by
  decide +kernel
def t184623 : CertTree := (.conflictDup 3 5 6 8)
theorem t184623_ok : checkTreeNode 11 72 13 [1,6,2,12,3,11,5,10,0,4] [] [] t184623 = true := by
  decide +kernel
def t184622 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184622_ok : checkTreeNode 11 72 13 [1,6,2,0,3,11,5,10,0,4] [12] [] t184622 = true := by
  decide +kernel
def t184621 : CertTree := (.conflictDup 6 8 8 10)
theorem t184621_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,5,11,12,4] [] [] t184621 = true := by
  decide +kernel
def t184620 : CertTree := (.conflictDup 3 5 5 7)
theorem t184620_ok : checkTreeNode 11 72 13 [1,6,2,12,3,10,5,11,0,4] [] [] t184620 = true := by
  decide +kernel
def t184619 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184619_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,5,11,0,4] [12] [] t184619 = true := by
  decide +kernel
def t152602 : CertTree := (.branch false t184644 [(3,t184645),(5,t184646),(8,t184647)])
theorem t152602_ok : checkTreeNode 11 72 12 [1,7,2,0,3,0,6,5,0,4] [] [] t152602 = true := by
  dsimp only [t152602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184644_ok,t184645_ok,t184646_ok,t184647_ok]
  decide +kernel
def t152601 : CertTree := (.branch false t184641 [(3,t184642),(5,t184643)])
theorem t152601_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,11,5,10,4] [] [] t152601 = true := by
  dsimp only [t152601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184641_ok,t184642_ok,t184643_ok]
  decide +kernel
def t152600 : CertTree := (.conflictDup 4 6 8 10)
theorem t152600_ok : checkTreeNode 11 72 12 [1,6,2,0,3,11,0,5,10,4] [] [] t152600 = true := by
  decide +kernel
def t152599 : CertTree := (.conflictDup 3 5 8 10)
theorem t152599_ok : checkTreeNode 11 72 12 [1,6,2,11,3,0,0,5,10,4] [] [] t152599 = true := by
  decide +kernel
def t152598 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t152598_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,0,5,10,4] [11] [] t152598 = true := by
  decide +kernel
def t152597 : CertTree := (.conflictDup 6 8 8 10)
theorem t152597_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,10,5,11,4] [] [] t152597 = true := by
  decide +kernel
def t152596 : CertTree := (.branch false t184638 [(3,t184639),(8,t184640)])
theorem t152596_ok : checkTreeNode 11 72 12 [1,6,2,0,3,11,10,5,0,4] [] [] t152596 = true := by
  dsimp only [t152596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184638_ok,t184639_ok,t184640_ok]
  decide +kernel
def t152595 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t152595_ok : checkTreeNode 11 72 12 [1,6,2,11,3,0,10,5,0,4] [] [] t152595 = true := by
  decide +kernel
def t152594 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152594_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,10,5,0,4] [11] [] t152594 = true := by
  decide +kernel
def t152593 : CertTree := (.branch false t184635 [(3,t184636),(6,t184637)])
theorem t152593_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,0,5,11,4] [] [] t152593 = true := by
  dsimp only [t152593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184635_ok,t184636_ok,t184637_ok]
  decide +kernel
def t152592 : CertTree := (.branch false t184632 [(3,t184633),(8,t184634)])
theorem t152592_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,11,5,0,4] [] [] t152592 = true := by
  dsimp only [t152592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184632_ok,t184633_ok,t184634_ok]
  decide +kernel
def t152591 : CertTree := (.conflictDup 2 4 4 6)
theorem t152591_ok : checkTreeNode 11 72 12 [1,6,2,11,3,10,0,5,0,4] [] [] t152591 = true := by
  decide +kernel
def t152590 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152590_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,0,5,0,4] [11] [] t152590 = true := by
  decide +kernel
def t152589 : CertTree := (.branch false t184628 [(3,t184629),(5,t184630),(8,t184631)])
theorem t152589_ok : checkTreeNode 11 72 12 [1,7,2,0,3,0,5,6,0,4] [] [] t152589 = true := by
  dsimp only [t152589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184628_ok,t184629_ok,t184630_ok,t184631_ok]
  decide +kernel
def t152588 : CertTree := (.branch false t184625 [(3,t184626),(5,t184627)])
theorem t152588_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,5,11,10,4] [] [] t152588 = true := by
  dsimp only [t152588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184625_ok,t184626_ok,t184627_ok]
  decide +kernel
def t152587 : CertTree := (.conflictDup 4 6 8 10)
theorem t152587_ok : checkTreeNode 11 72 12 [1,6,2,0,3,11,5,0,10,4] [] [] t152587 = true := by
  decide +kernel
def t152586 : CertTree := (.conflictDup 3 5 8 10)
theorem t152586_ok : checkTreeNode 11 72 12 [1,6,2,11,3,0,5,0,10,4] [] [] t152586 = true := by
  decide +kernel
def t152585 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t152585_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,5,0,10,4] [11] [] t152585 = true := by
  decide +kernel
def t152584 : CertTree := (.conflictDup 6 8 8 10)
theorem t152584_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,5,10,11,4] [] [] t152584 = true := by
  decide +kernel
def t152583 : CertTree := (.branch false t184622 [(3,t184623),(8,t184624)])
theorem t152583_ok : checkTreeNode 11 72 12 [1,6,2,0,3,11,5,10,0,4] [] [] t152583 = true := by
  dsimp only [t152583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184622_ok,t184623_ok,t184624_ok]
  decide +kernel
def t152582 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t152582_ok : checkTreeNode 11 72 12 [1,6,2,11,3,0,5,10,0,4] [] [] t152582 = true := by
  decide +kernel
def t152581 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152581_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,5,10,0,4] [11] [] t152581 = true := by
  decide +kernel
def t152580 : CertTree := (.conflictDup 5 7 8 10)
theorem t152580_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,5,0,11,4] [] [] t152580 = true := by
  decide +kernel
def t152579 : CertTree := (.branch false t184619 [(3,t184620),(8,t184621)])
theorem t152579_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,5,11,0,4] [] [] t152579 = true := by
  dsimp only [t152579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184619_ok,t184620_ok,t184621_ok]
  decide +kernel
def t152578 : CertTree := (.conflictDup 2 4 4 6)
theorem t152578_ok : checkTreeNode 11 72 12 [1,6,2,11,3,10,5,0,0,4] [] [] t152578 = true := by
  decide +kernel
def t152577 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t152577_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,5,0,0,4] [11] [] t152577 = true := by
  decide +kernel
def t114482 : CertTree := (.advance 6 8 t152602)
theorem t114482_ok : checkTreeNode 11 72 11 [1,7,2,0,3,0,6,5,0,4] [] [] t114482 = true := by
  dsimp only [t114482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152602_ok]
  decide +kernel
def t114481 : CertTree := (.branch false t152598 [(3,t152599),(5,t152600),(6,t152601)])
theorem t114481_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,0,5,10,4] [] [] t114481 = true := by
  dsimp only [t114481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152598_ok,t152599_ok,t152600_ok,t152601_ok]
  decide +kernel
def t114480 : CertTree := (.branch false t152594 [(3,t152595),(5,t152596),(8,t152597)])
theorem t114480_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,10,5,0,4] [] [] t114480 = true := by
  dsimp only [t114480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152594_ok,t152595_ok,t152596_ok,t152597_ok]
  decide +kernel
def t114479 : CertTree := (.branch false t152590 [(3,t152591),(6,t152592),(8,t152593)])
theorem t114479_ok : checkTreeNode 11 72 11 [1,6,2,0,3,10,0,5,0,4] [] [] t114479 = true := by
  dsimp only [t114479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152590_ok,t152591_ok,t152592_ok,t152593_ok]
  decide +kernel
def t114478 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t114478_ok : checkTreeNode 11 72 11 [1,6,2,10,3,0,0,5,0,4] [] [] t114478 = true := by
  decide +kernel
def t114477 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t114477_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,0,5,0,4] [10] [] t114477 = true := by
  decide +kernel
def t114476 : CertTree := (.advance 6 8 t152589)
theorem t114476_ok : checkTreeNode 11 72 11 [1,7,2,0,3,0,5,6,0,4] [] [] t114476 = true := by
  dsimp only [t114476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152589_ok]
  decide +kernel
def t114475 : CertTree := (.branch false t152585 [(3,t152586),(5,t152587),(7,t152588)])
theorem t114475_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,5,0,10,4] [] [] t114475 = true := by
  dsimp only [t114475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152585_ok,t152586_ok,t152587_ok,t152588_ok]
  decide +kernel
def t114474 : CertTree := (.branch false t152581 [(3,t152582),(5,t152583),(8,t152584)])
theorem t114474_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,5,10,0,4] [] [] t114474 = true := by
  dsimp only [t114474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152581_ok,t152582_ok,t152583_ok,t152584_ok]
  decide +kernel
def t114473 : CertTree := (.branch false t152577 [(3,t152578),(7,t152579),(8,t152580)])
theorem t114473_ok : checkTreeNode 11 72 11 [1,6,2,0,3,10,5,0,0,4] [] [] t114473 = true := by
  dsimp only [t114473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152577_ok,t152578_ok,t152579_ok,t152580_ok]
  decide +kernel
def t114472 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t114472_ok : checkTreeNode 11 72 11 [1,6,2,10,3,0,5,0,0,4] [] [] t114472 = true := by
  decide +kernel
def t114471 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t114471_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,5,0,0,4] [10] [] t114471 = true := by
  decide +kernel
def t75650 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75650_ok : checkTreeNode 11 72 10 [1,0,2,4,0,3,8,9,7,5] [] [] t75650 = true := by
  decide +kernel
def t75649 : CertTree := (.conflictDup 4 6 8 10)
theorem t75649_ok : checkTreeNode 11 72 10 [1,0,2,4,9,3,8,0,7,5] [] [] t75649 = true := by
  decide +kernel
def t75648 : CertTree := (.conflictDup 0 3 8 10)
theorem t75648_ok : checkTreeNode 11 72 10 [1,9,2,4,0,3,8,0,7,5] [] [] t75648 = true := by
  decide +kernel
def t75647 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75647_ok : checkTreeNode 11 72 10 [1,0,2,4,0,3,8,0,7,5] [9] [] t75647 = true := by
  decide +kernel
def t75646 : CertTree := (.advance 0 3 t114482)
theorem t75646_ok : checkTreeNode 11 72 10 [1,7,2,0,3,0,6,5,0,4] [] [] t75646 = true := by
  dsimp only [t75646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114482_ok]
  decide +kernel
def t75645 : CertTree := (.branch false t114477 [(3,t114478),(5,t114479),(6,t114480),(8,t114481)])
theorem t75645_ok : checkTreeNode 11 72 10 [1,6,2,0,3,0,0,5,0,4] [] [] t75645 = true := by
  dsimp only [t75645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114477_ok,t114478_ok,t114479_ok,t114480_ok,t114481_ok]
  decide +kernel
def t75644 : CertTree := (.advance 0 3 t114476)
theorem t75644_ok : checkTreeNode 11 72 10 [1,7,2,0,3,0,5,6,0,4] [] [] t75644 = true := by
  dsimp only [t75644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114476_ok]
  decide +kernel
def t75643 : CertTree := (.branch false t114471 [(3,t114472),(5,t114473),(7,t114474),(8,t114475)])
theorem t75643_ok : checkTreeNode 11 72 10 [1,6,2,0,3,0,5,0,0,4] [] [] t75643 = true := by
  dsimp only [t75643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114471_ok,t114472_ok,t114473_ok,t114474_ok,t114475_ok]
  decide +kernel
def t75642 : CertTree := (.conflictDup 4 7 7 10)
theorem t75642_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,9,7,6,4] [] [] t75642 = true := by
  decide +kernel
def t75641 : CertTree := (.conflictDup 3 6 7 10)
theorem t75641_ok : checkTreeNode 11 72 10 [1,0,2,9,3,5,0,7,6,4] [] [] t75641 = true := by
  decide +kernel
def t75640 : CertTree := (.conflictDup 0 2 8 10)
theorem t75640_ok : checkTreeNode 11 72 10 [1,9,2,0,3,5,0,7,6,4] [] [] t75640 = true := by
  decide +kernel
def t75639 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75639_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,0,7,6,4] [9] [] t75639 = true := by
  decide +kernel
def t75638 : CertTree := (.conflictDup 4 7 7 9)
theorem t75638_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,7,9,6,4] [] [] t75638 = true := by
  decide +kernel
def t75637 : CertTree := (.conflictDup 3 5 5 7)
theorem t75637_ok : checkTreeNode 11 72 10 [1,0,2,9,3,5,7,0,6,4] [] [] t75637 = true := by
  decide +kernel
def t75636 : CertTree := (.conflictDup 0 2 8 10)
theorem t75636_ok : checkTreeNode 11 72 10 [1,9,2,0,3,5,7,0,6,4] [] [] t75636 = true := by
  decide +kernel
def t75635 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75635_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,7,0,6,4] [9] [] t75635 = true := by
  decide +kernel
def t75634 : CertTree := (.conflictDup 4 7 7 10)
theorem t75634_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,9,6,7,4] [] [] t75634 = true := by
  decide +kernel
def t75633 : CertTree := (.conflictDup 2 4 8 10)
theorem t75633_ok : checkTreeNode 11 72 10 [1,0,2,9,3,5,0,6,7,4] [] [] t75633 = true := by
  decide +kernel
def t75632 : CertTree := (.conflictDup 1 3 8 10)
theorem t75632_ok : checkTreeNode 11 72 10 [1,9,2,0,3,5,0,6,7,4] [] [] t75632 = true := by
  decide +kernel
def t75631 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75631_ok : checkTreeNode 11 72 10 [1,0,2,0,3,5,0,6,7,4] [9] [] t75631 = true := by
  decide +kernel
def t42703 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t42703_ok : checkTreeNode 11 72 9 [1,0,2,4,0,3,0,8,7,5] [] [] t42703 = true := by
  decide +kernel
def t42702 : CertTree := (.branch false t75647 [(1,t75648),(4,t75649),(7,t75650)])
theorem t42702_ok : checkTreeNode 11 72 9 [1,0,2,4,0,3,8,0,7,5] [] [] t42702 = true := by
  dsimp only [t42702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75647_ok,t75648_ok,t75649_ok,t75650_ok]
  decide +kernel
def t42701 : CertTree := (.conflictDup 3 5 8 10)
theorem t42701_ok : checkTreeNode 11 72 9 [1,0,2,4,8,3,0,0,7,5] [] [] t42701 = true := by
  decide +kernel
def t42700 : CertTree := (.dual 10001 [(833,p 0x55320e61e3148),(834,p 0x5511ce61e3148),(1666,p 0x44739c294a)] [])
theorem t42700_ok : checkTreeNode 11 72 9 [1,8,2,4,0,3,0,0,7,5] [] [] t42700 = true := by
  decide +kernel
def t42699 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42699_ok : checkTreeNode 11 72 9 [1,0,2,4,0,3,0,0,7,5] [8] [] t42699 = true := by
  decide +kernel
def t42698 : CertTree := (.conflictDup 5 7 7 10)
theorem t42698_ok : checkTreeNode 11 72 9 [1,0,2,0,3,7,8,6,5,4] [] [] t42698 = true := by
  decide +kernel
def t42697 : CertTree := (.conflictDup 3 5 7 9)
theorem t42697_ok : checkTreeNode 11 72 9 [1,0,2,8,3,7,0,6,5,4] [] [] t42697 = true := by
  decide +kernel
def t42696 : CertTree := (.conflictDup 0 2 8 10)
theorem t42696_ok : checkTreeNode 11 72 9 [1,8,2,0,3,7,0,6,5,4] [] [] t42696 = true := by
  decide +kernel
def t42695 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42695_ok : checkTreeNode 11 72 9 [1,0,2,0,3,7,0,6,5,4] [8] [] t42695 = true := by
  decide +kernel
def t42694 : CertTree := (.conflictDup 5 7 7 9)
theorem t42694_ok : checkTreeNode 11 72 9 [1,0,2,0,3,7,6,8,5,4] [] [] t42694 = true := by
  decide +kernel
def t42693 : CertTree := (.conflictDup 2 5 5 7)
theorem t42693_ok : checkTreeNode 11 72 9 [1,0,2,8,3,7,6,0,5,4] [] [] t42693 = true := by
  decide +kernel
def t42692 : CertTree := (.conflictDup 0 2 8 10)
theorem t42692_ok : checkTreeNode 11 72 9 [1,8,2,0,3,7,6,0,5,4] [] [] t42692 = true := by
  decide +kernel
def t42691 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42691_ok : checkTreeNode 11 72 9 [1,0,2,0,3,7,6,0,5,4] [8] [] t42691 = true := by
  decide +kernel
def t42690 : CertTree := (.advance 1 3 t75646)
theorem t42690_ok : checkTreeNode 11 72 9 [1,7,2,0,3,0,6,5,0,4] [] [] t42690 = true := by
  dsimp only [t42690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75646_ok]
  decide +kernel
def t42689 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t42689_ok : checkTreeNode 11 72 9 [1,0,2,0,3,6,8,5,7,4] [] [] t42689 = true := by
  decide +kernel
def t42688 : CertTree := (.conflictDup 3 5 8 10)
theorem t42688_ok : checkTreeNode 11 72 9 [1,0,2,8,3,6,0,5,7,4] [] [] t42688 = true := by
  decide +kernel
def t42687 : CertTree := (.conflictDup 0 3 8 10)
theorem t42687_ok : checkTreeNode 11 72 9 [1,8,2,0,3,6,0,5,7,4] [] [] t42687 = true := by
  decide +kernel
def t42686 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42686_ok : checkTreeNode 11 72 9 [1,0,2,0,3,6,0,5,7,4] [8] [] t42686 = true := by
  decide +kernel
def t42685 : CertTree := (.advance 0 3 t75645)
theorem t42685_ok : checkTreeNode 11 72 9 [1,6,2,0,3,0,0,5,0,4] [] [] t42685 = true := by
  dsimp only [t42685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75645_ok]
  decide +kernel
def t42684 : CertTree := (.advance 1 3 t75644)
theorem t42684_ok : checkTreeNode 11 72 9 [1,7,2,0,3,0,5,6,0,4] [] [] t42684 = true := by
  dsimp only [t42684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75644_ok]
  decide +kernel
def t42683 : CertTree := (.advance 0 3 t75643)
theorem t42683_ok : checkTreeNode 11 72 9 [1,6,2,0,3,0,5,0,0,4] [] [] t42683 = true := by
  dsimp only [t42683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75643_ok]
  decide +kernel
def t42682 : CertTree := (.branch false t75639 [(1,t75640),(3,t75641),(6,t75642)])
theorem t42682_ok : checkTreeNode 11 72 9 [1,0,2,0,3,5,0,7,6,4] [] [] t42682 = true := by
  dsimp only [t42682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75639_ok,t75640_ok,t75641_ok,t75642_ok]
  decide +kernel
def t42681 : CertTree := (.branch false t75635 [(1,t75636),(3,t75637),(7,t75638)])
theorem t42681_ok : checkTreeNode 11 72 9 [1,0,2,0,3,5,7,0,6,4] [] [] t42681 = true := by
  dsimp only [t42681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75635_ok,t75636_ok,t75637_ok,t75638_ok]
  decide +kernel
def t42680 : CertTree := (.branch false t75631 [(1,t75632),(3,t75633),(6,t75634)])
theorem t42680_ok : checkTreeNode 11 72 9 [1,0,2,0,3,5,0,6,7,4] [] [] t42680 = true := by
  dsimp only [t42680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75631_ok,t75632_ok,t75633_ok,t75634_ok]
  decide +kernel
def t20417 : CertTree := (.branch false t42699 [(1,t42700),(4,t42701),(6,t42702),(7,t42703)])
theorem t20417_ok : checkTreeNode 11 72 8 [1,0,2,4,0,3,0,0,7,5] [] [] t20417 = true := by
  dsimp only [t20417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42699_ok,t42700_ok,t42701_ok,t42702_ok,t42703_ok]
  decide +kernel
def t20416 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61a314818a3122082),(1666,p 0x94a439ce)] [])
theorem t20416_ok : checkTreeNode 11 72 8 [1,0,2,4,0,3,0,7,0,5] [] [] t20416 = true := by
  decide +kernel
def t20415 : CertTree := (.dual 10002 [(1389,p 0xaaa4a0e25061e314818a3122082),(278,p 0x2a421014a5122082)] [])
theorem t20415_ok : checkTreeNode 11 72 8 [1,0,2,4,0,3,7,0,0,5] [] [] t20415 = true := by
  decide +kernel
def t20414 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t20414_ok : checkTreeNode 11 72 8 [1,0,2,4,7,3,0,0,0,5] [] [] t20414 = true := by
  decide +kernel
def t20413 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t20413_ok : checkTreeNode 11 72 8 [1,7,2,4,0,3,0,0,0,5] [] [] t20413 = true := by
  decide +kernel
def t20412 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t20412_ok : checkTreeNode 11 72 8 [1,0,2,4,0,3,0,0,0,5] [7] [] t20412 = true := by
  decide +kernel
def t20411 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20411_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,7,6,5,4] [] [] t20411 = true := by
  decide +kernel
def t20410 : CertTree := (.branch false t42695 [(1,t42696),(3,t42697),(6,t42698)])
theorem t20410_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,0,6,5,4] [] [] t20410 = true := by
  dsimp only [t20410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42695_ok,t42696_ok,t42697_ok,t42698_ok]
  decide +kernel
def t20409 : CertTree := (.conflictDup 2 4 8 10)
theorem t20409_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,0,6,5,4] [] [] t20409 = true := by
  decide +kernel
def t20408 : CertTree := (.conflictDup 1 3 8 10)
theorem t20408_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,0,6,5,4] [] [] t20408 = true := by
  decide +kernel
def t20407 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20407_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,0,6,5,4] [7] [] t20407 = true := by
  decide +kernel
def t20406 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20406_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,6,7,5,4] [] [] t20406 = true := by
  decide +kernel
def t20405 : CertTree := (.branch false t42691 [(1,t42692),(3,t42693),(7,t42694)])
theorem t20405_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,6,0,5,4] [] [] t20405 = true := by
  dsimp only [t20405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42691_ok,t42692_ok,t42693_ok,t42694_ok]
  decide +kernel
def t20404 : CertTree := (.conflictDup 2 4 8 10)
theorem t20404_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,6,0,5,4] [] [] t20404 = true := by
  decide +kernel
def t20403 : CertTree := (.conflictDup 1 3 8 10)
theorem t20403_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,6,0,5,4] [] [] t20403 = true := by
  decide +kernel
def t20402 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20402_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,6,0,5,4] [7] [] t20402 = true := by
  decide +kernel
def t20401 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20401_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,7,5,6,4] [] [] t20401 = true := by
  decide +kernel
def t20400 : CertTree := (.conflictDup 4 6 8 10)
theorem t20400_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,0,5,6,4] [] [] t20400 = true := by
  decide +kernel
def t20399 : CertTree := (.conflictDup 3 5 8 10)
theorem t20399_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,0,5,6,4] [] [] t20399 = true := by
  decide +kernel
def t20398 : CertTree := (.conflictDup 0 3 8 10)
theorem t20398_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,0,5,6,4] [] [] t20398 = true := by
  decide +kernel
def t20397 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20397_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,0,5,6,4] [7] [] t20397 = true := by
  decide +kernel
def t20396 : CertTree := (.conflictDup 6 8 8 10)
theorem t20396_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,6,5,7,4] [] [] t20396 = true := by
  decide +kernel
def t20395 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20395_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,6,5,0,4] [] [] t20395 = true := by
  decide +kernel
def t20394 : CertTree := (.dual 16 [(1,p 0x54a4a0524e448314398818c3162882),(1,p 0x54a4a0524e3c7314398818c3162882),(1,p 0x5252)] [])
theorem t20394_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,6,5,0,4] [] [] t20394 = true := by
  decide +kernel
def t20393 : CertTree := (.advance 0 2 t42690)
theorem t20393_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,6,5,0,4] [] [] t20393 = true := by
  dsimp only [t20393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42690_ok]
  decide +kernel
def t20392 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t20392_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,6,5,0,4] [7] [] t20392 = true := by
  decide +kernel
def t20391 : CertTree := (.branch false t42686 [(1,t42687),(3,t42688),(6,t42689)])
theorem t20391_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,0,5,7,4] [] [] t20391 = true := by
  dsimp only [t20391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42686_ok,t42687_ok,t42688_ok,t42689_ok]
  decide +kernel
def t20390 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20390_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,7,5,0,4] [] [] t20390 = true := by
  decide +kernel
def t20389 : CertTree := (.conflictDup 2 4 4 6)
theorem t20389_ok : checkTreeNode 11 72 8 [1,0,2,7,3,6,0,5,0,4] [] [] t20389 = true := by
  decide +kernel
def t20388 : CertTree := (.conflictDup 1 3 4 6)
theorem t20388_ok : checkTreeNode 11 72 8 [1,7,2,0,3,6,0,5,0,4] [] [] t20388 = true := by
  decide +kernel
def t20387 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20387_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,0,5,0,4] [7] [] t20387 = true := by
  decide +kernel
def t20386 : CertTree := (.advance 1 3 t42685)
theorem t20386_ok : checkTreeNode 11 72 8 [1,6,2,0,3,0,0,5,0,4] [] [] t20386 = true := by
  dsimp only [t20386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42685_ok]
  decide +kernel
def t20385 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20385_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,5,7,6,4] [] [] t20385 = true := by
  decide +kernel
def t20384 : CertTree := (.conflictDup 4 6 8 10)
theorem t20384_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,5,0,6,4] [] [] t20384 = true := by
  decide +kernel
def t20383 : CertTree := (.conflictDup 3 5 8 10)
theorem t20383_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,5,0,6,4] [] [] t20383 = true := by
  decide +kernel
def t20382 : CertTree := (.conflictDup 0 3 8 10)
theorem t20382_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,5,0,6,4] [] [] t20382 = true := by
  decide +kernel
def t20381 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20381_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,5,0,6,4] [7] [] t20381 = true := by
  decide +kernel
def t20380 : CertTree := (.conflictDup 6 8 8 10)
theorem t20380_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,5,6,7,4] [] [] t20380 = true := by
  decide +kernel
def t20379 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20379_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,5,6,0,4] [] [] t20379 = true := by
  decide +kernel
def t20378 : CertTree := (.dual 16 [(1,p 0x54a4a0524e448314398818c3162882),(1,p 0x54a4a0524e3c7314398818c3162882),(1,p 0x5252)] [])
theorem t20378_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,5,6,0,4] [] [] t20378 = true := by
  decide +kernel
def t20377 : CertTree := (.advance 0 2 t42684)
theorem t20377_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,5,6,0,4] [] [] t20377 = true := by
  dsimp only [t20377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42684_ok]
  decide +kernel
def t20376 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t20376_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,5,6,0,4] [7] [] t20376 = true := by
  decide +kernel
def t20375 : CertTree := (.conflictDup 5 7 8 10)
theorem t20375_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,5,0,7,4] [] [] t20375 = true := by
  decide +kernel
def t20374 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20374_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,5,7,0,4] [] [] t20374 = true := by
  decide +kernel
def t20373 : CertTree := (.conflictDup 2 4 4 6)
theorem t20373_ok : checkTreeNode 11 72 8 [1,0,2,7,3,6,5,0,0,4] [] [] t20373 = true := by
  decide +kernel
def t20372 : CertTree := (.conflictDup 1 3 4 6)
theorem t20372_ok : checkTreeNode 11 72 8 [1,7,2,0,3,6,5,0,0,4] [] [] t20372 = true := by
  decide +kernel
def t20371 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20371_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,5,0,0,4] [7] [] t20371 = true := by
  decide +kernel
def t20370 : CertTree := (.advance 1 3 t42683)
theorem t20370_ok : checkTreeNode 11 72 8 [1,6,2,0,3,0,5,0,0,4] [] [] t20370 = true := by
  dsimp only [t20370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42683_ok]
  decide +kernel
def t20369 : CertTree := (.advance 4 6 t42682)
theorem t20369_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,7,6,4] [] [] t20369 = true := by
  dsimp only [t20369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42682_ok]
  decide +kernel
def t20368 : CertTree := (.advance 4 6 t42681)
theorem t20368_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,7,0,6,4] [] [] t20368 = true := by
  dsimp only [t20368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42681_ok]
  decide +kernel
def t20367 : CertTree := (.conflictDup 3 5 8 10)
theorem t20367_ok : checkTreeNode 11 72 8 [1,0,2,7,3,5,0,0,6,4] [] [] t20367 = true := by
  decide +kernel
def t20366 : CertTree := (.conflictDup 0 3 8 10)
theorem t20366_ok : checkTreeNode 11 72 8 [1,7,2,0,3,5,0,0,6,4] [] [] t20366 = true := by
  decide +kernel
def t20365 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t20365_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,0,6,4] [7] [] t20365 = true := by
  decide +kernel
def t20364 : CertTree := (.advance 4 6 t42680)
theorem t20364_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,6,7,4] [] [] t20364 = true := by
  dsimp only [t20364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42680_ok]
  decide +kernel
def t20363 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20363_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,7,6,0,4] [] [] t20363 = true := by
  decide +kernel
def t20362 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t20362_ok : checkTreeNode 11 72 8 [1,0,2,7,3,5,0,6,0,4] [] [] t20362 = true := by
  decide +kernel
def t20361 : CertTree := (.conflictDup 0 2 4 6)
theorem t20361_ok : checkTreeNode 11 72 8 [1,7,2,0,3,5,0,6,0,4] [] [] t20361 = true := by
  decide +kernel
def t20360 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20360_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,0,6,0,4] [7] [] t20360 = true := by
  decide +kernel
def t20359 : CertTree := (.conflictDup 5 7 8 10)
theorem t20359_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,6,0,7,4] [] [] t20359 = true := by
  decide +kernel
def t20358 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20358_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,6,7,0,4] [] [] t20358 = true := by
  decide +kernel
def t20357 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t20357_ok : checkTreeNode 11 72 8 [1,0,2,7,3,5,6,0,0,4] [] [] t20357 = true := by
  decide +kernel
def t20356 : CertTree := (.conflictDup 0 2 4 6)
theorem t20356_ok : checkTreeNode 11 72 8 [1,7,2,0,3,5,6,0,0,4] [] [] t20356 = true := by
  decide +kernel
def t20355 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20355_ok : checkTreeNode 11 72 8 [1,0,2,0,3,5,6,0,0,4] [7] [] t20355 = true := by
  decide +kernel
def t7316 : CertTree := (.branch false t20412 [(1,t20413),(4,t20414),(6,t20415),(7,t20416),(8,t20417)])
theorem t7316_ok : checkTreeNode 11 72 7 [1,0,2,4,0,3,0,0,0,5] [] [] t7316 = true := by
  dsimp only [t7316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20412_ok,t20413_ok,t20414_ok,t20415_ok,t20416_ok,t20417_ok]
  decide +kernel
def t7315 : CertTree := (.branch false t20407 [(1,t20408),(3,t20409),(5,t20410),(6,t20411)])
theorem t7315_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,6,5,4] [] [] t7315 = true := by
  dsimp only [t7315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20407_ok,t20408_ok,t20409_ok,t20410_ok,t20411_ok]
  decide +kernel
def t7314 : CertTree := (.branch false t20402 [(1,t20403),(3,t20404),(5,t20405),(7,t20406)])
theorem t7314_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,6,0,5,4] [] [] t7314 = true := by
  dsimp only [t7314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20402_ok,t20403_ok,t20404_ok,t20405_ok,t20406_ok]
  decide +kernel
def t7313 : CertTree := (.conflictDup 4 6 8 10)
theorem t7313_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,0,0,5,4] [] [] t7313 = true := by
  decide +kernel
def t7312 : CertTree := (.conflictDup 3 5 8 10)
theorem t7312_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,0,0,5,4] [] [] t7312 = true := by
  decide +kernel
def t7311 : CertTree := (.conflictDup 0 3 8 10)
theorem t7311_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,0,0,5,4] [] [] t7311 = true := by
  decide +kernel
def t7310 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7310_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,0,5,4] [6] [] t7310 = true := by
  decide +kernel
def t7309 : CertTree := (.branch false t20397 [(1,t20398),(3,t20399),(5,t20400),(6,t20401)])
theorem t7309_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,5,6,4] [] [] t7309 = true := by
  dsimp only [t7309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20397_ok,t20398_ok,t20399_ok,t20400_ok,t20401_ok]
  decide +kernel
def t7308 : CertTree := (.branch false t20392 [(1,t20393),(3,t20394),(5,t20395),(8,t20396)])
theorem t7308_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,6,5,0,4] [] [] t7308 = true := by
  dsimp only [t7308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20392_ok,t20393_ok,t20394_ok,t20395_ok,t20396_ok]
  decide +kernel
def t7307 : CertTree := (.branch false t20387 [(1,t20388),(3,t20389),(6,t20390),(8,t20391)])
theorem t7307_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,0,5,0,4] [] [] t7307 = true := by
  dsimp only [t7307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20387_ok,t20388_ok,t20389_ok,t20390_ok,t20391_ok]
  decide +kernel
def t7306 : CertTree := (.dual 10000 [(833,p 0xa949415448314398818c3162882),(417,p 0xa9494153c7314318818c3162882)] [])
theorem t7306_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,0,5,0,4] [] [] t7306 = true := by
  decide +kernel
def t7305 : CertTree := (.advance 0 2 t20386)
theorem t7305_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,0,5,0,4] [] [] t7305 = true := by
  dsimp only [t7305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20386_ok]
  decide +kernel
def t7304 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t7304_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,0,5,0,4] [6] [] t7304 = true := by
  decide +kernel
def t7303 : CertTree := (.branch false t20381 [(1,t20382),(3,t20383),(5,t20384),(7,t20385)])
theorem t7303_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,5,0,6,4] [] [] t7303 = true := by
  dsimp only [t7303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20381_ok,t20382_ok,t20383_ok,t20384_ok,t20385_ok]
  decide +kernel
def t7302 : CertTree := (.branch false t20376 [(1,t20377),(3,t20378),(5,t20379),(8,t20380)])
theorem t7302_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,5,6,0,4] [] [] t7302 = true := by
  dsimp only [t7302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20376_ok,t20377_ok,t20378_ok,t20379_ok,t20380_ok]
  decide +kernel
def t7301 : CertTree := (.branch false t20371 [(1,t20372),(3,t20373),(7,t20374),(8,t20375)])
theorem t7301_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,5,0,0,4] [] [] t7301 = true := by
  dsimp only [t7301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20371_ok,t20372_ok,t20373_ok,t20374_ok,t20375_ok]
  decide +kernel
def t7300 : CertTree := (.dual 10000 [(312,p 0xaaa520e548314398818c3162882),(938,p 0xaaa520e3c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t7300_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,5,0,0,4] [] [] t7300 = true := by
  decide +kernel
def t7299 : CertTree := (.advance 0 2 t20370)
theorem t7299_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,5,0,0,4] [] [] t7299 = true := by
  dsimp only [t7299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20370_ok]
  decide +kernel
def t7298 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t7298_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,5,0,0,4] [6] [] t7298 = true := by
  decide +kernel
def t7297 : CertTree := (.branch false t20365 [(1,t20366),(3,t20367),(6,t20368),(7,t20369)])
theorem t7297_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,0,6,4] [] [] t7297 = true := by
  dsimp only [t7297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20365_ok,t20366_ok,t20367_ok,t20368_ok,t20369_ok]
  decide +kernel
def t7296 : CertTree := (.branch false t20360 [(1,t20361),(3,t20362),(6,t20363),(8,t20364)])
theorem t7296_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,6,0,4] [] [] t7296 = true := by
  dsimp only [t7296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20360_ok,t20361_ok,t20362_ok,t20363_ok,t20364_ok]
  decide +kernel
def t7295 : CertTree := (.branch false t20355 [(1,t20356),(3,t20357),(7,t20358),(8,t20359)])
theorem t7295_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,6,0,0,4] [] [] t7295 = true := by
  dsimp only [t7295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20355_ok,t20356_ok,t20357_ok,t20358_ok,t20359_ok]
  decide +kernel
def t7294 : CertTree := (.conflictDup 2 4 4 6)
theorem t7294_ok : checkTreeNode 11 72 7 [1,0,2,6,3,5,0,0,0,4] [] [] t7294 = true := by
  decide +kernel
def t7293 : CertTree := (.conflictDup 1 3 4 6)
theorem t7293_ok : checkTreeNode 11 72 7 [1,6,2,0,3,5,0,0,0,4] [] [] t7293 = true := by
  decide +kernel
def t7292 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t7292_ok : checkTreeNode 11 72 7 [1,0,2,0,3,5,0,0,0,4] [6] [] t7292 = true := by
  decide +kernel
def t2073 : CertTree := (.advance 2 4 t7316)
theorem t2073_ok : checkTreeNode 11 72 6 [1,0,2,4,0,3,0,0,0,5] [] [] t2073 = true := by
  dsimp only [t2073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7316_ok]
  decide +kernel
def t2072 : CertTree := (.dual 10000 [(385,p 0x2a529255524e61e39481ca3162882),(1153,p 0x2a529255320e61a314814a3122082),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t2072_ok : checkTreeNode 11 72 6 [1,0,2,4,0,3,0,0,5,0] [] [] t2072 = true := by
  decide +kernel
def t2071 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2071_ok : checkTreeNode 11 72 6 [1,0,2,4,0,3,0,5,0,0] [] [] t2071 = true := by
  decide +kernel
def t2070 : CertTree := (.dual 8 [(1,p 0x2aaaa520e25061e394818a3122082),(1,p 0x1525290a1082)] [])
theorem t2070_ok : checkTreeNode 11 72 6 [1,0,2,4,0,3,5,0,0,0] [] [] t2070 = true := by
  decide +kernel
def t2069 : CertTree := (.dual 30 [(1,p 0x1555554a39841ca1ce4162882),(2,p 0xaaaaaa41cc1ce5122082),(2,p 0x55554f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t2069_ok : checkTreeNode 11 72 6 [1,0,2,4,5,3,0,0,0,0] [] [] t2069 = true := by
  decide +kernel
def t2068 : CertTree := (.conflictDup 0 2 2 4)
theorem t2068_ok : checkTreeNode 11 72 6 [1,5,2,4,0,3,0,0,0,0] [] [] t2068 = true := by
  decide +kernel
def t2067 : CertTree := (.dual 30 [(1,p 0x55555528e622394818a3162882),(2,p 0x55555520e61e314814a3122082),(2,p 0x2aaaa78e730d14a40e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t2067_ok : checkTreeNode 11 72 6 [1,0,2,4,0,3,0,0,0,0] [5] [] t2067 = true := by
  decide +kernel
def t2066 : CertTree := (.branch false t7310 [(1,t7311),(3,t7312),(5,t7313),(6,t7314),(7,t7315)])
theorem t2066_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,0,5,4] [] [] t2066 = true := by
  dsimp only [t2066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7310_ok,t7311_ok,t7312_ok,t7313_ok,t7314_ok,t7315_ok]
  decide +kernel
def t2065 : CertTree := (.branch false t7304 [(1,t7305),(3,t7306),(5,t7307),(6,t7308),(8,t7309)])
theorem t2065_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,5,0,4] [] [] t2065 = true := by
  dsimp only [t2065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7304_ok,t7305_ok,t7306_ok,t7307_ok,t7308_ok,t7309_ok]
  decide +kernel
def t2064 : CertTree := (.branch false t7298 [(1,t7299),(3,t7300),(5,t7301),(7,t7302),(8,t7303)])
theorem t2064_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,5,0,0,4] [] [] t2064 = true := by
  dsimp only [t2064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7298_ok,t7299_ok,t7300_ok,t7301_ok,t7302_ok,t7303_ok]
  decide +kernel
def t2063 : CertTree := (.branch false t7292 [(1,t7293),(3,t7294),(6,t7295),(7,t7296),(8,t7297)])
theorem t2063_ok : checkTreeNode 11 72 6 [1,0,2,0,3,5,0,0,0,4] [] [] t2063 = true := by
  dsimp only [t2063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7292_ok,t7293_ok,t7294_ok,t7295_ok,t7296_ok,t7297_ok]
  decide +kernel
def t2062 : CertTree := (.dual 5000 [(156,p 0x15555548314398818c3162882),(469,p 0x155553c7314398818c3162882)] [])
theorem t2062_ok : checkTreeNode 11 72 6 [1,0,2,5,3,0,0,0,0,4] [] [] t2062 = true := by
  decide +kernel
def t2061 : CertTree := (.dual 8 [(1,p 0x155513c731458a41852082902),(4,p 0x2689e318c)] [])
theorem t2061_ok : checkTreeNode 11 72 6 [1,5,2,0,3,0,0,0,0,4] [] [] t2061 = true := by
  decide +kernel
def t2060 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t2060_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,0,0,0,4] [5] [] t2060 = true := by
  decide +kernel
def t410 : CertTree := (.branch false t2067 [(1,t2068),(4,t2069),(6,t2070),(7,t2071),(8,t2072),(9,t2073)])
theorem t410_ok : checkTreeNode 11 72 5 [1,0,2,4,0,3,0,0,0,0] [] [] t410 = true := by
  dsimp only [t410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2067_ok,t2068_ok,t2069_ok,t2070_ok,t2071_ok,t2072_ok,t2073_ok]
  decide +kernel
def t409 : CertTree := (.dual 8 [(1,p 0x5555511ce61a58a41842082102),(1,p 0x155514473986922106),(2,p 0x55344739c294a),(1,p 0x5294)] [])
theorem t409_ok : checkTreeNode 11 72 5 [1,4,2,0,0,3,0,0,0,0] [] [] t409 = true := by
  decide +kernel
def t408 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44f1883162882),(2,p 0xaaaaaa41cc3cd1483122082),(2,p 0x2aaaa78e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t408_ok : checkTreeNode 11 72 5 [1,0,2,0,0,3,0,0,0,0] [4] [] t408 = true := by
  decide +kernel
def t407 : CertTree := (.branch false t2060 [(1,t2061),(3,t2062),(5,t2063),(6,t2064),(7,t2065),(8,t2066)])
theorem t407_ok : checkTreeNode 11 72 5 [1,0,2,0,3,0,0,0,0,4] [] [] t407 = true := by
  dsimp only [t407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2060_ok,t2061_ok,t2062_ok,t2063_ok,t2064_ok,t2065_ok,t2066_ok]
  decide +kernel
end Pure11L72
