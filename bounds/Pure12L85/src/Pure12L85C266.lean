import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211166 : CertTree := (.conflictDup 2 5 8 11)
theorem t211166_ok : checkTreeNode 12 85 19 [1,10,3,16,6,9,8,4,18,5,2] [] [] t211166 = true := by
  decide +kernel
def t211165 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211165_ok : checkTreeNode 12 85 19 [1,10,3,16,6,9,8,4,0,5,2] [18] [] t211165 = true := by
  decide +kernel
def t211008 : CertTree := (.conflictDup 3 5 7 11)
theorem t211008_ok : checkTreeNode 12 85 18 [1,8,3,15,13,6,10,4,17,5,2] [] [] t211008 = true := by
  decide +kernel
def t211007 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211007_ok : checkTreeNode 12 85 18 [1,8,3,15,13,6,10,4,0,5,2] [17] [] t211007 = true := by
  decide +kernel
def t211006 : CertTree := (.branch false t211165 [(8,t211166)])
theorem t211006_ok : checkTreeNode 12 85 18 [1,10,3,16,6,9,8,4,0,5,2] [] [] t211006 = true := by
  dsimp only [t211006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211165_ok,t211166_ok]
  decide +kernel
def t210538 : CertTree := (.conflictDup 5 8 8 10)
theorem t210538_ok : checkTreeNode 12 85 17 [1,9,3,0,8,6,11,4,16,5,2] [] [] t210538 = true := by
  decide +kernel
def t210537 : CertTree := (.conflictDup 0 4 4 8)
theorem t210537_ok : checkTreeNode 12 85 17 [1,9,3,16,8,6,11,4,0,5,2] [] [] t210537 = true := by
  decide +kernel
def t210536 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210536_ok : checkTreeNode 12 85 17 [1,9,3,0,8,6,11,4,0,5,2] [16] [] t210536 = true := by
  decide +kernel
def t210535 : CertTree := (.branch false t211007 [(8,t211008)])
theorem t210535_ok : checkTreeNode 12 85 17 [1,8,3,15,13,6,10,4,0,5,2] [] [] t210535 = true := by
  dsimp only [t210535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211007_ok,t211008_ok]
  decide +kernel
def t210534 : CertTree := (.conflictDup 4 7 8 11)
theorem t210534_ok : checkTreeNode 12 85 17 [1,10,3,0,6,9,8,4,16,5,2] [] [] t210534 = true := by
  decide +kernel
def t210533 : CertTree := (.advance 5 7 t211006)
theorem t210533_ok : checkTreeNode 12 85 17 [1,10,3,16,6,9,8,4,0,5,2] [] [] t210533 = true := by
  dsimp only [t210533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211006_ok]
  decide +kernel
def t210532 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210532_ok : checkTreeNode 12 85 17 [1,10,3,0,6,9,8,4,0,5,2] [16] [] t210532 = true := by
  decide +kernel
def t210531 : CertTree := (.conflictDup 5 8 8 11)
theorem t210531_ok : checkTreeNode 12 85 17 [1,9,3,0,6,8,11,4,16,5,2] [] [] t210531 = true := by
  decide +kernel
def t210530 : CertTree := (.conflictDup 2 4 5 7)
theorem t210530_ok : checkTreeNode 12 85 17 [1,9,3,16,6,8,11,4,0,5,2] [] [] t210530 = true := by
  decide +kernel
def t210529 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210529_ok : checkTreeNode 12 85 17 [1,9,3,0,6,8,11,4,0,5,2] [16] [] t210529 = true := by
  decide +kernel
def t210528 : CertTree := (.conflictDup 3 5 7 10)
theorem t210528_ok : checkTreeNode 12 85 17 [1,8,3,16,6,15,10,4,13,5,2] [] [] t210528 = true := by
  decide +kernel
def t210527 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210527_ok : checkTreeNode 12 85 17 [1,8,3,0,6,15,10,4,13,5,2] [16] [] t210527 = true := by
  decide +kernel
def t209166 : CertTree := (.branch false t210536 [(3,t210537),(8,t210538)])
theorem t209166_ok : checkTreeNode 12 85 16 [1,9,3,0,8,6,11,4,0,5,2] [] [] t209166 = true := by
  dsimp only [t209166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210536_ok,t210537_ok,t210538_ok]
  decide +kernel
def t209165 : CertTree := (.conflictDup 5 8 8 10)
theorem t209165_ok : checkTreeNode 12 85 16 [1,8,3,0,13,6,10,4,15,5,2] [] [] t209165 = true := by
  decide +kernel
def t209164 : CertTree := (.advance 5 7 t210535)
theorem t209164_ok : checkTreeNode 12 85 16 [1,8,3,15,13,6,10,4,0,5,2] [] [] t209164 = true := by
  dsimp only [t209164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210535_ok]
  decide +kernel
def t209163 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209163_ok : checkTreeNode 12 85 16 [1,8,3,0,13,6,10,4,0,5,2] [15] [] t209163 = true := by
  decide +kernel
def t209162 : CertTree := (.branch false t210532 [(3,t210533),(8,t210534)])
theorem t209162_ok : checkTreeNode 12 85 16 [1,10,3,0,6,9,8,4,0,5,2] [] [] t209162 = true := by
  dsimp only [t209162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210532_ok,t210533_ok,t210534_ok]
  decide +kernel
def t209161 : CertTree := (.branch false t210529 [(3,t210530),(8,t210531)])
theorem t209161_ok : checkTreeNode 12 85 16 [1,9,3,0,6,8,11,4,0,5,2] [] [] t209161 = true := by
  dsimp only [t209161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210529_ok,t210530_ok,t210531_ok]
  decide +kernel
def t209160 : CertTree := (.branch false t210527 [(3,t210528)])
theorem t209160_ok : checkTreeNode 12 85 16 [1,8,3,0,6,15,10,4,13,5,2] [] [] t209160 = true := by
  dsimp only [t209160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210527_ok,t210528_ok]
  decide +kernel
def t209159 : CertTree := (.conflictDup 2 4 8 10)
theorem t209159_ok : checkTreeNode 12 85 16 [1,8,3,15,6,0,10,4,13,5,2] [] [] t209159 = true := by
  decide +kernel
def t209158 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209158_ok : checkTreeNode 12 85 16 [1,8,3,0,6,0,10,4,13,5,2] [15] [] t209158 = true := by
  decide +kernel
def t209157 : CertTree := (.conflictDup 4 6 7 9)
theorem t209157_ok : checkTreeNode 12 85 16 [1,8,3,0,6,13,10,4,15,5,2] [] [] t209157 = true := by
  decide +kernel
def t209156 : CertTree := (.conflictDup 0 4 5 8)
theorem t209156_ok : checkTreeNode 12 85 16 [1,8,3,15,6,13,10,4,0,5,2] [] [] t209156 = true := by
  decide +kernel
def t209155 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209155_ok : checkTreeNode 12 85 16 [1,8,3,0,6,13,10,4,0,5,2] [15] [] t209155 = true := by
  decide +kernel
def t209154 : CertTree := (.conflictDup 2 5 8 11)
theorem t209154_ok : checkTreeNode 12 85 16 [1,8,3,13,6,0,10,4,15,5,2] [] [] t209154 = true := by
  decide +kernel
def t209153 : CertTree := (.conflictDup 0 4 5 7)
theorem t209153_ok : checkTreeNode 12 85 16 [1,8,3,13,6,15,10,4,0,5,2] [] [] t209153 = true := by
  decide +kernel
def t209152 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209152_ok : checkTreeNode 12 85 16 [1,8,3,13,6,0,10,4,0,5,2] [15] [] t209152 = true := by
  decide +kernel
def t204784 : CertTree := (.advance 6 8 t209166)
theorem t204784_ok : checkTreeNode 12 85 15 [1,9,3,0,8,6,11,4,0,5,2] [] [] t204784 = true := by
  dsimp only [t204784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209166_ok]
  decide +kernel
def t204783 : CertTree := (.branch false t209163 [(3,t209164),(8,t209165)])
theorem t204783_ok : checkTreeNode 12 85 15 [1,8,3,0,13,6,10,4,0,5,2] [] [] t204783 = true := by
  dsimp only [t204783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209163_ok,t209164_ok,t209165_ok]
  decide +kernel
def t204782 : CertTree := (.conflictDup 5 7 8 11)
theorem t204782_ok : checkTreeNode 12 85 15 [1,8,3,0,10,6,14,4,13,5,2] [] [] t204782 = true := by
  decide +kernel
def t204781 : CertTree := (.conflictDup 3 5 7 11)
theorem t204781_ok : checkTreeNode 12 85 15 [1,8,3,14,10,6,0,4,13,5,2] [] [] t204781 = true := by
  decide +kernel
def t204780 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204780_ok : checkTreeNode 12 85 15 [1,8,3,0,10,6,0,4,13,5,2] [14] [] t204780 = true := by
  decide +kernel
def t204779 : CertTree := (.conflictDup 5 7 8 10)
theorem t204779_ok : checkTreeNode 12 85 15 [1,8,3,0,10,6,13,4,14,5,2] [] [] t204779 = true := by
  decide +kernel
def t204778 : CertTree := (.conflictDup 2 4 6 8)
theorem t204778_ok : checkTreeNode 12 85 15 [1,8,3,14,10,6,13,4,0,5,2] [] [] t204778 = true := by
  decide +kernel
def t204777 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204777_ok : checkTreeNode 12 85 15 [1,8,3,0,10,6,13,4,0,5,2] [14] [] t204777 = true := by
  decide +kernel
def t204776 : CertTree := (.advance 4 6 t209162)
theorem t204776_ok : checkTreeNode 12 85 15 [1,10,3,0,6,9,8,4,0,5,2] [] [] t204776 = true := by
  dsimp only [t204776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209162_ok]
  decide +kernel
def t204775 : CertTree := (.advance 6 8 t209161)
theorem t204775_ok : checkTreeNode 12 85 15 [1,9,3,0,6,8,11,4,0,5,2] [] [] t204775 = true := by
  dsimp only [t204775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209161_ok]
  decide +kernel
def t204774 : CertTree := (.branch false t209158 [(3,t209159),(5,t209160)])
theorem t204774_ok : checkTreeNode 12 85 15 [1,8,3,0,6,0,10,4,13,5,2] [] [] t204774 = true := by
  dsimp only [t204774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209158_ok,t209159_ok,t209160_ok]
  decide +kernel
def t204773 : CertTree := (.branch false t209155 [(3,t209156),(8,t209157)])
theorem t204773_ok : checkTreeNode 12 85 15 [1,8,3,0,6,13,10,4,0,5,2] [] [] t204773 = true := by
  dsimp only [t204773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209155_ok,t209156_ok,t209157_ok]
  decide +kernel
def t204772 : CertTree := (.branch false t209152 [(5,t209153),(8,t209154)])
theorem t204772_ok : checkTreeNode 12 85 15 [1,8,3,13,6,0,10,4,0,5,2] [] [] t204772 = true := by
  dsimp only [t204772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209152_ok,t209153_ok,t209154_ok]
  decide +kernel
def t204771 : CertTree := (.conflictDup 6 8 8 10)
theorem t204771_ok : checkTreeNode 12 85 15 [1,8,3,0,6,10,14,4,13,5,2] [] [] t204771 = true := by
  decide +kernel
def t204770 : CertTree := (.conflictDup 3 5 8 11)
theorem t204770_ok : checkTreeNode 12 85 15 [1,8,3,14,6,10,0,4,13,5,2] [] [] t204770 = true := by
  decide +kernel
def t204769 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204769_ok : checkTreeNode 12 85 15 [1,8,3,0,6,10,0,4,13,5,2] [14] [] t204769 = true := by
  decide +kernel
def t204768 : CertTree := (.conflictDup 5 7 7 10)
theorem t204768_ok : checkTreeNode 12 85 15 [1,8,3,0,6,10,13,4,14,5,2] [] [] t204768 = true := by
  decide +kernel
def t204767 : CertTree := (.conflictDup 2 4 6 8)
theorem t204767_ok : checkTreeNode 12 85 15 [1,8,3,14,6,10,13,4,0,5,2] [] [] t204767 = true := by
  decide +kernel
def t204766 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204766_ok : checkTreeNode 12 85 15 [1,8,3,0,6,10,13,4,0,5,2] [14] [] t204766 = true := by
  decide +kernel
def t193701 : CertTree := (.advance 4 6 t204784)
theorem t193701_ok : checkTreeNode 12 85 14 [1,9,3,0,8,6,11,4,0,5,2] [] [] t193701 = true := by
  dsimp only [t193701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204784_ok]
  decide +kernel
def t193700 : CertTree := (.conflictDup 5 8 8 11)
theorem t193700_ok : checkTreeNode 12 85 14 [1,8,3,0,0,6,10,4,13,5,2] [] [] t193700 = true := by
  decide +kernel
def t193699 : CertTree := (.advance 6 8 t204783)
theorem t193699_ok : checkTreeNode 12 85 14 [1,8,3,0,13,6,10,4,0,5,2] [] [] t193699 = true := by
  dsimp only [t193699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204783_ok]
  decide +kernel
def t193698 : CertTree := (.conflictDup 2 4 5 7)
theorem t193698_ok : checkTreeNode 12 85 14 [1,8,3,13,0,6,10,4,0,5,2] [] [] t193698 = true := by
  decide +kernel
def t193697 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t193697_ok : checkTreeNode 12 85 14 [1,8,3,0,0,6,10,4,0,5,2] [13] [] t193697 = true := by
  decide +kernel
def t193696 : CertTree := (.branch false t204780 [(3,t204781),(6,t204782)])
theorem t193696_ok : checkTreeNode 12 85 14 [1,8,3,0,10,6,0,4,13,5,2] [] [] t193696 = true := by
  dsimp only [t193696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204780_ok,t204781_ok,t204782_ok]
  decide +kernel
def t193695 : CertTree := (.branch false t204777 [(3,t204778),(8,t204779)])
theorem t193695_ok : checkTreeNode 12 85 14 [1,8,3,0,10,6,13,4,0,5,2] [] [] t193695 = true := by
  dsimp only [t193695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204777_ok,t204778_ok,t204779_ok]
  decide +kernel
def t193694 : CertTree := (.conflictDup 2 4 4 6)
theorem t193694_ok : checkTreeNode 12 85 14 [1,8,3,13,10,6,0,4,0,5,2] [] [] t193694 = true := by
  decide +kernel
def t193693 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193693_ok : checkTreeNode 12 85 14 [1,8,3,0,10,6,0,4,0,5,2] [13] [] t193693 = true := by
  decide +kernel
def t193692 : CertTree := (.advance 0 3 t204776)
theorem t193692_ok : checkTreeNode 12 85 14 [1,10,3,0,6,9,8,4,0,5,2] [] [] t193692 = true := by
  dsimp only [t193692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204776_ok]
  decide +kernel
def t193691 : CertTree := (.advance 4 6 t204775)
theorem t193691_ok : checkTreeNode 12 85 14 [1,9,3,0,6,8,11,4,0,5,2] [] [] t193691 = true := by
  dsimp only [t193691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204775_ok]
  decide +kernel
def t193690 : CertTree := (.advance 6 8 t204774)
theorem t193690_ok : checkTreeNode 12 85 14 [1,8,3,0,6,0,10,4,13,5,2] [] [] t193690 = true := by
  dsimp only [t193690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204774_ok]
  decide +kernel
def t193689 : CertTree := (.advance 6 8 t204773)
theorem t193689_ok : checkTreeNode 12 85 14 [1,8,3,0,6,13,10,4,0,5,2] [] [] t193689 = true := by
  dsimp only [t193689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204773_ok]
  decide +kernel
def t193688 : CertTree := (.advance 6 8 t204772)
theorem t193688_ok : checkTreeNode 12 85 14 [1,8,3,13,6,0,10,4,0,5,2] [] [] t193688 = true := by
  dsimp only [t193688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204772_ok]
  decide +kernel
def t193687 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t193687_ok : checkTreeNode 12 85 14 [1,8,3,0,6,0,10,4,0,5,2] [13] [] t193687 = true := by
  decide +kernel
def t193686 : CertTree := (.branch false t204769 [(3,t204770),(6,t204771)])
theorem t193686_ok : checkTreeNode 12 85 14 [1,8,3,0,6,10,0,4,13,5,2] [] [] t193686 = true := by
  dsimp only [t193686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204769_ok,t204770_ok,t204771_ok]
  decide +kernel
def t193685 : CertTree := (.branch false t204766 [(3,t204767),(8,t204768)])
theorem t193685_ok : checkTreeNode 12 85 14 [1,8,3,0,6,10,13,4,0,5,2] [] [] t193685 = true := by
  dsimp only [t193685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204766_ok,t204767_ok,t204768_ok]
  decide +kernel
def t193684 : CertTree := (.conflictDup 2 4 4 6)
theorem t193684_ok : checkTreeNode 12 85 14 [1,8,3,13,6,10,0,4,0,5,2] [] [] t193684 = true := by
  decide +kernel
def t193683 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193683_ok : checkTreeNode 12 85 14 [1,8,3,0,6,10,0,4,0,5,2] [13] [] t193683 = true := by
  decide +kernel
def t171580 : CertTree := (.conflictDup 5 8 8 11)
theorem t171580_ok : checkTreeNode 12 85 13 [1,0,3,8,0,9,6,4,12,5,2] [] [] t171580 = true := by
  decide +kernel
def t171579 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t171579_ok : checkTreeNode 12 85 13 [1,0,3,8,12,9,6,4,0,5,2] [] [] t171579 = true := by
  decide +kernel
def t171578 : CertTree := (.conflictDup 1 3 5 7)
theorem t171578_ok : checkTreeNode 12 85 13 [1,12,3,8,0,9,6,4,0,5,2] [] [] t171578 = true := by
  decide +kernel
def t171577 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171577_ok : checkTreeNode 12 85 13 [1,0,3,8,0,9,6,4,0,5,2] [12] [] t171577 = true := by
  decide +kernel
def t171576 : CertTree := (.advance 0 3 t193701)
theorem t171576_ok : checkTreeNode 12 85 13 [1,9,3,0,8,6,11,4,0,5,2] [] [] t171576 = true := by
  dsimp only [t171576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193701_ok]
  decide +kernel
def t171575 : CertTree := (.branch false t193697 [(3,t193698),(4,t193699),(8,t193700)])
theorem t171575_ok : checkTreeNode 12 85 13 [1,8,3,0,0,6,10,4,0,5,2] [] [] t171575 = true := by
  dsimp only [t171575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193697_ok,t193698_ok,t193699_ok,t193700_ok]
  decide +kernel
def t171574 : CertTree := (.branch false t193693 [(3,t193694),(6,t193695),(8,t193696)])
theorem t171574_ok : checkTreeNode 12 85 13 [1,8,3,0,10,6,0,4,0,5,2] [] [] t171574 = true := by
  dsimp only [t171574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193693_ok,t193694_ok,t193695_ok,t193696_ok]
  decide +kernel
def t171573 : CertTree := (.advance 1 3 t193692)
theorem t171573_ok : checkTreeNode 12 85 13 [1,10,3,0,6,9,8,4,0,5,2] [] [] t171573 = true := by
  dsimp only [t171573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193692_ok]
  decide +kernel
def t171572 : CertTree := (.advance 0 3 t193691)
theorem t171572_ok : checkTreeNode 12 85 13 [1,9,3,0,6,8,11,4,0,5,2] [] [] t171572 = true := by
  dsimp only [t171572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193691_ok]
  decide +kernel
def t171571 : CertTree := (.branch false t193687 [(3,t193688),(5,t193689),(8,t193690)])
theorem t171571_ok : checkTreeNode 12 85 13 [1,8,3,0,6,0,10,4,0,5,2] [] [] t171571 = true := by
  dsimp only [t171571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193687_ok,t193688_ok,t193689_ok,t193690_ok]
  decide +kernel
def t171570 : CertTree := (.branch false t193683 [(3,t193684),(6,t193685),(8,t193686)])
theorem t171570_ok : checkTreeNode 12 85 13 [1,8,3,0,6,10,0,4,0,5,2] [] [] t171570 = true := by
  dsimp only [t171570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193683_ok,t193684_ok,t193685_ok,t193686_ok]
  decide +kernel
def t136837 : CertTree := (.conflictDup 5 8 8 11)
theorem t136837_ok : checkTreeNode 12 85 12 [1,0,3,0,9,8,6,4,11,5,2] [] [] t136837 = true := by
  decide +kernel
def t136836 : CertTree := (.conflictDup 2 4 5 7)
theorem t136836_ok : checkTreeNode 12 85 12 [1,0,3,11,9,8,6,4,0,5,2] [] [] t136836 = true := by
  decide +kernel
def t136835 : CertTree := (.conflictDup 1 3 5 7)
theorem t136835_ok : checkTreeNode 12 85 12 [1,11,3,0,9,8,6,4,0,5,2] [] [] t136835 = true := by
  decide +kernel
def t136834 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136834_ok : checkTreeNode 12 85 12 [1,0,3,0,9,8,6,4,0,5,2] [11] [] t136834 = true := by
  decide +kernel
def t136833 : CertTree := (.conflictDup 5 8 8 11)
theorem t136833_ok : checkTreeNode 12 85 12 [1,0,3,9,0,8,6,4,11,5,2] [] [] t136833 = true := by
  decide +kernel
def t136832 : CertTree := (.dual 10003 [(608,p 0x5cb4a05a4e2526162882),(406,p 0x2e5a502927122082),(675,p 0x25290e1882)] [])
theorem t136832_ok : checkTreeNode 12 85 12 [1,0,3,9,11,8,6,4,0,5,2] [] [] t136832 = true := by
  decide +kernel
def t136831 : CertTree := (.conflictDup 1 3 5 7)
theorem t136831_ok : checkTreeNode 12 85 12 [1,11,3,9,0,8,6,4,0,5,2] [] [] t136831 = true := by
  decide +kernel
def t136830 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136830_ok : checkTreeNode 12 85 12 [1,0,3,9,0,8,6,4,0,5,2] [11] [] t136830 = true := by
  decide +kernel
def t136829 : CertTree := (.conflictDup 5 7 7 9)
theorem t136829_ok : checkTreeNode 12 85 12 [1,0,3,0,8,9,6,4,11,5,2] [] [] t136829 = true := by
  decide +kernel
def t136828 : CertTree := (.conflictDup 3 5 5 8)
theorem t136828_ok : checkTreeNode 12 85 12 [1,0,3,11,8,9,6,4,0,5,2] [] [] t136828 = true := by
  decide +kernel
def t136827 : CertTree := (.conflictDup 0 3 5 7)
theorem t136827_ok : checkTreeNode 12 85 12 [1,11,3,0,8,9,6,4,0,5,2] [] [] t136827 = true := by
  decide +kernel
def t136826 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136826_ok : checkTreeNode 12 85 12 [1,0,3,0,8,9,6,4,0,5,2] [11] [] t136826 = true := by
  decide +kernel
def t136825 : CertTree := (.branch false t171577 [(1,t171578),(4,t171579),(8,t171580)])
theorem t136825_ok : checkTreeNode 12 85 12 [1,0,3,8,0,9,6,4,0,5,2] [] [] t136825 = true := by
  dsimp only [t136825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171577_ok,t171578_ok,t171579_ok,t171580_ok]
  decide +kernel
def t136824 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t136824_ok : checkTreeNode 12 85 12 [1,9,3,0,8,6,0,4,11,5,2] [] [] t136824 = true := by
  decide +kernel
def t136823 : CertTree := (.advance 1 3 t171576)
theorem t136823_ok : checkTreeNode 12 85 12 [1,9,3,0,8,6,11,4,0,5,2] [] [] t136823 = true := by
  dsimp only [t136823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171576_ok]
  decide +kernel
def t136822 : CertTree := (.conflictDup 2 4 4 6)
theorem t136822_ok : checkTreeNode 12 85 12 [1,9,3,11,8,6,0,4,0,5,2] [] [] t136822 = true := by
  decide +kernel
def t136821 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136821_ok : checkTreeNode 12 85 12 [1,9,3,0,8,6,0,4,0,5,2] [11] [] t136821 = true := by
  decide +kernel
def t136820 : CertTree := (.advance 0 3 t171575)
theorem t136820_ok : checkTreeNode 12 85 12 [1,8,3,0,0,6,10,4,0,5,2] [] [] t136820 = true := by
  dsimp only [t136820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171575_ok]
  decide +kernel
def t136819 : CertTree := (.advance 0 3 t171574)
theorem t136819_ok : checkTreeNode 12 85 12 [1,8,3,0,10,6,0,4,0,5,2] [] [] t136819 = true := by
  dsimp only [t136819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171574_ok]
  decide +kernel
def t136818 : CertTree := (.advance 6 8 t171573)
theorem t136818_ok : checkTreeNode 12 85 12 [1,10,3,0,6,9,8,4,0,5,2] [] [] t136818 = true := by
  dsimp only [t136818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171573_ok]
  decide +kernel
def t136817 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t136817_ok : checkTreeNode 12 85 12 [1,9,3,0,6,8,0,4,11,5,2] [] [] t136817 = true := by
  decide +kernel
def t136816 : CertTree := (.advance 1 3 t171572)
theorem t136816_ok : checkTreeNode 12 85 12 [1,9,3,0,6,8,11,4,0,5,2] [] [] t136816 = true := by
  dsimp only [t136816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171572_ok]
  decide +kernel
def t136815 : CertTree := (.conflictDup 2 4 4 6)
theorem t136815_ok : checkTreeNode 12 85 12 [1,9,3,11,6,8,0,4,0,5,2] [] [] t136815 = true := by
  decide +kernel
def t136814 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136814_ok : checkTreeNode 12 85 12 [1,9,3,0,6,8,0,4,0,5,2] [11] [] t136814 = true := by
  decide +kernel
def t136813 : CertTree := (.advance 0 3 t171571)
theorem t136813_ok : checkTreeNode 12 85 12 [1,8,3,0,6,0,10,4,0,5,2] [] [] t136813 = true := by
  dsimp only [t136813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171571_ok]
  decide +kernel
def t136812 : CertTree := (.advance 0 3 t171570)
theorem t136812_ok : checkTreeNode 12 85 12 [1,8,3,0,6,10,0,4,0,5,2] [] [] t136812 = true := by
  dsimp only [t136812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171570_ok]
  decide +kernel
def t136811 : CertTree := (.conflictDup 5 7 8 11)
theorem t136811_ok : checkTreeNode 12 85 12 [1,0,3,6,0,10,8,4,11,5,2] [] [] t136811 = true := by
  decide +kernel
def t136810 : CertTree := (.dual 10003 [(608,p 0x5cb4a05a4e2526162882),(406,p 0x2e5a502927122082),(675,p 0x25290e1882)] [])
theorem t136810_ok : checkTreeNode 12 85 12 [1,0,3,6,11,10,8,4,0,5,2] [] [] t136810 = true := by
  decide +kernel
def t136809 : CertTree := (.conflictDup 0 2 6 8)
theorem t136809_ok : checkTreeNode 12 85 12 [1,11,3,6,0,10,8,4,0,5,2] [] [] t136809 = true := by
  decide +kernel
def t136808 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136808_ok : checkTreeNode 12 85 12 [1,0,3,6,0,10,8,4,0,5,2] [11] [] t136808 = true := by
  decide +kernel
def t136807 : CertTree := (.conflictDup 5 7 8 11)
theorem t136807_ok : checkTreeNode 12 85 12 [1,0,3,6,0,8,10,4,11,5,2] [] [] t136807 = true := by
  decide +kernel
def t136806 : CertTree := (.dual 10003 [(608,p 0x5cb4a05a4e2526162882),(406,p 0x2e5a502927122082),(675,p 0x25290e1882)] [])
theorem t136806_ok : checkTreeNode 12 85 12 [1,0,3,6,11,8,10,4,0,5,2] [] [] t136806 = true := by
  decide +kernel
def t136805 : CertTree := (.conflictDup 1 3 6 8)
theorem t136805_ok : checkTreeNode 12 85 12 [1,11,3,6,0,8,10,4,0,5,2] [] [] t136805 = true := by
  decide +kernel
def t136804 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136804_ok : checkTreeNode 12 85 12 [1,0,3,6,0,8,10,4,0,5,2] [11] [] t136804 = true := by
  decide +kernel
def t98228 : CertTree := (.branch false t136834 [(1,t136835),(3,t136836),(8,t136837)])
theorem t98228_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,6,4,0,5,2] [] [] t98228 = true := by
  dsimp only [t98228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136834_ok,t136835_ok,t136836_ok,t136837_ok]
  decide +kernel
def t98227 : CertTree := (.branch false t136830 [(1,t136831),(4,t136832),(8,t136833)])
theorem t98227_ok : checkTreeNode 12 85 11 [1,0,3,9,0,8,6,4,0,5,2] [] [] t98227 = true := by
  dsimp only [t98227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136830_ok,t136831_ok,t136832_ok,t136833_ok]
  decide +kernel
def t98226 : CertTree := (.branch false t136826 [(1,t136827),(3,t136828),(8,t136829)])
theorem t98226_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,6,4,0,5,2] [] [] t98226 = true := by
  dsimp only [t98226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136826_ok,t136827_ok,t136828_ok,t136829_ok]
  decide +kernel
def t98225 : CertTree := (.advance 2 4 t136825)
theorem t98225_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,6,4,0,5,2] [] [] t98225 = true := by
  dsimp only [t98225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136825_ok]
  decide +kernel
def t98224 : CertTree := (.conflictDup 4 6 8 10)
theorem t98224_ok : checkTreeNode 12 85 11 [1,0,3,0,9,6,8,4,10,5,2] [] [] t98224 = true := by
  decide +kernel
def t98223 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t98223_ok : checkTreeNode 12 85 11 [1,0,3,10,9,6,8,4,0,5,2] [] [] t98223 = true := by
  decide +kernel
def t98222 : CertTree := (.conflictDup 0 3 5 7)
theorem t98222_ok : checkTreeNode 12 85 11 [1,10,3,0,9,6,8,4,0,5,2] [] [] t98222 = true := by
  decide +kernel
def t98221 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98221_ok : checkTreeNode 12 85 11 [1,0,3,0,9,6,8,4,0,5,2] [10] [] t98221 = true := by
  decide +kernel
def t98220 : CertTree := (.conflictDup 5 7 8 10)
theorem t98220_ok : checkTreeNode 12 85 11 [1,0,3,0,8,6,9,4,10,5,2] [] [] t98220 = true := by
  decide +kernel
def t98219 : CertTree := (.conflictDup 2 4 6 8)
theorem t98219_ok : checkTreeNode 12 85 11 [1,0,3,10,8,6,9,4,0,5,2] [] [] t98219 = true := by
  decide +kernel
def t98218 : CertTree := (.conflictDup 1 3 6 8)
theorem t98218_ok : checkTreeNode 12 85 11 [1,10,3,0,8,6,9,4,0,5,2] [] [] t98218 = true := by
  decide +kernel
def t98217 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98217_ok : checkTreeNode 12 85 11 [1,0,3,0,8,6,9,4,0,5,2] [10] [] t98217 = true := by
  decide +kernel
def t98216 : CertTree := (.branch false t136821 [(3,t136822),(6,t136823),(8,t136824)])
theorem t98216_ok : checkTreeNode 12 85 11 [1,9,3,0,8,6,0,4,0,5,2] [] [] t98216 = true := by
  dsimp only [t98216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136821_ok,t136822_ok,t136823_ok,t136824_ok]
  decide +kernel
def t98215 : CertTree := (.conflictDup 5 7 8 10)
theorem t98215_ok : checkTreeNode 12 85 11 [1,0,3,8,0,6,9,4,10,5,2] [] [] t98215 = true := by
  decide +kernel
def t98214 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t98214_ok : checkTreeNode 12 85 11 [1,0,3,8,10,6,9,4,0,5,2] [] [] t98214 = true := by
  decide +kernel
def t98213 : CertTree := (.conflictDup 1 3 6 8)
theorem t98213_ok : checkTreeNode 12 85 11 [1,10,3,8,0,6,9,4,0,5,2] [] [] t98213 = true := by
  decide +kernel
def t98212 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98212_ok : checkTreeNode 12 85 11 [1,0,3,8,0,6,9,4,0,5,2] [10] [] t98212 = true := by
  decide +kernel
def t98211 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t98211_ok : checkTreeNode 12 85 11 [1,8,3,0,0,6,0,4,10,5,2] [] [] t98211 = true := by
  decide +kernel
def t98210 : CertTree := (.advance 1 3 t136820)
theorem t98210_ok : checkTreeNode 12 85 11 [1,8,3,0,0,6,10,4,0,5,2] [] [] t98210 = true := by
  dsimp only [t98210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136820_ok]
  decide +kernel
def t98209 : CertTree := (.advance 1 3 t136819)
theorem t98209_ok : checkTreeNode 12 85 11 [1,8,3,0,10,6,0,4,0,5,2] [] [] t98209 = true := by
  dsimp only [t98209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136819_ok]
  decide +kernel
def t98208 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3452902946),(3333,p 0x739c294a)] [])
theorem t98208_ok : checkTreeNode 12 85 11 [1,8,3,10,0,6,0,4,0,5,2] [] [] t98208 = true := by
  decide +kernel
def t98207 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t98207_ok : checkTreeNode 12 85 11 [1,8,3,0,0,6,0,4,0,5,2] [10] [] t98207 = true := by
  decide +kernel
def t98206 : CertTree := (.conflictDup 5 7 8 11)
theorem t98206_ok : checkTreeNode 12 85 11 [1,0,3,0,6,9,8,4,10,5,2] [] [] t98206 = true := by
  decide +kernel
def t98205 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t98205_ok : checkTreeNode 12 85 11 [1,0,3,10,6,9,8,4,0,5,2] [] [] t98205 = true := by
  decide +kernel
def t98204 : CertTree := (.advance 0 2 t136818)
theorem t98204_ok : checkTreeNode 12 85 11 [1,10,3,0,6,9,8,4,0,5,2] [] [] t98204 = true := by
  dsimp only [t98204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136818_ok]
  decide +kernel
def t98203 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98203_ok : checkTreeNode 12 85 11 [1,0,3,0,6,9,8,4,0,5,2] [10] [] t98203 = true := by
  decide +kernel
def t98202 : CertTree := (.conflictDup 5 7 8 11)
theorem t98202_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,9,4,10,5,2] [] [] t98202 = true := by
  decide +kernel
def t98201 : CertTree := (.conflictDup 2 4 6 8)
theorem t98201_ok : checkTreeNode 12 85 11 [1,0,3,10,6,8,9,4,0,5,2] [] [] t98201 = true := by
  decide +kernel
def t98200 : CertTree := (.conflictDup 1 3 6 8)
theorem t98200_ok : checkTreeNode 12 85 11 [1,10,3,0,6,8,9,4,0,5,2] [] [] t98200 = true := by
  decide +kernel
def t98199 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98199_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,9,4,0,5,2] [10] [] t98199 = true := by
  decide +kernel
def t98198 : CertTree := (.branch false t136814 [(3,t136815),(6,t136816),(8,t136817)])
theorem t98198_ok : checkTreeNode 12 85 11 [1,9,3,0,6,8,0,4,0,5,2] [] [] t98198 = true := by
  dsimp only [t98198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136814_ok,t136815_ok,t136816_ok,t136817_ok]
  decide +kernel
def t98197 : CertTree := (.dual 9999 [(714,p 0x113c631458a41842082102),(2143,p 0x113c63142908),(714,p 0x113463142908)] [])
theorem t98197_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,0,4,10,5,2] [] [] t98197 = true := by
  decide +kernel
def t98196 : CertTree := (.advance 1 3 t136813)
theorem t98196_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,10,4,0,5,2] [] [] t98196 = true := by
  dsimp only [t98196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136813_ok]
  decide +kernel
def t98195 : CertTree := (.advance 1 3 t136812)
theorem t98195_ok : checkTreeNode 12 85 11 [1,8,3,0,6,10,0,4,0,5,2] [] [] t98195 = true := by
  dsimp only [t98195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136812_ok]
  decide +kernel
def t98194 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t98194_ok : checkTreeNode 12 85 11 [1,8,3,10,6,0,0,4,0,5,2] [] [] t98194 = true := by
  decide +kernel
def t98193 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t98193_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,0,4,0,5,2] [10] [] t98193 = true := by
  decide +kernel
def t98192 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t98192_ok : checkTreeNode 12 85 11 [1,0,3,6,0,0,8,4,10,5,2] [] [] t98192 = true := by
  decide +kernel
def t98191 : CertTree := (.branch false t136808 [(1,t136809),(4,t136810),(8,t136811)])
theorem t98191_ok : checkTreeNode 12 85 11 [1,0,3,6,0,10,8,4,0,5,2] [] [] t98191 = true := by
  dsimp only [t98191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136808_ok,t136809_ok,t136810_ok,t136811_ok]
  decide +kernel
def t98190 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t98190_ok : checkTreeNode 12 85 11 [1,0,3,6,10,0,8,4,0,5,2] [] [] t98190 = true := by
  decide +kernel
def t98189 : CertTree := (.dual 10002 [(1667,p 0x17292812938f2c52902946),(5000,p 0x1a294a)] [])
theorem t98189_ok : checkTreeNode 12 85 11 [1,10,3,6,0,0,8,4,0,5,2] [] [] t98189 = true := by
  decide +kernel
def t98188 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t98188_ok : checkTreeNode 12 85 11 [1,0,3,6,0,0,8,4,0,5,2] [10] [] t98188 = true := by
  decide +kernel
def t98187 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t98187_ok : checkTreeNode 12 85 11 [1,0,3,6,0,8,0,4,10,5,2] [] [] t98187 = true := by
  decide +kernel
def t98186 : CertTree := (.branch false t136804 [(1,t136805),(4,t136806),(8,t136807)])
theorem t98186_ok : checkTreeNode 12 85 11 [1,0,3,6,0,8,10,4,0,5,2] [] [] t98186 = true := by
  dsimp only [t98186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136804_ok,t136805_ok,t136806_ok,t136807_ok]
  decide +kernel
def t98185 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t98185_ok : checkTreeNode 12 85 11 [1,0,3,6,10,8,0,4,0,5,2] [] [] t98185 = true := by
  decide +kernel
def t98184 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3452902946),(3333,p 0x739c294a)] [])
theorem t98184_ok : checkTreeNode 12 85 11 [1,10,3,6,0,8,0,4,0,5,2] [] [] t98184 = true := by
  decide +kernel
def t98183 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t98183_ok : checkTreeNode 12 85 11 [1,0,3,6,0,8,0,4,0,5,2] [10] [] t98183 = true := by
  decide +kernel
def t60399 : CertTree := (.conflictDup 5 7 8 10)
theorem t60399_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,6,4,9,5,2] [] [] t60399 = true := by
  decide +kernel
def t60398 : CertTree := (.advance 6 8 t98228)
theorem t60398_ok : checkTreeNode 12 85 10 [1,0,3,0,9,8,6,4,0,5,2] [] [] t60398 = true := by
  dsimp only [t60398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98228_ok]
  decide +kernel
def t60397 : CertTree := (.advance 6 8 t98227)
theorem t60397_ok : checkTreeNode 12 85 10 [1,0,3,9,0,8,6,4,0,5,2] [] [] t60397 = true := by
  dsimp only [t60397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98227_ok]
  decide +kernel
def t60396 : CertTree := (.conflictDup 0 2 6 8)
theorem t60396_ok : checkTreeNode 12 85 10 [1,9,3,0,0,8,6,4,0,5,2] [] [] t60396 = true := by
  decide +kernel
def t60395 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60395_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,6,4,0,5,2] [9] [] t60395 = true := by
  decide +kernel
def t60394 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60394_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,6,4,9,5,2] [] [] t60394 = true := by
  decide +kernel
def t60393 : CertTree := (.advance 6 8 t98226)
theorem t60393_ok : checkTreeNode 12 85 10 [1,0,3,0,8,9,6,4,0,5,2] [] [] t60393 = true := by
  dsimp only [t60393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98226_ok]
  decide +kernel
def t60392 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60392_ok : checkTreeNode 12 85 10 [1,0,3,9,8,0,6,4,0,5,2] [] [] t60392 = true := by
  decide +kernel
def t60391 : CertTree := (.conflictDup 0 2 6 8)
theorem t60391_ok : checkTreeNode 12 85 10 [1,9,3,0,8,0,6,4,0,5,2] [] [] t60391 = true := by
  decide +kernel
def t60390 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60390_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,6,4,0,5,2] [9] [] t60390 = true := by
  decide +kernel
def t60389 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60389_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,6,4,9,5,2] [] [] t60389 = true := by
  decide +kernel
def t60388 : CertTree := (.advance 6 8 t98225)
theorem t60388_ok : checkTreeNode 12 85 10 [1,0,3,8,0,9,6,4,0,5,2] [] [] t60388 = true := by
  dsimp only [t60388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98225_ok]
  decide +kernel
def t60387 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60387_ok : checkTreeNode 12 85 10 [1,0,3,8,9,0,6,4,0,5,2] [] [] t60387 = true := by
  decide +kernel
def t60386 : CertTree := (.conflictDup 0 2 6 8)
theorem t60386_ok : checkTreeNode 12 85 10 [1,9,3,8,0,0,6,4,0,5,2] [] [] t60386 = true := by
  decide +kernel
def t60385 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60385_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,6,4,0,5,2] [9] [] t60385 = true := by
  decide +kernel
def t60384 : CertTree := (.conflictDup 5 7 8 10)
theorem t60384_ok : checkTreeNode 12 85 10 [1,0,3,0,0,6,8,4,9,5,2] [] [] t60384 = true := by
  decide +kernel
def t60383 : CertTree := (.branch false t98221 [(1,t98222),(3,t98223),(8,t98224)])
theorem t60383_ok : checkTreeNode 12 85 10 [1,0,3,0,9,6,8,4,0,5,2] [] [] t60383 = true := by
  dsimp only [t60383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98221_ok,t98222_ok,t98223_ok,t98224_ok]
  decide +kernel
def t60382 : CertTree := (.conflictDup 2 4 6 8)
theorem t60382_ok : checkTreeNode 12 85 10 [1,0,3,9,0,6,8,4,0,5,2] [] [] t60382 = true := by
  decide +kernel
def t60381 : CertTree := (.conflictDup 1 3 6 8)
theorem t60381_ok : checkTreeNode 12 85 10 [1,9,3,0,0,6,8,4,0,5,2] [] [] t60381 = true := by
  decide +kernel
def t60380 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60380_ok : checkTreeNode 12 85 10 [1,0,3,0,0,6,8,4,0,5,2] [9] [] t60380 = true := by
  decide +kernel
def t60379 : CertTree := (.conflictDup 4 6 8 10)
theorem t60379_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,0,4,9,5,2] [] [] t60379 = true := by
  decide +kernel
def t60378 : CertTree := (.branch false t98217 [(1,t98218),(3,t98219),(8,t98220)])
theorem t60378_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,9,4,0,5,2] [] [] t60378 = true := by
  dsimp only [t60378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98217_ok,t98218_ok,t98219_ok,t98220_ok]
  decide +kernel
def t60377 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t60377_ok : checkTreeNode 12 85 10 [1,0,3,9,8,6,0,4,0,5,2] [] [] t60377 = true := by
  decide +kernel
def t60376 : CertTree := (.advance 0 2 t98216)
theorem t60376_ok : checkTreeNode 12 85 10 [1,9,3,0,8,6,0,4,0,5,2] [] [] t60376 = true := by
  dsimp only [t60376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98216_ok]
  decide +kernel
def t60375 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60375_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,0,4,0,5,2] [9] [] t60375 = true := by
  decide +kernel
def t60374 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t60374_ok : checkTreeNode 12 85 10 [1,0,3,8,0,6,0,4,9,5,2] [] [] t60374 = true := by
  decide +kernel
def t60373 : CertTree := (.branch false t98212 [(1,t98213),(4,t98214),(8,t98215)])
theorem t60373_ok : checkTreeNode 12 85 10 [1,0,3,8,0,6,9,4,0,5,2] [] [] t60373 = true := by
  dsimp only [t60373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98212_ok,t98213_ok,t98214_ok,t98215_ok]
  decide +kernel
def t60372 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t60372_ok : checkTreeNode 12 85 10 [1,0,3,8,9,6,0,4,0,5,2] [] [] t60372 = true := by
  decide +kernel
def t60371 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t60371_ok : checkTreeNode 12 85 10 [1,9,3,8,0,6,0,4,0,5,2] [] [] t60371 = true := by
  decide +kernel
def t60370 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t60370_ok : checkTreeNode 12 85 10 [1,0,3,8,0,6,0,4,0,5,2] [9] [] t60370 = true := by
  decide +kernel
def t60369 : CertTree := (.branch false t98207 [(3,t98208),(4,t98209),(6,t98210),(8,t98211)])
theorem t60369_ok : checkTreeNode 12 85 10 [1,8,3,0,0,6,0,4,0,5,2] [] [] t60369 = true := by
  dsimp only [t60369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98207_ok,t98208_ok,t98209_ok,t98210_ok,t98211_ok]
  decide +kernel
def t60368 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60368_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,8,4,9,5,2] [] [] t60368 = true := by
  decide +kernel
def t60367 : CertTree := (.branch false t98203 [(1,t98204),(3,t98205),(8,t98206)])
theorem t60367_ok : checkTreeNode 12 85 10 [1,0,3,0,6,9,8,4,0,5,2] [] [] t60367 = true := by
  dsimp only [t60367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98203_ok,t98204_ok,t98205_ok,t98206_ok]
  decide +kernel
def t60366 : CertTree := (.conflictDup 2 4 6 8)
theorem t60366_ok : checkTreeNode 12 85 10 [1,0,3,9,6,0,8,4,0,5,2] [] [] t60366 = true := by
  decide +kernel
def t60365 : CertTree := (.conflictDup 1 3 6 8)
theorem t60365_ok : checkTreeNode 12 85 10 [1,9,3,0,6,0,8,4,0,5,2] [] [] t60365 = true := by
  decide +kernel
def t60364 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60364_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,8,4,0,5,2] [9] [] t60364 = true := by
  decide +kernel
def t60363 : CertTree := (.conflictDup 4 6 8 10)
theorem t60363_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,0,4,9,5,2] [] [] t60363 = true := by
  decide +kernel
def t60362 : CertTree := (.branch false t98199 [(1,t98200),(3,t98201),(8,t98202)])
theorem t60362_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,9,4,0,5,2] [] [] t60362 = true := by
  dsimp only [t60362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98199_ok,t98200_ok,t98201_ok,t98202_ok]
  decide +kernel
def t60361 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t60361_ok : checkTreeNode 12 85 10 [1,0,3,9,6,8,0,4,0,5,2] [] [] t60361 = true := by
  decide +kernel
def t60360 : CertTree := (.advance 0 2 t98198)
theorem t60360_ok : checkTreeNode 12 85 10 [1,9,3,0,6,8,0,4,0,5,2] [] [] t60360 = true := by
  dsimp only [t60360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98198_ok]
  decide +kernel
def t60359 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60359_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,0,4,0,5,2] [9] [] t60359 = true := by
  decide +kernel
def t60358 : CertTree := (.branch false t98193 [(3,t98194),(5,t98195),(6,t98196),(8,t98197)])
theorem t60358_ok : checkTreeNode 12 85 10 [1,8,3,0,6,0,0,4,0,5,2] [] [] t60358 = true := by
  dsimp only [t60358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98193_ok,t98194_ok,t98195_ok,t98196_ok,t98197_ok]
  decide +kernel
def t60357 : CertTree := (.branch false t98188 [(1,t98189),(4,t98190),(5,t98191),(8,t98192)])
theorem t60357_ok : checkTreeNode 12 85 10 [1,0,3,6,0,0,8,4,0,5,2] [] [] t60357 = true := by
  dsimp only [t60357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98188_ok,t98189_ok,t98190_ok,t98191_ok,t98192_ok]
  decide +kernel
def t60356 : CertTree := (.branch false t98183 [(1,t98184),(4,t98185),(6,t98186),(8,t98187)])
theorem t60356_ok : checkTreeNode 12 85 10 [1,0,3,6,0,8,0,4,0,5,2] [] [] t60356 = true := by
  dsimp only [t60356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98183_ok,t98184_ok,t98185_ok,t98186_ok,t98187_ok]
  decide +kernel
def t32031 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t32031_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,6,4,8,5,2] [] [] t32031 = true := by
  decide +kernel
def t32030 : CertTree := (.branch false t60395 [(1,t60396),(3,t60397),(4,t60398),(8,t60399)])
theorem t32030_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,6,4,0,5,2] [] [] t32030 = true := by
  dsimp only [t32030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60395_ok,t60396_ok,t60397_ok,t60398_ok,t60399_ok]
  decide +kernel
def t32029 : CertTree := (.branch false t60390 [(1,t60391),(3,t60392),(5,t60393),(8,t60394)])
theorem t32029_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,6,4,0,5,2] [] [] t32029 = true := by
  dsimp only [t32029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60390_ok,t60391_ok,t60392_ok,t60393_ok,t60394_ok]
  decide +kernel
def t32028 : CertTree := (.branch false t60385 [(1,t60386),(4,t60387),(5,t60388),(8,t60389)])
theorem t32028_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,6,4,0,5,2] [] [] t32028 = true := by
  dsimp only [t32028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60385_ok,t60386_ok,t60387_ok,t60388_ok,t60389_ok]
  decide +kernel
def t32027 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a258a41842082102),(3,p 0x6962108)] [])
theorem t32027_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,6,4,0,5,2] [] [] t32027 = true := by
  decide +kernel
def t32026 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t32026_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,6,4,0,5,2] [8] [] t32026 = true := by
  decide +kernel
def t32025 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t32025_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,0,4,8,5,2] [] [] t32025 = true := by
  decide +kernel
def t32024 : CertTree := (.branch false t60380 [(1,t60381),(3,t60382),(4,t60383),(8,t60384)])
theorem t32024_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,8,4,0,5,2] [] [] t32024 = true := by
  dsimp only [t32024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60380_ok,t60381_ok,t60382_ok,t60383_ok,t60384_ok]
  decide +kernel
def t32023 : CertTree := (.branch false t60375 [(1,t60376),(3,t60377),(6,t60378),(8,t60379)])
theorem t32023_ok : checkTreeNode 12 85 9 [1,0,3,0,8,6,0,4,0,5,2] [] [] t32023 = true := by
  dsimp only [t32023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60375_ok,t60376_ok,t60377_ok,t60378_ok,t60379_ok]
  decide +kernel
def t32022 : CertTree := (.branch false t60370 [(1,t60371),(4,t60372),(6,t60373),(8,t60374)])
theorem t32022_ok : checkTreeNode 12 85 9 [1,0,3,8,0,6,0,4,0,5,2] [] [] t32022 = true := by
  dsimp only [t32022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60370_ok,t60371_ok,t60372_ok,t60373_ok,t60374_ok]
  decide +kernel
def t32021 : CertTree := (.advance 0 2 t60369)
theorem t32021_ok : checkTreeNode 12 85 9 [1,8,3,0,0,6,0,4,0,5,2] [] [] t32021 = true := by
  dsimp only [t32021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60369_ok]
  decide +kernel
def t32020 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32020_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,0,4,0,5,2] [8] [] t32020 = true := by
  decide +kernel
def t32019 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t32019_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,0,4,8,5,2] [] [] t32019 = true := by
  decide +kernel
def t32018 : CertTree := (.branch false t60364 [(1,t60365),(3,t60366),(5,t60367),(8,t60368)])
theorem t32018_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,8,4,0,5,2] [] [] t32018 = true := by
  dsimp only [t32018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60364_ok,t60365_ok,t60366_ok,t60367_ok,t60368_ok]
  decide +kernel
def t32017 : CertTree := (.branch false t60359 [(1,t60360),(3,t60361),(6,t60362),(8,t60363)])
theorem t32017_ok : checkTreeNode 12 85 9 [1,0,3,0,6,8,0,4,0,5,2] [] [] t32017 = true := by
  dsimp only [t32017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60359_ok,t60360_ok,t60361_ok,t60362_ok,t60363_ok]
  decide +kernel
def t32016 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32016_ok : checkTreeNode 12 85 9 [1,0,3,8,6,0,0,4,0,5,2] [] [] t32016 = true := by
  decide +kernel
def t32015 : CertTree := (.advance 0 2 t60358)
theorem t32015_ok : checkTreeNode 12 85 9 [1,8,3,0,6,0,0,4,0,5,2] [] [] t32015 = true := by
  dsimp only [t32015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60358_ok]
  decide +kernel
def t32014 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32014_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,0,4,0,5,2] [8] [] t32014 = true := by
  decide +kernel
def t32013 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t32013_ok : checkTreeNode 12 85 9 [1,0,3,6,0,0,0,4,8,5,2] [] [] t32013 = true := by
  decide +kernel
def t32012 : CertTree := (.advance 2 4 t60357)
theorem t32012_ok : checkTreeNode 12 85 9 [1,0,3,6,0,0,8,4,0,5,2] [] [] t32012 = true := by
  dsimp only [t32012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60357_ok]
  decide +kernel
def t32011 : CertTree := (.advance 2 4 t60356)
theorem t32011_ok : checkTreeNode 12 85 9 [1,0,3,6,0,8,0,4,0,5,2] [] [] t32011 = true := by
  dsimp only [t32011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60356_ok]
  decide +kernel
def t32010 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32010_ok : checkTreeNode 12 85 9 [1,0,3,6,8,0,0,4,0,5,2] [] [] t32010 = true := by
  decide +kernel
def t32009 : CertTree := (.conflictDup 0 2 2 4)
theorem t32009_ok : checkTreeNode 12 85 9 [1,8,3,6,0,0,0,4,0,5,2] [] [] t32009 = true := by
  decide +kernel
def t32008 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t32008_ok : checkTreeNode 12 85 9 [1,0,3,6,0,0,0,4,0,5,2] [8] [] t32008 = true := by
  decide +kernel
def t16029 : CertTree := (.branch false t32026 [(1,t32027),(3,t32028),(4,t32029),(5,t32030),(8,t32031)])
theorem t16029_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,6,4,0,5,2] [] [] t16029 = true := by
  dsimp only [t16029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32026_ok,t32027_ok,t32028_ok,t32029_ok,t32030_ok,t32031_ok]
  decide +kernel
def t16028 : CertTree := (.branch false t32020 [(1,t32021),(3,t32022),(4,t32023),(6,t32024),(8,t32025)])
theorem t16028_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,0,4,0,5,2] [] [] t16028 = true := by
  dsimp only [t16028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32020_ok,t32021_ok,t32022_ok,t32023_ok,t32024_ok,t32025_ok]
  decide +kernel
def t16027 : CertTree := (.branch false t32014 [(1,t32015),(3,t32016),(5,t32017),(6,t32018),(8,t32019)])
theorem t16027_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,0,4,0,5,2] [] [] t16027 = true := by
  dsimp only [t16027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32014_ok,t32015_ok,t32016_ok,t32017_ok,t32018_ok,t32019_ok]
  decide +kernel
def t16026 : CertTree := (.branch false t32008 [(1,t32009),(4,t32010),(5,t32011),(6,t32012),(8,t32013)])
theorem t16026_ok : checkTreeNode 12 85 8 [1,0,3,6,0,0,0,4,0,5,2] [] [] t16026 = true := by
  dsimp only [t16026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32008_ok,t32009_ok,t32010_ok,t32011_ok,t32012_ok,t32013_ok]
  decide +kernel
def t7403 : CertTree := (.dual 10001 [(263,p 0x5d344f1883162882),(790,p 0x4d13cd1483122082),(789,p 0x113cd14840e1882)] [])
theorem t7403_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,4,6,5,2] [] [] t7403 = true := by
  decide +kernel
def t7402 : CertTree := (.advance 9 11 t16029)
theorem t7402_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,6,4,0,5,2] [] [] t7402 = true := by
  dsimp only [t7402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16029_ok]
  decide +kernel
def t7401 : CertTree := (.advance 9 11 t16028)
theorem t7401_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,0,4,0,5,2] [] [] t7401 = true := by
  dsimp only [t7401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16028_ok]
  decide +kernel
def t7400 : CertTree := (.advance 9 11 t16027)
theorem t7400_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,0,4,0,5,2] [] [] t7400 = true := by
  dsimp only [t7400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16027_ok]
  decide +kernel
def t7399 : CertTree := (.advance 9 11 t16026)
theorem t7399_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,0,4,0,5,2] [] [] t7399 = true := by
  dsimp only [t7399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16026_ok]
  decide +kernel
def t7398 : CertTree := (.conflictDup 0 2 9 11)
theorem t7398_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,0,4,0,5,2] [] [] t7398 = true := by
  decide +kernel
def t7397 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7397_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,4,0,5,2] [6] [] t7397 = true := by
  decide +kernel
def t2880 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f1883162882),(1,p 0xb96a4974d13cd1483122082),(2,p 0xb96a4974513cd1083122082),(3,p 0x2e5a924513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t2880_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,0,4,0,2] [5] [] t2880 = true := by
  decide +kernel
def t2879 : CertTree := (.branch false t7397 [(1,t7398),(3,t7399),(4,t7400),(5,t7401),(6,t7402),(8,t7403)])
theorem t2879_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,4,0,5,2] [] [] t2879 = true := by
  dsimp only [t2879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7397_ok,t7398_ok,t7399_ok,t7400_ok,t7401_ok,t7402_ok,t7403_ok]
  decide +kernel
end Pure12L85
