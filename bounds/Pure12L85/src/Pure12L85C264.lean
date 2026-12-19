import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210524 : CertTree := (.conflictDup 4 7 8 10)
theorem t210524_ok : checkTreeNode 12 85 17 [1,11,3,0,8,9,4,6,16,5,2] [] [] t210524 = true := by
  decide +kernel
def t210523 : CertTree := (.conflictDup 2 4 5 8)
theorem t210523_ok : checkTreeNode 12 85 17 [1,11,3,16,8,9,4,6,0,5,2] [] [] t210523 = true := by
  decide +kernel
def t210522 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210522_ok : checkTreeNode 12 85 17 [1,11,3,0,8,9,4,6,0,5,2] [16] [] t210522 = true := by
  decide +kernel
def t210521 : CertTree := (.conflictDup 0 4 7 10)
theorem t210521_ok : checkTreeNode 12 85 17 [1,8,3,16,6,15,4,10,13,5,2] [] [] t210521 = true := by
  decide +kernel
def t210520 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210520_ok : checkTreeNode 12 85 17 [1,8,3,0,6,15,4,10,13,5,2] [16] [] t210520 = true := by
  decide +kernel
def t210519 : CertTree := (.conflictDup 3 5 8 11)
theorem t210519_ok : checkTreeNode 12 85 17 [1,8,3,16,6,13,4,10,15,5,2] [] [] t210519 = true := by
  decide +kernel
def t210518 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210518_ok : checkTreeNode 12 85 17 [1,8,3,0,6,13,4,10,15,5,2] [16] [] t210518 = true := by
  decide +kernel
def t209145 : CertTree := (.branch false t210522 [(3,t210523),(8,t210524)])
theorem t209145_ok : checkTreeNode 12 85 16 [1,11,3,0,8,9,4,6,0,5,2] [] [] t209145 = true := by
  dsimp only [t209145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210522_ok,t210523_ok,t210524_ok]
  decide +kernel
def t209144 : CertTree := (.branch false t210520 [(3,t210521)])
theorem t209144_ok : checkTreeNode 12 85 16 [1,8,3,0,6,15,4,10,13,5,2] [] [] t209144 = true := by
  dsimp only [t209144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210520_ok,t210521_ok]
  decide +kernel
def t209143 : CertTree := (.conflictDup 2 4 8 10)
theorem t209143_ok : checkTreeNode 12 85 16 [1,8,3,15,6,0,4,10,13,5,2] [] [] t209143 = true := by
  decide +kernel
def t209142 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209142_ok : checkTreeNode 12 85 16 [1,8,3,0,6,0,4,10,13,5,2] [15] [] t209142 = true := by
  decide +kernel
def t209141 : CertTree := (.branch false t210518 [(3,t210519)])
theorem t209141_ok : checkTreeNode 12 85 16 [1,8,3,0,6,13,4,10,15,5,2] [] [] t209141 = true := by
  dsimp only [t209141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210518_ok,t210519_ok]
  decide +kernel
def t209140 : CertTree := (.conflictDup 0 4 5 8)
theorem t209140_ok : checkTreeNode 12 85 16 [1,8,3,15,6,13,4,10,0,5,2] [] [] t209140 = true := by
  decide +kernel
def t209139 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209139_ok : checkTreeNode 12 85 16 [1,8,3,0,6,13,4,10,0,5,2] [15] [] t209139 = true := by
  decide +kernel
def t209138 : CertTree := (.conflictDup 2 5 8 11)
theorem t209138_ok : checkTreeNode 12 85 16 [1,8,3,13,6,0,4,10,15,5,2] [] [] t209138 = true := by
  decide +kernel
def t209137 : CertTree := (.conflictDup 3 5 5 7)
theorem t209137_ok : checkTreeNode 12 85 16 [1,8,3,13,6,15,4,10,0,5,2] [] [] t209137 = true := by
  decide +kernel
def t209136 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209136_ok : checkTreeNode 12 85 16 [1,8,3,13,6,0,4,10,0,5,2] [15] [] t209136 = true := by
  decide +kernel
def t204757 : CertTree := (.advance 0 3 t209145)
theorem t204757_ok : checkTreeNode 12 85 15 [1,11,3,0,8,9,4,6,0,5,2] [] [] t204757 = true := by
  dsimp only [t204757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209145_ok]
  decide +kernel
def t204756 : CertTree := (.branch false t209142 [(3,t209143),(5,t209144)])
theorem t204756_ok : checkTreeNode 12 85 15 [1,8,3,0,6,0,4,10,13,5,2] [] [] t204756 = true := by
  dsimp only [t204756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209142_ok,t209143_ok,t209144_ok]
  decide +kernel
def t204755 : CertTree := (.branch false t209139 [(3,t209140),(8,t209141)])
theorem t204755_ok : checkTreeNode 12 85 15 [1,8,3,0,6,13,4,10,0,5,2] [] [] t204755 = true := by
  dsimp only [t204755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209139_ok,t209140_ok,t209141_ok]
  decide +kernel
def t204754 : CertTree := (.branch false t209136 [(5,t209137),(8,t209138)])
theorem t204754_ok : checkTreeNode 12 85 15 [1,8,3,13,6,0,4,10,0,5,2] [] [] t204754 = true := by
  dsimp only [t204754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209136_ok,t209137_ok,t209138_ok]
  decide +kernel
def t193676 : CertTree := (.advance 1 3 t204757)
theorem t193676_ok : checkTreeNode 12 85 14 [1,11,3,0,8,9,4,6,0,5,2] [] [] t193676 = true := by
  dsimp only [t193676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204757_ok]
  decide +kernel
def t193675 : CertTree := (.conflictDup 6 8 8 11)
theorem t193675_ok : checkTreeNode 12 85 14 [1,8,3,0,6,0,4,13,10,5,2] [] [] t193675 = true := by
  decide +kernel
def t193674 : CertTree := (.conflictDup 5 7 8 11)
theorem t193674_ok : checkTreeNode 12 85 14 [1,8,3,0,6,13,4,0,10,5,2] [] [] t193674 = true := by
  decide +kernel
def t193673 : CertTree := (.dual 10000 [(1429,p 0x1321071e398a),(1428,p 0x1121071e318a)] [])
theorem t193673_ok : checkTreeNode 12 85 14 [1,8,3,13,6,0,4,0,10,5,2] [] [] t193673 = true := by
  decide +kernel
def t193672 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t193672_ok : checkTreeNode 12 85 14 [1,8,3,0,6,0,4,0,10,5,2] [13] [] t193672 = true := by
  decide +kernel
def t193671 : CertTree := (.advance 6 8 t204756)
theorem t193671_ok : checkTreeNode 12 85 14 [1,8,3,0,6,0,4,10,13,5,2] [] [] t193671 = true := by
  dsimp only [t193671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204756_ok]
  decide +kernel
def t193670 : CertTree := (.advance 6 8 t204755)
theorem t193670_ok : checkTreeNode 12 85 14 [1,8,3,0,6,13,4,10,0,5,2] [] [] t193670 = true := by
  dsimp only [t193670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204755_ok]
  decide +kernel
def t193669 : CertTree := (.advance 6 8 t204754)
theorem t193669_ok : checkTreeNode 12 85 14 [1,8,3,13,6,0,4,10,0,5,2] [] [] t193669 = true := by
  dsimp only [t193669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204754_ok]
  decide +kernel
def t193668 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t193668_ok : checkTreeNode 12 85 14 [1,8,3,0,6,0,4,10,0,5,2] [13] [] t193668 = true := by
  decide +kernel
def t171559 : CertTree := (.advance 5 7 t193676)
theorem t171559_ok : checkTreeNode 12 85 13 [1,11,3,0,8,9,4,6,0,5,2] [] [] t171559 = true := by
  dsimp only [t171559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193676_ok]
  decide +kernel
def t171558 : CertTree := (.conflictDup 5 8 8 11)
theorem t171558_ok : checkTreeNode 12 85 13 [1,0,3,8,0,9,4,6,12,5,2] [] [] t171558 = true := by
  decide +kernel
def t171557 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t171557_ok : checkTreeNode 12 85 13 [1,0,3,8,12,9,4,6,0,5,2] [] [] t171557 = true := by
  decide +kernel
def t171556 : CertTree := (.conflictDup 0 2 5 7)
theorem t171556_ok : checkTreeNode 12 85 13 [1,12,3,8,0,9,4,6,0,5,2] [] [] t171556 = true := by
  decide +kernel
def t171555 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171555_ok : checkTreeNode 12 85 13 [1,0,3,8,0,9,4,6,0,5,2] [12] [] t171555 = true := by
  decide +kernel
def t171554 : CertTree := (.conflictDup 6 8 8 11)
theorem t171554_ok : checkTreeNode 12 85 13 [1,0,3,8,0,6,4,12,9,5,2] [] [] t171554 = true := by
  decide +kernel
def t171553 : CertTree := (.dual 10001 [(60,p 0x2e4a0e2106162882),(1145,p 0x2e4a0e2106122082),(60,p 0x2a4a0e2106122082),(181,p 0x26420e2106122082),(120,p 0x112107122082),(121,p 0x1121070e1882)] [])
theorem t171553_ok : checkTreeNode 12 85 13 [1,0,3,8,12,6,4,0,9,5,2] [] [] t171553 = true := by
  decide +kernel
def t171552 : CertTree := (.conflictDup 0 3 8 11)
theorem t171552_ok : checkTreeNode 12 85 13 [1,12,3,8,0,6,4,0,9,5,2] [] [] t171552 = true := by
  decide +kernel
def t171551 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171551_ok : checkTreeNode 12 85 13 [1,0,3,8,0,6,4,0,9,5,2] [12] [] t171551 = true := by
  decide +kernel
def t171550 : CertTree := (.conflictDup 5 8 8 11)
theorem t171550_ok : checkTreeNode 12 85 13 [1,0,3,8,0,6,4,9,12,5,2] [] [] t171550 = true := by
  decide +kernel
def t171549 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t171549_ok : checkTreeNode 12 85 13 [1,0,3,8,12,6,4,9,0,5,2] [] [] t171549 = true := by
  decide +kernel
def t171548 : CertTree := (.conflictDup 0 2 6 8)
theorem t171548_ok : checkTreeNode 12 85 13 [1,12,3,8,0,6,4,9,0,5,2] [] [] t171548 = true := by
  decide +kernel
def t171547 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171547_ok : checkTreeNode 12 85 13 [1,0,3,8,0,6,4,9,0,5,2] [12] [] t171547 = true := by
  decide +kernel
def t171546 : CertTree := (.branch false t193672 [(3,t193673),(5,t193674),(7,t193675)])
theorem t171546_ok : checkTreeNode 12 85 13 [1,8,3,0,6,0,4,0,10,5,2] [] [] t171546 = true := by
  dsimp only [t171546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193672_ok,t193673_ok,t193674_ok,t193675_ok]
  decide +kernel
def t171545 : CertTree := (.branch false t193668 [(3,t193669),(5,t193670),(8,t193671)])
theorem t171545_ok : checkTreeNode 12 85 13 [1,8,3,0,6,0,4,10,0,5,2] [] [] t171545 = true := by
  dsimp only [t171545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193668_ok,t193669_ok,t193670_ok,t193671_ok]
  decide +kernel
def t136783 : CertTree := (.conflictDup 5 8 8 11)
theorem t136783_ok : checkTreeNode 12 85 12 [1,0,3,0,9,8,4,6,11,5,2] [] [] t136783 = true := by
  decide +kernel
def t136782 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136782_ok : checkTreeNode 12 85 12 [1,0,3,11,9,8,4,6,0,5,2] [] [] t136782 = true := by
  decide +kernel
def t136781 : CertTree := (.conflictDup 0 2 5 7)
theorem t136781_ok : checkTreeNode 12 85 12 [1,11,3,0,9,8,4,6,0,5,2] [] [] t136781 = true := by
  decide +kernel
def t136780 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136780_ok : checkTreeNode 12 85 12 [1,0,3,0,9,8,4,6,0,5,2] [11] [] t136780 = true := by
  decide +kernel
def t136779 : CertTree := (.conflictDup 4 6 7 9)
theorem t136779_ok : checkTreeNode 12 85 12 [1,0,3,0,8,9,4,6,11,5,2] [] [] t136779 = true := by
  decide +kernel
def t136778 : CertTree := (.conflictDup 3 5 5 8)
theorem t136778_ok : checkTreeNode 12 85 12 [1,0,3,11,8,9,4,6,0,5,2] [] [] t136778 = true := by
  decide +kernel
def t136777 : CertTree := (.advance 0 2 t171559)
theorem t136777_ok : checkTreeNode 12 85 12 [1,11,3,0,8,9,4,6,0,5,2] [] [] t136777 = true := by
  dsimp only [t136777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171559_ok]
  decide +kernel
def t136776 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136776_ok : checkTreeNode 12 85 12 [1,0,3,0,8,9,4,6,0,5,2] [11] [] t136776 = true := by
  decide +kernel
def t136775 : CertTree := (.branch false t171555 [(1,t171556),(4,t171557),(8,t171558)])
theorem t136775_ok : checkTreeNode 12 85 12 [1,0,3,8,0,9,4,6,0,5,2] [] [] t136775 = true := by
  dsimp only [t136775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171555_ok,t171556_ok,t171557_ok,t171558_ok]
  decide +kernel
def t136774 : CertTree := (.conflictDup 6 8 8 11)
theorem t136774_ok : checkTreeNode 12 85 12 [1,0,3,9,0,6,4,11,8,5,2] [] [] t136774 = true := by
  decide +kernel
def t136773 : CertTree := (.dual 16 [(2,p 0x2e4a0e2106122082),(1,p 0x1121070e1882)] [])
theorem t136773_ok : checkTreeNode 12 85 12 [1,0,3,9,11,6,4,0,8,5,2] [] [] t136773 = true := by
  decide +kernel
def t136772 : CertTree := (.conflictDup 0 3 8 11)
theorem t136772_ok : checkTreeNode 12 85 12 [1,11,3,9,0,6,4,0,8,5,2] [] [] t136772 = true := by
  decide +kernel
def t136771 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136771_ok : checkTreeNode 12 85 12 [1,0,3,9,0,6,4,0,8,5,2] [11] [] t136771 = true := by
  decide +kernel
def t136770 : CertTree := (.branch false t171551 [(1,t171552),(4,t171553),(7,t171554)])
theorem t136770_ok : checkTreeNode 12 85 12 [1,0,3,8,0,6,4,0,9,5,2] [] [] t136770 = true := by
  dsimp only [t136770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171551_ok,t171552_ok,t171553_ok,t171554_ok]
  decide +kernel
def t136769 : CertTree := (.branch false t171547 [(1,t171548),(4,t171549),(8,t171550)])
theorem t136769_ok : checkTreeNode 12 85 12 [1,0,3,8,0,6,4,9,0,5,2] [] [] t136769 = true := by
  dsimp only [t136769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171547_ok,t171548_ok,t171549_ok,t171550_ok]
  decide +kernel
def t136768 : CertTree := (.advance 0 3 t171546)
theorem t136768_ok : checkTreeNode 12 85 12 [1,8,3,0,6,0,4,0,10,5,2] [] [] t136768 = true := by
  dsimp only [t136768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171546_ok]
  decide +kernel
def t136767 : CertTree := (.advance 0 3 t171545)
theorem t136767_ok : checkTreeNode 12 85 12 [1,8,3,0,6,0,4,10,0,5,2] [] [] t136767 = true := by
  dsimp only [t136767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171545_ok]
  decide +kernel
def t136766 : CertTree := (.conflictDup 6 8 8 11)
theorem t136766_ok : checkTreeNode 12 85 12 [1,0,3,6,0,10,4,11,8,5,2] [] [] t136766 = true := by
  decide +kernel
def t136765 : CertTree := (.dual 10001 [(60,p 0x2e4a0e2106162882),(1145,p 0x2e4a0e2106122082),(60,p 0x2a4a0e2106122082),(181,p 0x26420e2106122082),(120,p 0x112107122082),(121,p 0x1121070e1882)] [])
theorem t136765_ok : checkTreeNode 12 85 12 [1,0,3,6,11,10,4,0,8,5,2] [] [] t136765 = true := by
  decide +kernel
def t136764 : CertTree := (.conflictDup 0 3 8 11)
theorem t136764_ok : checkTreeNode 12 85 12 [1,11,3,6,0,10,4,0,8,5,2] [] [] t136764 = true := by
  decide +kernel
def t136763 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136763_ok : checkTreeNode 12 85 12 [1,0,3,6,0,10,4,0,8,5,2] [11] [] t136763 = true := by
  decide +kernel
def t136762 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136762_ok : checkTreeNode 12 85 12 [1,0,3,6,0,10,4,8,11,5,2] [] [] t136762 = true := by
  decide +kernel
def t136761 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136761_ok : checkTreeNode 12 85 12 [1,0,3,6,11,10,4,8,0,5,2] [] [] t136761 = true := by
  decide +kernel
def t136760 : CertTree := (.conflictDup 0 2 6 8)
theorem t136760_ok : checkTreeNode 12 85 12 [1,11,3,6,0,10,4,8,0,5,2] [] [] t136760 = true := by
  decide +kernel
def t136759 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136759_ok : checkTreeNode 12 85 12 [1,0,3,6,0,10,4,8,0,5,2] [11] [] t136759 = true := by
  decide +kernel
def t136758 : CertTree := (.conflictDup 6 8 8 10)
theorem t136758_ok : checkTreeNode 12 85 12 [1,0,3,6,0,8,4,11,10,5,2] [] [] t136758 = true := by
  decide +kernel
def t136757 : CertTree := (.conflictDup 3 5 8 11)
theorem t136757_ok : checkTreeNode 12 85 12 [1,0,3,6,11,8,4,0,10,5,2] [] [] t136757 = true := by
  decide +kernel
def t136756 : CertTree := (.conflictDup 0 3 8 10)
theorem t136756_ok : checkTreeNode 12 85 12 [1,11,3,6,0,8,4,0,10,5,2] [] [] t136756 = true := by
  decide +kernel
def t136755 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136755_ok : checkTreeNode 12 85 12 [1,0,3,6,0,8,4,0,10,5,2] [11] [] t136755 = true := by
  decide +kernel
def t136754 : CertTree := (.dual 10001 [(608,p 0x2239481ca3162882),(406,p 0x1e294814a3122082),(675,p 0x14a50e1882)] [])
theorem t136754_ok : checkTreeNode 12 85 12 [1,0,3,6,0,8,4,10,11,5,2] [] [] t136754 = true := by
  decide +kernel
def t136753 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136753_ok : checkTreeNode 12 85 12 [1,0,3,6,11,8,4,10,0,5,2] [] [] t136753 = true := by
  decide +kernel
def t136752 : CertTree := (.conflictDup 1 3 6 8)
theorem t136752_ok : checkTreeNode 12 85 12 [1,11,3,6,0,8,4,10,0,5,2] [] [] t136752 = true := by
  decide +kernel
def t136751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136751_ok : checkTreeNode 12 85 12 [1,0,3,6,0,8,4,10,0,5,2] [11] [] t136751 = true := by
  decide +kernel
def t98161 : CertTree := (.conflictDup 4 7 7 10)
theorem t98161_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,4,10,6,5,2] [] [] t98161 = true := by
  decide +kernel
def t98160 : CertTree := (.conflictDup 2 4 8 11)
theorem t98160_ok : checkTreeNode 12 85 11 [1,0,3,10,9,8,4,0,6,5,2] [] [] t98160 = true := by
  decide +kernel
def t98159 : CertTree := (.conflictDup 1 3 8 11)
theorem t98159_ok : checkTreeNode 12 85 11 [1,10,3,0,9,8,4,0,6,5,2] [] [] t98159 = true := by
  decide +kernel
def t98158 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t98158_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,4,0,6,5,2] [10] [] t98158 = true := by
  decide +kernel
def t98157 : CertTree := (.branch false t136780 [(1,t136781),(3,t136782),(8,t136783)])
theorem t98157_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,4,6,0,5,2] [] [] t98157 = true := by
  dsimp only [t98157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136780_ok,t136781_ok,t136782_ok,t136783_ok]
  decide +kernel
def t98156 : CertTree := (.branch false t136776 [(1,t136777),(3,t136778),(8,t136779)])
theorem t98156_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,4,6,0,5,2] [] [] t98156 = true := by
  dsimp only [t98156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136776_ok,t136777_ok,t136778_ok,t136779_ok]
  decide +kernel
def t98155 : CertTree := (.advance 2 4 t136775)
theorem t98155_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,4,6,0,5,2] [] [] t98155 = true := by
  dsimp only [t98155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136775_ok]
  decide +kernel
def t98154 : CertTree := (.branch false t136771 [(1,t136772),(4,t136773),(7,t136774)])
theorem t98154_ok : checkTreeNode 12 85 11 [1,0,3,9,0,6,4,0,8,5,2] [] [] t98154 = true := by
  dsimp only [t98154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136771_ok,t136772_ok,t136773_ok,t136774_ok]
  decide +kernel
def t98153 : CertTree := (.advance 2 4 t136770)
theorem t98153_ok : checkTreeNode 12 85 11 [1,0,3,8,0,6,4,0,9,5,2] [] [] t98153 = true := by
  dsimp only [t98153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136770_ok]
  decide +kernel
def t98152 : CertTree := (.advance 2 4 t136769)
theorem t98152_ok : checkTreeNode 12 85 11 [1,0,3,8,0,6,4,9,0,5,2] [] [] t98152 = true := by
  dsimp only [t98152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136769_ok]
  decide +kernel
def t98151 : CertTree := (.conflictDup 4 6 8 10)
theorem t98151_ok : checkTreeNode 12 85 11 [1,0,3,0,6,9,4,8,10,5,2] [] [] t98151 = true := by
  decide +kernel
def t98150 : CertTree := (.conflictDup 2 4 5 7)
theorem t98150_ok : checkTreeNode 12 85 11 [1,0,3,10,6,9,4,8,0,5,2] [] [] t98150 = true := by
  decide +kernel
def t98149 : CertTree := (.conflictDup 1 3 5 7)
theorem t98149_ok : checkTreeNode 12 85 11 [1,10,3,0,6,9,4,8,0,5,2] [] [] t98149 = true := by
  decide +kernel
def t98148 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98148_ok : checkTreeNode 12 85 11 [1,0,3,0,6,9,4,8,0,5,2] [10] [] t98148 = true := by
  decide +kernel
def t98147 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t98147_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,4,9,10,5,2] [] [] t98147 = true := by
  decide +kernel
def t98146 : CertTree := (.conflictDup 2 4 6 8)
theorem t98146_ok : checkTreeNode 12 85 11 [1,0,3,10,6,8,4,9,0,5,2] [] [] t98146 = true := by
  decide +kernel
def t98145 : CertTree := (.conflictDup 1 3 6 8)
theorem t98145_ok : checkTreeNode 12 85 11 [1,10,3,0,6,8,4,9,0,5,2] [] [] t98145 = true := by
  decide +kernel
def t98144 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98144_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,4,9,0,5,2] [10] [] t98144 = true := by
  decide +kernel
def t98143 : CertTree := (.advance 1 3 t136768)
theorem t98143_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,4,0,10,5,2] [] [] t98143 = true := by
  dsimp only [t98143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136768_ok]
  decide +kernel
def t98142 : CertTree := (.advance 1 3 t136767)
theorem t98142_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,4,10,0,5,2] [] [] t98142 = true := by
  dsimp only [t98142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136767_ok]
  decide +kernel
def t98141 : CertTree := (.dual 10000 [(3333,p 0x5d12107162106),(3334,p 0x4210)] [])
theorem t98141_ok : checkTreeNode 12 85 11 [1,8,3,0,6,10,4,0,0,5,2] [] [] t98141 = true := by
  decide +kernel
def t98140 : CertTree := (.dual 4 [(1,p 0x5d321071e398a),(1,p 0x4210)] [])
theorem t98140_ok : checkTreeNode 12 85 11 [1,8,3,10,6,0,4,0,0,5,2] [] [] t98140 = true := by
  decide +kernel
def t98139 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t98139_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,4,0,0,5,2] [10] [] t98139 = true := by
  decide +kernel
def t98138 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t98138_ok : checkTreeNode 12 85 11 [1,0,3,6,0,0,4,10,8,5,2] [] [] t98138 = true := by
  decide +kernel
def t98137 : CertTree := (.branch false t136763 [(1,t136764),(4,t136765),(7,t136766)])
theorem t98137_ok : checkTreeNode 12 85 11 [1,0,3,6,0,10,4,0,8,5,2] [] [] t98137 = true := by
  dsimp only [t98137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136763_ok,t136764_ok,t136765_ok,t136766_ok]
  decide +kernel
def t98136 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t98136_ok : checkTreeNode 12 85 11 [1,0,3,6,10,0,4,0,8,5,2] [] [] t98136 = true := by
  decide +kernel
def t98135 : CertTree := (.conflictDup 1 3 8 10)
theorem t98135_ok : checkTreeNode 12 85 11 [1,10,3,6,0,0,4,0,8,5,2] [] [] t98135 = true := by
  decide +kernel
def t98134 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t98134_ok : checkTreeNode 12 85 11 [1,0,3,6,0,0,4,0,8,5,2] [10] [] t98134 = true := by
  decide +kernel
def t98133 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t98133_ok : checkTreeNode 12 85 11 [1,0,3,6,0,0,4,8,10,5,2] [] [] t98133 = true := by
  decide +kernel
def t98132 : CertTree := (.branch false t136759 [(1,t136760),(4,t136761),(8,t136762)])
theorem t98132_ok : checkTreeNode 12 85 11 [1,0,3,6,0,10,4,8,0,5,2] [] [] t98132 = true := by
  dsimp only [t98132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136759_ok,t136760_ok,t136761_ok,t136762_ok]
  decide +kernel
def t98131 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t98131_ok : checkTreeNode 12 85 11 [1,0,3,6,10,0,4,8,0,5,2] [] [] t98131 = true := by
  decide +kernel
def t98130 : CertTree := (.dual 10002 [(1667,p 0x17292812938f2c52902946),(5000,p 0x1a294a)] [])
theorem t98130_ok : checkTreeNode 12 85 11 [1,10,3,6,0,0,4,8,0,5,2] [] [] t98130 = true := by
  decide +kernel
def t98129 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t98129_ok : checkTreeNode 12 85 11 [1,0,3,6,0,0,4,8,0,5,2] [10] [] t98129 = true := by
  decide +kernel
def t98128 : CertTree := (.branch false t136755 [(1,t136756),(4,t136757),(7,t136758)])
theorem t98128_ok : checkTreeNode 12 85 11 [1,0,3,6,0,8,4,0,10,5,2] [] [] t98128 = true := by
  dsimp only [t98128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136755_ok,t136756_ok,t136757_ok,t136758_ok]
  decide +kernel
def t98127 : CertTree := (.branch false t136751 [(1,t136752),(4,t136753),(8,t136754)])
theorem t98127_ok : checkTreeNode 12 85 11 [1,0,3,6,0,8,4,10,0,5,2] [] [] t98127 = true := by
  dsimp only [t98127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136751_ok,t136752_ok,t136753_ok,t136754_ok]
  decide +kernel
def t98126 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t98126_ok : checkTreeNode 12 85 11 [1,0,3,6,10,8,4,0,0,5,2] [] [] t98126 = true := by
  decide +kernel
def t98125 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t98125_ok : checkTreeNode 12 85 11 [1,10,3,6,0,8,4,0,0,5,2] [] [] t98125 = true := by
  decide +kernel
def t98124 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t98124_ok : checkTreeNode 12 85 11 [1,0,3,6,0,8,4,0,0,5,2] [10] [] t98124 = true := by
  decide +kernel
def t60327 : CertTree := (.conflictDup 6 8 8 11)
theorem t60327_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,4,9,6,5,2] [] [] t60327 = true := by
  decide +kernel
def t60326 : CertTree := (.branch false t98158 [(1,t98159),(3,t98160),(7,t98161)])
theorem t60326_ok : checkTreeNode 12 85 10 [1,0,3,0,9,8,4,0,6,5,2] [] [] t60326 = true := by
  dsimp only [t60326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98158_ok,t98159_ok,t98160_ok,t98161_ok]
  decide +kernel
def t60325 : CertTree := (.conflictDup 2 4 5 7)
theorem t60325_ok : checkTreeNode 12 85 10 [1,0,3,9,0,8,4,0,6,5,2] [] [] t60325 = true := by
  decide +kernel
def t60324 : CertTree := (.conflictDup 0 3 8 11)
theorem t60324_ok : checkTreeNode 12 85 10 [1,9,3,0,0,8,4,0,6,5,2] [] [] t60324 = true := by
  decide +kernel
def t60323 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t60323_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,4,0,6,5,2] [9] [] t60323 = true := by
  decide +kernel
def t60322 : CertTree := (.conflictDup 6 8 8 11)
theorem t60322_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,4,9,6,5,2] [] [] t60322 = true := by
  decide +kernel
def t60321 : CertTree := (.conflictDup 5 7 8 11)
theorem t60321_ok : checkTreeNode 12 85 10 [1,0,3,0,8,9,4,0,6,5,2] [] [] t60321 = true := by
  decide +kernel
def t60320 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t60320_ok : checkTreeNode 12 85 10 [1,0,3,9,8,0,4,0,6,5,2] [] [] t60320 = true := by
  decide +kernel
def t60319 : CertTree := (.conflictDup 0 3 8 11)
theorem t60319_ok : checkTreeNode 12 85 10 [1,9,3,0,8,0,4,0,6,5,2] [] [] t60319 = true := by
  decide +kernel
def t60318 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60318_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,4,0,6,5,2] [9] [] t60318 = true := by
  decide +kernel
def t60317 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t60317_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,4,6,9,5,2] [] [] t60317 = true := by
  decide +kernel
def t60316 : CertTree := (.advance 6 8 t98157)
theorem t60316_ok : checkTreeNode 12 85 10 [1,0,3,0,9,8,4,6,0,5,2] [] [] t60316 = true := by
  dsimp only [t60316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98157_ok]
  decide +kernel
def t60315 : CertTree := (.conflictDup 2 4 5 7)
theorem t60315_ok : checkTreeNode 12 85 10 [1,0,3,9,0,8,4,6,0,5,2] [] [] t60315 = true := by
  decide +kernel
def t60314 : CertTree := (.conflictDup 0 2 6 8)
theorem t60314_ok : checkTreeNode 12 85 10 [1,9,3,0,0,8,4,6,0,5,2] [] [] t60314 = true := by
  decide +kernel
def t60313 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60313_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,4,6,0,5,2] [9] [] t60313 = true := by
  decide +kernel
def t60312 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60312_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,4,6,9,5,2] [] [] t60312 = true := by
  decide +kernel
def t60311 : CertTree := (.advance 6 8 t98156)
theorem t60311_ok : checkTreeNode 12 85 10 [1,0,3,0,8,9,4,6,0,5,2] [] [] t60311 = true := by
  dsimp only [t60311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98156_ok]
  decide +kernel
def t60310 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60310_ok : checkTreeNode 12 85 10 [1,0,3,9,8,0,4,6,0,5,2] [] [] t60310 = true := by
  decide +kernel
def t60309 : CertTree := (.conflictDup 0 2 6 8)
theorem t60309_ok : checkTreeNode 12 85 10 [1,9,3,0,8,0,4,6,0,5,2] [] [] t60309 = true := by
  decide +kernel
def t60308 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60308_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,4,6,0,5,2] [9] [] t60308 = true := by
  decide +kernel
def t60307 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60307_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,4,6,9,5,2] [] [] t60307 = true := by
  decide +kernel
def t60306 : CertTree := (.advance 6 8 t98155)
theorem t60306_ok : checkTreeNode 12 85 10 [1,0,3,8,0,9,4,6,0,5,2] [] [] t60306 = true := by
  dsimp only [t60306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98155_ok]
  decide +kernel
def t60305 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60305_ok : checkTreeNode 12 85 10 [1,0,3,8,9,0,4,6,0,5,2] [] [] t60305 = true := by
  decide +kernel
def t60304 : CertTree := (.conflictDup 0 2 6 8)
theorem t60304_ok : checkTreeNode 12 85 10 [1,9,3,8,0,0,4,6,0,5,2] [] [] t60304 = true := by
  decide +kernel
def t60303 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60303_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,4,6,0,5,2] [9] [] t60303 = true := by
  decide +kernel
def t60302 : CertTree := (.conflictDup 6 8 8 10)
theorem t60302_ok : checkTreeNode 12 85 10 [1,0,3,0,0,6,4,9,8,5,2] [] [] t60302 = true := by
  decide +kernel
def t60301 : CertTree := (.conflictDup 4 6 8 11)
theorem t60301_ok : checkTreeNode 12 85 10 [1,0,3,0,9,6,4,0,8,5,2] [] [] t60301 = true := by
  decide +kernel
def t60300 : CertTree := (.advance 5 7 t98154)
theorem t60300_ok : checkTreeNode 12 85 10 [1,0,3,9,0,6,4,0,8,5,2] [] [] t60300 = true := by
  dsimp only [t60300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98154_ok]
  decide +kernel
def t60299 : CertTree := (.conflictDup 0 3 8 10)
theorem t60299_ok : checkTreeNode 12 85 10 [1,9,3,0,0,6,4,0,8,5,2] [] [] t60299 = true := by
  decide +kernel
def t60298 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t60298_ok : checkTreeNode 12 85 10 [1,0,3,0,0,6,4,0,8,5,2] [9] [] t60298 = true := by
  decide +kernel
def t60297 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t60297_ok : checkTreeNode 12 85 10 [1,0,3,0,0,6,4,8,9,5,2] [] [] t60297 = true := by
  decide +kernel
def t60296 : CertTree := (.dual 2501 [(139,p 0x5cb4a05a4e2d261292911c83162882),(347,p 0x14948910830e1882)] [])
theorem t60296_ok : checkTreeNode 12 85 10 [1,0,3,0,9,6,4,8,0,5,2] [] [] t60296 = true := by
  decide +kernel
def t60295 : CertTree := (.conflictDup 2 4 6 8)
theorem t60295_ok : checkTreeNode 12 85 10 [1,0,3,9,0,6,4,8,0,5,2] [] [] t60295 = true := by
  decide +kernel
def t60294 : CertTree := (.conflictDup 1 3 6 8)
theorem t60294_ok : checkTreeNode 12 85 10 [1,9,3,0,0,6,4,8,0,5,2] [] [] t60294 = true := by
  decide +kernel
def t60293 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60293_ok : checkTreeNode 12 85 10 [1,0,3,0,0,6,4,8,0,5,2] [9] [] t60293 = true := by
  decide +kernel
def t60292 : CertTree := (.conflictDup 4 6 8 10)
theorem t60292_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,4,0,9,5,2] [] [] t60292 = true := by
  decide +kernel
def t60291 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x16948910830e1882),(909,p 0x14948910830e1882)] [])
theorem t60291_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,4,9,0,5,2] [] [] t60291 = true := by
  decide +kernel
def t60290 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60290_ok : checkTreeNode 12 85 10 [1,0,3,9,8,6,4,0,0,5,2] [] [] t60290 = true := by
  decide +kernel
def t60289 : CertTree := (.conflictDup 0 2 5 7)
theorem t60289_ok : checkTreeNode 12 85 10 [1,9,3,0,8,6,4,0,0,5,2] [] [] t60289 = true := by
  decide +kernel
def t60288 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60288_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,4,0,0,5,2] [9] [] t60288 = true := by
  decide +kernel
def t60287 : CertTree := (.advance 5 7 t98153)
theorem t60287_ok : checkTreeNode 12 85 10 [1,0,3,8,0,6,4,0,9,5,2] [] [] t60287 = true := by
  dsimp only [t60287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98153_ok]
  decide +kernel
def t60286 : CertTree := (.advance 5 7 t98152)
theorem t60286_ok : checkTreeNode 12 85 10 [1,0,3,8,0,6,4,9,0,5,2] [] [] t60286 = true := by
  dsimp only [t60286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98152_ok]
  decide +kernel
def t60285 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60285_ok : checkTreeNode 12 85 10 [1,0,3,8,9,6,4,0,0,5,2] [] [] t60285 = true := by
  decide +kernel
def t60284 : CertTree := (.conflictDup 0 2 5 7)
theorem t60284_ok : checkTreeNode 12 85 10 [1,9,3,8,0,6,4,0,0,5,2] [] [] t60284 = true := by
  decide +kernel
def t60283 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t60283_ok : checkTreeNode 12 85 10 [1,0,3,8,0,6,4,0,0,5,2] [9] [] t60283 = true := by
  decide +kernel
def t60282 : CertTree := (.conflictDup 6 8 8 10)
theorem t60282_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,4,9,8,5,2] [] [] t60282 = true := by
  decide +kernel
def t60281 : CertTree := (.conflictDup 4 6 8 11)
theorem t60281_ok : checkTreeNode 12 85 10 [1,0,3,0,6,9,4,0,8,5,2] [] [] t60281 = true := by
  decide +kernel
def t60280 : CertTree := (.conflictDup 3 5 8 11)
theorem t60280_ok : checkTreeNode 12 85 10 [1,0,3,9,6,0,4,0,8,5,2] [] [] t60280 = true := by
  decide +kernel
def t60279 : CertTree := (.conflictDup 0 3 8 10)
theorem t60279_ok : checkTreeNode 12 85 10 [1,9,3,0,6,0,4,0,8,5,2] [] [] t60279 = true := by
  decide +kernel
def t60278 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60278_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,4,0,8,5,2] [9] [] t60278 = true := by
  decide +kernel
def t60277 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t60277_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,4,8,9,5,2] [] [] t60277 = true := by
  decide +kernel
def t60276 : CertTree := (.branch false t98148 [(1,t98149),(3,t98150),(8,t98151)])
theorem t60276_ok : checkTreeNode 12 85 10 [1,0,3,0,6,9,4,8,0,5,2] [] [] t60276 = true := by
  dsimp only [t60276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98148_ok,t98149_ok,t98150_ok,t98151_ok]
  decide +kernel
def t60275 : CertTree := (.conflictDup 2 4 6 8)
theorem t60275_ok : checkTreeNode 12 85 10 [1,0,3,9,6,0,4,8,0,5,2] [] [] t60275 = true := by
  decide +kernel
def t60274 : CertTree := (.conflictDup 1 3 6 8)
theorem t60274_ok : checkTreeNode 12 85 10 [1,9,3,0,6,0,4,8,0,5,2] [] [] t60274 = true := by
  decide +kernel
def t60273 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60273_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,4,8,0,5,2] [9] [] t60273 = true := by
  decide +kernel
def t60272 : CertTree := (.conflictDup 4 6 8 10)
theorem t60272_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,4,0,9,5,2] [] [] t60272 = true := by
  decide +kernel
def t60271 : CertTree := (.branch false t98144 [(1,t98145),(3,t98146),(8,t98147)])
theorem t60271_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,4,9,0,5,2] [] [] t60271 = true := by
  dsimp only [t60271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98144_ok,t98145_ok,t98146_ok,t98147_ok]
  decide +kernel
def t60270 : CertTree := (.conflictDup 2 4 5 7)
theorem t60270_ok : checkTreeNode 12 85 10 [1,0,3,9,6,8,4,0,0,5,2] [] [] t60270 = true := by
  decide +kernel
def t60269 : CertTree := (.conflictDup 1 3 5 7)
theorem t60269_ok : checkTreeNode 12 85 10 [1,9,3,0,6,8,4,0,0,5,2] [] [] t60269 = true := by
  decide +kernel
def t60268 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60268_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,4,0,0,5,2] [9] [] t60268 = true := by
  decide +kernel
def t60267 : CertTree := (.branch false t98139 [(3,t98140),(5,t98141),(7,t98142),(8,t98143)])
theorem t60267_ok : checkTreeNode 12 85 10 [1,8,3,0,6,0,4,0,0,5,2] [] [] t60267 = true := by
  dsimp only [t60267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98139_ok,t98140_ok,t98141_ok,t98142_ok,t98143_ok]
  decide +kernel
def t60266 : CertTree := (.branch false t98134 [(1,t98135),(4,t98136),(5,t98137),(7,t98138)])
theorem t60266_ok : checkTreeNode 12 85 10 [1,0,3,6,0,0,4,0,8,5,2] [] [] t60266 = true := by
  dsimp only [t60266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98134_ok,t98135_ok,t98136_ok,t98137_ok,t98138_ok]
  decide +kernel
def t60265 : CertTree := (.branch false t98129 [(1,t98130),(4,t98131),(5,t98132),(8,t98133)])
theorem t60265_ok : checkTreeNode 12 85 10 [1,0,3,6,0,0,4,8,0,5,2] [] [] t60265 = true := by
  dsimp only [t60265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98129_ok,t98130_ok,t98131_ok,t98132_ok,t98133_ok]
  decide +kernel
def t60264 : CertTree := (.branch false t98124 [(1,t98125),(4,t98126),(7,t98127),(8,t98128)])
theorem t60264_ok : checkTreeNode 12 85 10 [1,0,3,6,0,8,4,0,0,5,2] [] [] t60264 = true := by
  dsimp only [t60264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98124_ok,t98125_ok,t98126_ok,t98127_ok,t98128_ok]
  decide +kernel
def t31968 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t31968_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,4,8,6,5,2] [] [] t31968 = true := by
  decide +kernel
def t31967 : CertTree := (.branch false t60323 [(1,t60324),(3,t60325),(4,t60326),(7,t60327)])
theorem t31967_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,4,0,6,5,2] [] [] t31967 = true := by
  dsimp only [t31967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60323_ok,t60324_ok,t60325_ok,t60326_ok,t60327_ok]
  decide +kernel
def t31966 : CertTree := (.branch false t60318 [(1,t60319),(3,t60320),(5,t60321),(7,t60322)])
theorem t31966_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,4,0,6,5,2] [] [] t31966 = true := by
  dsimp only [t31966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60318_ok,t60319_ok,t60320_ok,t60321_ok,t60322_ok]
  decide +kernel
def t31965 : CertTree := (.conflictDup 2 4 8 10)
theorem t31965_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,4,0,6,5,2] [] [] t31965 = true := by
  decide +kernel
def t31964 : CertTree := (.conflictDup 1 3 8 10)
theorem t31964_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,4,0,6,5,2] [] [] t31964 = true := by
  decide +kernel
def t31963 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t31963_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,4,0,6,5,2] [8] [] t31963 = true := by
  decide +kernel
def t31962 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t31962_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,4,6,8,5,2] [] [] t31962 = true := by
  decide +kernel
def t31961 : CertTree := (.branch false t60313 [(1,t60314),(3,t60315),(4,t60316),(8,t60317)])
theorem t31961_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,4,6,0,5,2] [] [] t31961 = true := by
  dsimp only [t31961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60313_ok,t60314_ok,t60315_ok,t60316_ok,t60317_ok]
  decide +kernel
def t31960 : CertTree := (.branch false t60308 [(1,t60309),(3,t60310),(5,t60311),(8,t60312)])
theorem t31960_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,4,6,0,5,2] [] [] t31960 = true := by
  dsimp only [t31960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60308_ok,t60309_ok,t60310_ok,t60311_ok,t60312_ok]
  decide +kernel
def t31959 : CertTree := (.branch false t60303 [(1,t60304),(4,t60305),(5,t60306),(8,t60307)])
theorem t31959_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,4,6,0,5,2] [] [] t31959 = true := by
  dsimp only [t31959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60303_ok,t60304_ok,t60305_ok,t60306_ok,t60307_ok]
  decide +kernel
def t31958 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a258a41842082102),(3,p 0x6962108)] [])
theorem t31958_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,4,6,0,5,2] [] [] t31958 = true := by
  decide +kernel
def t31957 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t31957_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,4,6,0,5,2] [8] [] t31957 = true := by
  decide +kernel
def t31956 : CertTree := (.branch false t60298 [(1,t60299),(3,t60300),(4,t60301),(7,t60302)])
theorem t31956_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,4,0,8,5,2] [] [] t31956 = true := by
  dsimp only [t31956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60298_ok,t60299_ok,t60300_ok,t60301_ok,t60302_ok]
  decide +kernel
def t31955 : CertTree := (.branch false t60293 [(1,t60294),(3,t60295),(4,t60296),(8,t60297)])
theorem t31955_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,4,8,0,5,2] [] [] t31955 = true := by
  dsimp only [t31955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60293_ok,t60294_ok,t60295_ok,t60296_ok,t60297_ok]
  decide +kernel
def t31954 : CertTree := (.branch false t60288 [(1,t60289),(3,t60290),(7,t60291),(8,t60292)])
theorem t31954_ok : checkTreeNode 12 85 9 [1,0,3,0,8,6,4,0,0,5,2] [] [] t31954 = true := by
  dsimp only [t31954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60288_ok,t60289_ok,t60290_ok,t60291_ok,t60292_ok]
  decide +kernel
def t31953 : CertTree := (.branch false t60283 [(1,t60284),(4,t60285),(7,t60286),(8,t60287)])
theorem t31953_ok : checkTreeNode 12 85 9 [1,0,3,8,0,6,4,0,0,5,2] [] [] t31953 = true := by
  dsimp only [t31953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60283_ok,t60284_ok,t60285_ok,t60286_ok,t60287_ok]
  decide +kernel
def t31952 : CertTree := (.dual 10000 [(3333,p 0x1744841c6922106),(3334,p 0x2108162108)] [])
theorem t31952_ok : checkTreeNode 12 85 9 [1,8,3,0,0,6,4,0,0,5,2] [] [] t31952 = true := by
  decide +kernel
def t31951 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t31951_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,4,0,0,5,2] [8] [] t31951 = true := by
  decide +kernel
def t31950 : CertTree := (.branch false t60278 [(1,t60279),(3,t60280),(5,t60281),(7,t60282)])
theorem t31950_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,4,0,8,5,2] [] [] t31950 = true := by
  dsimp only [t31950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60278_ok,t60279_ok,t60280_ok,t60281_ok,t60282_ok]
  decide +kernel
def t31949 : CertTree := (.branch false t60273 [(1,t60274),(3,t60275),(5,t60276),(8,t60277)])
theorem t31949_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,4,8,0,5,2] [] [] t31949 = true := by
  dsimp only [t31949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60273_ok,t60274_ok,t60275_ok,t60276_ok,t60277_ok]
  decide +kernel
def t31948 : CertTree := (.branch false t60268 [(1,t60269),(3,t60270),(7,t60271),(8,t60272)])
theorem t31948_ok : checkTreeNode 12 85 9 [1,0,3,0,6,8,4,0,0,5,2] [] [] t31948 = true := by
  dsimp only [t31948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60268_ok,t60269_ok,t60270_ok,t60271_ok,t60272_ok]
  decide +kernel
def t31947 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t31947_ok : checkTreeNode 12 85 9 [1,0,3,8,6,0,4,0,0,5,2] [] [] t31947 = true := by
  decide +kernel
def t31946 : CertTree := (.advance 0 2 t60267)
theorem t31946_ok : checkTreeNode 12 85 9 [1,8,3,0,6,0,4,0,0,5,2] [] [] t31946 = true := by
  dsimp only [t31946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60267_ok]
  decide +kernel
def t31945 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t31945_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,4,0,0,5,2] [8] [] t31945 = true := by
  decide +kernel
def t31944 : CertTree := (.advance 2 4 t60266)
theorem t31944_ok : checkTreeNode 12 85 9 [1,0,3,6,0,0,4,0,8,5,2] [] [] t31944 = true := by
  dsimp only [t31944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60266_ok]
  decide +kernel
def t31943 : CertTree := (.advance 2 4 t60265)
theorem t31943_ok : checkTreeNode 12 85 9 [1,0,3,6,0,0,4,8,0,5,2] [] [] t31943 = true := by
  dsimp only [t31943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60265_ok]
  decide +kernel
def t31942 : CertTree := (.advance 2 4 t60264)
theorem t31942_ok : checkTreeNode 12 85 9 [1,0,3,6,0,8,4,0,0,5,2] [] [] t31942 = true := by
  dsimp only [t31942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60264_ok]
  decide +kernel
def t31941 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t31941_ok : checkTreeNode 12 85 9 [1,0,3,6,8,0,4,0,0,5,2] [] [] t31941 = true := by
  decide +kernel
def t31940 : CertTree := (.conflictDup 0 2 2 4)
theorem t31940_ok : checkTreeNode 12 85 9 [1,8,3,6,0,0,4,0,0,5,2] [] [] t31940 = true := by
  decide +kernel
def t31939 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t31939_ok : checkTreeNode 12 85 9 [1,0,3,6,0,0,4,0,0,5,2] [8] [] t31939 = true := by
  decide +kernel
def t15975 : CertTree := (.branch false t31963 [(1,t31964),(3,t31965),(4,t31966),(5,t31967),(7,t31968)])
theorem t15975_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,4,0,6,5,2] [] [] t15975 = true := by
  dsimp only [t15975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31963_ok,t31964_ok,t31965_ok,t31966_ok,t31967_ok,t31968_ok]
  decide +kernel
def t15974 : CertTree := (.branch false t31957 [(1,t31958),(3,t31959),(4,t31960),(5,t31961),(8,t31962)])
theorem t15974_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,4,6,0,5,2] [] [] t15974 = true := by
  dsimp only [t15974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31957_ok,t31958_ok,t31959_ok,t31960_ok,t31961_ok,t31962_ok]
  decide +kernel
def t15973 : CertTree := (.branch false t31951 [(1,t31952),(3,t31953),(4,t31954),(7,t31955),(8,t31956)])
theorem t15973_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,4,0,0,5,2] [] [] t15973 = true := by
  dsimp only [t15973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31951_ok,t31952_ok,t31953_ok,t31954_ok,t31955_ok,t31956_ok]
  decide +kernel
def t15972 : CertTree := (.branch false t31945 [(1,t31946),(3,t31947),(5,t31948),(7,t31949),(8,t31950)])
theorem t15972_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,4,0,0,5,2] [] [] t15972 = true := by
  dsimp only [t15972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31945_ok,t31946_ok,t31947_ok,t31948_ok,t31949_ok,t31950_ok]
  decide +kernel
def t15971 : CertTree := (.branch false t31939 [(1,t31940),(4,t31941),(5,t31942),(7,t31943),(8,t31944)])
theorem t15971_ok : checkTreeNode 12 85 8 [1,0,3,6,0,0,4,0,0,5,2] [] [] t15971 = true := by
  dsimp only [t15971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31939_ok,t31940_ok,t31941_ok,t31942_ok,t31943_ok,t31944_ok]
  decide +kernel
def t7375 : CertTree := (.advance 9 11 t15975)
theorem t7375_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,0,6,5,2] [] [] t7375 = true := by
  dsimp only [t7375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15975_ok]
  decide +kernel
def t7374 : CertTree := (.advance 9 11 t15974)
theorem t7374_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,6,0,5,2] [] [] t7374 = true := by
  dsimp only [t7374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15974_ok]
  decide +kernel
def t7373 : CertTree := (.advance 9 11 t15973)
theorem t7373_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,4,0,0,5,2] [] [] t7373 = true := by
  dsimp only [t7373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15973_ok]
  decide +kernel
def t7372 : CertTree := (.advance 9 11 t15972)
theorem t7372_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,4,0,0,5,2] [] [] t7372 = true := by
  dsimp only [t7372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15972_ok]
  decide +kernel
def t7371 : CertTree := (.advance 9 11 t15971)
theorem t7371_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,4,0,0,5,2] [] [] t7371 = true := by
  dsimp only [t7371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15971_ok]
  decide +kernel
def t7370 : CertTree := (.conflictDup 0 2 9 11)
theorem t7370_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,4,0,0,5,2] [] [] t7370 = true := by
  decide +kernel
def t7369 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t7369_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,0,0,5,2] [6] [] t7369 = true := by
  decide +kernel
def t2874 : CertTree := (.dual 9999 [(274,p 0x5d72d282e9a241481ca3162882),(274,p 0x5d72d282689e314818a3122082),(411,p 0x5d72d282689a314814a3122082),(616,p 0x5d725282289a294814a3122082),(274,p 0x2d4a1e318c)] [])
theorem t2874_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,0,4,0,0,2] [] [] t2874 = true := by
  decide +kernel
def t2873 : CertTree := (.dual 2 [(1,p 0x174c94a089a6922106)] [])
theorem t2873_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,0,4,0,0,2] [] [] t2873 = true := by
  decide +kernel
def t2872 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f1883162882),(1,p 0xbae5a504d13cd1483122082),(2,p 0xbae5a504513cd1083122082),(3,p 0xb9694913cd14840e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t2872_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,4,0,0,2] [5] [] t2872 = true := by
  decide +kernel
def t2871 : CertTree := (.branch false t7369 [(1,t7370),(3,t7371),(4,t7372),(5,t7373),(7,t7374),(8,t7375)])
theorem t2871_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,4,0,0,5,2] [] [] t2871 = true := by
  dsimp only [t2871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7369_ok,t7370_ok,t7371_ok,t7372_ok,t7373_ok,t7374_ok,t7375_ok]
  decide +kernel
end Pure12L85
