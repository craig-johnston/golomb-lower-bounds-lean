import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209563 : CertTree := (.conflictDup 2 5 7 11)
theorem t209563_ok : checkTreeNode 12 85 16 [1,8,5,12,11,0,3,7,15,4,2] [] [] t209563 = true := by
  decide +kernel
def t209562 : CertTree := (.conflictDup 1 4 5 8)
theorem t209562_ok : checkTreeNode 12 85 16 [1,8,5,12,11,15,3,7,0,4,2] [] [] t209562 = true := by
  decide +kernel
def t209561 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209561_ok : checkTreeNode 12 85 16 [1,8,5,12,11,0,3,7,0,4,2] [15] [] t209561 = true := by
  decide +kernel
def t205806 : CertTree := (.conflictDup 3 6 7 11)
theorem t205806_ok : checkTreeNode 12 85 15 [1,0,5,10,8,9,3,14,7,4,2] [] [] t205806 = true := by
  decide +kernel
def t205805 : CertTree := (.conflictDup 0 3 4 7)
theorem t205805_ok : checkTreeNode 12 85 15 [1,14,5,10,8,9,3,0,7,4,2] [] [] t205805 = true := by
  decide +kernel
def t205804 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t205804_ok : checkTreeNode 12 85 15 [1,0,5,10,8,9,3,0,7,4,2] [14] [] t205804 = true := by
  decide +kernel
def t205803 : CertTree := (.branch false t209561 [(5,t209562),(8,t209563)])
theorem t205803_ok : checkTreeNode 12 85 15 [1,8,5,12,11,0,3,7,0,4,2] [] [] t205803 = true := by
  dsimp only [t205803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209561_ok,t209562_ok,t209563_ok]
  decide +kernel
def t195900 : CertTree := (.branch false t205804 [(1,t205805),(7,t205806)])
theorem t195900_ok : checkTreeNode 12 85 14 [1,0,5,10,8,9,3,0,7,4,2] [] [] t195900 = true := by
  dsimp only [t195900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205804_ok,t205805_ok,t205806_ok]
  decide +kernel
def t195899 : CertTree := (.advance 0 3 t205803)
theorem t195899_ok : checkTreeNode 12 85 14 [1,8,5,12,11,0,3,7,0,4,2] [] [] t195899 = true := by
  dsimp only [t195899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205803_ok]
  decide +kernel
def t195898 : CertTree := (.conflictDup 3 5 8 11)
theorem t195898_ok : checkTreeNode 12 85 14 [1,9,5,12,7,0,3,8,13,4,2] [] [] t195898 = true := by
  decide +kernel
def t195897 : CertTree := (.conflictDup 2 5 5 8)
theorem t195897_ok : checkTreeNode 12 85 14 [1,9,5,12,7,13,3,8,0,4,2] [] [] t195897 = true := by
  decide +kernel
def t195896 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195896_ok : checkTreeNode 12 85 14 [1,9,5,12,7,0,3,8,0,4,2] [13] [] t195896 = true := by
  decide +kernel
def t175494 : CertTree := (.advance 8 11 t195900)
theorem t175494_ok : checkTreeNode 12 85 13 [1,0,5,10,8,9,3,0,7,4,2] [] [] t175494 = true := by
  dsimp only [t175494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195900_ok]
  decide +kernel
def t175493 : CertTree := (.conflictDup 5 8 8 11)
theorem t175493_ok : checkTreeNode 12 85 13 [1,0,5,0,9,8,3,7,12,4,2] [] [] t175493 = true := by
  decide +kernel
def t175492 : CertTree := (.conflictDup 2 4 4 6)
theorem t175492_ok : checkTreeNode 12 85 13 [1,0,5,12,9,8,3,7,0,4,2] [] [] t175492 = true := by
  decide +kernel
def t175491 : CertTree := (.conflictDup 0 3 5 8)
theorem t175491_ok : checkTreeNode 12 85 13 [1,12,5,0,9,8,3,7,0,4,2] [] [] t175491 = true := by
  decide +kernel
def t175490 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t175490_ok : checkTreeNode 12 85 13 [1,0,5,0,9,8,3,7,0,4,2] [12] [] t175490 = true := by
  decide +kernel
def t175489 : CertTree := (.conflictDup 5 8 8 11)
theorem t175489_ok : checkTreeNode 12 85 13 [1,0,5,9,0,8,3,7,12,4,2] [] [] t175489 = true := by
  decide +kernel
def t175488 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t175488_ok : checkTreeNode 12 85 13 [1,0,5,9,12,8,3,7,0,4,2] [] [] t175488 = true := by
  decide +kernel
def t175487 : CertTree := (.conflictDup 0 3 5 8)
theorem t175487_ok : checkTreeNode 12 85 13 [1,12,5,9,0,8,3,7,0,4,2] [] [] t175487 = true := by
  decide +kernel
def t175486 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t175486_ok : checkTreeNode 12 85 13 [1,0,5,9,0,8,3,7,0,4,2] [12] [] t175486 = true := by
  decide +kernel
def t175485 : CertTree := (.dual 10000 [(1333,p 0x44731458a41842082102),(667,p 0x111cc5162106)] [])
theorem t175485_ok : checkTreeNode 12 85 13 [1,8,5,0,11,0,3,7,12,4,2] [] [] t175485 = true := by
  decide +kernel
def t175484 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t175484_ok : checkTreeNode 12 85 13 [1,8,5,0,11,12,3,7,0,4,2] [] [] t175484 = true := by
  decide +kernel
def t175483 : CertTree := (.advance 1 3 t195899)
theorem t175483_ok : checkTreeNode 12 85 13 [1,8,5,12,11,0,3,7,0,4,2] [] [] t175483 = true := by
  dsimp only [t175483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195899_ok]
  decide +kernel
def t175482 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175482_ok : checkTreeNode 12 85 13 [1,8,5,0,11,0,3,7,0,4,2] [12] [] t175482 = true := by
  decide +kernel
def t175481 : CertTree := (.conflictDup 5 8 8 11)
theorem t175481_ok : checkTreeNode 12 85 13 [1,0,5,0,9,7,3,8,12,4,2] [] [] t175481 = true := by
  decide +kernel
def t175480 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t175480_ok : checkTreeNode 12 85 13 [1,0,5,12,9,7,3,8,0,4,2] [] [] t175480 = true := by
  decide +kernel
def t175479 : CertTree := (.conflictDup 0 3 5 8)
theorem t175479_ok : checkTreeNode 12 85 13 [1,12,5,0,9,7,3,8,0,4,2] [] [] t175479 = true := by
  decide +kernel
def t175478 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t175478_ok : checkTreeNode 12 85 13 [1,0,5,0,9,7,3,8,0,4,2] [12] [] t175478 = true := by
  decide +kernel
def t175477 : CertTree := (.conflictDup 5 8 8 11)
theorem t175477_ok : checkTreeNode 12 85 13 [1,0,5,9,0,7,3,8,12,4,2] [] [] t175477 = true := by
  decide +kernel
def t175476 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t175476_ok : checkTreeNode 12 85 13 [1,0,5,9,12,7,3,8,0,4,2] [] [] t175476 = true := by
  decide +kernel
def t175475 : CertTree := (.conflictDup 0 3 5 8)
theorem t175475_ok : checkTreeNode 12 85 13 [1,12,5,9,0,7,3,8,0,4,2] [] [] t175475 = true := by
  decide +kernel
def t175474 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t175474_ok : checkTreeNode 12 85 13 [1,0,5,9,0,7,3,8,0,4,2] [12] [] t175474 = true := by
  decide +kernel
def t175473 : CertTree := (.dual 10000 [(1333,p 0x44731458a41842082102),(667,p 0x111cc5162106)] [])
theorem t175473_ok : checkTreeNode 12 85 13 [1,9,5,0,7,0,3,8,12,4,2] [] [] t175473 = true := by
  decide +kernel
def t175472 : CertTree := (.conflictDup 0 3 5 7)
theorem t175472_ok : checkTreeNode 12 85 13 [1,9,5,0,7,12,3,8,0,4,2] [] [] t175472 = true := by
  decide +kernel
def t175471 : CertTree := (.branch false t195896 [(5,t195897),(8,t195898)])
theorem t175471_ok : checkTreeNode 12 85 13 [1,9,5,12,7,0,3,8,0,4,2] [] [] t175471 = true := by
  dsimp only [t175471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195896_ok,t195897_ok,t195898_ok]
  decide +kernel
def t175470 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175470_ok : checkTreeNode 12 85 13 [1,9,5,0,7,0,3,8,0,4,2] [12] [] t175470 = true := by
  decide +kernel
def t141780 : CertTree := (.advance 5 7 t175494)
theorem t141780_ok : checkTreeNode 12 85 12 [1,0,5,10,8,9,3,0,7,4,2] [] [] t141780 = true := by
  dsimp only [t141780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175494_ok]
  decide +kernel
def t141779 : CertTree := (.branch false t175490 [(1,t175491),(3,t175492),(8,t175493)])
theorem t141779_ok : checkTreeNode 12 85 12 [1,0,5,0,9,8,3,7,0,4,2] [] [] t141779 = true := by
  dsimp only [t141779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175490_ok,t175491_ok,t175492_ok,t175493_ok]
  decide +kernel
def t141778 : CertTree := (.branch false t175486 [(1,t175487),(4,t175488),(8,t175489)])
theorem t141778_ok : checkTreeNode 12 85 12 [1,0,5,9,0,8,3,7,0,4,2] [] [] t141778 = true := by
  dsimp only [t141778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175486_ok,t175487_ok,t175488_ok,t175489_ok]
  decide +kernel
def t141777 : CertTree := (.conflictDup 4 6 8 11)
theorem t141777_ok : checkTreeNode 12 85 12 [1,0,5,0,8,9,3,7,11,4,2] [] [] t141777 = true := by
  decide +kernel
def t141776 : CertTree := (.conflictDup 3 5 5 8)
theorem t141776_ok : checkTreeNode 12 85 12 [1,0,5,11,8,9,3,7,0,4,2] [] [] t141776 = true := by
  decide +kernel
def t141775 : CertTree := (.conflictDup 0 2 5 7)
theorem t141775_ok : checkTreeNode 12 85 12 [1,11,5,0,8,9,3,7,0,4,2] [] [] t141775 = true := by
  decide +kernel
def t141774 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t141774_ok : checkTreeNode 12 85 12 [1,0,5,0,8,9,3,7,0,4,2] [11] [] t141774 = true := by
  decide +kernel
def t141773 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141773_ok : checkTreeNode 12 85 12 [1,0,5,8,0,9,3,7,11,4,2] [] [] t141773 = true := by
  decide +kernel
def t141772 : CertTree := (.conflictDup 3 5 5 8)
theorem t141772_ok : checkTreeNode 12 85 12 [1,0,5,8,11,9,3,7,0,4,2] [] [] t141772 = true := by
  decide +kernel
def t141771 : CertTree := (.conflictDup 0 2 5 7)
theorem t141771_ok : checkTreeNode 12 85 12 [1,11,5,8,0,9,3,7,0,4,2] [] [] t141771 = true := by
  decide +kernel
def t141770 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141770_ok : checkTreeNode 12 85 12 [1,0,5,8,0,9,3,7,0,4,2] [11] [] t141770 = true := by
  decide +kernel
def t141769 : CertTree := (.dual 10003 [(357,p 0x9a268a41842082102),(1072,p 0x89e68a41842082102),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t141769_ok : checkTreeNode 12 85 12 [1,8,5,0,0,0,3,7,11,4,2] [] [] t141769 = true := by
  decide +kernel
def t141768 : CertTree := (.conflictDup 0 3 5 7)
theorem t141768_ok : checkTreeNode 12 85 12 [1,8,5,0,0,11,3,7,0,4,2] [] [] t141768 = true := by
  decide +kernel
def t141767 : CertTree := (.branch false t175482 [(3,t175483),(5,t175484),(8,t175485)])
theorem t141767_ok : checkTreeNode 12 85 12 [1,8,5,0,11,0,3,7,0,4,2] [] [] t141767 = true := by
  dsimp only [t141767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175482_ok,t175483_ok,t175484_ok,t175485_ok]
  decide +kernel
def t141766 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t141766_ok : checkTreeNode 12 85 12 [1,8,5,11,0,0,3,7,0,4,2] [] [] t141766 = true := by
  decide +kernel
def t141765 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t141765_ok : checkTreeNode 12 85 12 [1,8,5,0,0,0,3,7,0,4,2] [11] [] t141765 = true := by
  decide +kernel
def t141764 : CertTree := (.conflictDup 6 8 8 11)
theorem t141764_ok : checkTreeNode 12 85 12 [1,0,5,0,9,7,3,11,8,4,2] [] [] t141764 = true := by
  decide +kernel
def t141763 : CertTree := (.conflictDup 2 4 4 6)
theorem t141763_ok : checkTreeNode 12 85 12 [1,0,5,11,9,7,3,0,8,4,2] [] [] t141763 = true := by
  decide +kernel
def t141762 : CertTree := (.conflictDup 0 2 8 10)
theorem t141762_ok : checkTreeNode 12 85 12 [1,11,5,0,9,7,3,0,8,4,2] [] [] t141762 = true := by
  decide +kernel
def t141761 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t141761_ok : checkTreeNode 12 85 12 [1,0,5,0,9,7,3,0,8,4,2] [11] [] t141761 = true := by
  decide +kernel
def t141760 : CertTree := (.branch false t175478 [(1,t175479),(3,t175480),(8,t175481)])
theorem t141760_ok : checkTreeNode 12 85 12 [1,0,5,0,9,7,3,8,0,4,2] [] [] t141760 = true := by
  dsimp only [t141760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175478_ok,t175479_ok,t175480_ok,t175481_ok]
  decide +kernel
def t141759 : CertTree := (.branch false t175474 [(1,t175475),(4,t175476),(8,t175477)])
theorem t141759_ok : checkTreeNode 12 85 12 [1,0,5,9,0,7,3,8,0,4,2] [] [] t141759 = true := by
  dsimp only [t141759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175474_ok,t175475_ok,t175476_ok,t175477_ok]
  decide +kernel
def t141758 : CertTree := (.conflictDup 4 6 8 10)
theorem t141758_ok : checkTreeNode 12 85 12 [1,0,5,0,8,7,3,9,11,4,2] [] [] t141758 = true := by
  decide +kernel
def t141757 : CertTree := (.conflictDup 3 5 5 8)
theorem t141757_ok : checkTreeNode 12 85 12 [1,0,5,11,8,7,3,9,0,4,2] [] [] t141757 = true := by
  decide +kernel
def t141756 : CertTree := (.conflictDup 0 2 6 8)
theorem t141756_ok : checkTreeNode 12 85 12 [1,11,5,0,8,7,3,9,0,4,2] [] [] t141756 = true := by
  decide +kernel
def t141755 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t141755_ok : checkTreeNode 12 85 12 [1,0,5,0,8,7,3,9,0,4,2] [11] [] t141755 = true := by
  decide +kernel
def t141754 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141754_ok : checkTreeNode 12 85 12 [1,0,5,8,0,7,3,9,11,4,2] [] [] t141754 = true := by
  decide +kernel
def t141753 : CertTree := (.conflictDup 3 5 5 8)
theorem t141753_ok : checkTreeNode 12 85 12 [1,0,5,8,11,7,3,9,0,4,2] [] [] t141753 = true := by
  decide +kernel
def t141752 : CertTree := (.conflictDup 0 2 6 8)
theorem t141752_ok : checkTreeNode 12 85 12 [1,11,5,8,0,7,3,9,0,4,2] [] [] t141752 = true := by
  decide +kernel
def t141751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141751_ok : checkTreeNode 12 85 12 [1,0,5,8,0,7,3,9,0,4,2] [11] [] t141751 = true := by
  decide +kernel
def t141750 : CertTree := (.branch false t175470 [(3,t175471),(5,t175472),(8,t175473)])
theorem t141750_ok : checkTreeNode 12 85 12 [1,9,5,0,7,0,3,8,0,4,2] [] [] t141750 = true := by
  dsimp only [t141750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175470_ok,t175471_ok,t175472_ok,t175473_ok]
  decide +kernel
def t141749 : CertTree := (.conflictDup 3 5 8 11)
theorem t141749_ok : checkTreeNode 12 85 12 [1,8,5,10,7,0,3,0,11,4,2] [] [] t141749 = true := by
  decide +kernel
def t141748 : CertTree := (.conflictDup 0 3 6 8)
theorem t141748_ok : checkTreeNode 12 85 12 [1,8,5,10,7,0,3,11,0,4,2] [] [] t141748 = true := by
  decide +kernel
def t141747 : CertTree := (.conflictDup 0 3 5 7)
theorem t141747_ok : checkTreeNode 12 85 12 [1,8,5,10,7,11,3,0,0,4,2] [] [] t141747 = true := by
  decide +kernel
def t141746 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141746_ok : checkTreeNode 12 85 12 [1,8,5,10,7,0,3,0,0,4,2] [11] [] t141746 = true := by
  decide +kernel
def t141745 : CertTree := (.conflictDup 2 4 8 10)
theorem t141745_ok : checkTreeNode 12 85 12 [1,7,5,10,9,0,3,0,11,4,2] [] [] t141745 = true := by
  decide +kernel
def t141744 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t141744_ok : checkTreeNode 12 85 12 [1,7,5,10,9,0,3,11,0,4,2] [] [] t141744 = true := by
  decide +kernel
def t141743 : CertTree := (.conflictDup 0 4 4 7)
theorem t141743_ok : checkTreeNode 12 85 12 [1,7,5,10,9,11,3,0,0,4,2] [] [] t141743 = true := by
  decide +kernel
def t141742 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141742_ok : checkTreeNode 12 85 12 [1,7,5,10,9,0,3,0,0,4,2] [11] [] t141742 = true := by
  decide +kernel
def t102901 : CertTree := (.conflictDup 6 8 8 11)
theorem t102901_ok : checkTreeNode 12 85 11 [1,0,5,0,8,9,3,10,7,4,2] [] [] t102901 = true := by
  decide +kernel
def t102900 : CertTree := (.advance 8 10 t141780)
theorem t102900_ok : checkTreeNode 12 85 11 [1,0,5,10,8,9,3,0,7,4,2] [] [] t102900 = true := by
  dsimp only [t102900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141780_ok]
  decide +kernel
def t102899 : CertTree := (.conflictDup 0 2 8 10)
theorem t102899_ok : checkTreeNode 12 85 11 [1,10,5,0,8,9,3,0,7,4,2] [] [] t102899 = true := by
  decide +kernel
def t102898 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t102898_ok : checkTreeNode 12 85 11 [1,0,5,0,8,9,3,0,7,4,2] [10] [] t102898 = true := by
  decide +kernel
def t102897 : CertTree := (.conflictDup 6 8 8 11)
theorem t102897_ok : checkTreeNode 12 85 11 [1,0,5,9,8,0,3,10,7,4,2] [] [] t102897 = true := by
  decide +kernel
def t102896 : CertTree := (.conflictDup 5 7 8 11)
theorem t102896_ok : checkTreeNode 12 85 11 [1,0,5,9,8,10,3,0,7,4,2] [] [] t102896 = true := by
  decide +kernel
def t102895 : CertTree := (.conflictDup 0 2 8 10)
theorem t102895_ok : checkTreeNode 12 85 11 [1,10,5,9,8,0,3,0,7,4,2] [] [] t102895 = true := by
  decide +kernel
def t102894 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t102894_ok : checkTreeNode 12 85 11 [1,0,5,9,8,0,3,0,7,4,2] [10] [] t102894 = true := by
  decide +kernel
def t102893 : CertTree := (.advance 5 7 t141779)
theorem t102893_ok : checkTreeNode 12 85 11 [1,0,5,0,9,8,3,7,0,4,2] [] [] t102893 = true := by
  dsimp only [t102893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141779_ok]
  decide +kernel
def t102892 : CertTree := (.advance 5 7 t141778)
theorem t102892_ok : checkTreeNode 12 85 11 [1,0,5,9,0,8,3,7,0,4,2] [] [] t102892 = true := by
  dsimp only [t102892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141778_ok]
  decide +kernel
def t102891 : CertTree := (.branch false t141774 [(1,t141775),(3,t141776),(8,t141777)])
theorem t102891_ok : checkTreeNode 12 85 11 [1,0,5,0,8,9,3,7,0,4,2] [] [] t102891 = true := by
  dsimp only [t102891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141774_ok,t141775_ok,t141776_ok,t141777_ok]
  decide +kernel
def t102890 : CertTree := (.branch false t141770 [(1,t141771),(4,t141772),(8,t141773)])
theorem t102890_ok : checkTreeNode 12 85 11 [1,0,5,8,0,9,3,7,0,4,2] [] [] t102890 = true := by
  dsimp only [t102890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141770_ok,t141771_ok,t141772_ok,t141773_ok]
  decide +kernel
def t102889 : CertTree := (.branch false t141765 [(3,t141766),(4,t141767),(5,t141768),(8,t141769)])
theorem t102889_ok : checkTreeNode 12 85 11 [1,8,5,0,0,0,3,7,0,4,2] [] [] t102889 = true := by
  dsimp only [t102889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141765_ok,t141766_ok,t141767_ok,t141768_ok,t141769_ok]
  decide +kernel
def t102888 : CertTree := (.branch false t141761 [(1,t141762),(3,t141763),(7,t141764)])
theorem t102888_ok : checkTreeNode 12 85 11 [1,0,5,0,9,7,3,0,8,4,2] [] [] t102888 = true := by
  dsimp only [t102888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141761_ok,t141762_ok,t141763_ok,t141764_ok]
  decide +kernel
def t102887 : CertTree := (.advance 6 8 t141760)
theorem t102887_ok : checkTreeNode 12 85 11 [1,0,5,0,9,7,3,8,0,4,2] [] [] t102887 = true := by
  dsimp only [t102887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141760_ok]
  decide +kernel
def t102886 : CertTree := (.advance 6 8 t141759)
theorem t102886_ok : checkTreeNode 12 85 11 [1,0,5,9,0,7,3,8,0,4,2] [] [] t102886 = true := by
  dsimp only [t102886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141759_ok]
  decide +kernel
def t102885 : CertTree := (.branch false t141755 [(1,t141756),(3,t141757),(8,t141758)])
theorem t102885_ok : checkTreeNode 12 85 11 [1,0,5,0,8,7,3,9,0,4,2] [] [] t102885 = true := by
  dsimp only [t102885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141755_ok,t141756_ok,t141757_ok,t141758_ok]
  decide +kernel
def t102884 : CertTree := (.branch false t141751 [(1,t141752),(4,t141753),(8,t141754)])
theorem t102884_ok : checkTreeNode 12 85 11 [1,0,5,8,0,7,3,9,0,4,2] [] [] t102884 = true := by
  dsimp only [t102884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141751_ok,t141752_ok,t141753_ok,t141754_ok]
  decide +kernel
def t102883 : CertTree := (.conflictDup 4 6 8 11)
theorem t102883_ok : checkTreeNode 12 85 11 [1,0,5,0,7,9,3,8,10,4,2] [] [] t102883 = true := by
  decide +kernel
def t102882 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t102882_ok : checkTreeNode 12 85 11 [1,0,5,10,7,9,3,8,0,4,2] [] [] t102882 = true := by
  decide +kernel
def t102881 : CertTree := (.conflictDup 0 2 6 8)
theorem t102881_ok : checkTreeNode 12 85 11 [1,10,5,0,7,9,3,8,0,4,2] [] [] t102881 = true := by
  decide +kernel
def t102880 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t102880_ok : checkTreeNode 12 85 11 [1,0,5,0,7,9,3,8,0,4,2] [10] [] t102880 = true := by
  decide +kernel
def t102879 : CertTree := (.advance 6 8 t141750)
theorem t102879_ok : checkTreeNode 12 85 11 [1,9,5,0,7,0,3,8,0,4,2] [] [] t102879 = true := by
  dsimp only [t102879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141750_ok]
  decide +kernel
def t102878 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t102878_ok : checkTreeNode 12 85 11 [1,0,5,0,7,8,3,9,10,4,2] [] [] t102878 = true := by
  decide +kernel
def t102877 : CertTree := (.conflictDup 2 4 4 6)
theorem t102877_ok : checkTreeNode 12 85 11 [1,0,5,10,7,8,3,9,0,4,2] [] [] t102877 = true := by
  decide +kernel
def t102876 : CertTree := (.conflictDup 0 2 5 7)
theorem t102876_ok : checkTreeNode 12 85 11 [1,10,5,0,7,8,3,9,0,4,2] [] [] t102876 = true := by
  decide +kernel
def t102875 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t102875_ok : checkTreeNode 12 85 11 [1,0,5,0,7,8,3,9,0,4,2] [10] [] t102875 = true := by
  decide +kernel
def t102874 : CertTree := (.conflictDup 0 3 8 10)
theorem t102874_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,3,0,10,4,2] [] [] t102874 = true := by
  decide +kernel
def t102873 : CertTree := (.conflictDup 1 3 6 8)
theorem t102873_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,3,10,0,4,2] [] [] t102873 = true := by
  decide +kernel
def t102872 : CertTree := (.conflictDup 1 3 5 7)
theorem t102872_ok : checkTreeNode 12 85 11 [1,8,5,0,7,10,3,0,0,4,2] [] [] t102872 = true := by
  decide +kernel
def t102871 : CertTree := (.branch false t141746 [(5,t141747),(7,t141748),(8,t141749)])
theorem t102871_ok : checkTreeNode 12 85 11 [1,8,5,10,7,0,3,0,0,4,2] [] [] t102871 = true := by
  dsimp only [t102871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141746_ok,t141747_ok,t141748_ok,t141749_ok]
  decide +kernel
def t102870 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102870_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,3,0,0,4,2] [10] [] t102870 = true := by
  decide +kernel
def t102869 : CertTree := (.conflictDup 6 8 8 10)
theorem t102869_ok : checkTreeNode 12 85 11 [1,0,5,7,0,8,3,10,9,4,2] [] [] t102869 = true := by
  decide +kernel
def t102868 : CertTree := (.dual 10002 [(714,p 0x2e5a0e2506162882),(179,p 0x2e4a0e2106122082),(536,p 0x132107122082)] [])
theorem t102868_ok : checkTreeNode 12 85 11 [1,0,5,7,10,8,3,0,9,4,2] [] [] t102868 = true := by
  decide +kernel
def t102867 : CertTree := (.conflictDup 1 3 8 11)
theorem t102867_ok : checkTreeNode 12 85 11 [1,10,5,7,0,8,3,0,9,4,2] [] [] t102867 = true := by
  decide +kernel
def t102866 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t102866_ok : checkTreeNode 12 85 11 [1,0,5,7,0,8,3,0,9,4,2] [10] [] t102866 = true := by
  decide +kernel
def t102865 : CertTree := (.dual 2 [(1,p 0x22420e1cc6122106)] [])
theorem t102865_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,3,0,10,4,2] [] [] t102865 = true := by
  decide +kernel
def t102864 : CertTree := (.conflictDup 0 3 6 8)
theorem t102864_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,3,10,0,4,2] [] [] t102864 = true := by
  decide +kernel
def t102863 : CertTree := (.conflictDup 0 3 5 7)
theorem t102863_ok : checkTreeNode 12 85 11 [1,7,5,0,9,10,3,0,0,4,2] [] [] t102863 = true := by
  decide +kernel
def t102862 : CertTree := (.branch false t141742 [(5,t141743),(7,t141744),(8,t141745)])
theorem t102862_ok : checkTreeNode 12 85 11 [1,7,5,10,9,0,3,0,0,4,2] [] [] t102862 = true := by
  dsimp only [t102862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141742_ok,t141743_ok,t141744_ok,t141745_ok]
  decide +kernel
def t102861 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102861_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,3,0,0,4,2] [10] [] t102861 = true := by
  decide +kernel
def t64995 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64995_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,3,9,7,4,2] [] [] t64995 = true := by
  decide +kernel
def t64994 : CertTree := (.branch false t102898 [(1,t102899),(3,t102900),(7,t102901)])
theorem t64994_ok : checkTreeNode 12 85 10 [1,0,5,0,8,9,3,0,7,4,2] [] [] t64994 = true := by
  dsimp only [t64994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102898_ok,t102899_ok,t102900_ok,t102901_ok]
  decide +kernel
def t64993 : CertTree := (.branch false t102894 [(1,t102895),(5,t102896),(7,t102897)])
theorem t64993_ok : checkTreeNode 12 85 10 [1,0,5,9,8,0,3,0,7,4,2] [] [] t64993 = true := by
  dsimp only [t64993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102894_ok,t102895_ok,t102896_ok,t102897_ok]
  decide +kernel
def t64992 : CertTree := (.dual 2 [(1,p 0x22420e1cc6122106)] [])
theorem t64992_ok : checkTreeNode 12 85 10 [1,9,5,0,8,0,3,0,7,4,2] [] [] t64992 = true := by
  decide +kernel
def t64991 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64991_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,3,0,7,4,2] [9] [] t64991 = true := by
  decide +kernel
def t64990 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64990_ok : checkTreeNode 12 85 10 [1,0,5,0,0,8,3,7,9,4,2] [] [] t64990 = true := by
  decide +kernel
def t64989 : CertTree := (.advance 6 8 t102893)
theorem t64989_ok : checkTreeNode 12 85 10 [1,0,5,0,9,8,3,7,0,4,2] [] [] t64989 = true := by
  dsimp only [t64989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102893_ok]
  decide +kernel
def t64988 : CertTree := (.advance 6 8 t102892)
theorem t64988_ok : checkTreeNode 12 85 10 [1,0,5,9,0,8,3,7,0,4,2] [] [] t64988 = true := by
  dsimp only [t64988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102892_ok]
  decide +kernel
def t64987 : CertTree := (.conflictDup 0 2 6 8)
theorem t64987_ok : checkTreeNode 12 85 10 [1,9,5,0,0,8,3,7,0,4,2] [] [] t64987 = true := by
  decide +kernel
def t64986 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64986_ok : checkTreeNode 12 85 10 [1,0,5,0,0,8,3,7,0,4,2] [9] [] t64986 = true := by
  decide +kernel
def t64985 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64985_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,3,7,9,4,2] [] [] t64985 = true := by
  decide +kernel
def t64984 : CertTree := (.advance 6 8 t102891)
theorem t64984_ok : checkTreeNode 12 85 10 [1,0,5,0,8,9,3,7,0,4,2] [] [] t64984 = true := by
  dsimp only [t64984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102891_ok]
  decide +kernel
def t64983 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t64983_ok : checkTreeNode 12 85 10 [1,0,5,9,8,0,3,7,0,4,2] [] [] t64983 = true := by
  decide +kernel
def t64982 : CertTree := (.conflictDup 0 2 6 8)
theorem t64982_ok : checkTreeNode 12 85 10 [1,9,5,0,8,0,3,7,0,4,2] [] [] t64982 = true := by
  decide +kernel
def t64981 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64981_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,3,7,0,4,2] [9] [] t64981 = true := by
  decide +kernel
def t64980 : CertTree := (.conflictDup 2 4 8 10)
theorem t64980_ok : checkTreeNode 12 85 10 [1,0,5,8,0,0,3,7,9,4,2] [] [] t64980 = true := by
  decide +kernel
def t64979 : CertTree := (.advance 6 8 t102890)
theorem t64979_ok : checkTreeNode 12 85 10 [1,0,5,8,0,9,3,7,0,4,2] [] [] t64979 = true := by
  dsimp only [t64979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102890_ok]
  decide +kernel
def t64978 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t64978_ok : checkTreeNode 12 85 10 [1,0,5,8,9,0,3,7,0,4,2] [] [] t64978 = true := by
  decide +kernel
def t64977 : CertTree := (.conflictDup 0 2 6 8)
theorem t64977_ok : checkTreeNode 12 85 10 [1,9,5,8,0,0,3,7,0,4,2] [] [] t64977 = true := by
  decide +kernel
def t64976 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64976_ok : checkTreeNode 12 85 10 [1,0,5,8,0,0,3,7,0,4,2] [9] [] t64976 = true := by
  decide +kernel
def t64975 : CertTree := (.advance 6 8 t102889)
theorem t64975_ok : checkTreeNode 12 85 10 [1,8,5,0,0,0,3,7,0,4,2] [] [] t64975 = true := by
  dsimp only [t64975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102889_ok]
  decide +kernel
def t64974 : CertTree := (.conflictDup 6 8 8 10)
theorem t64974_ok : checkTreeNode 12 85 10 [1,0,5,0,0,7,3,9,8,4,2] [] [] t64974 = true := by
  decide +kernel
def t64973 : CertTree := (.advance 5 7 t102888)
theorem t64973_ok : checkTreeNode 12 85 10 [1,0,5,0,9,7,3,0,8,4,2] [] [] t64973 = true := by
  dsimp only [t64973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102888_ok]
  decide +kernel
def t64972 : CertTree := (.conflictDup 2 4 8 11)
theorem t64972_ok : checkTreeNode 12 85 10 [1,0,5,9,0,7,3,0,8,4,2] [] [] t64972 = true := by
  decide +kernel
def t64971 : CertTree := (.conflictDup 1 3 8 11)
theorem t64971_ok : checkTreeNode 12 85 10 [1,9,5,0,0,7,3,0,8,4,2] [] [] t64971 = true := by
  decide +kernel
def t64970 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t64970_ok : checkTreeNode 12 85 10 [1,0,5,0,0,7,3,0,8,4,2] [9] [] t64970 = true := by
  decide +kernel
def t64969 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64969_ok : checkTreeNode 12 85 10 [1,0,5,0,0,7,3,8,9,4,2] [] [] t64969 = true := by
  decide +kernel
def t64968 : CertTree := (.advance 5 7 t102887)
theorem t64968_ok : checkTreeNode 12 85 10 [1,0,5,0,9,7,3,8,0,4,2] [] [] t64968 = true := by
  dsimp only [t64968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102887_ok]
  decide +kernel
def t64967 : CertTree := (.advance 5 7 t102886)
theorem t64967_ok : checkTreeNode 12 85 10 [1,0,5,9,0,7,3,8,0,4,2] [] [] t64967 = true := by
  dsimp only [t64967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102886_ok]
  decide +kernel
def t64966 : CertTree := (.conflictDup 0 2 5 7)
theorem t64966_ok : checkTreeNode 12 85 10 [1,9,5,0,0,7,3,8,0,4,2] [] [] t64966 = true := by
  decide +kernel
def t64965 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64965_ok : checkTreeNode 12 85 10 [1,0,5,0,0,7,3,8,0,4,2] [9] [] t64965 = true := by
  decide +kernel
def t64964 : CertTree := (.conflictDup 4 6 8 11)
theorem t64964_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,3,0,9,4,2] [] [] t64964 = true := by
  decide +kernel
def t64963 : CertTree := (.advance 5 7 t102885)
theorem t64963_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,3,9,0,4,2] [] [] t64963 = true := by
  dsimp only [t64963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102885_ok]
  decide +kernel
def t64962 : CertTree := (.dual 10000 [(106,p 0x5d72d0716830b414420821031e3882),(639,p 0x175cb41c420c2105162882),(851,p 0x5d121070e1882),(106,p 0x25290a1082)] [])
theorem t64962_ok : checkTreeNode 12 85 10 [1,0,5,9,8,7,3,0,0,4,2] [] [] t64962 = true := by
  decide +kernel
def t64961 : CertTree := (.conflictDup 0 2 5 7)
theorem t64961_ok : checkTreeNode 12 85 10 [1,9,5,0,8,7,3,0,0,4,2] [] [] t64961 = true := by
  decide +kernel
def t64960 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t64960_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,3,0,0,4,2] [9] [] t64960 = true := by
  decide +kernel
def t64959 : CertTree := (.conflictDup 2 4 8 10)
theorem t64959_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,3,0,9,4,2] [] [] t64959 = true := by
  decide +kernel
def t64958 : CertTree := (.advance 5 7 t102884)
theorem t64958_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,3,9,0,4,2] [] [] t64958 = true := by
  dsimp only [t64958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102884_ok]
  decide +kernel
def t64957 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64957_ok : checkTreeNode 12 85 10 [1,0,5,8,9,7,3,0,0,4,2] [] [] t64957 = true := by
  decide +kernel
def t64956 : CertTree := (.conflictDup 0 2 5 7)
theorem t64956_ok : checkTreeNode 12 85 10 [1,9,5,8,0,7,3,0,0,4,2] [] [] t64956 = true := by
  decide +kernel
def t64955 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t64955_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,3,0,0,4,2] [9] [] t64955 = true := by
  decide +kernel
def t64954 : CertTree := (.conflictDup 6 8 8 10)
theorem t64954_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,9,8,4,2] [] [] t64954 = true := by
  decide +kernel
def t64953 : CertTree := (.conflictDup 5 7 8 10)
theorem t64953_ok : checkTreeNode 12 85 10 [1,0,5,0,7,9,3,0,8,4,2] [] [] t64953 = true := by
  decide +kernel
def t64952 : CertTree := (.conflictDup 2 4 8 11)
theorem t64952_ok : checkTreeNode 12 85 10 [1,0,5,9,7,0,3,0,8,4,2] [] [] t64952 = true := by
  decide +kernel
def t64951 : CertTree := (.conflictDup 1 3 8 11)
theorem t64951_ok : checkTreeNode 12 85 10 [1,9,5,0,7,0,3,0,8,4,2] [] [] t64951 = true := by
  decide +kernel
def t64950 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64950_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,0,8,4,2] [9] [] t64950 = true := by
  decide +kernel
def t64949 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64949_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,8,9,4,2] [] [] t64949 = true := by
  decide +kernel
def t64948 : CertTree := (.branch false t102880 [(1,t102881),(3,t102882),(8,t102883)])
theorem t64948_ok : checkTreeNode 12 85 10 [1,0,5,0,7,9,3,8,0,4,2] [] [] t64948 = true := by
  dsimp only [t64948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102880_ok,t102881_ok,t102882_ok,t102883_ok]
  decide +kernel
def t64947 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t64947_ok : checkTreeNode 12 85 10 [1,0,5,9,7,0,3,8,0,4,2] [] [] t64947 = true := by
  decide +kernel
def t64946 : CertTree := (.advance 0 2 t102879)
theorem t64946_ok : checkTreeNode 12 85 10 [1,9,5,0,7,0,3,8,0,4,2] [] [] t64946 = true := by
  dsimp only [t64946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102879_ok]
  decide +kernel
def t64945 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64945_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,8,0,4,2] [9] [] t64945 = true := by
  decide +kernel
def t64944 : CertTree := (.conflictDup 4 6 8 11)
theorem t64944_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,3,0,9,4,2] [] [] t64944 = true := by
  decide +kernel
def t64943 : CertTree := (.branch false t102875 [(1,t102876),(3,t102877),(8,t102878)])
theorem t64943_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,3,9,0,4,2] [] [] t64943 = true := by
  dsimp only [t64943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102875_ok,t102876_ok,t102877_ok,t102878_ok]
  decide +kernel
def t64942 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64942_ok : checkTreeNode 12 85 10 [1,0,5,9,7,8,3,0,0,4,2] [] [] t64942 = true := by
  decide +kernel
def t64941 : CertTree := (.conflictDup 0 3 4 6)
theorem t64941_ok : checkTreeNode 12 85 10 [1,9,5,0,7,8,3,0,0,4,2] [] [] t64941 = true := by
  decide +kernel
def t64940 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t64940_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,3,0,0,4,2] [9] [] t64940 = true := by
  decide +kernel
def t64939 : CertTree := (.conflictDup 3 5 8 11)
theorem t64939_ok : checkTreeNode 12 85 10 [1,0,5,8,7,0,3,0,9,4,2] [] [] t64939 = true := by
  decide +kernel
def t64938 : CertTree := (.dual 10000 [(893,p 0x5cb4a05a4e44831439881cc3162882),(178,p 0x2e5a502d2722398a18c4162882),(358,p 0x25290e1882)] [])
theorem t64938_ok : checkTreeNode 12 85 10 [1,0,5,8,7,0,3,9,0,4,2] [] [] t64938 = true := by
  decide +kernel
def t64937 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64937_ok : checkTreeNode 12 85 10 [1,0,5,8,7,9,3,0,0,4,2] [] [] t64937 = true := by
  decide +kernel
def t64936 : CertTree := (.conflictDup 0 3 3 5)
theorem t64936_ok : checkTreeNode 12 85 10 [1,9,5,8,7,0,3,0,0,4,2] [] [] t64936 = true := by
  decide +kernel
def t64935 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t64935_ok : checkTreeNode 12 85 10 [1,0,5,8,7,0,3,0,0,4,2] [9] [] t64935 = true := by
  decide +kernel
def t64934 : CertTree := (.branch false t102870 [(3,t102871),(5,t102872),(7,t102873),(8,t102874)])
theorem t64934_ok : checkTreeNode 12 85 10 [1,8,5,0,7,0,3,0,0,4,2] [] [] t64934 = true := by
  dsimp only [t64934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102870_ok,t102871_ok,t102872_ok,t102873_ok,t102874_ok]
  decide +kernel
def t64933 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64933_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,3,8,9,4,2] [] [] t64933 = true := by
  decide +kernel
def t64932 : CertTree := (.conflictDup 2 4 5 7)
theorem t64932_ok : checkTreeNode 12 85 10 [1,0,5,7,0,9,3,8,0,4,2] [] [] t64932 = true := by
  decide +kernel
def t64931 : CertTree := (.dual 10000 [(893,p 0x5cb4a05a4e44831439881cc3162882),(178,p 0x2e5a502d2722398a18c4162882),(358,p 0x25290e1882)] [])
theorem t64931_ok : checkTreeNode 12 85 10 [1,0,5,7,9,0,3,8,0,4,2] [] [] t64931 = true := by
  decide +kernel
def t64930 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t64930_ok : checkTreeNode 12 85 10 [1,9,5,7,0,0,3,8,0,4,2] [] [] t64930 = true := by
  decide +kernel
def t64929 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64929_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,3,8,0,4,2] [9] [] t64929 = true := by
  decide +kernel
def t64928 : CertTree := (.branch false t102866 [(1,t102867),(4,t102868),(7,t102869)])
theorem t64928_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,3,0,9,4,2] [] [] t64928 = true := by
  dsimp only [t64928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102866_ok,t102867_ok,t102868_ok,t102869_ok]
  decide +kernel
def t64927 : CertTree := (.conflictDup 2 4 6 8)
theorem t64927_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,3,9,0,4,2] [] [] t64927 = true := by
  decide +kernel
def t64926 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64926_ok : checkTreeNode 12 85 10 [1,0,5,7,9,8,3,0,0,4,2] [] [] t64926 = true := by
  decide +kernel
def t64925 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t64925_ok : checkTreeNode 12 85 10 [1,9,5,7,0,8,3,0,0,4,2] [] [] t64925 = true := by
  decide +kernel
def t64924 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t64924_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,3,0,0,4,2] [9] [] t64924 = true := by
  decide +kernel
def t64923 : CertTree := (.conflictDup 0 3 8 10)
theorem t64923_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,3,0,9,4,2] [] [] t64923 = true := by
  decide +kernel
def t64922 : CertTree := (.conflictDup 1 3 6 8)
theorem t64922_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,3,9,0,4,2] [] [] t64922 = true := by
  decide +kernel
def t64921 : CertTree := (.conflictDup 1 3 5 7)
theorem t64921_ok : checkTreeNode 12 85 10 [1,7,5,0,0,9,3,0,0,4,2] [] [] t64921 = true := by
  decide +kernel
def t64920 : CertTree := (.branch false t102861 [(3,t102862),(5,t102863),(7,t102864),(8,t102865)])
theorem t64920_ok : checkTreeNode 12 85 10 [1,7,5,0,9,0,3,0,0,4,2] [] [] t64920 = true := by
  dsimp only [t64920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102861_ok,t102862_ok,t102863_ok,t102864_ok,t102865_ok]
  decide +kernel
def t64919 : CertTree := (.dual 4 [(1,p 0x1744841c7962948),(1,p 0x1344841c7962948)] [])
theorem t64919_ok : checkTreeNode 12 85 10 [1,7,5,9,0,0,3,0,0,4,2] [] [] t64919 = true := by
  decide +kernel
def t64918 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t64918_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,3,0,0,4,2] [9] [] t64918 = true := by
  decide +kernel
def t34803 : CertTree := (.conflictDup 6 8 8 10)
theorem t34803_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,8,7,4,2] [] [] t34803 = true := by
  decide +kernel
def t34802 : CertTree := (.conflictDup 5 7 8 10)
theorem t34802_ok : checkTreeNode 12 85 9 [1,0,5,0,0,8,3,0,7,4,2] [] [] t34802 = true := by
  decide +kernel
def t34801 : CertTree := (.branch false t64991 [(1,t64992),(3,t64993),(5,t64994),(7,t64995)])
theorem t34801_ok : checkTreeNode 12 85 9 [1,0,5,0,8,0,3,0,7,4,2] [] [] t34801 = true := by
  dsimp only [t34801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64991_ok,t64992_ok,t64993_ok,t64994_ok,t64995_ok]
  decide +kernel
def t34800 : CertTree := (.conflictDup 2 4 8 11)
theorem t34800_ok : checkTreeNode 12 85 9 [1,0,5,8,0,0,3,0,7,4,2] [] [] t34800 = true := by
  decide +kernel
def t34799 : CertTree := (.conflictDup 1 3 8 11)
theorem t34799_ok : checkTreeNode 12 85 9 [1,8,5,0,0,0,3,0,7,4,2] [] [] t34799 = true := by
  decide +kernel
def t34798 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t34798_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,0,7,4,2] [8] [] t34798 = true := by
  decide +kernel
def t34797 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34797_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,7,8,4,2] [] [] t34797 = true := by
  decide +kernel
def t34796 : CertTree := (.branch false t64986 [(1,t64987),(3,t64988),(4,t64989),(8,t64990)])
theorem t34796_ok : checkTreeNode 12 85 9 [1,0,5,0,0,8,3,7,0,4,2] [] [] t34796 = true := by
  dsimp only [t34796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64986_ok,t64987_ok,t64988_ok,t64989_ok,t64990_ok]
  decide +kernel
def t34795 : CertTree := (.branch false t64981 [(1,t64982),(3,t64983),(5,t64984),(8,t64985)])
theorem t34795_ok : checkTreeNode 12 85 9 [1,0,5,0,8,0,3,7,0,4,2] [] [] t34795 = true := by
  dsimp only [t34795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64981_ok,t64982_ok,t64983_ok,t64984_ok,t64985_ok]
  decide +kernel
def t34794 : CertTree := (.branch false t64976 [(1,t64977),(4,t64978),(5,t64979),(8,t64980)])
theorem t34794_ok : checkTreeNode 12 85 9 [1,0,5,8,0,0,3,7,0,4,2] [] [] t34794 = true := by
  dsimp only [t34794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64976_ok,t64977_ok,t64978_ok,t64979_ok,t64980_ok]
  decide +kernel
def t34793 : CertTree := (.advance 0 2 t64975)
theorem t34793_ok : checkTreeNode 12 85 9 [1,8,5,0,0,0,3,7,0,4,2] [] [] t34793 = true := by
  dsimp only [t34793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64975_ok]
  decide +kernel
def t34792 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34792_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,7,0,4,2] [8] [] t34792 = true := by
  decide +kernel
def t34791 : CertTree := (.branch false t64970 [(1,t64971),(3,t64972),(4,t64973),(7,t64974)])
theorem t34791_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,3,0,8,4,2] [] [] t34791 = true := by
  dsimp only [t34791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64970_ok,t64971_ok,t64972_ok,t64973_ok,t64974_ok]
  decide +kernel
def t34790 : CertTree := (.branch false t64965 [(1,t64966),(3,t64967),(4,t64968),(8,t64969)])
theorem t34790_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,3,8,0,4,2] [] [] t34790 = true := by
  dsimp only [t34790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64965_ok,t64966_ok,t64967_ok,t64968_ok,t64969_ok]
  decide +kernel
def t34789 : CertTree := (.branch false t64960 [(1,t64961),(3,t64962),(7,t64963),(8,t64964)])
theorem t34789_ok : checkTreeNode 12 85 9 [1,0,5,0,8,7,3,0,0,4,2] [] [] t34789 = true := by
  dsimp only [t34789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64960_ok,t64961_ok,t64962_ok,t64963_ok,t64964_ok]
  decide +kernel
def t34788 : CertTree := (.branch false t64955 [(1,t64956),(4,t64957),(7,t64958),(8,t64959)])
theorem t34788_ok : checkTreeNode 12 85 9 [1,0,5,8,0,7,3,0,0,4,2] [] [] t34788 = true := by
  dsimp only [t34788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64955_ok,t64956_ok,t64957_ok,t64958_ok,t64959_ok]
  decide +kernel
def t34787 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t34787_ok : checkTreeNode 12 85 9 [1,8,5,0,0,7,3,0,0,4,2] [] [] t34787 = true := by
  decide +kernel
def t34786 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t34786_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,3,0,0,4,2] [8] [] t34786 = true := by
  decide +kernel
def t34785 : CertTree := (.branch false t64950 [(1,t64951),(3,t64952),(5,t64953),(7,t64954)])
theorem t34785_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,3,0,8,4,2] [] [] t34785 = true := by
  dsimp only [t34785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64950_ok,t64951_ok,t64952_ok,t64953_ok,t64954_ok]
  decide +kernel
def t34784 : CertTree := (.branch false t64945 [(1,t64946),(3,t64947),(5,t64948),(8,t64949)])
theorem t34784_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,3,8,0,4,2] [] [] t34784 = true := by
  dsimp only [t34784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64945_ok,t64946_ok,t64947_ok,t64948_ok,t64949_ok]
  decide +kernel
def t34783 : CertTree := (.branch false t64940 [(1,t64941),(3,t64942),(7,t64943),(8,t64944)])
theorem t34783_ok : checkTreeNode 12 85 9 [1,0,5,0,7,8,3,0,0,4,2] [] [] t34783 = true := by
  dsimp only [t34783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64940_ok,t64941_ok,t64942_ok,t64943_ok,t64944_ok]
  decide +kernel
def t34782 : CertTree := (.branch false t64935 [(1,t64936),(5,t64937),(7,t64938),(8,t64939)])
theorem t34782_ok : checkTreeNode 12 85 9 [1,0,5,8,7,0,3,0,0,4,2] [] [] t34782 = true := by
  dsimp only [t34782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64935_ok,t64936_ok,t64937_ok,t64938_ok,t64939_ok]
  decide +kernel
def t34781 : CertTree := (.advance 0 2 t64934)
theorem t34781_ok : checkTreeNode 12 85 9 [1,8,5,0,7,0,3,0,0,4,2] [] [] t34781 = true := by
  dsimp only [t34781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64934_ok]
  decide +kernel
def t34780 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34780_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,3,0,0,4,2] [8] [] t34780 = true := by
  decide +kernel
def t34779 : CertTree := (.conflictDup 2 4 8 10)
theorem t34779_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,3,0,8,4,2] [] [] t34779 = true := by
  decide +kernel
def t34778 : CertTree := (.branch false t64929 [(1,t64930),(4,t64931),(5,t64932),(8,t64933)])
theorem t34778_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,3,8,0,4,2] [] [] t34778 = true := by
  dsimp only [t34778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64929_ok,t64930_ok,t64931_ok,t64932_ok,t64933_ok]
  decide +kernel
def t34777 : CertTree := (.branch false t64924 [(1,t64925),(4,t64926),(7,t64927),(8,t64928)])
theorem t34777_ok : checkTreeNode 12 85 9 [1,0,5,7,0,8,3,0,0,4,2] [] [] t34777 = true := by
  dsimp only [t34777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64924_ok,t64925_ok,t64926_ok,t64927_ok,t64928_ok]
  decide +kernel
def t34776 : CertTree := (.dual 9999 [(333,p 0xbae5a0e44831439881cc3162882),(334,p 0xbae5a0e44731439881cc3162882),(333,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t34776_ok : checkTreeNode 12 85 9 [1,0,5,7,8,0,3,0,0,4,2] [] [] t34776 = true := by
  decide +kernel
def t34775 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t34775_ok : checkTreeNode 12 85 9 [1,8,5,7,0,0,3,0,0,4,2] [] [] t34775 = true := by
  decide +kernel
def t34774 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34774_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,3,0,0,4,2] [8] [] t34774 = true := by
  decide +kernel
def t34773 : CertTree := (.branch false t64918 [(3,t64919),(4,t64920),(5,t64921),(7,t64922),(8,t64923)])
theorem t34773_ok : checkTreeNode 12 85 9 [1,7,5,0,0,0,3,0,0,4,2] [] [] t34773 = true := by
  dsimp only [t34773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64918_ok,t64919_ok,t64920_ok,t64921_ok,t64922_ok,t64923_ok]
  decide +kernel
def t17620 : CertTree := (.branch false t34798 [(1,t34799),(3,t34800),(4,t34801),(5,t34802),(7,t34803)])
theorem t17620_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,0,7,4,2] [] [] t17620 = true := by
  dsimp only [t17620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34798_ok,t34799_ok,t34800_ok,t34801_ok,t34802_ok,t34803_ok]
  decide +kernel
def t17619 : CertTree := (.branch false t34792 [(1,t34793),(3,t34794),(4,t34795),(5,t34796),(8,t34797)])
theorem t17619_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,7,0,4,2] [] [] t17619 = true := by
  dsimp only [t17619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34792_ok,t34793_ok,t34794_ok,t34795_ok,t34796_ok,t34797_ok]
  decide +kernel
def t17618 : CertTree := (.branch false t34786 [(1,t34787),(3,t34788),(4,t34789),(7,t34790),(8,t34791)])
theorem t17618_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,3,0,0,4,2] [] [] t17618 = true := by
  dsimp only [t17618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34786_ok,t34787_ok,t34788_ok,t34789_ok,t34790_ok,t34791_ok]
  decide +kernel
def t17617 : CertTree := (.branch false t34780 [(1,t34781),(3,t34782),(5,t34783),(7,t34784),(8,t34785)])
theorem t17617_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,3,0,0,4,2] [] [] t17617 = true := by
  dsimp only [t17617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34780_ok,t34781_ok,t34782_ok,t34783_ok,t34784_ok,t34785_ok]
  decide +kernel
def t17616 : CertTree := (.branch false t34774 [(1,t34775),(4,t34776),(5,t34777),(7,t34778),(8,t34779)])
theorem t17616_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,3,0,0,4,2] [] [] t17616 = true := by
  dsimp only [t17616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34774_ok,t34775_ok,t34776_ok,t34777_ok,t34778_ok,t34779_ok]
  decide +kernel
def t17615 : CertTree := (.advance 0 2 t34773)
theorem t17615_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,3,0,0,4,2] [] [] t17615 = true := by
  dsimp only [t17615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34773_ok]
  decide +kernel
def t17614 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t17614_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,0,0,4,2] [7] [] t17614 = true := by
  decide +kernel
def t8231 : CertTree := (.branch false t17614 [(1,t17615),(3,t17616),(4,t17617),(5,t17618),(7,t17619),(8,t17620)])
theorem t8231_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,0,0,4,2] [] [] t8231 = true := by
  dsimp only [t8231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17614_ok,t17615_ok,t17616_ok,t17617_ok,t17618_ok,t17619_ok,t17620_ok]
  decide +kernel
def t3118 : CertTree := (.advance 9 11 t8231)
theorem t3118_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,3,0,0,4,2] [] [] t3118 = true := by
  dsimp only [t3118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8231_ok]
  decide +kernel
end Pure12L85
