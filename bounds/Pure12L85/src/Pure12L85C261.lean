import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210517 : CertTree := (.conflictDup 0 4 7 11)
theorem t210517_ok : checkTreeNode 12 85 17 [1,8,3,16,10,4,13,6,15,5,2] [] [] t210517 = true := by
  decide +kernel
def t210516 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210516_ok : checkTreeNode 12 85 17 [1,8,3,0,10,4,13,6,15,5,2] [16] [] t210516 = true := by
  decide +kernel
def t210515 : CertTree := (.conflictDup 5 8 8 10)
theorem t210515_ok : checkTreeNode 12 85 17 [1,11,3,0,6,4,9,8,16,5,2] [] [] t210515 = true := by
  decide +kernel
def t210514 : CertTree := (.conflictDup 2 4 4 7)
theorem t210514_ok : checkTreeNode 12 85 17 [1,11,3,16,6,4,9,8,0,5,2] [] [] t210514 = true := by
  decide +kernel
def t210513 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210513_ok : checkTreeNode 12 85 17 [1,11,3,0,6,4,9,8,0,5,2] [16] [] t210513 = true := by
  decide +kernel
def t209123 : CertTree := (.conflictDup 5 7 7 9)
theorem t209123_ok : checkTreeNode 12 85 16 [1,8,3,0,10,4,15,6,13,5,2] [] [] t209123 = true := by
  decide +kernel
def t209122 : CertTree := (.conflictDup 2 4 8 10)
theorem t209122_ok : checkTreeNode 12 85 16 [1,8,3,15,10,4,0,6,13,5,2] [] [] t209122 = true := by
  decide +kernel
def t209121 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209121_ok : checkTreeNode 12 85 16 [1,8,3,0,10,4,0,6,13,5,2] [15] [] t209121 = true := by
  decide +kernel
def t209120 : CertTree := (.branch false t210516 [(3,t210517)])
theorem t209120_ok : checkTreeNode 12 85 16 [1,8,3,0,10,4,13,6,15,5,2] [] [] t209120 = true := by
  dsimp only [t209120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210516_ok,t210517_ok]
  decide +kernel
def t209119 : CertTree := (.conflictDup 0 4 4 7)
theorem t209119_ok : checkTreeNode 12 85 16 [1,8,3,15,10,4,13,6,0,5,2] [] [] t209119 = true := by
  decide +kernel
def t209118 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209118_ok : checkTreeNode 12 85 16 [1,8,3,0,10,4,13,6,0,5,2] [15] [] t209118 = true := by
  decide +kernel
def t209117 : CertTree := (.conflictDup 2 5 7 10)
theorem t209117_ok : checkTreeNode 12 85 16 [1,8,3,13,10,4,0,6,15,5,2] [] [] t209117 = true := by
  decide +kernel
def t209116 : CertTree := (.conflictDup 0 4 5 8)
theorem t209116_ok : checkTreeNode 12 85 16 [1,8,3,13,10,4,15,6,0,5,2] [] [] t209116 = true := by
  decide +kernel
def t209115 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t209115_ok : checkTreeNode 12 85 16 [1,8,3,13,10,4,0,6,0,5,2] [15] [] t209115 = true := by
  decide +kernel
def t209114 : CertTree := (.branch false t210513 [(3,t210514),(8,t210515)])
theorem t209114_ok : checkTreeNode 12 85 16 [1,11,3,0,6,4,9,8,0,5,2] [] [] t209114 = true := by
  dsimp only [t209114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210513_ok,t210514_ok,t210515_ok]
  decide +kernel
def t204739 : CertTree := (.branch false t209121 [(3,t209122),(6,t209123)])
theorem t204739_ok : checkTreeNode 12 85 15 [1,8,3,0,10,4,0,6,13,5,2] [] [] t204739 = true := by
  dsimp only [t204739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209121_ok,t209122_ok,t209123_ok]
  decide +kernel
def t204738 : CertTree := (.branch false t209118 [(3,t209119),(8,t209120)])
theorem t204738_ok : checkTreeNode 12 85 15 [1,8,3,0,10,4,13,6,0,5,2] [] [] t204738 = true := by
  dsimp only [t204738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209118_ok,t209119_ok,t209120_ok]
  decide +kernel
def t204737 : CertTree := (.branch false t209115 [(6,t209116),(8,t209117)])
theorem t204737_ok : checkTreeNode 12 85 15 [1,8,3,13,10,4,0,6,0,5,2] [] [] t204737 = true := by
  dsimp only [t204737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209115_ok,t209116_ok,t209117_ok]
  decide +kernel
def t204736 : CertTree := (.advance 0 3 t209114)
theorem t204736_ok : checkTreeNode 12 85 15 [1,11,3,0,6,4,9,8,0,5,2] [] [] t204736 = true := by
  dsimp only [t204736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209114_ok]
  decide +kernel
def t193653 : CertTree := (.advance 4 6 t204739)
theorem t193653_ok : checkTreeNode 12 85 14 [1,8,3,0,10,4,0,6,13,5,2] [] [] t193653 = true := by
  dsimp only [t193653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204739_ok]
  decide +kernel
def t193652 : CertTree := (.advance 4 6 t204738)
theorem t193652_ok : checkTreeNode 12 85 14 [1,8,3,0,10,4,13,6,0,5,2] [] [] t193652 = true := by
  dsimp only [t193652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204738_ok]
  decide +kernel
def t193651 : CertTree := (.advance 4 6 t204737)
theorem t193651_ok : checkTreeNode 12 85 14 [1,8,3,13,10,4,0,6,0,5,2] [] [] t193651 = true := by
  dsimp only [t193651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204737_ok]
  decide +kernel
def t193650 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193650_ok : checkTreeNode 12 85 14 [1,8,3,0,10,4,0,6,0,5,2] [13] [] t193650 = true := by
  decide +kernel
def t193649 : CertTree := (.advance 1 3 t204736)
theorem t193649_ok : checkTreeNode 12 85 14 [1,11,3,0,6,4,9,8,0,5,2] [] [] t193649 = true := by
  dsimp only [t193649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204736_ok]
  decide +kernel
def t171510 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t171510_ok : checkTreeNode 12 85 13 [1,0,3,5,0,6,4,12,11,7,2] [] [] t171510 = true := by
  decide +kernel
def t171509 : CertTree := (.conflictDup 2 5 8 11)
theorem t171509_ok : checkTreeNode 12 85 13 [1,0,3,5,12,6,4,0,11,7,2] [] [] t171509 = true := by
  decide +kernel
def t171508 : CertTree := (.conflictDup 1 4 8 11)
theorem t171508_ok : checkTreeNode 12 85 13 [1,12,3,5,0,6,4,0,11,7,2] [] [] t171508 = true := by
  decide +kernel
def t171507 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171507_ok : checkTreeNode 12 85 13 [1,0,3,5,0,6,4,0,11,7,2] [12] [] t171507 = true := by
  decide +kernel
def t171506 : CertTree := (.conflictDup 5 8 8 11)
theorem t171506_ok : checkTreeNode 12 85 13 [1,0,3,5,0,6,4,11,12,7,2] [] [] t171506 = true := by
  decide +kernel
def t171505 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t171505_ok : checkTreeNode 12 85 13 [1,0,3,5,12,6,4,11,0,7,2] [] [] t171505 = true := by
  decide +kernel
def t171504 : CertTree := (.conflictDup 1 3 6 8)
theorem t171504_ok : checkTreeNode 12 85 13 [1,12,3,5,0,6,4,11,0,7,2] [] [] t171504 = true := by
  decide +kernel
def t171503 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171503_ok : checkTreeNode 12 85 13 [1,0,3,5,0,6,4,11,0,7,2] [12] [] t171503 = true := by
  decide +kernel
def t171502 : CertTree := (.branch false t193650 [(3,t193651),(6,t193652),(8,t193653)])
theorem t171502_ok : checkTreeNode 12 85 13 [1,8,3,0,10,4,0,6,0,5,2] [] [] t171502 = true := by
  dsimp only [t171502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193650_ok,t193651_ok,t193652_ok,t193653_ok]
  decide +kernel
def t171501 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t171501_ok : checkTreeNode 12 85 13 [1,0,3,8,0,4,6,12,9,5,2] [] [] t171501 = true := by
  decide +kernel
def t171500 : CertTree := (.conflictDup 4 6 8 11)
theorem t171500_ok : checkTreeNode 12 85 13 [1,0,3,8,12,4,6,0,9,5,2] [] [] t171500 = true := by
  decide +kernel
def t171499 : CertTree := (.conflictDup 0 3 8 11)
theorem t171499_ok : checkTreeNode 12 85 13 [1,12,3,8,0,4,6,0,9,5,2] [] [] t171499 = true := by
  decide +kernel
def t171498 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171498_ok : checkTreeNode 12 85 13 [1,0,3,8,0,4,6,0,9,5,2] [12] [] t171498 = true := by
  decide +kernel
def t171497 : CertTree := (.conflictDup 5 8 8 11)
theorem t171497_ok : checkTreeNode 12 85 13 [1,0,3,8,0,4,6,9,12,5,2] [] [] t171497 = true := by
  decide +kernel
def t171496 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t171496_ok : checkTreeNode 12 85 13 [1,0,3,8,12,4,6,9,0,5,2] [] [] t171496 = true := by
  decide +kernel
def t171495 : CertTree := (.conflictDup 1 3 6 8)
theorem t171495_ok : checkTreeNode 12 85 13 [1,12,3,8,0,4,6,9,0,5,2] [] [] t171495 = true := by
  decide +kernel
def t171494 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171494_ok : checkTreeNode 12 85 13 [1,0,3,8,0,4,6,9,0,5,2] [12] [] t171494 = true := by
  decide +kernel
def t171493 : CertTree := (.advance 5 7 t193649)
theorem t171493_ok : checkTreeNode 12 85 13 [1,11,3,0,6,4,9,8,0,5,2] [] [] t171493 = true := by
  dsimp only [t171493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193649_ok]
  decide +kernel
def t136718 : CertTree := (.branch false t171507 [(1,t171508),(4,t171509),(7,t171510)])
theorem t136718_ok : checkTreeNode 12 85 12 [1,0,3,5,0,6,4,0,11,7,2] [] [] t136718 = true := by
  dsimp only [t136718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171507_ok,t171508_ok,t171509_ok,t171510_ok]
  decide +kernel
def t136717 : CertTree := (.branch false t171503 [(1,t171504),(4,t171505),(8,t171506)])
theorem t136717_ok : checkTreeNode 12 85 12 [1,0,3,5,0,6,4,11,0,7,2] [] [] t136717 = true := by
  dsimp only [t136717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171503_ok,t171504_ok,t171505_ok,t171506_ok]
  decide +kernel
def t136716 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t136716_ok : checkTreeNode 12 85 12 [1,0,3,5,11,6,4,0,0,7,2] [] [] t136716 = true := by
  decide +kernel
def t136715 : CertTree := (.dual 10002 [(1429,p 0x1744841c420c3c52902946),(2857,p 0x1544841c294a)] [])
theorem t136715_ok : checkTreeNode 12 85 12 [1,11,3,5,0,6,4,0,0,7,2] [] [] t136715 = true := by
  decide +kernel
def t136714 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136714_ok : checkTreeNode 12 85 12 [1,0,3,5,0,6,4,0,0,7,2] [11] [] t136714 = true := by
  decide +kernel
def t136713 : CertTree := (.advance 0 3 t171502)
theorem t136713_ok : checkTreeNode 12 85 12 [1,8,3,0,10,4,0,6,0,5,2] [] [] t136713 = true := by
  dsimp only [t136713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171502_ok]
  decide +kernel
def t136712 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136712_ok : checkTreeNode 12 85 12 [1,0,3,9,0,4,6,11,8,5,2] [] [] t136712 = true := by
  decide +kernel
def t136711 : CertTree := (.conflictDup 4 6 8 11)
theorem t136711_ok : checkTreeNode 12 85 12 [1,0,3,9,11,4,6,0,8,5,2] [] [] t136711 = true := by
  decide +kernel
def t136710 : CertTree := (.conflictDup 0 3 8 11)
theorem t136710_ok : checkTreeNode 12 85 12 [1,11,3,9,0,4,6,0,8,5,2] [] [] t136710 = true := by
  decide +kernel
def t136709 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136709_ok : checkTreeNode 12 85 12 [1,0,3,9,0,4,6,0,8,5,2] [11] [] t136709 = true := by
  decide +kernel
def t136708 : CertTree := (.conflictDup 5 8 8 11)
theorem t136708_ok : checkTreeNode 12 85 12 [1,0,3,9,0,4,6,8,11,5,2] [] [] t136708 = true := by
  decide +kernel
def t136707 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136707_ok : checkTreeNode 12 85 12 [1,0,3,9,11,4,6,8,0,5,2] [] [] t136707 = true := by
  decide +kernel
def t136706 : CertTree := (.conflictDup 1 3 6 8)
theorem t136706_ok : checkTreeNode 12 85 12 [1,11,3,9,0,4,6,8,0,5,2] [] [] t136706 = true := by
  decide +kernel
def t136705 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136705_ok : checkTreeNode 12 85 12 [1,0,3,9,0,4,6,8,0,5,2] [11] [] t136705 = true := by
  decide +kernel
def t136704 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t136704_ok : checkTreeNode 12 85 12 [1,0,3,0,8,4,6,11,9,5,2] [] [] t136704 = true := by
  decide +kernel
def t136703 : CertTree := (.conflictDup 2 4 8 10)
theorem t136703_ok : checkTreeNode 12 85 12 [1,0,3,11,8,4,6,0,9,5,2] [] [] t136703 = true := by
  decide +kernel
def t136702 : CertTree := (.conflictDup 1 3 8 10)
theorem t136702_ok : checkTreeNode 12 85 12 [1,11,3,0,8,4,6,0,9,5,2] [] [] t136702 = true := by
  decide +kernel
def t136701 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t136701_ok : checkTreeNode 12 85 12 [1,0,3,0,8,4,6,0,9,5,2] [11] [] t136701 = true := by
  decide +kernel
def t136700 : CertTree := (.branch false t171498 [(1,t171499),(4,t171500),(7,t171501)])
theorem t136700_ok : checkTreeNode 12 85 12 [1,0,3,8,0,4,6,0,9,5,2] [] [] t136700 = true := by
  dsimp only [t136700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171498_ok,t171499_ok,t171500_ok,t171501_ok]
  decide +kernel
def t136699 : CertTree := (.branch false t171494 [(1,t171495),(4,t171496),(8,t171497)])
theorem t136699_ok : checkTreeNode 12 85 12 [1,0,3,8,0,4,6,9,0,5,2] [] [] t136699 = true := by
  dsimp only [t136699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171494_ok,t171495_ok,t171496_ok,t171497_ok]
  decide +kernel
def t136698 : CertTree := (.conflictDup 5 7 8 11)
theorem t136698_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,11,9,8,5,2] [] [] t136698 = true := by
  decide +kernel
def t136697 : CertTree := (.conflictDup 2 6 7 11)
theorem t136697_ok : checkTreeNode 12 85 12 [1,0,3,11,6,4,0,9,8,5,2] [] [] t136697 = true := by
  decide +kernel
def t136696 : CertTree := (.conflictDup 0 3 8 11)
theorem t136696_ok : checkTreeNode 12 85 12 [1,11,3,0,6,4,0,9,8,5,2] [] [] t136696 = true := by
  decide +kernel
def t136695 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t136695_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,0,9,8,5,2] [11] [] t136695 = true := by
  decide +kernel
def t136694 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t136694_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,11,8,9,5,2] [] [] t136694 = true := by
  decide +kernel
def t136693 : CertTree := (.conflictDup 2 4 8 10)
theorem t136693_ok : checkTreeNode 12 85 12 [1,0,3,11,6,4,0,8,9,5,2] [] [] t136693 = true := by
  decide +kernel
def t136692 : CertTree := (.conflictDup 1 3 8 10)
theorem t136692_ok : checkTreeNode 12 85 12 [1,11,3,0,6,4,0,8,9,5,2] [] [] t136692 = true := by
  decide +kernel
def t136691 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t136691_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,0,8,9,5,2] [11] [] t136691 = true := by
  decide +kernel
def t136690 : CertTree := (.conflictDup 4 7 7 9)
theorem t136690_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,9,8,11,5,2] [] [] t136690 = true := by
  decide +kernel
def t136689 : CertTree := (.conflictDup 3 5 6 8)
theorem t136689_ok : checkTreeNode 12 85 12 [1,0,3,11,6,4,9,8,0,5,2] [] [] t136689 = true := by
  decide +kernel
def t136688 : CertTree := (.advance 0 2 t171493)
theorem t136688_ok : checkTreeNode 12 85 12 [1,11,3,0,6,4,9,8,0,5,2] [] [] t136688 = true := by
  dsimp only [t136688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171493_ok]
  decide +kernel
def t136687 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136687_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,9,8,0,5,2] [11] [] t136687 = true := by
  decide +kernel
def t136686 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t136686_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,8,11,9,5,2] [] [] t136686 = true := by
  decide +kernel
def t136685 : CertTree := (.conflictDup 2 4 8 10)
theorem t136685_ok : checkTreeNode 12 85 12 [1,0,3,11,6,4,8,0,9,5,2] [] [] t136685 = true := by
  decide +kernel
def t136684 : CertTree := (.conflictDup 1 3 8 10)
theorem t136684_ok : checkTreeNode 12 85 12 [1,11,3,0,6,4,8,0,9,5,2] [] [] t136684 = true := by
  decide +kernel
def t136683 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t136683_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,8,0,9,5,2] [11] [] t136683 = true := by
  decide +kernel
def t136682 : CertTree := (.conflictDup 4 7 8 11)
theorem t136682_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,8,9,11,5,2] [] [] t136682 = true := by
  decide +kernel
def t136681 : CertTree := (.conflictDup 3 5 6 8)
theorem t136681_ok : checkTreeNode 12 85 12 [1,0,3,11,6,4,8,9,0,5,2] [] [] t136681 = true := by
  decide +kernel
def t136680 : CertTree := (.conflictDup 0 2 5 7)
theorem t136680_ok : checkTreeNode 12 85 12 [1,11,3,0,6,4,8,9,0,5,2] [] [] t136680 = true := by
  decide +kernel
def t136679 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136679_ok : checkTreeNode 12 85 12 [1,0,3,0,6,4,8,9,0,5,2] [11] [] t136679 = true := by
  decide +kernel
def t136678 : CertTree := (.conflictDup 6 8 8 11)
theorem t136678_ok : checkTreeNode 12 85 12 [1,0,3,6,0,4,10,8,11,5,2] [] [] t136678 = true := by
  decide +kernel
def t136677 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136677_ok : checkTreeNode 12 85 12 [1,0,3,6,11,4,10,8,0,5,2] [] [] t136677 = true := by
  decide +kernel
def t136676 : CertTree := (.conflictDup 1 3 5 7)
theorem t136676_ok : checkTreeNode 12 85 12 [1,11,3,6,0,4,10,8,0,5,2] [] [] t136676 = true := by
  decide +kernel
def t136675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136675_ok : checkTreeNode 12 85 12 [1,0,3,6,0,4,10,8,0,5,2] [11] [] t136675 = true := by
  decide +kernel
def t136674 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t136674_ok : checkTreeNode 12 85 12 [1,0,3,6,0,4,8,11,10,5,2] [] [] t136674 = true := by
  decide +kernel
def t136673 : CertTree := (.conflictDup 3 5 8 11)
theorem t136673_ok : checkTreeNode 12 85 12 [1,0,3,6,11,4,8,0,10,5,2] [] [] t136673 = true := by
  decide +kernel
def t136672 : CertTree := (.conflictDup 0 3 8 10)
theorem t136672_ok : checkTreeNode 12 85 12 [1,11,3,6,0,4,8,0,10,5,2] [] [] t136672 = true := by
  decide +kernel
def t136671 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136671_ok : checkTreeNode 12 85 12 [1,0,3,6,0,4,8,0,10,5,2] [11] [] t136671 = true := by
  decide +kernel
def t136670 : CertTree := (.conflictDup 6 8 8 11)
theorem t136670_ok : checkTreeNode 12 85 12 [1,0,3,6,0,4,8,10,11,5,2] [] [] t136670 = true := by
  decide +kernel
def t136669 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136669_ok : checkTreeNode 12 85 12 [1,0,3,6,11,4,8,10,0,5,2] [] [] t136669 = true := by
  decide +kernel
def t136668 : CertTree := (.conflictDup 0 2 5 7)
theorem t136668_ok : checkTreeNode 12 85 12 [1,11,3,6,0,4,8,10,0,5,2] [] [] t136668 = true := by
  decide +kernel
def t136667 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136667_ok : checkTreeNode 12 85 12 [1,0,3,6,0,4,8,10,0,5,2] [11] [] t136667 = true := by
  decide +kernel
def t98102 : CertTree := (.branch false t136714 [(1,t136715),(4,t136716),(7,t136717),(8,t136718)])
theorem t98102_ok : checkTreeNode 12 85 11 [1,0,3,5,0,6,4,0,0,7,2] [] [] t98102 = true := by
  dsimp only [t98102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136714_ok,t136715_ok,t136716_ok,t136717_ok,t136718_ok]
  decide +kernel
def t98101 : CertTree := (.conflictDup 4 7 7 10)
theorem t98101_ok : checkTreeNode 12 85 11 [1,0,3,0,9,4,8,6,10,5,2] [] [] t98101 = true := by
  decide +kernel
def t98100 : CertTree := (.conflictDup 2 4 4 6)
theorem t98100_ok : checkTreeNode 12 85 11 [1,0,3,10,9,4,8,6,0,5,2] [] [] t98100 = true := by
  decide +kernel
def t98099 : CertTree := (.conflictDup 0 3 6 8)
theorem t98099_ok : checkTreeNode 12 85 11 [1,10,3,0,9,4,8,6,0,5,2] [] [] t98099 = true := by
  decide +kernel
def t98098 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98098_ok : checkTreeNode 12 85 11 [1,0,3,0,9,4,8,6,0,5,2] [10] [] t98098 = true := by
  decide +kernel
def t98097 : CertTree := (.conflictDup 6 8 8 10)
theorem t98097_ok : checkTreeNode 12 85 11 [1,0,3,0,8,4,9,6,10,5,2] [] [] t98097 = true := by
  decide +kernel
def t98096 : CertTree := (.conflictDup 2 4 5 7)
theorem t98096_ok : checkTreeNode 12 85 11 [1,0,3,10,8,4,9,6,0,5,2] [] [] t98096 = true := by
  decide +kernel
def t98095 : CertTree := (.conflictDup 1 3 5 7)
theorem t98095_ok : checkTreeNode 12 85 11 [1,10,3,0,8,4,9,6,0,5,2] [] [] t98095 = true := by
  decide +kernel
def t98094 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98094_ok : checkTreeNode 12 85 11 [1,0,3,0,8,4,9,6,0,5,2] [10] [] t98094 = true := by
  decide +kernel
def t98093 : CertTree := (.conflictDup 6 8 8 10)
theorem t98093_ok : checkTreeNode 12 85 11 [1,0,3,8,0,4,9,6,10,5,2] [] [] t98093 = true := by
  decide +kernel
def t98092 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t98092_ok : checkTreeNode 12 85 11 [1,0,3,8,10,4,9,6,0,5,2] [] [] t98092 = true := by
  decide +kernel
def t98091 : CertTree := (.conflictDup 1 3 5 7)
theorem t98091_ok : checkTreeNode 12 85 11 [1,10,3,8,0,4,9,6,0,5,2] [] [] t98091 = true := by
  decide +kernel
def t98090 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98090_ok : checkTreeNode 12 85 11 [1,0,3,8,0,4,9,6,0,5,2] [10] [] t98090 = true := by
  decide +kernel
def t98089 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t98089_ok : checkTreeNode 12 85 11 [1,8,3,0,0,4,0,6,10,5,2] [] [] t98089 = true := by
  decide +kernel
def t98088 : CertTree := (.dual 8 [(1,p 0x5c94a06922106),(2,p 0x94a46922106),(2,p 0x2529162108)] [])
theorem t98088_ok : checkTreeNode 12 85 11 [1,8,3,0,0,4,10,6,0,5,2] [] [] t98088 = true := by
  decide +kernel
def t98087 : CertTree := (.advance 1 3 t136713)
theorem t98087_ok : checkTreeNode 12 85 11 [1,8,3,0,10,4,0,6,0,5,2] [] [] t98087 = true := by
  dsimp only [t98087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136713_ok]
  decide +kernel
def t98086 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t98086_ok : checkTreeNode 12 85 11 [1,8,3,10,0,4,0,6,0,5,2] [] [] t98086 = true := by
  decide +kernel
def t98085 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t98085_ok : checkTreeNode 12 85 11 [1,8,3,0,0,4,0,6,0,5,2] [10] [] t98085 = true := by
  decide +kernel
def t98084 : CertTree := (.branch false t136709 [(1,t136710),(4,t136711),(7,t136712)])
theorem t98084_ok : checkTreeNode 12 85 11 [1,0,3,9,0,4,6,0,8,5,2] [] [] t98084 = true := by
  dsimp only [t98084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136709_ok,t136710_ok,t136711_ok,t136712_ok]
  decide +kernel
def t98083 : CertTree := (.branch false t136705 [(1,t136706),(4,t136707),(8,t136708)])
theorem t98083_ok : checkTreeNode 12 85 11 [1,0,3,9,0,4,6,8,0,5,2] [] [] t98083 = true := by
  dsimp only [t98083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136705_ok,t136706_ok,t136707_ok,t136708_ok]
  decide +kernel
def t98082 : CertTree := (.branch false t136701 [(1,t136702),(3,t136703),(7,t136704)])
theorem t98082_ok : checkTreeNode 12 85 11 [1,0,3,0,8,4,6,0,9,5,2] [] [] t98082 = true := by
  dsimp only [t98082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136701_ok,t136702_ok,t136703_ok,t136704_ok]
  decide +kernel
def t98081 : CertTree := (.advance 2 4 t136700)
theorem t98081_ok : checkTreeNode 12 85 11 [1,0,3,8,0,4,6,0,9,5,2] [] [] t98081 = true := by
  dsimp only [t98081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136700_ok]
  decide +kernel
def t98080 : CertTree := (.advance 2 4 t136699)
theorem t98080_ok : checkTreeNode 12 85 11 [1,0,3,8,0,4,6,9,0,5,2] [] [] t98080 = true := by
  dsimp only [t98080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136699_ok]
  decide +kernel
def t98079 : CertTree := (.branch false t136695 [(1,t136696),(3,t136697),(6,t136698)])
theorem t98079_ok : checkTreeNode 12 85 11 [1,0,3,0,6,4,0,9,8,5,2] [] [] t98079 = true := by
  dsimp only [t98079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136695_ok,t136696_ok,t136697_ok,t136698_ok]
  decide +kernel
def t98078 : CertTree := (.branch false t136691 [(1,t136692),(3,t136693),(6,t136694)])
theorem t98078_ok : checkTreeNode 12 85 11 [1,0,3,0,6,4,0,8,9,5,2] [] [] t98078 = true := by
  dsimp only [t98078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136691_ok,t136692_ok,t136693_ok,t136694_ok]
  decide +kernel
def t98077 : CertTree := (.branch false t136687 [(1,t136688),(3,t136689),(8,t136690)])
theorem t98077_ok : checkTreeNode 12 85 11 [1,0,3,0,6,4,9,8,0,5,2] [] [] t98077 = true := by
  dsimp only [t98077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136687_ok,t136688_ok,t136689_ok,t136690_ok]
  decide +kernel
def t98076 : CertTree := (.branch false t136683 [(1,t136684),(3,t136685),(7,t136686)])
theorem t98076_ok : checkTreeNode 12 85 11 [1,0,3,0,6,4,8,0,9,5,2] [] [] t98076 = true := by
  dsimp only [t98076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136683_ok,t136684_ok,t136685_ok,t136686_ok]
  decide +kernel
def t98075 : CertTree := (.branch false t136679 [(1,t136680),(3,t136681),(8,t136682)])
theorem t98075_ok : checkTreeNode 12 85 11 [1,0,3,0,6,4,8,9,0,5,2] [] [] t98075 = true := by
  dsimp only [t98075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136679_ok,t136680_ok,t136681_ok,t136682_ok]
  decide +kernel
def t98074 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t98074_ok : checkTreeNode 12 85 11 [1,0,3,6,0,4,0,8,10,5,2] [] [] t98074 = true := by
  decide +kernel
def t98073 : CertTree := (.branch false t136675 [(1,t136676),(4,t136677),(8,t136678)])
theorem t98073_ok : checkTreeNode 12 85 11 [1,0,3,6,0,4,10,8,0,5,2] [] [] t98073 = true := by
  dsimp only [t98073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136675_ok,t136676_ok,t136677_ok,t136678_ok]
  decide +kernel
def t98072 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t98072_ok : checkTreeNode 12 85 11 [1,0,3,6,10,4,0,8,0,5,2] [] [] t98072 = true := by
  decide +kernel
def t98071 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t98071_ok : checkTreeNode 12 85 11 [1,10,3,6,0,4,0,8,0,5,2] [] [] t98071 = true := by
  decide +kernel
def t98070 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t98070_ok : checkTreeNode 12 85 11 [1,0,3,6,0,4,0,8,0,5,2] [10] [] t98070 = true := by
  decide +kernel
def t98069 : CertTree := (.branch false t136671 [(1,t136672),(4,t136673),(7,t136674)])
theorem t98069_ok : checkTreeNode 12 85 11 [1,0,3,6,0,4,8,0,10,5,2] [] [] t98069 = true := by
  dsimp only [t98069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136671_ok,t136672_ok,t136673_ok,t136674_ok]
  decide +kernel
def t98068 : CertTree := (.branch false t136667 [(1,t136668),(4,t136669),(8,t136670)])
theorem t98068_ok : checkTreeNode 12 85 11 [1,0,3,6,0,4,8,10,0,5,2] [] [] t98068 = true := by
  dsimp only [t98068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136667_ok,t136668_ok,t136669_ok,t136670_ok]
  decide +kernel
def t98067 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t98067_ok : checkTreeNode 12 85 11 [1,0,3,6,10,4,8,0,0,5,2] [] [] t98067 = true := by
  decide +kernel
def t98066 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t98066_ok : checkTreeNode 12 85 11 [1,10,3,6,0,4,8,0,0,5,2] [] [] t98066 = true := by
  decide +kernel
def t98065 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t98065_ok : checkTreeNode 12 85 11 [1,0,3,6,0,4,8,0,0,5,2] [10] [] t98065 = true := by
  decide +kernel
def t60221 : CertTree := (.advance 5 7 t98102)
theorem t60221_ok : checkTreeNode 12 85 10 [1,0,3,5,0,6,4,0,0,7,2] [] [] t60221 = true := by
  dsimp only [t60221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98102_ok]
  decide +kernel
def t60220 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t60220_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,8,9,6,5,2] [] [] t60220 = true := by
  decide +kernel
def t60219 : CertTree := (.conflictDup 4 6 8 11)
theorem t60219_ok : checkTreeNode 12 85 10 [1,0,3,0,9,4,8,0,6,5,2] [] [] t60219 = true := by
  decide +kernel
def t60218 : CertTree := (.conflictDup 2 4 5 7)
theorem t60218_ok : checkTreeNode 12 85 10 [1,0,3,9,0,4,8,0,6,5,2] [] [] t60218 = true := by
  decide +kernel
def t60217 : CertTree := (.conflictDup 0 3 8 11)
theorem t60217_ok : checkTreeNode 12 85 10 [1,9,3,0,0,4,8,0,6,5,2] [] [] t60217 = true := by
  decide +kernel
def t60216 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t60216_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,8,0,6,5,2] [9] [] t60216 = true := by
  decide +kernel
def t60215 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t60215_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,0,9,6,5,2] [] [] t60215 = true := by
  decide +kernel
def t60214 : CertTree := (.conflictDup 5 7 8 11)
theorem t60214_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,9,0,6,5,2] [] [] t60214 = true := by
  decide +kernel
def t60213 : CertTree := (.conflictDup 2 4 4 6)
theorem t60213_ok : checkTreeNode 12 85 10 [1,0,3,9,8,4,0,0,6,5,2] [] [] t60213 = true := by
  decide +kernel
def t60212 : CertTree := (.conflictDup 0 3 8 11)
theorem t60212_ok : checkTreeNode 12 85 10 [1,9,3,0,8,4,0,0,6,5,2] [] [] t60212 = true := by
  decide +kernel
def t60211 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t60211_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,0,0,6,5,2] [9] [] t60211 = true := by
  decide +kernel
def t60210 : CertTree := (.conflictDup 6 8 8 10)
theorem t60210_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,8,6,9,5,2] [] [] t60210 = true := by
  decide +kernel
def t60209 : CertTree := (.branch false t98098 [(1,t98099),(3,t98100),(8,t98101)])
theorem t60209_ok : checkTreeNode 12 85 10 [1,0,3,0,9,4,8,6,0,5,2] [] [] t60209 = true := by
  dsimp only [t60209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98098_ok,t98099_ok,t98100_ok,t98101_ok]
  decide +kernel
def t60208 : CertTree := (.conflictDup 2 4 5 7)
theorem t60208_ok : checkTreeNode 12 85 10 [1,0,3,9,0,4,8,6,0,5,2] [] [] t60208 = true := by
  decide +kernel
def t60207 : CertTree := (.conflictDup 1 3 5 7)
theorem t60207_ok : checkTreeNode 12 85 10 [1,9,3,0,0,4,8,6,0,5,2] [] [] t60207 = true := by
  decide +kernel
def t60206 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60206_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,8,6,0,5,2] [9] [] t60206 = true := by
  decide +kernel
def t60205 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t60205_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,0,6,9,5,2] [] [] t60205 = true := by
  decide +kernel
def t60204 : CertTree := (.branch false t98094 [(1,t98095),(3,t98096),(8,t98097)])
theorem t60204_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,9,6,0,5,2] [] [] t60204 = true := by
  dsimp only [t60204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98094_ok,t98095_ok,t98096_ok,t98097_ok]
  decide +kernel
def t60203 : CertTree := (.conflictDup 2 4 4 6)
theorem t60203_ok : checkTreeNode 12 85 10 [1,0,3,9,8,4,0,6,0,5,2] [] [] t60203 = true := by
  decide +kernel
def t60202 : CertTree := (.conflictDup 1 3 4 6)
theorem t60202_ok : checkTreeNode 12 85 10 [1,9,3,0,8,4,0,6,0,5,2] [] [] t60202 = true := by
  decide +kernel
def t60201 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60201_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,0,6,0,5,2] [9] [] t60201 = true := by
  decide +kernel
def t60200 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t60200_ok : checkTreeNode 12 85 10 [1,0,3,8,0,4,0,6,9,5,2] [] [] t60200 = true := by
  decide +kernel
def t60199 : CertTree := (.branch false t98090 [(1,t98091),(4,t98092),(8,t98093)])
theorem t60199_ok : checkTreeNode 12 85 10 [1,0,3,8,0,4,9,6,0,5,2] [] [] t60199 = true := by
  dsimp only [t60199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98090_ok,t98091_ok,t98092_ok,t98093_ok]
  decide +kernel
def t60198 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t60198_ok : checkTreeNode 12 85 10 [1,0,3,8,9,4,0,6,0,5,2] [] [] t60198 = true := by
  decide +kernel
def t60197 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t60197_ok : checkTreeNode 12 85 10 [1,9,3,8,0,4,0,6,0,5,2] [] [] t60197 = true := by
  decide +kernel
def t60196 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t60196_ok : checkTreeNode 12 85 10 [1,0,3,8,0,4,0,6,0,5,2] [9] [] t60196 = true := by
  decide +kernel
def t60195 : CertTree := (.branch false t98085 [(3,t98086),(4,t98087),(6,t98088),(8,t98089)])
theorem t60195_ok : checkTreeNode 12 85 10 [1,8,3,0,0,4,0,6,0,5,2] [] [] t60195 = true := by
  dsimp only [t60195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98085_ok,t98086_ok,t98087_ok,t98088_ok,t98089_ok]
  decide +kernel
def t60194 : CertTree := (.conflictDup 6 8 8 11)
theorem t60194_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,6,9,8,5,2] [] [] t60194 = true := by
  decide +kernel
def t60193 : CertTree := (.conflictDup 4 6 8 10)
theorem t60193_ok : checkTreeNode 12 85 10 [1,0,3,0,9,4,6,0,8,5,2] [] [] t60193 = true := by
  decide +kernel
def t60192 : CertTree := (.advance 5 7 t98084)
theorem t60192_ok : checkTreeNode 12 85 10 [1,0,3,9,0,4,6,0,8,5,2] [] [] t60192 = true := by
  dsimp only [t60192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98084_ok]
  decide +kernel
def t60191 : CertTree := (.conflictDup 0 3 8 10)
theorem t60191_ok : checkTreeNode 12 85 10 [1,9,3,0,0,4,6,0,8,5,2] [] [] t60191 = true := by
  decide +kernel
def t60190 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t60190_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,6,0,8,5,2] [9] [] t60190 = true := by
  decide +kernel
def t60189 : CertTree := (.conflictDup 6 8 8 10)
theorem t60189_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,6,8,9,5,2] [] [] t60189 = true := by
  decide +kernel
def t60188 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x16948910830e1882),(909,p 0x14948910830e1882)] [])
theorem t60188_ok : checkTreeNode 12 85 10 [1,0,3,0,9,4,6,8,0,5,2] [] [] t60188 = true := by
  decide +kernel
def t60187 : CertTree := (.advance 5 7 t98083)
theorem t60187_ok : checkTreeNode 12 85 10 [1,0,3,9,0,4,6,8,0,5,2] [] [] t60187 = true := by
  dsimp only [t60187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98083_ok]
  decide +kernel
def t60186 : CertTree := (.conflictDup 0 2 5 7)
theorem t60186_ok : checkTreeNode 12 85 10 [1,9,3,0,0,4,6,8,0,5,2] [] [] t60186 = true := by
  decide +kernel
def t60185 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60185_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,6,8,0,5,2] [9] [] t60185 = true := by
  decide +kernel
def t60184 : CertTree := (.advance 5 7 t98082)
theorem t60184_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,6,0,9,5,2] [] [] t60184 = true := by
  dsimp only [t60184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98082_ok]
  decide +kernel
def t60183 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x16948910830e1882),(909,p 0x14948910830e1882)] [])
theorem t60183_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,6,9,0,5,2] [] [] t60183 = true := by
  decide +kernel
def t60182 : CertTree := (.conflictDup 2 4 4 6)
theorem t60182_ok : checkTreeNode 12 85 10 [1,0,3,9,8,4,6,0,0,5,2] [] [] t60182 = true := by
  decide +kernel
def t60181 : CertTree := (.conflictDup 0 2 5 7)
theorem t60181_ok : checkTreeNode 12 85 10 [1,9,3,0,8,4,6,0,0,5,2] [] [] t60181 = true := by
  decide +kernel
def t60180 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60180_ok : checkTreeNode 12 85 10 [1,0,3,0,8,4,6,0,0,5,2] [9] [] t60180 = true := by
  decide +kernel
def t60179 : CertTree := (.advance 5 7 t98081)
theorem t60179_ok : checkTreeNode 12 85 10 [1,0,3,8,0,4,6,0,9,5,2] [] [] t60179 = true := by
  dsimp only [t60179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98081_ok]
  decide +kernel
def t60178 : CertTree := (.advance 5 7 t98080)
theorem t60178_ok : checkTreeNode 12 85 10 [1,0,3,8,0,4,6,9,0,5,2] [] [] t60178 = true := by
  dsimp only [t60178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98080_ok]
  decide +kernel
def t60177 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60177_ok : checkTreeNode 12 85 10 [1,0,3,8,9,4,6,0,0,5,2] [] [] t60177 = true := by
  decide +kernel
def t60176 : CertTree := (.conflictDup 0 2 5 7)
theorem t60176_ok : checkTreeNode 12 85 10 [1,9,3,8,0,4,6,0,0,5,2] [] [] t60176 = true := by
  decide +kernel
def t60175 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t60175_ok : checkTreeNode 12 85 10 [1,0,3,8,0,4,6,0,0,5,2] [9] [] t60175 = true := by
  decide +kernel
def t60174 : CertTree := (.advance 4 6 t98079)
theorem t60174_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,0,9,8,5,2] [] [] t60174 = true := by
  dsimp only [t60174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98079_ok]
  decide +kernel
def t60173 : CertTree := (.conflictDup 5 7 8 10)
theorem t60173_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,9,0,8,5,2] [] [] t60173 = true := by
  decide +kernel
def t60172 : CertTree := (.conflictDup 3 5 8 11)
theorem t60172_ok : checkTreeNode 12 85 10 [1,0,3,9,6,4,0,0,8,5,2] [] [] t60172 = true := by
  decide +kernel
def t60171 : CertTree := (.conflictDup 0 3 8 10)
theorem t60171_ok : checkTreeNode 12 85 10 [1,9,3,0,6,4,0,0,8,5,2] [] [] t60171 = true := by
  decide +kernel
def t60170 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t60170_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,0,0,8,5,2] [9] [] t60170 = true := by
  decide +kernel
def t60169 : CertTree := (.advance 4 6 t98078)
theorem t60169_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,0,8,9,5,2] [] [] t60169 = true := by
  dsimp only [t60169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98078_ok]
  decide +kernel
def t60168 : CertTree := (.advance 4 6 t98077)
theorem t60168_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,9,8,0,5,2] [] [] t60168 = true := by
  dsimp only [t60168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98077_ok]
  decide +kernel
def t60167 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t60167_ok : checkTreeNode 12 85 10 [1,0,3,9,6,4,0,8,0,5,2] [] [] t60167 = true := by
  decide +kernel
def t60166 : CertTree := (.conflictDup 0 2 4 6)
theorem t60166_ok : checkTreeNode 12 85 10 [1,9,3,0,6,4,0,8,0,5,2] [] [] t60166 = true := by
  decide +kernel
def t60165 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60165_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,0,8,0,5,2] [9] [] t60165 = true := by
  decide +kernel
def t60164 : CertTree := (.advance 4 6 t98076)
theorem t60164_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,8,0,9,5,2] [] [] t60164 = true := by
  dsimp only [t60164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98076_ok]
  decide +kernel
def t60163 : CertTree := (.advance 4 6 t98075)
theorem t60163_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,8,9,0,5,2] [] [] t60163 = true := by
  dsimp only [t60163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98075_ok]
  decide +kernel
def t60162 : CertTree := (.conflictDup 2 4 5 7)
theorem t60162_ok : checkTreeNode 12 85 10 [1,0,3,9,6,4,8,0,0,5,2] [] [] t60162 = true := by
  decide +kernel
def t60161 : CertTree := (.conflictDup 1 3 5 7)
theorem t60161_ok : checkTreeNode 12 85 10 [1,9,3,0,6,4,8,0,0,5,2] [] [] t60161 = true := by
  decide +kernel
def t60160 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60160_ok : checkTreeNode 12 85 10 [1,0,3,0,6,4,8,0,0,5,2] [9] [] t60160 = true := by
  decide +kernel
def t60159 : CertTree := (.branch false t98070 [(1,t98071),(4,t98072),(6,t98073),(8,t98074)])
theorem t60159_ok : checkTreeNode 12 85 10 [1,0,3,6,0,4,0,8,0,5,2] [] [] t60159 = true := by
  dsimp only [t60159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98070_ok,t98071_ok,t98072_ok,t98073_ok,t98074_ok]
  decide +kernel
def t60158 : CertTree := (.branch false t98065 [(1,t98066),(4,t98067),(7,t98068),(8,t98069)])
theorem t60158_ok : checkTreeNode 12 85 10 [1,0,3,6,0,4,8,0,0,5,2] [] [] t60158 = true := by
  dsimp only [t60158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98065_ok,t98066_ok,t98067_ok,t98068_ok,t98069_ok]
  decide +kernel
def t31890 : CertTree := (.advance 9 11 t60221)
theorem t31890_ok : checkTreeNode 12 85 9 [1,0,3,5,0,6,4,0,0,7,2] [] [] t31890 = true := by
  dsimp only [t31890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60221_ok]
  decide +kernel
def t31889 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t31889_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,0,8,6,5,2] [] [] t31889 = true := by
  decide +kernel
def t31888 : CertTree := (.branch false t60216 [(1,t60217),(3,t60218),(4,t60219),(7,t60220)])
theorem t31888_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,8,0,6,5,2] [] [] t31888 = true := by
  dsimp only [t31888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60216_ok,t60217_ok,t60218_ok,t60219_ok,t60220_ok]
  decide +kernel
def t31887 : CertTree := (.branch false t60211 [(1,t60212),(3,t60213),(6,t60214),(7,t60215)])
theorem t31887_ok : checkTreeNode 12 85 9 [1,0,3,0,8,4,0,0,6,5,2] [] [] t31887 = true := by
  dsimp only [t31887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60211_ok,t60212_ok,t60213_ok,t60214_ok,t60215_ok]
  decide +kernel
def t31886 : CertTree := (.conflictDup 2 4 8 10)
theorem t31886_ok : checkTreeNode 12 85 9 [1,0,3,8,0,4,0,0,6,5,2] [] [] t31886 = true := by
  decide +kernel
def t31885 : CertTree := (.conflictDup 1 3 8 10)
theorem t31885_ok : checkTreeNode 12 85 9 [1,8,3,0,0,4,0,0,6,5,2] [] [] t31885 = true := by
  decide +kernel
def t31884 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t31884_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,0,0,6,5,2] [8] [] t31884 = true := by
  decide +kernel
def t31883 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t31883_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,0,6,8,5,2] [] [] t31883 = true := by
  decide +kernel
def t31882 : CertTree := (.branch false t60206 [(1,t60207),(3,t60208),(4,t60209),(8,t60210)])
theorem t31882_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,8,6,0,5,2] [] [] t31882 = true := by
  dsimp only [t31882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60206_ok,t60207_ok,t60208_ok,t60209_ok,t60210_ok]
  decide +kernel
def t31881 : CertTree := (.branch false t60201 [(1,t60202),(3,t60203),(6,t60204),(8,t60205)])
theorem t31881_ok : checkTreeNode 12 85 9 [1,0,3,0,8,4,0,6,0,5,2] [] [] t31881 = true := by
  dsimp only [t31881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60201_ok,t60202_ok,t60203_ok,t60204_ok,t60205_ok]
  decide +kernel
def t31880 : CertTree := (.branch false t60196 [(1,t60197),(4,t60198),(6,t60199),(8,t60200)])
theorem t31880_ok : checkTreeNode 12 85 9 [1,0,3,8,0,4,0,6,0,5,2] [] [] t31880 = true := by
  dsimp only [t31880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60196_ok,t60197_ok,t60198_ok,t60199_ok,t60200_ok]
  decide +kernel
def t31879 : CertTree := (.advance 0 2 t60195)
theorem t31879_ok : checkTreeNode 12 85 9 [1,8,3,0,0,4,0,6,0,5,2] [] [] t31879 = true := by
  dsimp only [t31879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60195_ok]
  decide +kernel
def t31878 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t31878_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,0,6,0,5,2] [8] [] t31878 = true := by
  decide +kernel
def t31877 : CertTree := (.branch false t60190 [(1,t60191),(3,t60192),(4,t60193),(7,t60194)])
theorem t31877_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,6,0,8,5,2] [] [] t31877 = true := by
  dsimp only [t31877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60190_ok,t60191_ok,t60192_ok,t60193_ok,t60194_ok]
  decide +kernel
def t31876 : CertTree := (.branch false t60185 [(1,t60186),(3,t60187),(4,t60188),(8,t60189)])
theorem t31876_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,6,8,0,5,2] [] [] t31876 = true := by
  dsimp only [t31876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60185_ok,t60186_ok,t60187_ok,t60188_ok,t60189_ok]
  decide +kernel
def t31875 : CertTree := (.branch false t60180 [(1,t60181),(3,t60182),(7,t60183),(8,t60184)])
theorem t31875_ok : checkTreeNode 12 85 9 [1,0,3,0,8,4,6,0,0,5,2] [] [] t31875 = true := by
  dsimp only [t31875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60180_ok,t60181_ok,t60182_ok,t60183_ok,t60184_ok]
  decide +kernel
def t31874 : CertTree := (.branch false t60175 [(1,t60176),(4,t60177),(7,t60178),(8,t60179)])
theorem t31874_ok : checkTreeNode 12 85 9 [1,0,3,8,0,4,6,0,0,5,2] [] [] t31874 = true := by
  dsimp only [t31874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60175_ok,t60176_ok,t60177_ok,t60178_ok,t60179_ok]
  decide +kernel
def t31873 : CertTree := (.dual 10000 [(3333,p 0x1744841c6922106),(3334,p 0x2108162108)] [])
theorem t31873_ok : checkTreeNode 12 85 9 [1,8,3,0,0,4,6,0,0,5,2] [] [] t31873 = true := by
  decide +kernel
def t31872 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t31872_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,6,0,0,5,2] [8] [] t31872 = true := by
  decide +kernel
def t31871 : CertTree := (.branch false t60170 [(1,t60171),(3,t60172),(6,t60173),(7,t60174)])
theorem t31871_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,0,8,5,2] [] [] t31871 = true := by
  dsimp only [t31871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60170_ok,t60171_ok,t60172_ok,t60173_ok,t60174_ok]
  decide +kernel
def t31870 : CertTree := (.branch false t60165 [(1,t60166),(3,t60167),(6,t60168),(8,t60169)])
theorem t31870_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,8,0,5,2] [] [] t31870 = true := by
  dsimp only [t31870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60165_ok,t60166_ok,t60167_ok,t60168_ok,t60169_ok]
  decide +kernel
def t31869 : CertTree := (.branch false t60160 [(1,t60161),(3,t60162),(7,t60163),(8,t60164)])
theorem t31869_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,8,0,0,5,2] [] [] t31869 = true := by
  dsimp only [t31869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60160_ok,t60161_ok,t60162_ok,t60163_ok,t60164_ok]
  decide +kernel
def t31868 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t31868_ok : checkTreeNode 12 85 9 [1,0,3,8,6,4,0,0,0,5,2] [] [] t31868 = true := by
  decide +kernel
def t31867 : CertTree := (.dual 9999 [(833,p 0xbae890730739468c41842082102),(2500,p 0x5513c73982108),(834,p 0x44739c2108),(1666,p 0x4210)] [])
theorem t31867_ok : checkTreeNode 12 85 9 [1,8,3,0,6,4,0,0,0,5,2] [] [] t31867 = true := by
  decide +kernel
def t31866 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t31866_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,0,0,5,2] [8] [] t31866 = true := by
  decide +kernel
def t31865 : CertTree := (.dual 10002 [(1364,p 0x5d320e61e314818a3122082),(454,p 0x89e39cc14a50e1882),(909,p 0x39ce)] [])
theorem t31865_ok : checkTreeNode 12 85 9 [1,0,3,6,0,4,0,0,8,5,2] [] [] t31865 = true := by
  decide +kernel
def t31864 : CertTree := (.advance 2 4 t60159)
theorem t31864_ok : checkTreeNode 12 85 9 [1,0,3,6,0,4,0,8,0,5,2] [] [] t31864 = true := by
  dsimp only [t31864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60159_ok]
  decide +kernel
def t31863 : CertTree := (.advance 2 4 t60158)
theorem t31863_ok : checkTreeNode 12 85 9 [1,0,3,6,0,4,8,0,0,5,2] [] [] t31863 = true := by
  dsimp only [t31863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60158_ok]
  decide +kernel
def t31862 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t31862_ok : checkTreeNode 12 85 9 [1,0,3,6,8,4,0,0,0,5,2] [] [] t31862 = true := by
  decide +kernel
def t31861 : CertTree := (.conflictDup 0 2 2 4)
theorem t31861_ok : checkTreeNode 12 85 9 [1,8,3,6,0,4,0,0,0,5,2] [] [] t31861 = true := by
  decide +kernel
def t31860 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t31860_ok : checkTreeNode 12 85 9 [1,0,3,6,0,4,0,0,0,5,2] [8] [] t31860 = true := by
  decide +kernel
def t15908 : CertTree := (.advance 2 4 t31890)
theorem t15908_ok : checkTreeNode 12 85 8 [1,0,3,5,0,6,4,0,0,7,2] [] [] t15908 = true := by
  dsimp only [t15908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31890_ok]
  decide +kernel
def t15907 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t15907_ok : checkTreeNode 12 85 8 [1,0,3,5,0,6,4,0,7,0,2] [] [] t15907 = true := by
  decide +kernel
def t15906 : CertTree := (.dual 10002 [(179,p 0x175cb4a05a4e2d2622414820a31a3082),(892,p 0x175cb4a04a4e25261e394818a3122082),(715,p 0x1725290e1882)] [])
theorem t15906_ok : checkTreeNode 12 85 8 [1,0,3,5,0,6,4,7,0,0,2] [] [] t15906 = true := by
  decide +kernel
def t15905 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c2105162882),(1,p 0x2ebae4a0e2106122082),(2,p 0x2ebae420e2106122082),(3,p 0x175d121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t15905_ok : checkTreeNode 12 85 8 [1,0,3,5,7,6,4,0,0,0,2] [] [] t15905 = true := by
  decide +kernel
def t15904 : CertTree := (.conflictDup 1 3 5 7)
theorem t15904_ok : checkTreeNode 12 85 8 [1,7,3,5,0,6,4,0,0,0,2] [] [] t15904 = true := by
  decide +kernel
def t15903 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t15903_ok : checkTreeNode 12 85 8 [1,0,3,5,0,6,4,0,0,0,2] [7] [] t15903 = true := by
  decide +kernel
def t15902 : CertTree := (.branch false t31884 [(1,t31885),(3,t31886),(4,t31887),(6,t31888),(7,t31889)])
theorem t15902_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,0,6,5,2] [] [] t15902 = true := by
  dsimp only [t15902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31884_ok,t31885_ok,t31886_ok,t31887_ok,t31888_ok,t31889_ok]
  decide +kernel
def t15901 : CertTree := (.branch false t31878 [(1,t31879),(3,t31880),(4,t31881),(6,t31882),(8,t31883)])
theorem t15901_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,6,0,5,2] [] [] t15901 = true := by
  dsimp only [t15901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31878_ok,t31879_ok,t31880_ok,t31881_ok,t31882_ok,t31883_ok]
  decide +kernel
def t15900 : CertTree := (.branch false t31872 [(1,t31873),(3,t31874),(4,t31875),(7,t31876),(8,t31877)])
theorem t15900_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,6,0,0,5,2] [] [] t15900 = true := by
  dsimp only [t15900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31872_ok,t31873_ok,t31874_ok,t31875_ok,t31876_ok,t31877_ok]
  decide +kernel
def t15899 : CertTree := (.branch false t31866 [(1,t31867),(3,t31868),(6,t31869),(7,t31870),(8,t31871)])
theorem t15899_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,0,0,0,5,2] [] [] t15899 = true := by
  dsimp only [t15899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31866_ok,t31867_ok,t31868_ok,t31869_ok,t31870_ok,t31871_ok]
  decide +kernel
def t15898 : CertTree := (.branch false t31860 [(1,t31861),(4,t31862),(6,t31863),(7,t31864),(8,t31865)])
theorem t15898_ok : checkTreeNode 12 85 8 [1,0,3,6,0,4,0,0,0,5,2] [] [] t15898 = true := by
  dsimp only [t15898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31860_ok,t31861_ok,t31862_ok,t31863_ok,t31864_ok,t31865_ok]
  decide +kernel
def t7340 : CertTree := (.conflictDup 2 4 9 11)
theorem t7340_ok : checkTreeNode 12 85 7 [1,0,3,5,0,0,4,0,0,6,2] [] [] t7340 = true := by
  decide +kernel
def t7339 : CertTree := (.dual 10002 [(714,p 0x2e5a925cb41c99e39481ca3162882),(179,p 0x2e5a925c941c89e314814a3122082),(536,p 0x172d4926420e3cb14a4122082),(178,p 0xb528398c),(357,p 0xb528318c)] [])
theorem t7339_ok : checkTreeNode 12 85 7 [1,0,3,5,0,0,4,0,6,0,2] [] [] t7339 = true := by
  decide +kernel
def t7338 : CertTree := (.dual 10002 [(114,p 0x2eb96940b49cba2414820a31a3082),(454,p 0x2eb96940b49c9a2394818a3162882),(796,p 0x2eb92940949c89a294814a3122082),(113,p 0x2e4a5220c60e1882)] [])
theorem t7338_ok : checkTreeNode 12 85 7 [1,0,3,5,0,0,4,6,0,0,2] [] [] t7338 = true := by
  decide +kernel
def t7337 : CertTree := (.branch false t15903 [(1,t15904),(4,t15905),(7,t15906),(8,t15907),(9,t15908)])
theorem t7337_ok : checkTreeNode 12 85 7 [1,0,3,5,0,6,4,0,0,0,2] [] [] t7337 = true := by
  dsimp only [t7337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15903_ok,t15904_ok,t15905_ok,t15906_ok,t15907_ok,t15908_ok]
  decide +kernel
def t7336 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4c831439881cc3162882),(430,p 0x2ebae5a0e4c8314398818c3162882),(117,p 0x2ebae5a0e448314398818c3162882),(78,p 0xbaeb9683911cc5122082),(860,p 0xbae890838f18c50e1882),(195,p 0x2e9a2420e1cc60e1882),(234,p 0x5294)] [])
theorem t7336_ok : checkTreeNode 12 85 7 [1,0,3,5,6,0,4,0,0,0,2] [] [] t7336 = true := by
  decide +kernel
def t7335 : CertTree := (.dual 10001 [(465,p 0x2ebaa4a0e44f14a40a51852882942),(233,p 0xbae99283913c52902946),(465,p 0x5d74c941c89e2948),(232,p 0x5d74c941c79e2948),(233,p 0x1755121071e394a),(930,p 0x1755121071e294a),(233,p 0x174d121071e294a)] [])
theorem t7335_ok : checkTreeNode 12 85 7 [1,6,3,5,0,0,4,0,0,0,2] [] [] t7335 = true := by
  decide +kernel
def t7334 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394818a3162882),(1,p 0x5d75c941c89e314814a3122082),(2,p 0x2ebae420e44f18a4122082),(3,p 0x2eba2420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t7334_ok : checkTreeNode 12 85 7 [1,0,3,5,0,0,4,0,0,0,2] [6] [] t7334 = true := by
  decide +kernel
def t7333 : CertTree := (.advance 9 11 t15902)
theorem t7333_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,0,6,5,2] [] [] t7333 = true := by
  dsimp only [t7333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15902_ok]
  decide +kernel
def t7332 : CertTree := (.advance 9 11 t15901)
theorem t7332_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,6,0,5,2] [] [] t7332 = true := by
  dsimp only [t7332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15901_ok]
  decide +kernel
def t7331 : CertTree := (.advance 9 11 t15900)
theorem t7331_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,6,0,0,5,2] [] [] t7331 = true := by
  dsimp only [t7331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15900_ok]
  decide +kernel
def t7330 : CertTree := (.advance 9 11 t15899)
theorem t7330_ok : checkTreeNode 12 85 7 [1,0,3,0,6,4,0,0,0,5,2] [] [] t7330 = true := by
  dsimp only [t7330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15899_ok]
  decide +kernel
def t7329 : CertTree := (.advance 9 11 t15898)
theorem t7329_ok : checkTreeNode 12 85 7 [1,0,3,6,0,4,0,0,0,5,2] [] [] t7329 = true := by
  dsimp only [t7329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15898_ok]
  decide +kernel
def t7328 : CertTree := (.conflictDup 0 2 9 11)
theorem t7328_ok : checkTreeNode 12 85 7 [1,6,3,0,0,4,0,0,0,5,2] [] [] t7328 = true := by
  decide +kernel
def t7327 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t7327_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,0,0,5,2] [6] [] t7327 = true := by
  decide +kernel
def t2866 : CertTree := (.branch false t7334 [(1,t7335),(4,t7336),(5,t7337),(7,t7338),(8,t7339),(9,t7340)])
theorem t2866_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,4,0,0,0,2] [] [] t2866 = true := by
  dsimp only [t2866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7334_ok,t7335_ok,t7336_ok,t7337_ok,t7338_ok,t7339_ok,t7340_ok]
  decide +kernel
def t2865 : CertTree := (.dual 10002 [(1667,p 0x5d74c941c89e58a41842082102),(1666,p 0x5d321081a294a)] [])
theorem t2865_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,4,0,0,0,2] [] [] t2865 = true := by
  decide +kernel
def t2864 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t2864_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,4,0,0,0,2] [5] [] t2864 = true := by
  decide +kernel
def t2863 : CertTree := (.branch false t7327 [(1,t7328),(3,t7329),(4,t7330),(6,t7331),(7,t7332),(8,t7333)])
theorem t2863_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,0,0,0,5,2] [] [] t2863 = true := by
  dsimp only [t2863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7327_ok,t7328_ok,t7329_ok,t7330_ok,t7331_ok,t7332_ok,t7333_ok]
  decide +kernel
end Pure12L85
