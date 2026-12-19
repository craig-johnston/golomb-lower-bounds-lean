import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211059 : CertTree := (.conflictDup 3 5 7 10)
theorem t211059_ok : checkTreeNode 12 85 18 [1,8,4,17,6,10,11,3,15,5,2] [] [] t211059 = true := by
  decide +kernel
def t211058 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211058_ok : checkTreeNode 12 85 18 [1,8,4,0,6,10,11,3,15,5,2] [17] [] t211058 = true := by
  decide +kernel
def t210688 : CertTree := (.branch false t211058 [(3,t211059)])
theorem t210688_ok : checkTreeNode 12 85 17 [1,8,4,0,6,10,11,3,15,5,2] [] [] t210688 = true := by
  dsimp only [t210688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211058_ok,t211059_ok]
  decide +kernel
def t209626 : CertTree := (.conflictDup 5 8 8 10)
theorem t209626_ok : checkTreeNode 12 85 16 [1,8,4,0,10,6,11,3,15,5,2] [] [] t209626 = true := by
  decide +kernel
def t209625 : CertTree := (.conflictDup 1 4 4 7)
theorem t209625_ok : checkTreeNode 12 85 16 [1,8,4,15,10,6,11,3,0,5,2] [] [] t209625 = true := by
  decide +kernel
def t209624 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209624_ok : checkTreeNode 12 85 16 [1,8,4,0,10,6,11,3,0,5,2] [15] [] t209624 = true := by
  decide +kernel
def t209623 : CertTree := (.conflictDup 1 4 8 11)
theorem t209623_ok : checkTreeNode 12 85 16 [1,8,4,10,11,6,0,3,15,5,2] [] [] t209623 = true := by
  decide +kernel
def t209622 : CertTree := (.conflictDup 3 5 5 7)
theorem t209622_ok : checkTreeNode 12 85 16 [1,8,4,10,11,6,15,3,0,5,2] [] [] t209622 = true := by
  decide +kernel
def t209621 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t209621_ok : checkTreeNode 12 85 16 [1,8,4,10,11,6,0,3,0,5,2] [15] [] t209621 = true := by
  decide +kernel
def t209620 : CertTree := (.conflictDup 5 7 8 10)
theorem t209620_ok : checkTreeNode 12 85 16 [1,9,4,0,6,12,8,3,15,5,2] [] [] t209620 = true := by
  decide +kernel
def t209619 : CertTree := (.conflictDup 0 4 4 8)
theorem t209619_ok : checkTreeNode 12 85 16 [1,9,4,15,6,12,8,3,0,5,2] [] [] t209619 = true := by
  decide +kernel
def t209618 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209618_ok : checkTreeNode 12 85 16 [1,9,4,0,6,12,8,3,0,5,2] [15] [] t209618 = true := by
  decide +kernel
def t209617 : CertTree := (.advance 4 6 t210688)
theorem t209617_ok : checkTreeNode 12 85 16 [1,8,4,0,6,10,11,3,15,5,2] [] [] t209617 = true := by
  dsimp only [t209617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210688_ok]
  decide +kernel
def t209616 : CertTree := (.conflictDup 3 5 5 7)
theorem t209616_ok : checkTreeNode 12 85 16 [1,8,4,15,6,10,11,3,0,5,2] [] [] t209616 = true := by
  decide +kernel
def t209615 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209615_ok : checkTreeNode 12 85 16 [1,8,4,0,6,10,11,3,0,5,2] [15] [] t209615 = true := by
  decide +kernel
def t205997 : CertTree := (.branch false t209624 [(3,t209625),(8,t209626)])
theorem t205997_ok : checkTreeNode 12 85 15 [1,8,4,0,10,6,11,3,0,5,2] [] [] t205997 = true := by
  dsimp only [t205997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209624_ok,t209625_ok,t209626_ok]
  decide +kernel
def t205996 : CertTree := (.conflictDup 3 5 8 11)
theorem t205996_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,0,3,14,5,2] [] [] t205996 = true := by
  decide +kernel
def t205995 : CertTree := (.conflictDup 1 4 5 8)
theorem t205995_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,14,3,0,5,2] [] [] t205995 = true := by
  decide +kernel
def t205994 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205994_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,0,3,0,5,2] [14] [] t205994 = true := by
  decide +kernel
def t205993 : CertTree := (.branch false t209621 [(6,t209622),(8,t209623)])
theorem t205993_ok : checkTreeNode 12 85 15 [1,8,4,10,11,6,0,3,0,5,2] [] [] t205993 = true := by
  dsimp only [t205993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209621_ok,t209622_ok,t209623_ok]
  decide +kernel
def t205992 : CertTree := (.branch false t209618 [(3,t209619),(8,t209620)])
theorem t205992_ok : checkTreeNode 12 85 15 [1,9,4,0,6,12,8,3,0,5,2] [] [] t205992 = true := by
  dsimp only [t205992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209618_ok,t209619_ok,t209620_ok]
  decide +kernel
def t205991 : CertTree := (.branch false t209615 [(3,t209616),(8,t209617)])
theorem t205991_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,11,3,0,5,2] [] [] t205991 = true := by
  dsimp only [t205991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209615_ok,t209616_ok,t209617_ok]
  decide +kernel
def t196286 : CertTree := (.conflictDup 4 6 8 10)
theorem t196286_ok : checkTreeNode 12 85 14 [1,11,4,0,10,8,6,3,13,5,2] [] [] t196286 = true := by
  decide +kernel
def t196285 : CertTree := (.conflictDup 2 4 5 8)
theorem t196285_ok : checkTreeNode 12 85 14 [1,11,4,13,10,8,6,3,0,5,2] [] [] t196285 = true := by
  decide +kernel
def t196284 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196284_ok : checkTreeNode 12 85 14 [1,11,4,0,10,8,6,3,0,5,2] [13] [] t196284 = true := by
  decide +kernel
def t196283 : CertTree := (.conflictDup 4 6 8 11)
theorem t196283_ok : checkTreeNode 12 85 14 [1,10,4,0,8,12,6,3,13,5,2] [] [] t196283 = true := by
  decide +kernel
def t196282 : CertTree := (.conflictDup 3 5 5 8)
theorem t196282_ok : checkTreeNode 12 85 14 [1,10,4,13,8,12,6,3,0,5,2] [] [] t196282 = true := by
  decide +kernel
def t196281 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196281_ok : checkTreeNode 12 85 14 [1,10,4,0,8,12,6,3,0,5,2] [13] [] t196281 = true := by
  decide +kernel
def t196280 : CertTree := (.conflictDup 3 5 8 11)
theorem t196280_ok : checkTreeNode 12 85 14 [1,10,4,12,8,0,6,3,13,5,2] [] [] t196280 = true := by
  decide +kernel
def t196279 : CertTree := (.conflictDup 0 4 4 7)
theorem t196279_ok : checkTreeNode 12 85 14 [1,10,4,12,8,13,6,3,0,5,2] [] [] t196279 = true := by
  decide +kernel
def t196278 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196278_ok : checkTreeNode 12 85 14 [1,10,4,12,8,0,6,3,0,5,2] [13] [] t196278 = true := by
  decide +kernel
def t196277 : CertTree := (.advance 6 8 t205997)
theorem t196277_ok : checkTreeNode 12 85 14 [1,8,4,0,10,6,11,3,0,5,2] [] [] t196277 = true := by
  dsimp only [t196277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205997_ok]
  decide +kernel
def t196276 : CertTree := (.branch false t205994 [(6,t205995),(8,t205996)])
theorem t196276_ok : checkTreeNode 12 85 14 [1,8,4,11,10,6,0,3,0,5,2] [] [] t196276 = true := by
  dsimp only [t196276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205994_ok,t205995_ok,t205996_ok]
  decide +kernel
def t196275 : CertTree := (.advance 2 4 t205993)
theorem t196275_ok : checkTreeNode 12 85 14 [1,8,4,10,11,6,0,3,0,5,2] [] [] t196275 = true := by
  dsimp only [t196275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205993_ok]
  decide +kernel
def t196274 : CertTree := (.advance 0 3 t205992)
theorem t196274_ok : checkTreeNode 12 85 14 [1,9,4,0,6,12,8,3,0,5,2] [] [] t196274 = true := by
  dsimp only [t196274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205992_ok]
  decide +kernel
def t196273 : CertTree := (.advance 6 8 t205991)
theorem t196273_ok : checkTreeNode 12 85 14 [1,8,4,0,6,10,11,3,0,5,2] [] [] t196273 = true := by
  dsimp only [t196273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205991_ok]
  decide +kernel
def t176061 : CertTree := (.branch false t196284 [(3,t196285),(8,t196286)])
theorem t176061_ok : checkTreeNode 12 85 13 [1,11,4,0,10,8,6,3,0,5,2] [] [] t176061 = true := by
  dsimp only [t176061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196284_ok,t196285_ok,t196286_ok]
  decide +kernel
def t176060 : CertTree := (.conflictDup 0 3 7 9)
theorem t176060_ok : checkTreeNode 12 85 13 [1,10,4,0,8,0,6,3,12,5,2] [] [] t176060 = true := by
  decide +kernel
def t176059 : CertTree := (.branch false t196281 [(3,t196282),(8,t196283)])
theorem t176059_ok : checkTreeNode 12 85 13 [1,10,4,0,8,12,6,3,0,5,2] [] [] t176059 = true := by
  dsimp only [t176059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196281_ok,t196282_ok,t196283_ok]
  decide +kernel
def t176058 : CertTree := (.branch false t196278 [(5,t196279),(8,t196280)])
theorem t176058_ok : checkTreeNode 12 85 13 [1,10,4,12,8,0,6,3,0,5,2] [] [] t176058 = true := by
  dsimp only [t176058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196278_ok,t196279_ok,t196280_ok]
  decide +kernel
def t176057 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176057_ok : checkTreeNode 12 85 13 [1,10,4,0,8,0,6,3,0,5,2] [12] [] t176057 = true := by
  decide +kernel
def t176056 : CertTree := (.advance 0 3 t196277)
theorem t176056_ok : checkTreeNode 12 85 13 [1,8,4,0,10,6,11,3,0,5,2] [] [] t176056 = true := by
  dsimp only [t176056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196277_ok]
  decide +kernel
def t176055 : CertTree := (.advance 0 3 t196276)
theorem t176055_ok : checkTreeNode 12 85 13 [1,8,4,11,10,6,0,3,0,5,2] [] [] t176055 = true := by
  dsimp only [t176055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196276_ok]
  decide +kernel
def t176054 : CertTree := (.advance 0 3 t196275)
theorem t176054_ok : checkTreeNode 12 85 13 [1,8,4,10,11,6,0,3,0,5,2] [] [] t176054 = true := by
  dsimp only [t176054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196275_ok]
  decide +kernel
def t176053 : CertTree := (.dual 10000 [(1333,p 0x44731458a41842082102),(667,p 0x111cc5162106)] [])
theorem t176053_ok : checkTreeNode 12 85 13 [1,9,4,0,6,0,8,3,12,5,2] [] [] t176053 = true := by
  decide +kernel
def t176052 : CertTree := (.advance 1 3 t196274)
theorem t176052_ok : checkTreeNode 12 85 13 [1,9,4,0,6,12,8,3,0,5,2] [] [] t176052 = true := by
  dsimp only [t176052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196274_ok]
  decide +kernel
def t176051 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t176051_ok : checkTreeNode 12 85 13 [1,9,4,12,6,0,8,3,0,5,2] [] [] t176051 = true := by
  decide +kernel
def t176050 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176050_ok : checkTreeNode 12 85 13 [1,9,4,0,6,0,8,3,0,5,2] [12] [] t176050 = true := by
  decide +kernel
def t176049 : CertTree := (.advance 0 3 t196273)
theorem t176049_ok : checkTreeNode 12 85 13 [1,8,4,0,6,10,11,3,0,5,2] [] [] t176049 = true := by
  dsimp only [t176049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196273_ok]
  decide +kernel
def t176048 : CertTree := (.conflictDup 5 7 8 10)
theorem t176048_ok : checkTreeNode 12 85 13 [1,0,4,6,0,9,8,3,12,5,2] [] [] t176048 = true := by
  decide +kernel
def t176047 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t176047_ok : checkTreeNode 12 85 13 [1,0,4,6,12,9,8,3,0,5,2] [] [] t176047 = true := by
  decide +kernel
def t176046 : CertTree := (.conflictDup 0 3 5 7)
theorem t176046_ok : checkTreeNode 12 85 13 [1,12,4,6,0,9,8,3,0,5,2] [] [] t176046 = true := by
  decide +kernel
def t176045 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t176045_ok : checkTreeNode 12 85 13 [1,0,4,6,0,9,8,3,0,5,2] [12] [] t176045 = true := by
  decide +kernel
def t142542 : CertTree := (.conflictDup 4 6 8 11)
theorem t142542_ok : checkTreeNode 12 85 12 [1,0,4,0,10,8,6,3,11,5,2] [] [] t142542 = true := by
  decide +kernel
def t142541 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25261a3082)] [])
theorem t142541_ok : checkTreeNode 12 85 12 [1,0,4,11,10,8,6,3,0,5,2] [] [] t142541 = true := by
  decide +kernel
def t142540 : CertTree := (.advance 0 2 t176061)
theorem t142540_ok : checkTreeNode 12 85 12 [1,11,4,0,10,8,6,3,0,5,2] [] [] t142540 = true := by
  dsimp only [t142540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176061_ok]
  decide +kernel
def t142539 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t142539_ok : checkTreeNode 12 85 12 [1,0,4,0,10,8,6,3,0,5,2] [11] [] t142539 = true := by
  decide +kernel
def t142538 : CertTree := (.conflictDup 4 6 8 11)
theorem t142538_ok : checkTreeNode 12 85 12 [1,0,4,0,8,10,6,3,11,5,2] [] [] t142538 = true := by
  decide +kernel
def t142537 : CertTree := (.conflictDup 3 5 5 8)
theorem t142537_ok : checkTreeNode 12 85 12 [1,0,4,11,8,10,6,3,0,5,2] [] [] t142537 = true := by
  decide +kernel
def t142536 : CertTree := (.conflictDup 0 3 5 7)
theorem t142536_ok : checkTreeNode 12 85 12 [1,11,4,0,8,10,6,3,0,5,2] [] [] t142536 = true := by
  decide +kernel
def t142535 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t142535_ok : checkTreeNode 12 85 12 [1,0,4,0,8,10,6,3,0,5,2] [11] [] t142535 = true := by
  decide +kernel
def t142534 : CertTree := (.branch false t176057 [(3,t176058),(5,t176059),(8,t176060)])
theorem t142534_ok : checkTreeNode 12 85 12 [1,10,4,0,8,0,6,3,0,5,2] [] [] t142534 = true := by
  dsimp only [t142534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176057_ok,t176058_ok,t176059_ok,t176060_ok]
  decide +kernel
def t142533 : CertTree := (.conflictDup 5 7 8 10)
theorem t142533_ok : checkTreeNode 12 85 12 [1,0,4,8,0,10,6,3,11,5,2] [] [] t142533 = true := by
  decide +kernel
def t142532 : CertTree := (.conflictDup 3 5 5 8)
theorem t142532_ok : checkTreeNode 12 85 12 [1,0,4,8,11,10,6,3,0,5,2] [] [] t142532 = true := by
  decide +kernel
def t142531 : CertTree := (.conflictDup 0 3 5 7)
theorem t142531_ok : checkTreeNode 12 85 12 [1,11,4,8,0,10,6,3,0,5,2] [] [] t142531 = true := by
  decide +kernel
def t142530 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142530_ok : checkTreeNode 12 85 12 [1,0,4,8,0,10,6,3,0,5,2] [11] [] t142530 = true := by
  decide +kernel
def t142529 : CertTree := (.conflictDup 1 4 7 11)
theorem t142529_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,0,3,11,5,2] [] [] t142529 = true := by
  decide +kernel
def t142528 : CertTree := (.conflictDup 0 3 6 8)
theorem t142528_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,11,3,0,5,2] [] [] t142528 = true := by
  decide +kernel
def t142527 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142527_ok : checkTreeNode 12 85 12 [1,9,4,8,11,6,0,3,0,5,2] [] [] t142527 = true := by
  decide +kernel
def t142526 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142526_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,0,3,0,5,2] [11] [] t142526 = true := by
  decide +kernel
def t142525 : CertTree := (.conflictDup 4 6 8 10)
theorem t142525_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,0,3,11,5,2] [] [] t142525 = true := by
  decide +kernel
def t142524 : CertTree := (.advance 1 3 t176056)
theorem t142524_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,11,3,0,5,2] [] [] t142524 = true := by
  dsimp only [t142524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176056_ok]
  decide +kernel
def t142523 : CertTree := (.advance 1 3 t176055)
theorem t142523_ok : checkTreeNode 12 85 12 [1,8,4,11,10,6,0,3,0,5,2] [] [] t142523 = true := by
  dsimp only [t142523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176055_ok]
  decide +kernel
def t142522 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142522_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,0,3,0,5,2] [11] [] t142522 = true := by
  decide +kernel
def t142521 : CertTree := (.conflictDup 2 4 7 9)
theorem t142521_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,0,3,11,5,2] [] [] t142521 = true := by
  decide +kernel
def t142520 : CertTree := (.conflictDup 2 4 6 8)
theorem t142520_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,11,3,0,5,2] [] [] t142520 = true := by
  decide +kernel
def t142519 : CertTree := (.advance 1 3 t176054)
theorem t142519_ok : checkTreeNode 12 85 12 [1,8,4,10,11,6,0,3,0,5,2] [] [] t142519 = true := by
  dsimp only [t142519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176054_ok]
  decide +kernel
def t142518 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142518_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,0,3,0,5,2] [11] [] t142518 = true := by
  decide +kernel
def t142517 : CertTree := (.branch false t176050 [(3,t176051),(5,t176052),(8,t176053)])
theorem t142517_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,8,3,0,5,2] [] [] t142517 = true := by
  dsimp only [t142517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176050_ok,t176051_ok,t176052_ok,t176053_ok]
  decide +kernel
def t142516 : CertTree := (.conflictDup 4 6 8 10)
theorem t142516_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,0,3,11,5,2] [] [] t142516 = true := by
  decide +kernel
def t142515 : CertTree := (.advance 1 3 t176049)
theorem t142515_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,11,3,0,5,2] [] [] t142515 = true := by
  dsimp only [t142515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176049_ok]
  decide +kernel
def t142514 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142514_ok : checkTreeNode 12 85 12 [1,8,4,11,6,10,0,3,0,5,2] [] [] t142514 = true := by
  decide +kernel
def t142513 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142513_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,0,3,0,5,2] [11] [] t142513 = true := by
  decide +kernel
def t142512 : CertTree := (.branch false t176045 [(1,t176046),(4,t176047),(8,t176048)])
theorem t142512_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,8,3,0,5,2] [] [] t142512 = true := by
  dsimp only [t142512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176045_ok,t176046_ok,t176047_ok,t176048_ok]
  decide +kernel
def t142511 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142511_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,9,3,11,5,2] [] [] t142511 = true := by
  decide +kernel
def t142510 : CertTree := (.conflictDup 3 5 5 7)
theorem t142510_ok : checkTreeNode 12 85 12 [1,0,4,6,11,8,9,3,0,5,2] [] [] t142510 = true := by
  decide +kernel
def t142509 : CertTree := (.conflictDup 0 2 6 8)
theorem t142509_ok : checkTreeNode 12 85 12 [1,11,4,6,0,8,9,3,0,5,2] [] [] t142509 = true := by
  decide +kernel
def t142508 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142508_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,9,3,0,5,2] [11] [] t142508 = true := by
  decide +kernel
def t103466 : CertTree := (.conflictDup 5 8 8 11)
theorem t103466_ok : checkTreeNode 12 85 11 [1,0,4,0,0,8,6,3,10,5,2] [] [] t103466 = true := by
  decide +kernel
def t103465 : CertTree := (.branch false t142539 [(1,t142540),(3,t142541),(8,t142542)])
theorem t103465_ok : checkTreeNode 12 85 11 [1,0,4,0,10,8,6,3,0,5,2] [] [] t103465 = true := by
  dsimp only [t103465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142539_ok,t142540_ok,t142541_ok,t142542_ok]
  decide +kernel
def t103464 : CertTree := (.conflictDup 2 4 5 7)
theorem t103464_ok : checkTreeNode 12 85 11 [1,0,4,10,0,8,6,3,0,5,2] [] [] t103464 = true := by
  decide +kernel
def t103463 : CertTree := (.conflictDup 1 3 5 7)
theorem t103463_ok : checkTreeNode 12 85 11 [1,10,4,0,0,8,6,3,0,5,2] [] [] t103463 = true := by
  decide +kernel
def t103462 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t103462_ok : checkTreeNode 12 85 11 [1,0,4,0,0,8,6,3,0,5,2] [10] [] t103462 = true := by
  decide +kernel
def t103461 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103461_ok : checkTreeNode 12 85 11 [1,0,4,0,8,0,6,3,10,5,2] [] [] t103461 = true := by
  decide +kernel
def t103460 : CertTree := (.branch false t142535 [(1,t142536),(3,t142537),(8,t142538)])
theorem t103460_ok : checkTreeNode 12 85 11 [1,0,4,0,8,10,6,3,0,5,2] [] [] t103460 = true := by
  dsimp only [t103460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142535_ok,t142536_ok,t142537_ok,t142538_ok]
  decide +kernel
def t103459 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t103459_ok : checkTreeNode 12 85 11 [1,0,4,10,8,0,6,3,0,5,2] [] [] t103459 = true := by
  decide +kernel
def t103458 : CertTree := (.advance 0 2 t142534)
theorem t103458_ok : checkTreeNode 12 85 11 [1,10,4,0,8,0,6,3,0,5,2] [] [] t103458 = true := by
  dsimp only [t103458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142534_ok]
  decide +kernel
def t103457 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103457_ok : checkTreeNode 12 85 11 [1,0,4,0,8,0,6,3,0,5,2] [10] [] t103457 = true := by
  decide +kernel
def t103456 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103456_ok : checkTreeNode 12 85 11 [1,0,4,8,0,0,6,3,10,5,2] [] [] t103456 = true := by
  decide +kernel
def t103455 : CertTree := (.branch false t142530 [(1,t142531),(4,t142532),(8,t142533)])
theorem t103455_ok : checkTreeNode 12 85 11 [1,0,4,8,0,10,6,3,0,5,2] [] [] t103455 = true := by
  dsimp only [t103455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142530_ok,t142531_ok,t142532_ok,t142533_ok]
  decide +kernel
def t103454 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xa1082)] [])
theorem t103454_ok : checkTreeNode 12 85 11 [1,0,4,8,10,0,6,3,0,5,2] [] [] t103454 = true := by
  decide +kernel
def t103453 : CertTree := (.dual 10003 [(1429,p 0x172d281293913462902946),(2857,p 0x1a294a)] [])
theorem t103453_ok : checkTreeNode 12 85 11 [1,10,4,8,0,0,6,3,0,5,2] [] [] t103453 = true := by
  decide +kernel
def t103452 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103452_ok : checkTreeNode 12 85 11 [1,0,4,8,0,0,6,3,0,5,2] [10] [] t103452 = true := by
  decide +kernel
def t103451 : CertTree := (.conflictDup 5 8 8 11)
theorem t103451_ok : checkTreeNode 12 85 11 [1,0,4,0,9,6,8,3,10,5,2] [] [] t103451 = true := by
  decide +kernel
def t103450 : CertTree := (.conflictDup 2 4 5 7)
theorem t103450_ok : checkTreeNode 12 85 11 [1,0,4,10,9,6,8,3,0,5,2] [] [] t103450 = true := by
  decide +kernel
def t103449 : CertTree := (.conflictDup 0 2 6 8)
theorem t103449_ok : checkTreeNode 12 85 11 [1,10,4,0,9,6,8,3,0,5,2] [] [] t103449 = true := by
  decide +kernel
def t103448 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103448_ok : checkTreeNode 12 85 11 [1,0,4,0,9,6,8,3,0,5,2] [10] [] t103448 = true := by
  decide +kernel
def t103447 : CertTree := (.conflictDup 5 8 8 11)
theorem t103447_ok : checkTreeNode 12 85 11 [1,0,4,9,0,6,8,3,10,5,2] [] [] t103447 = true := by
  decide +kernel
def t103446 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t103446_ok : checkTreeNode 12 85 11 [1,0,4,9,10,6,8,3,0,5,2] [] [] t103446 = true := by
  decide +kernel
def t103445 : CertTree := (.conflictDup 0 2 6 8)
theorem t103445_ok : checkTreeNode 12 85 11 [1,10,4,9,0,6,8,3,0,5,2] [] [] t103445 = true := by
  decide +kernel
def t103444 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103444_ok : checkTreeNode 12 85 11 [1,0,4,9,0,6,8,3,0,5,2] [10] [] t103444 = true := by
  decide +kernel
def t103443 : CertTree := (.conflictDup 5 7 8 10)
theorem t103443_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,9,3,10,5,2] [] [] t103443 = true := by
  decide +kernel
def t103442 : CertTree := (.conflictDup 3 5 5 8)
theorem t103442_ok : checkTreeNode 12 85 11 [1,0,4,10,8,6,9,3,0,5,2] [] [] t103442 = true := by
  decide +kernel
def t103441 : CertTree := (.conflictDup 0 3 5 7)
theorem t103441_ok : checkTreeNode 12 85 11 [1,10,4,0,8,6,9,3,0,5,2] [] [] t103441 = true := by
  decide +kernel
def t103440 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103440_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,9,3,0,5,2] [10] [] t103440 = true := by
  decide +kernel
def t103439 : CertTree := (.branch false t142526 [(4,t142527),(6,t142528),(8,t142529)])
theorem t103439_ok : checkTreeNode 12 85 11 [1,9,4,8,0,6,0,3,0,5,2] [] [] t103439 = true := by
  dsimp only [t103439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142526_ok,t142527_ok,t142528_ok,t142529_ok]
  decide +kernel
def t103438 : CertTree := (.conflictDup 0 3 7 9)
theorem t103438_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,0,3,10,5,2] [] [] t103438 = true := by
  decide +kernel
def t103437 : CertTree := (.conflictDup 0 3 6 8)
theorem t103437_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,10,3,0,5,2] [] [] t103437 = true := by
  decide +kernel
def t103436 : CertTree := (.branch false t142522 [(3,t142523),(6,t142524),(8,t142525)])
theorem t103436_ok : checkTreeNode 12 85 11 [1,8,4,0,10,6,0,3,0,5,2] [] [] t103436 = true := by
  dsimp only [t103436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142522_ok,t142523_ok,t142524_ok,t142525_ok]
  decide +kernel
def t103435 : CertTree := (.branch false t142518 [(4,t142519),(6,t142520),(8,t142521)])
theorem t103435_ok : checkTreeNode 12 85 11 [1,8,4,10,0,6,0,3,0,5,2] [] [] t103435 = true := by
  dsimp only [t103435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142518_ok,t142519_ok,t142520_ok,t142521_ok]
  decide +kernel
def t103434 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103434_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,0,3,0,5,2] [10] [] t103434 = true := by
  decide +kernel
def t103433 : CertTree := (.conflictDup 5 7 8 11)
theorem t103433_ok : checkTreeNode 12 85 11 [1,0,4,0,6,9,8,3,10,5,2] [] [] t103433 = true := by
  decide +kernel
def t103432 : CertTree := (.conflictDup 2 5 5 8)
theorem t103432_ok : checkTreeNode 12 85 11 [1,0,4,10,6,9,8,3,0,5,2] [] [] t103432 = true := by
  decide +kernel
def t103431 : CertTree := (.conflictDup 0 2 6 8)
theorem t103431_ok : checkTreeNode 12 85 11 [1,10,4,0,6,9,8,3,0,5,2] [] [] t103431 = true := by
  decide +kernel
def t103430 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103430_ok : checkTreeNode 12 85 11 [1,0,4,0,6,9,8,3,0,5,2] [10] [] t103430 = true := by
  decide +kernel
def t103429 : CertTree := (.advance 6 8 t142517)
theorem t103429_ok : checkTreeNode 12 85 11 [1,9,4,0,6,0,8,3,0,5,2] [] [] t103429 = true := by
  dsimp only [t103429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142517_ok]
  decide +kernel
def t103428 : CertTree := (.conflictDup 5 7 8 11)
theorem t103428_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,9,3,10,5,2] [] [] t103428 = true := by
  decide +kernel
def t103427 : CertTree := (.conflictDup 2 5 5 8)
theorem t103427_ok : checkTreeNode 12 85 11 [1,0,4,10,6,8,9,3,0,5,2] [] [] t103427 = true := by
  decide +kernel
def t103426 : CertTree := (.conflictDup 1 3 4 6)
theorem t103426_ok : checkTreeNode 12 85 11 [1,10,4,0,6,8,9,3,0,5,2] [] [] t103426 = true := by
  decide +kernel
def t103425 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103425_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,9,3,0,5,2] [10] [] t103425 = true := by
  decide +kernel
def t103424 : CertTree := (.conflictDup 0 3 7 9)
theorem t103424_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,0,3,10,5,2] [] [] t103424 = true := by
  decide +kernel
def t103423 : CertTree := (.conflictDup 0 3 6 8)
theorem t103423_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,10,3,0,5,2] [] [] t103423 = true := by
  decide +kernel
def t103422 : CertTree := (.branch false t142513 [(3,t142514),(6,t142515),(8,t142516)])
theorem t103422_ok : checkTreeNode 12 85 11 [1,8,4,0,6,10,0,3,0,5,2] [] [] t103422 = true := by
  dsimp only [t103422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142513_ok,t142514_ok,t142515_ok,t142516_ok]
  decide +kernel
def t103421 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t103421_ok : checkTreeNode 12 85 11 [1,8,4,10,6,0,0,3,0,5,2] [] [] t103421 = true := by
  decide +kernel
def t103420 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103420_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,0,3,0,5,2] [10] [] t103420 = true := by
  decide +kernel
def t103419 : CertTree := (.advance 6 8 t142512)
theorem t103419_ok : checkTreeNode 12 85 11 [1,0,4,6,0,9,8,3,0,5,2] [] [] t103419 = true := by
  dsimp only [t103419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142512_ok]
  decide +kernel
def t103418 : CertTree := (.branch false t142508 [(1,t142509),(4,t142510),(8,t142511)])
theorem t103418_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,9,3,0,5,2] [] [] t103418 = true := by
  dsimp only [t103418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142508_ok,t142509_ok,t142510_ok,t142511_ok]
  decide +kernel
def t65459 : CertTree := (.branch false t103462 [(1,t103463),(3,t103464),(4,t103465),(8,t103466)])
theorem t65459_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,6,3,0,5,2] [] [] t65459 = true := by
  dsimp only [t65459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103462_ok,t103463_ok,t103464_ok,t103465_ok,t103466_ok]
  decide +kernel
def t65458 : CertTree := (.branch false t103457 [(1,t103458),(3,t103459),(5,t103460),(8,t103461)])
theorem t65458_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,6,3,0,5,2] [] [] t65458 = true := by
  dsimp only [t65458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103457_ok,t103458_ok,t103459_ok,t103460_ok,t103461_ok]
  decide +kernel
def t65457 : CertTree := (.branch false t103452 [(1,t103453),(4,t103454),(5,t103455),(8,t103456)])
theorem t65457_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,6,3,0,5,2] [] [] t65457 = true := by
  dsimp only [t65457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103452_ok,t103453_ok,t103454_ok,t103455_ok,t103456_ok]
  decide +kernel
def t65456 : CertTree := (.conflictDup 5 7 8 10)
theorem t65456_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,3,9,5,2] [] [] t65456 = true := by
  decide +kernel
def t65455 : CertTree := (.branch false t103448 [(1,t103449),(3,t103450),(8,t103451)])
theorem t65455_ok : checkTreeNode 12 85 10 [1,0,4,0,9,6,8,3,0,5,2] [] [] t65455 = true := by
  dsimp only [t65455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103448_ok,t103449_ok,t103450_ok,t103451_ok]
  decide +kernel
def t65454 : CertTree := (.branch false t103444 [(1,t103445),(4,t103446),(8,t103447)])
theorem t65454_ok : checkTreeNode 12 85 10 [1,0,4,9,0,6,8,3,0,5,2] [] [] t65454 = true := by
  dsimp only [t65454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103444_ok,t103445_ok,t103446_ok,t103447_ok]
  decide +kernel
def t65453 : CertTree := (.conflictDup 0 3 5 7)
theorem t65453_ok : checkTreeNode 12 85 10 [1,9,4,0,0,6,8,3,0,5,2] [] [] t65453 = true := by
  decide +kernel
def t65452 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65452_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,3,0,5,2] [9] [] t65452 = true := by
  decide +kernel
def t65451 : CertTree := (.conflictDup 4 6 8 10)
theorem t65451_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,3,9,5,2] [] [] t65451 = true := by
  decide +kernel
def t65450 : CertTree := (.branch false t103440 [(1,t103441),(3,t103442),(8,t103443)])
theorem t65450_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,9,3,0,5,2] [] [] t65450 = true := by
  dsimp only [t65450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103440_ok,t103441_ok,t103442_ok,t103443_ok]
  decide +kernel
def t65449 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65449_ok : checkTreeNode 12 85 10 [1,0,4,9,8,6,0,3,0,5,2] [] [] t65449 = true := by
  decide +kernel
def t65448 : CertTree := (.conflictDup 0 3 4 6)
theorem t65448_ok : checkTreeNode 12 85 10 [1,9,4,0,8,6,0,3,0,5,2] [] [] t65448 = true := by
  decide +kernel
def t65447 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65447_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,3,0,5,2] [9] [] t65447 = true := by
  decide +kernel
def t65446 : CertTree := (.conflictDup 2 4 7 9)
theorem t65446_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,0,3,9,5,2] [] [] t65446 = true := by
  decide +kernel
def t65445 : CertTree := (.conflictDup 2 4 6 8)
theorem t65445_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,9,3,0,5,2] [] [] t65445 = true := by
  decide +kernel
def t65444 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65444_ok : checkTreeNode 12 85 10 [1,0,4,8,9,6,0,3,0,5,2] [] [] t65444 = true := by
  decide +kernel
def t65443 : CertTree := (.advance 0 2 t103439)
theorem t65443_ok : checkTreeNode 12 85 10 [1,9,4,8,0,6,0,3,0,5,2] [] [] t65443 = true := by
  dsimp only [t65443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103439_ok]
  decide +kernel
def t65442 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65442_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,0,3,0,5,2] [9] [] t65442 = true := by
  decide +kernel
def t65441 : CertTree := (.branch false t103434 [(3,t103435),(4,t103436),(6,t103437),(8,t103438)])
theorem t65441_ok : checkTreeNode 12 85 10 [1,8,4,0,0,6,0,3,0,5,2] [] [] t65441 = true := by
  dsimp only [t65441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103434_ok,t103435_ok,t103436_ok,t103437_ok,t103438_ok]
  decide +kernel
def t65440 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65440_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,3,9,5,2] [] [] t65440 = true := by
  decide +kernel
def t65439 : CertTree := (.branch false t103430 [(1,t103431),(3,t103432),(8,t103433)])
theorem t65439_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,8,3,0,5,2] [] [] t65439 = true := by
  dsimp only [t65439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103430_ok,t103431_ok,t103432_ok,t103433_ok]
  decide +kernel
def t65438 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65438_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,8,3,0,5,2] [] [] t65438 = true := by
  decide +kernel
def t65437 : CertTree := (.advance 0 2 t103429)
theorem t65437_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,8,3,0,5,2] [] [] t65437 = true := by
  dsimp only [t65437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103429_ok]
  decide +kernel
def t65436 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65436_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,3,0,5,2] [9] [] t65436 = true := by
  decide +kernel
def t65435 : CertTree := (.conflictDup 4 6 8 10)
theorem t65435_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,3,9,5,2] [] [] t65435 = true := by
  decide +kernel
def t65434 : CertTree := (.branch false t103425 [(1,t103426),(3,t103427),(8,t103428)])
theorem t65434_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,9,3,0,5,2] [] [] t65434 = true := by
  dsimp only [t65434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103425_ok,t103426_ok,t103427_ok,t103428_ok]
  decide +kernel
def t65433 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65433_ok : checkTreeNode 12 85 10 [1,0,4,9,6,8,0,3,0,5,2] [] [] t65433 = true := by
  decide +kernel
def t65432 : CertTree := (.conflictDup 0 3 4 6)
theorem t65432_ok : checkTreeNode 12 85 10 [1,9,4,0,6,8,0,3,0,5,2] [] [] t65432 = true := by
  decide +kernel
def t65431 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65431_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,3,0,5,2] [9] [] t65431 = true := by
  decide +kernel
def t65430 : CertTree := (.branch false t103420 [(3,t103421),(5,t103422),(6,t103423),(8,t103424)])
theorem t65430_ok : checkTreeNode 12 85 10 [1,8,4,0,6,0,0,3,0,5,2] [] [] t65430 = true := by
  dsimp only [t65430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103420_ok,t103421_ok,t103422_ok,t103423_ok,t103424_ok]
  decide +kernel
def t65429 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65429_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,8,3,9,5,2] [] [] t65429 = true := by
  decide +kernel
def t65428 : CertTree := (.advance 2 4 t103419)
theorem t65428_ok : checkTreeNode 12 85 10 [1,0,4,6,0,9,8,3,0,5,2] [] [] t65428 = true := by
  dsimp only [t65428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103419_ok]
  decide +kernel
def t65427 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65427_ok : checkTreeNode 12 85 10 [1,0,4,6,9,0,8,3,0,5,2] [] [] t65427 = true := by
  decide +kernel
def t65426 : CertTree := (.conflictDup 0 2 2 4)
theorem t65426_ok : checkTreeNode 12 85 10 [1,9,4,6,0,0,8,3,0,5,2] [] [] t65426 = true := by
  decide +kernel
def t65425 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65425_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,8,3,0,5,2] [9] [] t65425 = true := by
  decide +kernel
def t65424 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65424_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,0,3,9,5,2] [] [] t65424 = true := by
  decide +kernel
def t65423 : CertTree := (.advance 2 4 t103418)
theorem t65423_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,9,3,0,5,2] [] [] t65423 = true := by
  dsimp only [t65423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103418_ok]
  decide +kernel
def t65422 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65422_ok : checkTreeNode 12 85 10 [1,0,4,6,9,8,0,3,0,5,2] [] [] t65422 = true := by
  decide +kernel
def t65421 : CertTree := (.conflictDup 0 2 2 4)
theorem t65421_ok : checkTreeNode 12 85 10 [1,9,4,6,0,8,0,3,0,5,2] [] [] t65421 = true := by
  decide +kernel
def t65420 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65420_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,0,3,0,5,2] [9] [] t65420 = true := by
  decide +kernel
def t35118 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t35118_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,3,8,5,2] [] [] t35118 = true := by
  decide +kernel
def t35117 : CertTree := (.advance 6 8 t65459)
theorem t35117_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,6,3,0,5,2] [] [] t35117 = true := by
  dsimp only [t35117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65459_ok]
  decide +kernel
def t35116 : CertTree := (.advance 6 8 t65458)
theorem t35116_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,6,3,0,5,2] [] [] t35116 = true := by
  dsimp only [t35116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65458_ok]
  decide +kernel
def t35115 : CertTree := (.advance 6 8 t65457)
theorem t35115_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,6,3,0,5,2] [] [] t35115 = true := by
  dsimp only [t35115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65457_ok]
  decide +kernel
def t35114 : CertTree := (.conflictDup 0 2 6 8)
theorem t35114_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,6,3,0,5,2] [] [] t35114 = true := by
  decide +kernel
def t35113 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t35113_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,3,0,5,2] [8] [] t35113 = true := by
  decide +kernel
def t35112 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t35112_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,3,8,5,2] [] [] t35112 = true := by
  decide +kernel
def t35111 : CertTree := (.branch false t65452 [(1,t65453),(3,t65454),(4,t65455),(8,t65456)])
theorem t35111_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,8,3,0,5,2] [] [] t35111 = true := by
  dsimp only [t35111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65452_ok,t65453_ok,t65454_ok,t65455_ok,t65456_ok]
  decide +kernel
def t35110 : CertTree := (.branch false t65447 [(1,t65448),(3,t65449),(6,t65450),(8,t65451)])
theorem t35110_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,0,3,0,5,2] [] [] t35110 = true := by
  dsimp only [t35110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65447_ok,t65448_ok,t65449_ok,t65450_ok,t65451_ok]
  decide +kernel
def t35109 : CertTree := (.branch false t65442 [(1,t65443),(4,t65444),(6,t65445),(8,t65446)])
theorem t35109_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,0,3,0,5,2] [] [] t35109 = true := by
  dsimp only [t35109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65442_ok,t65443_ok,t65444_ok,t65445_ok,t65446_ok]
  decide +kernel
def t35108 : CertTree := (.advance 0 2 t65441)
theorem t35108_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,0,3,0,5,2] [] [] t35108 = true := by
  dsimp only [t35108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65441_ok]
  decide +kernel
def t35107 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t35107_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,3,0,5,2] [8] [] t35107 = true := by
  decide +kernel
def t35106 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t35106_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,3,8,5,2] [] [] t35106 = true := by
  decide +kernel
def t35105 : CertTree := (.branch false t65436 [(1,t65437),(3,t65438),(5,t65439),(8,t65440)])
theorem t35105_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,8,3,0,5,2] [] [] t35105 = true := by
  dsimp only [t35105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65436_ok,t65437_ok,t65438_ok,t65439_ok,t65440_ok]
  decide +kernel
def t35104 : CertTree := (.branch false t65431 [(1,t65432),(3,t65433),(6,t65434),(8,t65435)])
theorem t35104_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,0,3,0,5,2] [] [] t35104 = true := by
  dsimp only [t35104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65431_ok,t65432_ok,t65433_ok,t65434_ok,t65435_ok]
  decide +kernel
def t35103 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35103_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,0,3,0,5,2] [] [] t35103 = true := by
  decide +kernel
def t35102 : CertTree := (.advance 0 2 t65430)
theorem t35102_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,0,3,0,5,2] [] [] t35102 = true := by
  dsimp only [t35102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65430_ok]
  decide +kernel
def t35101 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t35101_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,3,0,5,2] [8] [] t35101 = true := by
  decide +kernel
def t35100 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t35100_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,0,3,8,5,2] [] [] t35100 = true := by
  decide +kernel
def t35099 : CertTree := (.branch false t65425 [(1,t65426),(4,t65427),(5,t65428),(8,t65429)])
theorem t35099_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,8,3,0,5,2] [] [] t35099 = true := by
  dsimp only [t35099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65425_ok,t65426_ok,t65427_ok,t65428_ok,t65429_ok]
  decide +kernel
def t35098 : CertTree := (.branch false t65420 [(1,t65421),(4,t65422),(6,t65423),(8,t65424)])
theorem t35098_ok : checkTreeNode 12 85 9 [1,0,4,6,0,8,0,3,0,5,2] [] [] t35098 = true := by
  dsimp only [t35098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65420_ok,t65421_ok,t65422_ok,t65423_ok,t65424_ok]
  decide +kernel
def t35097 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35097_ok : checkTreeNode 12 85 9 [1,0,4,6,8,0,0,3,0,5,2] [] [] t35097 = true := by
  decide +kernel
def t35096 : CertTree := (.dual 10003 [(1429,p 0x2e5a504d13c62902946),(1428,p 0x79a294a)] [])
theorem t35096_ok : checkTreeNode 12 85 9 [1,8,4,6,0,0,0,3,0,5,2] [] [] t35096 = true := by
  decide +kernel
def t35095 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t35095_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,0,3,0,5,2] [8] [] t35095 = true := by
  decide +kernel
def t17765 : CertTree := (.branch false t35113 [(1,t35114),(3,t35115),(4,t35116),(5,t35117),(8,t35118)])
theorem t17765_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,3,0,5,2] [] [] t17765 = true := by
  dsimp only [t17765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35113_ok,t35114_ok,t35115_ok,t35116_ok,t35117_ok,t35118_ok]
  decide +kernel
def t17764 : CertTree := (.branch false t35107 [(1,t35108),(3,t35109),(4,t35110),(6,t35111),(8,t35112)])
theorem t17764_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,3,0,5,2] [] [] t17764 = true := by
  dsimp only [t17764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35107_ok,t35108_ok,t35109_ok,t35110_ok,t35111_ok,t35112_ok]
  decide +kernel
def t17763 : CertTree := (.branch false t35101 [(1,t35102),(3,t35103),(5,t35104),(6,t35105),(8,t35106)])
theorem t17763_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,3,0,5,2] [] [] t17763 = true := by
  dsimp only [t17763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35101_ok,t35102_ok,t35103_ok,t35104_ok,t35105_ok,t35106_ok]
  decide +kernel
def t17762 : CertTree := (.branch false t35095 [(1,t35096),(4,t35097),(5,t35098),(6,t35099),(8,t35100)])
theorem t17762_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,0,3,0,5,2] [] [] t17762 = true := by
  dsimp only [t17762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35095_ok,t35096_ok,t35097_ok,t35098_ok,t35099_ok,t35100_ok]
  decide +kernel
def t8280 : CertTree := (.dual 10001 [(263,p 0x5d344f1883162882),(790,p 0x4d13cd1483122082),(789,p 0x113cd14840e1882)] [])
theorem t8280_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,3,6,5,2] [] [] t8280 = true := by
  decide +kernel
def t8279 : CertTree := (.advance 9 11 t17765)
theorem t8279_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,6,3,0,5,2] [] [] t8279 = true := by
  dsimp only [t8279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17765_ok]
  decide +kernel
def t8278 : CertTree := (.advance 9 11 t17764)
theorem t8278_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,0,3,0,5,2] [] [] t8278 = true := by
  dsimp only [t8278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17764_ok]
  decide +kernel
def t8277 : CertTree := (.advance 9 11 t17763)
theorem t8277_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,0,3,0,5,2] [] [] t8277 = true := by
  dsimp only [t8277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17763_ok]
  decide +kernel
def t8276 : CertTree := (.advance 9 11 t17762)
theorem t8276_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,0,3,0,5,2] [] [] t8276 = true := by
  dsimp only [t8276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17762_ok]
  decide +kernel
def t8275 : CertTree := (.conflictDup 0 2 9 11)
theorem t8275_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,0,3,0,5,2] [] [] t8275 = true := by
  decide +kernel
def t8274 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t8274_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,3,0,5,2] [6] [] t8274 = true := by
  decide +kernel
def t3133 : CertTree := (.dual 48 [(2,p 0xbae5a505d34472906962882),(1,p 0xbae5a504d13c62905922082),(2,p 0xbae5a504513c62904922082),(3,p 0x2e5a5244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t3133_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,3,0,0,2] [5] [] t3133 = true := by
  decide +kernel
def t3132 : CertTree := (.branch false t8274 [(1,t8275),(3,t8276),(4,t8277),(5,t8278),(6,t8279),(8,t8280)])
theorem t3132_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,3,0,5,2] [] [] t3132 = true := by
  dsimp only [t3132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8274_ok,t8275_ok,t8276_ok,t8277_ok,t8278_ok,t8279_ok,t8280_ok]
  decide +kernel
end Pure12L85
