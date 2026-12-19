import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207804 : CertTree := (.conflictDup 4 7 8 11)
theorem t207804_ok : checkTreeNode 12 85 15 [2,3,8,0,1,14,7,9,12,6,4] [] [] t207804 = true := by
  decide +kernel
def t207803 : CertTree := (.conflictDup 2 4 8 11)
theorem t207803_ok : checkTreeNode 12 85 15 [2,3,8,14,1,0,7,9,12,6,4] [] [] t207803 = true := by
  decide +kernel
def t207802 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207802_ok : checkTreeNode 12 85 15 [2,3,8,0,1,0,7,9,12,6,4] [14] [] t207802 = true := by
  decide +kernel
def t201152 : CertTree := (.conflictDup 5 7 8 10)
theorem t201152_ok : checkTreeNode 12 85 14 [2,3,12,0,1,8,11,7,13,6,4] [] [] t201152 = true := by
  decide +kernel
def t201151 : CertTree := (.conflictDup 2 5 5 8)
theorem t201151_ok : checkTreeNode 12 85 14 [2,3,12,13,1,8,11,7,0,6,4] [] [] t201151 = true := by
  decide +kernel
def t201150 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201150_ok : checkTreeNode 12 85 14 [2,3,12,0,1,8,11,7,0,6,4] [13] [] t201150 = true := by
  decide +kernel
def t201149 : CertTree := (.conflictDup 4 7 8 11)
theorem t201149_ok : checkTreeNode 12 85 14 [2,3,11,0,1,8,13,7,12,6,4] [] [] t201149 = true := by
  decide +kernel
def t201148 : CertTree := (.conflictDup 3 6 8 11)
theorem t201148_ok : checkTreeNode 12 85 14 [2,3,11,13,1,8,0,7,12,6,4] [] [] t201148 = true := by
  decide +kernel
def t201147 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201147_ok : checkTreeNode 12 85 14 [2,3,11,0,1,8,0,7,12,6,4] [13] [] t201147 = true := by
  decide +kernel
def t201146 : CertTree := (.conflictDup 6 8 8 10)
theorem t201146_ok : checkTreeNode 12 85 14 [2,3,11,0,1,8,12,7,13,6,4] [] [] t201146 = true := by
  decide +kernel
def t201145 : CertTree := (.conflictDup 1 4 5 8)
theorem t201145_ok : checkTreeNode 12 85 14 [2,3,11,13,1,8,12,7,0,6,4] [] [] t201145 = true := by
  decide +kernel
def t201144 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201144_ok : checkTreeNode 12 85 14 [2,3,11,0,1,8,12,7,0,6,4] [13] [] t201144 = true := by
  decide +kernel
def t201143 : CertTree := (.branch false t207802 [(3,t207803),(5,t207804)])
theorem t201143_ok : checkTreeNode 12 85 14 [2,3,8,0,1,0,7,9,12,6,4] [] [] t201143 = true := by
  dsimp only [t201143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207802_ok,t207803_ok,t207804_ok]
  decide +kernel
def t201142 : CertTree := (.conflictDup 4 7 8 10)
theorem t201142_ok : checkTreeNode 12 85 14 [2,3,12,0,1,7,11,9,13,6,4] [] [] t201142 = true := by
  decide +kernel
def t201141 : CertTree := (.conflictDup 1 4 4 8)
theorem t201141_ok : checkTreeNode 12 85 14 [2,3,12,13,1,7,11,9,0,6,4] [] [] t201141 = true := by
  decide +kernel
def t201140 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201140_ok : checkTreeNode 12 85 14 [2,3,12,0,1,7,11,9,0,6,4] [13] [] t201140 = true := by
  decide +kernel
def t201139 : CertTree := (.conflictDup 6 8 8 11)
theorem t201139_ok : checkTreeNode 12 85 14 [2,3,11,0,1,7,13,9,12,6,4] [] [] t201139 = true := by
  decide +kernel
def t201138 : CertTree := (.conflictDup 1 4 7 10)
theorem t201138_ok : checkTreeNode 12 85 14 [2,3,11,13,1,7,0,9,12,6,4] [] [] t201138 = true := by
  decide +kernel
def t201137 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201137_ok : checkTreeNode 12 85 14 [2,3,11,0,1,7,0,9,12,6,4] [13] [] t201137 = true := by
  decide +kernel
def t201136 : CertTree := (.conflictDup 5 7 8 10)
theorem t201136_ok : checkTreeNode 12 85 14 [2,3,11,0,1,7,12,9,13,6,4] [] [] t201136 = true := by
  decide +kernel
def t201135 : CertTree := (.conflictDup 3 6 6 8)
theorem t201135_ok : checkTreeNode 12 85 14 [2,3,11,13,1,7,12,9,0,6,4] [] [] t201135 = true := by
  decide +kernel
def t201134 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201134_ok : checkTreeNode 12 85 14 [2,3,11,0,1,7,12,9,0,6,4] [13] [] t201134 = true := by
  decide +kernel
def t185485 : CertTree := (.conflictDup 4 7 8 11)
theorem t185485_ok : checkTreeNode 12 85 13 [2,3,0,0,1,8,12,7,11,6,4] [] [] t185485 = true := by
  decide +kernel
def t185484 : CertTree := (.conflictDup 3 6 8 11)
theorem t185484_ok : checkTreeNode 12 85 13 [2,3,0,12,1,8,0,7,11,6,4] [] [] t185484 = true := by
  decide +kernel
def t185483 : CertTree := (.conflictDup 0 3 8 10)
theorem t185483_ok : checkTreeNode 12 85 13 [2,3,12,0,1,8,0,7,11,6,4] [] [] t185483 = true := by
  decide +kernel
def t185482 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185482_ok : checkTreeNode 12 85 13 [2,3,0,0,1,8,0,7,11,6,4] [12] [] t185482 = true := by
  decide +kernel
def t185481 : CertTree := (.conflictDup 6 8 8 10)
theorem t185481_ok : checkTreeNode 12 85 13 [2,3,0,0,1,8,11,7,12,6,4] [] [] t185481 = true := by
  decide +kernel
def t185480 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t185480_ok : checkTreeNode 12 85 13 [2,3,0,12,1,8,11,7,0,6,4] [] [] t185480 = true := by
  decide +kernel
def t185479 : CertTree := (.branch false t201150 [(3,t201151),(8,t201152)])
theorem t185479_ok : checkTreeNode 12 85 13 [2,3,12,0,1,8,11,7,0,6,4] [] [] t185479 = true := by
  dsimp only [t185479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201150_ok,t201151_ok,t201152_ok]
  decide +kernel
def t185478 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185478_ok : checkTreeNode 12 85 13 [2,3,0,0,1,8,11,7,0,6,4] [12] [] t185478 = true := by
  decide +kernel
def t185477 : CertTree := (.branch false t201147 [(3,t201148),(6,t201149)])
theorem t185477_ok : checkTreeNode 12 85 13 [2,3,11,0,1,8,0,7,12,6,4] [] [] t185477 = true := by
  dsimp only [t185477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201147_ok,t201148_ok,t201149_ok]
  decide +kernel
def t185476 : CertTree := (.branch false t201144 [(3,t201145),(8,t201146)])
theorem t185476_ok : checkTreeNode 12 85 13 [2,3,11,0,1,8,12,7,0,6,4] [] [] t185476 = true := by
  dsimp only [t185476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201144_ok,t201145_ok,t201146_ok]
  decide +kernel
def t185475 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185475_ok : checkTreeNode 12 85 13 [2,3,11,12,1,8,0,7,0,6,4] [] [] t185475 = true := by
  decide +kernel
def t185474 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185474_ok : checkTreeNode 12 85 13 [2,3,11,0,1,8,0,7,0,6,4] [12] [] t185474 = true := by
  decide +kernel
def t185473 : CertTree := (.conflictDup 6 8 8 11)
theorem t185473_ok : checkTreeNode 12 85 13 [2,3,8,0,1,0,7,12,9,6,4] [] [] t185473 = true := by
  decide +kernel
def t185472 : CertTree := (.conflictDup 5 7 8 11)
theorem t185472_ok : checkTreeNode 12 85 13 [2,3,8,0,1,12,7,0,9,6,4] [] [] t185472 = true := by
  decide +kernel
def t185471 : CertTree := (.conflictDup 0 3 3 5)
theorem t185471_ok : checkTreeNode 12 85 13 [2,3,8,12,1,0,7,0,9,6,4] [] [] t185471 = true := by
  decide +kernel
def t185470 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t185470_ok : checkTreeNode 12 85 13 [2,3,8,0,1,0,7,0,9,6,4] [12] [] t185470 = true := by
  decide +kernel
def t185469 : CertTree := (.advance 0 3 t201143)
theorem t185469_ok : checkTreeNode 12 85 13 [2,3,8,0,1,0,7,9,12,6,4] [] [] t185469 = true := by
  dsimp only [t185469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201143_ok]
  decide +kernel
def t185468 : CertTree := (.conflictDup 0 3 4 6)
theorem t185468_ok : checkTreeNode 12 85 13 [2,3,8,0,1,12,7,9,0,6,4] [] [] t185468 = true := by
  decide +kernel
def t185467 : CertTree := (.conflictDup 0 3 3 5)
theorem t185467_ok : checkTreeNode 12 85 13 [2,3,8,12,1,0,7,9,0,6,4] [] [] t185467 = true := by
  decide +kernel
def t185466 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185466_ok : checkTreeNode 12 85 13 [2,3,8,0,1,0,7,9,0,6,4] [12] [] t185466 = true := by
  decide +kernel
def t185465 : CertTree := (.conflictDup 6 8 8 11)
theorem t185465_ok : checkTreeNode 12 85 13 [2,3,0,0,1,7,12,9,11,6,4] [] [] t185465 = true := by
  decide +kernel
def t185464 : CertTree := (.conflictDup 3 6 7 9)
theorem t185464_ok : checkTreeNode 12 85 13 [2,3,0,12,1,7,0,9,11,6,4] [] [] t185464 = true := by
  decide +kernel
def t185463 : CertTree := (.conflictDup 0 3 8 10)
theorem t185463_ok : checkTreeNode 12 85 13 [2,3,12,0,1,7,0,9,11,6,4] [] [] t185463 = true := by
  decide +kernel
def t185462 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185462_ok : checkTreeNode 12 85 13 [2,3,0,0,1,7,0,9,11,6,4] [12] [] t185462 = true := by
  decide +kernel
def t185461 : CertTree := (.conflictDup 5 7 8 10)
theorem t185461_ok : checkTreeNode 12 85 13 [2,3,0,0,1,7,11,9,12,6,4] [] [] t185461 = true := by
  decide +kernel
def t185460 : CertTree := (.conflictDup 3 6 6 8)
theorem t185460_ok : checkTreeNode 12 85 13 [2,3,0,12,1,7,11,9,0,6,4] [] [] t185460 = true := by
  decide +kernel
def t185459 : CertTree := (.branch false t201140 [(3,t201141),(8,t201142)])
theorem t185459_ok : checkTreeNode 12 85 13 [2,3,12,0,1,7,11,9,0,6,4] [] [] t185459 = true := by
  dsimp only [t185459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201140_ok,t201141_ok,t201142_ok]
  decide +kernel
def t185458 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185458_ok : checkTreeNode 12 85 13 [2,3,0,0,1,7,11,9,0,6,4] [12] [] t185458 = true := by
  decide +kernel
def t185457 : CertTree := (.branch false t201137 [(3,t201138),(6,t201139)])
theorem t185457_ok : checkTreeNode 12 85 13 [2,3,11,0,1,7,0,9,12,6,4] [] [] t185457 = true := by
  dsimp only [t185457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201137_ok,t201138_ok,t201139_ok]
  decide +kernel
def t185456 : CertTree := (.branch false t201134 [(3,t201135),(8,t201136)])
theorem t185456_ok : checkTreeNode 12 85 13 [2,3,11,0,1,7,12,9,0,6,4] [] [] t185456 = true := by
  dsimp only [t185456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201134_ok,t201135_ok,t201136_ok]
  decide +kernel
def t185455 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185455_ok : checkTreeNode 12 85 13 [2,3,11,12,1,7,0,9,0,6,4] [] [] t185455 = true := by
  decide +kernel
def t185454 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185454_ok : checkTreeNode 12 85 13 [2,3,11,0,1,7,0,9,0,6,4] [12] [] t185454 = true := by
  decide +kernel
def t156709 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t156709_ok : checkTreeNode 12 85 12 [2,3,9,0,1,0,8,7,11,6,4] [] [] t156709 = true := by
  decide +kernel
def t156708 : CertTree := (.conflictDup 1 3 4 6)
theorem t156708_ok : checkTreeNode 12 85 12 [2,3,9,0,1,11,8,7,0,6,4] [] [] t156708 = true := by
  decide +kernel
def t156707 : CertTree := (.conflictDup 1 3 3 5)
theorem t156707_ok : checkTreeNode 12 85 12 [2,3,9,11,1,0,8,7,0,6,4] [] [] t156707 = true := by
  decide +kernel
def t156706 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156706_ok : checkTreeNode 12 85 12 [2,3,9,0,1,0,8,7,0,6,4] [11] [] t156706 = true := by
  decide +kernel
def t156705 : CertTree := (.branch false t185482 [(2,t185483),(3,t185484),(6,t185485)])
theorem t156705_ok : checkTreeNode 12 85 12 [2,3,0,0,1,8,0,7,11,6,4] [] [] t156705 = true := by
  dsimp only [t156705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185482_ok,t185483_ok,t185484_ok,t185485_ok]
  decide +kernel
def t156704 : CertTree := (.branch false t185478 [(2,t185479),(3,t185480),(8,t185481)])
theorem t156704_ok : checkTreeNode 12 85 12 [2,3,0,0,1,8,11,7,0,6,4] [] [] t156704 = true := by
  dsimp only [t156704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185478_ok,t185479_ok,t185480_ok,t185481_ok]
  decide +kernel
def t156703 : CertTree := (.dual 9999 [(667,p 0x5cb4a0b92730939441c834618830c2),(166,p 0x5cb4a0990730839439c834618830c2)] [])
theorem t156703_ok : checkTreeNode 12 85 12 [2,3,0,11,1,8,0,7,0,6,4] [] [] t156703 = true := by
  decide +kernel
def t156702 : CertTree := (.branch false t185474 [(3,t185475),(6,t185476),(8,t185477)])
theorem t156702_ok : checkTreeNode 12 85 12 [2,3,11,0,1,8,0,7,0,6,4] [] [] t156702 = true := by
  dsimp only [t156702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185474_ok,t185475_ok,t185476_ok,t185477_ok]
  decide +kernel
def t156701 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156701_ok : checkTreeNode 12 85 12 [2,3,0,0,1,8,0,7,0,6,4] [11] [] t156701 = true := by
  decide +kernel
def t156700 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t156700_ok : checkTreeNode 12 85 12 [2,3,9,0,1,0,7,8,11,6,4] [] [] t156700 = true := by
  decide +kernel
def t156699 : CertTree := (.conflictDup 1 3 4 6)
theorem t156699_ok : checkTreeNode 12 85 12 [2,3,9,0,1,11,7,8,0,6,4] [] [] t156699 = true := by
  decide +kernel
def t156698 : CertTree := (.conflictDup 1 3 3 5)
theorem t156698_ok : checkTreeNode 12 85 12 [2,3,9,11,1,0,7,8,0,6,4] [] [] t156698 = true := by
  decide +kernel
def t156697 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156697_ok : checkTreeNode 12 85 12 [2,3,9,0,1,0,7,8,0,6,4] [11] [] t156697 = true := by
  decide +kernel
def t156696 : CertTree := (.branch false t185470 [(3,t185471),(5,t185472),(7,t185473)])
theorem t156696_ok : checkTreeNode 12 85 12 [2,3,8,0,1,0,7,0,9,6,4] [] [] t156696 = true := by
  dsimp only [t156696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185470_ok,t185471_ok,t185472_ok,t185473_ok]
  decide +kernel
def t156695 : CertTree := (.branch false t185466 [(3,t185467),(5,t185468),(8,t185469)])
theorem t156695_ok : checkTreeNode 12 85 12 [2,3,8,0,1,0,7,9,0,6,4] [] [] t156695 = true := by
  dsimp only [t156695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185466_ok,t185467_ok,t185468_ok,t185469_ok]
  decide +kernel
def t156694 : CertTree := (.branch false t185462 [(2,t185463),(3,t185464),(6,t185465)])
theorem t156694_ok : checkTreeNode 12 85 12 [2,3,0,0,1,7,0,9,11,6,4] [] [] t156694 = true := by
  dsimp only [t156694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185462_ok,t185463_ok,t185464_ok,t185465_ok]
  decide +kernel
def t156693 : CertTree := (.branch false t185458 [(2,t185459),(3,t185460),(8,t185461)])
theorem t156693_ok : checkTreeNode 12 85 12 [2,3,0,0,1,7,11,9,0,6,4] [] [] t156693 = true := by
  dsimp only [t156693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185458_ok,t185459_ok,t185460_ok,t185461_ok]
  decide +kernel
def t156692 : CertTree := (.dual 9999 [(667,p 0x5cb4a0b92730939441c834618830c2),(166,p 0x5cb4a0990730839439c834618830c2)] [])
theorem t156692_ok : checkTreeNode 12 85 12 [2,3,0,11,1,7,0,9,0,6,4] [] [] t156692 = true := by
  decide +kernel
def t156691 : CertTree := (.branch false t185454 [(3,t185455),(6,t185456),(8,t185457)])
theorem t156691_ok : checkTreeNode 12 85 12 [2,3,11,0,1,7,0,9,0,6,4] [] [] t156691 = true := by
  dsimp only [t156691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185454_ok,t185455_ok,t185456_ok,t185457_ok]
  decide +kernel
def t156690 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156690_ok : checkTreeNode 12 85 12 [2,3,0,0,1,7,0,9,0,6,4] [11] [] t156690 = true := by
  decide +kernel
def t116688 : CertTree := (.branch false t156706 [(3,t156707),(5,t156708),(8,t156709)])
theorem t116688_ok : checkTreeNode 12 85 11 [2,3,9,0,1,0,8,7,0,6,4] [] [] t116688 = true := by
  dsimp only [t116688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156706_ok,t156707_ok,t156708_ok,t156709_ok]
  decide +kernel
def t116687 : CertTree := (.branch false t156701 [(2,t156702),(3,t156703),(6,t156704),(8,t156705)])
theorem t116687_ok : checkTreeNode 12 85 11 [2,3,0,0,1,8,0,7,0,6,4] [] [] t116687 = true := by
  dsimp only [t116687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156701_ok,t156702_ok,t156703_ok,t156704_ok,t156705_ok]
  decide +kernel
def t116686 : CertTree := (.branch false t156697 [(3,t156698),(5,t156699),(8,t156700)])
theorem t116686_ok : checkTreeNode 12 85 11 [2,3,9,0,1,0,7,8,0,6,4] [] [] t116686 = true := by
  dsimp only [t116686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156697_ok,t156698_ok,t156699_ok,t156700_ok]
  decide +kernel
def t116685 : CertTree := (.advance 1 3 t156696)
theorem t116685_ok : checkTreeNode 12 85 11 [2,3,8,0,1,0,7,0,9,6,4] [] [] t116685 = true := by
  dsimp only [t116685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156696_ok]
  decide +kernel
def t116684 : CertTree := (.advance 1 3 t156695)
theorem t116684_ok : checkTreeNode 12 85 11 [2,3,8,0,1,0,7,9,0,6,4] [] [] t116684 = true := by
  dsimp only [t116684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156695_ok]
  decide +kernel
def t116683 : CertTree := (.branch false t156690 [(2,t156691),(3,t156692),(6,t156693),(8,t156694)])
theorem t116683_ok : checkTreeNode 12 85 11 [2,3,0,0,1,7,0,9,0,6,4] [] [] t116683 = true := by
  dsimp only [t116683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156690_ok,t156691_ok,t156692_ok,t156693_ok,t156694_ok]
  decide +kernel
def t77604 : CertTree := (.conflictDup 6 8 8 11)
theorem t77604_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,9,8,7,6,4] [] [] t77604 = true := by
  decide +kernel
def t77603 : CertTree := (.conflictDup 4 6 9 11)
theorem t77603_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,0,8,7,6,4] [] [] t77603 = true := by
  decide +kernel
def t77602 : CertTree := (.conflictDup 3 5 9 11)
theorem t77602_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,0,8,7,6,4] [] [] t77602 = true := by
  decide +kernel
def t77601 : CertTree := (.dual 9998 [(833,p 0x1344731468a41852082902),(2500,p 0x3c63182108),(2500,p 0x1e318c)] [])
theorem t77601_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,0,8,7,6,4] [] [] t77601 = true := by
  decide +kernel
def t77600 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77600_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,0,8,7,6,4] [9] [] t77600 = true := by
  decide +kernel
def t77599 : CertTree := (.conflictDup 6 8 8 11)
theorem t77599_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,8,9,7,6,4] [] [] t77599 = true := by
  decide +kernel
def t77598 : CertTree := (.conflictDup 4 6 9 11)
theorem t77598_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,8,0,7,6,4] [] [] t77598 = true := by
  decide +kernel
def t77597 : CertTree := (.conflictDup 3 5 9 11)
theorem t77597_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,8,0,7,6,4] [] [] t77597 = true := by
  decide +kernel
def t77596 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t77596_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,8,0,7,6,4] [] [] t77596 = true := by
  decide +kernel
def t77595 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77595_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,8,0,7,6,4] [9] [] t77595 = true := by
  decide +kernel
def t77594 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t77594_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,9,7,8,6,4] [] [] t77594 = true := by
  decide +kernel
def t77593 : CertTree := (.conflictDup 4 6 9 11)
theorem t77593_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,0,7,8,6,4] [] [] t77593 = true := by
  decide +kernel
def t77592 : CertTree := (.conflictDup 3 5 9 11)
theorem t77592_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,0,7,8,6,4] [] [] t77592 = true := by
  decide +kernel
def t77591 : CertTree := (.conflictDup 0 3 8 10)
theorem t77591_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,0,7,8,6,4] [] [] t77591 = true := by
  decide +kernel
def t77590 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77590_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,0,7,8,6,4] [9] [] t77590 = true := by
  decide +kernel
def t77589 : CertTree := (.conflictDup 6 8 8 10)
theorem t77589_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,8,7,9,6,4] [] [] t77589 = true := by
  decide +kernel
def t77588 : CertTree := (.conflictDup 4 6 9 11)
theorem t77588_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,8,7,0,6,4] [] [] t77588 = true := by
  decide +kernel
def t77587 : CertTree := (.conflictDup 3 5 9 11)
theorem t77587_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,8,7,0,6,4] [] [] t77587 = true := by
  decide +kernel
def t77586 : CertTree := (.advance 9 11 t116688)
theorem t77586_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,8,7,0,6,4] [] [] t77586 = true := by
  dsimp only [t77586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116688_ok]
  decide +kernel
def t77585 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77585_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,8,7,0,6,4] [9] [] t77585 = true := by
  decide +kernel
def t77584 : CertTree := (.advance 9 11 t116687)
theorem t77584_ok : checkTreeNode 12 85 10 [2,3,0,0,1,8,0,7,0,6,4] [] [] t77584 = true := by
  dsimp only [t77584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116687_ok]
  decide +kernel
def t77583 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t77583_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,7,9,8,6,4] [] [] t77583 = true := by
  decide +kernel
def t77582 : CertTree := (.conflictDup 4 6 9 11)
theorem t77582_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,7,0,8,6,4] [] [] t77582 = true := by
  decide +kernel
def t77581 : CertTree := (.conflictDup 3 5 9 11)
theorem t77581_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,7,0,8,6,4] [] [] t77581 = true := by
  decide +kernel
def t77580 : CertTree := (.conflictDup 0 3 8 10)
theorem t77580_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,7,0,8,6,4] [] [] t77580 = true := by
  decide +kernel
def t77579 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77579_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,7,0,8,6,4] [9] [] t77579 = true := by
  decide +kernel
def t77578 : CertTree := (.conflictDup 6 8 8 10)
theorem t77578_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,7,8,9,6,4] [] [] t77578 = true := by
  decide +kernel
def t77577 : CertTree := (.conflictDup 4 6 9 11)
theorem t77577_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,7,8,0,6,4] [] [] t77577 = true := by
  decide +kernel
def t77576 : CertTree := (.conflictDup 3 5 9 11)
theorem t77576_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,7,8,0,6,4] [] [] t77576 = true := by
  decide +kernel
def t77575 : CertTree := (.advance 9 11 t116686)
theorem t77575_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,7,8,0,6,4] [] [] t77575 = true := by
  dsimp only [t77575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116686_ok]
  decide +kernel
def t77574 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77574_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,7,8,0,6,4] [9] [] t77574 = true := by
  decide +kernel
def t77573 : CertTree := (.advance 9 11 t116685)
theorem t77573_ok : checkTreeNode 12 85 10 [2,3,8,0,1,0,7,0,9,6,4] [] [] t77573 = true := by
  dsimp only [t77573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116685_ok]
  decide +kernel
def t77572 : CertTree := (.advance 9 11 t116684)
theorem t77572_ok : checkTreeNode 12 85 10 [2,3,8,0,1,0,7,9,0,6,4] [] [] t77572 = true := by
  dsimp only [t77572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116684_ok]
  decide +kernel
def t77571 : CertTree := (.conflictDup 4 6 9 11)
theorem t77571_ok : checkTreeNode 12 85 10 [2,3,8,0,1,9,7,0,0,6,4] [] [] t77571 = true := by
  decide +kernel
def t77570 : CertTree := (.conflictDup 3 5 9 11)
theorem t77570_ok : checkTreeNode 12 85 10 [2,3,8,9,1,0,7,0,0,6,4] [] [] t77570 = true := by
  decide +kernel
def t77569 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77569_ok : checkTreeNode 12 85 10 [2,3,8,0,1,0,7,0,0,6,4] [9] [] t77569 = true := by
  decide +kernel
def t77568 : CertTree := (.dual 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] [])
theorem t77568_ok : checkTreeNode 12 85 10 [2,3,0,0,1,7,0,0,9,6,4] [] [] t77568 = true := by
  decide +kernel
def t77567 : CertTree := (.advance 9 11 t116683)
theorem t77567_ok : checkTreeNode 12 85 10 [2,3,0,0,1,7,0,9,0,6,4] [] [] t77567 = true := by
  dsimp only [t77567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116683_ok]
  decide +kernel
def t77566 : CertTree := (.dual 9996 [(370,p 0xbae5a0e250612829134618830c2),(1111,p 0x2e990838d1c318818c2),(741,p 0x2a890838b1c318818c2),(371,p 0x4210)] [])
theorem t77566_ok : checkTreeNode 12 85 10 [2,3,0,0,1,7,9,0,0,6,4] [] [] t77566 = true := by
  decide +kernel
def t77565 : CertTree := (.conflictDup 3 5 9 11)
theorem t77565_ok : checkTreeNode 12 85 10 [2,3,0,9,1,7,0,0,0,6,4] [] [] t77565 = true := by
  decide +kernel
def t77564 : CertTree := (.dual 10000 [(3333,p 0x1544739c2908),(3334,p 0x1344739c2108),(3333,p 0x2239ce)] [])
theorem t77564_ok : checkTreeNode 12 85 10 [2,3,9,0,1,7,0,0,0,6,4] [] [] t77564 = true := by
  decide +kernel
def t77563 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t77563_ok : checkTreeNode 12 85 10 [2,3,0,0,1,7,0,0,0,6,4] [9] [] t77563 = true := by
  decide +kernel
def t42048 : CertTree := (.branch false t77600 [(2,t77601),(3,t77602),(5,t77603),(6,t77604)])
theorem t42048_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,8,7,6,4] [] [] t42048 = true := by
  dsimp only [t42048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77600_ok,t77601_ok,t77602_ok,t77603_ok,t77604_ok]
  decide +kernel
def t42047 : CertTree := (.branch false t77595 [(2,t77596),(3,t77597),(5,t77598),(7,t77599)])
theorem t42047_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,8,0,7,6,4] [] [] t42047 = true := by
  dsimp only [t42047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77595_ok,t77596_ok,t77597_ok,t77598_ok,t77599_ok]
  decide +kernel
def t42046 : CertTree := (.dual 16 [(2,p 0x5511ce60e728d1c318818c2),(2,p 0x4cf1ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t42046_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,0,0,7,6,4] [] [] t42046 = true := by
  decide +kernel
def t42045 : CertTree := (.dual 20 [(1,p 0x5d5448314398834618828c2),(1,p 0x5d33c731431882c518828c2),(5,p 0x89e318c)] [])
theorem t42045_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,0,0,7,6,4] [] [] t42045 = true := by
  decide +kernel
def t42044 : CertTree := (.conflictDup 0 3 8 10)
theorem t42044_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,0,0,7,6,4] [] [] t42044 = true := by
  decide +kernel
def t42043 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t42043_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,0,7,6,4] [8] [] t42043 = true := by
  decide +kernel
def t42042 : CertTree := (.branch false t77590 [(2,t77591),(3,t77592),(5,t77593),(6,t77594)])
theorem t42042_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,7,8,6,4] [] [] t42042 = true := by
  dsimp only [t42042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77590_ok,t77591_ok,t77592_ok,t77593_ok,t77594_ok]
  decide +kernel
def t42041 : CertTree := (.branch false t77585 [(2,t77586),(3,t77587),(5,t77588),(8,t77589)])
theorem t42041_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,8,7,0,6,4] [] [] t42041 = true := by
  dsimp only [t42041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77585_ok,t77586_ok,t77587_ok,t77588_ok,t77589_ok]
  decide +kernel
def t42040 : CertTree := (.advance 4 6 t77584)
theorem t42040_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,0,7,0,6,4] [] [] t42040 = true := by
  dsimp only [t42040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77584_ok]
  decide +kernel
def t42039 : CertTree := (.dual 10000 [(1111,p 0xb96941544831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t42039_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,0,7,0,6,4] [] [] t42039 = true := by
  decide +kernel
def t42038 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x94a479a318a)] [])
theorem t42038_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,0,7,0,6,4] [] [] t42038 = true := by
  decide +kernel
def t42037 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42037_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,7,0,6,4] [8] [] t42037 = true := by
  decide +kernel
def t42036 : CertTree := (.branch false t77579 [(2,t77580),(3,t77581),(5,t77582),(7,t77583)])
theorem t42036_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,7,0,8,6,4] [] [] t42036 = true := by
  dsimp only [t42036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77579_ok,t77580_ok,t77581_ok,t77582_ok,t77583_ok]
  decide +kernel
def t42035 : CertTree := (.branch false t77574 [(2,t77575),(3,t77576),(5,t77577),(8,t77578)])
theorem t42035_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,7,8,0,6,4] [] [] t42035 = true := by
  dsimp only [t42035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77574_ok,t77575_ok,t77576_ok,t77577_ok,t77578_ok]
  decide +kernel
def t42034 : CertTree := (.dual 9997 [(526,p 0xbae5a0e29061482913c618830c2),(1053,p 0x2e890838b1c318818c2)] [])
theorem t42034_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,7,0,0,6,4] [] [] t42034 = true := by
  decide +kernel
def t42033 : CertTree := (.dual 20 [(2,p 0xbae520e44831439882c518828c2),(1,p 0x2e890838f1cc50e18c4),(1,p 0x4a52)] [])
theorem t42033_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,7,0,0,6,4] [] [] t42033 = true := by
  decide +kernel
def t42032 : CertTree := (.branch false t77569 [(3,t77570),(5,t77571),(7,t77572),(8,t77573)])
theorem t42032_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,7,0,0,6,4] [] [] t42032 = true := by
  dsimp only [t42032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77569_ok,t77570_ok,t77571_ok,t77572_ok,t77573_ok]
  decide +kernel
def t42031 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42031_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,7,0,0,6,4] [8] [] t42031 = true := by
  decide +kernel
def t42030 : CertTree := (.branch false t77563 [(2,t77564),(3,t77565),(6,t77566),(7,t77567),(8,t77568)])
theorem t42030_ok : checkTreeNode 12 85 9 [2,3,0,0,1,7,0,0,0,6,4] [] [] t42030 = true := by
  dsimp only [t42030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77563_ok,t77564_ok,t77565_ok,t77566_ok,t77567_ok,t77568_ok]
  decide +kernel
def t20910 : CertTree := (.branch false t42043 [(2,t42044),(3,t42045),(5,t42046),(6,t42047),(7,t42048)])
theorem t20910_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,0,7,6,4] [] [] t20910 = true := by
  dsimp only [t20910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42043_ok,t42044_ok,t42045_ok,t42046_ok,t42047_ok,t42048_ok]
  decide +kernel
def t20909 : CertTree := (.branch false t42037 [(2,t42038),(3,t42039),(5,t42040),(6,t42041),(8,t42042)])
theorem t20909_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,7,0,6,4] [] [] t20909 = true := by
  dsimp only [t20909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42037_ok,t42038_ok,t42039_ok,t42040_ok,t42041_ok,t42042_ok]
  decide +kernel
def t20908 : CertTree := (.branch false t42031 [(2,t42032),(3,t42033),(5,t42034),(7,t42035),(8,t42036)])
theorem t20908_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,7,0,0,6,4] [] [] t20908 = true := by
  dsimp only [t20908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42031_ok,t42032_ok,t42033_ok,t42034_ok,t42035_ok,t42036_ok]
  decide +kernel
def t20907 : CertTree := (.advance 4 6 t42030)
theorem t20907_ok : checkTreeNode 12 85 8 [2,3,0,0,1,7,0,0,0,6,4] [] [] t20907 = true := by
  dsimp only [t20907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42030_ok]
  decide +kernel
def t20906 : CertTree := (.dual 20 [(2,p 0x175d5448314398834518828c2),(1,p 0xaa279a318a),(1,p 0x9a239ce)] [])
theorem t20906_ok : checkTreeNode 12 85 8 [2,3,0,7,1,0,0,0,0,6,4] [] [] t20906 = true := by
  decide +kernel
def t20905 : CertTree := (.conflictDup 1 3 9 11)
theorem t20905_ok : checkTreeNode 12 85 8 [2,3,7,0,1,0,0,0,0,6,4] [] [] t20905 = true := by
  decide +kernel
def t20904 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t20904_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,0,0,6,4] [7] [] t20904 = true := by
  decide +kernel
def t10221 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t10221_ok : checkTreeNode 12 85 7 [4,0,0,0,1,0,0,0,0,3,2] [6] [] t10221 = true := by
  decide +kernel
def t9837 : CertTree := (.branch false t20904 [(2,t20905),(3,t20906),(5,t20907),(6,t20908),(7,t20909),(8,t20910)])
theorem t9837_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,0,0,0,6,4] [] [] t9837 = true := by
  dsimp only [t9837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20904_ok,t20905_ok,t20906_ok,t20907_ok,t20908_ok,t20909_ok,t20910_ok]
  decide +kernel
end Pure12L85
