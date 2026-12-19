import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209135 : CertTree := (.conflictDup 4 7 8 11)
theorem t209135_ok : checkTreeNode 12 85 16 [1,10,3,0,7,12,4,5,15,6,2] [] [] t209135 = true := by
  decide +kernel
def t209134 : CertTree := (.conflictDup 1 4 4 8)
theorem t209134_ok : checkTreeNode 12 85 16 [1,10,3,15,7,12,4,5,0,6,2] [] [] t209134 = true := by
  decide +kernel
def t209133 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209133_ok : checkTreeNode 12 85 16 [1,10,3,0,7,12,4,5,0,6,2] [15] [] t209133 = true := by
  decide +kernel
def t209132 : CertTree := (.conflictDup 4 6 8 10)
theorem t209132_ok : checkTreeNode 12 85 16 [1,9,3,0,5,15,4,7,14,6,2] [] [] t209132 = true := by
  decide +kernel
def t209131 : CertTree := (.conflictDup 3 5 8 10)
theorem t209131_ok : checkTreeNode 12 85 16 [1,9,3,15,5,0,4,7,14,6,2] [] [] t209131 = true := by
  decide +kernel
def t209130 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209130_ok : checkTreeNode 12 85 16 [1,9,3,0,5,0,4,7,14,6,2] [15] [] t209130 = true := by
  decide +kernel
def t209129 : CertTree := (.conflictDup 4 7 8 11)
theorem t209129_ok : checkTreeNode 12 85 16 [1,9,3,0,5,14,4,7,15,6,2] [] [] t209129 = true := by
  decide +kernel
def t209128 : CertTree := (.conflictDup 2 4 5 7)
theorem t209128_ok : checkTreeNode 12 85 16 [1,9,3,15,5,14,4,7,0,6,2] [] [] t209128 = true := by
  decide +kernel
def t209127 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209127_ok : checkTreeNode 12 85 16 [1,9,3,0,5,14,4,7,0,6,2] [15] [] t209127 = true := by
  decide +kernel
def t209126 : CertTree := (.conflictDup 2 5 7 9)
theorem t209126_ok : checkTreeNode 12 85 16 [1,9,3,14,5,0,4,7,15,6,2] [] [] t209126 = true := by
  decide +kernel
def t209125 : CertTree := (.conflictDup 1 4 5 8)
theorem t209125_ok : checkTreeNode 12 85 16 [1,9,3,14,5,15,4,7,0,6,2] [] [] t209125 = true := by
  decide +kernel
def t209124 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209124_ok : checkTreeNode 12 85 16 [1,9,3,14,5,0,4,7,0,6,2] [15] [] t209124 = true := by
  decide +kernel
def t204753 : CertTree := (.branch false t209133 [(3,t209134),(8,t209135)])
theorem t204753_ok : checkTreeNode 12 85 15 [1,10,3,0,7,12,4,5,0,6,2] [] [] t204753 = true := by
  dsimp only [t204753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209133_ok,t209134_ok,t209135_ok]
  decide +kernel
def t204752 : CertTree := (.conflictDup 0 4 5 8)
theorem t204752_ok : checkTreeNode 12 85 15 [1,12,3,7,0,5,4,14,11,6,2] [] [] t204752 = true := by
  decide +kernel
def t204751 : CertTree := (.conflictDup 4 6 8 11)
theorem t204751_ok : checkTreeNode 12 85 15 [1,12,3,7,14,5,4,0,11,6,2] [] [] t204751 = true := by
  decide +kernel
def t204750 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t204750_ok : checkTreeNode 12 85 15 [1,12,3,7,0,5,4,0,11,6,2] [14] [] t204750 = true := by
  decide +kernel
def t204749 : CertTree := (.branch false t209130 [(3,t209131),(5,t209132)])
theorem t204749_ok : checkTreeNode 12 85 15 [1,9,3,0,5,0,4,7,14,6,2] [] [] t204749 = true := by
  dsimp only [t204749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209130_ok,t209131_ok,t209132_ok]
  decide +kernel
def t204748 : CertTree := (.branch false t209127 [(3,t209128),(8,t209129)])
theorem t204748_ok : checkTreeNode 12 85 15 [1,9,3,0,5,14,4,7,0,6,2] [] [] t204748 = true := by
  dsimp only [t204748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209127_ok,t209128_ok,t209129_ok]
  decide +kernel
def t204747 : CertTree := (.branch false t209124 [(5,t209125),(8,t209126)])
theorem t204747_ok : checkTreeNode 12 85 15 [1,9,3,14,5,0,4,7,0,6,2] [] [] t204747 = true := by
  dsimp only [t204747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209124_ok,t209125_ok,t209126_ok]
  decide +kernel
def t204746 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t204746_ok : checkTreeNode 12 85 15 [1,9,3,0,5,0,4,7,0,6,2] [14] [] t204746 = true := by
  decide +kernel
def t204745 : CertTree := (.conflictDup 4 6 8 10)
theorem t204745_ok : checkTreeNode 12 85 15 [1,6,3,0,5,14,4,12,8,11,2] [] [] t204745 = true := by
  decide +kernel
def t204744 : CertTree := (.conflictDup 3 5 8 10)
theorem t204744_ok : checkTreeNode 12 85 15 [1,6,3,14,5,0,4,12,8,11,2] [] [] t204744 = true := by
  decide +kernel
def t204743 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204743_ok : checkTreeNode 12 85 15 [1,6,3,0,5,0,4,12,8,11,2] [14] [] t204743 = true := by
  decide +kernel
def t204742 : CertTree := (.conflictDup 5 8 8 11)
theorem t204742_ok : checkTreeNode 12 85 15 [1,6,3,0,5,14,4,8,11,13,2] [] [] t204742 = true := by
  decide +kernel
def t204741 : CertTree := (.conflictDup 0 4 8 10)
theorem t204741_ok : checkTreeNode 12 85 15 [1,6,3,14,5,0,4,8,11,13,2] [] [] t204741 = true := by
  decide +kernel
def t204740 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204740_ok : checkTreeNode 12 85 15 [1,6,3,0,5,0,4,8,11,13,2] [14] [] t204740 = true := by
  decide +kernel
def t193667 : CertTree := (.advance 0 3 t204753)
theorem t193667_ok : checkTreeNode 12 85 14 [1,10,3,0,7,12,4,5,0,6,2] [] [] t193667 = true := by
  dsimp only [t193667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204753_ok]
  decide +kernel
def t193666 : CertTree := (.branch false t204750 [(4,t204751),(7,t204752)])
theorem t193666_ok : checkTreeNode 12 85 14 [1,12,3,7,0,5,4,0,11,6,2] [] [] t193666 = true := by
  dsimp only [t193666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204750_ok,t204751_ok,t204752_ok]
  decide +kernel
def t193665 : CertTree := (.branch false t204746 [(3,t204747),(5,t204748),(8,t204749)])
theorem t193665_ok : checkTreeNode 12 85 14 [1,9,3,0,5,0,4,7,0,6,2] [] [] t193665 = true := by
  dsimp only [t193665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204746_ok,t204747_ok,t204748_ok,t204749_ok]
  decide +kernel
def t193664 : CertTree := (.branch false t204743 [(3,t204744),(5,t204745)])
theorem t193664_ok : checkTreeNode 12 85 14 [1,6,3,0,5,0,4,12,8,11,2] [] [] t193664 = true := by
  dsimp only [t193664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204743_ok,t204744_ok,t204745_ok]
  decide +kernel
def t193663 : CertTree := (.conflictDup 4 7 8 11)
theorem t193663_ok : checkTreeNode 12 85 14 [1,6,3,0,5,13,4,11,8,12,2] [] [] t193663 = true := by
  decide +kernel
def t193662 : CertTree := (.conflictDup 1 4 8 11)
theorem t193662_ok : checkTreeNode 12 85 14 [1,6,3,13,5,0,4,11,8,12,2] [] [] t193662 = true := by
  decide +kernel
def t193661 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t193661_ok : checkTreeNode 12 85 14 [1,6,3,0,5,0,4,11,8,12,2] [13] [] t193661 = true := by
  decide +kernel
def t193660 : CertTree := (.conflictDup 6 8 9 11)
theorem t193660_ok : checkTreeNode 12 85 14 [1,6,3,0,5,12,4,11,8,13,2] [] [] t193660 = true := by
  decide +kernel
def t193659 : CertTree := (.conflictDup 0 4 6 9)
theorem t193659_ok : checkTreeNode 12 85 14 [1,6,3,13,5,12,4,11,8,0,2] [] [] t193659 = true := by
  decide +kernel
def t193658 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193658_ok : checkTreeNode 12 85 14 [1,6,3,0,5,12,4,11,8,0,2] [13] [] t193658 = true := by
  decide +kernel
def t193657 : CertTree := (.branch false t204740 [(3,t204741),(5,t204742)])
theorem t193657_ok : checkTreeNode 12 85 14 [1,6,3,0,5,0,4,8,11,13,2] [] [] t193657 = true := by
  dsimp only [t193657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204740_ok,t204741_ok,t204742_ok]
  decide +kernel
def t193656 : CertTree := (.dual 11 [(1,p 0x172d4916a40b51c78c41852082902),(3,p 0x5294)] [])
theorem t193656_ok : checkTreeNode 12 85 14 [1,6,3,0,5,13,4,8,11,0,2] [] [] t193656 = true := by
  decide +kernel
def t193655 : CertTree := (.conflictDup 0 4 6 9)
theorem t193655_ok : checkTreeNode 12 85 14 [1,6,3,13,5,0,4,8,11,0,2] [] [] t193655 = true := by
  decide +kernel
def t193654 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t193654_ok : checkTreeNode 12 85 14 [1,6,3,0,5,0,4,8,11,0,2] [13] [] t193654 = true := by
  decide +kernel
def t171536 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t171536_ok : checkTreeNode 12 85 13 [1,10,3,0,7,0,4,5,12,6,2] [] [] t171536 = true := by
  decide +kernel
def t171535 : CertTree := (.advance 1 3 t193667)
theorem t171535_ok : checkTreeNode 12 85 13 [1,10,3,0,7,12,4,5,0,6,2] [] [] t171535 = true := by
  dsimp only [t171535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193667_ok]
  decide +kernel
def t171534 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143188),(2,p 0x318c)] [])
theorem t171534_ok : checkTreeNode 12 85 13 [1,10,3,12,7,0,4,5,0,6,2] [] [] t171534 = true := by
  decide +kernel
def t171533 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t171533_ok : checkTreeNode 12 85 13 [1,10,3,0,7,0,4,5,0,6,2] [12] [] t171533 = true := by
  decide +kernel
def t171532 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t171532_ok : checkTreeNode 12 85 13 [1,0,3,7,0,5,4,12,11,6,2] [] [] t171532 = true := by
  decide +kernel
def t171531 : CertTree := (.conflictDup 3 5 8 11)
theorem t171531_ok : checkTreeNode 12 85 13 [1,0,3,7,12,5,4,0,11,6,2] [] [] t171531 = true := by
  decide +kernel
def t171530 : CertTree := (.advance 0 2 t193666)
theorem t171530_ok : checkTreeNode 12 85 13 [1,12,3,7,0,5,4,0,11,6,2] [] [] t171530 = true := by
  dsimp only [t171530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193666_ok]
  decide +kernel
def t171529 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171529_ok : checkTreeNode 12 85 13 [1,0,3,7,0,5,4,0,11,6,2] [12] [] t171529 = true := by
  decide +kernel
def t171528 : CertTree := (.conflictDup 5 8 8 11)
theorem t171528_ok : checkTreeNode 12 85 13 [1,0,3,7,0,5,4,11,12,6,2] [] [] t171528 = true := by
  decide +kernel
def t171527 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t171527_ok : checkTreeNode 12 85 13 [1,0,3,7,12,5,4,11,0,6,2] [] [] t171527 = true := by
  decide +kernel
def t171526 : CertTree := (.conflictDup 1 3 6 8)
theorem t171526_ok : checkTreeNode 12 85 13 [1,12,3,7,0,5,4,11,0,6,2] [] [] t171526 = true := by
  decide +kernel
def t171525 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171525_ok : checkTreeNode 12 85 13 [1,0,3,7,0,5,4,11,0,6,2] [12] [] t171525 = true := by
  decide +kernel
def t171524 : CertTree := (.advance 0 3 t193665)
theorem t171524_ok : checkTreeNode 12 85 13 [1,9,3,0,5,0,4,7,0,6,2] [] [] t171524 = true := by
  dsimp only [t171524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193665_ok]
  decide +kernel
def t171523 : CertTree := (.advance 9 11 t193664)
theorem t171523_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,4,12,8,11,2] [] [] t171523 = true := by
  dsimp only [t171523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193664_ok]
  decide +kernel
def t171522 : CertTree := (.conflictDup 4 7 8 11)
theorem t171522_ok : checkTreeNode 12 85 13 [1,6,3,0,5,12,4,0,8,11,2] [] [] t171522 = true := by
  decide +kernel
def t171521 : CertTree := (.conflictDup 1 4 8 11)
theorem t171521_ok : checkTreeNode 12 85 13 [1,6,3,12,5,0,4,0,8,11,2] [] [] t171521 = true := by
  decide +kernel
def t171520 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t171520_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,4,0,8,11,2] [12] [] t171520 = true := by
  decide +kernel
def t171519 : CertTree := (.branch false t193661 [(3,t193662),(5,t193663)])
theorem t171519_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,4,11,8,12,2] [] [] t171519 = true := by
  dsimp only [t171519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193661_ok,t193662_ok,t193663_ok]
  decide +kernel
def t171518 : CertTree := (.branch false t193658 [(3,t193659),(9,t193660)])
theorem t171518_ok : checkTreeNode 12 85 13 [1,6,3,0,5,12,4,11,8,0,2] [] [] t171518 = true := by
  dsimp only [t171518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193658_ok,t193659_ok,t193660_ok]
  decide +kernel
def t171517 : CertTree := (.conflictDup 2 4 6 8)
theorem t171517_ok : checkTreeNode 12 85 13 [1,6,3,12,5,0,4,11,8,0,2] [] [] t171517 = true := by
  decide +kernel
def t171516 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t171516_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,4,11,8,0,2] [12] [] t171516 = true := by
  decide +kernel
def t171515 : CertTree := (.conflictDup 4 7 8 10)
theorem t171515_ok : checkTreeNode 12 85 13 [1,6,3,0,5,11,4,0,8,12,2] [] [] t171515 = true := by
  decide +kernel
def t171514 : CertTree := (.conflictDup 4 7 7 9)
theorem t171514_ok : checkTreeNode 12 85 13 [1,6,3,0,5,11,4,12,8,0,2] [] [] t171514 = true := by
  decide +kernel
def t171513 : CertTree := (.conflictDup 2 4 5 7)
theorem t171513_ok : checkTreeNode 12 85 13 [1,6,3,12,5,11,4,0,8,0,2] [] [] t171513 = true := by
  decide +kernel
def t171512 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171512_ok : checkTreeNode 12 85 13 [1,6,3,0,5,11,4,0,8,0,2] [12] [] t171512 = true := by
  decide +kernel
def t171511 : CertTree := (.branch false t193654 [(3,t193655),(5,t193656),(9,t193657)])
theorem t171511_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,4,8,11,0,2] [] [] t171511 = true := by
  dsimp only [t171511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193654_ok,t193655_ok,t193656_ok,t193657_ok]
  decide +kernel
def t136744 : CertTree := (.conflictDup 5 8 8 11)
theorem t136744_ok : checkTreeNode 12 85 12 [1,0,3,0,7,10,4,5,11,6,2] [] [] t136744 = true := by
  decide +kernel
def t136743 : CertTree := (.conflictDup 2 4 5 7)
theorem t136743_ok : checkTreeNode 12 85 12 [1,0,3,11,7,10,4,5,0,6,2] [] [] t136743 = true := by
  decide +kernel
def t136742 : CertTree := (.conflictDup 1 3 5 7)
theorem t136742_ok : checkTreeNode 12 85 12 [1,11,3,0,7,10,4,5,0,6,2] [] [] t136742 = true := by
  decide +kernel
def t136741 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136741_ok : checkTreeNode 12 85 12 [1,0,3,0,7,10,4,5,0,6,2] [11] [] t136741 = true := by
  decide +kernel
def t136740 : CertTree := (.branch false t171533 [(3,t171534),(5,t171535),(8,t171536)])
theorem t136740_ok : checkTreeNode 12 85 12 [1,10,3,0,7,0,4,5,0,6,2] [] [] t136740 = true := by
  dsimp only [t136740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171533_ok,t171534_ok,t171535_ok,t171536_ok]
  decide +kernel
def t136739 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t136739_ok : checkTreeNode 12 85 12 [1,0,3,7,0,0,4,5,11,6,2] [] [] t136739 = true := by
  decide +kernel
def t136738 : CertTree := (.dual 10003 [(608,p 0x5cb4a05a4e25262239481ca3162882),(406,p 0x2e5a5029271e294814a3122082),(675,p 0x4a5214a50e1882)] [])
theorem t136738_ok : checkTreeNode 12 85 12 [1,0,3,7,0,11,4,5,0,6,2] [] [] t136738 = true := by
  decide +kernel
def t136737 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t136737_ok : checkTreeNode 12 85 12 [1,0,3,7,11,0,4,5,0,6,2] [] [] t136737 = true := by
  decide +kernel
def t136736 : CertTree := (.dual 10000 [(1111,p 0x172d281693913c52902946),(4445,p 0x1a294a)] [])
theorem t136736_ok : checkTreeNode 12 85 12 [1,11,3,7,0,0,4,5,0,6,2] [] [] t136736 = true := by
  decide +kernel
def t136735 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t136735_ok : checkTreeNode 12 85 12 [1,0,3,7,0,0,4,5,0,6,2] [11] [] t136735 = true := by
  decide +kernel
def t136734 : CertTree := (.branch false t171529 [(1,t171530),(4,t171531),(7,t171532)])
theorem t136734_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,4,0,11,6,2] [] [] t136734 = true := by
  dsimp only [t136734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171529_ok,t171530_ok,t171531_ok,t171532_ok]
  decide +kernel
def t136733 : CertTree := (.branch false t171525 [(1,t171526),(4,t171527),(8,t171528)])
theorem t136733_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,4,11,0,6,2] [] [] t136733 = true := by
  dsimp only [t136733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171525_ok,t171526_ok,t171527_ok,t171528_ok]
  decide +kernel
def t136732 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t136732_ok : checkTreeNode 12 85 12 [1,0,3,7,11,5,4,0,0,6,2] [] [] t136732 = true := by
  decide +kernel
def t136731 : CertTree := (.dual 10002 [(1429,p 0x1744841c420c3c52902946),(2857,p 0x1544841c294a)] [])
theorem t136731_ok : checkTreeNode 12 85 12 [1,11,3,7,0,5,4,0,0,6,2] [] [] t136731 = true := by
  decide +kernel
def t136730 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136730_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,4,0,0,6,2] [11] [] t136730 = true := by
  decide +kernel
def t136729 : CertTree := (.advance 1 3 t171524)
theorem t136729_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,4,7,0,6,2] [] [] t136729 = true := by
  dsimp only [t136729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171524_ok]
  decide +kernel
def t136728 : CertTree := (.branch false t171520 [(3,t171521),(5,t171522),(7,t171523)])
theorem t136728_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,4,0,8,11,2] [] [] t136728 = true := by
  dsimp only [t136728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171520_ok,t171521_ok,t171522_ok,t171523_ok]
  decide +kernel
def t136727 : CertTree := (.branch false t171516 [(3,t171517),(5,t171518),(9,t171519)])
theorem t136727_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,4,11,8,0,2] [] [] t136727 = true := by
  dsimp only [t136727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171516_ok,t171517_ok,t171518_ok,t171519_ok]
  decide +kernel
def t136726 : CertTree := (.branch false t171512 [(3,t171513),(7,t171514),(9,t171515)])
theorem t136726_ok : checkTreeNode 12 85 12 [1,6,3,0,5,11,4,0,8,0,2] [] [] t136726 = true := by
  dsimp only [t136726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171512_ok,t171513_ok,t171514_ok,t171515_ok]
  decide +kernel
def t136725 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t136725_ok : checkTreeNode 12 85 12 [1,6,3,11,5,0,4,0,8,0,2] [] [] t136725 = true := by
  decide +kernel
def t136724 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t136724_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,4,0,8,0,2] [11] [] t136724 = true := by
  decide +kernel
def t136723 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t136723_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,4,8,0,11,2] [] [] t136723 = true := by
  decide +kernel
def t136722 : CertTree := (.advance 6 8 t171511)
theorem t136722_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,4,8,11,0,2] [] [] t136722 = true := by
  dsimp only [t136722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171511_ok]
  decide +kernel
def t136721 : CertTree := (.dual 8 [(1,p 0x2eb92940949c58a41842082102),(2,p 0x5c94a42108)] [])
theorem t136721_ok : checkTreeNode 12 85 12 [1,6,3,0,5,11,4,8,0,0,2] [] [] t136721 = true := by
  decide +kernel
def t136720 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t136720_ok : checkTreeNode 12 85 12 [1,6,3,11,5,0,4,8,0,0,2] [] [] t136720 = true := by
  decide +kernel
def t136719 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t136719_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,4,8,0,0,2] [11] [] t136719 = true := by
  decide +kernel
def t98121 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t98121_ok : checkTreeNode 12 85 11 [1,0,3,0,7,0,4,5,10,6,2] [] [] t98121 = true := by
  decide +kernel
def t98120 : CertTree := (.branch false t136741 [(1,t136742),(3,t136743),(8,t136744)])
theorem t98120_ok : checkTreeNode 12 85 11 [1,0,3,0,7,10,4,5,0,6,2] [] [] t98120 = true := by
  dsimp only [t98120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136741_ok,t136742_ok,t136743_ok,t136744_ok]
  decide +kernel
def t98119 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t98119_ok : checkTreeNode 12 85 11 [1,0,3,10,7,0,4,5,0,6,2] [] [] t98119 = true := by
  decide +kernel
def t98118 : CertTree := (.advance 0 2 t136740)
theorem t98118_ok : checkTreeNode 12 85 11 [1,10,3,0,7,0,4,5,0,6,2] [] [] t98118 = true := by
  dsimp only [t98118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136740_ok]
  decide +kernel
def t98117 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t98117_ok : checkTreeNode 12 85 11 [1,0,3,0,7,0,4,5,0,6,2] [10] [] t98117 = true := by
  decide +kernel
def t98116 : CertTree := (.branch false t136735 [(1,t136736),(4,t136737),(5,t136738),(8,t136739)])
theorem t98116_ok : checkTreeNode 12 85 11 [1,0,3,7,0,0,4,5,0,6,2] [] [] t98116 = true := by
  dsimp only [t98116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136735_ok,t136736_ok,t136737_ok,t136738_ok,t136739_ok]
  decide +kernel
def t98115 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t98115_ok : checkTreeNode 12 85 11 [1,0,3,0,0,5,4,10,7,6,2] [] [] t98115 = true := by
  decide +kernel
def t98114 : CertTree := (.conflictDup 4 6 8 11)
theorem t98114_ok : checkTreeNode 12 85 11 [1,0,3,0,10,5,4,0,7,6,2] [] [] t98114 = true := by
  decide +kernel
def t98113 : CertTree := (.conflictDup 2 4 8 10)
theorem t98113_ok : checkTreeNode 12 85 11 [1,0,3,10,0,5,4,0,7,6,2] [] [] t98113 = true := by
  decide +kernel
def t98112 : CertTree := (.conflictDup 1 3 8 10)
theorem t98112_ok : checkTreeNode 12 85 11 [1,10,3,0,0,5,4,0,7,6,2] [] [] t98112 = true := by
  decide +kernel
def t98111 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t98111_ok : checkTreeNode 12 85 11 [1,0,3,0,0,5,4,0,7,6,2] [10] [] t98111 = true := by
  decide +kernel
def t98110 : CertTree := (.branch false t136730 [(1,t136731),(4,t136732),(7,t136733),(8,t136734)])
theorem t98110_ok : checkTreeNode 12 85 11 [1,0,3,7,0,5,4,0,0,6,2] [] [] t98110 = true := by
  dsimp only [t98110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136730_ok,t136731_ok,t136732_ok,t136733_ok,t136734_ok]
  decide +kernel
def t98109 : CertTree := (.conflictDup 4 7 8 11)
theorem t98109_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,4,7,10,6,2] [] [] t98109 = true := by
  decide +kernel
def t98108 : CertTree := (.conflictDup 2 4 5 7)
theorem t98108_ok : checkTreeNode 12 85 11 [1,0,3,10,5,9,4,7,0,6,2] [] [] t98108 = true := by
  decide +kernel
def t98107 : CertTree := (.conflictDup 0 2 6 8)
theorem t98107_ok : checkTreeNode 12 85 11 [1,10,3,0,5,9,4,7,0,6,2] [] [] t98107 = true := by
  decide +kernel
def t98106 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98106_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,4,7,0,6,2] [10] [] t98106 = true := by
  decide +kernel
def t98105 : CertTree := (.advance 6 8 t136729)
theorem t98105_ok : checkTreeNode 12 85 11 [1,9,3,0,5,0,4,7,0,6,2] [] [] t98105 = true := by
  dsimp only [t98105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136729_ok]
  decide +kernel
def t98104 : CertTree := (.branch false t136724 [(3,t136725),(5,t136726),(7,t136727),(9,t136728)])
theorem t98104_ok : checkTreeNode 12 85 11 [1,6,3,0,5,0,4,0,8,0,2] [] [] t98104 = true := by
  dsimp only [t98104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136724_ok,t136725_ok,t136726_ok,t136727_ok,t136728_ok]
  decide +kernel
def t98103 : CertTree := (.branch false t136719 [(3,t136720),(5,t136721),(8,t136722),(9,t136723)])
theorem t98103_ok : checkTreeNode 12 85 11 [1,6,3,0,5,0,4,8,0,0,2] [] [] t98103 = true := by
  dsimp only [t98103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136719_ok,t136720_ok,t136721_ok,t136722_ok,t136723_ok]
  decide +kernel
def t60247 : CertTree := (.branch false t98117 [(1,t98118),(3,t98119),(5,t98120),(8,t98121)])
theorem t60247_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,4,5,0,6,2] [] [] t60247 = true := by
  dsimp only [t60247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98117_ok,t98118_ok,t98119_ok,t98120_ok,t98121_ok]
  decide +kernel
def t60246 : CertTree := (.advance 2 4 t98116)
theorem t60246_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,4,5,0,6,2] [] [] t60246 = true := by
  dsimp only [t60246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98116_ok]
  decide +kernel
def t60245 : CertTree := (.branch false t98111 [(1,t98112),(3,t98113),(4,t98114),(7,t98115)])
theorem t60245_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,4,0,7,6,2] [] [] t60245 = true := by
  dsimp only [t60245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98111_ok,t98112_ok,t98113_ok,t98114_ok,t98115_ok]
  decide +kernel
def t60244 : CertTree := (.advance 2 4 t98110)
theorem t60244_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,4,0,0,6,2] [] [] t60244 = true := by
  dsimp only [t60244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98110_ok]
  decide +kernel
def t60243 : CertTree := (.conflictDup 6 8 8 10)
theorem t60243_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,4,9,7,6,2] [] [] t60243 = true := by
  decide +kernel
def t60242 : CertTree := (.conflictDup 5 7 8 10)
theorem t60242_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,4,0,7,6,2] [] [] t60242 = true := by
  decide +kernel
def t60241 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t60241_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,4,0,7,6,2] [] [] t60241 = true := by
  decide +kernel
def t60240 : CertTree := (.conflictDup 0 3 8 10)
theorem t60240_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,4,0,7,6,2] [] [] t60240 = true := by
  decide +kernel
def t60239 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60239_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,4,0,7,6,2] [9] [] t60239 = true := by
  decide +kernel
def t60238 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t60238_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,4,7,9,6,2] [] [] t60238 = true := by
  decide +kernel
def t60237 : CertTree := (.branch false t98106 [(1,t98107),(3,t98108),(8,t98109)])
theorem t60237_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,4,7,0,6,2] [] [] t60237 = true := by
  dsimp only [t60237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98106_ok,t98107_ok,t98108_ok,t98109_ok]
  decide +kernel
def t60236 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60236_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,4,7,0,6,2] [] [] t60236 = true := by
  decide +kernel
def t60235 : CertTree := (.advance 0 2 t98105)
theorem t60235_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,4,7,0,6,2] [] [] t60235 = true := by
  dsimp only [t60235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98105_ok]
  decide +kernel
def t60234 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60234_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,4,7,0,6,2] [9] [] t60234 = true := by
  decide +kernel
def t60233 : CertTree := (.dual 20 [(1,p 0x2e5a0e2d0612828f1c83162882),(2,p 0x890838b10830e1882),(1,p 0x890838910830e1882)] [])
theorem t60233_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,4,0,9,6,2] [] [] t60233 = true := by
  decide +kernel
def t60232 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x16948910830e1882),(909,p 0x14948910830e1882)] [])
theorem t60232_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,4,9,0,6,2] [] [] t60232 = true := by
  decide +kernel
def t60231 : CertTree := (.conflictDup 2 4 4 6)
theorem t60231_ok : checkTreeNode 12 85 10 [1,0,3,9,5,7,4,0,0,6,2] [] [] t60231 = true := by
  decide +kernel
def t60230 : CertTree := (.conflictDup 1 3 4 6)
theorem t60230_ok : checkTreeNode 12 85 10 [1,9,3,0,5,7,4,0,0,6,2] [] [] t60230 = true := by
  decide +kernel
def t60229 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60229_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,4,0,0,6,2] [9] [] t60229 = true := by
  decide +kernel
def t60228 : CertTree := (.conflictDup 0 3 9 11)
theorem t60228_ok : checkTreeNode 12 85 10 [1,7,3,0,5,0,4,0,6,9,2] [] [] t60228 = true := by
  decide +kernel
def t60227 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t60227_ok : checkTreeNode 12 85 10 [1,7,3,0,5,0,4,9,6,0,2] [] [] t60227 = true := by
  decide +kernel
def t60226 : CertTree := (.dual 5000 [(156,p 0xb96a4972d0712830941478e41862083102),(313,p 0xb96a4932507162106),(625,p 0xb96a4932107162106)] [])
theorem t60226_ok : checkTreeNode 12 85 10 [1,7,3,0,5,9,4,0,6,0,2] [] [] t60226 = true := by
  decide +kernel
def t60225 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60225_ok : checkTreeNode 12 85 10 [1,7,3,9,5,0,4,0,6,0,2] [] [] t60225 = true := by
  decide +kernel
def t60224 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t60224_ok : checkTreeNode 12 85 10 [1,7,3,0,5,0,4,0,6,0,2] [9] [] t60224 = true := by
  decide +kernel
def t60223 : CertTree := (.advance 0 3 t98104)
theorem t60223_ok : checkTreeNode 12 85 10 [1,6,3,0,5,0,4,0,8,0,2] [] [] t60223 = true := by
  dsimp only [t60223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98104_ok]
  decide +kernel
def t60222 : CertTree := (.advance 0 3 t98103)
theorem t60222_ok : checkTreeNode 12 85 10 [1,6,3,0,5,0,4,8,0,0,2] [] [] t60222 = true := by
  dsimp only [t60222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98103_ok]
  decide +kernel
def t31919 : CertTree := (.advance 6 8 t60247)
theorem t31919_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,4,5,0,6,2] [] [] t31919 = true := by
  dsimp only [t31919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60247_ok]
  decide +kernel
def t31918 : CertTree := (.advance 6 8 t60246)
theorem t31918_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,4,5,0,6,2] [] [] t31918 = true := by
  dsimp only [t31918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60246_ok]
  decide +kernel
def t31917 : CertTree := (.advance 5 7 t60245)
theorem t31917_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,4,0,7,6,2] [] [] t31917 = true := by
  dsimp only [t31917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60245_ok]
  decide +kernel
def t31916 : CertTree := (.advance 5 7 t60244)
theorem t31916_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,4,0,0,6,2] [] [] t31916 = true := by
  dsimp only [t31916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60244_ok]
  decide +kernel
def t31915 : CertTree := (.conflictDup 2 4 9 11)
theorem t31915_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,4,0,6,8,2] [] [] t31915 = true := by
  decide +kernel
def t31914 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394818a3162882),(1,p 0x2e5a922d481e314814a3122082),(2,p 0x172d4916a40f18a4122082),(3,p 0xb96a48d14a40e1882),(1,p 0x5a9414a50a1082)] [])
theorem t31914_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,4,8,6,0,2] [] [] t31914 = true := by
  decide +kernel
def t31913 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t31913_ok : checkTreeNode 12 85 9 [1,0,3,7,8,5,4,0,6,0,2] [] [] t31913 = true := by
  decide +kernel
def t31912 : CertTree := (.conflictDup 0 2 5 7)
theorem t31912_ok : checkTreeNode 12 85 9 [1,8,3,7,0,5,4,0,6,0,2] [] [] t31912 = true := by
  decide +kernel
def t31911 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t31911_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,4,0,6,0,2] [8] [] t31911 = true := by
  decide +kernel
def t31910 : CertTree := (.branch false t60239 [(1,t60240),(3,t60241),(5,t60242),(7,t60243)])
theorem t31910_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,4,0,7,6,2] [] [] t31910 = true := by
  dsimp only [t31910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60239_ok,t60240_ok,t60241_ok,t60242_ok,t60243_ok]
  decide +kernel
def t31909 : CertTree := (.branch false t60234 [(1,t60235),(3,t60236),(5,t60237),(8,t60238)])
theorem t31909_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,4,7,0,6,2] [] [] t31909 = true := by
  dsimp only [t31909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60234_ok,t60235_ok,t60236_ok,t60237_ok,t60238_ok]
  decide +kernel
def t31908 : CertTree := (.branch false t60229 [(1,t60230),(3,t60231),(7,t60232),(8,t60233)])
theorem t31908_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,4,0,0,6,2] [] [] t31908 = true := by
  dsimp only [t31908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60229_ok,t60230_ok,t60231_ok,t60232_ok,t60233_ok]
  decide +kernel
def t31907 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t31907_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,4,8,6,7,2] [] [] t31907 = true := by
  decide +kernel
def t31906 : CertTree := (.conflictDup 4 6 8 10)
theorem t31906_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,4,0,6,7,2] [] [] t31906 = true := by
  decide +kernel
def t31905 : CertTree := (.conflictDup 3 5 8 10)
theorem t31905_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,4,0,6,7,2] [] [] t31905 = true := by
  decide +kernel
def t31904 : CertTree := (.conflictDup 0 2 9 11)
theorem t31904_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,4,0,6,7,2] [] [] t31904 = true := by
  decide +kernel
def t31903 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t31903_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,4,0,6,7,2] [8] [] t31903 = true := by
  decide +kernel
def t31902 : CertTree := (.branch false t60224 [(3,t60225),(5,t60226),(7,t60227),(9,t60228)])
theorem t31902_ok : checkTreeNode 12 85 9 [1,7,3,0,5,0,4,0,6,0,2] [] [] t31902 = true := by
  dsimp only [t31902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60224_ok,t60225_ok,t60226_ok,t60227_ok,t60228_ok]
  decide +kernel
def t31901 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t31901_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,4,6,8,7,2] [] [] t31901 = true := by
  decide +kernel
def t31900 : CertTree := (.dual 10002 [(265,p 0x5cb4a05a4e2d2616929120831e3882),(114,p 0x5cb4a05a4e252612928b14830e1882),(1591,p 0xa92940b10830e1882)] [])
theorem t31900_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,4,6,0,7,2] [] [] t31900 = true := by
  decide +kernel
def t31899 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e448314318818c3162882),(1,p 0x5cb4a04a4e448314318818c3162882)] [])
theorem t31899_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,4,6,0,7,2] [] [] t31899 = true := by
  decide +kernel
def t31898 : CertTree := (.conflictDup 0 2 9 11)
theorem t31898_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,4,6,0,7,2] [] [] t31898 = true := by
  decide +kernel
def t31897 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t31897_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,4,6,0,7,2] [8] [] t31897 = true := by
  decide +kernel
def t31896 : CertTree := (.conflictDup 0 3 9 11)
theorem t31896_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,4,0,0,8,2] [] [] t31896 = true := by
  decide +kernel
def t31895 : CertTree := (.advance 1 3 t60223)
theorem t31895_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,4,0,8,0,2] [] [] t31895 = true := by
  dsimp only [t31895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60223_ok]
  decide +kernel
def t31894 : CertTree := (.advance 1 3 t60222)
theorem t31894_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,4,8,0,0,2] [] [] t31894 = true := by
  dsimp only [t31894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60222_ok]
  decide +kernel
def t31893 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(1538,p 0x5d344841c2108),(1923,p 0x174c84202108)] [])
theorem t31893_ok : checkTreeNode 12 85 9 [1,6,3,0,5,8,4,0,0,0,2] [] [] t31893 = true := by
  decide +kernel
def t31892 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t31892_ok : checkTreeNode 12 85 9 [1,6,3,8,5,0,4,0,0,0,2] [] [] t31892 = true := by
  decide +kernel
def t31891 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t31891_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,4,0,0,0,2] [8] [] t31891 = true := by
  decide +kernel
def t15951 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t15951_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,4,5,7,6,2] [] [] t15951 = true := by
  decide +kernel
def t15950 : CertTree := (.dual 9998 [(312,p 0xb96940b49c5a4c44f1c83162882),(417,p 0xb96940b49c5a4c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t15950_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,4,5,0,6,2] [] [] t15950 = true := by
  decide +kernel
def t15949 : CertTree := (.advance 9 11 t31919)
theorem t15949_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,4,5,0,6,2] [] [] t15949 = true := by
  dsimp only [t15949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31919_ok]
  decide +kernel
def t15948 : CertTree := (.advance 9 11 t31918)
theorem t15948_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,4,5,0,6,2] [] [] t15948 = true := by
  dsimp only [t15948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31918_ok]
  decide +kernel
def t15947 : CertTree := (.conflictDup 0 2 9 11)
theorem t15947_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,4,5,0,6,2] [] [] t15947 = true := by
  decide +kernel
def t15946 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t15946_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,4,5,0,6,2] [7] [] t15946 = true := by
  decide +kernel
def t15945 : CertTree := (.conflictDup 6 8 9 11)
theorem t15945_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,4,5,0,7,2] [] [] t15945 = true := by
  decide +kernel
def t15944 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15944_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,4,5,7,0,2] [] [] t15944 = true := by
  decide +kernel
def t15943 : CertTree := (.dual 10006 [(417,p 0x175cb4a05a4e2d2616929120831e3882),(1250,p 0x2e5a5214840e1882)] [])
theorem t15943_ok : checkTreeNode 12 85 8 [1,0,3,0,6,7,4,5,0,0,2] [] [] t15943 = true := by
  decide +kernel
def t15942 : CertTree := (.dual 10000 [(117,p 0x175cb4a05a4e4c831439881cc3162882),(430,p 0x175cb4a05a4e4c8314398818c3162882),(117,p 0x175cb4a05a4e448314398818c3162882),(78,p 0x5d72d281693911cc5122082),(860,p 0xb96948f18c50e1882),(195,p 0x2e4a521cc60e1882),(234,p 0x5294)] [])
theorem t15942_ok : checkTreeNode 12 85 8 [1,0,3,7,6,0,4,5,0,0,2] [] [] t15942 = true := by
  decide +kernel
def t15941 : CertTree := (.dual 11 [(1,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x5c94a4318c),(1,p 0x5294)] [])
theorem t15941_ok : checkTreeNode 12 85 8 [1,7,3,0,6,0,4,5,0,0,2] [] [] t15941 = true := by
  decide +kernel
def t15940 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t15940_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,4,5,0,0,2] [7] [] t15940 = true := by
  decide +kernel
def t15939 : CertTree := (.advance 9 11 t31917)
theorem t15939_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,4,0,7,6,2] [] [] t15939 = true := by
  dsimp only [t15939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31917_ok]
  decide +kernel
def t15938 : CertTree := (.dual 9998 [(312,p 0xb96940b49c5a4c44f1c83162882),(417,p 0xb96940b49c5a4c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t15938_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,4,7,0,6,2] [] [] t15938 = true := by
  decide +kernel
def t15937 : CertTree := (.dual 10000 [(245,p 0xbae5a0e2d0616829120831e3882),(147,p 0xbae5a0e2d0612828f1c83162882),(588,p 0x5d1210710830b10830e1882),(295,p 0x2e890838b10830e1882),(588,p 0x2e890838910830e1882)] [])
theorem t15937_ok : checkTreeNode 12 85 8 [1,0,3,0,7,5,4,0,0,6,2] [] [] t15937 = true := by
  decide +kernel
def t15936 : CertTree := (.advance 9 11 t31916)
theorem t15936_ok : checkTreeNode 12 85 8 [1,0,3,7,0,5,4,0,0,6,2] [] [] t15936 = true := by
  dsimp only [t15936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31916_ok]
  decide +kernel
def t15935 : CertTree := (.conflictDup 0 2 9 11)
theorem t15935_ok : checkTreeNode 12 85 8 [1,7,3,0,0,5,4,0,0,6,2] [] [] t15935 = true := by
  decide +kernel
def t15934 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t15934_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,4,0,0,6,2] [7] [] t15934 = true := by
  decide +kernel
def t15933 : CertTree := (.conflictDup 5 7 9 11)
theorem t15933_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,4,0,6,7,2] [] [] t15933 = true := by
  decide +kernel
def t15932 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t15932_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,4,7,6,0,2] [] [] t15932 = true := by
  decide +kernel
def t15931 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15931_ok : checkTreeNode 12 85 8 [1,0,3,0,7,5,4,0,6,0,2] [] [] t15931 = true := by
  decide +kernel
def t15930 : CertTree := (.branch false t31911 [(1,t31912),(4,t31913),(7,t31914),(9,t31915)])
theorem t15930_ok : checkTreeNode 12 85 8 [1,0,3,7,0,5,4,0,6,0,2] [] [] t15930 = true := by
  dsimp only [t15930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31911_ok,t31912_ok,t31913_ok,t31914_ok,t31915_ok]
  decide +kernel
def t15929 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(555,p 0x2e5a924c841c7922106),(556,p 0x2d4a1a2108),(555,p 0x294a)] [])
theorem t15929_ok : checkTreeNode 12 85 8 [1,7,3,0,0,5,4,0,6,0,2] [] [] t15929 = true := by
  decide +kernel
def t15928 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t15928_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,4,0,6,0,2] [7] [] t15928 = true := by
  decide +kernel
def t15927 : CertTree := (.advance 9 11 t31910)
theorem t15927_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,0,7,6,2] [] [] t15927 = true := by
  dsimp only [t15927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31910_ok]
  decide +kernel
def t15926 : CertTree := (.advance 9 11 t31909)
theorem t15926_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,7,0,6,2] [] [] t15926 = true := by
  dsimp only [t15926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31909_ok]
  decide +kernel
def t15925 : CertTree := (.advance 9 11 t31908)
theorem t15925_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,4,0,0,6,2] [] [] t15925 = true := by
  dsimp only [t15925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31908_ok]
  decide +kernel
def t15924 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t15924_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,4,0,0,6,2] [] [] t15924 = true := by
  decide +kernel
def t15923 : CertTree := (.conflictDup 0 2 9 11)
theorem t15923_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,4,0,0,6,2] [] [] t15923 = true := by
  decide +kernel
def t15922 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t15922_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,0,0,6,2] [7] [] t15922 = true := by
  decide +kernel
def t15921 : CertTree := (.branch false t31903 [(1,t31904),(3,t31905),(5,t31906),(7,t31907)])
theorem t15921_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,0,6,7,2] [] [] t15921 = true := by
  dsimp only [t15921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31903_ok,t31904_ok,t31905_ok,t31906_ok,t31907_ok]
  decide +kernel
def t15920 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15920_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,7,6,0,2] [] [] t15920 = true := by
  decide +kernel
def t15919 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15919_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,4,0,6,0,2] [] [] t15919 = true := by
  decide +kernel
def t15918 : CertTree := (.dual 10000 [(117,p 0x172d492e5a0e4c831439881cc3162882),(430,p 0x172d492e5a0e4c8314398818c3162882),(117,p 0x172d492e5a0e448314398818c3162882),(78,p 0x5cb524b9683911cc5122082),(860,p 0x5cb524890838f18c50e1882),(195,p 0x2d4a22420e1cc60e1882),(234,p 0x5294)] [])
theorem t15918_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,4,0,6,0,2] [] [] t15918 = true := by
  decide +kernel
def t15917 : CertTree := (.advance 0 2 t31902)
theorem t15917_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,4,0,6,0,2] [] [] t15917 = true := by
  dsimp only [t15917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31902_ok]
  decide +kernel
def t15916 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t15916_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,0,6,0,2] [7] [] t15916 = true := by
  decide +kernel
def t15915 : CertTree := (.branch false t31897 [(1,t31898),(3,t31899),(5,t31900),(8,t31901)])
theorem t15915_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,6,0,7,2] [] [] t15915 = true := by
  dsimp only [t15915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31897_ok,t31898_ok,t31899_ok,t31900_ok,t31901_ok]
  decide +kernel
def t15914 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15914_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,6,7,0,2] [] [] t15914 = true := by
  decide +kernel
def t15913 : CertTree := (.dual 10006 [(417,p 0x175cb4a05a4e2d2616929120831e3882),(1250,p 0x2e5a5214840e1882)] [])
theorem t15913_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,4,6,0,0,2] [] [] t15913 = true := by
  decide +kernel
def t15912 : CertTree := (.conflictDup 2 4 6 8)
theorem t15912_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,4,6,0,0,2] [] [] t15912 = true := by
  decide +kernel
def t15911 : CertTree := (.conflictDup 1 3 6 8)
theorem t15911_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,4,6,0,0,2] [] [] t15911 = true := by
  decide +kernel
def t15910 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t15910_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,4,6,0,0,2] [7] [] t15910 = true := by
  decide +kernel
def t15909 : CertTree := (.branch false t31891 [(3,t31892),(5,t31893),(7,t31894),(8,t31895),(9,t31896)])
theorem t15909_ok : checkTreeNode 12 85 8 [1,6,3,0,5,0,4,0,0,0,2] [] [] t15909 = true := by
  dsimp only [t15909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31891_ok,t31892_ok,t31893_ok,t31894_ok,t31895_ok,t31896_ok]
  decide +kernel
def t7361 : CertTree := (.branch false t15946 [(1,t15947),(3,t15948),(4,t15949),(5,t15950),(8,t15951)])
theorem t7361_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,5,0,6,2] [] [] t7361 = true := by
  dsimp only [t7361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15946_ok,t15947_ok,t15948_ok,t15949_ok,t15950_ok,t15951_ok]
  decide +kernel
def t7360 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39344f1883162882),(181,p 0x2e5a922d4816a39344b1483162882),(115,p 0x2e5a922d4816a39344b1483122082),(181,p 0x2e5a922d4816a39144b1483122082),(148,p 0x16a5112c910830e1882),(148,p 0x5a9444b10840e1882),(543,p 0x5a9434b10840a1082),(148,p 0x16a50d14a50a1082)] [])
theorem t7360_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,5,6,0,2] [] [] t7360 = true := by
  decide +kernel
def t7359 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7359_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,4,5,0,0,2] [] [] t7359 = true := by
  decide +kernel
def t7358 : CertTree := (.branch false t15940 [(1,t15941),(3,t15942),(5,t15943),(8,t15944),(9,t15945)])
theorem t7358_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,4,5,0,0,2] [] [] t7358 = true := by
  dsimp only [t7358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15940_ok,t15941_ok,t15942_ok,t15943_ok,t15944_ok,t15945_ok]
  decide +kernel
def t7357 : CertTree := (.conflictDup 2 4 6 8)
theorem t7357_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,4,5,0,0,2] [] [] t7357 = true := by
  decide +kernel
def t7356 : CertTree := (.conflictDup 1 3 6 8)
theorem t7356_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,4,5,0,0,2] [] [] t7356 = true := by
  decide +kernel
def t7355 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f1883162882),(1,p 0x5d72d281293913cd1483122082),(2,p 0x2eb9694113cd1083122082),(3,p 0x2e5a523cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t7355_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,4,5,0,0,2] [6] [] t7355 = true := by
  decide +kernel
def t7354 : CertTree := (.branch false t15934 [(1,t15935),(3,t15936),(4,t15937),(7,t15938),(8,t15939)])
theorem t7354_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,4,0,0,6,2] [] [] t7354 = true := by
  dsimp only [t7354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15934_ok,t15935_ok,t15936_ok,t15937_ok,t15938_ok,t15939_ok]
  decide +kernel
def t7353 : CertTree := (.branch false t15928 [(1,t15929),(3,t15930),(4,t15931),(7,t15932),(9,t15933)])
theorem t7353_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,4,0,6,0,2] [] [] t7353 = true := by
  dsimp only [t7353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15928_ok,t15929_ok,t15930_ok,t15931_ok,t15932_ok,t15933_ok]
  decide +kernel
def t7352 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7352_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,4,6,0,0,2] [] [] t7352 = true := by
  decide +kernel
def t7351 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7351_ok : checkTreeNode 12 85 7 [1,0,3,0,6,5,4,0,0,0,2] [] [] t7351 = true := by
  decide +kernel
def t7350 : CertTree := (.conflictDup 2 4 5 7)
theorem t7350_ok : checkTreeNode 12 85 7 [1,0,3,6,0,5,4,0,0,0,2] [] [] t7350 = true := by
  decide +kernel
def t7349 : CertTree := (.conflictDup 1 3 5 7)
theorem t7349_ok : checkTreeNode 12 85 7 [1,6,3,0,0,5,4,0,0,0,2] [] [] t7349 = true := by
  decide +kernel
def t7348 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t7348_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,4,0,0,0,2] [6] [] t7348 = true := by
  decide +kernel
def t7347 : CertTree := (.branch false t15922 [(1,t15923),(3,t15924),(5,t15925),(7,t15926),(8,t15927)])
theorem t7347_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,4,0,0,6,2] [] [] t7347 = true := by
  dsimp only [t7347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15922_ok,t15923_ok,t15924_ok,t15925_ok,t15926_ok,t15927_ok]
  decide +kernel
def t7346 : CertTree := (.branch false t15916 [(1,t15917),(3,t15918),(5,t15919),(7,t15920),(9,t15921)])
theorem t7346_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,4,0,6,0,2] [] [] t7346 = true := by
  dsimp only [t7346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15916_ok,t15917_ok,t15918_ok,t15919_ok,t15920_ok,t15921_ok]
  decide +kernel
def t7345 : CertTree := (.branch false t15910 [(1,t15911),(3,t15912),(5,t15913),(8,t15914),(9,t15915)])
theorem t7345_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,4,6,0,0,2] [] [] t7345 = true := by
  dsimp only [t7345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15910_ok,t15911_ok,t15912_ok,t15913_ok,t15914_ok,t15915_ok]
  decide +kernel
def t7344 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7344_ok : checkTreeNode 12 85 7 [1,0,3,0,5,6,4,0,0,0,2] [] [] t7344 = true := by
  decide +kernel
def t7343 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4c831439881cc3162882),(430,p 0x2ebae5a0e4c8314398818c3162882),(117,p 0x2ebae5a0e448314398818c3162882),(78,p 0xbaeb9683911cc5122082),(860,p 0xbae890838f18c50e1882),(195,p 0x2e9a2420e1cc60e1882),(234,p 0x5294)] [])
theorem t7343_ok : checkTreeNode 12 85 7 [1,0,3,6,5,0,4,0,0,0,2] [] [] t7343 = true := by
  decide +kernel
def t7342 : CertTree := (.advance 0 2 t15909)
theorem t7342_ok : checkTreeNode 12 85 7 [1,6,3,0,5,0,4,0,0,0,2] [] [] t7342 = true := by
  dsimp only [t7342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15909_ok]
  decide +kernel
def t7341 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t7341_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,4,0,0,0,2] [6] [] t7341 = true := by
  decide +kernel
def t2869 : CertTree := (.branch false t7355 [(1,t7356),(3,t7357),(4,t7358),(5,t7359),(8,t7360),(9,t7361)])
theorem t2869_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,4,5,0,0,2] [] [] t2869 = true := by
  dsimp only [t2869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7355_ok,t7356_ok,t7357_ok,t7358_ok,t7359_ok,t7360_ok,t7361_ok]
  decide +kernel
def t2868 : CertTree := (.branch false t7348 [(1,t7349),(3,t7350),(4,t7351),(7,t7352),(8,t7353),(9,t7354)])
theorem t2868_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,4,0,0,0,2] [] [] t2868 = true := by
  dsimp only [t2868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7348_ok,t7349_ok,t7350_ok,t7351_ok,t7352_ok,t7353_ok,t7354_ok]
  decide +kernel
def t2867 : CertTree := (.branch false t7341 [(1,t7342),(3,t7343),(5,t7344),(7,t7345),(8,t7346),(9,t7347)])
theorem t2867_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,4,0,0,0,2] [] [] t2867 = true := by
  dsimp only [t2867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7341_ok,t7342_ok,t7343_ok,t7344_ok,t7345_ok,t7346_ok,t7347_ok]
  decide +kernel
end Pure12L85
