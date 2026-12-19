import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210511 : CertTree := (.conflictDup 4 7 8 11)
theorem t210511_ok : checkTreeNode 12 85 17 [1,9,3,0,4,11,8,6,16,5,2] [] [] t210511 = true := by
  decide +kernel
def t210510 : CertTree := (.conflictDup 2 4 5 7)
theorem t210510_ok : checkTreeNode 12 85 17 [1,9,3,16,4,11,8,6,0,5,2] [] [] t210510 = true := by
  decide +kernel
def t210509 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210509_ok : checkTreeNode 12 85 17 [1,9,3,0,4,11,8,6,0,5,2] [16] [] t210509 = true := by
  decide +kernel
def t210508 : CertTree := (.conflictDup 5 8 8 11)
theorem t210508_ok : checkTreeNode 12 85 17 [1,10,3,0,4,8,9,6,16,5,2] [] [] t210508 = true := by
  decide +kernel
def t210507 : CertTree := (.conflictDup 2 5 5 8)
theorem t210507_ok : checkTreeNode 12 85 17 [1,10,3,16,4,8,9,6,0,5,2] [] [] t210507 = true := by
  decide +kernel
def t210506 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210506_ok : checkTreeNode 12 85 17 [1,10,3,0,4,8,9,6,0,5,2] [16] [] t210506 = true := by
  decide +kernel
def t210505 : CertTree := (.conflictDup 3 5 8 11)
theorem t210505_ok : checkTreeNode 12 85 17 [1,8,3,16,4,10,15,6,13,5,2] [] [] t210505 = true := by
  decide +kernel
def t210504 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210504_ok : checkTreeNode 12 85 17 [1,8,3,0,4,10,15,6,13,5,2] [16] [] t210504 = true := by
  decide +kernel
def t210503 : CertTree := (.conflictDup 3 5 8 10)
theorem t210503_ok : checkTreeNode 12 85 17 [1,8,3,16,4,10,13,6,15,5,2] [] [] t210503 = true := by
  decide +kernel
def t210502 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210502_ok : checkTreeNode 12 85 17 [1,8,3,0,4,10,13,6,15,5,2] [16] [] t210502 = true := by
  decide +kernel
def t210501 : CertTree := (.conflictDup 4 7 8 10)
theorem t210501_ok : checkTreeNode 12 85 17 [1,9,3,0,4,11,6,8,16,5,2] [] [] t210501 = true := by
  decide +kernel
def t210500 : CertTree := (.conflictDup 0 4 4 8)
theorem t210500_ok : checkTreeNode 12 85 17 [1,9,3,16,4,11,6,8,0,5,2] [] [] t210500 = true := by
  decide +kernel
def t210499 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210499_ok : checkTreeNode 12 85 17 [1,9,3,0,4,11,6,8,0,5,2] [16] [] t210499 = true := by
  decide +kernel
def t210498 : CertTree := (.conflictDup 0 4 7 10)
theorem t210498_ok : checkTreeNode 12 85 17 [1,8,3,16,4,14,6,13,10,5,2] [] [] t210498 = true := by
  decide +kernel
def t210497 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210497_ok : checkTreeNode 12 85 17 [1,8,3,0,4,14,6,13,10,5,2] [16] [] t210497 = true := by
  decide +kernel
def t209100 : CertTree := (.branch false t210509 [(3,t210510),(8,t210511)])
theorem t209100_ok : checkTreeNode 12 85 16 [1,9,3,0,4,11,8,6,0,5,2] [] [] t209100 = true := by
  dsimp only [t209100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210509_ok,t210510_ok,t210511_ok]
  decide +kernel
def t209099 : CertTree := (.branch false t210506 [(3,t210507),(8,t210508)])
theorem t209099_ok : checkTreeNode 12 85 16 [1,10,3,0,4,8,9,6,0,5,2] [] [] t209099 = true := by
  dsimp only [t209099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210506_ok,t210507_ok,t210508_ok]
  decide +kernel
def t209098 : CertTree := (.branch false t210504 [(3,t210505)])
theorem t209098_ok : checkTreeNode 12 85 16 [1,8,3,0,4,10,15,6,13,5,2] [] [] t209098 = true := by
  dsimp only [t209098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210504_ok,t210505_ok]
  decide +kernel
def t209097 : CertTree := (.conflictDup 2 4 8 10)
theorem t209097_ok : checkTreeNode 12 85 16 [1,8,3,15,4,10,0,6,13,5,2] [] [] t209097 = true := by
  decide +kernel
def t209096 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209096_ok : checkTreeNode 12 85 16 [1,8,3,0,4,10,0,6,13,5,2] [15] [] t209096 = true := by
  decide +kernel
def t209095 : CertTree := (.branch false t210502 [(3,t210503)])
theorem t209095_ok : checkTreeNode 12 85 16 [1,8,3,0,4,10,13,6,15,5,2] [] [] t209095 = true := by
  dsimp only [t209095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210502_ok,t210503_ok]
  decide +kernel
def t209094 : CertTree := (.conflictDup 3 5 6 8)
theorem t209094_ok : checkTreeNode 12 85 16 [1,8,3,15,4,10,13,6,0,5,2] [] [] t209094 = true := by
  decide +kernel
def t209093 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209093_ok : checkTreeNode 12 85 16 [1,8,3,0,4,10,13,6,0,5,2] [15] [] t209093 = true := by
  decide +kernel
def t209092 : CertTree := (.conflictDup 4 6 7 9)
theorem t209092_ok : checkTreeNode 12 85 16 [1,9,3,0,4,15,6,8,11,5,2] [] [] t209092 = true := by
  decide +kernel
def t209091 : CertTree := (.conflictDup 2 4 8 11)
theorem t209091_ok : checkTreeNode 12 85 16 [1,9,3,15,4,0,6,8,11,5,2] [] [] t209091 = true := by
  decide +kernel
def t209090 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209090_ok : checkTreeNode 12 85 16 [1,9,3,0,4,0,6,8,11,5,2] [15] [] t209090 = true := by
  decide +kernel
def t209089 : CertTree := (.branch false t210499 [(3,t210500),(8,t210501)])
theorem t209089_ok : checkTreeNode 12 85 16 [1,9,3,0,4,11,6,8,0,5,2] [] [] t209089 = true := by
  dsimp only [t209089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210499_ok,t210500_ok,t210501_ok]
  decide +kernel
def t209088 : CertTree := (.branch false t210497 [(3,t210498)])
theorem t209088_ok : checkTreeNode 12 85 16 [1,8,3,0,4,14,6,13,10,5,2] [] [] t209088 = true := by
  dsimp only [t209088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210497_ok,t210498_ok]
  decide +kernel
def t204717 : CertTree := (.advance 4 6 t209100)
theorem t204717_ok : checkTreeNode 12 85 15 [1,9,3,0,4,11,8,6,0,5,2] [] [] t204717 = true := by
  dsimp only [t204717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209100_ok]
  decide +kernel
def t204716 : CertTree := (.advance 6 8 t209099)
theorem t204716_ok : checkTreeNode 12 85 15 [1,10,3,0,4,8,9,6,0,5,2] [] [] t204716 = true := by
  dsimp only [t204716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209099_ok]
  decide +kernel
def t204715 : CertTree := (.conflictDup 4 6 8 10)
theorem t204715_ok : checkTreeNode 12 85 15 [1,8,3,0,4,14,10,6,13,5,2] [] [] t204715 = true := by
  decide +kernel
def t204714 : CertTree := (.conflictDup 3 5 8 10)
theorem t204714_ok : checkTreeNode 12 85 15 [1,8,3,14,4,0,10,6,13,5,2] [] [] t204714 = true := by
  decide +kernel
def t204713 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204713_ok : checkTreeNode 12 85 15 [1,8,3,0,4,0,10,6,13,5,2] [14] [] t204713 = true := by
  decide +kernel
def t204712 : CertTree := (.conflictDup 4 7 7 11)
theorem t204712_ok : checkTreeNode 12 85 15 [1,8,3,0,4,13,10,6,14,5,2] [] [] t204712 = true := by
  decide +kernel
def t204711 : CertTree := (.conflictDup 1 5 5 8)
theorem t204711_ok : checkTreeNode 12 85 15 [1,8,3,14,4,13,10,6,0,5,2] [] [] t204711 = true := by
  decide +kernel
def t204710 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204710_ok : checkTreeNode 12 85 15 [1,8,3,0,4,13,10,6,0,5,2] [14] [] t204710 = true := by
  decide +kernel
def t204709 : CertTree := (.branch false t209096 [(3,t209097),(6,t209098)])
theorem t204709_ok : checkTreeNode 12 85 15 [1,8,3,0,4,10,0,6,13,5,2] [] [] t204709 = true := by
  dsimp only [t204709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209096_ok,t209097_ok,t209098_ok]
  decide +kernel
def t204708 : CertTree := (.branch false t209093 [(3,t209094),(8,t209095)])
theorem t204708_ok : checkTreeNode 12 85 15 [1,8,3,0,4,10,13,6,0,5,2] [] [] t204708 = true := by
  dsimp only [t204708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209093_ok,t209094_ok,t209095_ok]
  decide +kernel
def t204707 : CertTree := (.branch false t209090 [(3,t209091),(5,t209092)])
theorem t204707_ok : checkTreeNode 12 85 15 [1,9,3,0,4,0,6,8,11,5,2] [] [] t204707 = true := by
  dsimp only [t204707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209090_ok,t209091_ok,t209092_ok]
  decide +kernel
def t204706 : CertTree := (.advance 4 6 t209089)
theorem t204706_ok : checkTreeNode 12 85 15 [1,9,3,0,4,11,6,8,0,5,2] [] [] t204706 = true := by
  dsimp only [t204706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209089_ok]
  decide +kernel
def t204705 : CertTree := (.advance 8 10 t209088)
theorem t204705_ok : checkTreeNode 12 85 15 [1,8,3,0,4,14,6,13,10,5,2] [] [] t204705 = true := by
  dsimp only [t204705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209088_ok]
  decide +kernel
def t204704 : CertTree := (.conflictDup 2 4 8 11)
theorem t204704_ok : checkTreeNode 12 85 15 [1,8,3,14,4,0,6,13,10,5,2] [] [] t204704 = true := by
  decide +kernel
def t204703 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204703_ok : checkTreeNode 12 85 15 [1,8,3,0,4,0,6,13,10,5,2] [14] [] t204703 = true := by
  decide +kernel
def t204702 : CertTree := (.conflictDup 5 7 8 11)
theorem t204702_ok : checkTreeNode 12 85 15 [1,8,3,0,4,14,6,10,13,5,2] [] [] t204702 = true := by
  decide +kernel
def t204701 : CertTree := (.conflictDup 3 5 8 10)
theorem t204701_ok : checkTreeNode 12 85 15 [1,8,3,14,4,0,6,10,13,5,2] [] [] t204701 = true := by
  decide +kernel
def t204700 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204700_ok : checkTreeNode 12 85 15 [1,8,3,0,4,0,6,10,13,5,2] [14] [] t204700 = true := by
  decide +kernel
def t204699 : CertTree := (.conflictDup 5 7 8 10)
theorem t204699_ok : checkTreeNode 12 85 15 [1,8,3,0,4,13,6,10,14,5,2] [] [] t204699 = true := by
  decide +kernel
def t204698 : CertTree := (.conflictDup 1 5 5 8)
theorem t204698_ok : checkTreeNode 12 85 15 [1,8,3,14,4,13,6,10,0,5,2] [] [] t204698 = true := by
  decide +kernel
def t204697 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204697_ok : checkTreeNode 12 85 15 [1,8,3,0,4,13,6,10,0,5,2] [14] [] t204697 = true := by
  decide +kernel
def t193625 : CertTree := (.advance 6 8 t204717)
theorem t193625_ok : checkTreeNode 12 85 14 [1,9,3,0,4,11,8,6,0,5,2] [] [] t193625 = true := by
  dsimp only [t193625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204717_ok]
  decide +kernel
def t193624 : CertTree := (.advance 0 3 t204716)
theorem t193624_ok : checkTreeNode 12 85 14 [1,10,3,0,4,8,9,6,0,5,2] [] [] t193624 = true := by
  dsimp only [t193624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204716_ok]
  decide +kernel
def t193623 : CertTree := (.branch false t204713 [(3,t204714),(5,t204715)])
theorem t193623_ok : checkTreeNode 12 85 14 [1,8,3,0,4,0,10,6,13,5,2] [] [] t193623 = true := by
  dsimp only [t193623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204713_ok,t204714_ok,t204715_ok]
  decide +kernel
def t193622 : CertTree := (.branch false t204710 [(3,t204711),(8,t204712)])
theorem t193622_ok : checkTreeNode 12 85 14 [1,8,3,0,4,13,10,6,0,5,2] [] [] t193622 = true := by
  dsimp only [t193622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204710_ok,t204711_ok,t204712_ok]
  decide +kernel
def t193621 : CertTree := (.conflictDup 2 4 6 8)
theorem t193621_ok : checkTreeNode 12 85 14 [1,8,3,13,4,0,10,6,0,5,2] [] [] t193621 = true := by
  decide +kernel
def t193620 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t193620_ok : checkTreeNode 12 85 14 [1,8,3,0,4,0,10,6,0,5,2] [13] [] t193620 = true := by
  decide +kernel
def t193619 : CertTree := (.advance 4 6 t204709)
theorem t193619_ok : checkTreeNode 12 85 14 [1,8,3,0,4,10,0,6,13,5,2] [] [] t193619 = true := by
  dsimp only [t193619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204709_ok]
  decide +kernel
def t193618 : CertTree := (.advance 4 6 t204708)
theorem t193618_ok : checkTreeNode 12 85 14 [1,8,3,0,4,10,13,6,0,5,2] [] [] t193618 = true := by
  dsimp only [t193618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204708_ok]
  decide +kernel
def t193617 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t193617_ok : checkTreeNode 12 85 14 [1,8,3,13,4,10,0,6,0,5,2] [] [] t193617 = true := by
  decide +kernel
def t193616 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193616_ok : checkTreeNode 12 85 14 [1,8,3,0,4,10,0,6,0,5,2] [13] [] t193616 = true := by
  decide +kernel
def t193615 : CertTree := (.advance 6 8 t204707)
theorem t193615_ok : checkTreeNode 12 85 14 [1,9,3,0,4,0,6,8,11,5,2] [] [] t193615 = true := by
  dsimp only [t193615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204707_ok]
  decide +kernel
def t193614 : CertTree := (.advance 6 8 t204706)
theorem t193614_ok : checkTreeNode 12 85 14 [1,9,3,0,4,11,6,8,0,5,2] [] [] t193614 = true := by
  dsimp only [t193614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204706_ok]
  decide +kernel
def t193613 : CertTree := (.branch false t204703 [(3,t204704),(5,t204705)])
theorem t193613_ok : checkTreeNode 12 85 14 [1,8,3,0,4,0,6,13,10,5,2] [] [] t193613 = true := by
  dsimp only [t193613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204703_ok,t204704_ok,t204705_ok]
  decide +kernel
def t193612 : CertTree := (.conflictDup 4 6 8 11)
theorem t193612_ok : checkTreeNode 12 85 14 [1,8,3,0,4,13,6,0,10,5,2] [] [] t193612 = true := by
  decide +kernel
def t193611 : CertTree := (.conflictDup 3 5 8 11)
theorem t193611_ok : checkTreeNode 12 85 14 [1,8,3,13,4,0,6,0,10,5,2] [] [] t193611 = true := by
  decide +kernel
def t193610 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t193610_ok : checkTreeNode 12 85 14 [1,8,3,0,4,0,6,0,10,5,2] [13] [] t193610 = true := by
  decide +kernel
def t193609 : CertTree := (.branch false t204700 [(3,t204701),(5,t204702)])
theorem t193609_ok : checkTreeNode 12 85 14 [1,8,3,0,4,0,6,10,13,5,2] [] [] t193609 = true := by
  dsimp only [t193609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204700_ok,t204701_ok,t204702_ok]
  decide +kernel
def t193608 : CertTree := (.branch false t204697 [(3,t204698),(8,t204699)])
theorem t193608_ok : checkTreeNode 12 85 14 [1,8,3,0,4,13,6,10,0,5,2] [] [] t193608 = true := by
  dsimp only [t193608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204697_ok,t204698_ok,t204699_ok]
  decide +kernel
def t193607 : CertTree := (.conflictDup 2 4 6 8)
theorem t193607_ok : checkTreeNode 12 85 14 [1,8,3,13,4,0,6,10,0,5,2] [] [] t193607 = true := by
  decide +kernel
def t193606 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t193606_ok : checkTreeNode 12 85 14 [1,8,3,0,4,0,6,10,0,5,2] [13] [] t193606 = true := by
  decide +kernel
def t171466 : CertTree := (.conflictDup 6 8 8 10)
theorem t171466_ok : checkTreeNode 12 85 13 [1,0,3,5,0,4,6,12,11,7,2] [] [] t171466 = true := by
  decide +kernel
def t171465 : CertTree := (.conflictDup 2 5 8 11)
theorem t171465_ok : checkTreeNode 12 85 13 [1,0,3,5,12,4,6,0,11,7,2] [] [] t171465 = true := by
  decide +kernel
def t171464 : CertTree := (.conflictDup 1 4 8 11)
theorem t171464_ok : checkTreeNode 12 85 13 [1,12,3,5,0,4,6,0,11,7,2] [] [] t171464 = true := by
  decide +kernel
def t171463 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171463_ok : checkTreeNode 12 85 13 [1,0,3,5,0,4,6,0,11,7,2] [12] [] t171463 = true := by
  decide +kernel
def t171462 : CertTree := (.conflictDup 5 8 8 11)
theorem t171462_ok : checkTreeNode 12 85 13 [1,0,3,5,0,4,6,11,12,7,2] [] [] t171462 = true := by
  decide +kernel
def t171461 : CertTree := (.conflictDup 3 5 6 8)
theorem t171461_ok : checkTreeNode 12 85 13 [1,0,3,5,12,4,6,11,0,7,2] [] [] t171461 = true := by
  decide +kernel
def t171460 : CertTree := (.conflictDup 0 4 5 8)
theorem t171460_ok : checkTreeNode 12 85 13 [1,12,3,5,0,4,6,11,0,7,2] [] [] t171460 = true := by
  decide +kernel
def t171459 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171459_ok : checkTreeNode 12 85 13 [1,0,3,5,0,4,6,11,0,7,2] [12] [] t171459 = true := by
  decide +kernel
def t171458 : CertTree := (.advance 0 3 t193625)
theorem t171458_ok : checkTreeNode 12 85 13 [1,9,3,0,4,11,8,6,0,5,2] [] [] t171458 = true := by
  dsimp only [t171458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193625_ok]
  decide +kernel
def t171457 : CertTree := (.advance 1 3 t193624)
theorem t171457_ok : checkTreeNode 12 85 13 [1,10,3,0,4,8,9,6,0,5,2] [] [] t171457 = true := by
  dsimp only [t171457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193624_ok]
  decide +kernel
def t171456 : CertTree := (.branch false t193620 [(3,t193621),(5,t193622),(8,t193623)])
theorem t171456_ok : checkTreeNode 12 85 13 [1,8,3,0,4,0,10,6,0,5,2] [] [] t171456 = true := by
  dsimp only [t171456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193620_ok,t193621_ok,t193622_ok,t193623_ok]
  decide +kernel
def t171455 : CertTree := (.branch false t193616 [(3,t193617),(6,t193618),(8,t193619)])
theorem t171455_ok : checkTreeNode 12 85 13 [1,8,3,0,4,10,0,6,0,5,2] [] [] t171455 = true := by
  dsimp only [t171455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193616_ok,t193617_ok,t193618_ok,t193619_ok]
  decide +kernel
def t171454 : CertTree := (.advance 0 3 t193615)
theorem t171454_ok : checkTreeNode 12 85 13 [1,9,3,0,4,0,6,8,11,5,2] [] [] t171454 = true := by
  dsimp only [t171454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193615_ok]
  decide +kernel
def t171453 : CertTree := (.advance 0 3 t193614)
theorem t171453_ok : checkTreeNode 12 85 13 [1,9,3,0,4,11,6,8,0,5,2] [] [] t171453 = true := by
  dsimp only [t171453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193614_ok]
  decide +kernel
def t171452 : CertTree := (.branch false t193610 [(3,t193611),(5,t193612),(7,t193613)])
theorem t171452_ok : checkTreeNode 12 85 13 [1,8,3,0,4,0,6,0,10,5,2] [] [] t171452 = true := by
  dsimp only [t171452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193610_ok,t193611_ok,t193612_ok,t193613_ok]
  decide +kernel
def t171451 : CertTree := (.branch false t193606 [(3,t193607),(5,t193608),(8,t193609)])
theorem t171451_ok : checkTreeNode 12 85 13 [1,8,3,0,4,0,6,10,0,5,2] [] [] t171451 = true := by
  dsimp only [t171451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193606_ok,t193607_ok,t193608_ok,t193609_ok]
  decide +kernel
def t136614 : CertTree := (.branch false t171463 [(1,t171464),(4,t171465),(7,t171466)])
theorem t136614_ok : checkTreeNode 12 85 12 [1,0,3,5,0,4,6,0,11,7,2] [] [] t136614 = true := by
  dsimp only [t136614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171463_ok,t171464_ok,t171465_ok,t171466_ok]
  decide +kernel
def t136613 : CertTree := (.branch false t171459 [(1,t171460),(4,t171461),(8,t171462)])
theorem t136613_ok : checkTreeNode 12 85 12 [1,0,3,5,0,4,6,11,0,7,2] [] [] t136613 = true := by
  dsimp only [t136613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171459_ok,t171460_ok,t171461_ok,t171462_ok]
  decide +kernel
def t136612 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t136612_ok : checkTreeNode 12 85 12 [1,0,3,5,11,4,6,0,0,7,2] [] [] t136612 = true := by
  decide +kernel
def t136611 : CertTree := (.dual 10002 [(1429,p 0x1744841c420c3c52902946),(2857,p 0x1544841c294a)] [])
theorem t136611_ok : checkTreeNode 12 85 12 [1,11,3,5,0,4,6,0,0,7,2] [] [] t136611 = true := by
  decide +kernel
def t136610 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136610_ok : checkTreeNode 12 85 12 [1,0,3,5,0,4,6,0,0,7,2] [11] [] t136610 = true := by
  decide +kernel
def t136609 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t136609_ok : checkTreeNode 12 85 12 [1,9,3,0,4,0,8,6,11,5,2] [] [] t136609 = true := by
  decide +kernel
def t136608 : CertTree := (.advance 1 3 t171458)
theorem t136608_ok : checkTreeNode 12 85 12 [1,9,3,0,4,11,8,6,0,5,2] [] [] t136608 = true := by
  dsimp only [t136608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171458_ok]
  decide +kernel
def t136607 : CertTree := (.conflictDup 2 4 6 8)
theorem t136607_ok : checkTreeNode 12 85 12 [1,9,3,11,4,0,8,6,0,5,2] [] [] t136607 = true := by
  decide +kernel
def t136606 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t136606_ok : checkTreeNode 12 85 12 [1,9,3,0,4,0,8,6,0,5,2] [11] [] t136606 = true := by
  decide +kernel
def t136605 : CertTree := (.advance 4 6 t171457)
theorem t136605_ok : checkTreeNode 12 85 12 [1,10,3,0,4,8,9,6,0,5,2] [] [] t136605 = true := by
  dsimp only [t136605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171457_ok]
  decide +kernel
def t136604 : CertTree := (.advance 0 3 t171456)
theorem t136604_ok : checkTreeNode 12 85 12 [1,8,3,0,4,0,10,6,0,5,2] [] [] t136604 = true := by
  dsimp only [t136604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171456_ok]
  decide +kernel
def t136603 : CertTree := (.advance 0 3 t171455)
theorem t136603_ok : checkTreeNode 12 85 12 [1,8,3,0,4,10,0,6,0,5,2] [] [] t136603 = true := by
  dsimp only [t136603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171455_ok]
  decide +kernel
def t136602 : CertTree := (.advance 1 3 t171454)
theorem t136602_ok : checkTreeNode 12 85 12 [1,9,3,0,4,0,6,8,11,5,2] [] [] t136602 = true := by
  dsimp only [t136602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171454_ok]
  decide +kernel
def t136601 : CertTree := (.advance 1 3 t171453)
theorem t136601_ok : checkTreeNode 12 85 12 [1,9,3,0,4,11,6,8,0,5,2] [] [] t136601 = true := by
  dsimp only [t136601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171453_ok]
  decide +kernel
def t136600 : CertTree := (.conflictDup 2 4 6 8)
theorem t136600_ok : checkTreeNode 12 85 12 [1,9,3,11,4,0,6,8,0,5,2] [] [] t136600 = true := by
  decide +kernel
def t136599 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t136599_ok : checkTreeNode 12 85 12 [1,9,3,0,4,0,6,8,0,5,2] [11] [] t136599 = true := by
  decide +kernel
def t136598 : CertTree := (.advance 0 3 t171452)
theorem t136598_ok : checkTreeNode 12 85 12 [1,8,3,0,4,0,6,0,10,5,2] [] [] t136598 = true := by
  dsimp only [t136598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171452_ok]
  decide +kernel
def t136597 : CertTree := (.advance 0 3 t171451)
theorem t136597_ok : checkTreeNode 12 85 12 [1,8,3,0,4,0,6,10,0,5,2] [] [] t136597 = true := by
  dsimp only [t136597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171451_ok]
  decide +kernel
def t136596 : CertTree := (.conflictDup 5 7 7 9)
theorem t136596_ok : checkTreeNode 12 85 12 [1,0,3,0,4,6,11,8,9,5,2] [] [] t136596 = true := by
  decide +kernel
def t136595 : CertTree := (.conflictDup 2 4 8 10)
theorem t136595_ok : checkTreeNode 12 85 12 [1,0,3,11,4,6,0,8,9,5,2] [] [] t136595 = true := by
  decide +kernel
def t136594 : CertTree := (.conflictDup 1 3 8 10)
theorem t136594_ok : checkTreeNode 12 85 12 [1,11,3,0,4,6,0,8,9,5,2] [] [] t136594 = true := by
  decide +kernel
def t136593 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t136593_ok : checkTreeNode 12 85 12 [1,0,3,0,4,6,0,8,9,5,2] [11] [] t136593 = true := by
  decide +kernel
def t136592 : CertTree := (.conflictDup 4 7 7 9)
theorem t136592_ok : checkTreeNode 12 85 12 [1,0,3,0,4,6,9,8,11,5,2] [] [] t136592 = true := by
  decide +kernel
def t136591 : CertTree := (.conflictDup 3 5 5 7)
theorem t136591_ok : checkTreeNode 12 85 12 [1,0,3,11,4,6,9,8,0,5,2] [] [] t136591 = true := by
  decide +kernel
def t136590 : CertTree := (.conflictDup 0 3 5 7)
theorem t136590_ok : checkTreeNode 12 85 12 [1,11,3,0,4,6,9,8,0,5,2] [] [] t136590 = true := by
  decide +kernel
def t136589 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136589_ok : checkTreeNode 12 85 12 [1,0,3,0,4,6,9,8,0,5,2] [11] [] t136589 = true := by
  decide +kernel
def t136588 : CertTree := (.conflictDup 4 7 8 11)
theorem t136588_ok : checkTreeNode 12 85 12 [1,0,3,0,4,6,8,9,11,5,2] [] [] t136588 = true := by
  decide +kernel
def t136587 : CertTree := (.conflictDup 2 4 5 7)
theorem t136587_ok : checkTreeNode 12 85 12 [1,0,3,11,4,6,8,9,0,5,2] [] [] t136587 = true := by
  decide +kernel
def t136586 : CertTree := (.conflictDup 1 3 5 7)
theorem t136586_ok : checkTreeNode 12 85 12 [1,11,3,0,4,6,8,9,0,5,2] [] [] t136586 = true := by
  decide +kernel
def t136585 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136585_ok : checkTreeNode 12 85 12 [1,0,3,0,4,6,8,9,0,5,2] [11] [] t136585 = true := by
  decide +kernel
def t98032 : CertTree := (.branch false t136610 [(1,t136611),(4,t136612),(7,t136613),(8,t136614)])
theorem t98032_ok : checkTreeNode 12 85 11 [1,0,3,5,0,4,6,0,0,7,2] [] [] t98032 = true := by
  dsimp only [t98032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136610_ok,t136611_ok,t136612_ok,t136613_ok,t136614_ok]
  decide +kernel
def t98031 : CertTree := (.conflictDup 4 7 7 10)
theorem t98031_ok : checkTreeNode 12 85 11 [1,0,3,0,4,8,9,10,6,5,2] [] [] t98031 = true := by
  decide +kernel
def t98030 : CertTree := (.conflictDup 2 4 8 11)
theorem t98030_ok : checkTreeNode 12 85 11 [1,0,3,10,4,8,9,0,6,5,2] [] [] t98030 = true := by
  decide +kernel
def t98029 : CertTree := (.conflictDup 1 3 8 11)
theorem t98029_ok : checkTreeNode 12 85 11 [1,10,3,0,4,8,9,0,6,5,2] [] [] t98029 = true := by
  decide +kernel
def t98028 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t98028_ok : checkTreeNode 12 85 11 [1,0,3,0,4,8,9,0,6,5,2] [10] [] t98028 = true := by
  decide +kernel
def t98027 : CertTree := (.conflictDup 5 7 8 11)
theorem t98027_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,8,6,10,5,2] [] [] t98027 = true := by
  decide +kernel
def t98026 : CertTree := (.conflictDup 3 5 6 8)
theorem t98026_ok : checkTreeNode 12 85 11 [1,0,3,10,4,9,8,6,0,5,2] [] [] t98026 = true := by
  decide +kernel
def t98025 : CertTree := (.conflictDup 0 3 6 8)
theorem t98025_ok : checkTreeNode 12 85 11 [1,10,3,0,4,9,8,6,0,5,2] [] [] t98025 = true := by
  decide +kernel
def t98024 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98024_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,8,6,0,5,2] [10] [] t98024 = true := by
  decide +kernel
def t98023 : CertTree := (.branch false t136606 [(3,t136607),(5,t136608),(8,t136609)])
theorem t98023_ok : checkTreeNode 12 85 11 [1,9,3,0,4,0,8,6,0,5,2] [] [] t98023 = true := by
  dsimp only [t98023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136606_ok,t136607_ok,t136608_ok,t136609_ok]
  decide +kernel
def t98022 : CertTree := (.conflictDup 5 7 8 11)
theorem t98022_ok : checkTreeNode 12 85 11 [1,0,3,0,4,8,9,6,10,5,2] [] [] t98022 = true := by
  decide +kernel
def t98021 : CertTree := (.conflictDup 2 5 5 7)
theorem t98021_ok : checkTreeNode 12 85 11 [1,0,3,10,4,8,9,6,0,5,2] [] [] t98021 = true := by
  decide +kernel
def t98020 : CertTree := (.advance 0 2 t136605)
theorem t98020_ok : checkTreeNode 12 85 11 [1,10,3,0,4,8,9,6,0,5,2] [] [] t98020 = true := by
  dsimp only [t98020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136605_ok]
  decide +kernel
def t98019 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98019_ok : checkTreeNode 12 85 11 [1,0,3,0,4,8,9,6,0,5,2] [10] [] t98019 = true := by
  decide +kernel
def t98018 : CertTree := (.dual 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] [])
theorem t98018_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,0,6,10,5,2] [] [] t98018 = true := by
  decide +kernel
def t98017 : CertTree := (.advance 1 3 t136604)
theorem t98017_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,10,6,0,5,2] [] [] t98017 = true := by
  dsimp only [t98017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136604_ok]
  decide +kernel
def t98016 : CertTree := (.advance 1 3 t136603)
theorem t98016_ok : checkTreeNode 12 85 11 [1,8,3,0,4,10,0,6,0,5,2] [] [] t98016 = true := by
  dsimp only [t98016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136603_ok]
  decide +kernel
def t98015 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t98015_ok : checkTreeNode 12 85 11 [1,8,3,10,4,0,0,6,0,5,2] [] [] t98015 = true := by
  decide +kernel
def t98014 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t98014_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,0,6,0,5,2] [10] [] t98014 = true := by
  decide +kernel
def t98013 : CertTree := (.conflictDup 5 7 8 10)
theorem t98013_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,6,8,10,5,2] [] [] t98013 = true := by
  decide +kernel
def t98012 : CertTree := (.conflictDup 3 5 6 8)
theorem t98012_ok : checkTreeNode 12 85 11 [1,0,3,10,4,9,6,8,0,5,2] [] [] t98012 = true := by
  decide +kernel
def t98011 : CertTree := (.conflictDup 0 3 6 8)
theorem t98011_ok : checkTreeNode 12 85 11 [1,10,3,0,4,9,6,8,0,5,2] [] [] t98011 = true := by
  decide +kernel
def t98010 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98010_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,6,8,0,5,2] [10] [] t98010 = true := by
  decide +kernel
def t98009 : CertTree := (.branch false t136599 [(3,t136600),(5,t136601),(8,t136602)])
theorem t98009_ok : checkTreeNode 12 85 11 [1,9,3,0,4,0,6,8,0,5,2] [] [] t98009 = true := by
  dsimp only [t98009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136599_ok,t136600_ok,t136601_ok,t136602_ok]
  decide +kernel
def t98008 : CertTree := (.conflictDup 6 8 8 10)
theorem t98008_ok : checkTreeNode 12 85 11 [1,0,3,0,4,8,6,9,10,5,2] [] [] t98008 = true := by
  decide +kernel
def t98007 : CertTree := (.conflictDup 3 5 5 7)
theorem t98007_ok : checkTreeNode 12 85 11 [1,0,3,10,4,8,6,9,0,5,2] [] [] t98007 = true := by
  decide +kernel
def t98006 : CertTree := (.conflictDup 0 3 5 7)
theorem t98006_ok : checkTreeNode 12 85 11 [1,10,3,0,4,8,6,9,0,5,2] [] [] t98006 = true := by
  decide +kernel
def t98005 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98005_ok : checkTreeNode 12 85 11 [1,0,3,0,4,8,6,9,0,5,2] [10] [] t98005 = true := by
  decide +kernel
def t98004 : CertTree := (.advance 1 3 t136598)
theorem t98004_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,6,0,10,5,2] [] [] t98004 = true := by
  dsimp only [t98004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136598_ok]
  decide +kernel
def t98003 : CertTree := (.advance 1 3 t136597)
theorem t98003_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,6,10,0,5,2] [] [] t98003 = true := by
  dsimp only [t98003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136597_ok]
  decide +kernel
def t98002 : CertTree := (.dual 10000 [(3333,p 0x5d12107162106),(3334,p 0x4210)] [])
theorem t98002_ok : checkTreeNode 12 85 11 [1,8,3,0,4,10,6,0,0,5,2] [] [] t98002 = true := by
  decide +kernel
def t98001 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t98001_ok : checkTreeNode 12 85 11 [1,8,3,10,4,0,6,0,0,5,2] [] [] t98001 = true := by
  decide +kernel
def t98000 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t98000_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,6,0,0,5,2] [10] [] t98000 = true := by
  decide +kernel
def t97999 : CertTree := (.branch false t136593 [(1,t136594),(3,t136595),(6,t136596)])
theorem t97999_ok : checkTreeNode 12 85 11 [1,0,3,0,4,6,0,8,9,5,2] [] [] t97999 = true := by
  dsimp only [t97999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136593_ok,t136594_ok,t136595_ok,t136596_ok]
  decide +kernel
def t97998 : CertTree := (.branch false t136589 [(1,t136590),(3,t136591),(8,t136592)])
theorem t97998_ok : checkTreeNode 12 85 11 [1,0,3,0,4,6,9,8,0,5,2] [] [] t97998 = true := by
  dsimp only [t97998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136589_ok,t136590_ok,t136591_ok,t136592_ok]
  decide +kernel
def t97997 : CertTree := (.branch false t136585 [(1,t136586),(3,t136587),(8,t136588)])
theorem t97997_ok : checkTreeNode 12 85 11 [1,0,3,0,4,6,8,9,0,5,2] [] [] t97997 = true := by
  dsimp only [t97997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136585_ok,t136586_ok,t136587_ok,t136588_ok]
  decide +kernel
def t60132 : CertTree := (.advance 5 7 t98032)
theorem t60132_ok : checkTreeNode 12 85 10 [1,0,3,5,0,4,6,0,0,7,2] [] [] t60132 = true := by
  dsimp only [t60132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98032_ok]
  decide +kernel
def t60131 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t60131_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,8,9,6,5,2] [] [] t60131 = true := by
  decide +kernel
def t60130 : CertTree := (.conflictDup 4 6 8 11)
theorem t60130_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,8,0,6,5,2] [] [] t60130 = true := by
  decide +kernel
def t60129 : CertTree := (.conflictDup 3 5 8 11)
theorem t60129_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,8,0,6,5,2] [] [] t60129 = true := by
  decide +kernel
def t60128 : CertTree := (.conflictDup 0 3 8 11)
theorem t60128_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,8,0,6,5,2] [] [] t60128 = true := by
  decide +kernel
def t60127 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60127_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,8,0,6,5,2] [9] [] t60127 = true := by
  decide +kernel
def t60126 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t60126_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,0,9,6,5,2] [] [] t60126 = true := by
  decide +kernel
def t60125 : CertTree := (.branch false t98028 [(1,t98029),(3,t98030),(7,t98031)])
theorem t60125_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,9,0,6,5,2] [] [] t60125 = true := by
  dsimp only [t60125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98028_ok,t98029_ok,t98030_ok,t98031_ok]
  decide +kernel
def t60124 : CertTree := (.conflictDup 3 5 8 11)
theorem t60124_ok : checkTreeNode 12 85 10 [1,0,3,9,4,8,0,0,6,5,2] [] [] t60124 = true := by
  decide +kernel
def t60123 : CertTree := (.conflictDup 0 3 8 11)
theorem t60123_ok : checkTreeNode 12 85 10 [1,9,3,0,4,8,0,0,6,5,2] [] [] t60123 = true := by
  decide +kernel
def t60122 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t60122_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,0,0,6,5,2] [9] [] t60122 = true := by
  decide +kernel
def t60121 : CertTree := (.conflictDup 6 8 8 10)
theorem t60121_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,8,6,9,5,2] [] [] t60121 = true := by
  decide +kernel
def t60120 : CertTree := (.branch false t98024 [(1,t98025),(3,t98026),(8,t98027)])
theorem t60120_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,8,6,0,5,2] [] [] t60120 = true := by
  dsimp only [t60120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98024_ok,t98025_ok,t98026_ok,t98027_ok]
  decide +kernel
def t60119 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60119_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,8,6,0,5,2] [] [] t60119 = true := by
  decide +kernel
def t60118 : CertTree := (.advance 0 2 t98023)
theorem t60118_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,8,6,0,5,2] [] [] t60118 = true := by
  dsimp only [t60118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98023_ok]
  decide +kernel
def t60117 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60117_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,8,6,0,5,2] [9] [] t60117 = true := by
  decide +kernel
def t60116 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t60116_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,0,6,9,5,2] [] [] t60116 = true := by
  decide +kernel
def t60115 : CertTree := (.branch false t98019 [(1,t98020),(3,t98021),(8,t98022)])
theorem t60115_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,9,6,0,5,2] [] [] t60115 = true := by
  dsimp only [t60115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98019_ok,t98020_ok,t98021_ok,t98022_ok]
  decide +kernel
def t60114 : CertTree := (.conflictDup 2 4 4 6)
theorem t60114_ok : checkTreeNode 12 85 10 [1,0,3,9,4,8,0,6,0,5,2] [] [] t60114 = true := by
  decide +kernel
def t60113 : CertTree := (.conflictDup 1 3 4 6)
theorem t60113_ok : checkTreeNode 12 85 10 [1,9,3,0,4,8,0,6,0,5,2] [] [] t60113 = true := by
  decide +kernel
def t60112 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60112_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,0,6,0,5,2] [9] [] t60112 = true := by
  decide +kernel
def t60111 : CertTree := (.branch false t98014 [(3,t98015),(5,t98016),(6,t98017),(8,t98018)])
theorem t60111_ok : checkTreeNode 12 85 10 [1,8,3,0,4,0,0,6,0,5,2] [] [] t60111 = true := by
  dsimp only [t60111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98014_ok,t98015_ok,t98016_ok,t98017_ok,t98018_ok]
  decide +kernel
def t60110 : CertTree := (.conflictDup 6 8 8 11)
theorem t60110_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,6,9,8,5,2] [] [] t60110 = true := by
  decide +kernel
def t60109 : CertTree := (.conflictDup 5 7 8 11)
theorem t60109_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,6,0,8,5,2] [] [] t60109 = true := by
  decide +kernel
def t60108 : CertTree := (.conflictDup 3 5 8 10)
theorem t60108_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,6,0,8,5,2] [] [] t60108 = true := by
  decide +kernel
def t60107 : CertTree := (.conflictDup 0 3 8 10)
theorem t60107_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,6,0,8,5,2] [] [] t60107 = true := by
  decide +kernel
def t60106 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60106_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,6,0,8,5,2] [9] [] t60106 = true := by
  decide +kernel
def t60105 : CertTree := (.conflictDup 6 8 8 10)
theorem t60105_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,6,8,9,5,2] [] [] t60105 = true := by
  decide +kernel
def t60104 : CertTree := (.branch false t98010 [(1,t98011),(3,t98012),(8,t98013)])
theorem t60104_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,6,8,0,5,2] [] [] t60104 = true := by
  dsimp only [t60104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98010_ok,t98011_ok,t98012_ok,t98013_ok]
  decide +kernel
def t60103 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60103_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,6,8,0,5,2] [] [] t60103 = true := by
  decide +kernel
def t60102 : CertTree := (.advance 0 2 t98009)
theorem t60102_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,6,8,0,5,2] [] [] t60102 = true := by
  dsimp only [t60102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98009_ok]
  decide +kernel
def t60101 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60101_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,6,8,0,5,2] [9] [] t60101 = true := by
  decide +kernel
def t60100 : CertTree := (.conflictDup 5 7 8 10)
theorem t60100_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,6,0,9,5,2] [] [] t60100 = true := by
  decide +kernel
def t60099 : CertTree := (.branch false t98005 [(1,t98006),(3,t98007),(8,t98008)])
theorem t60099_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,6,9,0,5,2] [] [] t60099 = true := by
  dsimp only [t60099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98005_ok,t98006_ok,t98007_ok,t98008_ok]
  decide +kernel
def t60098 : CertTree := (.conflictDup 2 4 4 6)
theorem t60098_ok : checkTreeNode 12 85 10 [1,0,3,9,4,8,6,0,0,5,2] [] [] t60098 = true := by
  decide +kernel
def t60097 : CertTree := (.conflictDup 1 3 4 6)
theorem t60097_ok : checkTreeNode 12 85 10 [1,9,3,0,4,8,6,0,0,5,2] [] [] t60097 = true := by
  decide +kernel
def t60096 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60096_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,6,0,0,5,2] [9] [] t60096 = true := by
  decide +kernel
def t60095 : CertTree := (.branch false t98000 [(3,t98001),(5,t98002),(7,t98003),(8,t98004)])
theorem t60095_ok : checkTreeNode 12 85 10 [1,8,3,0,4,0,6,0,0,5,2] [] [] t60095 = true := by
  dsimp only [t60095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98000_ok,t98001_ok,t98002_ok,t98003_ok,t98004_ok]
  decide +kernel
def t60094 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t60094_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,0,9,8,5,2] [] [] t60094 = true := by
  decide +kernel
def t60093 : CertTree := (.conflictDup 5 7 8 11)
theorem t60093_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,9,0,8,5,2] [] [] t60093 = true := by
  decide +kernel
def t60092 : CertTree := (.conflictDup 3 5 8 10)
theorem t60092_ok : checkTreeNode 12 85 10 [1,0,3,9,4,6,0,0,8,5,2] [] [] t60092 = true := by
  decide +kernel
def t60091 : CertTree := (.conflictDup 0 3 8 10)
theorem t60091_ok : checkTreeNode 12 85 10 [1,9,3,0,4,6,0,0,8,5,2] [] [] t60091 = true := by
  decide +kernel
def t60090 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t60090_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,0,0,8,5,2] [9] [] t60090 = true := by
  decide +kernel
def t60089 : CertTree := (.advance 4 6 t97999)
theorem t60089_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,0,8,9,5,2] [] [] t60089 = true := by
  dsimp only [t60089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97999_ok]
  decide +kernel
def t60088 : CertTree := (.advance 4 6 t97998)
theorem t60088_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,9,8,0,5,2] [] [] t60088 = true := by
  dsimp only [t60088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97998_ok]
  decide +kernel
def t60087 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t60087_ok : checkTreeNode 12 85 10 [1,0,3,9,4,6,0,8,0,5,2] [] [] t60087 = true := by
  decide +kernel
def t60086 : CertTree := (.conflictDup 0 2 4 6)
theorem t60086_ok : checkTreeNode 12 85 10 [1,9,3,0,4,6,0,8,0,5,2] [] [] t60086 = true := by
  decide +kernel
def t60085 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60085_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,0,8,0,5,2] [9] [] t60085 = true := by
  decide +kernel
def t60084 : CertTree := (.conflictDup 5 7 8 10)
theorem t60084_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,8,0,9,5,2] [] [] t60084 = true := by
  decide +kernel
def t60083 : CertTree := (.advance 4 6 t97997)
theorem t60083_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,8,9,0,5,2] [] [] t60083 = true := by
  dsimp only [t60083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97997_ok]
  decide +kernel
def t60082 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60082_ok : checkTreeNode 12 85 10 [1,0,3,9,4,6,8,0,0,5,2] [] [] t60082 = true := by
  decide +kernel
def t60081 : CertTree := (.conflictDup 0 2 4 6)
theorem t60081_ok : checkTreeNode 12 85 10 [1,9,3,0,4,6,8,0,0,5,2] [] [] t60081 = true := by
  decide +kernel
def t60080 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60080_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,8,0,0,5,2] [9] [] t60080 = true := by
  decide +kernel
def t31809 : CertTree := (.advance 9 11 t60132)
theorem t31809_ok : checkTreeNode 12 85 9 [1,0,3,5,0,4,6,0,0,7,2] [] [] t31809 = true := by
  dsimp only [t31809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60132_ok]
  decide +kernel
def t31808 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t31808_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,0,8,6,5,2] [] [] t31808 = true := by
  decide +kernel
def t31807 : CertTree := (.branch false t60127 [(1,t60128),(3,t60129),(5,t60130),(7,t60131)])
theorem t31807_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,8,0,6,5,2] [] [] t31807 = true := by
  dsimp only [t31807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60127_ok,t60128_ok,t60129_ok,t60130_ok,t60131_ok]
  decide +kernel
def t31806 : CertTree := (.branch false t60122 [(1,t60123),(3,t60124),(6,t60125),(7,t60126)])
theorem t31806_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,0,0,6,5,2] [] [] t31806 = true := by
  dsimp only [t31806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60122_ok,t60123_ok,t60124_ok,t60125_ok,t60126_ok]
  decide +kernel
def t31805 : CertTree := (.conflictDup 2 4 8 10)
theorem t31805_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,0,0,6,5,2] [] [] t31805 = true := by
  decide +kernel
def t31804 : CertTree := (.conflictDup 1 3 8 10)
theorem t31804_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,0,0,6,5,2] [] [] t31804 = true := by
  decide +kernel
def t31803 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t31803_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,0,0,6,5,2] [8] [] t31803 = true := by
  decide +kernel
def t31802 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t31802_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,0,6,8,5,2] [] [] t31802 = true := by
  decide +kernel
def t31801 : CertTree := (.branch false t60117 [(1,t60118),(3,t60119),(5,t60120),(8,t60121)])
theorem t31801_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,8,6,0,5,2] [] [] t31801 = true := by
  dsimp only [t31801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60117_ok,t60118_ok,t60119_ok,t60120_ok,t60121_ok]
  decide +kernel
def t31800 : CertTree := (.branch false t60112 [(1,t60113),(3,t60114),(6,t60115),(8,t60116)])
theorem t31800_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,0,6,0,5,2] [] [] t31800 = true := by
  dsimp only [t31800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60112_ok,t60113_ok,t60114_ok,t60115_ok,t60116_ok]
  decide +kernel
def t31799 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t31799_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,0,6,0,5,2] [] [] t31799 = true := by
  decide +kernel
def t31798 : CertTree := (.advance 0 2 t60111)
theorem t31798_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,0,6,0,5,2] [] [] t31798 = true := by
  dsimp only [t31798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60111_ok]
  decide +kernel
def t31797 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t31797_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,0,6,0,5,2] [8] [] t31797 = true := by
  decide +kernel
def t31796 : CertTree := (.branch false t60106 [(1,t60107),(3,t60108),(5,t60109),(7,t60110)])
theorem t31796_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,0,8,5,2] [] [] t31796 = true := by
  dsimp only [t31796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60106_ok,t60107_ok,t60108_ok,t60109_ok,t60110_ok]
  decide +kernel
def t31795 : CertTree := (.branch false t60101 [(1,t60102),(3,t60103),(5,t60104),(8,t60105)])
theorem t31795_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,8,0,5,2] [] [] t31795 = true := by
  dsimp only [t31795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60101_ok,t60102_ok,t60103_ok,t60104_ok,t60105_ok]
  decide +kernel
def t31794 : CertTree := (.branch false t60096 [(1,t60097),(3,t60098),(7,t60099),(8,t60100)])
theorem t31794_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,6,0,0,5,2] [] [] t31794 = true := by
  dsimp only [t31794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60096_ok,t60097_ok,t60098_ok,t60099_ok,t60100_ok]
  decide +kernel
def t31793 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t31793_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,6,0,0,5,2] [] [] t31793 = true := by
  decide +kernel
def t31792 : CertTree := (.advance 0 2 t60095)
theorem t31792_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,6,0,0,5,2] [] [] t31792 = true := by
  dsimp only [t31792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60095_ok]
  decide +kernel
def t31791 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t31791_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,0,0,5,2] [8] [] t31791 = true := by
  decide +kernel
def t31790 : CertTree := (.branch false t60090 [(1,t60091),(3,t60092),(6,t60093),(7,t60094)])
theorem t31790_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,0,8,5,2] [] [] t31790 = true := by
  dsimp only [t31790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60090_ok,t60091_ok,t60092_ok,t60093_ok,t60094_ok]
  decide +kernel
def t31789 : CertTree := (.branch false t60085 [(1,t60086),(3,t60087),(6,t60088),(8,t60089)])
theorem t31789_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,8,0,5,2] [] [] t31789 = true := by
  dsimp only [t31789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60085_ok,t60086_ok,t60087_ok,t60088_ok,t60089_ok]
  decide +kernel
def t31788 : CertTree := (.branch false t60080 [(1,t60081),(3,t60082),(7,t60083),(8,t60084)])
theorem t31788_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,8,0,0,5,2] [] [] t31788 = true := by
  dsimp only [t31788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60080_ok,t60081_ok,t60082_ok,t60083_ok,t60084_ok]
  decide +kernel
def t31787 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t31787_ok : checkTreeNode 12 85 9 [1,0,3,8,4,6,0,0,0,5,2] [] [] t31787 = true := by
  decide +kernel
def t31786 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t31786_ok : checkTreeNode 12 85 9 [1,8,3,0,4,6,0,0,0,5,2] [] [] t31786 = true := by
  decide +kernel
def t31785 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t31785_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,0,0,5,2] [8] [] t31785 = true := by
  decide +kernel
def t15823 : CertTree := (.advance 2 4 t31809)
theorem t15823_ok : checkTreeNode 12 85 8 [1,0,3,5,0,4,6,0,0,7,2] [] [] t15823 = true := by
  dsimp only [t15823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31809_ok]
  decide +kernel
def t15822 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t15822_ok : checkTreeNode 12 85 8 [1,0,3,5,0,4,6,0,7,0,2] [] [] t15822 = true := by
  decide +kernel
def t15821 : CertTree := (.dual 10002 [(179,p 0x175cb4a05a4e2d2622414820a31a3082),(892,p 0x175cb4a04a4e25261e394818a3122082),(715,p 0x1725290e1882)] [])
theorem t15821_ok : checkTreeNode 12 85 8 [1,0,3,5,0,4,6,7,0,0,2] [] [] t15821 = true := by
  decide +kernel
def t15820 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c2105162882),(1,p 0x2ebae4a0e2106122082),(2,p 0x2ebae420e2106122082),(3,p 0x175d121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t15820_ok : checkTreeNode 12 85 8 [1,0,3,5,7,4,6,0,0,0,2] [] [] t15820 = true := by
  decide +kernel
def t15819 : CertTree := (.conflictDup 1 3 5 7)
theorem t15819_ok : checkTreeNode 12 85 8 [1,7,3,5,0,4,6,0,0,0,2] [] [] t15819 = true := by
  decide +kernel
def t15818 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t15818_ok : checkTreeNode 12 85 8 [1,0,3,5,0,4,6,0,0,0,2] [7] [] t15818 = true := by
  decide +kernel
def t15817 : CertTree := (.branch false t31803 [(1,t31804),(3,t31805),(5,t31806),(6,t31807),(7,t31808)])
theorem t15817_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,0,6,5,2] [] [] t15817 = true := by
  dsimp only [t15817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31803_ok,t31804_ok,t31805_ok,t31806_ok,t31807_ok,t31808_ok]
  decide +kernel
def t15816 : CertTree := (.branch false t31797 [(1,t31798),(3,t31799),(5,t31800),(6,t31801),(8,t31802)])
theorem t15816_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,6,0,5,2] [] [] t15816 = true := by
  dsimp only [t15816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31797_ok,t31798_ok,t31799_ok,t31800_ok,t31801_ok,t31802_ok]
  decide +kernel
def t15815 : CertTree := (.branch false t31791 [(1,t31792),(3,t31793),(5,t31794),(7,t31795),(8,t31796)])
theorem t15815_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,6,0,0,5,2] [] [] t15815 = true := by
  dsimp only [t15815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31791_ok,t31792_ok,t31793_ok,t31794_ok,t31795_ok,t31796_ok]
  decide +kernel
def t15814 : CertTree := (.branch false t31785 [(1,t31786),(3,t31787),(6,t31788),(7,t31789),(8,t31790)])
theorem t15814_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,0,0,0,5,2] [] [] t15814 = true := by
  dsimp only [t15814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31785_ok,t31786_ok,t31787_ok,t31788_ok,t31789_ok,t31790_ok]
  decide +kernel
def t7298 : CertTree := (.conflictDup 2 4 9 11)
theorem t7298_ok : checkTreeNode 12 85 7 [1,0,3,5,0,4,0,0,0,6,2] [] [] t7298 = true := by
  decide +kernel
def t7297 : CertTree := (.dual 10003 [(152,p 0x2e5a925d324e61e394818a3122082),(606,p 0x2e5a925d320e61e314818a3122082),(606,p 0x2e5a9255320e61e314814a3122082),(303,p 0x172d492688e730d14a4122082),(606,p 0xb52839ce)] [])
theorem t7297_ok : checkTreeNode 12 85 7 [1,0,3,5,0,4,0,0,6,0,2] [] [] t7297 = true := by
  decide +kernel
def t7296 : CertTree := (.dual 10005 [(31,p 0x2eb9694172ce622414820a31a3082),(1227,p 0x2eb96941320e61e314818a3122082),(184,p 0x2eb92941120e61a314814a3122082),(306,p 0xb9294911ce60e1882),(491,p 0xb52839ce)] [])
theorem t7296_ok : checkTreeNode 12 85 7 [1,0,3,5,0,4,0,6,0,0,2] [] [] t7296 = true := by
  decide +kernel
def t7295 : CertTree := (.branch false t15818 [(1,t15819),(4,t15820),(7,t15821),(8,t15822),(9,t15823)])
theorem t7295_ok : checkTreeNode 12 85 7 [1,0,3,5,0,4,6,0,0,0,2] [] [] t7295 = true := by
  dsimp only [t7295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15818_ok,t15819_ok,t15820_ok,t15821_ok,t15822_ok,t15823_ok]
  decide +kernel
def t7294 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t7294_ok : checkTreeNode 12 85 7 [1,0,3,5,6,4,0,0,0,0,2] [] [] t7294 = true := by
  decide +kernel
def t7293 : CertTree := (.dual 10000 [(64,p 0x2ebae990730f18a40c51852882942),(1019,p 0xbaeba641cc3c62902946),(63,p 0xbae9a641cc3c62902946),(128,p 0x5d74d120e61e2948),(382,p 0x5d74511ce61a2948),(382,p 0x5d344739c314a),(64,p 0x55344739c314a),(382,p 0x529444739c294a)] [])
theorem t7293_ok : checkTreeNode 12 85 7 [1,6,3,5,0,4,0,0,0,0,2] [] [] t7293 = true := by
  decide +kernel
def t7292 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394818a3162882),(1,p 0x5d75d320e61e314814a3122082),(2,p 0x2ebae890730f18a4122082),(3,p 0x2eba288e730d14a40e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t7292_ok : checkTreeNode 12 85 7 [1,0,3,5,0,4,0,0,0,0,2] [6] [] t7292 = true := by
  decide +kernel
def t7291 : CertTree := (.advance 9 11 t15817)
theorem t7291_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,0,6,5,2] [] [] t7291 = true := by
  dsimp only [t7291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15817_ok]
  decide +kernel
def t7290 : CertTree := (.advance 9 11 t15816)
theorem t7290_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,6,0,5,2] [] [] t7290 = true := by
  dsimp only [t7290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15816_ok]
  decide +kernel
def t7289 : CertTree := (.advance 9 11 t15815)
theorem t7289_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,6,0,0,5,2] [] [] t7289 = true := by
  dsimp only [t7289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15815_ok]
  decide +kernel
def t7288 : CertTree := (.advance 9 11 t15814)
theorem t7288_ok : checkTreeNode 12 85 7 [1,0,3,0,4,6,0,0,0,5,2] [] [] t7288 = true := by
  dsimp only [t7288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15814_ok]
  decide +kernel
def t7287 : CertTree := (.dual 10000 [(588,p 0x175d74c8314398818c3162882),(294,p 0x175d5448314318818c3162882),(147,p 0x5d144f1cc50e1882),(368,p 0x5d13cd18c50e1882),(221,p 0x4d13cd18c50e1882)] [])
theorem t7287_ok : checkTreeNode 12 85 7 [1,0,3,6,4,0,0,0,0,5,2] [] [] t7287 = true := by
  decide +kernel
def t7286 : CertTree := (.conflictDup 0 2 9 11)
theorem t7286_ok : checkTreeNode 12 85 7 [1,6,3,0,4,0,0,0,0,5,2] [] [] t7286 = true := by
  decide +kernel
def t7285 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t7285_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,0,0,5,2] [6] [] t7285 = true := by
  decide +kernel
def t2858 : CertTree := (.branch false t7292 [(1,t7293),(4,t7294),(6,t7295),(7,t7296),(8,t7297),(9,t7298)])
theorem t2858_ok : checkTreeNode 12 85 6 [1,0,3,5,0,4,0,0,0,0,2] [] [] t2858 = true := by
  dsimp only [t2858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7292_ok,t7293_ok,t7294_ok,t7295_ok,t7296_ok,t7297_ok,t7298_ok]
  decide +kernel
def t2857 : CertTree := (.dual 2 [(1,p 0x174d33c73986922106)] [])
theorem t2857_ok : checkTreeNode 12 85 6 [1,5,3,0,0,4,0,0,0,0,2] [] [] t2857 = true := by
  decide +kernel
def t2856 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t2856_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,0,0,0,0,2] [5] [] t2856 = true := by
  decide +kernel
def t2855 : CertTree := (.branch false t7285 [(1,t7286),(3,t7287),(5,t7288),(6,t7289),(7,t7290),(8,t7291)])
theorem t2855_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,0,0,0,5,2] [] [] t2855 = true := by
  dsimp only [t2855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7285_ok,t7286_ok,t7287_ok,t7288_ok,t7289_ok,t7290_ok,t7291_ok]
  decide +kernel
end Pure12L85
