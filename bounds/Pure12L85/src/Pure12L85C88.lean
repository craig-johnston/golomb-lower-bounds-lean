import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208817 : CertTree := (.conflictDup 5 7 8 10)
theorem t208817_ok : checkTreeNode 12 85 16 [1,8,4,0,10,6,11,3,15,2,5] [] [] t208817 = true := by
  decide +kernel
def t208816 : CertTree := (.conflictDup 1 4 4 7)
theorem t208816_ok : checkTreeNode 12 85 16 [1,8,4,15,10,6,11,3,0,2,5] [] [] t208816 = true := by
  decide +kernel
def t208815 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208815_ok : checkTreeNode 12 85 16 [1,8,4,0,10,6,11,3,0,2,5] [15] [] t208815 = true := by
  decide +kernel
def t208814 : CertTree := (.dual 5 [(1,p 0x2c520c2104)] [])
theorem t208814_ok : checkTreeNode 12 85 16 [1,8,4,0,6,10,11,3,15,2,5] [] [] t208814 = true := by
  decide +kernel
def t208813 : CertTree := (.conflictDup 3 5 5 7)
theorem t208813_ok : checkTreeNode 12 85 16 [1,8,4,15,6,10,11,3,0,2,5] [] [] t208813 = true := by
  decide +kernel
def t208812 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208812_ok : checkTreeNode 12 85 16 [1,8,4,0,6,10,11,3,0,2,5] [15] [] t208812 = true := by
  decide +kernel
def t203483 : CertTree := (.branch false t208815 [(3,t208816),(8,t208817)])
theorem t203483_ok : checkTreeNode 12 85 15 [1,8,4,0,10,6,11,3,0,2,5] [] [] t203483 = true := by
  dsimp only [t203483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208815_ok,t208816_ok,t208817_ok]
  decide +kernel
def t203482 : CertTree := (.branch false t208812 [(3,t208813),(8,t208814)])
theorem t203482_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,11,3,0,2,5] [] [] t203482 = true := by
  dsimp only [t203482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208812_ok,t208813_ok,t208814_ok]
  decide +kernel
def t203445 : CertTree := (.conflictDup 0 3 7 9)
theorem t203445_ok : checkTreeNode 12 85 15 [1,10,9,12,4,0,3,14,6,2,5] [] [] t203445 = true := by
  decide +kernel
def t203444 : CertTree := (.conflictDup 2 4 4 7)
theorem t203444_ok : checkTreeNode 12 85 15 [1,10,9,12,4,14,3,0,6,2,5] [] [] t203444 = true := by
  decide +kernel
def t203443 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203443_ok : checkTreeNode 12 85 15 [1,10,9,12,4,0,3,0,6,2,5] [14] [] t203443 = true := by
  decide +kernel
def t203442 : CertTree := (.conflictDup 2 5 7 11)
theorem t203442_ok : checkTreeNode 12 85 15 [1,9,12,11,4,0,3,14,6,2,5] [] [] t203442 = true := by
  decide +kernel
def t203441 : CertTree := (.conflictDup 1 3 4 7)
theorem t203441_ok : checkTreeNode 12 85 15 [1,9,12,11,4,14,3,0,6,2,5] [] [] t203441 = true := by
  decide +kernel
def t203440 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203440_ok : checkTreeNode 12 85 15 [1,9,12,11,4,0,3,0,6,2,5] [14] [] t203440 = true := by
  decide +kernel
def t203439 : CertTree := (.conflictDup 2 5 7 11)
theorem t203439_ok : checkTreeNode 12 85 15 [1,9,11,12,4,0,3,14,6,2,5] [] [] t203439 = true := by
  decide +kernel
def t203438 : CertTree := (.conflictDup 0 3 4 7)
theorem t203438_ok : checkTreeNode 12 85 15 [1,9,11,12,4,14,3,0,6,2,5] [] [] t203438 = true := by
  decide +kernel
def t203437 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203437_ok : checkTreeNode 12 85 15 [1,9,11,12,4,0,3,0,6,2,5] [14] [] t203437 = true := by
  decide +kernel
def t190888 : CertTree := (.advance 6 8 t203483)
theorem t190888_ok : checkTreeNode 12 85 14 [1,8,4,0,10,6,11,3,0,2,5] [] [] t190888 = true := by
  dsimp only [t190888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203483_ok]
  decide +kernel
def t190887 : CertTree := (.advance 6 8 t203482)
theorem t190887_ok : checkTreeNode 12 85 14 [1,8,4,0,6,10,11,3,0,2,5] [] [] t190887 = true := by
  dsimp only [t190887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203482_ok]
  decide +kernel
def t190804 : CertTree := (.branch false t203443 [(5,t203444),(7,t203445)])
theorem t190804_ok : checkTreeNode 12 85 14 [1,10,9,12,4,0,3,0,6,2,5] [] [] t190804 = true := by
  dsimp only [t190804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203443_ok,t203444_ok,t203445_ok]
  decide +kernel
def t190803 : CertTree := (.branch false t203440 [(5,t203441),(7,t203442)])
theorem t190803_ok : checkTreeNode 12 85 14 [1,9,12,11,4,0,3,0,6,2,5] [] [] t190803 = true := by
  dsimp only [t190803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203440_ok,t203441_ok,t203442_ok]
  decide +kernel
def t190802 : CertTree := (.branch false t203437 [(5,t203438),(7,t203439)])
theorem t190802_ok : checkTreeNode 12 85 14 [1,9,11,12,4,0,3,0,6,2,5] [] [] t190802 = true := by
  dsimp only [t190802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203437_ok,t203438_ok,t203439_ok]
  decide +kernel
def t165904 : CertTree := (.advance 0 3 t190888)
theorem t165904_ok : checkTreeNode 12 85 13 [1,8,4,0,10,6,11,3,0,2,5] [] [] t165904 = true := by
  dsimp only [t165904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190888_ok]
  decide +kernel
def t165903 : CertTree := (.advance 0 3 t190887)
theorem t165903_ok : checkTreeNode 12 85 13 [1,8,4,0,6,10,11,3,0,2,5] [] [] t165903 = true := by
  dsimp only [t165903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190887_ok]
  decide +kernel
def t165763 : CertTree := (.conflictDup 0 3 7 10)
theorem t165763_ok : checkTreeNode 12 85 13 [1,10,9,0,4,0,3,12,6,2,5] [] [] t165763 = true := by
  decide +kernel
def t165762 : CertTree := (.conflictDup 1 3 4 7)
theorem t165762_ok : checkTreeNode 12 85 13 [1,10,9,0,4,12,3,0,6,2,5] [] [] t165762 = true := by
  decide +kernel
def t165761 : CertTree := (.advance 8 11 t190804)
theorem t165761_ok : checkTreeNode 12 85 13 [1,10,9,12,4,0,3,0,6,2,5] [] [] t165761 = true := by
  dsimp only [t165761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190804_ok]
  decide +kernel
def t165760 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t165760_ok : checkTreeNode 12 85 13 [1,10,9,0,4,0,3,0,6,2,5] [12] [] t165760 = true := by
  decide +kernel
def t165759 : CertTree := (.conflictDup 3 5 6 8)
theorem t165759_ok : checkTreeNode 12 85 13 [1,9,0,11,4,0,3,12,6,2,5] [] [] t165759 = true := by
  decide +kernel
def t165758 : CertTree := (.conflictDup 3 5 5 7)
theorem t165758_ok : checkTreeNode 12 85 13 [1,9,0,11,4,12,3,0,6,2,5] [] [] t165758 = true := by
  decide +kernel
def t165757 : CertTree := (.advance 8 11 t190803)
theorem t165757_ok : checkTreeNode 12 85 13 [1,9,12,11,4,0,3,0,6,2,5] [] [] t165757 = true := by
  dsimp only [t165757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190803_ok]
  decide +kernel
def t165756 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165756_ok : checkTreeNode 12 85 13 [1,9,0,11,4,0,3,0,6,2,5] [12] [] t165756 = true := by
  decide +kernel
def t165755 : CertTree := (.conflictDup 1 3 7 10)
theorem t165755_ok : checkTreeNode 12 85 13 [1,9,11,0,4,0,3,12,6,2,5] [] [] t165755 = true := by
  decide +kernel
def t165754 : CertTree := (.dual 5 [(1,p 0x152507162106),(2,p 0x2108)] [])
theorem t165754_ok : checkTreeNode 12 85 13 [1,9,11,0,4,12,3,0,6,2,5] [] [] t165754 = true := by
  decide +kernel
def t165753 : CertTree := (.advance 8 11 t190802)
theorem t165753_ok : checkTreeNode 12 85 13 [1,9,11,12,4,0,3,0,6,2,5] [] [] t165753 = true := by
  dsimp only [t165753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190802_ok]
  decide +kernel
def t165752 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t165752_ok : checkTreeNode 12 85 13 [1,9,11,0,4,0,3,0,6,2,5] [12] [] t165752 = true := by
  decide +kernel
def t165751 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t165751_ok : checkTreeNode 12 85 13 [1,9,6,0,4,0,3,8,12,2,5] [] [] t165751 = true := by
  decide +kernel
def t165750 : CertTree := (.conflictDup 1 3 5 7)
theorem t165750_ok : checkTreeNode 12 85 13 [1,9,6,0,4,12,3,8,0,2,5] [] [] t165750 = true := by
  decide +kernel
def t165749 : CertTree := (.conflictDup 0 3 3 5)
theorem t165749_ok : checkTreeNode 12 85 13 [1,9,6,12,4,0,3,8,0,2,5] [] [] t165749 = true := by
  decide +kernel
def t165748 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165748_ok : checkTreeNode 12 85 13 [1,9,6,0,4,0,3,8,0,2,5] [12] [] t165748 = true := by
  decide +kernel
def t129583 : CertTree := (.conflictDup 0 3 8 10)
theorem t129583_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,0,3,11,2,5] [] [] t129583 = true := by
  decide +kernel
def t129582 : CertTree := (.advance 1 3 t165904)
theorem t129582_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,11,3,0,2,5] [] [] t129582 = true := by
  dsimp only [t129582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165904_ok]
  decide +kernel
def t129581 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129581_ok : checkTreeNode 12 85 12 [1,8,4,11,10,6,0,3,0,2,5] [] [] t129581 = true := by
  decide +kernel
def t129580 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129580_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,0,3,0,2,5] [11] [] t129580 = true := by
  decide +kernel
def t129579 : CertTree := (.conflictDup 0 3 8 10)
theorem t129579_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,0,3,11,2,5] [] [] t129579 = true := by
  decide +kernel
def t129578 : CertTree := (.advance 1 3 t165903)
theorem t129578_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,11,3,0,2,5] [] [] t129578 = true := by
  dsimp only [t129578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165903_ok]
  decide +kernel
def t129577 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t129577_ok : checkTreeNode 12 85 12 [1,8,4,11,6,10,0,3,0,2,5] [] [] t129577 = true := by
  decide +kernel
def t129576 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129576_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,0,3,0,2,5] [11] [] t129576 = true := by
  decide +kernel
def t129335 : CertTree := (.branch false t165760 [(3,t165761),(5,t165762),(7,t165763)])
theorem t129335_ok : checkTreeNode 12 85 12 [1,10,9,0,4,0,3,0,6,2,5] [] [] t129335 = true := by
  dsimp only [t129335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165760_ok,t165761_ok,t165762_ok,t165763_ok]
  decide +kernel
def t129334 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129334_ok : checkTreeNode 12 85 12 [1,9,0,0,4,0,3,11,6,2,5] [] [] t129334 = true := by
  decide +kernel
def t129333 : CertTree := (.dual 4 [(1,p 0x992838b1c318818c2),(1,p 0x1218c6)] [])
theorem t129333_ok : checkTreeNode 12 85 12 [1,9,0,0,4,11,3,0,6,2,5] [] [] t129333 = true := by
  decide +kernel
def t129332 : CertTree := (.branch false t165756 [(2,t165757),(5,t165758),(7,t165759)])
theorem t129332_ok : checkTreeNode 12 85 12 [1,9,0,11,4,0,3,0,6,2,5] [] [] t129332 = true := by
  dsimp only [t129332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165756_ok,t165757_ok,t165758_ok,t165759_ok]
  decide +kernel
def t129331 : CertTree := (.branch false t165752 [(3,t165753),(5,t165754),(7,t165755)])
theorem t129331_ok : checkTreeNode 12 85 12 [1,9,11,0,4,0,3,0,6,2,5] [] [] t129331 = true := by
  dsimp only [t129331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165752_ok,t165753_ok,t165754_ok,t165755_ok]
  decide +kernel
def t129330 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t129330_ok : checkTreeNode 12 85 12 [1,9,0,0,4,0,3,0,6,2,5] [11] [] t129330 = true := by
  decide +kernel
def t129329 : CertTree := (.branch false t165748 [(3,t165749),(5,t165750),(8,t165751)])
theorem t129329_ok : checkTreeNode 12 85 12 [1,9,6,0,4,0,3,8,0,2,5] [] [] t129329 = true := by
  dsimp only [t129329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165748_ok,t165749_ok,t165750_ok,t165751_ok]
  decide +kernel
def t129328 : CertTree := (.conflictDup 1 3 6 8)
theorem t129328_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,3,11,10,2,5] [] [] t129328 = true := by
  decide +kernel
def t129327 : CertTree := (.conflictDup 1 3 5 7)
theorem t129327_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,3,0,10,2,5] [] [] t129327 = true := by
  decide +kernel
def t129326 : CertTree := (.conflictDup 2 4 8 11)
theorem t129326_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,3,0,10,2,5] [] [] t129326 = true := by
  decide +kernel
def t129325 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t129325_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,3,0,10,2,5] [11] [] t129325 = true := by
  decide +kernel
def t129324 : CertTree := (.conflictDup 6 8 8 10)
theorem t129324_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,3,10,11,2,5] [] [] t129324 = true := by
  decide +kernel
def t129323 : CertTree := (.conflictDup 1 3 5 7)
theorem t129323_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,3,10,0,2,5] [] [] t129323 = true := by
  decide +kernel
def t129322 : CertTree := (.conflictDup 0 3 3 5)
theorem t129322_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,3,10,0,2,5] [] [] t129322 = true := by
  decide +kernel
def t129321 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129321_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,3,10,0,2,5] [11] [] t129321 = true := by
  decide +kernel
def t91982 : CertTree := (.conflictDup 1 3 8 10)
theorem t91982_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,0,3,10,2,5] [] [] t91982 = true := by
  decide +kernel
def t91981 : CertTree := (.conflictDup 0 3 6 8)
theorem t91981_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,10,3,0,2,5] [] [] t91981 = true := by
  decide +kernel
def t91980 : CertTree := (.branch false t129580 [(3,t129581),(6,t129582),(8,t129583)])
theorem t91980_ok : checkTreeNode 12 85 11 [1,8,4,0,10,6,0,3,0,2,5] [] [] t91980 = true := by
  dsimp only [t91980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129580_ok,t129581_ok,t129582_ok,t129583_ok]
  decide +kernel
def t91979 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a)] [])
theorem t91979_ok : checkTreeNode 12 85 11 [1,8,4,10,0,6,0,3,0,2,5] [] [] t91979 = true := by
  decide +kernel
def t91978 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91978_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,0,3,0,2,5] [10] [] t91978 = true := by
  decide +kernel
def t91977 : CertTree := (.conflictDup 1 3 8 10)
theorem t91977_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,0,3,10,2,5] [] [] t91977 = true := by
  decide +kernel
def t91976 : CertTree := (.conflictDup 0 3 6 8)
theorem t91976_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,10,3,0,2,5] [] [] t91976 = true := by
  decide +kernel
def t91975 : CertTree := (.branch false t129576 [(3,t129577),(6,t129578),(8,t129579)])
theorem t91975_ok : checkTreeNode 12 85 11 [1,8,4,0,6,10,0,3,0,2,5] [] [] t91975 = true := by
  dsimp only [t91975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129576_ok,t129577_ok,t129578_ok,t129579_ok]
  decide +kernel
def t91974 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t91974_ok : checkTreeNode 12 85 11 [1,8,4,10,6,0,0,3,0,2,5] [] [] t91974 = true := by
  decide +kernel
def t91973 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91973_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,0,3,0,2,5] [10] [] t91973 = true := by
  decide +kernel
def t91801 : CertTree := (.conflictDup 6 8 8 11)
theorem t91801_ok : checkTreeNode 12 85 11 [1,0,9,0,4,0,3,10,6,2,5] [] [] t91801 = true := by
  decide +kernel
def t91800 : CertTree := (.conflictDup 5 7 8 11)
theorem t91800_ok : checkTreeNode 12 85 11 [1,0,9,0,4,10,3,0,6,2,5] [] [] t91800 = true := by
  decide +kernel
def t91799 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x172d0722398a1cc4162882),(1,p 0x890838f1cc50e1882)] [])
theorem t91799_ok : checkTreeNode 12 85 11 [1,0,9,10,4,0,3,0,6,2,5] [] [] t91799 = true := by
  decide +kernel
def t91798 : CertTree := (.advance 0 2 t129335)
theorem t91798_ok : checkTreeNode 12 85 11 [1,10,9,0,4,0,3,0,6,2,5] [] [] t91798 = true := by
  dsimp only [t91798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129335_ok]
  decide +kernel
def t91797 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t91797_ok : checkTreeNode 12 85 11 [1,0,9,0,4,0,3,0,6,2,5] [10] [] t91797 = true := by
  decide +kernel
def t91796 : CertTree := (.branch false t129330 [(2,t129331),(3,t129332),(5,t129333),(7,t129334)])
theorem t91796_ok : checkTreeNode 12 85 11 [1,9,0,0,4,0,3,0,6,2,5] [] [] t91796 = true := by
  dsimp only [t91796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129330_ok,t129331_ok,t129332_ok,t129333_ok,t129334_ok]
  decide +kernel
def t91795 : CertTree := (.advance 6 8 t129329)
theorem t91795_ok : checkTreeNode 12 85 11 [1,9,6,0,4,0,3,8,0,2,5] [] [] t91795 = true := by
  dsimp only [t91795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129329_ok]
  decide +kernel
def t91794 : CertTree := (.branch false t129325 [(3,t129326),(5,t129327),(7,t129328)])
theorem t91794_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,3,0,10,2,5] [] [] t91794 = true := by
  dsimp only [t91794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129325_ok,t129326_ok,t129327_ok,t129328_ok]
  decide +kernel
def t91793 : CertTree := (.branch false t129321 [(3,t129322),(5,t129323),(8,t129324)])
theorem t91793_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,3,10,0,2,5] [] [] t91793 = true := by
  dsimp only [t91793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129321_ok,t129322_ok,t129323_ok,t129324_ok]
  decide +kernel
def t91792 : CertTree := (.conflictDup 1 3 4 6)
theorem t91792_ok : checkTreeNode 12 85 11 [1,8,6,0,4,10,3,0,0,2,5] [] [] t91792 = true := by
  decide +kernel
def t91791 : CertTree := (.conflictDup 1 3 3 5)
theorem t91791_ok : checkTreeNode 12 85 11 [1,8,6,10,4,0,3,0,0,2,5] [] [] t91791 = true := by
  decide +kernel
def t91790 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91790_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,3,0,0,2,5] [10] [] t91790 = true := by
  decide +kernel
def t55512 : CertTree := (.conflictDup 4 6 7 10)
theorem t55512_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,3,9,2,5] [] [] t55512 = true := by
  decide +kernel
def t55511 : CertTree := (.dual 16 [(2,p 0x172d2814938d1883122082),(1,p 0xe1882)] [])
theorem t55511_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,9,3,0,2,5] [] [] t55511 = true := by
  decide +kernel
def t55510 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55510_ok : checkTreeNode 12 85 10 [1,0,4,9,8,6,0,3,0,2,5] [] [] t55510 = true := by
  decide +kernel
def t55509 : CertTree := (.conflictDup 0 3 4 6)
theorem t55509_ok : checkTreeNode 12 85 10 [1,9,4,0,8,6,0,3,0,2,5] [] [] t55509 = true := by
  decide +kernel
def t55508 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55508_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,3,0,2,5] [9] [] t55508 = true := by
  decide +kernel
def t55507 : CertTree := (.branch false t91978 [(3,t91979),(4,t91980),(6,t91981),(8,t91982)])
theorem t55507_ok : checkTreeNode 12 85 10 [1,8,4,0,0,6,0,3,0,2,5] [] [] t55507 = true := by
  dsimp only [t55507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91978_ok,t91979_ok,t91980_ok,t91981_ok,t91982_ok]
  decide +kernel
def t55506 : CertTree := (.conflictDup 4 6 7 10)
theorem t55506_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,3,9,2,5] [] [] t55506 = true := by
  decide +kernel
def t55505 : CertTree := (.dual 16 [(2,p 0x172d2814938d1883122082),(1,p 0xe1882)] [])
theorem t55505_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,9,3,0,2,5] [] [] t55505 = true := by
  decide +kernel
def t55504 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t55504_ok : checkTreeNode 12 85 10 [1,0,4,9,6,8,0,3,0,2,5] [] [] t55504 = true := by
  decide +kernel
def t55503 : CertTree := (.conflictDup 0 3 4 6)
theorem t55503_ok : checkTreeNode 12 85 10 [1,9,4,0,6,8,0,3,0,2,5] [] [] t55503 = true := by
  decide +kernel
def t55502 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55502_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,3,0,2,5] [9] [] t55502 = true := by
  decide +kernel
def t55501 : CertTree := (.branch false t91973 [(3,t91974),(5,t91975),(6,t91976),(8,t91977)])
theorem t55501_ok : checkTreeNode 12 85 10 [1,8,4,0,6,0,0,3,0,2,5] [] [] t55501 = true := by
  dsimp only [t55501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91973_ok,t91974_ok,t91975_ok,t91976_ok,t91977_ok]
  decide +kernel
def t55361 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t55361_ok : checkTreeNode 12 85 10 [1,0,0,0,4,0,3,9,6,2,5] [] [] t55361 = true := by
  decide +kernel
def t55360 : CertTree := (.conflictDup 4 6 8 11)
theorem t55360_ok : checkTreeNode 12 85 10 [1,0,0,0,4,9,3,0,6,2,5] [] [] t55360 = true := by
  decide +kernel
def t55359 : CertTree := (.conflictDup 3 5 8 11)
theorem t55359_ok : checkTreeNode 12 85 10 [1,0,0,9,4,0,3,0,6,2,5] [] [] t55359 = true := by
  decide +kernel
def t55358 : CertTree := (.branch false t91797 [(1,t91798),(3,t91799),(5,t91800),(7,t91801)])
theorem t55358_ok : checkTreeNode 12 85 10 [1,0,9,0,4,0,3,0,6,2,5] [] [] t55358 = true := by
  dsimp only [t55358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91797_ok,t91798_ok,t91799_ok,t91800_ok,t91801_ok]
  decide +kernel
def t55357 : CertTree := (.advance 0 2 t91796)
theorem t55357_ok : checkTreeNode 12 85 10 [1,9,0,0,4,0,3,0,6,2,5] [] [] t55357 = true := by
  dsimp only [t55357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91796_ok]
  decide +kernel
def t55356 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t55356_ok : checkTreeNode 12 85 10 [1,0,0,0,4,0,3,0,6,2,5] [9] [] t55356 = true := by
  decide +kernel
def t55355 : CertTree := (.conflictDup 6 8 8 10)
theorem t55355_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,3,8,9,2,5] [] [] t55355 = true := by
  decide +kernel
def t55354 : CertTree := (.dual 50 [(2,p 0x2e5a502d271693111c83162882),(1,p 0x2e5a502d2716930f1c83122082),(7,p 0x14948910830e1882)] [])
theorem t55354_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,3,8,0,2,5] [] [] t55354 = true := by
  decide +kernel
def t55353 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55353_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,3,8,0,2,5] [] [] t55353 = true := by
  decide +kernel
def t55352 : CertTree := (.advance 0 2 t91795)
theorem t55352_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,3,8,0,2,5] [] [] t55352 = true := by
  dsimp only [t55352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91795_ok]
  decide +kernel
def t55351 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55351_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,3,8,0,2,5] [9] [] t55351 = true := by
  decide +kernel
def t55350 : CertTree := (.branch false t91790 [(3,t91791),(5,t91792),(7,t91793),(8,t91794)])
theorem t55350_ok : checkTreeNode 12 85 10 [1,8,6,0,4,0,3,0,0,2,5] [] [] t55350 = true := by
  dsimp only [t55350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91790_ok,t91791_ok,t91792_ok,t91793_ok,t91794_ok]
  decide +kernel
def t29702 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29702_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,3,8,2,5] [] [] t29702 = true := by
  decide +kernel
def t29701 : CertTree := (.dual 10001 [(417,p 0xb96940b49c5a4c4511c83162882),(208,p 0xb96940b49c524c44f1883122082),(1354,p 0x525234910830e1882)] [])
theorem t29701_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,8,3,0,2,5] [] [] t29701 = true := by
  decide +kernel
def t29700 : CertTree := (.branch false t55508 [(1,t55509),(3,t55510),(6,t55511),(8,t55512)])
theorem t29700_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,0,3,0,2,5] [] [] t29700 = true := by
  dsimp only [t29700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55508_ok,t55509_ok,t55510_ok,t55511_ok,t55512_ok]
  decide +kernel
def t29699 : CertTree := (.dual 10000 [(263,p 0xb96941728e62241481ca3162882),(526,p 0xb96941120e61a314814a3122082),(790,p 0xb94941120e61a314814a3122082)] [])
theorem t29699_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,0,3,0,2,5] [] [] t29699 = true := by
  decide +kernel
def t29698 : CertTree := (.advance 0 2 t55507)
theorem t29698_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,0,3,0,2,5] [] [] t29698 = true := by
  dsimp only [t29698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55507_ok]
  decide +kernel
def t29697 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29697_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,3,0,2,5] [8] [] t29697 = true := by
  decide +kernel
def t29696 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29696_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,3,8,2,5] [] [] t29696 = true := by
  decide +kernel
def t29695 : CertTree := (.dual 9998 [(588,p 0xb96940b49c990628f1883162882),(196,p 0xb96940b49c890628d1483162882),(294,p 0xb96940a49c890628b1483122082),(981,p 0x18c60a1082)] [])
theorem t29695_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,8,3,0,2,5] [] [] t29695 = true := by
  decide +kernel
def t29694 : CertTree := (.branch false t55502 [(1,t55503),(3,t55504),(6,t55505),(8,t55506)])
theorem t29694_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,0,3,0,2,5] [] [] t29694 = true := by
  dsimp only [t29694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55502_ok,t55503_ok,t55504_ok,t55505_ok,t55506_ok]
  decide +kernel
def t29693 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29693_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,0,3,0,2,5] [] [] t29693 = true := by
  decide +kernel
def t29692 : CertTree := (.advance 0 2 t55501)
theorem t29692_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,0,3,0,2,5] [] [] t29692 = true := by
  dsimp only [t29692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55501_ok]
  decide +kernel
def t29691 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29691_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,3,0,2,5] [8] [] t29691 = true := by
  decide +kernel
def t29599 : CertTree := (.branch false t55356 [(1,t55357),(2,t55358),(3,t55359),(5,t55360),(7,t55361)])
theorem t29599_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,3,0,6,2,5] [] [] t29599 = true := by
  dsimp only [t29599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55356_ok,t55357_ok,t55358_ok,t55359_ok,t55360_ok,t55361_ok]
  decide +kernel
def t29598 : CertTree := (.dual 10000 [(833,p 0x54a41c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t29598_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,0,8,2,5] [] [] t29598 = true := by
  decide +kernel
def t29597 : CertTree := (.branch false t55351 [(1,t55352),(3,t55353),(5,t55354),(8,t55355)])
theorem t29597_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,8,0,2,5] [] [] t29597 = true := by
  dsimp only [t29597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55351_ok,t55352_ok,t55353_ok,t55354_ok,t55355_ok]
  decide +kernel
def t29596 : CertTree := (.dual 10000 [(98,p 0xbae5a0e2d0616829120831e3882),(294,p 0xbae5a0e2d061482911c831a3082),(588,p 0x5d1210710830b10830e1882),(295,p 0x2e890838b10830e1882),(588,p 0x2e890838910830e1882)] [])
theorem t29596_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,3,0,0,2,5] [] [] t29596 = true := by
  decide +kernel
def t29595 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29595_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,3,0,0,2,5] [] [] t29595 = true := by
  decide +kernel
def t29594 : CertTree := (.advance 0 2 t55350)
theorem t29594_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,3,0,0,2,5] [] [] t29594 = true := by
  dsimp only [t29594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55350_ok]
  decide +kernel
def t29593 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29593_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,0,0,2,5] [8] [] t29593 = true := by
  decide +kernel
def t15130 : CertTree := (.branch false t29697 [(1,t29698),(3,t29699),(4,t29700),(6,t29701),(8,t29702)])
theorem t15130_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,3,0,2,5] [] [] t15130 = true := by
  dsimp only [t15130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29697_ok,t29698_ok,t29699_ok,t29700_ok,t29701_ok,t29702_ok]
  decide +kernel
def t15129 : CertTree := (.branch false t29691 [(1,t29692),(3,t29693),(5,t29694),(6,t29695),(8,t29696)])
theorem t15129_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,3,0,2,5] [] [] t15129 = true := by
  dsimp only [t15129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29691_ok,t29692_ok,t29693_ok,t29694_ok,t29695_ok,t29696_ok]
  decide +kernel
def t15086 : CertTree := (.advance 8 10 t29599)
theorem t15086_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,3,0,6,2,5] [] [] t15086 = true := by
  dsimp only [t15086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29599_ok]
  decide +kernel
def t15085 : CertTree := (.branch false t29593 [(1,t29594),(3,t29595),(5,t29596),(7,t29597),(8,t29598)])
theorem t15085_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,3,0,0,2,5] [] [] t15085 = true := by
  dsimp only [t15085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29593_ok,t29594_ok,t29595_ok,t29596_ok,t29597_ok,t29598_ok]
  decide +kernel
def t15084 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t15084_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,0,7,2,6] [] [] t15084 = true := by
  decide +kernel
def t15083 : CertTree := (.dual 10001 [(811,p 0xb96940b49c990628f1883162882),(270,p 0xb96940949c890628b14830e1882),(135,p 0xd18c50a1082),(1081,p 0xa1082)] [])
theorem t15083_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,7,0,2,6] [] [] t15083 = true := by
  decide +kernel
def t15082 : CertTree := (.dual 10000 [(51,p 0xbae5a0e2d0616829520831e3882),(306,p 0xbae5a0e2d0616829120831e3882),(51,p 0xbae5a0e2d061682911c831a3082),(51,p 0xba2420e18840e1882),(1157,p 0xba2420e14840e1882),(51,p 0x2e421014840a1082),(136,p 0x421010840a1082)] [])
theorem t15082_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,3,0,0,2,6] [] [] t15082 = true := by
  decide +kernel
def t15081 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t15081_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,3,0,0,2,6] [] [] t15081 = true := by
  decide +kernel
def t15080 : CertTree := (.conflictDup 0 2 9 11)
theorem t15080_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,3,0,0,2,6] [] [] t15080 = true := by
  decide +kernel
def t15079 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t15079_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,0,0,2,6] [7] [] t15079 = true := by
  decide +kernel
def t7119 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7119_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,3,6,2,5] [] [] t7119 = true := by
  decide +kernel
def t7118 : CertTree := (.dual 10002 [(556,p 0x172d2816939344f1883162882),(555,p 0x172d2814939144b1483122082),(556,p 0x3cb10840e1882)] [])
theorem t7118_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,6,3,0,2,5] [] [] t7118 = true := by
  decide +kernel
def t7117 : CertTree := (.advance 9 11 t15130)
theorem t7117_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,0,3,0,2,5] [] [] t7117 = true := by
  dsimp only [t7117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15130_ok]
  decide +kernel
def t7116 : CertTree := (.advance 9 11 t15129)
theorem t7116_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,0,3,0,2,5] [] [] t7116 = true := by
  dsimp only [t7116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15129_ok]
  decide +kernel
def t7115 : CertTree := (.dual 10005 [(455,p 0x172d282e9a2414818a3162882),(909,p 0x172d282289a314814a3122082),(454,p 0x1118c60a1082)] [])
theorem t7115_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,0,3,0,2,5] [] [] t7115 = true := by
  decide +kernel
def t7114 : CertTree := (.conflictDup 0 2 9 11)
theorem t7114_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,0,3,0,2,5] [] [] t7114 = true := by
  decide +kernel
def t7113 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7113_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,3,0,2,5] [6] [] t7113 = true := by
  decide +kernel
def t7100 : CertTree := (.advance 9 11 t15086)
theorem t7100_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,0,6,2,5] [] [] t7100 = true := by
  dsimp only [t7100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15086_ok]
  decide +kernel
def t7099 : CertTree := (.dual 10003 [(526,p 0x172d2816939320c51e6962882),(527,p 0x172d2816939120c51a5922082),(526,p 0x18c61238a1082),(526,p 0x631838a1082),(263,p 0xa1082)] [])
theorem t7099_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,6,0,2,5] [] [] t7099 = true := by
  decide +kernel
def t7098 : CertTree := (.dual 10000 [(106,p 0x175cb41c5a0c2d052289e3882),(639,p 0x175cb41c420c21051e5962882),(851,p 0x5d121071638e1882),(106,p 0x25290a1082)] [])
theorem t7098_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,3,0,0,2,5] [] [] t7098 = true := by
  decide +kernel
def t7097 : CertTree := (.dual 10000 [(333,p 0x175cb41c89062883107962882),(334,p 0x175cb41c89062873106962882),(333,p 0x175cb41c88e62873105962882),(1000,p 0x4a5218c60a1082)] [])
theorem t7097_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,3,0,0,2,5] [] [] t7097 = true := by
  decide +kernel
def t7096 : CertTree := (.advance 9 11 t15085)
theorem t7096_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,3,0,0,2,5] [] [] t7096 = true := by
  dsimp only [t7096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15085_ok]
  decide +kernel
def t7095 : CertTree := (.conflictDup 0 2 9 11)
theorem t7095_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,3,0,0,2,5] [] [] t7095 = true := by
  decide +kernel
def t7094 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t7094_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,0,0,2,5] [6] [] t7094 = true := by
  decide +kernel
def t7093 : CertTree := (.branch false t15079 [(1,t15080),(3,t15081),(5,t15082),(7,t15083),(8,t15084)])
theorem t7093_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,3,0,0,2,6] [] [] t7093 = true := by
  dsimp only [t7093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15079_ok,t15080_ok,t15081_ok,t15082_ok,t15083_ok,t15084_ok]
  decide +kernel
def t7092 : CertTree := (.dual 13 [(1,p 0x5cb5a85ad25cb41c990628f1883162882),(1,p 0x172d6a16b49121071e318a14840e1882)] [])
theorem t7092_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,3,0,6,2,0] [] [] t7092 = true := by
  decide +kernel
def t7091 : CertTree := (.dual 9998 [(526,p 0x5cb5a8b96940b49c990628f1883162882),(181,p 0x5cb5a8b96940b49c990628b1483162882),(115,p 0x5cb5a8b96940b49c990628b1483122082),(181,p 0x5cb5a8b96940b49c890628b1483122082),(148,p 0x2e5ad4252910630910830e1882),(148,p 0x5cb5a8418c10840e1882),(543,p 0x5cb5a8318c10840a1082),(148,p 0x2e5ad418c60a1082)] [])
theorem t7091_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,3,6,0,2,0] [] [] t7091 = true := by
  decide +kernel
def t7090 : CertTree := (.dual 9998 [(294,p 0x5cb5a8bae5a0e29061482911c831a3082),(294,p 0x5cb5a8bae520e250612828f18831a3082),(294,p 0x5cb5a8ba6420e18840e1882),(294,p 0x172d6a2e4a1018840e1882),(883,p 0xb96b51321080a1082),(882,p 0x5ad6)] [])
theorem t7090_ok : checkTreeNode 12 85 7 [1,0,5,0,4,6,3,0,0,2,0] [] [] t7090 = true := by
  decide +kernel
def t7089 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4c8314398818c3162882),(1,p 0x2e5ad45d7250722398a18c4122082),(2,p 0x2e5ad45d7210722398a18c4122082),(3,p 0x172d6a2e890838f18c50e1882),(1,p 0x5cb5a8421018c60a1082),(15,p 0x5ad6)] [])
theorem t7089_ok : checkTreeNode 12 85 7 [1,0,5,6,4,0,3,0,0,2,0] [] [] t7089 = true := by
  decide +kernel
def t7088 : CertTree := (.dual 10000 [(833,p 0x5cb5a8bae5a0e44831478a41852082902),(834,p 0x5cb5a8ba2420e3c73142908)] [])
theorem t7088_ok : checkTreeNode 12 85 7 [1,6,5,0,4,0,3,0,0,2,0] [] [] t7088 = true := by
  decide +kernel
def t7087 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f1883162882),(1,p 0xb96b5175c941c88e628d1483122082),(2,p 0xb96b5175c841c88e628d1083122082),(3,p 0x2e5ad45d121071e318a14840e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t7087_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,3,0,0,2,0] [6] [] t7087 = true := by
  decide +kernel
def t2792 : CertTree := (.branch false t7113 [(1,t7114),(3,t7115),(4,t7116),(5,t7117),(6,t7118),(8,t7119)])
theorem t2792_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,3,0,2,5] [] [] t2792 = true := by
  dsimp only [t2792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7113_ok,t7114_ok,t7115_ok,t7116_ok,t7117_ok,t7118_ok,t7119_ok]
  decide +kernel
def t2791 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f1883162882),(1,p 0xb96b50b5a45ad04d13cd1483122082),(2,p 0xb96b50b5a45ad04513cd1083122082),(3,p 0x172d6a16b4913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t2791_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,3,5,2,0] [] [] t2791 = true := by
  decide +kernel
def t2790 : CertTree := (.dual 9998 [(526,p 0xb96b5172d2816939344f1883162882),(181,p 0xb96b5172d2816939344b1483162882),(115,p 0xb96b5172d2816939344b1483122082),(181,p 0xb96b5172d2816939144b1483122082),(148,p 0x172d6a1294912c910830e1882),(148,p 0x2e5ad444b10840e1882),(543,p 0x2e5ad434b10840a1082),(148,p 0xb96b50d14a50a1082)] [])
theorem t2790_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,5,3,0,2,0] [] [] t2790 = true := by
  decide +kernel
def t2789 : CertTree := (.dual 16 [(2,p 0xb96b5172d282241cc44d1483122082),(1,p 0xb96b51529282241cc34910830e1882)] [])
theorem t2789_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,0,3,0,2,0] [] [] t2789 = true := by
  decide +kernel
def t2788 : CertTree := (.dual 100 [(1,p 0xb96b5172d282e890628d1883162882),(7,p 0xb96b5172d282a890628d1883162882),(1,p 0xb96b5172d282a890628b1483162882),(4,p 0xb96b5172d2822890628b10830e1882),(3,p 0x5cb5a84a523cd18c50e1882)] [])
theorem t2788_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,0,3,0,2,0] [] [] t2788 = true := by
  decide +kernel
def t2787 : CertTree := (.dual 10001 [(60,p 0xb96b5172d282689e39481ca3162882),(181,p 0xb96b5172d282689e39481ca3122082),(964,p 0xb96b5172d282689e314814a3122082),(60,p 0xb96b51729282689e314814a3122082),(181,p 0xb96b51725282289e314814a3122082),(120,p 0x172d6a1694913cd14a4122082),(121,p 0x5cb5a84a5244f14a50e1882)] [])
theorem t2787_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,0,3,0,2,0] [] [] t2787 = true := by
  decide +kernel
def t2786 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a8a268a41852082102),(454,p 0xb96b5172d28268a268a41852082102),(455,p 0xb96b5172d28268a268841842082102),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t2786_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,0,3,0,2,0] [] [] t2786 = true := by
  decide +kernel
def t2785 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f1883162882),(1,p 0x172d6a2e5a504d13cd1483122082),(2,p 0x172d6a2e5a504513cd1083122082),(3,p 0x172d6a1694913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t2785_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,3,0,2,0] [5] [] t2785 = true := by
  decide +kernel
def t2775 : CertTree := (.conflictDup 5 7 9 11)
theorem t2775_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,3,0,0,2,5] [] [] t2775 = true := by
  decide +kernel
def t2774 : CertTree := (.conflictDup 5 7 8 10)
theorem t2774_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,3,0,5,2,0] [] [] t2774 = true := by
  decide +kernel
def t2773 : CertTree := (.dual 9998 [(526,p 0xb96b5172d2816938949889e6962882),(181,p 0xb96b5172d281693894988965962882),(115,p 0xb96b5172d281693894988965922082),(181,p 0x5cb5a8b96940b49c8965922082),(148,p 0xb96b5094a459248e1882),(148,p 0x5cb5a859238e1882),(543,p 0xb96b50b10840a1082),(148,p 0x2e5ad414a50a1082)] [])
theorem t2773_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,3,5,0,2,0] [] [] t2773 = true := by
  decide +kernel
def t2772 : CertTree := (.dual 9998 [(294,p 0xb96b5175cb41c520c29052279a3082),(294,p 0xb96b5175ca41c4a0c25051e69a3082),(294,p 0x2e5ad45d321071a38e1882),(294,p 0xb96b51725081a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2772_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,3,0,0,2,0] [] [] t2772 = true := by
  decide +kernel
def t2771 : CertTree := (.dual 10002 [(278,p 0xb96b5175cb41c520c4472905922082),(1111,p 0xb96b51754941c420c3c72905922082),(139,p 0xb96b50a4a438a1082),(694,p 0x172d6a0a1082)] [])
theorem t2771_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,3,0,0,2,0] [] [] t2771 = true := by
  decide +kernel
def t2770 : CertTree := (.dual 10000 [(625,p 0xb96b5175cb41c5a0c44f1c83162882),(312,p 0xb96b51544841c420c34910830e1882),(938,p 0x172d6a2a421034910830e1882)] [])
theorem t2770_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,3,0,0,2,0] [] [] t2770 = true := by
  decide +kernel
def t2769 : CertTree := (.dual 10000 [(222,p 0xb96b5175cb41c5a0c4d13c718838c2),(667,p 0xb96b51754a41c420c3cf24418820c2),(667,p 0xb96b51744841c420c3c924318818c2),(222,p 0xb96b50a4a42108),(4222,p 0x5ad6)] [])
theorem t2769_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,3,0,0,2,0] [] [] t2769 = true := by
  decide +kernel
def t2768 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96838941889e6962882),(1,p 0x172d6a2eb92838841879a5922082),(2,p 0x172d6a2eb90838841879a4922082),(3,p 0xb96b51744841c69638e1882),(1,p 0x172d6a10840b10840a1082),(15,p 0x5ad6)] [])
theorem t2768_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,3,0,0,2,0] [5] [] t2768 = true := by
  decide +kernel
def t2767 : CertTree := (.branch false t7094 [(1,t7095),(2,t7096),(3,t7097),(5,t7098),(7,t7099),(8,t7100)])
theorem t2767_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,3,0,0,2,5] [] [] t2767 = true := by
  dsimp only [t2767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7094_ok,t7095_ok,t7096_ok,t7097_ok,t7098_ok,t7099_ok,t7100_ok]
  decide +kernel
def t2766 : CertTree := (.dual 10002 [(1667,p 0xb96b50b5a4a94838f1cc51a58e1882),(833,p 0x5cb5a85ad218c61638a1082),(833,p 0xb96b50631838a1082)] [])
theorem t2766_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,3,0,5,2,0] [] [] t2766 = true := by
  decide +kernel
def t2765 : CertTree := (.dual 10004 [(870,p 0xb96b5172d2816939320c51e6962882),(217,p 0xb96b517292812939120c51638e1882),(652,p 0x5cb5a838a1082)] [])
theorem t2765_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,3,5,0,2,0] [] [] t2765 = true := by
  decide +kernel
def t2764 : CertTree := (.dual 9998 [(294,p 0xb96b5175cb41c520c29052279a3082),(294,p 0xb96b5175ca41c4a0c25051e69a3082),(294,p 0x2e5ad45d321071a38e1882),(294,p 0xb96b51725081a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2764_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,3,0,0,2,0] [] [] t2764 = true := by
  decide +kernel
def t2763 : CertTree := (.dual 10000 [(837,p 0xb96b5175cb41c99062873106962882),(44,p 0xb96b51754a41c78e62873105962882),(176,p 0xb96b5174c841c78e62873105922082),(309,p 0x5cb5a8525218c60a1082)] [])
theorem t2763_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,3,0,0,2,0] [] [] t2763 = true := by
  decide +kernel
def t2762 : CertTree := (.branch false t7087 [(1,t7088),(3,t7089),(5,t7090),(7,t7091),(8,t7092),(10,t7093)])
theorem t2762_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,3,0,0,2,0] [] [] t2762 = true := by
  dsimp only [t2762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7087_ok,t7088_ok,t7089_ok,t7090_ok,t7091_ok,t7092_ok,t7093_ok]
  decide +kernel
def t2761 : CertTree := (.dual 10000 [(833,p 0xb96b5175cb41c890628f2c518828c2),(834,p 0xb96b51744841c78e628b1c318818c2),(3333,p 0x5ad6)] [])
theorem t2761_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,3,0,0,2,0] [] [] t2761 = true := by
  decide +kernel
def t2760 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839320c51e6962882),(1,p 0x172d6a2eb9283911cc51a5922082),(2,p 0x172d6a2eb9083911cc51a4922082),(3,p 0x172d6a2e890838f18c51638e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t2760_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,3,0,0,2,0] [5] [] t2760 = true := by
  decide +kernel
def t840 : CertTree := (.branch false t2785 [(1,t2786),(3,t2787),(4,t2788),(5,t2789),(6,t2790),(8,t2791),(10,t2792)])
theorem t840_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,0,3,0,2,0] [] [] t840 = true := by
  dsimp only [t840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2785_ok,t2786_ok,t2787_ok,t2788_ok,t2789_ok,t2790_ok,t2791_ok,t2792_ok]
  decide +kernel
def t838 : CertTree := (.dual 48 [(2,p 0x2e5ad45cb4a0ba689e6962882),(1,p 0x2e5ad45cb4a09a279a5922082),(2,p 0x2e5ad45cb4a08a279a4922082),(3,p 0xb96b50b4a489e69638e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t838_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,3,0,2,0] [4] [] t838 = true := by
  decide +kernel
def t836 : CertTree := (.dual 10001 [(143,p 0x172d6a16b4972d072e99e7962882),(143,p 0x172d6a16b4972d072e79e7962882),(285,p 0x172d6a16b4972d072679e5922082),(143,p 0x172d6a16b49529071e7965922082),(429,p 0x172d6a16b49529071e79658e1882),(1714,p 0x2e5ad42d691a59238a1082)] [])
theorem t836_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,3,0,4,2,0] [] [] t836 = true := by
  decide +kernel
def t835 : CertTree := (.dual 9999 [(165,p 0x172d6a2e5a502d272a8a26962882),(331,p 0x172d6a2e5a502d272289e5962882),(578,p 0x172d6a2e5a502d272289a5922082),(83,p 0x172d6a1e59238e1082),(579,p 0x172d6a1a59238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t835_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,3,4,0,2,0] [] [] t835 = true := by
  decide +kernel
def t834 : CertTree := (.branch false t2768 [(1,t2769),(2,t2770),(3,t2771),(4,t2772),(7,t2773),(8,t2774),(10,t2775)])
theorem t834_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,3,0,0,2,0] [] [] t834 = true := by
  dsimp only [t834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2768_ok,t2769_ok,t2770_ok,t2771_ok,t2772_ok,t2773_ok,t2774_ok,t2775_ok]
  decide +kernel
def t833 : CertTree := (.branch false t2760 [(1,t2761),(2,t2762),(3,t2763),(5,t2764),(7,t2765),(8,t2766),(10,t2767)])
theorem t833_ok : checkTreeNode 12 85 5 [1,0,0,0,4,0,3,0,0,2,0] [] [] t833 = true := by
  dsimp only [t833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2760_ok,t2761_ok,t2762_ok,t2763_ok,t2764_ok,t2765_ok,t2766_ok,t2767_ok]
  decide +kernel
end Pure12L85
