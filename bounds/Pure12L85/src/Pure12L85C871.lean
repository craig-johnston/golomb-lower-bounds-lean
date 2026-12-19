import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207037 : CertTree := (.conflictDup 1 3 8 11)
theorem t207037_ok : checkTreeNode 12 85 15 [1,11,8,0,9,7,6,4,14,3,2] [] [] t207037 = true := by
  decide +kernel
def t207036 : CertTree := (.conflictDup 2 4 4 7)
theorem t207036_ok : checkTreeNode 12 85 15 [1,11,8,14,9,7,6,4,0,3,2] [] [] t207036 = true := by
  decide +kernel
def t207035 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207035_ok : checkTreeNode 12 85 15 [1,11,8,0,9,7,6,4,0,3,2] [14] [] t207035 = true := by
  decide +kernel
def t207034 : CertTree := (.conflictDup 2 4 8 11)
theorem t207034_ok : checkTreeNode 12 85 15 [1,8,7,12,13,11,6,4,14,3,2] [] [] t207034 = true := by
  decide +kernel
def t207033 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t207033_ok : checkTreeNode 12 85 15 [1,8,7,12,13,11,6,4,0,3,2] [14] [] t207033 = true := by
  decide +kernel
def t198557 : CertTree := (.branch false t207035 [(3,t207036),(8,t207037)])
theorem t198557_ok : checkTreeNode 12 85 14 [1,11,8,0,9,7,6,4,0,3,2] [] [] t198557 = true := by
  dsimp only [t198557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207035_ok,t207036_ok,t207037_ok]
  decide +kernel
def t198556 : CertTree := (.conflictDup 3 5 8 10)
theorem t198556_ok : checkTreeNode 12 85 14 [1,11,8,9,7,0,6,4,13,3,2] [] [] t198556 = true := by
  decide +kernel
def t198555 : CertTree := (.conflictDup 1 3 5 7)
theorem t198555_ok : checkTreeNode 12 85 14 [1,11,8,9,7,13,6,4,0,3,2] [] [] t198555 = true := by
  decide +kernel
def t198554 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198554_ok : checkTreeNode 12 85 14 [1,11,8,9,7,0,6,4,0,3,2] [13] [] t198554 = true := by
  decide +kernel
def t198553 : CertTree := (.conflictDup 4 6 8 11)
theorem t198553_ok : checkTreeNode 12 85 14 [1,8,0,12,7,11,6,4,13,3,2] [] [] t198553 = true := by
  decide +kernel
def t198552 : CertTree := (.conflictDup 1 3 5 8)
theorem t198552_ok : checkTreeNode 12 85 14 [1,8,13,12,7,11,6,4,0,3,2] [] [] t198552 = true := by
  decide +kernel
def t198551 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198551_ok : checkTreeNode 12 85 14 [1,8,0,12,7,11,6,4,0,3,2] [13] [] t198551 = true := by
  decide +kernel
def t198550 : CertTree := (.conflictDup 3 5 8 11)
theorem t198550_ok : checkTreeNode 12 85 14 [1,8,12,11,7,0,6,4,13,3,2] [] [] t198550 = true := by
  decide +kernel
def t198549 : CertTree := (.conflictDup 2 4 5 8)
theorem t198549_ok : checkTreeNode 12 85 14 [1,8,12,11,7,13,6,4,0,3,2] [] [] t198549 = true := by
  decide +kernel
def t198548 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198548_ok : checkTreeNode 12 85 14 [1,8,12,11,7,0,6,4,0,3,2] [13] [] t198548 = true := by
  decide +kernel
def t198547 : CertTree := (.conflictDup 5 8 8 11)
theorem t198547_ok : checkTreeNode 12 85 14 [1,11,9,7,0,8,6,4,13,3,2] [] [] t198547 = true := by
  decide +kernel
def t198546 : CertTree := (.conflictDup 1 4 4 7)
theorem t198546_ok : checkTreeNode 12 85 14 [1,11,9,7,13,8,6,4,0,3,2] [] [] t198546 = true := by
  decide +kernel
def t198545 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198545_ok : checkTreeNode 12 85 14 [1,11,9,7,0,8,6,4,0,3,2] [13] [] t198545 = true := by
  decide +kernel
def t198544 : CertTree := (.conflictDup 3 5 8 10)
theorem t198544_ok : checkTreeNode 12 85 14 [1,11,8,7,9,0,6,4,13,3,2] [] [] t198544 = true := by
  decide +kernel
def t198543 : CertTree := (.conflictDup 1 3 5 7)
theorem t198543_ok : checkTreeNode 12 85 14 [1,11,8,7,9,13,6,4,0,3,2] [] [] t198543 = true := by
  decide +kernel
def t198542 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198542_ok : checkTreeNode 12 85 14 [1,11,8,7,9,0,6,4,0,3,2] [13] [] t198542 = true := by
  decide +kernel
def t198541 : CertTree := (.conflictDup 5 7 7 9)
theorem t198541_ok : checkTreeNode 12 85 14 [1,8,0,7,12,11,6,4,13,3,2] [] [] t198541 = true := by
  decide +kernel
def t198540 : CertTree := (.conflictDup 1 3 5 8)
theorem t198540_ok : checkTreeNode 12 85 14 [1,8,13,7,12,11,6,4,0,3,2] [] [] t198540 = true := by
  decide +kernel
def t198539 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198539_ok : checkTreeNode 12 85 14 [1,8,0,7,12,11,6,4,0,3,2] [13] [] t198539 = true := by
  decide +kernel
def t198538 : CertTree := (.conflictDup 3 5 8 11)
theorem t198538_ok : checkTreeNode 12 85 14 [1,8,12,7,11,0,6,4,13,3,2] [] [] t198538 = true := by
  decide +kernel
def t198537 : CertTree := (.conflictDup 2 4 5 7)
theorem t198537_ok : checkTreeNode 12 85 14 [1,8,12,7,11,13,6,4,0,3,2] [] [] t198537 = true := by
  decide +kernel
def t198536 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198536_ok : checkTreeNode 12 85 14 [1,8,12,7,11,0,6,4,0,3,2] [13] [] t198536 = true := by
  decide +kernel
def t198535 : CertTree := (.conflictDup 1 3 8 11)
theorem t198535_ok : checkTreeNode 12 85 14 [1,11,7,9,8,0,6,4,13,3,2] [] [] t198535 = true := by
  decide +kernel
def t198534 : CertTree := (.conflictDup 0 3 5 7)
theorem t198534_ok : checkTreeNode 12 85 14 [1,11,7,9,8,13,6,4,0,3,2] [] [] t198534 = true := by
  decide +kernel
def t198533 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198533_ok : checkTreeNode 12 85 14 [1,11,7,9,8,0,6,4,0,3,2] [13] [] t198533 = true := by
  decide +kernel
def t198532 : CertTree := (.conflictDup 1 3 8 11)
theorem t198532_ok : checkTreeNode 12 85 14 [1,11,7,8,9,0,6,4,13,3,2] [] [] t198532 = true := by
  decide +kernel
def t198531 : CertTree := (.conflictDup 0 3 5 7)
theorem t198531_ok : checkTreeNode 12 85 14 [1,11,7,8,9,13,6,4,0,3,2] [] [] t198531 = true := by
  decide +kernel
def t198530 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198530_ok : checkTreeNode 12 85 14 [1,11,7,8,9,0,6,4,0,3,2] [13] [] t198530 = true := by
  decide +kernel
def t198529 : CertTree := (.conflictDup 0 3 8 10)
theorem t198529_ok : checkTreeNode 12 85 14 [1,8,7,0,12,11,6,4,13,3,2] [] [] t198529 = true := by
  decide +kernel
def t198528 : CertTree := (.conflictDup 0 4 4 7)
theorem t198528_ok : checkTreeNode 12 85 14 [1,8,7,13,12,11,6,4,0,3,2] [] [] t198528 = true := by
  decide +kernel
def t198527 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198527_ok : checkTreeNode 12 85 14 [1,8,7,0,12,11,6,4,0,3,2] [13] [] t198527 = true := by
  decide +kernel
def t198526 : CertTree := (.conflictDup 0 3 8 10)
theorem t198526_ok : checkTreeNode 12 85 14 [1,8,7,12,0,11,6,4,13,3,2] [] [] t198526 = true := by
  decide +kernel
def t198525 : CertTree := (.branch false t207033 [(8,t207034)])
theorem t198525_ok : checkTreeNode 12 85 14 [1,8,7,12,13,11,6,4,0,3,2] [] [] t198525 = true := by
  dsimp only [t198525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207033_ok,t207034_ok]
  decide +kernel
def t198524 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198524_ok : checkTreeNode 12 85 14 [1,8,7,12,0,11,6,4,0,3,2] [13] [] t198524 = true := by
  decide +kernel
def t198523 : CertTree := (.conflictDup 5 7 8 11)
theorem t198523_ok : checkTreeNode 12 85 14 [1,8,7,0,11,12,6,4,13,3,2] [] [] t198523 = true := by
  decide +kernel
def t198522 : CertTree := (.conflictDup 0 4 4 7)
theorem t198522_ok : checkTreeNode 12 85 14 [1,8,7,13,11,12,6,4,0,3,2] [] [] t198522 = true := by
  decide +kernel
def t198521 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198521_ok : checkTreeNode 12 85 14 [1,8,7,0,11,12,6,4,0,3,2] [13] [] t198521 = true := by
  decide +kernel
def t198520 : CertTree := (.conflictDup 0 3 8 10)
theorem t198520_ok : checkTreeNode 12 85 14 [1,8,7,12,11,0,6,4,13,3,2] [] [] t198520 = true := by
  decide +kernel
def t198519 : CertTree := (.conflictDup 3 5 5 8)
theorem t198519_ok : checkTreeNode 12 85 14 [1,8,7,12,11,13,6,4,0,3,2] [] [] t198519 = true := by
  decide +kernel
def t198518 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198518_ok : checkTreeNode 12 85 14 [1,8,7,12,11,0,6,4,0,3,2] [13] [] t198518 = true := by
  decide +kernel
def t198517 : CertTree := (.conflictDup 2 4 8 11)
theorem t198517_ok : checkTreeNode 12 85 14 [1,8,7,11,12,0,6,4,13,3,2] [] [] t198517 = true := by
  decide +kernel
def t198516 : CertTree := (.conflictDup 3 5 5 8)
theorem t198516_ok : checkTreeNode 12 85 14 [1,8,7,11,12,13,6,4,0,3,2] [] [] t198516 = true := by
  decide +kernel
def t198515 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198515_ok : checkTreeNode 12 85 14 [1,8,7,11,12,0,6,4,0,3,2] [13] [] t198515 = true := by
  decide +kernel
def t179583 : CertTree := (.advance 5 7 t198557)
theorem t179583_ok : checkTreeNode 12 85 13 [1,11,8,0,9,7,6,4,0,3,2] [] [] t179583 = true := by
  dsimp only [t179583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198557_ok]
  decide +kernel
def t179582 : CertTree := (.branch false t198554 [(5,t198555),(8,t198556)])
theorem t179582_ok : checkTreeNode 12 85 13 [1,11,8,9,7,0,6,4,0,3,2] [] [] t179582 = true := by
  dsimp only [t179582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198554_ok,t198555_ok,t198556_ok]
  decide +kernel
def t179581 : CertTree := (.conflictDup 5 7 8 11)
theorem t179581_ok : checkTreeNode 12 85 13 [1,8,0,0,7,11,6,4,12,3,2] [] [] t179581 = true := by
  decide +kernel
def t179580 : CertTree := (.branch false t198551 [(2,t198552),(8,t198553)])
theorem t179580_ok : checkTreeNode 12 85 13 [1,8,0,12,7,11,6,4,0,3,2] [] [] t179580 = true := by
  dsimp only [t179580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198551_ok,t198552_ok,t198553_ok]
  decide +kernel
def t179579 : CertTree := (.conflictDup 0 3 5 8)
theorem t179579_ok : checkTreeNode 12 85 13 [1,8,12,0,7,11,6,4,0,3,2] [] [] t179579 = true := by
  decide +kernel
def t179578 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t179578_ok : checkTreeNode 12 85 13 [1,8,0,0,7,11,6,4,0,3,2] [12] [] t179578 = true := by
  decide +kernel
def t179577 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t179577_ok : checkTreeNode 12 85 13 [1,8,0,11,7,0,6,4,12,3,2] [] [] t179577 = true := by
  decide +kernel
def t179576 : CertTree := (.conflictDup 3 5 5 7)
theorem t179576_ok : checkTreeNode 12 85 13 [1,8,0,11,7,12,6,4,0,3,2] [] [] t179576 = true := by
  decide +kernel
def t179575 : CertTree := (.branch false t198548 [(5,t198549),(8,t198550)])
theorem t179575_ok : checkTreeNode 12 85 13 [1,8,12,11,7,0,6,4,0,3,2] [] [] t179575 = true := by
  dsimp only [t179575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198548_ok,t198549_ok,t198550_ok]
  decide +kernel
def t179574 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179574_ok : checkTreeNode 12 85 13 [1,8,0,11,7,0,6,4,0,3,2] [12] [] t179574 = true := by
  decide +kernel
def t179573 : CertTree := (.conflictDup 1 3 7 10)
theorem t179573_ok : checkTreeNode 12 85 13 [1,8,11,0,7,0,6,4,12,3,2] [] [] t179573 = true := by
  decide +kernel
def t179572 : CertTree := (.conflictDup 1 3 4 6)
theorem t179572_ok : checkTreeNode 12 85 13 [1,8,11,0,7,12,6,4,0,3,2] [] [] t179572 = true := by
  decide +kernel
def t179571 : CertTree := (.conflictDup 1 3 3 5)
theorem t179571_ok : checkTreeNode 12 85 13 [1,8,11,12,7,0,6,4,0,3,2] [] [] t179571 = true := by
  decide +kernel
def t179570 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179570_ok : checkTreeNode 12 85 13 [1,8,11,0,7,0,6,4,0,3,2] [12] [] t179570 = true := by
  decide +kernel
def t179569 : CertTree := (.branch false t198545 [(4,t198546),(8,t198547)])
theorem t179569_ok : checkTreeNode 12 85 13 [1,11,9,7,0,8,6,4,0,3,2] [] [] t179569 = true := by
  dsimp only [t179569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198545_ok,t198546_ok,t198547_ok]
  decide +kernel
def t179568 : CertTree := (.branch false t198542 [(5,t198543),(8,t198544)])
theorem t179568_ok : checkTreeNode 12 85 13 [1,11,8,7,9,0,6,4,0,3,2] [] [] t179568 = true := by
  dsimp only [t179568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198542_ok,t198543_ok,t198544_ok]
  decide +kernel
def t179567 : CertTree := (.conflictDup 5 7 8 11)
theorem t179567_ok : checkTreeNode 12 85 13 [1,8,0,7,0,11,6,4,12,3,2] [] [] t179567 = true := by
  decide +kernel
def t179566 : CertTree := (.branch false t198539 [(2,t198540),(8,t198541)])
theorem t179566_ok : checkTreeNode 12 85 13 [1,8,0,7,12,11,6,4,0,3,2] [] [] t179566 = true := by
  dsimp only [t179566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198539_ok,t198540_ok,t198541_ok]
  decide +kernel
def t179565 : CertTree := (.conflictDup 0 3 5 8)
theorem t179565_ok : checkTreeNode 12 85 13 [1,8,12,7,0,11,6,4,0,3,2] [] [] t179565 = true := by
  decide +kernel
def t179564 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t179564_ok : checkTreeNode 12 85 13 [1,8,0,7,0,11,6,4,0,3,2] [12] [] t179564 = true := by
  decide +kernel
def t179563 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t179563_ok : checkTreeNode 12 85 13 [1,8,0,7,11,0,6,4,12,3,2] [] [] t179563 = true := by
  decide +kernel
def t179562 : CertTree := (.conflictDup 3 5 5 7)
theorem t179562_ok : checkTreeNode 12 85 13 [1,8,0,7,11,12,6,4,0,3,2] [] [] t179562 = true := by
  decide +kernel
def t179561 : CertTree := (.branch false t198536 [(5,t198537),(8,t198538)])
theorem t179561_ok : checkTreeNode 12 85 13 [1,8,12,7,11,0,6,4,0,3,2] [] [] t179561 = true := by
  dsimp only [t179561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198536_ok,t198537_ok,t198538_ok]
  decide +kernel
def t179560 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179560_ok : checkTreeNode 12 85 13 [1,8,0,7,11,0,6,4,0,3,2] [12] [] t179560 = true := by
  decide +kernel
def t179559 : CertTree := (.conflictDup 1 3 7 10)
theorem t179559_ok : checkTreeNode 12 85 13 [1,8,11,7,0,0,6,4,12,3,2] [] [] t179559 = true := by
  decide +kernel
def t179558 : CertTree := (.conflictDup 2 4 5 7)
theorem t179558_ok : checkTreeNode 12 85 13 [1,8,11,7,0,12,6,4,0,3,2] [] [] t179558 = true := by
  decide +kernel
def t179557 : CertTree := (.conflictDup 1 3 3 5)
theorem t179557_ok : checkTreeNode 12 85 13 [1,8,11,7,12,0,6,4,0,3,2] [] [] t179557 = true := by
  decide +kernel
def t179556 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179556_ok : checkTreeNode 12 85 13 [1,8,11,7,0,0,6,4,0,3,2] [12] [] t179556 = true := by
  decide +kernel
def t179555 : CertTree := (.conflictDup 4 6 7 10)
theorem t179555_ok : checkTreeNode 12 85 13 [1,0,7,9,11,8,6,4,12,3,2] [] [] t179555 = true := by
  decide +kernel
def t179554 : CertTree := (.conflictDup 0 4 4 8)
theorem t179554_ok : checkTreeNode 12 85 13 [1,12,7,9,11,8,6,4,0,3,2] [] [] t179554 = true := by
  decide +kernel
def t179553 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t179553_ok : checkTreeNode 12 85 13 [1,0,7,9,11,8,6,4,0,3,2] [12] [] t179553 = true := by
  decide +kernel
def t179552 : CertTree := (.branch false t198533 [(5,t198534),(8,t198535)])
theorem t179552_ok : checkTreeNode 12 85 13 [1,11,7,9,8,0,6,4,0,3,2] [] [] t179552 = true := by
  dsimp only [t179552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198533_ok,t198534_ok,t198535_ok]
  decide +kernel
def t179551 : CertTree := (.branch false t198530 [(5,t198531),(8,t198532)])
theorem t179551_ok : checkTreeNode 12 85 13 [1,11,7,8,9,0,6,4,0,3,2] [] [] t179551 = true := by
  dsimp only [t179551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198530_ok,t198531_ok,t198532_ok]
  decide +kernel
def t179550 : CertTree := (.conflictDup 5 7 8 11)
theorem t179550_ok : checkTreeNode 12 85 13 [1,8,7,0,0,11,6,4,12,3,2] [] [] t179550 = true := by
  decide +kernel
def t179549 : CertTree := (.branch false t198527 [(3,t198528),(8,t198529)])
theorem t179549_ok : checkTreeNode 12 85 13 [1,8,7,0,12,11,6,4,0,3,2] [] [] t179549 = true := by
  dsimp only [t179549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198527_ok,t198528_ok,t198529_ok]
  decide +kernel
def t179548 : CertTree := (.branch false t198524 [(4,t198525),(8,t198526)])
theorem t179548_ok : checkTreeNode 12 85 13 [1,8,7,12,0,11,6,4,0,3,2] [] [] t179548 = true := by
  dsimp only [t179548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198524_ok,t198525_ok,t198526_ok]
  decide +kernel
def t179547 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t179547_ok : checkTreeNode 12 85 13 [1,8,7,0,0,11,6,4,0,3,2] [12] [] t179547 = true := by
  decide +kernel
def t179546 : CertTree := (.conflictDup 1 3 8 10)
theorem t179546_ok : checkTreeNode 12 85 13 [1,8,7,0,11,0,6,4,12,3,2] [] [] t179546 = true := by
  decide +kernel
def t179545 : CertTree := (.branch false t198521 [(3,t198522),(8,t198523)])
theorem t179545_ok : checkTreeNode 12 85 13 [1,8,7,0,11,12,6,4,0,3,2] [] [] t179545 = true := by
  dsimp only [t179545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198521_ok,t198522_ok,t198523_ok]
  decide +kernel
def t179544 : CertTree := (.branch false t198518 [(5,t198519),(8,t198520)])
theorem t179544_ok : checkTreeNode 12 85 13 [1,8,7,12,11,0,6,4,0,3,2] [] [] t179544 = true := by
  dsimp only [t179544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198518_ok,t198519_ok,t198520_ok]
  decide +kernel
def t179543 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179543_ok : checkTreeNode 12 85 13 [1,8,7,0,11,0,6,4,0,3,2] [12] [] t179543 = true := by
  decide +kernel
def t179542 : CertTree := (.conflictDup 1 3 8 10)
theorem t179542_ok : checkTreeNode 12 85 13 [1,8,7,11,0,0,6,4,12,3,2] [] [] t179542 = true := by
  decide +kernel
def t179541 : CertTree := (.conflictDup 2 4 5 7)
theorem t179541_ok : checkTreeNode 12 85 13 [1,8,7,11,0,12,6,4,0,3,2] [] [] t179541 = true := by
  decide +kernel
def t179540 : CertTree := (.branch false t198515 [(5,t198516),(8,t198517)])
theorem t179540_ok : checkTreeNode 12 85 13 [1,8,7,11,12,0,6,4,0,3,2] [] [] t179540 = true := by
  dsimp only [t179540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198515_ok,t198516_ok,t198517_ok]
  decide +kernel
def t179539 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179539_ok : checkTreeNode 12 85 13 [1,8,7,11,0,0,6,4,0,3,2] [12] [] t179539 = true := by
  decide +kernel
def t147171 : CertTree := (.conflictDup 4 6 7 9)
theorem t147171_ok : checkTreeNode 12 85 12 [1,0,9,0,8,7,6,4,11,3,2] [] [] t147171 = true := by
  decide +kernel
def t147170 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d261a3082)] [])
theorem t147170_ok : checkTreeNode 12 85 12 [1,0,9,11,8,7,6,4,0,3,2] [] [] t147170 = true := by
  decide +kernel
def t147169 : CertTree := (.conflictDup 0 3 4 7)
theorem t147169_ok : checkTreeNode 12 85 12 [1,11,9,0,8,7,6,4,0,3,2] [] [] t147169 = true := by
  decide +kernel
def t147168 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t147168_ok : checkTreeNode 12 85 12 [1,0,9,0,8,7,6,4,0,3,2] [11] [] t147168 = true := by
  decide +kernel
def t147167 : CertTree := (.conflictDup 4 6 8 11)
theorem t147167_ok : checkTreeNode 12 85 12 [1,0,8,0,9,7,6,4,11,3,2] [] [] t147167 = true := by
  decide +kernel
def t147166 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d261a3082)] [])
theorem t147166_ok : checkTreeNode 12 85 12 [1,0,8,11,9,7,6,4,0,3,2] [] [] t147166 = true := by
  decide +kernel
def t147165 : CertTree := (.advance 0 2 t179583)
theorem t147165_ok : checkTreeNode 12 85 12 [1,11,8,0,9,7,6,4,0,3,2] [] [] t147165 = true := by
  dsimp only [t147165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179583_ok]
  decide +kernel
def t147164 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t147164_ok : checkTreeNode 12 85 12 [1,0,8,0,9,7,6,4,0,3,2] [11] [] t147164 = true := by
  decide +kernel
def t147163 : CertTree := (.conflictDup 5 7 8 10)
theorem t147163_ok : checkTreeNode 12 85 12 [1,0,9,0,7,8,6,4,11,3,2] [] [] t147163 = true := by
  decide +kernel
def t147162 : CertTree := (.conflictDup 3 5 5 8)
theorem t147162_ok : checkTreeNode 12 85 12 [1,0,9,11,7,8,6,4,0,3,2] [] [] t147162 = true := by
  decide +kernel
def t147161 : CertTree := (.conflictDup 0 3 4 7)
theorem t147161_ok : checkTreeNode 12 85 12 [1,11,9,0,7,8,6,4,0,3,2] [] [] t147161 = true := by
  decide +kernel
def t147160 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t147160_ok : checkTreeNode 12 85 12 [1,0,9,0,7,8,6,4,0,3,2] [11] [] t147160 = true := by
  decide +kernel
def t147159 : CertTree := (.conflictDup 4 6 8 11)
theorem t147159_ok : checkTreeNode 12 85 12 [1,0,8,0,7,9,6,4,11,3,2] [] [] t147159 = true := by
  decide +kernel
def t147158 : CertTree := (.conflictDup 2 4 5 8)
theorem t147158_ok : checkTreeNode 12 85 12 [1,0,8,11,7,9,6,4,0,3,2] [] [] t147158 = true := by
  decide +kernel
def t147157 : CertTree := (.conflictDup 1 3 5 8)
theorem t147157_ok : checkTreeNode 12 85 12 [1,11,8,0,7,9,6,4,0,3,2] [] [] t147157 = true := by
  decide +kernel
def t147156 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t147156_ok : checkTreeNode 12 85 12 [1,0,8,0,7,9,6,4,0,3,2] [11] [] t147156 = true := by
  decide +kernel
def t147155 : CertTree := (.conflictDup 3 5 8 11)
theorem t147155_ok : checkTreeNode 12 85 12 [1,0,8,9,7,0,6,4,11,3,2] [] [] t147155 = true := by
  decide +kernel
def t147154 : CertTree := (.conflictDup 2 4 5 7)
theorem t147154_ok : checkTreeNode 12 85 12 [1,0,8,9,7,11,6,4,0,3,2] [] [] t147154 = true := by
  decide +kernel
def t147153 : CertTree := (.advance 0 2 t179582)
theorem t147153_ok : checkTreeNode 12 85 12 [1,11,8,9,7,0,6,4,0,3,2] [] [] t147153 = true := by
  dsimp only [t147153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179582_ok]
  decide +kernel
def t147152 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147152_ok : checkTreeNode 12 85 12 [1,0,8,9,7,0,6,4,0,3,2] [11] [] t147152 = true := by
  decide +kernel
def t147151 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147151_ok : checkTreeNode 12 85 12 [1,8,0,0,7,0,6,4,11,3,2] [] [] t147151 = true := by
  decide +kernel
def t147150 : CertTree := (.branch false t179578 [(2,t179579),(3,t179580),(8,t179581)])
theorem t147150_ok : checkTreeNode 12 85 12 [1,8,0,0,7,11,6,4,0,3,2] [] [] t147150 = true := by
  dsimp only [t147150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179578_ok,t179579_ok,t179580_ok,t179581_ok]
  decide +kernel
def t147149 : CertTree := (.branch false t179574 [(2,t179575),(5,t179576),(8,t179577)])
theorem t147149_ok : checkTreeNode 12 85 12 [1,8,0,11,7,0,6,4,0,3,2] [] [] t147149 = true := by
  dsimp only [t147149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179574_ok,t179575_ok,t179576_ok,t179577_ok]
  decide +kernel
def t147148 : CertTree := (.branch false t179570 [(3,t179571),(5,t179572),(8,t179573)])
theorem t147148_ok : checkTreeNode 12 85 12 [1,8,11,0,7,0,6,4,0,3,2] [] [] t147148 = true := by
  dsimp only [t147148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179570_ok,t179571_ok,t179572_ok,t179573_ok]
  decide +kernel
def t147147 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147147_ok : checkTreeNode 12 85 12 [1,8,0,0,7,0,6,4,0,3,2] [11] [] t147147 = true := by
  decide +kernel
def t147146 : CertTree := (.conflictDup 2 4 8 11)
theorem t147146_ok : checkTreeNode 12 85 12 [1,0,9,7,0,8,6,4,11,3,2] [] [] t147146 = true := by
  decide +kernel
def t147145 : CertTree := (.conflictDup 3 5 5 8)
theorem t147145_ok : checkTreeNode 12 85 12 [1,0,9,7,11,8,6,4,0,3,2] [] [] t147145 = true := by
  decide +kernel
def t147144 : CertTree := (.advance 0 2 t179569)
theorem t147144_ok : checkTreeNode 12 85 12 [1,11,9,7,0,8,6,4,0,3,2] [] [] t147144 = true := by
  dsimp only [t147144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179569_ok]
  decide +kernel
def t147143 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t147143_ok : checkTreeNode 12 85 12 [1,0,9,7,0,8,6,4,0,3,2] [11] [] t147143 = true := by
  decide +kernel
def t147142 : CertTree := (.conflictDup 3 5 8 11)
theorem t147142_ok : checkTreeNode 12 85 12 [1,0,8,7,9,0,6,4,11,3,2] [] [] t147142 = true := by
  decide +kernel
def t147141 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t147141_ok : checkTreeNode 12 85 12 [1,0,8,7,9,11,6,4,0,3,2] [] [] t147141 = true := by
  decide +kernel
def t147140 : CertTree := (.advance 0 2 t179568)
theorem t147140_ok : checkTreeNode 12 85 12 [1,11,8,7,9,0,6,4,0,3,2] [] [] t147140 = true := by
  dsimp only [t147140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179568_ok]
  decide +kernel
def t147139 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147139_ok : checkTreeNode 12 85 12 [1,0,8,7,9,0,6,4,0,3,2] [11] [] t147139 = true := by
  decide +kernel
def t147138 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t147138_ok : checkTreeNode 12 85 12 [1,8,0,7,0,0,6,4,11,3,2] [] [] t147138 = true := by
  decide +kernel
def t147137 : CertTree := (.branch false t179564 [(2,t179565),(4,t179566),(8,t179567)])
theorem t147137_ok : checkTreeNode 12 85 12 [1,8,0,7,0,11,6,4,0,3,2] [] [] t147137 = true := by
  dsimp only [t147137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179564_ok,t179565_ok,t179566_ok,t179567_ok]
  decide +kernel
def t147136 : CertTree := (.branch false t179560 [(2,t179561),(5,t179562),(8,t179563)])
theorem t147136_ok : checkTreeNode 12 85 12 [1,8,0,7,11,0,6,4,0,3,2] [] [] t147136 = true := by
  dsimp only [t147136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179560_ok,t179561_ok,t179562_ok,t179563_ok]
  decide +kernel
def t147135 : CertTree := (.branch false t179556 [(4,t179557),(5,t179558),(8,t179559)])
theorem t147135_ok : checkTreeNode 12 85 12 [1,8,11,7,0,0,6,4,0,3,2] [] [] t147135 = true := by
  dsimp only [t147135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179556_ok,t179557_ok,t179558_ok,t179559_ok]
  decide +kernel
def t147134 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t147134_ok : checkTreeNode 12 85 12 [1,8,0,7,0,0,6,4,0,3,2] [11] [] t147134 = true := by
  decide +kernel
def t147133 : CertTree := (.conflictDup 5 7 8 10)
theorem t147133_ok : checkTreeNode 12 85 12 [1,0,7,0,9,8,6,4,11,3,2] [] [] t147133 = true := by
  decide +kernel
def t147132 : CertTree := (.conflictDup 2 4 5 8)
theorem t147132_ok : checkTreeNode 12 85 12 [1,0,7,11,9,8,6,4,0,3,2] [] [] t147132 = true := by
  decide +kernel
def t147131 : CertTree := (.conflictDup 1 3 5 8)
theorem t147131_ok : checkTreeNode 12 85 12 [1,11,7,0,9,8,6,4,0,3,2] [] [] t147131 = true := by
  decide +kernel
def t147130 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t147130_ok : checkTreeNode 12 85 12 [1,0,7,0,9,8,6,4,0,3,2] [11] [] t147130 = true := by
  decide +kernel
def t147129 : CertTree := (.conflictDup 2 4 8 11)
theorem t147129_ok : checkTreeNode 12 85 12 [1,0,7,9,0,8,6,4,11,3,2] [] [] t147129 = true := by
  decide +kernel
def t147128 : CertTree := (.branch false t179553 [(1,t179554),(8,t179555)])
theorem t147128_ok : checkTreeNode 12 85 12 [1,0,7,9,11,8,6,4,0,3,2] [] [] t147128 = true := by
  dsimp only [t147128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179553_ok,t179554_ok,t179555_ok]
  decide +kernel
def t147127 : CertTree := (.conflictDup 1 3 5 8)
theorem t147127_ok : checkTreeNode 12 85 12 [1,11,7,9,0,8,6,4,0,3,2] [] [] t147127 = true := by
  decide +kernel
def t147126 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t147126_ok : checkTreeNode 12 85 12 [1,0,7,9,0,8,6,4,0,3,2] [11] [] t147126 = true := by
  decide +kernel
def t147125 : CertTree := (.conflictDup 5 7 7 9)
theorem t147125_ok : checkTreeNode 12 85 12 [1,0,7,0,8,9,6,4,11,3,2] [] [] t147125 = true := by
  decide +kernel
def t147124 : CertTree := (.conflictDup 3 5 5 8)
theorem t147124_ok : checkTreeNode 12 85 12 [1,0,7,11,8,9,6,4,0,3,2] [] [] t147124 = true := by
  decide +kernel
def t147123 : CertTree := (.conflictDup 0 3 5 8)
theorem t147123_ok : checkTreeNode 12 85 12 [1,11,7,0,8,9,6,4,0,3,2] [] [] t147123 = true := by
  decide +kernel
def t147122 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t147122_ok : checkTreeNode 12 85 12 [1,0,7,0,8,9,6,4,0,3,2] [11] [] t147122 = true := by
  decide +kernel
def t147121 : CertTree := (.conflictDup 2 4 8 11)
theorem t147121_ok : checkTreeNode 12 85 12 [1,0,7,9,8,0,6,4,11,3,2] [] [] t147121 = true := by
  decide +kernel
def t147120 : CertTree := (.conflictDup 3 5 5 7)
theorem t147120_ok : checkTreeNode 12 85 12 [1,0,7,9,8,11,6,4,0,3,2] [] [] t147120 = true := by
  decide +kernel
def t147119 : CertTree := (.advance 0 2 t179552)
theorem t147119_ok : checkTreeNode 12 85 12 [1,11,7,9,8,0,6,4,0,3,2] [] [] t147119 = true := by
  dsimp only [t147119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179552_ok]
  decide +kernel
def t147118 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147118_ok : checkTreeNode 12 85 12 [1,0,7,9,8,0,6,4,0,3,2] [11] [] t147118 = true := by
  decide +kernel
def t147117 : CertTree := (.conflictDup 2 4 7 9)
theorem t147117_ok : checkTreeNode 12 85 12 [1,0,7,8,9,0,6,4,11,3,2] [] [] t147117 = true := by
  decide +kernel
def t147116 : CertTree := (.conflictDup 3 5 5 7)
theorem t147116_ok : checkTreeNode 12 85 12 [1,0,7,8,9,11,6,4,0,3,2] [] [] t147116 = true := by
  decide +kernel
def t147115 : CertTree := (.advance 0 2 t179551)
theorem t147115_ok : checkTreeNode 12 85 12 [1,11,7,8,9,0,6,4,0,3,2] [] [] t147115 = true := by
  dsimp only [t147115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179551_ok]
  decide +kernel
def t147114 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147114_ok : checkTreeNode 12 85 12 [1,0,7,8,9,0,6,4,0,3,2] [11] [] t147114 = true := by
  decide +kernel
def t147113 : CertTree := (.conflictDup 0 3 8 11)
theorem t147113_ok : checkTreeNode 12 85 12 [1,8,7,0,0,0,6,4,11,3,2] [] [] t147113 = true := by
  decide +kernel
def t147112 : CertTree := (.branch false t179547 [(3,t179548),(4,t179549),(8,t179550)])
theorem t147112_ok : checkTreeNode 12 85 12 [1,8,7,0,0,11,6,4,0,3,2] [] [] t147112 = true := by
  dsimp only [t147112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179547_ok,t179548_ok,t179549_ok,t179550_ok]
  decide +kernel
def t147111 : CertTree := (.branch false t179543 [(3,t179544),(5,t179545),(8,t179546)])
theorem t147111_ok : checkTreeNode 12 85 12 [1,8,7,0,11,0,6,4,0,3,2] [] [] t147111 = true := by
  dsimp only [t147111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179543_ok,t179544_ok,t179545_ok,t179546_ok]
  decide +kernel
def t147110 : CertTree := (.branch false t179539 [(4,t179540),(5,t179541),(8,t179542)])
theorem t147110_ok : checkTreeNode 12 85 12 [1,8,7,11,0,0,6,4,0,3,2] [] [] t147110 = true := by
  dsimp only [t147110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179539_ok,t179540_ok,t179541_ok,t179542_ok]
  decide +kernel
def t147109 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t147109_ok : checkTreeNode 12 85 12 [1,8,7,0,0,0,6,4,0,3,2] [11] [] t147109 = true := by
  decide +kernel
def t107206 : CertTree := (.branch false t147168 [(1,t147169),(3,t147170),(8,t147171)])
theorem t107206_ok : checkTreeNode 12 85 11 [1,0,9,0,8,7,6,4,0,3,2] [] [] t107206 = true := by
  dsimp only [t107206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147168_ok,t147169_ok,t147170_ok,t147171_ok]
  decide +kernel
def t107205 : CertTree := (.branch false t147164 [(1,t147165),(3,t147166),(8,t147167)])
theorem t107205_ok : checkTreeNode 12 85 11 [1,0,8,0,9,7,6,4,0,3,2] [] [] t107205 = true := by
  dsimp only [t107205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147164_ok,t147165_ok,t147166_ok,t147167_ok]
  decide +kernel
def t107204 : CertTree := (.branch false t147160 [(1,t147161),(3,t147162),(8,t147163)])
theorem t107204_ok : checkTreeNode 12 85 11 [1,0,9,0,7,8,6,4,0,3,2] [] [] t107204 = true := by
  dsimp only [t107204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147160_ok,t147161_ok,t147162_ok,t147163_ok]
  decide +kernel
def t107203 : CertTree := (.branch false t147156 [(1,t147157),(3,t147158),(8,t147159)])
theorem t107203_ok : checkTreeNode 12 85 11 [1,0,8,0,7,9,6,4,0,3,2] [] [] t107203 = true := by
  dsimp only [t107203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147156_ok,t147157_ok,t147158_ok,t147159_ok]
  decide +kernel
def t107202 : CertTree := (.branch false t147152 [(1,t147153),(5,t147154),(8,t147155)])
theorem t107202_ok : checkTreeNode 12 85 11 [1,0,8,9,7,0,6,4,0,3,2] [] [] t107202 = true := by
  dsimp only [t107202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147152_ok,t147153_ok,t147154_ok,t147155_ok]
  decide +kernel
def t107201 : CertTree := (.branch false t147147 [(2,t147148),(3,t147149),(5,t147150),(8,t147151)])
theorem t107201_ok : checkTreeNode 12 85 11 [1,8,0,0,7,0,6,4,0,3,2] [] [] t107201 = true := by
  dsimp only [t107201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147147_ok,t147148_ok,t147149_ok,t147150_ok,t147151_ok]
  decide +kernel
def t107200 : CertTree := (.branch false t147143 [(1,t147144),(4,t147145),(8,t147146)])
theorem t107200_ok : checkTreeNode 12 85 11 [1,0,9,7,0,8,6,4,0,3,2] [] [] t107200 = true := by
  dsimp only [t107200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147143_ok,t147144_ok,t147145_ok,t147146_ok]
  decide +kernel
def t107199 : CertTree := (.branch false t147139 [(1,t147140),(5,t147141),(8,t147142)])
theorem t107199_ok : checkTreeNode 12 85 11 [1,0,8,7,9,0,6,4,0,3,2] [] [] t107199 = true := by
  dsimp only [t107199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147139_ok,t147140_ok,t147141_ok,t147142_ok]
  decide +kernel
def t107198 : CertTree := (.branch false t147134 [(2,t147135),(4,t147136),(5,t147137),(8,t147138)])
theorem t107198_ok : checkTreeNode 12 85 11 [1,8,0,7,0,0,6,4,0,3,2] [] [] t107198 = true := by
  dsimp only [t107198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147134_ok,t147135_ok,t147136_ok,t147137_ok,t147138_ok]
  decide +kernel
def t107197 : CertTree := (.branch false t147130 [(1,t147131),(3,t147132),(8,t147133)])
theorem t107197_ok : checkTreeNode 12 85 11 [1,0,7,0,9,8,6,4,0,3,2] [] [] t107197 = true := by
  dsimp only [t107197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147130_ok,t147131_ok,t147132_ok,t147133_ok]
  decide +kernel
def t107196 : CertTree := (.branch false t147126 [(1,t147127),(4,t147128),(8,t147129)])
theorem t107196_ok : checkTreeNode 12 85 11 [1,0,7,9,0,8,6,4,0,3,2] [] [] t107196 = true := by
  dsimp only [t107196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147126_ok,t147127_ok,t147128_ok,t147129_ok]
  decide +kernel
def t107195 : CertTree := (.branch false t147122 [(1,t147123),(3,t147124),(8,t147125)])
theorem t107195_ok : checkTreeNode 12 85 11 [1,0,7,0,8,9,6,4,0,3,2] [] [] t107195 = true := by
  dsimp only [t107195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147122_ok,t147123_ok,t147124_ok,t147125_ok]
  decide +kernel
def t107194 : CertTree := (.branch false t147118 [(1,t147119),(5,t147120),(8,t147121)])
theorem t107194_ok : checkTreeNode 12 85 11 [1,0,7,9,8,0,6,4,0,3,2] [] [] t107194 = true := by
  dsimp only [t107194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147118_ok,t147119_ok,t147120_ok,t147121_ok]
  decide +kernel
def t107193 : CertTree := (.branch false t147114 [(1,t147115),(5,t147116),(8,t147117)])
theorem t107193_ok : checkTreeNode 12 85 11 [1,0,7,8,9,0,6,4,0,3,2] [] [] t107193 = true := by
  dsimp only [t107193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147114_ok,t147115_ok,t147116_ok,t147117_ok]
  decide +kernel
def t107192 : CertTree := (.branch false t147109 [(3,t147110),(4,t147111),(5,t147112),(8,t147113)])
theorem t107192_ok : checkTreeNode 12 85 11 [1,8,7,0,0,0,6,4,0,3,2] [] [] t107192 = true := by
  dsimp only [t107192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147109_ok,t147110_ok,t147111_ok,t147112_ok,t147113_ok]
  decide +kernel
def t69105 : CertTree := (.conflictDup 5 7 7 9)
theorem t69105_ok : checkTreeNode 12 85 10 [1,0,0,0,8,7,6,4,9,3,2] [] [] t69105 = true := by
  decide +kernel
def t69104 : CertTree := (.conflictDup 3 5 5 8)
theorem t69104_ok : checkTreeNode 12 85 10 [1,0,0,9,8,7,6,4,0,3,2] [] [] t69104 = true := by
  decide +kernel
def t69103 : CertTree := (.advance 6 8 t107206)
theorem t69103_ok : checkTreeNode 12 85 10 [1,0,9,0,8,7,6,4,0,3,2] [] [] t69103 = true := by
  dsimp only [t69103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107206_ok]
  decide +kernel
def t69102 : CertTree := (.conflictDup 0 2 6 8)
theorem t69102_ok : checkTreeNode 12 85 10 [1,9,0,0,8,7,6,4,0,3,2] [] [] t69102 = true := by
  decide +kernel
def t69101 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t69101_ok : checkTreeNode 12 85 10 [1,0,0,0,8,7,6,4,0,3,2] [9] [] t69101 = true := by
  decide +kernel
def t69100 : CertTree := (.conflictDup 5 7 7 9)
theorem t69100_ok : checkTreeNode 12 85 10 [1,0,0,8,0,7,6,4,9,3,2] [] [] t69100 = true := by
  decide +kernel
def t69099 : CertTree := (.conflictDup 3 5 5 8)
theorem t69099_ok : checkTreeNode 12 85 10 [1,0,0,8,9,7,6,4,0,3,2] [] [] t69099 = true := by
  decide +kernel
def t69098 : CertTree := (.conflictDup 2 4 5 8)
theorem t69098_ok : checkTreeNode 12 85 10 [1,0,9,8,0,7,6,4,0,3,2] [] [] t69098 = true := by
  decide +kernel
def t69097 : CertTree := (.conflictDup 0 2 6 8)
theorem t69097_ok : checkTreeNode 12 85 10 [1,9,0,8,0,7,6,4,0,3,2] [] [] t69097 = true := by
  decide +kernel
def t69096 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t69096_ok : checkTreeNode 12 85 10 [1,0,0,8,0,7,6,4,0,3,2] [9] [] t69096 = true := by
  decide +kernel
def t69095 : CertTree := (.conflictDup 5 7 7 9)
theorem t69095_ok : checkTreeNode 12 85 10 [1,0,8,0,0,7,6,4,9,3,2] [] [] t69095 = true := by
  decide +kernel
def t69094 : CertTree := (.advance 6 8 t107205)
theorem t69094_ok : checkTreeNode 12 85 10 [1,0,8,0,9,7,6,4,0,3,2] [] [] t69094 = true := by
  dsimp only [t69094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107205_ok]
  decide +kernel
def t69093 : CertTree := (.conflictDup 2 4 5 8)
theorem t69093_ok : checkTreeNode 12 85 10 [1,0,8,9,0,7,6,4,0,3,2] [] [] t69093 = true := by
  decide +kernel
def t69092 : CertTree := (.conflictDup 0 2 6 8)
theorem t69092_ok : checkTreeNode 12 85 10 [1,9,8,0,0,7,6,4,0,3,2] [] [] t69092 = true := by
  decide +kernel
def t69091 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t69091_ok : checkTreeNode 12 85 10 [1,0,8,0,0,7,6,4,0,3,2] [9] [] t69091 = true := by
  decide +kernel
def t69090 : CertTree := (.conflictDup 5 7 8 11)
theorem t69090_ok : checkTreeNode 12 85 10 [1,0,0,0,7,8,6,4,9,3,2] [] [] t69090 = true := by
  decide +kernel
def t69089 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t69089_ok : checkTreeNode 12 85 10 [1,0,0,9,7,8,6,4,0,3,2] [] [] t69089 = true := by
  decide +kernel
def t69088 : CertTree := (.advance 6 8 t107204)
theorem t69088_ok : checkTreeNode 12 85 10 [1,0,9,0,7,8,6,4,0,3,2] [] [] t69088 = true := by
  dsimp only [t69088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107204_ok]
  decide +kernel
def t69087 : CertTree := (.conflictDup 0 2 6 8)
theorem t69087_ok : checkTreeNode 12 85 10 [1,9,0,0,7,8,6,4,0,3,2] [] [] t69087 = true := by
  decide +kernel
def t69086 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t69086_ok : checkTreeNode 12 85 10 [1,0,0,0,7,8,6,4,0,3,2] [9] [] t69086 = true := by
  decide +kernel
def t69085 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t69085_ok : checkTreeNode 12 85 10 [1,0,0,8,7,0,6,4,9,3,2] [] [] t69085 = true := by
  decide +kernel
def t69084 : CertTree := (.conflictDup 3 5 5 7)
theorem t69084_ok : checkTreeNode 12 85 10 [1,0,0,8,7,9,6,4,0,3,2] [] [] t69084 = true := by
  decide +kernel
def t69083 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418818c3162882),(370,p 0x2e5a502d2722418a18c4162882),(556,p 0xa1082)] [])
theorem t69083_ok : checkTreeNode 12 85 10 [1,0,9,8,7,0,6,4,0,3,2] [] [] t69083 = true := by
  decide +kernel
def t69082 : CertTree := (.conflictDup 0 2 6 8)
theorem t69082_ok : checkTreeNode 12 85 10 [1,9,0,8,7,0,6,4,0,3,2] [] [] t69082 = true := by
  decide +kernel
def t69081 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t69081_ok : checkTreeNode 12 85 10 [1,0,0,8,7,0,6,4,0,3,2] [9] [] t69081 = true := by
  decide +kernel
def t69080 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69080_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,6,4,9,3,2] [] [] t69080 = true := by
  decide +kernel
def t69079 : CertTree := (.advance 6 8 t107203)
theorem t69079_ok : checkTreeNode 12 85 10 [1,0,8,0,7,9,6,4,0,3,2] [] [] t69079 = true := by
  dsimp only [t69079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107203_ok]
  decide +kernel
def t69078 : CertTree := (.advance 6 8 t107202)
theorem t69078_ok : checkTreeNode 12 85 10 [1,0,8,9,7,0,6,4,0,3,2] [] [] t69078 = true := by
  dsimp only [t69078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107202_ok]
  decide +kernel
def t69077 : CertTree := (.conflictDup 0 2 6 8)
theorem t69077_ok : checkTreeNode 12 85 10 [1,9,8,0,7,0,6,4,0,3,2] [] [] t69077 = true := by
  decide +kernel
def t69076 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69076_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,6,4,0,3,2] [9] [] t69076 = true := by
  decide +kernel
def t69075 : CertTree := (.advance 6 8 t107201)
theorem t69075_ok : checkTreeNode 12 85 10 [1,8,0,0,7,0,6,4,0,3,2] [] [] t69075 = true := by
  dsimp only [t69075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107201_ok]
  decide +kernel
def t69074 : CertTree := (.conflictDup 5 7 8 11)
theorem t69074_ok : checkTreeNode 12 85 10 [1,0,0,7,0,8,6,4,9,3,2] [] [] t69074 = true := by
  decide +kernel
def t69073 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t69073_ok : checkTreeNode 12 85 10 [1,0,0,7,9,8,6,4,0,3,2] [] [] t69073 = true := by
  decide +kernel
def t69072 : CertTree := (.advance 6 8 t107200)
theorem t69072_ok : checkTreeNode 12 85 10 [1,0,9,7,0,8,6,4,0,3,2] [] [] t69072 = true := by
  dsimp only [t69072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107200_ok]
  decide +kernel
def t69071 : CertTree := (.conflictDup 0 2 6 8)
theorem t69071_ok : checkTreeNode 12 85 10 [1,9,0,7,0,8,6,4,0,3,2] [] [] t69071 = true := by
  decide +kernel
def t69070 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t69070_ok : checkTreeNode 12 85 10 [1,0,0,7,0,8,6,4,0,3,2] [9] [] t69070 = true := by
  decide +kernel
def t69069 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t69069_ok : checkTreeNode 12 85 10 [1,0,0,7,8,0,6,4,9,3,2] [] [] t69069 = true := by
  decide +kernel
def t69068 : CertTree := (.conflictDup 3 5 5 7)
theorem t69068_ok : checkTreeNode 12 85 10 [1,0,0,7,8,9,6,4,0,3,2] [] [] t69068 = true := by
  decide +kernel
def t69067 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418818c3162882),(370,p 0x2e5a502d2722418a18c4162882),(556,p 0xa1082)] [])
theorem t69067_ok : checkTreeNode 12 85 10 [1,0,9,7,8,0,6,4,0,3,2] [] [] t69067 = true := by
  decide +kernel
def t69066 : CertTree := (.conflictDup 0 2 6 8)
theorem t69066_ok : checkTreeNode 12 85 10 [1,9,0,7,8,0,6,4,0,3,2] [] [] t69066 = true := by
  decide +kernel
def t69065 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t69065_ok : checkTreeNode 12 85 10 [1,0,0,7,8,0,6,4,0,3,2] [9] [] t69065 = true := by
  decide +kernel
def t69064 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t69064_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,6,4,9,3,2] [] [] t69064 = true := by
  decide +kernel
def t69063 : CertTree := (.conflictDup 2 4 5 7)
theorem t69063_ok : checkTreeNode 12 85 10 [1,0,8,7,0,9,6,4,0,3,2] [] [] t69063 = true := by
  decide +kernel
def t69062 : CertTree := (.advance 6 8 t107199)
theorem t69062_ok : checkTreeNode 12 85 10 [1,0,8,7,9,0,6,4,0,3,2] [] [] t69062 = true := by
  dsimp only [t69062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107199_ok]
  decide +kernel
def t69061 : CertTree := (.conflictDup 0 2 6 8)
theorem t69061_ok : checkTreeNode 12 85 10 [1,9,8,7,0,0,6,4,0,3,2] [] [] t69061 = true := by
  decide +kernel
def t69060 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t69060_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,6,4,0,3,2] [9] [] t69060 = true := by
  decide +kernel
def t69059 : CertTree := (.advance 6 8 t107198)
theorem t69059_ok : checkTreeNode 12 85 10 [1,8,0,7,0,0,6,4,0,3,2] [] [] t69059 = true := by
  dsimp only [t69059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107198_ok]
  decide +kernel
def t69058 : CertTree := (.conflictDup 5 7 8 11)
theorem t69058_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,6,4,9,3,2] [] [] t69058 = true := by
  decide +kernel
def t69057 : CertTree := (.advance 6 8 t107197)
theorem t69057_ok : checkTreeNode 12 85 10 [1,0,7,0,9,8,6,4,0,3,2] [] [] t69057 = true := by
  dsimp only [t69057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107197_ok]
  decide +kernel
def t69056 : CertTree := (.advance 6 8 t107196)
theorem t69056_ok : checkTreeNode 12 85 10 [1,0,7,9,0,8,6,4,0,3,2] [] [] t69056 = true := by
  dsimp only [t69056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107196_ok]
  decide +kernel
def t69055 : CertTree := (.conflictDup 0 2 6 8)
theorem t69055_ok : checkTreeNode 12 85 10 [1,9,7,0,0,8,6,4,0,3,2] [] [] t69055 = true := by
  decide +kernel
def t69054 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t69054_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,6,4,0,3,2] [9] [] t69054 = true := by
  decide +kernel
def t69053 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69053_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,6,4,9,3,2] [] [] t69053 = true := by
  decide +kernel
def t69052 : CertTree := (.advance 6 8 t107195)
theorem t69052_ok : checkTreeNode 12 85 10 [1,0,7,0,8,9,6,4,0,3,2] [] [] t69052 = true := by
  dsimp only [t69052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107195_ok]
  decide +kernel
def t69051 : CertTree := (.advance 6 8 t107194)
theorem t69051_ok : checkTreeNode 12 85 10 [1,0,7,9,8,0,6,4,0,3,2] [] [] t69051 = true := by
  dsimp only [t69051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107194_ok]
  decide +kernel
def t69050 : CertTree := (.conflictDup 0 2 6 8)
theorem t69050_ok : checkTreeNode 12 85 10 [1,9,7,0,8,0,6,4,0,3,2] [] [] t69050 = true := by
  decide +kernel
def t69049 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69049_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,6,4,0,3,2] [9] [] t69049 = true := by
  decide +kernel
def t69048 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t69048_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,6,4,9,3,2] [] [] t69048 = true := by
  decide +kernel
def t69047 : CertTree := (.conflictDup 2 4 5 7)
theorem t69047_ok : checkTreeNode 12 85 10 [1,0,7,8,0,9,6,4,0,3,2] [] [] t69047 = true := by
  decide +kernel
def t69046 : CertTree := (.advance 6 8 t107193)
theorem t69046_ok : checkTreeNode 12 85 10 [1,0,7,8,9,0,6,4,0,3,2] [] [] t69046 = true := by
  dsimp only [t69046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107193_ok]
  decide +kernel
def t69045 : CertTree := (.conflictDup 0 2 6 8)
theorem t69045_ok : checkTreeNode 12 85 10 [1,9,7,8,0,0,6,4,0,3,2] [] [] t69045 = true := by
  decide +kernel
def t69044 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t69044_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,6,4,0,3,2] [9] [] t69044 = true := by
  decide +kernel
def t69043 : CertTree := (.advance 6 8 t107192)
theorem t69043_ok : checkTreeNode 12 85 10 [1,8,7,0,0,0,6,4,0,3,2] [] [] t69043 = true := by
  dsimp only [t69043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107192_ok]
  decide +kernel
def t36981 : CertTree := (.conflictDup 5 7 8 11)
theorem t36981_ok : checkTreeNode 12 85 9 [1,0,0,0,0,7,6,4,8,3,2] [] [] t36981 = true := by
  decide +kernel
def t36980 : CertTree := (.branch false t69101 [(1,t69102),(2,t69103),(3,t69104),(8,t69105)])
theorem t36980_ok : checkTreeNode 12 85 9 [1,0,0,0,8,7,6,4,0,3,2] [] [] t36980 = true := by
  dsimp only [t36980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69101_ok,t69102_ok,t69103_ok,t69104_ok,t69105_ok]
  decide +kernel
def t36979 : CertTree := (.branch false t69096 [(1,t69097),(2,t69098),(4,t69099),(8,t69100)])
theorem t36979_ok : checkTreeNode 12 85 9 [1,0,0,8,0,7,6,4,0,3,2] [] [] t36979 = true := by
  dsimp only [t36979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69096_ok,t69097_ok,t69098_ok,t69099_ok,t69100_ok]
  decide +kernel
def t36978 : CertTree := (.branch false t69091 [(1,t69092),(3,t69093),(4,t69094),(8,t69095)])
theorem t36978_ok : checkTreeNode 12 85 9 [1,0,8,0,0,7,6,4,0,3,2] [] [] t36978 = true := by
  dsimp only [t36978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69091_ok,t69092_ok,t69093_ok,t69094_ok,t69095_ok]
  decide +kernel
def t36977 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c44f2c418820c2),(3334,p 0x59218c6),(833,p 0x18c6)] [])
theorem t36977_ok : checkTreeNode 12 85 9 [1,8,0,0,0,7,6,4,0,3,2] [] [] t36977 = true := by
  decide +kernel
def t36976 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t36976_ok : checkTreeNode 12 85 9 [1,0,0,0,0,7,6,4,0,3,2] [8] [] t36976 = true := by
  decide +kernel
def t36975 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36975_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,6,4,8,3,2] [] [] t36975 = true := by
  decide +kernel
def t36974 : CertTree := (.branch false t69086 [(1,t69087),(2,t69088),(3,t69089),(8,t69090)])
theorem t36974_ok : checkTreeNode 12 85 9 [1,0,0,0,7,8,6,4,0,3,2] [] [] t36974 = true := by
  dsimp only [t36974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69086_ok,t69087_ok,t69088_ok,t69089_ok,t69090_ok]
  decide +kernel
def t36973 : CertTree := (.branch false t69081 [(1,t69082),(2,t69083),(5,t69084),(8,t69085)])
theorem t36973_ok : checkTreeNode 12 85 9 [1,0,0,8,7,0,6,4,0,3,2] [] [] t36973 = true := by
  dsimp only [t36973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69081_ok,t69082_ok,t69083_ok,t69084_ok,t69085_ok]
  decide +kernel
def t36972 : CertTree := (.branch false t69076 [(1,t69077),(3,t69078),(5,t69079),(8,t69080)])
theorem t36972_ok : checkTreeNode 12 85 9 [1,0,8,0,7,0,6,4,0,3,2] [] [] t36972 = true := by
  dsimp only [t36972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69076_ok,t69077_ok,t69078_ok,t69079_ok,t69080_ok]
  decide +kernel
def t36971 : CertTree := (.advance 0 2 t69075)
theorem t36971_ok : checkTreeNode 12 85 9 [1,8,0,0,7,0,6,4,0,3,2] [] [] t36971 = true := by
  dsimp only [t36971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69075_ok]
  decide +kernel
def t36970 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36970_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,6,4,0,3,2] [8] [] t36970 = true := by
  decide +kernel
def t36969 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36969_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,6,4,8,3,2] [] [] t36969 = true := by
  decide +kernel
def t36968 : CertTree := (.branch false t69070 [(1,t69071),(2,t69072),(4,t69073),(8,t69074)])
theorem t36968_ok : checkTreeNode 12 85 9 [1,0,0,7,0,8,6,4,0,3,2] [] [] t36968 = true := by
  dsimp only [t36968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69070_ok,t69071_ok,t69072_ok,t69073_ok,t69074_ok]
  decide +kernel
def t36967 : CertTree := (.branch false t69065 [(1,t69066),(2,t69067),(5,t69068),(8,t69069)])
theorem t36967_ok : checkTreeNode 12 85 9 [1,0,0,7,8,0,6,4,0,3,2] [] [] t36967 = true := by
  dsimp only [t36967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69065_ok,t69066_ok,t69067_ok,t69068_ok,t69069_ok]
  decide +kernel
def t36966 : CertTree := (.branch false t69060 [(1,t69061),(4,t69062),(5,t69063),(8,t69064)])
theorem t36966_ok : checkTreeNode 12 85 9 [1,0,8,7,0,0,6,4,0,3,2] [] [] t36966 = true := by
  dsimp only [t36966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69060_ok,t69061_ok,t69062_ok,t69063_ok,t69064_ok]
  decide +kernel
def t36965 : CertTree := (.advance 0 2 t69059)
theorem t36965_ok : checkTreeNode 12 85 9 [1,8,0,7,0,0,6,4,0,3,2] [] [] t36965 = true := by
  dsimp only [t36965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69059_ok]
  decide +kernel
def t36964 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36964_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,6,4,0,3,2] [8] [] t36964 = true := by
  decide +kernel
def t36963 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36963_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,6,4,8,3,2] [] [] t36963 = true := by
  decide +kernel
def t36962 : CertTree := (.branch false t69054 [(1,t69055),(3,t69056),(4,t69057),(8,t69058)])
theorem t36962_ok : checkTreeNode 12 85 9 [1,0,7,0,0,8,6,4,0,3,2] [] [] t36962 = true := by
  dsimp only [t36962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69054_ok,t69055_ok,t69056_ok,t69057_ok,t69058_ok]
  decide +kernel
def t36961 : CertTree := (.branch false t69049 [(1,t69050),(3,t69051),(5,t69052),(8,t69053)])
theorem t36961_ok : checkTreeNode 12 85 9 [1,0,7,0,8,0,6,4,0,3,2] [] [] t36961 = true := by
  dsimp only [t36961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69049_ok,t69050_ok,t69051_ok,t69052_ok,t69053_ok]
  decide +kernel
def t36960 : CertTree := (.branch false t69044 [(1,t69045),(4,t69046),(5,t69047),(8,t69048)])
theorem t36960_ok : checkTreeNode 12 85 9 [1,0,7,8,0,0,6,4,0,3,2] [] [] t36960 = true := by
  dsimp only [t36960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69044_ok,t69045_ok,t69046_ok,t69047_ok,t69048_ok]
  decide +kernel
def t36959 : CertTree := (.advance 0 2 t69043)
theorem t36959_ok : checkTreeNode 12 85 9 [1,8,7,0,0,0,6,4,0,3,2] [] [] t36959 = true := by
  dsimp only [t36959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69043_ok]
  decide +kernel
def t36958 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36958_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,6,4,0,3,2] [8] [] t36958 = true := by
  decide +kernel
def t19002 : CertTree := (.dual 48 [(2,p 0x175d74d11ca40c51852882942),(1,p 0x5d74d13c62902946),(2,p 0x2eba289e3148),(3,p 0x2e8a279a2948),(1,p 0x2279a294a)] [])
theorem t19002_ok : checkTreeNode 12 85 8 [2,1,7,6,0,0,0,0,0,4,5] [] [] t19002 = true := by
  decide +kernel
def t19001 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t19001_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,0,0,4,5] [7] [] t19001 = true := by
  decide +kernel
def t18615 : CertTree := (.conflictDup 6 8 8 10)
theorem t18615_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,6,4,7,3,2] [] [] t18615 = true := by
  decide +kernel
def t18614 : CertTree := (.branch false t36976 [(1,t36977),(2,t36978),(3,t36979),(4,t36980),(8,t36981)])
theorem t18614_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,6,4,0,3,2] [] [] t18614 = true := by
  dsimp only [t18614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36976_ok,t36977_ok,t36978_ok,t36979_ok,t36980_ok,t36981_ok]
  decide +kernel
def t18613 : CertTree := (.branch false t36970 [(1,t36971),(2,t36972),(3,t36973),(5,t36974),(8,t36975)])
theorem t18613_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,6,4,0,3,2] [] [] t18613 = true := by
  dsimp only [t18613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36970_ok,t36971_ok,t36972_ok,t36973_ok,t36974_ok,t36975_ok]
  decide +kernel
def t18612 : CertTree := (.branch false t36964 [(1,t36965),(2,t36966),(4,t36967),(5,t36968),(8,t36969)])
theorem t18612_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,6,4,0,3,2] [] [] t18612 = true := by
  dsimp only [t18612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36964_ok,t36965_ok,t36966_ok,t36967_ok,t36968_ok,t36969_ok]
  decide +kernel
def t18611 : CertTree := (.branch false t36958 [(1,t36959),(3,t36960),(4,t36961),(5,t36962),(8,t36963)])
theorem t18611_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,6,4,0,3,2] [] [] t18611 = true := by
  dsimp only [t18611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36958_ok,t36959_ok,t36960_ok,t36961_ok,t36962_ok,t36963_ok]
  decide +kernel
end Pure12L85
