import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209087 : CertTree := (.conflictDup 5 7 8 11)
theorem t209087_ok : checkTreeNode 12 85 16 [1,9,3,0,4,7,15,5,14,6,2] [] [] t209087 = true := by
  decide +kernel
def t209086 : CertTree := (.conflictDup 2 5 8 11)
theorem t209086_ok : checkTreeNode 12 85 16 [1,9,3,15,4,7,0,5,14,6,2] [] [] t209086 = true := by
  decide +kernel
def t209085 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209085_ok : checkTreeNode 12 85 16 [1,9,3,0,4,7,0,5,14,6,2] [15] [] t209085 = true := by
  decide +kernel
def t209084 : CertTree := (.conflictDup 5 7 8 10)
theorem t209084_ok : checkTreeNode 12 85 16 [1,9,3,0,4,7,14,5,15,6,2] [] [] t209084 = true := by
  decide +kernel
def t209083 : CertTree := (.conflictDup 3 5 6 8)
theorem t209083_ok : checkTreeNode 12 85 16 [1,9,3,15,4,7,14,5,0,6,2] [] [] t209083 = true := by
  decide +kernel
def t209082 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209082_ok : checkTreeNode 12 85 16 [1,9,3,0,4,7,14,5,0,6,2] [15] [] t209082 = true := by
  decide +kernel
def t204696 : CertTree := (.conflictDup 4 6 9 11)
theorem t204696_ok : checkTreeNode 12 85 15 [1,6,3,0,4,12,11,8,5,14,2] [] [] t204696 = true := by
  decide +kernel
def t204695 : CertTree := (.conflictDup 0 4 6 9)
theorem t204695_ok : checkTreeNode 12 85 15 [1,6,3,14,4,12,11,8,5,0,2] [] [] t204695 = true := by
  decide +kernel
def t204694 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204694_ok : checkTreeNode 12 85 15 [1,6,3,0,4,12,11,8,5,0,2] [14] [] t204694 = true := by
  decide +kernel
def t204693 : CertTree := (.conflictDup 4 6 8 11)
theorem t204693_ok : checkTreeNode 12 85 15 [1,6,3,0,4,14,8,12,5,11,2] [] [] t204693 = true := by
  decide +kernel
def t204692 : CertTree := (.conflictDup 3 5 8 11)
theorem t204692_ok : checkTreeNode 12 85 15 [1,6,3,14,4,0,8,12,5,11,2] [] [] t204692 = true := by
  decide +kernel
def t204691 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204691_ok : checkTreeNode 12 85 15 [1,6,3,0,4,0,8,12,5,11,2] [14] [] t204691 = true := by
  decide +kernel
def t204690 : CertTree := (.conflictDup 5 7 7 9)
theorem t204690_ok : checkTreeNode 12 85 15 [1,6,3,0,4,8,11,14,5,13,2] [] [] t204690 = true := by
  decide +kernel
def t204689 : CertTree := (.conflictDup 3 5 8 10)
theorem t204689_ok : checkTreeNode 12 85 15 [1,6,3,14,4,8,11,0,5,13,2] [] [] t204689 = true := by
  decide +kernel
def t204688 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t204688_ok : checkTreeNode 12 85 15 [1,6,3,0,4,8,11,0,5,13,2] [14] [] t204688 = true := by
  decide +kernel
def t204687 : CertTree := (.branch false t209085 [(3,t209086),(6,t209087)])
theorem t204687_ok : checkTreeNode 12 85 15 [1,9,3,0,4,7,0,5,14,6,2] [] [] t204687 = true := by
  dsimp only [t204687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209085_ok,t209086_ok,t209087_ok]
  decide +kernel
def t204686 : CertTree := (.branch false t209082 [(3,t209083),(8,t209084)])
theorem t204686_ok : checkTreeNode 12 85 15 [1,9,3,0,4,7,14,5,0,6,2] [] [] t204686 = true := by
  dsimp only [t204686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209082_ok,t209083_ok,t209084_ok]
  decide +kernel
def t204685 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t204685_ok : checkTreeNode 12 85 15 [1,9,3,14,4,7,0,5,0,6,2] [] [] t204685 = true := by
  decide +kernel
def t204684 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t204684_ok : checkTreeNode 12 85 15 [1,9,3,0,4,7,0,5,0,6,2] [14] [] t204684 = true := by
  decide +kernel
def t193605 : CertTree := (.branch false t204694 [(3,t204695),(9,t204696)])
theorem t193605_ok : checkTreeNode 12 85 14 [1,6,3,0,4,12,11,8,5,0,2] [] [] t193605 = true := by
  dsimp only [t193605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204694_ok,t204695_ok,t204696_ok]
  decide +kernel
def t193604 : CertTree := (.branch false t204691 [(3,t204692),(5,t204693)])
theorem t193604_ok : checkTreeNode 12 85 14 [1,6,3,0,4,0,8,12,5,11,2] [] [] t193604 = true := by
  dsimp only [t193604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204691_ok,t204692_ok,t204693_ok]
  decide +kernel
def t193603 : CertTree := (.conflictDup 4 6 9 11)
theorem t193603_ok : checkTreeNode 12 85 14 [1,6,3,0,4,11,8,12,5,13,2] [] [] t193603 = true := by
  decide +kernel
def t193602 : CertTree := (.conflictDup 3 5 7 9)
theorem t193602_ok : checkTreeNode 12 85 14 [1,6,3,13,4,11,8,12,5,0,2] [] [] t193602 = true := by
  decide +kernel
def t193601 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193601_ok : checkTreeNode 12 85 14 [1,6,3,0,4,11,8,12,5,0,2] [13] [] t193601 = true := by
  decide +kernel
def t193600 : CertTree := (.branch false t204688 [(3,t204689),(7,t204690)])
theorem t193600_ok : checkTreeNode 12 85 14 [1,6,3,0,4,8,11,0,5,13,2] [] [] t193600 = true := by
  dsimp only [t193600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204688_ok,t204689_ok,t204690_ok]
  decide +kernel
def t193599 : CertTree := (.dual 13 [(1,p 0xb96a48b52078c41862083102)] [])
theorem t193599_ok : checkTreeNode 12 85 14 [1,6,3,0,4,8,11,13,5,0,2] [] [] t193599 = true := by
  decide +kernel
def t193598 : CertTree := (.conflictDup 0 4 4 7)
theorem t193598_ok : checkTreeNode 12 85 14 [1,6,3,13,4,8,11,0,5,0,2] [] [] t193598 = true := by
  decide +kernel
def t193597 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t193597_ok : checkTreeNode 12 85 14 [1,6,3,0,4,8,11,0,5,0,2] [13] [] t193597 = true := by
  decide +kernel
def t193596 : CertTree := (.branch false t204684 [(3,t204685),(6,t204686),(8,t204687)])
theorem t193596_ok : checkTreeNode 12 85 14 [1,9,3,0,4,7,0,5,0,6,2] [] [] t193596 = true := by
  dsimp only [t193596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204684_ok,t204685_ok,t204686_ok,t204687_ok]
  decide +kernel
def t171450 : CertTree := (.conflictDup 4 7 8 11)
theorem t171450_ok : checkTreeNode 12 85 13 [1,7,3,0,4,9,6,0,5,12,2] [] [] t171450 = true := by
  decide +kernel
def t171449 : CertTree := (.dual 5000 [(357,p 0x172d4916a40b51c78c41852082902),(536,p 0x5cb5242908)] [])
theorem t171449_ok : checkTreeNode 12 85 13 [1,7,3,0,4,9,6,12,5,0,2] [] [] t171449 = true := by
  decide +kernel
def t171448 : CertTree := (.conflictDup 2 4 5 7)
theorem t171448_ok : checkTreeNode 12 85 13 [1,7,3,12,4,9,6,0,5,0,2] [] [] t171448 = true := by
  decide +kernel
def t171447 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171447_ok : checkTreeNode 12 85 13 [1,7,3,0,4,9,6,0,5,0,2] [12] [] t171447 = true := by
  decide +kernel
def t171446 : CertTree := (.conflictDup 6 8 8 11)
theorem t171446_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,11,8,5,12,2] [] [] t171446 = true := by
  decide +kernel
def t171445 : CertTree := (.advance 7 9 t193605)
theorem t171445_ok : checkTreeNode 12 85 13 [1,6,3,0,4,12,11,8,5,0,2] [] [] t171445 = true := by
  dsimp only [t171445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193605_ok]
  decide +kernel
def t171444 : CertTree := (.conflictDup 2 5 6 8)
theorem t171444_ok : checkTreeNode 12 85 13 [1,6,3,12,4,0,11,8,5,0,2] [] [] t171444 = true := by
  decide +kernel
def t171443 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t171443_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,11,8,5,0,2] [12] [] t171443 = true := by
  decide +kernel
def t171442 : CertTree := (.advance 9 11 t193604)
theorem t171442_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,8,12,5,11,2] [] [] t171442 = true := by
  dsimp only [t171442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193604_ok]
  decide +kernel
def t171441 : CertTree := (.conflictDup 4 6 8 10)
theorem t171441_ok : checkTreeNode 12 85 13 [1,6,3,0,4,12,8,0,5,11,2] [] [] t171441 = true := by
  decide +kernel
def t171440 : CertTree := (.conflictDup 3 5 8 10)
theorem t171440_ok : checkTreeNode 12 85 13 [1,6,3,12,4,0,8,0,5,11,2] [] [] t171440 = true := by
  decide +kernel
def t171439 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t171439_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,8,0,5,11,2] [12] [] t171439 = true := by
  decide +kernel
def t171438 : CertTree := (.conflictDup 6 8 8 11)
theorem t171438_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,8,11,5,12,2] [] [] t171438 = true := by
  decide +kernel
def t171437 : CertTree := (.conflictDup 4 6 7 9)
theorem t171437_ok : checkTreeNode 12 85 13 [1,6,3,0,4,12,8,11,5,0,2] [] [] t171437 = true := by
  decide +kernel
def t171436 : CertTree := (.conflictDup 3 5 7 9)
theorem t171436_ok : checkTreeNode 12 85 13 [1,6,3,12,4,0,8,11,5,0,2] [] [] t171436 = true := by
  decide +kernel
def t171435 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t171435_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,8,11,5,0,2] [12] [] t171435 = true := by
  decide +kernel
def t171434 : CertTree := (.conflictDup 5 7 8 11)
theorem t171434_ok : checkTreeNode 12 85 13 [1,6,3,0,4,11,8,0,5,12,2] [] [] t171434 = true := by
  decide +kernel
def t171433 : CertTree := (.branch false t193601 [(3,t193602),(9,t193603)])
theorem t171433_ok : checkTreeNode 12 85 13 [1,6,3,0,4,11,8,12,5,0,2] [] [] t171433 = true := by
  dsimp only [t171433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193601_ok,t193602_ok,t193603_ok]
  decide +kernel
def t171432 : CertTree := (.conflictDup 2 5 5 7)
theorem t171432_ok : checkTreeNode 12 85 13 [1,6,3,12,4,11,8,0,5,0,2] [] [] t171432 = true := by
  decide +kernel
def t171431 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171431_ok : checkTreeNode 12 85 13 [1,6,3,0,4,11,8,0,5,0,2] [12] [] t171431 = true := by
  decide +kernel
def t171430 : CertTree := (.branch false t193597 [(3,t193598),(7,t193599),(9,t193600)])
theorem t171430_ok : checkTreeNode 12 85 13 [1,6,3,0,4,8,11,0,5,0,2] [] [] t171430 = true := by
  dsimp only [t171430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193597_ok,t193598_ok,t193599_ok,t193600_ok]
  decide +kernel
def t171429 : CertTree := (.advance 0 3 t193596)
theorem t171429_ok : checkTreeNode 12 85 13 [1,9,3,0,4,7,0,5,0,6,2] [] [] t171429 = true := by
  dsimp only [t171429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193596_ok]
  decide +kernel
def t136584 : CertTree := (.branch false t171447 [(3,t171448),(7,t171449),(9,t171450)])
theorem t136584_ok : checkTreeNode 12 85 12 [1,7,3,0,4,9,6,0,5,0,2] [] [] t136584 = true := by
  dsimp only [t136584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171447_ok,t171448_ok,t171449_ok,t171450_ok]
  decide +kernel
def t136583 : CertTree := (.conflictDup 7 9 9 11)
theorem t136583_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,0,8,5,11,2] [] [] t136583 = true := by
  decide +kernel
def t136582 : CertTree := (.branch false t171443 [(3,t171444),(5,t171445),(9,t171446)])
theorem t136582_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,11,8,5,0,2] [] [] t136582 = true := by
  dsimp only [t136582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171443_ok,t171444_ok,t171445_ok,t171446_ok]
  decide +kernel
def t136581 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468c41852082902),(2,p 0xb52839ce)] [])
theorem t136581_ok : checkTreeNode 12 85 12 [1,6,3,0,4,11,0,8,5,0,2] [] [] t136581 = true := by
  decide +kernel
def t136580 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t136580_ok : checkTreeNode 12 85 12 [1,6,3,11,4,0,0,8,5,0,2] [] [] t136580 = true := by
  decide +kernel
def t136579 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t136579_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,0,8,5,0,2] [11] [] t136579 = true := by
  decide +kernel
def t136578 : CertTree := (.branch false t171439 [(3,t171440),(5,t171441),(7,t171442)])
theorem t136578_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,8,0,5,11,2] [] [] t136578 = true := by
  dsimp only [t136578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171439_ok,t171440_ok,t171441_ok,t171442_ok]
  decide +kernel
def t136577 : CertTree := (.branch false t171435 [(3,t171436),(5,t171437),(9,t171438)])
theorem t136577_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,8,11,5,0,2] [] [] t136577 = true := by
  dsimp only [t136577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171435_ok,t171436_ok,t171437_ok,t171438_ok]
  decide +kernel
def t136576 : CertTree := (.branch false t171431 [(3,t171432),(7,t171433),(9,t171434)])
theorem t136576_ok : checkTreeNode 12 85 12 [1,6,3,0,4,11,8,0,5,0,2] [] [] t136576 = true := by
  dsimp only [t136576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171431_ok,t171432_ok,t171433_ok,t171434_ok]
  decide +kernel
def t136575 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t136575_ok : checkTreeNode 12 85 12 [1,6,3,11,4,0,8,0,5,0,2] [] [] t136575 = true := by
  decide +kernel
def t136574 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t136574_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,8,0,5,0,2] [11] [] t136574 = true := by
  decide +kernel
def t136573 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t136573_ok : checkTreeNode 12 85 12 [1,6,3,0,4,8,0,0,5,11,2] [] [] t136573 = true := by
  decide +kernel
def t136572 : CertTree := (.dual 9999 [(714,p 0xb96a48b520992730839468c41862083102),(1429,p 0x16a50739c2108),(2857,p 0xa52839ce)] [])
theorem t136572_ok : checkTreeNode 12 85 12 [1,6,3,0,4,8,0,11,5,0,2] [] [] t136572 = true := by
  decide +kernel
def t136571 : CertTree := (.advance 4 6 t171430)
theorem t136571_ok : checkTreeNode 12 85 12 [1,6,3,0,4,8,11,0,5,0,2] [] [] t136571 = true := by
  dsimp only [t136571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171430_ok]
  decide +kernel
def t136570 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t136570_ok : checkTreeNode 12 85 12 [1,6,3,11,4,8,0,0,5,0,2] [] [] t136570 = true := by
  decide +kernel
def t136569 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t136569_ok : checkTreeNode 12 85 12 [1,6,3,0,4,8,0,0,5,0,2] [11] [] t136569 = true := by
  decide +kernel
def t136568 : CertTree := (.advance 1 3 t171429)
theorem t136568_ok : checkTreeNode 12 85 12 [1,9,3,0,4,7,0,5,0,6,2] [] [] t136568 = true := by
  dsimp only [t136568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171429_ok]
  decide +kernel
def t97996 : CertTree := (.advance 0 3 t136584)
theorem t97996_ok : checkTreeNode 12 85 11 [1,7,3,0,4,9,6,0,5,0,2] [] [] t97996 = true := by
  dsimp only [t97996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136584_ok]
  decide +kernel
def t97995 : CertTree := (.branch false t136579 [(3,t136580),(5,t136581),(6,t136582),(9,t136583)])
theorem t97995_ok : checkTreeNode 12 85 11 [1,6,3,0,4,0,0,8,5,0,2] [] [] t97995 = true := by
  dsimp only [t97995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136579_ok,t136580_ok,t136581_ok,t136582_ok,t136583_ok]
  decide +kernel
def t97994 : CertTree := (.branch false t136574 [(3,t136575),(5,t136576),(7,t136577),(9,t136578)])
theorem t97994_ok : checkTreeNode 12 85 11 [1,6,3,0,4,0,8,0,5,0,2] [] [] t97994 = true := by
  dsimp only [t97994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136574_ok,t136575_ok,t136576_ok,t136577_ok,t136578_ok]
  decide +kernel
def t97993 : CertTree := (.branch false t136569 [(3,t136570),(6,t136571),(7,t136572),(9,t136573)])
theorem t97993_ok : checkTreeNode 12 85 11 [1,6,3,0,4,8,0,0,5,0,2] [] [] t97993 = true := by
  dsimp only [t97993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136569_ok,t136570_ok,t136571_ok,t136572_ok,t136573_ok]
  decide +kernel
def t97992 : CertTree := (.conflictDup 5 7 8 10)
theorem t97992_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,7,5,10,6,2] [] [] t97992 = true := by
  decide +kernel
def t97991 : CertTree := (.conflictDup 2 4 4 6)
theorem t97991_ok : checkTreeNode 12 85 11 [1,0,3,10,4,9,7,5,0,6,2] [] [] t97991 = true := by
  decide +kernel
def t97990 : CertTree := (.conflictDup 1 3 4 6)
theorem t97990_ok : checkTreeNode 12 85 11 [1,10,3,0,4,9,7,5,0,6,2] [] [] t97990 = true := by
  decide +kernel
def t97989 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t97989_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,7,5,0,6,2] [10] [] t97989 = true := by
  decide +kernel
def t97988 : CertTree := (.conflictDup 5 7 8 10)
theorem t97988_ok : checkTreeNode 12 85 11 [1,0,3,0,4,7,9,5,10,6,2] [] [] t97988 = true := by
  decide +kernel
def t97987 : CertTree := (.conflictDup 3 5 6 8)
theorem t97987_ok : checkTreeNode 12 85 11 [1,0,3,10,4,7,9,5,0,6,2] [] [] t97987 = true := by
  decide +kernel
def t97986 : CertTree := (.conflictDup 0 3 6 8)
theorem t97986_ok : checkTreeNode 12 85 11 [1,10,3,0,4,7,9,5,0,6,2] [] [] t97986 = true := by
  decide +kernel
def t97985 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t97985_ok : checkTreeNode 12 85 11 [1,0,3,0,4,7,9,5,0,6,2] [10] [] t97985 = true := by
  decide +kernel
def t97984 : CertTree := (.advance 4 6 t136568)
theorem t97984_ok : checkTreeNode 12 85 11 [1,9,3,0,4,7,0,5,0,6,2] [] [] t97984 = true := by
  dsimp only [t97984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136568_ok]
  decide +kernel
def t60079 : CertTree := (.dual 10 [(1,p 0x78e628d14830e1882),(1,p 0x78c628b10830e1882),(1,p 0x1a318a14840a1082)] [])
theorem t60079_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,7,9,5,6,2] [] [] t60079 = true := by
  decide +kernel
def t60078 : CertTree := (.conflictDup 4 6 8 11)
theorem t60078_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,7,0,5,6,2] [] [] t60078 = true := by
  decide +kernel
def t60077 : CertTree := (.conflictDup 3 5 8 11)
theorem t60077_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,7,0,5,6,2] [] [] t60077 = true := by
  decide +kernel
def t60076 : CertTree := (.conflictDup 0 3 8 11)
theorem t60076_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,7,0,5,6,2] [] [] t60076 = true := by
  decide +kernel
def t60075 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60075_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,7,0,5,6,2] [9] [] t60075 = true := by
  decide +kernel
def t60074 : CertTree := (.conflictDup 0 3 9 11)
theorem t60074_ok : checkTreeNode 12 85 10 [1,7,3,0,4,0,6,0,5,9,2] [] [] t60074 = true := by
  decide +kernel
def t60073 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t60073_ok : checkTreeNode 12 85 10 [1,7,3,0,4,0,6,9,5,0,2] [] [] t60073 = true := by
  decide +kernel
def t60072 : CertTree := (.advance 1 3 t97996)
theorem t60072_ok : checkTreeNode 12 85 10 [1,7,3,0,4,9,6,0,5,0,2] [] [] t60072 = true := by
  dsimp only [t60072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97996_ok]
  decide +kernel
def t60071 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60071_ok : checkTreeNode 12 85 10 [1,7,3,9,4,0,6,0,5,0,2] [] [] t60071 = true := by
  decide +kernel
def t60070 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t60070_ok : checkTreeNode 12 85 10 [1,7,3,0,4,0,6,0,5,0,2] [9] [] t60070 = true := by
  decide +kernel
def t60069 : CertTree := (.advance 0 3 t97995)
theorem t60069_ok : checkTreeNode 12 85 10 [1,6,3,0,4,0,0,8,5,0,2] [] [] t60069 = true := by
  dsimp only [t60069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97995_ok]
  decide +kernel
def t60068 : CertTree := (.advance 0 3 t97994)
theorem t60068_ok : checkTreeNode 12 85 10 [1,6,3,0,4,0,8,0,5,0,2] [] [] t60068 = true := by
  dsimp only [t60068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97994_ok]
  decide +kernel
def t60067 : CertTree := (.advance 0 3 t97993)
theorem t60067_ok : checkTreeNode 12 85 10 [1,6,3,0,4,8,0,0,5,0,2] [] [] t60067 = true := by
  dsimp only [t60067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97993_ok]
  decide +kernel
def t60066 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t60066_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,7,5,9,6,2] [] [] t60066 = true := by
  decide +kernel
def t60065 : CertTree := (.branch false t97989 [(1,t97990),(3,t97991),(8,t97992)])
theorem t60065_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,7,5,0,6,2] [] [] t60065 = true := by
  dsimp only [t60065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97989_ok,t97990_ok,t97991_ok,t97992_ok]
  decide +kernel
def t60064 : CertTree := (.conflictDup 2 4 6 8)
theorem t60064_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,7,5,0,6,2] [] [] t60064 = true := by
  decide +kernel
def t60063 : CertTree := (.conflictDup 1 3 6 8)
theorem t60063_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,7,5,0,6,2] [] [] t60063 = true := by
  decide +kernel
def t60062 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60062_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,7,5,0,6,2] [9] [] t60062 = true := by
  decide +kernel
def t60061 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t60061_ok : checkTreeNode 12 85 10 [1,0,3,0,4,7,0,5,9,6,2] [] [] t60061 = true := by
  decide +kernel
def t60060 : CertTree := (.branch false t97985 [(1,t97986),(3,t97987),(8,t97988)])
theorem t60060_ok : checkTreeNode 12 85 10 [1,0,3,0,4,7,9,5,0,6,2] [] [] t60060 = true := by
  dsimp only [t60060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97985_ok,t97986_ok,t97987_ok,t97988_ok]
  decide +kernel
def t60059 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t60059_ok : checkTreeNode 12 85 10 [1,0,3,9,4,7,0,5,0,6,2] [] [] t60059 = true := by
  decide +kernel
def t60058 : CertTree := (.advance 0 2 t97984)
theorem t60058_ok : checkTreeNode 12 85 10 [1,9,3,0,4,7,0,5,0,6,2] [] [] t60058 = true := by
  dsimp only [t60058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97984_ok]
  decide +kernel
def t60057 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60057_ok : checkTreeNode 12 85 10 [1,0,3,0,4,7,0,5,0,6,2] [9] [] t60057 = true := by
  decide +kernel
def t31784 : CertTree := (.branch false t60075 [(1,t60076),(3,t60077),(5,t60078),(7,t60079)])
theorem t31784_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,7,0,5,6,2] [] [] t31784 = true := by
  dsimp only [t31784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60075_ok,t60076_ok,t60077_ok,t60078_ok,t60079_ok]
  decide +kernel
def t31783 : CertTree := (.conflictDup 6 8 8 11)
theorem t31783_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,8,5,7,2] [] [] t31783 = true := by
  decide +kernel
def t31782 : CertTree := (.conflictDup 5 7 8 11)
theorem t31782_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,6,0,5,7,2] [] [] t31782 = true := by
  decide +kernel
def t31781 : CertTree := (.conflictDup 3 5 8 10)
theorem t31781_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,6,0,5,7,2] [] [] t31781 = true := by
  decide +kernel
def t31780 : CertTree := (.conflictDup 0 2 9 11)
theorem t31780_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,6,0,5,7,2] [] [] t31780 = true := by
  decide +kernel
def t31779 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t31779_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,0,5,7,2] [8] [] t31779 = true := by
  decide +kernel
def t31778 : CertTree := (.branch false t60070 [(3,t60071),(5,t60072),(7,t60073),(9,t60074)])
theorem t31778_ok : checkTreeNode 12 85 9 [1,7,3,0,4,0,6,0,5,0,2] [] [] t31778 = true := by
  dsimp only [t31778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60070_ok,t60071_ok,t60072_ok,t60073_ok,t60074_ok]
  decide +kernel
def t31777 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31777_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,8,5,7,2] [] [] t31777 = true := by
  decide +kernel
def t31776 : CertTree := (.conflictDup 5 7 8 11)
theorem t31776_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,8,0,5,7,2] [] [] t31776 = true := by
  decide +kernel
def t31775 : CertTree := (.conflictDup 3 5 8 10)
theorem t31775_ok : checkTreeNode 12 85 9 [1,0,3,8,4,6,0,0,5,7,2] [] [] t31775 = true := by
  decide +kernel
def t31774 : CertTree := (.conflictDup 0 2 9 11)
theorem t31774_ok : checkTreeNode 12 85 9 [1,8,3,0,4,6,0,0,5,7,2] [] [] t31774 = true := by
  decide +kernel
def t31773 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t31773_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,0,5,7,2] [8] [] t31773 = true := by
  decide +kernel
def t31772 : CertTree := (.conflictDup 4 6 9 11)
theorem t31772_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,7,5,8,2] [] [] t31772 = true := by
  decide +kernel
def t31771 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t31771_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,8,7,5,0,2] [] [] t31771 = true := by
  decide +kernel
def t31770 : CertTree := (.conflictDup 3 5 7 9)
theorem t31770_ok : checkTreeNode 12 85 9 [1,0,3,8,4,6,0,7,5,0,2] [] [] t31770 = true := by
  decide +kernel
def t31769 : CertTree := (.conflictDup 0 3 7 9)
theorem t31769_ok : checkTreeNode 12 85 9 [1,8,3,0,4,6,0,7,5,0,2] [] [] t31769 = true := by
  decide +kernel
def t31768 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t31768_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,7,5,0,2] [8] [] t31768 = true := by
  decide +kernel
def t31767 : CertTree := (.conflictDup 0 3 9 11)
theorem t31767_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,0,0,5,8,2] [] [] t31767 = true := by
  decide +kernel
def t31766 : CertTree := (.advance 1 3 t60069)
theorem t31766_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,0,8,5,0,2] [] [] t31766 = true := by
  dsimp only [t31766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60069_ok]
  decide +kernel
def t31765 : CertTree := (.advance 1 3 t60068)
theorem t31765_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,8,0,5,0,2] [] [] t31765 = true := by
  dsimp only [t31765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60068_ok]
  decide +kernel
def t31764 : CertTree := (.advance 1 3 t60067)
theorem t31764_ok : checkTreeNode 12 85 9 [1,6,3,0,4,8,0,0,5,0,2] [] [] t31764 = true := by
  dsimp only [t31764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60067_ok]
  decide +kernel
def t31763 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t31763_ok : checkTreeNode 12 85 9 [1,6,3,8,4,0,0,0,5,0,2] [] [] t31763 = true := by
  decide +kernel
def t31762 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t31762_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,0,0,5,0,2] [8] [] t31762 = true := by
  decide +kernel
def t31761 : CertTree := (.branch false t60062 [(1,t60063),(3,t60064),(5,t60065),(8,t60066)])
theorem t31761_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,7,5,0,6,2] [] [] t31761 = true := by
  dsimp only [t31761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60062_ok,t60063_ok,t60064_ok,t60065_ok,t60066_ok]
  decide +kernel
def t31760 : CertTree := (.branch false t60057 [(1,t60058),(3,t60059),(6,t60060),(8,t60061)])
theorem t31760_ok : checkTreeNode 12 85 9 [1,0,3,0,4,7,0,5,0,6,2] [] [] t31760 = true := by
  dsimp only [t31760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60057_ok,t60058_ok,t60059_ok,t60060_ok,t60061_ok]
  decide +kernel
def t31759 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t31759_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,5,8,7,2] [] [] t31759 = true := by
  decide +kernel
def t31758 : CertTree := (.dual 10002 [(265,p 0x5cb4a05a4e2d2616929120831e3882),(114,p 0x5cb4a05a4e252612928b14830e1882),(1591,p 0xa92940b10830e1882)] [])
theorem t31758_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,6,5,0,7,2] [] [] t31758 = true := by
  decide +kernel
def t31757 : CertTree := (.conflictDup 2 4 6 8)
theorem t31757_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,6,5,0,7,2] [] [] t31757 = true := by
  decide +kernel
def t31756 : CertTree := (.conflictDup 0 2 9 11)
theorem t31756_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,6,5,0,7,2] [] [] t31756 = true := by
  decide +kernel
def t31755 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t31755_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,5,0,7,2] [8] [] t31755 = true := by
  decide +kernel
def t31754 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31754_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,5,8,7,2] [] [] t31754 = true := by
  decide +kernel
def t31753 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t31753_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,8,5,0,7,2] [] [] t31753 = true := by
  decide +kernel
def t31752 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t31752_ok : checkTreeNode 12 85 9 [1,0,3,8,4,6,0,5,0,7,2] [] [] t31752 = true := by
  decide +kernel
def t31751 : CertTree := (.conflictDup 0 2 9 11)
theorem t31751_ok : checkTreeNode 12 85 9 [1,8,3,0,4,6,0,5,0,7,2] [] [] t31751 = true := by
  decide +kernel
def t31750 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t31750_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,5,0,7,2] [8] [] t31750 = true := by
  decide +kernel
def t31749 : CertTree := (.conflictDup 4 6 9 11)
theorem t31749_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,5,7,8,2] [] [] t31749 = true := by
  decide +kernel
def t31748 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t31748_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,8,5,7,0,2] [] [] t31748 = true := by
  decide +kernel
def t31747 : CertTree := (.conflictDup 3 5 7 9)
theorem t31747_ok : checkTreeNode 12 85 9 [1,0,3,8,4,6,0,5,7,0,2] [] [] t31747 = true := by
  decide +kernel
def t31746 : CertTree := (.conflictDup 0 3 7 9)
theorem t31746_ok : checkTreeNode 12 85 9 [1,8,3,0,4,6,0,5,7,0,2] [] [] t31746 = true := by
  decide +kernel
def t31745 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t31745_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,5,7,0,2] [8] [] t31745 = true := by
  decide +kernel
def t31744 : CertTree := (.conflictDup 0 3 9 11)
theorem t31744_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,0,5,0,8,2] [] [] t31744 = true := by
  decide +kernel
def t31743 : CertTree := (.dual 10000 [(217,p 0x172d4916a4174c931468c41852082902),(870,p 0x172d4916a41344831468a41852082902),(217,p 0xb52879a318a),(1305,p 0x2d4a1e318c)] [])
theorem t31743_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,0,5,8,0,2] [] [] t31743 = true := by
  decide +kernel
def t31742 : CertTree := (.dual 10000 [(1111,p 0x175cb4a04a4e44831468a41852082902),(370,p 0x5d325281a318a),(1112,p 0x5c94a4318c),(370,p 0x5494a4318c)] [])
theorem t31742_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,8,5,0,0,2] [] [] t31742 = true := by
  decide +kernel
def t31741 : CertTree := (.dual 10 [(1,p 0x175cb4a0990730839468c41852082902),(1,p 0x174c94a041ce),(1,p 0x5c94a439ce)] [])
theorem t31741_ok : checkTreeNode 12 85 9 [1,6,3,0,4,8,0,5,0,0,2] [] [] t31741 = true := by
  decide +kernel
def t31740 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t31740_ok : checkTreeNode 12 85 9 [1,6,3,8,4,0,0,5,0,0,2] [] [] t31740 = true := by
  decide +kernel
def t31739 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t31739_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,0,5,0,0,2] [8] [] t31739 = true := by
  decide +kernel
def t15813 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t15813_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,7,5,6,2] [] [] t15813 = true := by
  decide +kernel
def t15812 : CertTree := (.advance 9 11 t31784)
theorem t15812_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,7,0,5,6,2] [] [] t15812 = true := by
  dsimp only [t15812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31784_ok]
  decide +kernel
def t15811 : CertTree := (.conflictDup 4 6 8 10)
theorem t15811_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,0,0,5,6,2] [] [] t15811 = true := by
  decide +kernel
def t15810 : CertTree := (.conflictDup 3 5 8 10)
theorem t15810_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,0,0,5,6,2] [] [] t15810 = true := by
  decide +kernel
def t15809 : CertTree := (.conflictDup 0 2 9 11)
theorem t15809_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,0,0,5,6,2] [] [] t15809 = true := by
  decide +kernel
def t15808 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t15808_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,0,5,6,2] [7] [] t15808 = true := by
  decide +kernel
def t15807 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t15807_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,6,5,7,2] [] [] t15807 = true := by
  decide +kernel
def t15806 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15806_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,7,6,5,0,2] [] [] t15806 = true := by
  decide +kernel
def t15805 : CertTree := (.conflictDup 4 6 7 9)
theorem t15805_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,0,6,5,0,2] [] [] t15805 = true := by
  decide +kernel
def t15804 : CertTree := (.conflictDup 3 5 7 9)
theorem t15804_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,0,6,5,0,2] [] [] t15804 = true := by
  decide +kernel
def t15803 : CertTree := (.conflictDup 0 3 7 9)
theorem t15803_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,0,6,5,0,2] [] [] t15803 = true := by
  decide +kernel
def t15802 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f1883162882),(1,p 0x2e5a922d482688e628d1483122082),(2,p 0x2e5a922d482288e628d1083122082),(3,p 0x5cb52489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t15802_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,6,5,0,2] [7] [] t15802 = true := by
  decide +kernel
def t15801 : CertTree := (.branch false t31779 [(1,t31780),(3,t31781),(5,t31782),(7,t31783)])
theorem t15801_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,6,0,5,7,2] [] [] t15801 = true := by
  dsimp only [t15801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31779_ok,t31780_ok,t31781_ok,t31782_ok,t31783_ok]
  decide +kernel
def t15800 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15800_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,6,7,5,0,2] [] [] t15800 = true := by
  decide +kernel
def t15799 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15799_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,6,0,5,0,2] [] [] t15799 = true := by
  decide +kernel
def t15798 : CertTree := (.dual 10002 [(531,p 0x172d492e5a0e4c8314398818c3162882),(439,p 0x172d492e4a0e447314398818c3162882),(151,p 0x2e5a9229081a318a18c40a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t15798_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,6,0,5,0,2] [] [] t15798 = true := by
  decide +kernel
def t15797 : CertTree := (.advance 0 2 t31778)
theorem t15797_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,6,0,5,0,2] [] [] t15797 = true := by
  dsimp only [t15797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31778_ok]
  decide +kernel
def t15796 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t15796_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,6,0,5,0,2] [7] [] t15796 = true := by
  decide +kernel
def t15795 : CertTree := (.branch false t31773 [(1,t31774),(3,t31775),(6,t31776),(7,t31777)])
theorem t15795_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,0,0,5,7,2] [] [] t15795 = true := by
  dsimp only [t15795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31773_ok,t31774_ok,t31775_ok,t31776_ok,t31777_ok]
  decide +kernel
def t15794 : CertTree := (.branch false t31768 [(1,t31769),(3,t31770),(6,t31771),(9,t31772)])
theorem t15794_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,0,7,5,0,2] [] [] t15794 = true := by
  dsimp only [t15794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31768_ok,t31769_ok,t31770_ok,t31771_ok,t31772_ok]
  decide +kernel
def t15793 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15793_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,7,0,5,0,2] [] [] t15793 = true := by
  decide +kernel
def t15792 : CertTree := (.conflictDup 2 4 4 6)
theorem t15792_ok : checkTreeNode 12 85 8 [1,0,3,7,4,6,0,0,5,0,2] [] [] t15792 = true := by
  decide +kernel
def t15791 : CertTree := (.conflictDup 1 3 4 6)
theorem t15791_ok : checkTreeNode 12 85 8 [1,7,3,0,4,6,0,0,5,0,2] [] [] t15791 = true := by
  decide +kernel
def t15790 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t15790_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,0,0,5,0,2] [7] [] t15790 = true := by
  decide +kernel
def t15789 : CertTree := (.branch false t31762 [(3,t31763),(5,t31764),(6,t31765),(7,t31766),(9,t31767)])
theorem t15789_ok : checkTreeNode 12 85 8 [1,6,3,0,4,0,0,0,5,0,2] [] [] t15789 = true := by
  dsimp only [t15789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31762_ok,t31763_ok,t31764_ok,t31765_ok,t31766_ok,t31767_ok]
  decide +kernel
def t15788 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t15788_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,5,7,6,2] [] [] t15788 = true := by
  decide +kernel
def t15787 : CertTree := (.advance 9 11 t31761)
theorem t15787_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,7,5,0,6,2] [] [] t15787 = true := by
  dsimp only [t15787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31761_ok]
  decide +kernel
def t15786 : CertTree := (.advance 9 11 t31760)
theorem t15786_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,0,5,0,6,2] [] [] t15786 = true := by
  dsimp only [t15786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31760_ok]
  decide +kernel
def t15785 : CertTree := (.dual 10001 [(156,p 0xb96941744831439881cc3162882),(313,p 0xb96941744731439881cc3162882),(312,p 0xb969415447314398818c3162882),(157,p 0xb969415447314318818c3162882),(156,p 0xb969413447314318818c3162882),(156,p 0xb9694113c7314318818c3162882)] [])
theorem t15785_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,0,5,0,6,2] [] [] t15785 = true := by
  decide +kernel
def t15784 : CertTree := (.conflictDup 0 2 9 11)
theorem t15784_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,0,5,0,6,2] [] [] t15784 = true := by
  decide +kernel
def t15783 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15783_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,5,0,6,2] [7] [] t15783 = true := by
  decide +kernel
def t15782 : CertTree := (.dual 10000 [(1000,p 0x2688e628d1483122082),(333,p 0x2688e628d14830e1882),(667,p 0x89e318a14840e1882)] [])
theorem t15782_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,5,6,7,2] [] [] t15782 = true := by
  decide +kernel
def t15781 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15781_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,7,5,6,0,2] [] [] t15781 = true := by
  decide +kernel
def t15780 : CertTree := (.conflictDup 4 6 7 9)
theorem t15780_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,0,5,6,0,2] [] [] t15780 = true := by
  decide +kernel
def t15779 : CertTree := (.conflictDup 3 5 7 9)
theorem t15779_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,0,5,6,0,2] [] [] t15779 = true := by
  decide +kernel
def t15778 : CertTree := (.conflictDup 0 3 7 9)
theorem t15778_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,0,5,6,0,2] [] [] t15778 = true := by
  decide +kernel
def t15777 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f1883162882),(1,p 0x2e5a922d482688e628d1483122082),(2,p 0x2e5a922d482288e628d1083122082),(3,p 0x5cb52489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t15777_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,5,6,0,2] [7] [] t15777 = true := by
  decide +kernel
def t15776 : CertTree := (.branch false t31755 [(1,t31756),(3,t31757),(5,t31758),(8,t31759)])
theorem t15776_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,6,5,0,7,2] [] [] t15776 = true := by
  dsimp only [t15776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31755_ok,t31756_ok,t31757_ok,t31758_ok,t31759_ok]
  decide +kernel
def t15775 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15775_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,6,5,7,0,2] [] [] t15775 = true := by
  decide +kernel
def t15774 : CertTree := (.conflictDup 4 6 6 8)
theorem t15774_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,6,5,0,0,2] [] [] t15774 = true := by
  decide +kernel
def t15773 : CertTree := (.conflictDup 3 5 6 8)
theorem t15773_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,6,5,0,0,2] [] [] t15773 = true := by
  decide +kernel
def t15772 : CertTree := (.conflictDup 0 3 6 8)
theorem t15772_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,6,5,0,0,2] [] [] t15772 = true := by
  decide +kernel
def t15771 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t15771_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,6,5,0,0,2] [7] [] t15771 = true := by
  decide +kernel
def t15770 : CertTree := (.branch false t31750 [(1,t31751),(3,t31752),(6,t31753),(8,t31754)])
theorem t15770_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,0,5,0,7,2] [] [] t15770 = true := by
  dsimp only [t15770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31750_ok,t31751_ok,t31752_ok,t31753_ok,t31754_ok]
  decide +kernel
def t15769 : CertTree := (.branch false t31745 [(1,t31746),(3,t31747),(6,t31748),(9,t31749)])
theorem t15769_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,0,5,7,0,2] [] [] t15769 = true := by
  dsimp only [t15769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31745_ok,t31746_ok,t31747_ok,t31748_ok,t31749_ok]
  decide +kernel
def t15768 : CertTree := (.dual 10006 [(417,p 0x175cb4a05a4e2d2616929120831e3882),(1250,p 0x2e5a5214840e1882)] [])
theorem t15768_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,7,5,0,0,2] [] [] t15768 = true := by
  decide +kernel
def t15767 : CertTree := (.conflictDup 2 4 4 6)
theorem t15767_ok : checkTreeNode 12 85 8 [1,0,3,7,4,6,0,5,0,0,2] [] [] t15767 = true := by
  decide +kernel
def t15766 : CertTree := (.conflictDup 1 3 4 6)
theorem t15766_ok : checkTreeNode 12 85 8 [1,7,3,0,4,6,0,5,0,0,2] [] [] t15766 = true := by
  decide +kernel
def t15765 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t15765_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,0,5,0,0,2] [7] [] t15765 = true := by
  decide +kernel
def t15764 : CertTree := (.branch false t31739 [(3,t31740),(5,t31741),(6,t31742),(8,t31743),(9,t31744)])
theorem t15764_ok : checkTreeNode 12 85 8 [1,6,3,0,4,0,0,5,0,0,2] [] [] t15764 = true := by
  dsimp only [t15764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31739_ok,t31740_ok,t31741_ok,t31742_ok,t31743_ok,t31744_ok]
  decide +kernel
def t7284 : CertTree := (.branch false t15808 [(1,t15809),(3,t15810),(5,t15811),(6,t15812),(7,t15813)])
theorem t7284_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,0,5,6,2] [] [] t7284 = true := by
  dsimp only [t7284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15808_ok,t15809_ok,t15810_ok,t15811_ok,t15812_ok,t15813_ok]
  decide +kernel
def t7283 : CertTree := (.branch false t15802 [(1,t15803),(3,t15804),(5,t15805),(6,t15806),(9,t15807)])
theorem t7283_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,6,5,0,2] [] [] t7283 = true := by
  dsimp only [t7283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15802_ok,t15803_ok,t15804_ok,t15805_ok,t15806_ok,t15807_ok]
  decide +kernel
def t7282 : CertTree := (.branch false t15796 [(1,t15797),(3,t15798),(5,t15799),(7,t15800),(9,t15801)])
theorem t7282_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,6,0,5,0,2] [] [] t7282 = true := by
  dsimp only [t7282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15796_ok,t15797_ok,t15798_ok,t15799_ok,t15800_ok,t15801_ok]
  decide +kernel
def t7281 : CertTree := (.branch false t15790 [(1,t15791),(3,t15792),(6,t15793),(7,t15794),(9,t15795)])
theorem t7281_ok : checkTreeNode 12 85 7 [1,0,3,0,4,6,0,0,5,0,2] [] [] t7281 = true := by
  dsimp only [t7281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15790_ok,t15791_ok,t15792_ok,t15793_ok,t15794_ok,t15795_ok]
  decide +kernel
def t7280 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t7280_ok : checkTreeNode 12 85 7 [1,0,3,6,4,0,0,0,5,0,2] [] [] t7280 = true := by
  decide +kernel
def t7279 : CertTree := (.advance 0 2 t15789)
theorem t7279_ok : checkTreeNode 12 85 7 [1,6,3,0,4,0,0,0,5,0,2] [] [] t7279 = true := by
  dsimp only [t7279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15789_ok]
  decide +kernel
def t7278 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t7278_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,0,5,0,2] [6] [] t7278 = true := by
  decide +kernel
def t7277 : CertTree := (.branch false t15783 [(1,t15784),(3,t15785),(5,t15786),(6,t15787),(8,t15788)])
theorem t7277_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,5,0,6,2] [] [] t7277 = true := by
  dsimp only [t7277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15783_ok,t15784_ok,t15785_ok,t15786_ok,t15787_ok,t15788_ok]
  decide +kernel
def t7276 : CertTree := (.branch false t15777 [(1,t15778),(3,t15779),(5,t15780),(6,t15781),(9,t15782)])
theorem t7276_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,5,6,0,2] [] [] t7276 = true := by
  dsimp only [t7276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15777_ok,t15778_ok,t15779_ok,t15780_ok,t15781_ok,t15782_ok]
  decide +kernel
def t7275 : CertTree := (.branch false t15771 [(1,t15772),(3,t15773),(5,t15774),(8,t15775),(9,t15776)])
theorem t7275_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,6,5,0,0,2] [] [] t7275 = true := by
  dsimp only [t7275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15771_ok,t15772_ok,t15773_ok,t15774_ok,t15775_ok,t15776_ok]
  decide +kernel
def t7274 : CertTree := (.branch false t15765 [(1,t15766),(3,t15767),(6,t15768),(8,t15769),(9,t15770)])
theorem t7274_ok : checkTreeNode 12 85 7 [1,0,3,0,4,6,0,5,0,0,2] [] [] t7274 = true := by
  dsimp only [t7274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15765_ok,t15766_ok,t15767_ok,t15768_ok,t15769_ok,t15770_ok]
  decide +kernel
def t7273 : CertTree := (.dual 10002 [(531,p 0x2eb9694174c8314398818c3162882),(439,p 0x2eb969413447314398818c3162882),(151,p 0x175ca4a079a318a18c40a1082),(19,p 0x175c94a079a318a18c40a1082),(15,p 0x175494a079a318a18c40a1082),(19,p 0x5ca4a479a318a18c40a1082),(351,p 0xb94948f18c60a1082),(215,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7273_ok : checkTreeNode 12 85 7 [1,0,3,6,4,0,0,5,0,0,2] [] [] t7273 = true := by
  decide +kernel
def t7272 : CertTree := (.advance 0 2 t15764)
theorem t7272_ok : checkTreeNode 12 85 7 [1,6,3,0,4,0,0,5,0,0,2] [] [] t7272 = true := by
  dsimp only [t7272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15764_ok]
  decide +kernel
def t7271 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t7271_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,5,0,0,2] [6] [] t7271 = true := by
  decide +kernel
def t2854 : CertTree := (.branch false t7278 [(1,t7279),(3,t7280),(5,t7281),(6,t7282),(7,t7283),(9,t7284)])
theorem t2854_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,0,0,5,0,2] [] [] t2854 = true := by
  dsimp only [t2854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7278_ok,t7279_ok,t7280_ok,t7281_ok,t7282_ok,t7283_ok,t7284_ok]
  decide +kernel
def t2853 : CertTree := (.branch false t7271 [(1,t7272),(3,t7273),(5,t7274),(6,t7275),(8,t7276),(9,t7277)])
theorem t2853_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,0,5,0,0,2] [] [] t2853 = true := by
  dsimp only [t2853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7271_ok,t7272_ok,t7273_ok,t7274_ok,t7275_ok,t7276_ok,t7277_ok]
  decide +kernel
end Pure12L85
