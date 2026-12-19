import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210408 : CertTree := (.conflictDup 1 3 7 10)
theorem t210408_ok : checkTreeNode 12 85 17 [1,6,16,11,4,9,10,8,12,2,3] [] [] t210408 = true := by
  decide +kernel
def t210407 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210407_ok : checkTreeNode 12 85 17 [1,6,0,11,4,9,10,8,12,2,3] [16] [] t210407 = true := by
  decide +kernel
def t208853 : CertTree := (.branch false t210407 [(2,t210408)])
theorem t208853_ok : checkTreeNode 12 85 16 [1,6,0,11,4,9,10,8,12,2,3] [] [] t208853 = true := by
  dsimp only [t208853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210407_ok,t210408_ok]
  decide +kernel
def t203658 : CertTree := (.advance 3 5 t208853)
theorem t203658_ok : checkTreeNode 12 85 15 [1,6,0,11,4,9,10,8,12,2,3] [] [] t203658 = true := by
  dsimp only [t203658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208853_ok]
  decide +kernel
def t203657 : CertTree := (.conflictDup 4 6 7 9)
theorem t203657_ok : checkTreeNode 12 85 15 [1,6,0,9,4,14,11,8,10,2,3] [] [] t203657 = true := by
  decide +kernel
def t203656 : CertTree := (.conflictDup 2 4 7 11)
theorem t203656_ok : checkTreeNode 12 85 15 [1,6,14,9,4,0,11,8,10,2,3] [] [] t203656 = true := by
  decide +kernel
def t203655 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203655_ok : checkTreeNode 12 85 15 [1,6,0,9,4,0,11,8,10,2,3] [14] [] t203655 = true := by
  decide +kernel
def t203654 : CertTree := (.conflictDup 4 7 7 11)
theorem t203654_ok : checkTreeNode 12 85 15 [1,6,0,9,4,14,8,11,10,2,3] [] [] t203654 = true := by
  decide +kernel
def t203653 : CertTree := (.conflictDup 2 4 7 10)
theorem t203653_ok : checkTreeNode 12 85 15 [1,6,14,9,4,0,8,11,10,2,3] [] [] t203653 = true := by
  decide +kernel
def t203652 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203652_ok : checkTreeNode 12 85 15 [1,6,0,9,4,0,8,11,10,2,3] [14] [] t203652 = true := by
  decide +kernel
def t203651 : CertTree := (.conflictDup 1 4 7 10)
theorem t203651_ok : checkTreeNode 12 85 15 [1,6,11,9,4,0,8,14,10,2,3] [] [] t203651 = true := by
  decide +kernel
def t203650 : CertTree := (.conflictDup 1 4 4 7)
theorem t203650_ok : checkTreeNode 12 85 15 [1,6,11,9,4,14,8,0,10,2,3] [] [] t203650 = true := by
  decide +kernel
def t203649 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203649_ok : checkTreeNode 12 85 15 [1,6,11,9,4,0,8,0,10,2,3] [14] [] t203649 = true := by
  decide +kernel
def t191262 : CertTree := (.advance 8 10 t203658)
theorem t191262_ok : checkTreeNode 12 85 14 [1,6,0,11,4,9,10,8,12,2,3] [] [] t191262 = true := by
  dsimp only [t191262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203658_ok]
  decide +kernel
def t191261 : CertTree := (.branch false t203655 [(2,t203656),(5,t203657)])
theorem t191261_ok : checkTreeNode 12 85 14 [1,6,0,9,4,0,11,8,10,2,3] [] [] t191261 = true := by
  dsimp only [t191261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203655_ok,t203656_ok,t203657_ok]
  decide +kernel
def t191260 : CertTree := (.conflictDup 5 7 7 10)
theorem t191260_ok : checkTreeNode 12 85 14 [1,6,0,12,4,13,8,10,9,2,3] [] [] t191260 = true := by
  decide +kernel
def t191259 : CertTree := (.conflictDup 1 3 7 9)
theorem t191259_ok : checkTreeNode 12 85 14 [1,6,13,12,4,0,8,10,9,2,3] [] [] t191259 = true := by
  decide +kernel
def t191258 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191258_ok : checkTreeNode 12 85 14 [1,6,0,12,4,0,8,10,9,2,3] [13] [] t191258 = true := by
  decide +kernel
def t191257 : CertTree := (.conflictDup 5 7 7 9)
theorem t191257_ok : checkTreeNode 12 85 14 [1,6,10,0,4,13,8,12,9,2,3] [] [] t191257 = true := by
  decide +kernel
def t191256 : CertTree := (.conflictDup 2 4 7 10)
theorem t191256_ok : checkTreeNode 12 85 14 [1,6,10,13,4,0,8,12,9,2,3] [] [] t191256 = true := by
  decide +kernel
def t191255 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t191255_ok : checkTreeNode 12 85 14 [1,6,10,0,4,0,8,12,9,2,3] [13] [] t191255 = true := by
  decide +kernel
def t191254 : CertTree := (.branch false t203652 [(2,t203653),(5,t203654)])
theorem t191254_ok : checkTreeNode 12 85 14 [1,6,0,9,4,0,8,11,10,2,3] [] [] t191254 = true := by
  dsimp only [t191254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203652_ok,t203653_ok,t203654_ok]
  decide +kernel
def t191253 : CertTree := (.branch false t203649 [(5,t203650),(7,t203651)])
theorem t191253_ok : checkTreeNode 12 85 14 [1,6,11,9,4,0,8,0,10,2,3] [] [] t191253 = true := by
  dsimp only [t191253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203649_ok,t203650_ok,t203651_ok]
  decide +kernel
def t166969 : CertTree := (.conflictDup 1 3 8 10)
theorem t166969_ok : checkTreeNode 12 85 13 [1,6,8,11,9,4,0,10,12,2,3] [] [] t166969 = true := by
  decide +kernel
def t166968 : CertTree := (.conflictDup 0 4 5 8)
theorem t166968_ok : checkTreeNode 12 85 13 [1,6,8,11,9,4,12,10,0,2,3] [] [] t166968 = true := by
  decide +kernel
def t166967 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166967_ok : checkTreeNode 12 85 13 [1,6,8,11,9,4,0,10,0,2,3] [12] [] t166967 = true := by
  decide +kernel
def t166966 : CertTree := (.conflictDup 1 3 8 10)
theorem t166966_ok : checkTreeNode 12 85 13 [1,6,8,10,9,4,0,11,12,2,3] [] [] t166966 = true := by
  decide +kernel
def t166965 : CertTree := (.conflictDup 3 6 6 8)
theorem t166965_ok : checkTreeNode 12 85 13 [1,6,8,10,9,4,12,11,0,2,3] [] [] t166965 = true := by
  decide +kernel
def t166964 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166964_ok : checkTreeNode 12 85 13 [1,6,8,10,9,4,0,11,0,2,3] [12] [] t166964 = true := by
  decide +kernel
def t166604 : CertTree := (.conflictDup 6 8 8 11)
theorem t166604_ok : checkTreeNode 12 85 13 [1,6,0,11,4,10,9,8,12,2,3] [] [] t166604 = true := by
  decide +kernel
def t166603 : CertTree := (.conflictDup 2 5 5 8)
theorem t166603_ok : checkTreeNode 12 85 13 [1,6,12,11,4,10,9,8,0,2,3] [] [] t166603 = true := by
  decide +kernel
def t166602 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166602_ok : checkTreeNode 12 85 13 [1,6,0,11,4,10,9,8,0,2,3] [12] [] t166602 = true := by
  decide +kernel
def t166601 : CertTree := (.conflictDup 4 6 8 11)
theorem t166601_ok : checkTreeNode 12 85 13 [1,6,0,10,4,12,9,8,11,2,3] [] [] t166601 = true := by
  decide +kernel
def t166600 : CertTree := (.conflictDup 0 3 7 9)
theorem t166600_ok : checkTreeNode 12 85 13 [1,6,12,10,4,0,9,8,11,2,3] [] [] t166600 = true := by
  decide +kernel
def t166599 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t166599_ok : checkTreeNode 12 85 13 [1,6,0,10,4,0,9,8,11,2,3] [12] [] t166599 = true := by
  decide +kernel
def t166598 : CertTree := (.conflictDup 6 8 8 11)
theorem t166598_ok : checkTreeNode 12 85 13 [1,6,0,10,4,11,9,8,12,2,3] [] [] t166598 = true := by
  decide +kernel
def t166597 : CertTree := (.conflictDup 1 4 5 8)
theorem t166597_ok : checkTreeNode 12 85 13 [1,6,12,10,4,11,9,8,0,2,3] [] [] t166597 = true := by
  decide +kernel
def t166596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166596_ok : checkTreeNode 12 85 13 [1,6,0,10,4,11,9,8,0,2,3] [12] [] t166596 = true := by
  decide +kernel
def t166595 : CertTree := (.advance 4 6 t191262)
theorem t166595_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,10,8,12,2,3] [] [] t166595 = true := by
  dsimp only [t166595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191262_ok]
  decide +kernel
def t166594 : CertTree := (.conflictDup 1 3 6 8)
theorem t166594_ok : checkTreeNode 12 85 13 [1,6,12,11,4,9,10,8,0,2,3] [] [] t166594 = true := by
  decide +kernel
def t166593 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166593_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,10,8,0,2,3] [12] [] t166593 = true := by
  decide +kernel
def t166592 : CertTree := (.conflictDup 3 5 8 10)
theorem t166592_ok : checkTreeNode 12 85 13 [1,6,0,10,4,9,11,8,12,2,3] [] [] t166592 = true := by
  decide +kernel
def t166591 : CertTree := (.conflictDup 0 3 6 8)
theorem t166591_ok : checkTreeNode 12 85 13 [1,6,12,10,4,9,11,8,0,2,3] [] [] t166591 = true := by
  decide +kernel
def t166590 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166590_ok : checkTreeNode 12 85 13 [1,6,0,10,4,9,11,8,0,2,3] [12] [] t166590 = true := by
  decide +kernel
def t166589 : CertTree := (.conflictDup 1 3 8 11)
theorem t166589_ok : checkTreeNode 12 85 13 [1,6,11,10,4,9,0,8,12,2,3] [] [] t166589 = true := by
  decide +kernel
def t166588 : CertTree := (.conflictDup 2 4 5 7)
theorem t166588_ok : checkTreeNode 12 85 13 [1,6,11,10,4,9,12,8,0,2,3] [] [] t166588 = true := by
  decide +kernel
def t166587 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166587_ok : checkTreeNode 12 85 13 [1,6,11,10,4,9,0,8,0,2,3] [12] [] t166587 = true := by
  decide +kernel
def t166586 : CertTree := (.conflictDup 0 3 8 11)
theorem t166586_ok : checkTreeNode 12 85 13 [1,6,10,0,4,9,11,8,12,2,3] [] [] t166586 = true := by
  decide +kernel
def t166585 : CertTree := (.conflictDup 1 4 5 8)
theorem t166585_ok : checkTreeNode 12 85 13 [1,6,10,12,4,9,11,8,0,2,3] [] [] t166585 = true := by
  decide +kernel
def t166584 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166584_ok : checkTreeNode 12 85 13 [1,6,10,0,4,9,11,8,0,2,3] [12] [] t166584 = true := by
  decide +kernel
def t166583 : CertTree := (.conflictDup 0 3 8 11)
theorem t166583_ok : checkTreeNode 12 85 13 [1,6,10,11,4,9,0,8,12,2,3] [] [] t166583 = true := by
  decide +kernel
def t166582 : CertTree := (.conflictDup 2 4 5 7)
theorem t166582_ok : checkTreeNode 12 85 13 [1,6,10,11,4,9,12,8,0,2,3] [] [] t166582 = true := by
  decide +kernel
def t166581 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166581_ok : checkTreeNode 12 85 13 [1,6,10,11,4,9,0,8,0,2,3] [12] [] t166581 = true := by
  decide +kernel
def t166580 : CertTree := (.advance 3 5 t191261)
theorem t166580_ok : checkTreeNode 12 85 13 [1,6,0,9,4,0,11,8,10,2,3] [] [] t166580 = true := by
  dsimp only [t166580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191261_ok]
  decide +kernel
def t166579 : CertTree := (.conflictDup 4 7 7 11)
theorem t166579_ok : checkTreeNode 12 85 13 [1,6,0,9,4,11,10,8,12,2,3] [] [] t166579 = true := by
  decide +kernel
def t166578 : CertTree := (.conflictDup 1 3 6 8)
theorem t166578_ok : checkTreeNode 12 85 13 [1,6,12,9,4,11,10,8,0,2,3] [] [] t166578 = true := by
  decide +kernel
def t166577 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166577_ok : checkTreeNode 12 85 13 [1,6,0,9,4,11,10,8,0,2,3] [12] [] t166577 = true := by
  decide +kernel
def t166576 : CertTree := (.conflictDup 4 6 8 10)
theorem t166576_ok : checkTreeNode 12 85 13 [1,6,0,9,4,10,11,8,12,2,3] [] [] t166576 = true := by
  decide +kernel
def t166575 : CertTree := (.conflictDup 0 3 6 8)
theorem t166575_ok : checkTreeNode 12 85 13 [1,6,12,9,4,10,11,8,0,2,3] [] [] t166575 = true := by
  decide +kernel
def t166574 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166574_ok : checkTreeNode 12 85 13 [1,6,0,9,4,10,11,8,0,2,3] [12] [] t166574 = true := by
  decide +kernel
def t166573 : CertTree := (.conflictDup 1 3 8 11)
theorem t166573_ok : checkTreeNode 12 85 13 [1,6,11,9,4,10,0,8,12,2,3] [] [] t166573 = true := by
  decide +kernel
def t166572 : CertTree := (.conflictDup 2 4 6 8)
theorem t166572_ok : checkTreeNode 12 85 13 [1,6,11,9,4,10,12,8,0,2,3] [] [] t166572 = true := by
  decide +kernel
def t166571 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166571_ok : checkTreeNode 12 85 13 [1,6,11,9,4,10,0,8,0,2,3] [12] [] t166571 = true := by
  decide +kernel
def t166570 : CertTree := (.conflictDup 0 3 8 11)
theorem t166570_ok : checkTreeNode 12 85 13 [1,6,10,9,4,11,0,8,12,2,3] [] [] t166570 = true := by
  decide +kernel
def t166569 : CertTree := (.conflictDup 2 5 5 7)
theorem t166569_ok : checkTreeNode 12 85 13 [1,6,10,9,4,11,12,8,0,2,3] [] [] t166569 = true := by
  decide +kernel
def t166568 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166568_ok : checkTreeNode 12 85 13 [1,6,10,9,4,11,0,8,0,2,3] [12] [] t166568 = true := by
  decide +kernel
def t166567 : CertTree := (.conflictDup 4 6 8 10)
theorem t166567_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,11,8,12,2,3] [] [] t166567 = true := by
  decide +kernel
def t166566 : CertTree := (.conflictDup 2 4 5 7)
theorem t166566_ok : checkTreeNode 12 85 13 [1,6,9,12,4,10,11,8,0,2,3] [] [] t166566 = true := by
  decide +kernel
def t166565 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166565_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,11,8,0,2,3] [12] [] t166565 = true := by
  decide +kernel
def t166564 : CertTree := (.conflictDup 4 7 7 11)
theorem t166564_ok : checkTreeNode 12 85 13 [1,6,0,0,4,12,8,10,9,2,3] [] [] t166564 = true := by
  decide +kernel
def t166563 : CertTree := (.branch false t191258 [(2,t191259),(5,t191260)])
theorem t166563_ok : checkTreeNode 12 85 13 [1,6,0,12,4,0,8,10,9,2,3] [] [] t166563 = true := by
  dsimp only [t166563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191258_ok,t191259_ok,t191260_ok]
  decide +kernel
def t166562 : CertTree := (.conflictDup 0 3 7 9)
theorem t166562_ok : checkTreeNode 12 85 13 [1,6,12,0,4,0,8,10,9,2,3] [] [] t166562 = true := by
  decide +kernel
def t166561 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t166561_ok : checkTreeNode 12 85 13 [1,6,0,0,4,0,8,10,9,2,3] [12] [] t166561 = true := by
  decide +kernel
def t166560 : CertTree := (.branch false t191255 [(3,t191256),(5,t191257)])
theorem t166560_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,8,12,9,2,3] [] [] t166560 = true := by
  dsimp only [t166560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191255_ok,t191256_ok,t191257_ok]
  decide +kernel
def t166559 : CertTree := (.conflictDup 1 3 4 6)
theorem t166559_ok : checkTreeNode 12 85 13 [1,6,10,0,4,12,8,0,9,2,3] [] [] t166559 = true := by
  decide +kernel
def t166558 : CertTree := (.conflictDup 1 3 3 5)
theorem t166558_ok : checkTreeNode 12 85 13 [1,6,10,12,4,0,8,0,9,2,3] [] [] t166558 = true := by
  decide +kernel
def t166557 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t166557_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,8,0,9,2,3] [12] [] t166557 = true := by
  decide +kernel
def t166556 : CertTree := (.conflictDup 6 8 8 11)
theorem t166556_ok : checkTreeNode 12 85 13 [1,6,0,11,4,10,8,9,12,2,3] [] [] t166556 = true := by
  decide +kernel
def t166555 : CertTree := (.conflictDup 2 5 5 8)
theorem t166555_ok : checkTreeNode 12 85 13 [1,6,12,11,4,10,8,9,0,2,3] [] [] t166555 = true := by
  decide +kernel
def t166554 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166554_ok : checkTreeNode 12 85 13 [1,6,0,11,4,10,8,9,0,2,3] [12] [] t166554 = true := by
  decide +kernel
def t166553 : CertTree := (.conflictDup 4 6 8 11)
theorem t166553_ok : checkTreeNode 12 85 13 [1,6,0,10,4,12,8,9,11,2,3] [] [] t166553 = true := by
  decide +kernel
def t166552 : CertTree := (.conflictDup 2 4 7 10)
theorem t166552_ok : checkTreeNode 12 85 13 [1,6,12,10,4,0,8,9,11,2,3] [] [] t166552 = true := by
  decide +kernel
def t166551 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t166551_ok : checkTreeNode 12 85 13 [1,6,0,10,4,0,8,9,11,2,3] [12] [] t166551 = true := by
  decide +kernel
def t166550 : CertTree := (.conflictDup 6 8 8 11)
theorem t166550_ok : checkTreeNode 12 85 13 [1,6,0,10,4,11,8,9,12,2,3] [] [] t166550 = true := by
  decide +kernel
def t166549 : CertTree := (.conflictDup 1 4 5 8)
theorem t166549_ok : checkTreeNode 12 85 13 [1,6,12,10,4,11,8,9,0,2,3] [] [] t166549 = true := by
  decide +kernel
def t166548 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166548_ok : checkTreeNode 12 85 13 [1,6,0,10,4,11,8,9,0,2,3] [12] [] t166548 = true := by
  decide +kernel
def t166547 : CertTree := (.conflictDup 5 7 8 11)
theorem t166547_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,8,10,12,2,3] [] [] t166547 = true := by
  decide +kernel
def t166546 : CertTree := (.conflictDup 1 3 6 8)
theorem t166546_ok : checkTreeNode 12 85 13 [1,6,12,11,4,9,8,10,0,2,3] [] [] t166546 = true := by
  decide +kernel
def t166545 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166545_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,8,10,0,2,3] [12] [] t166545 = true := by
  decide +kernel
def t166544 : CertTree := (.conflictDup 5 7 8 11)
theorem t166544_ok : checkTreeNode 12 85 13 [1,6,0,10,4,9,8,11,12,2,3] [] [] t166544 = true := by
  decide +kernel
def t166543 : CertTree := (.conflictDup 0 3 6 8)
theorem t166543_ok : checkTreeNode 12 85 13 [1,6,12,10,4,9,8,11,0,2,3] [] [] t166543 = true := by
  decide +kernel
def t166542 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166542_ok : checkTreeNode 12 85 13 [1,6,0,10,4,9,8,11,0,2,3] [12] [] t166542 = true := by
  decide +kernel
def t166541 : CertTree := (.advance 3 5 t191254)
theorem t166541_ok : checkTreeNode 12 85 13 [1,6,0,9,4,0,8,11,10,2,3] [] [] t166541 = true := by
  dsimp only [t166541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191254_ok]
  decide +kernel
def t166540 : CertTree := (.advance 3 5 t191253)
theorem t166540_ok : checkTreeNode 12 85 13 [1,6,11,9,4,0,8,0,10,2,3] [] [] t166540 = true := by
  dsimp only [t166540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191253_ok]
  decide +kernel
def t166539 : CertTree := (.conflictDup 3 6 7 10)
theorem t166539_ok : checkTreeNode 12 85 13 [1,6,0,9,4,11,8,10,12,2,3] [] [] t166539 = true := by
  decide +kernel
def t166538 : CertTree := (.conflictDup 1 3 6 8)
theorem t166538_ok : checkTreeNode 12 85 13 [1,6,12,9,4,11,8,10,0,2,3] [] [] t166538 = true := by
  decide +kernel
def t166537 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166537_ok : checkTreeNode 12 85 13 [1,6,0,9,4,11,8,10,0,2,3] [12] [] t166537 = true := by
  decide +kernel
def t166536 : CertTree := (.conflictDup 4 6 8 10)
theorem t166536_ok : checkTreeNode 12 85 13 [1,6,0,9,4,10,8,11,12,2,3] [] [] t166536 = true := by
  decide +kernel
def t166535 : CertTree := (.conflictDup 0 3 6 8)
theorem t166535_ok : checkTreeNode 12 85 13 [1,6,12,9,4,10,8,11,0,2,3] [] [] t166535 = true := by
  decide +kernel
def t166534 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166534_ok : checkTreeNode 12 85 13 [1,6,0,9,4,10,8,11,0,2,3] [12] [] t166534 = true := by
  decide +kernel
def t166533 : CertTree := (.conflictDup 4 6 8 10)
theorem t166533_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,8,11,12,2,3] [] [] t166533 = true := by
  decide +kernel
def t166532 : CertTree := (.conflictDup 0 3 3 5)
theorem t166532_ok : checkTreeNode 12 85 13 [1,6,9,12,4,10,8,11,0,2,3] [] [] t166532 = true := by
  decide +kernel
def t166531 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166531_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,8,11,0,2,3] [12] [] t166531 = true := by
  decide +kernel
def t131074 : CertTree := (.conflictDup 0 4 7 11)
theorem t131074_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,0,9,11,2,3] [] [] t131074 = true := by
  decide +kernel
def t131073 : CertTree := (.conflictDup 1 4 5 8)
theorem t131073_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,11,9,0,2,3] [] [] t131073 = true := by
  decide +kernel
def t131072 : CertTree := (.conflictDup 0 3 4 6)
theorem t131072_ok : checkTreeNode 12 85 12 [1,6,8,10,11,4,0,9,0,2,3] [] [] t131072 = true := by
  decide +kernel
def t131071 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131071_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,0,9,0,2,3] [11] [] t131071 = true := by
  decide +kernel
def t131070 : CertTree := (.conflictDup 5 7 8 10)
theorem t131070_ok : checkTreeNode 12 85 12 [1,6,8,0,0,4,9,10,11,2,3] [] [] t131070 = true := by
  decide +kernel
def t131069 : CertTree := (.conflictDup 0 3 4 6)
theorem t131069_ok : checkTreeNode 12 85 12 [1,6,8,0,11,4,9,10,0,2,3] [] [] t131069 = true := by
  decide +kernel
def t131068 : CertTree := (.conflictDup 2 4 6 8)
theorem t131068_ok : checkTreeNode 12 85 12 [1,6,8,11,0,4,9,10,0,2,3] [] [] t131068 = true := by
  decide +kernel
def t131067 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131067_ok : checkTreeNode 12 85 12 [1,6,8,0,0,4,9,10,0,2,3] [11] [] t131067 = true := by
  decide +kernel
def t131066 : CertTree := (.conflictDup 5 7 8 10)
theorem t131066_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,9,0,11,2,3] [] [] t131066 = true := by
  decide +kernel
def t131065 : CertTree := (.conflictDup 1 4 5 8)
theorem t131065_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,9,11,0,2,3] [] [] t131065 = true := by
  decide +kernel
def t131064 : CertTree := (.conflictDup 1 4 4 7)
theorem t131064_ok : checkTreeNode 12 85 12 [1,6,8,10,11,4,9,0,0,2,3] [] [] t131064 = true := by
  decide +kernel
def t131063 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131063_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,9,0,0,2,3] [11] [] t131063 = true := by
  decide +kernel
def t131062 : CertTree := (.conflictDup 4 6 8 10)
theorem t131062_ok : checkTreeNode 12 85 12 [1,6,8,0,9,4,0,10,11,2,3] [] [] t131062 = true := by
  decide +kernel
def t131061 : CertTree := (.conflictDup 0 3 5 7)
theorem t131061_ok : checkTreeNode 12 85 12 [1,6,8,0,9,4,11,10,0,2,3] [] [] t131061 = true := by
  decide +kernel
def t131060 : CertTree := (.branch false t166967 [(6,t166968),(8,t166969)])
theorem t131060_ok : checkTreeNode 12 85 12 [1,6,8,11,9,4,0,10,0,2,3] [] [] t131060 = true := by
  dsimp only [t131060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166967_ok,t166968_ok,t166969_ok]
  decide +kernel
def t131059 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131059_ok : checkTreeNode 12 85 12 [1,6,8,0,9,4,0,10,0,2,3] [11] [] t131059 = true := by
  decide +kernel
def t131058 : CertTree := (.conflictDup 4 6 8 10)
theorem t131058_ok : checkTreeNode 12 85 12 [1,6,8,10,9,4,0,0,11,2,3] [] [] t131058 = true := by
  decide +kernel
def t131057 : CertTree := (.branch false t166964 [(6,t166965),(8,t166966)])
theorem t131057_ok : checkTreeNode 12 85 12 [1,6,8,10,9,4,0,11,0,2,3] [] [] t131057 = true := by
  dsimp only [t131057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166964_ok,t166965_ok,t166966_ok]
  decide +kernel
def t131056 : CertTree := (.conflictDup 0 3 5 7)
theorem t131056_ok : checkTreeNode 12 85 12 [1,6,8,10,9,4,11,0,0,2,3] [] [] t131056 = true := by
  decide +kernel
def t131055 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t131055_ok : checkTreeNode 12 85 12 [1,6,8,10,9,4,0,0,0,2,3] [11] [] t131055 = true := by
  decide +kernel
def t131054 : CertTree := (.conflictDup 1 4 7 10)
theorem t131054_ok : checkTreeNode 12 85 12 [1,6,8,9,0,4,0,10,11,2,3] [] [] t131054 = true := by
  decide +kernel
def t131053 : CertTree := (.conflictDup 0 3 5 7)
theorem t131053_ok : checkTreeNode 12 85 12 [1,6,8,9,0,4,11,10,0,2,3] [] [] t131053 = true := by
  decide +kernel
def t131052 : CertTree := (.conflictDup 0 3 4 6)
theorem t131052_ok : checkTreeNode 12 85 12 [1,6,8,9,11,4,0,10,0,2,3] [] [] t131052 = true := by
  decide +kernel
def t131051 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131051_ok : checkTreeNode 12 85 12 [1,6,8,9,0,4,0,10,0,2,3] [11] [] t131051 = true := by
  decide +kernel
def t130748 : CertTree := (.conflictDup 4 6 8 11)
theorem t130748_ok : checkTreeNode 12 85 12 [1,6,0,0,4,11,9,8,10,2,3] [] [] t130748 = true := by
  decide +kernel
def t130747 : CertTree := (.conflictDup 3 5 8 11)
theorem t130747_ok : checkTreeNode 12 85 12 [1,6,0,11,4,0,9,8,10,2,3] [] [] t130747 = true := by
  decide +kernel
def t130746 : CertTree := (.conflictDup 0 3 7 9)
theorem t130746_ok : checkTreeNode 12 85 12 [1,6,11,0,4,0,9,8,10,2,3] [] [] t130746 = true := by
  decide +kernel
def t130745 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t130745_ok : checkTreeNode 12 85 12 [1,6,0,0,4,0,9,8,10,2,3] [11] [] t130745 = true := by
  decide +kernel
def t130744 : CertTree := (.conflictDup 5 7 7 9)
theorem t130744_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,9,8,11,2,3] [] [] t130744 = true := by
  decide +kernel
def t130743 : CertTree := (.branch false t166602 [(2,t166603),(8,t166604)])
theorem t130743_ok : checkTreeNode 12 85 12 [1,6,0,11,4,10,9,8,0,2,3] [] [] t130743 = true := by
  dsimp only [t130743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166602_ok,t166603_ok,t166604_ok]
  decide +kernel
def t130742 : CertTree := (.conflictDup 1 3 6 8)
theorem t130742_ok : checkTreeNode 12 85 12 [1,6,11,0,4,10,9,8,0,2,3] [] [] t130742 = true := by
  decide +kernel
def t130741 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130741_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,9,8,0,2,3] [11] [] t130741 = true := by
  decide +kernel
def t130740 : CertTree := (.branch false t166599 [(2,t166600),(5,t166601)])
theorem t130740_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,9,8,11,2,3] [] [] t130740 = true := by
  dsimp only [t130740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166599_ok,t166600_ok,t166601_ok]
  decide +kernel
def t130739 : CertTree := (.branch false t166596 [(2,t166597),(8,t166598)])
theorem t130739_ok : checkTreeNode 12 85 12 [1,6,0,10,4,11,9,8,0,2,3] [] [] t130739 = true := by
  dsimp only [t130739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166596_ok,t166597_ok,t166598_ok]
  decide +kernel
def t130738 : CertTree := (.conflictDup 1 3 6 8)
theorem t130738_ok : checkTreeNode 12 85 12 [1,6,11,10,4,0,9,8,0,2,3] [] [] t130738 = true := by
  decide +kernel
def t130737 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130737_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,9,8,0,2,3] [11] [] t130737 = true := by
  decide +kernel
def t130736 : CertTree := (.conflictDup 5 7 7 10)
theorem t130736_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,11,8,10,2,3] [] [] t130736 = true := by
  decide +kernel
def t130735 : CertTree := (.conflictDup 3 5 8 11)
theorem t130735_ok : checkTreeNode 12 85 12 [1,6,0,11,4,9,0,8,10,2,3] [] [] t130735 = true := by
  decide +kernel
def t130734 : CertTree := (.conflictDup 0 3 7 9)
theorem t130734_ok : checkTreeNode 12 85 12 [1,6,11,0,4,9,0,8,10,2,3] [] [] t130734 = true := by
  decide +kernel
def t130733 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t130733_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,0,8,10,2,3] [11] [] t130733 = true := by
  decide +kernel
def t130732 : CertTree := (.conflictDup 4 6 8 10)
theorem t130732_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,10,8,11,2,3] [] [] t130732 = true := by
  decide +kernel
def t130731 : CertTree := (.branch false t166593 [(2,t166594),(8,t166595)])
theorem t130731_ok : checkTreeNode 12 85 12 [1,6,0,11,4,9,10,8,0,2,3] [] [] t130731 = true := by
  dsimp only [t130731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166593_ok,t166594_ok,t166595_ok]
  decide +kernel
def t130730 : CertTree := (.conflictDup 0 3 6 8)
theorem t130730_ok : checkTreeNode 12 85 12 [1,6,11,0,4,9,10,8,0,2,3] [] [] t130730 = true := by
  decide +kernel
def t130729 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130729_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,10,8,0,2,3] [11] [] t130729 = true := by
  decide +kernel
def t130728 : CertTree := (.conflictDup 4 6 8 10)
theorem t130728_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,8,11,2,3] [] [] t130728 = true := by
  decide +kernel
def t130727 : CertTree := (.branch false t166590 [(2,t166591),(8,t166592)])
theorem t130727_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,11,8,0,2,3] [] [] t130727 = true := by
  dsimp only [t130727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166590_ok,t166591_ok,t166592_ok]
  decide +kernel
def t130726 : CertTree := (.branch false t166587 [(6,t166588),(8,t166589)])
theorem t130726_ok : checkTreeNode 12 85 12 [1,6,11,10,4,9,0,8,0,2,3] [] [] t130726 = true := by
  dsimp only [t130726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166587_ok,t166588_ok,t166589_ok]
  decide +kernel
def t130725 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130725_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,8,0,2,3] [11] [] t130725 = true := by
  decide +kernel
def t130724 : CertTree := (.conflictDup 1 3 8 11)
theorem t130724_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,8,11,2,3] [] [] t130724 = true := by
  decide +kernel
def t130723 : CertTree := (.branch false t166584 [(3,t166585),(8,t166586)])
theorem t130723_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,11,8,0,2,3] [] [] t130723 = true := by
  dsimp only [t130723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166584_ok,t166585_ok,t166586_ok]
  decide +kernel
def t130722 : CertTree := (.branch false t166581 [(6,t166582),(8,t166583)])
theorem t130722_ok : checkTreeNode 12 85 12 [1,6,10,11,4,9,0,8,0,2,3] [] [] t130722 = true := by
  dsimp only [t130722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166581_ok,t166582_ok,t166583_ok]
  decide +kernel
def t130721 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130721_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,8,0,2,3] [11] [] t130721 = true := by
  decide +kernel
def t130720 : CertTree := (.advance 8 10 t166580)
theorem t130720_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,11,8,10,2,3] [] [] t130720 = true := by
  dsimp only [t130720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166580_ok]
  decide +kernel
def t130719 : CertTree := (.conflictDup 4 6 8 11)
theorem t130719_ok : checkTreeNode 12 85 12 [1,6,0,9,4,11,0,8,10,2,3] [] [] t130719 = true := by
  decide +kernel
def t130718 : CertTree := (.conflictDup 2 4 7 10)
theorem t130718_ok : checkTreeNode 12 85 12 [1,6,11,9,4,0,0,8,10,2,3] [] [] t130718 = true := by
  decide +kernel
def t130717 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t130717_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,0,8,10,2,3] [11] [] t130717 = true := by
  decide +kernel
def t130716 : CertTree := (.conflictDup 3 5 8 10)
theorem t130716_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,10,8,11,2,3] [] [] t130716 = true := by
  decide +kernel
def t130715 : CertTree := (.branch false t166577 [(2,t166578),(8,t166579)])
theorem t130715_ok : checkTreeNode 12 85 12 [1,6,0,9,4,11,10,8,0,2,3] [] [] t130715 = true := by
  dsimp only [t130715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166577_ok,t166578_ok,t166579_ok]
  decide +kernel
def t130714 : CertTree := (.conflictDup 0 3 6 8)
theorem t130714_ok : checkTreeNode 12 85 12 [1,6,11,9,4,0,10,8,0,2,3] [] [] t130714 = true := by
  decide +kernel
def t130713 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130713_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,10,8,0,2,3] [11] [] t130713 = true := by
  decide +kernel
def t130712 : CertTree := (.conflictDup 3 5 8 10)
theorem t130712_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,8,11,2,3] [] [] t130712 = true := by
  decide +kernel
def t130711 : CertTree := (.branch false t166574 [(2,t166575),(8,t166576)])
theorem t130711_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,11,8,0,2,3] [] [] t130711 = true := by
  dsimp only [t130711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166574_ok,t166575_ok,t166576_ok]
  decide +kernel
def t130710 : CertTree := (.branch false t166571 [(6,t166572),(8,t166573)])
theorem t130710_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,0,8,0,2,3] [] [] t130710 = true := by
  dsimp only [t130710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166571_ok,t166572_ok,t166573_ok]
  decide +kernel
def t130709 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130709_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,8,0,2,3] [11] [] t130709 = true := by
  decide +kernel
def t130708 : CertTree := (.conflictDup 1 3 8 11)
theorem t130708_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,0,8,11,2,3] [] [] t130708 = true := by
  decide +kernel
def t130707 : CertTree := (.conflictDup 2 4 6 8)
theorem t130707_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,11,8,0,2,3] [] [] t130707 = true := by
  decide +kernel
def t130706 : CertTree := (.branch false t166568 [(6,t166569),(8,t166570)])
theorem t130706_ok : checkTreeNode 12 85 12 [1,6,10,9,4,11,0,8,0,2,3] [] [] t130706 = true := by
  dsimp only [t130706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166568_ok,t166569_ok,t166570_ok]
  decide +kernel
def t130705 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t130705_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,0,8,0,2,3] [11] [] t130705 = true := by
  decide +kernel
def t130704 : CertTree := (.conflictDup 0 3 8 11)
theorem t130704_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,10,8,11,2,3] [] [] t130704 = true := by
  decide +kernel
def t130703 : CertTree := (.conflictDup 1 3 4 6)
theorem t130703_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,10,8,0,2,3] [] [] t130703 = true := by
  decide +kernel
def t130702 : CertTree := (.conflictDup 1 3 3 5)
theorem t130702_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,10,8,0,2,3] [] [] t130702 = true := by
  decide +kernel
def t130701 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130701_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,10,8,0,2,3] [11] [] t130701 = true := by
  decide +kernel
def t130700 : CertTree := (.conflictDup 0 3 8 11)
theorem t130700_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,8,11,2,3] [] [] t130700 = true := by
  decide +kernel
def t130699 : CertTree := (.branch false t166565 [(3,t166566),(8,t166567)])
theorem t130699_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,11,8,0,2,3] [] [] t130699 = true := by
  dsimp only [t130699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166565_ok,t166566_ok,t166567_ok]
  decide +kernel
def t130698 : CertTree := (.conflictDup 1 3 3 5)
theorem t130698_ok : checkTreeNode 12 85 12 [1,6,9,11,4,10,0,8,0,2,3] [] [] t130698 = true := by
  decide +kernel
def t130697 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130697_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,8,0,2,3] [11] [] t130697 = true := by
  decide +kernel
def t130696 : CertTree := (.conflictDup 0 3 8 11)
theorem t130696_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,0,8,11,2,3] [] [] t130696 = true := by
  decide +kernel
def t130695 : CertTree := (.conflictDup 2 4 6 8)
theorem t130695_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,11,8,0,2,3] [] [] t130695 = true := by
  decide +kernel
def t130694 : CertTree := (.conflictDup 1 3 4 6)
theorem t130694_ok : checkTreeNode 12 85 12 [1,6,9,10,4,11,0,8,0,2,3] [] [] t130694 = true := by
  decide +kernel
def t130693 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t130693_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,0,8,0,2,3] [11] [] t130693 = true := by
  decide +kernel
def t130692 : CertTree := (.branch false t166561 [(2,t166562),(3,t166563),(5,t166564)])
theorem t130692_ok : checkTreeNode 12 85 12 [1,6,0,0,4,0,8,10,9,2,3] [] [] t130692 = true := by
  dsimp only [t130692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166561_ok,t166562_ok,t166563_ok,t166564_ok]
  decide +kernel
def t130691 : CertTree := (.branch false t166557 [(3,t166558),(5,t166559),(7,t166560)])
theorem t130691_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,8,0,9,2,3] [] [] t130691 = true := by
  dsimp only [t130691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166557_ok,t166558_ok,t166559_ok,t166560_ok]
  decide +kernel
def t130690 : CertTree := (.conflictDup 4 6 8 11)
theorem t130690_ok : checkTreeNode 12 85 12 [1,6,0,0,4,11,8,9,10,2,3] [] [] t130690 = true := by
  decide +kernel
def t130689 : CertTree := (.conflictDup 3 5 8 11)
theorem t130689_ok : checkTreeNode 12 85 12 [1,6,0,11,4,0,8,9,10,2,3] [] [] t130689 = true := by
  decide +kernel
def t130688 : CertTree := (.conflictDup 1 3 6 8)
theorem t130688_ok : checkTreeNode 12 85 12 [1,6,11,0,4,0,8,9,10,2,3] [] [] t130688 = true := by
  decide +kernel
def t130687 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t130687_ok : checkTreeNode 12 85 12 [1,6,0,0,4,0,8,9,10,2,3] [11] [] t130687 = true := by
  decide +kernel
def t130686 : CertTree := (.conflictDup 4 7 7 10)
theorem t130686_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,8,9,11,2,3] [] [] t130686 = true := by
  decide +kernel
def t130685 : CertTree := (.branch false t166554 [(2,t166555),(8,t166556)])
theorem t130685_ok : checkTreeNode 12 85 12 [1,6,0,11,4,10,8,9,0,2,3] [] [] t130685 = true := by
  dsimp only [t130685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166554_ok,t166555_ok,t166556_ok]
  decide +kernel
def t130684 : CertTree := (.conflictDup 1 3 6 8)
theorem t130684_ok : checkTreeNode 12 85 12 [1,6,11,0,4,10,8,9,0,2,3] [] [] t130684 = true := by
  decide +kernel
def t130683 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130683_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,8,9,0,2,3] [11] [] t130683 = true := by
  decide +kernel
def t130682 : CertTree := (.branch false t166551 [(2,t166552),(5,t166553)])
theorem t130682_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,8,9,11,2,3] [] [] t130682 = true := by
  dsimp only [t130682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166551_ok,t166552_ok,t166553_ok]
  decide +kernel
def t130681 : CertTree := (.branch false t166548 [(2,t166549),(8,t166550)])
theorem t130681_ok : checkTreeNode 12 85 12 [1,6,0,10,4,11,8,9,0,2,3] [] [] t130681 = true := by
  dsimp only [t130681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166548_ok,t166549_ok,t166550_ok]
  decide +kernel
def t130680 : CertTree := (.conflictDup 1 3 6 8)
theorem t130680_ok : checkTreeNode 12 85 12 [1,6,11,10,4,0,8,9,0,2,3] [] [] t130680 = true := by
  decide +kernel
def t130679 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130679_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,8,9,0,2,3] [11] [] t130679 = true := by
  decide +kernel
def t130678 : CertTree := (.conflictDup 4 7 7 9)
theorem t130678_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,8,11,10,2,3] [] [] t130678 = true := by
  decide +kernel
def t130677 : CertTree := (.conflictDup 3 5 8 11)
theorem t130677_ok : checkTreeNode 12 85 12 [1,6,0,11,4,9,8,0,10,2,3] [] [] t130677 = true := by
  decide +kernel
def t130676 : CertTree := (.conflictDup 1 3 5 7)
theorem t130676_ok : checkTreeNode 12 85 12 [1,6,11,0,4,9,8,0,10,2,3] [] [] t130676 = true := by
  decide +kernel
def t130675 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t130675_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,8,0,10,2,3] [11] [] t130675 = true := by
  decide +kernel
def t130674 : CertTree := (.conflictDup 4 6 8 10)
theorem t130674_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,8,10,11,2,3] [] [] t130674 = true := by
  decide +kernel
def t130673 : CertTree := (.branch false t166545 [(2,t166546),(8,t166547)])
theorem t130673_ok : checkTreeNode 12 85 12 [1,6,0,11,4,9,8,10,0,2,3] [] [] t130673 = true := by
  dsimp only [t130673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166545_ok,t166546_ok,t166547_ok]
  decide +kernel
def t130672 : CertTree := (.conflictDup 0 3 6 8)
theorem t130672_ok : checkTreeNode 12 85 12 [1,6,11,0,4,9,8,10,0,2,3] [] [] t130672 = true := by
  decide +kernel
def t130671 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130671_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,8,10,0,2,3] [11] [] t130671 = true := by
  decide +kernel
def t130670 : CertTree := (.conflictDup 4 6 8 10)
theorem t130670_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,8,0,11,2,3] [] [] t130670 = true := by
  decide +kernel
def t130669 : CertTree := (.branch false t166542 [(2,t166543),(8,t166544)])
theorem t130669_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,8,11,0,2,3] [] [] t130669 = true := by
  dsimp only [t130669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166542_ok,t166543_ok,t166544_ok]
  decide +kernel
def t130668 : CertTree := (.conflictDup 1 3 5 7)
theorem t130668_ok : checkTreeNode 12 85 12 [1,6,11,10,4,9,8,0,0,2,3] [] [] t130668 = true := by
  decide +kernel
def t130667 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130667_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,8,0,0,2,3] [11] [] t130667 = true := by
  decide +kernel
def t130666 : CertTree := (.advance 8 10 t166541)
theorem t130666_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,8,11,10,2,3] [] [] t130666 = true := by
  dsimp only [t130666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166541_ok]
  decide +kernel
def t130665 : CertTree := (.conflictDup 4 6 8 11)
theorem t130665_ok : checkTreeNode 12 85 12 [1,6,0,9,4,11,8,0,10,2,3] [] [] t130665 = true := by
  decide +kernel
def t130664 : CertTree := (.advance 8 10 t166540)
theorem t130664_ok : checkTreeNode 12 85 12 [1,6,11,9,4,0,8,0,10,2,3] [] [] t130664 = true := by
  dsimp only [t130664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166540_ok]
  decide +kernel
def t130663 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t130663_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,8,0,10,2,3] [11] [] t130663 = true := by
  decide +kernel
def t130662 : CertTree := (.conflictDup 3 5 8 10)
theorem t130662_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,8,10,11,2,3] [] [] t130662 = true := by
  decide +kernel
def t130661 : CertTree := (.branch false t166537 [(2,t166538),(8,t166539)])
theorem t130661_ok : checkTreeNode 12 85 12 [1,6,0,9,4,11,8,10,0,2,3] [] [] t130661 = true := by
  dsimp only [t130661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166537_ok,t166538_ok,t166539_ok]
  decide +kernel
def t130660 : CertTree := (.conflictDup 0 3 6 8)
theorem t130660_ok : checkTreeNode 12 85 12 [1,6,11,9,4,0,8,10,0,2,3] [] [] t130660 = true := by
  decide +kernel
def t130659 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130659_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,8,10,0,2,3] [11] [] t130659 = true := by
  decide +kernel
def t130658 : CertTree := (.conflictDup 3 5 8 10)
theorem t130658_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,8,0,11,2,3] [] [] t130658 = true := by
  decide +kernel
def t130657 : CertTree := (.branch false t166534 [(2,t166535),(8,t166536)])
theorem t130657_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,8,11,0,2,3] [] [] t130657 = true := by
  dsimp only [t130657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166534_ok,t166535_ok,t166536_ok]
  decide +kernel
def t130656 : CertTree := (.conflictDup 0 3 5 7)
theorem t130656_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,8,0,0,2,3] [] [] t130656 = true := by
  decide +kernel
def t130655 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130655_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,8,0,0,2,3] [11] [] t130655 = true := by
  decide +kernel
def t130654 : CertTree := (.conflictDup 1 3 8 11)
theorem t130654_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,8,0,11,2,3] [] [] t130654 = true := by
  decide +kernel
def t130653 : CertTree := (.conflictDup 2 4 6 8)
theorem t130653_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,8,11,0,2,3] [] [] t130653 = true := by
  decide +kernel
def t130652 : CertTree := (.conflictDup 2 4 5 7)
theorem t130652_ok : checkTreeNode 12 85 12 [1,6,10,9,4,11,8,0,0,2,3] [] [] t130652 = true := by
  decide +kernel
def t130651 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t130651_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,8,0,0,2,3] [11] [] t130651 = true := by
  decide +kernel
def t130650 : CertTree := (.conflictDup 0 3 8 11)
theorem t130650_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,8,10,11,2,3] [] [] t130650 = true := by
  decide +kernel
def t130649 : CertTree := (.conflictDup 1 3 4 6)
theorem t130649_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,8,10,0,2,3] [] [] t130649 = true := by
  decide +kernel
def t130648 : CertTree := (.conflictDup 1 3 3 5)
theorem t130648_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,8,10,0,2,3] [] [] t130648 = true := by
  decide +kernel
def t130647 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130647_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,8,10,0,2,3] [11] [] t130647 = true := by
  decide +kernel
def t130646 : CertTree := (.conflictDup 0 3 8 11)
theorem t130646_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,8,0,11,2,3] [] [] t130646 = true := by
  decide +kernel
def t130645 : CertTree := (.branch false t166531 [(3,t166532),(8,t166533)])
theorem t130645_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,8,11,0,2,3] [] [] t130645 = true := by
  dsimp only [t130645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166531_ok,t166532_ok,t166533_ok]
  decide +kernel
def t130644 : CertTree := (.conflictDup 1 3 3 5)
theorem t130644_ok : checkTreeNode 12 85 12 [1,6,9,11,4,10,8,0,0,2,3] [] [] t130644 = true := by
  decide +kernel
def t130643 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t130643_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,8,0,0,2,3] [11] [] t130643 = true := by
  decide +kernel
def t130642 : CertTree := (.conflictDup 0 3 8 11)
theorem t130642_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,8,0,11,2,3] [] [] t130642 = true := by
  decide +kernel
def t130641 : CertTree := (.conflictDup 2 4 6 8)
theorem t130641_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,8,11,0,2,3] [] [] t130641 = true := by
  decide +kernel
def t130640 : CertTree := (.conflictDup 2 4 5 7)
theorem t130640_ok : checkTreeNode 12 85 12 [1,6,9,10,4,11,8,0,0,2,3] [] [] t130640 = true := by
  decide +kernel
def t130639 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t130639_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,8,0,0,2,3] [11] [] t130639 = true := by
  decide +kernel
def t93126 : CertTree := (.conflictDup 0 3 8 11)
theorem t93126_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,0,9,10,2,3] [] [] t93126 = true := by
  decide +kernel
def t93125 : CertTree := (.conflictDup 1 3 5 7)
theorem t93125_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,10,9,0,2,3] [] [] t93125 = true := by
  decide +kernel
def t93124 : CertTree := (.conflictDup 1 3 4 6)
theorem t93124_ok : checkTreeNode 12 85 11 [1,6,8,0,10,4,0,9,0,2,3] [] [] t93124 = true := by
  decide +kernel
def t93123 : CertTree := (.branch false t131071 [(4,t131072),(6,t131073),(8,t131074)])
theorem t93123_ok : checkTreeNode 12 85 11 [1,6,8,10,0,4,0,9,0,2,3] [] [] t93123 = true := by
  dsimp only [t93123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131071_ok,t131072_ok,t131073_ok,t131074_ok]
  decide +kernel
def t93122 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93122_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,0,9,0,2,3] [10] [] t93122 = true := by
  decide +kernel
def t93121 : CertTree := (.conflictDup 0 3 8 11)
theorem t93121_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,9,0,10,2,3] [] [] t93121 = true := by
  decide +kernel
def t93120 : CertTree := (.branch false t131067 [(3,t131068),(4,t131069),(8,t131070)])
theorem t93120_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,9,10,0,2,3] [] [] t93120 = true := by
  dsimp only [t93120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131067_ok,t131068_ok,t131069_ok,t131070_ok]
  decide +kernel
def t93119 : CertTree := (.conflictDup 1 3 4 6)
theorem t93119_ok : checkTreeNode 12 85 11 [1,6,8,0,10,4,9,0,0,2,3] [] [] t93119 = true := by
  decide +kernel
def t93118 : CertTree := (.branch false t131063 [(4,t131064),(7,t131065),(8,t131066)])
theorem t93118_ok : checkTreeNode 12 85 11 [1,6,8,10,0,4,9,0,0,2,3] [] [] t93118 = true := by
  dsimp only [t93118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131063_ok,t131064_ok,t131065_ok,t131066_ok]
  decide +kernel
def t93117 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t93117_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,9,0,0,2,3] [10] [] t93117 = true := by
  decide +kernel
def t93116 : CertTree := (.conflictDup 0 3 8 11)
theorem t93116_ok : checkTreeNode 12 85 11 [1,6,8,0,9,4,0,0,10,2,3] [] [] t93116 = true := by
  decide +kernel
def t93115 : CertTree := (.branch false t131059 [(3,t131060),(6,t131061),(8,t131062)])
theorem t93115_ok : checkTreeNode 12 85 11 [1,6,8,0,9,4,0,10,0,2,3] [] [] t93115 = true := by
  dsimp only [t93115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131059_ok,t131060_ok,t131061_ok,t131062_ok]
  decide +kernel
def t93114 : CertTree := (.conflictDup 1 3 5 7)
theorem t93114_ok : checkTreeNode 12 85 11 [1,6,8,0,9,4,10,0,0,2,3] [] [] t93114 = true := by
  decide +kernel
def t93113 : CertTree := (.branch false t131055 [(6,t131056),(7,t131057),(8,t131058)])
theorem t93113_ok : checkTreeNode 12 85 11 [1,6,8,10,9,4,0,0,0,2,3] [] [] t93113 = true := by
  dsimp only [t93113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131055_ok,t131056_ok,t131057_ok,t131058_ok]
  decide +kernel
def t93112 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t93112_ok : checkTreeNode 12 85 11 [1,6,8,0,9,4,0,0,0,2,3] [10] [] t93112 = true := by
  decide +kernel
def t93111 : CertTree := (.conflictDup 0 3 8 11)
theorem t93111_ok : checkTreeNode 12 85 11 [1,6,8,9,0,4,0,0,10,2,3] [] [] t93111 = true := by
  decide +kernel
def t93110 : CertTree := (.branch false t131051 [(4,t131052),(6,t131053),(8,t131054)])
theorem t93110_ok : checkTreeNode 12 85 11 [1,6,8,9,0,4,0,10,0,2,3] [] [] t93110 = true := by
  dsimp only [t93110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131051_ok,t131052_ok,t131053_ok,t131054_ok]
  decide +kernel
def t93109 : CertTree := (.conflictDup 1 3 5 7)
theorem t93109_ok : checkTreeNode 12 85 11 [1,6,8,9,0,4,10,0,0,2,3] [] [] t93109 = true := by
  decide +kernel
def t93108 : CertTree := (.conflictDup 1 3 4 6)
theorem t93108_ok : checkTreeNode 12 85 11 [1,6,8,9,10,4,0,0,0,2,3] [] [] t93108 = true := by
  decide +kernel
def t93107 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t93107_ok : checkTreeNode 12 85 11 [1,6,8,9,0,4,0,0,0,2,3] [10] [] t93107 = true := by
  decide +kernel
def t92879 : CertTree := (.branch false t130745 [(2,t130746),(3,t130747),(5,t130748)])
theorem t92879_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,8,10,2,3] [] [] t92879 = true := by
  dsimp only [t92879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130745_ok,t130746_ok,t130747_ok,t130748_ok]
  decide +kernel
def t92878 : CertTree := (.branch false t130741 [(2,t130742),(3,t130743),(8,t130744)])
theorem t92878_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,9,8,0,2,3] [] [] t92878 = true := by
  dsimp only [t92878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130741_ok,t130742_ok,t130743_ok,t130744_ok]
  decide +kernel
def t92877 : CertTree := (.branch false t130737 [(2,t130738),(5,t130739),(8,t130740)])
theorem t92877_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,9,8,0,2,3] [] [] t92877 = true := by
  dsimp only [t92877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130737_ok,t130738_ok,t130739_ok,t130740_ok]
  decide +kernel
def t92876 : CertTree := (.conflictDup 0 3 6 8)
theorem t92876_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,9,8,0,2,3] [] [] t92876 = true := by
  decide +kernel
def t92875 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t92875_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,8,0,2,3] [10] [] t92875 = true := by
  decide +kernel
def t92874 : CertTree := (.branch false t130733 [(2,t130734),(3,t130735),(6,t130736)])
theorem t92874_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,8,10,2,3] [] [] t92874 = true := by
  dsimp only [t92874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130733_ok,t130734_ok,t130735_ok,t130736_ok]
  decide +kernel
def t92873 : CertTree := (.branch false t130729 [(2,t130730),(3,t130731),(8,t130732)])
theorem t92873_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,10,8,0,2,3] [] [] t92873 = true := by
  dsimp only [t92873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130729_ok,t130730_ok,t130731_ok,t130732_ok]
  decide +kernel
def t92872 : CertTree := (.branch false t130725 [(2,t130726),(6,t130727),(8,t130728)])
theorem t92872_ok : checkTreeNode 12 85 11 [1,6,0,10,4,9,0,8,0,2,3] [] [] t92872 = true := by
  dsimp only [t92872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130725_ok,t130726_ok,t130727_ok,t130728_ok]
  decide +kernel
def t92871 : CertTree := (.branch false t130721 [(3,t130722),(6,t130723),(8,t130724)])
theorem t92871_ok : checkTreeNode 12 85 11 [1,6,10,0,4,9,0,8,0,2,3] [] [] t92871 = true := by
  dsimp only [t92871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130721_ok,t130722_ok,t130723_ok,t130724_ok]
  decide +kernel
def t92870 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t92870_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,8,0,2,3] [10] [] t92870 = true := by
  decide +kernel
def t92869 : CertTree := (.branch false t130717 [(2,t130718),(5,t130719),(6,t130720)])
theorem t92869_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,8,10,2,3] [] [] t92869 = true := by
  dsimp only [t92869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130717_ok,t130718_ok,t130719_ok,t130720_ok]
  decide +kernel
def t92868 : CertTree := (.branch false t130713 [(2,t130714),(5,t130715),(8,t130716)])
theorem t92868_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,10,8,0,2,3] [] [] t92868 = true := by
  dsimp only [t92868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130713_ok,t130714_ok,t130715_ok,t130716_ok]
  decide +kernel
def t92867 : CertTree := (.branch false t130709 [(2,t130710),(6,t130711),(8,t130712)])
theorem t92867_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,0,8,0,2,3] [] [] t92867 = true := by
  dsimp only [t92867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130709_ok,t130710_ok,t130711_ok,t130712_ok]
  decide +kernel
def t92866 : CertTree := (.branch false t130705 [(5,t130706),(6,t130707),(8,t130708)])
theorem t92866_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,0,8,0,2,3] [] [] t92866 = true := by
  dsimp only [t92866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130705_ok,t130706_ok,t130707_ok,t130708_ok]
  decide +kernel
def t92865 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92865_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,8,0,2,3] [10] [] t92865 = true := by
  decide +kernel
def t92864 : CertTree := (.conflictDup 1 3 8 11)
theorem t92864_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,8,10,2,3] [] [] t92864 = true := by
  decide +kernel
def t92863 : CertTree := (.branch false t130701 [(3,t130702),(5,t130703),(8,t130704)])
theorem t92863_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,10,8,0,2,3] [] [] t92863 = true := by
  dsimp only [t92863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130701_ok,t130702_ok,t130703_ok,t130704_ok]
  decide +kernel
def t92862 : CertTree := (.branch false t130697 [(3,t130698),(6,t130699),(8,t130700)])
theorem t92862_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,0,8,0,2,3] [] [] t92862 = true := by
  dsimp only [t92862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130697_ok,t130698_ok,t130699_ok,t130700_ok]
  decide +kernel
def t92861 : CertTree := (.branch false t130693 [(5,t130694),(6,t130695),(8,t130696)])
theorem t92861_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,0,8,0,2,3] [] [] t92861 = true := by
  dsimp only [t92861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130693_ok,t130694_ok,t130695_ok,t130696_ok]
  decide +kernel
def t92860 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92860_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,8,0,2,3] [10] [] t92860 = true := by
  decide +kernel
def t92859 : CertTree := (.advance 8 10 t130692)
theorem t92859_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,8,10,9,2,3] [] [] t92859 = true := by
  dsimp only [t92859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130692_ok]
  decide +kernel
def t92858 : CertTree := (.conflictDup 4 6 8 11)
theorem t92858_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,8,0,9,2,3] [] [] t92858 = true := by
  decide +kernel
def t92857 : CertTree := (.conflictDup 3 5 8 11)
theorem t92857_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,8,0,9,2,3] [] [] t92857 = true := by
  decide +kernel
def t92856 : CertTree := (.advance 8 10 t130691)
theorem t92856_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,8,0,9,2,3] [] [] t92856 = true := by
  dsimp only [t92856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130691_ok]
  decide +kernel
def t92855 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t92855_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,8,0,9,2,3] [10] [] t92855 = true := by
  decide +kernel
def t92854 : CertTree := (.branch false t130687 [(2,t130688),(3,t130689),(5,t130690)])
theorem t92854_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,8,9,10,2,3] [] [] t92854 = true := by
  dsimp only [t92854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130687_ok,t130688_ok,t130689_ok,t130690_ok]
  decide +kernel
def t92853 : CertTree := (.branch false t130683 [(2,t130684),(3,t130685),(8,t130686)])
theorem t92853_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,8,9,0,2,3] [] [] t92853 = true := by
  dsimp only [t92853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130683_ok,t130684_ok,t130685_ok,t130686_ok]
  decide +kernel
def t92852 : CertTree := (.branch false t130679 [(2,t130680),(5,t130681),(8,t130682)])
theorem t92852_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,8,9,0,2,3] [] [] t92852 = true := by
  dsimp only [t92852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130679_ok,t130680_ok,t130681_ok,t130682_ok]
  decide +kernel
def t92851 : CertTree := (.conflictDup 0 3 6 8)
theorem t92851_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,8,9,0,2,3] [] [] t92851 = true := by
  decide +kernel
def t92850 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t92850_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,8,9,0,2,3] [10] [] t92850 = true := by
  decide +kernel
def t92849 : CertTree := (.branch false t130675 [(2,t130676),(3,t130677),(7,t130678)])
theorem t92849_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,8,0,10,2,3] [] [] t92849 = true := by
  dsimp only [t92849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130675_ok,t130676_ok,t130677_ok,t130678_ok]
  decide +kernel
def t92848 : CertTree := (.branch false t130671 [(2,t130672),(3,t130673),(8,t130674)])
theorem t92848_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,8,10,0,2,3] [] [] t92848 = true := by
  dsimp only [t92848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130671_ok,t130672_ok,t130673_ok,t130674_ok]
  decide +kernel
def t92847 : CertTree := (.branch false t130667 [(2,t130668),(7,t130669),(8,t130670)])
theorem t92847_ok : checkTreeNode 12 85 11 [1,6,0,10,4,9,8,0,0,2,3] [] [] t92847 = true := by
  dsimp only [t92847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130667_ok,t130668_ok,t130669_ok,t130670_ok]
  decide +kernel
def t92846 : CertTree := (.conflictDup 0 3 5 7)
theorem t92846_ok : checkTreeNode 12 85 11 [1,6,10,0,4,9,8,0,0,2,3] [] [] t92846 = true := by
  decide +kernel
def t92845 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t92845_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,8,0,0,2,3] [10] [] t92845 = true := by
  decide +kernel
def t92844 : CertTree := (.branch false t130663 [(2,t130664),(5,t130665),(7,t130666)])
theorem t92844_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,8,0,10,2,3] [] [] t92844 = true := by
  dsimp only [t92844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130663_ok,t130664_ok,t130665_ok,t130666_ok]
  decide +kernel
def t92843 : CertTree := (.branch false t130659 [(2,t130660),(5,t130661),(8,t130662)])
theorem t92843_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,8,10,0,2,3] [] [] t92843 = true := by
  dsimp only [t92843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130659_ok,t130660_ok,t130661_ok,t130662_ok]
  decide +kernel
def t92842 : CertTree := (.branch false t130655 [(2,t130656),(7,t130657),(8,t130658)])
theorem t92842_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,8,0,0,2,3] [] [] t92842 = true := by
  dsimp only [t92842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130655_ok,t130656_ok,t130657_ok,t130658_ok]
  decide +kernel
def t92841 : CertTree := (.branch false t130651 [(5,t130652),(7,t130653),(8,t130654)])
theorem t92841_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,8,0,0,2,3] [] [] t92841 = true := by
  dsimp only [t92841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130651_ok,t130652_ok,t130653_ok,t130654_ok]
  decide +kernel
def t92840 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t92840_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,8,0,0,2,3] [10] [] t92840 = true := by
  decide +kernel
def t92839 : CertTree := (.conflictDup 1 3 8 11)
theorem t92839_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,8,0,10,2,3] [] [] t92839 = true := by
  decide +kernel
def t92838 : CertTree := (.branch false t130647 [(3,t130648),(5,t130649),(8,t130650)])
theorem t92838_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,8,10,0,2,3] [] [] t92838 = true := by
  dsimp only [t92838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130647_ok,t130648_ok,t130649_ok,t130650_ok]
  decide +kernel
def t92837 : CertTree := (.branch false t130643 [(3,t130644),(7,t130645),(8,t130646)])
theorem t92837_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,8,0,0,2,3] [] [] t92837 = true := by
  dsimp only [t92837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130643_ok,t130644_ok,t130645_ok,t130646_ok]
  decide +kernel
def t92836 : CertTree := (.branch false t130639 [(5,t130640),(7,t130641),(8,t130642)])
theorem t92836_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,8,0,0,2,3] [] [] t92836 = true := by
  dsimp only [t92836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130639_ok,t130640_ok,t130641_ok,t130642_ok]
  decide +kernel
def t92835 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92835_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,8,0,0,2,3] [10] [] t92835 = true := by
  decide +kernel
def t56506 : CertTree := (.conflictDup 1 3 8 11)
theorem t56506_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,0,0,9,2,3] [] [] t56506 = true := by
  decide +kernel
def t56505 : CertTree := (.branch false t93122 [(3,t93123),(4,t93124),(6,t93125),(8,t93126)])
theorem t56505_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,0,9,0,2,3] [] [] t56505 = true := by
  dsimp only [t56505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93122_ok,t93123_ok,t93124_ok,t93125_ok,t93126_ok]
  decide +kernel
def t56504 : CertTree := (.branch false t93117 [(3,t93118),(4,t93119),(7,t93120),(8,t93121)])
theorem t56504_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,9,0,0,2,3] [] [] t56504 = true := by
  dsimp only [t56504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93117_ok,t93118_ok,t93119_ok,t93120_ok,t93121_ok]
  decide +kernel
def t56503 : CertTree := (.branch false t93112 [(3,t93113),(6,t93114),(7,t93115),(8,t93116)])
theorem t56503_ok : checkTreeNode 12 85 10 [1,6,8,0,9,4,0,0,0,2,3] [] [] t56503 = true := by
  dsimp only [t56503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93112_ok,t93113_ok,t93114_ok,t93115_ok,t93116_ok]
  decide +kernel
def t56502 : CertTree := (.branch false t93107 [(4,t93108),(6,t93109),(7,t93110),(8,t93111)])
theorem t56502_ok : checkTreeNode 12 85 10 [1,6,8,9,0,4,0,0,0,2,3] [] [] t56502 = true := by
  dsimp only [t56502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93107_ok,t93108_ok,t93109_ok,t93110_ok,t93111_ok]
  decide +kernel
def t56501 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t56501_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,0,0,0,2,3] [9] [] t56501 = true := by
  decide +kernel
def t56275 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t56275_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,8,9,2,3] [] [] t56275 = true := by
  decide +kernel
def t56274 : CertTree := (.branch false t92875 [(2,t92876),(3,t92877),(5,t92878),(8,t92879)])
theorem t56274_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,9,8,0,2,3] [] [] t56274 = true := by
  dsimp only [t56274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92875_ok,t92876_ok,t92877_ok,t92878_ok,t92879_ok]
  decide +kernel
def t56273 : CertTree := (.branch false t92870 [(2,t92871),(3,t92872),(6,t92873),(8,t92874)])
theorem t56273_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,0,8,0,2,3] [] [] t56273 = true := by
  dsimp only [t56273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92870_ok,t92871_ok,t92872_ok,t92873_ok,t92874_ok]
  decide +kernel
def t56272 : CertTree := (.branch false t92865 [(2,t92866),(5,t92867),(6,t92868),(8,t92869)])
theorem t56272_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,0,8,0,2,3] [] [] t56272 = true := by
  dsimp only [t56272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92865_ok,t92866_ok,t92867_ok,t92868_ok,t92869_ok]
  decide +kernel
def t56271 : CertTree := (.branch false t92860 [(3,t92861),(5,t92862),(6,t92863),(8,t92864)])
theorem t56271_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,0,8,0,2,3] [] [] t56271 = true := by
  dsimp only [t56271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92860_ok,t92861_ok,t92862_ok,t92863_ok,t92864_ok]
  decide +kernel
def t56270 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t56270_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,8,0,2,3] [9] [] t56270 = true := by
  decide +kernel
def t56269 : CertTree := (.branch false t92855 [(2,t92856),(3,t92857),(5,t92858),(7,t92859)])
theorem t56269_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,8,0,9,2,3] [] [] t56269 = true := by
  dsimp only [t56269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92855_ok,t92856_ok,t92857_ok,t92858_ok,t92859_ok]
  decide +kernel
def t56268 : CertTree := (.branch false t92850 [(2,t92851),(3,t92852),(5,t92853),(8,t92854)])
theorem t56268_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,8,9,0,2,3] [] [] t56268 = true := by
  dsimp only [t56268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92850_ok,t92851_ok,t92852_ok,t92853_ok,t92854_ok]
  decide +kernel
def t56267 : CertTree := (.branch false t92845 [(2,t92846),(3,t92847),(7,t92848),(8,t92849)])
theorem t56267_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,8,0,0,2,3] [] [] t56267 = true := by
  dsimp only [t56267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92845_ok,t92846_ok,t92847_ok,t92848_ok,t92849_ok]
  decide +kernel
def t56266 : CertTree := (.branch false t92840 [(2,t92841),(5,t92842),(7,t92843),(8,t92844)])
theorem t56266_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,8,0,0,2,3] [] [] t56266 = true := by
  dsimp only [t56266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92840_ok,t92841_ok,t92842_ok,t92843_ok,t92844_ok]
  decide +kernel
def t56265 : CertTree := (.branch false t92835 [(3,t92836),(5,t92837),(7,t92838),(8,t92839)])
theorem t56265_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,8,0,0,2,3] [] [] t56265 = true := by
  dsimp only [t56265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92835_ok,t92836_ok,t92837_ok,t92838_ok,t92839_ok]
  decide +kernel
def t56264 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t56264_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,8,0,0,2,3] [9] [] t56264 = true := by
  decide +kernel
def t30227 : CertTree := (.branch false t56501 [(3,t56502),(4,t56503),(6,t56504),(7,t56505),(8,t56506)])
theorem t30227_ok : checkTreeNode 12 85 9 [1,6,8,0,0,4,0,0,0,2,3] [] [] t30227 = true := by
  dsimp only [t30227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56501_ok,t56502_ok,t56503_ok,t56504_ok,t56505_ok,t56506_ok]
  decide +kernel
def t30226 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t30226_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,0,0,0,2,3] [8] [] t30226 = true := by
  decide +kernel
def t30098 : CertTree := (.dual 1 [(1,p 0x44f18c61218c6)] [])
theorem t30098_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,0,8,2,3] [] [] t30098 = true := by
  decide +kernel
def t30097 : CertTree := (.branch false t56270 [(2,t56271),(3,t56272),(5,t56273),(6,t56274),(8,t56275)])
theorem t30097_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,8,0,2,3] [] [] t30097 = true := by
  dsimp only [t30097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56270_ok,t56271_ok,t56272_ok,t56273_ok,t56274_ok,t56275_ok]
  decide +kernel
def t30096 : CertTree := (.branch false t56264 [(2,t56265),(3,t56266),(5,t56267),(7,t56268),(8,t56269)])
theorem t30096_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,8,0,0,2,3] [] [] t30096 = true := by
  dsimp only [t30096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56264_ok,t56265_ok,t56266_ok,t56267_ok,t56268_ok,t56269_ok]
  decide +kernel
end Pure12L85
