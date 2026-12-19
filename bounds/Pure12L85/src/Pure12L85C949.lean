import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209071 : CertTree := (.conflictDup 1 4 8 10)
theorem t209071_ok : checkTreeNode 12 85 16 [1,3,9,8,11,14,10,6,15,5,2] [] [] t209071 = true := by
  decide +kernel
def t209070 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209070_ok : checkTreeNode 12 85 16 [1,3,9,8,11,14,10,6,0,5,2] [15] [] t209070 = true := by
  decide +kernel
def t204669 : CertTree := (.conflictDup 5 7 8 11)
theorem t204669_ok : checkTreeNode 12 85 15 [1,3,9,0,8,11,10,6,14,5,2] [] [] t204669 = true := by
  decide +kernel
def t204668 : CertTree := (.conflictDup 0 4 5 8)
theorem t204668_ok : checkTreeNode 12 85 15 [1,3,9,14,8,11,10,6,0,5,2] [] [] t204668 = true := by
  decide +kernel
def t204667 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204667_ok : checkTreeNode 12 85 15 [1,3,9,0,8,11,10,6,0,5,2] [14] [] t204667 = true := by
  decide +kernel
def t204666 : CertTree := (.conflictDup 3 5 8 10)
theorem t204666_ok : checkTreeNode 12 85 15 [1,3,9,11,8,0,10,6,14,5,2] [] [] t204666 = true := by
  decide +kernel
def t204665 : CertTree := (.conflictDup 0 4 5 7)
theorem t204665_ok : checkTreeNode 12 85 15 [1,3,9,11,8,14,10,6,0,5,2] [] [] t204665 = true := by
  decide +kernel
def t204664 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204664_ok : checkTreeNode 12 85 15 [1,3,9,11,8,0,10,6,0,5,2] [14] [] t204664 = true := by
  decide +kernel
def t204663 : CertTree := (.conflictDup 5 7 8 11)
theorem t204663_ok : checkTreeNode 12 85 15 [1,3,9,0,8,10,11,6,14,5,2] [] [] t204663 = true := by
  decide +kernel
def t204662 : CertTree := (.conflictDup 0 4 5 8)
theorem t204662_ok : checkTreeNode 12 85 15 [1,3,9,14,8,10,11,6,0,5,2] [] [] t204662 = true := by
  decide +kernel
def t204661 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204661_ok : checkTreeNode 12 85 15 [1,3,9,0,8,10,11,6,0,5,2] [14] [] t204661 = true := by
  decide +kernel
def t204660 : CertTree := (.conflictDup 3 5 8 10)
theorem t204660_ok : checkTreeNode 12 85 15 [1,3,9,11,8,10,0,6,14,5,2] [] [] t204660 = true := by
  decide +kernel
def t204659 : CertTree := (.conflictDup 2 4 6 8)
theorem t204659_ok : checkTreeNode 12 85 15 [1,3,9,11,8,10,14,6,0,5,2] [] [] t204659 = true := by
  decide +kernel
def t204658 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204658_ok : checkTreeNode 12 85 15 [1,3,9,11,8,10,0,6,0,5,2] [14] [] t204658 = true := by
  decide +kernel
def t204657 : CertTree := (.conflictDup 2 4 8 10)
theorem t204657_ok : checkTreeNode 12 85 15 [1,3,9,10,8,0,11,6,14,5,2] [] [] t204657 = true := by
  decide +kernel
def t204656 : CertTree := (.conflictDup 0 5 5 8)
theorem t204656_ok : checkTreeNode 12 85 15 [1,3,9,10,8,14,11,6,0,5,2] [] [] t204656 = true := by
  decide +kernel
def t204655 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204655_ok : checkTreeNode 12 85 15 [1,3,9,10,8,0,11,6,0,5,2] [14] [] t204655 = true := by
  decide +kernel
def t204654 : CertTree := (.conflictDup 0 4 8 11)
theorem t204654_ok : checkTreeNode 12 85 15 [1,3,9,8,11,0,10,6,14,5,2] [] [] t204654 = true := by
  decide +kernel
def t204653 : CertTree := (.branch false t209070 [(8,t209071)])
theorem t204653_ok : checkTreeNode 12 85 15 [1,3,9,8,11,14,10,6,0,5,2] [] [] t204653 = true := by
  dsimp only [t204653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209070_ok,t209071_ok]
  decide +kernel
def t204652 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204652_ok : checkTreeNode 12 85 15 [1,3,9,8,11,0,10,6,0,5,2] [14] [] t204652 = true := by
  decide +kernel
def t204651 : CertTree := (.conflictDup 0 3 7 9)
theorem t204651_ok : checkTreeNode 12 85 15 [1,3,14,12,9,11,6,10,8,5,2] [] [] t204651 = true := by
  decide +kernel
def t204650 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204650_ok : checkTreeNode 12 85 15 [1,3,0,12,9,11,6,10,8,5,2] [14] [] t204650 = true := by
  decide +kernel
def t204649 : CertTree := (.conflictDup 1 4 7 11)
theorem t204649_ok : checkTreeNode 12 85 15 [1,3,14,9,12,10,6,11,8,5,2] [] [] t204649 = true := by
  decide +kernel
def t204648 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204648_ok : checkTreeNode 12 85 15 [1,3,0,9,12,10,6,11,8,5,2] [14] [] t204648 = true := by
  decide +kernel
def t193577 : CertTree := (.branch false t204667 [(3,t204668),(8,t204669)])
theorem t193577_ok : checkTreeNode 12 85 14 [1,3,9,0,8,11,10,6,0,5,2] [] [] t193577 = true := by
  dsimp only [t193577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204667_ok,t204668_ok,t204669_ok]
  decide +kernel
def t193576 : CertTree := (.branch false t204664 [(5,t204665),(8,t204666)])
theorem t193576_ok : checkTreeNode 12 85 14 [1,3,9,11,8,0,10,6,0,5,2] [] [] t193576 = true := by
  dsimp only [t193576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204664_ok,t204665_ok,t204666_ok]
  decide +kernel
def t193575 : CertTree := (.branch false t204661 [(3,t204662),(8,t204663)])
theorem t193575_ok : checkTreeNode 12 85 14 [1,3,9,0,8,10,11,6,0,5,2] [] [] t193575 = true := by
  dsimp only [t193575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204661_ok,t204662_ok,t204663_ok]
  decide +kernel
def t193574 : CertTree := (.branch false t204658 [(6,t204659),(8,t204660)])
theorem t193574_ok : checkTreeNode 12 85 14 [1,3,9,11,8,10,0,6,0,5,2] [] [] t193574 = true := by
  dsimp only [t193574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204658_ok,t204659_ok,t204660_ok]
  decide +kernel
def t193573 : CertTree := (.branch false t204655 [(5,t204656),(8,t204657)])
theorem t193573_ok : checkTreeNode 12 85 14 [1,3,9,10,8,0,11,6,0,5,2] [] [] t193573 = true := by
  dsimp only [t193573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204655_ok,t204656_ok,t204657_ok]
  decide +kernel
def t193572 : CertTree := (.branch false t204652 [(5,t204653),(8,t204654)])
theorem t193572_ok : checkTreeNode 12 85 14 [1,3,9,8,11,0,10,6,0,5,2] [] [] t193572 = true := by
  dsimp only [t193572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204652_ok,t204653_ok,t204654_ok]
  decide +kernel
def t193571 : CertTree := (.branch false t204650 [(2,t204651)])
theorem t193571_ok : checkTreeNode 12 85 14 [1,3,0,12,9,11,6,10,8,5,2] [] [] t193571 = true := by
  dsimp only [t193571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204650_ok,t204651_ok]
  decide +kernel
def t193570 : CertTree := (.branch false t204648 [(2,t204649)])
theorem t193570_ok : checkTreeNode 12 85 14 [1,3,0,9,12,10,6,11,8,5,2] [] [] t193570 = true := by
  dsimp only [t193570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204648_ok,t204649_ok]
  decide +kernel
def t171332 : CertTree := (.conflictDup 5 7 7 11)
theorem t171332_ok : checkTreeNode 12 85 13 [1,3,0,11,8,10,12,6,9,5,2] [] [] t171332 = true := by
  decide +kernel
def t171331 : CertTree := (.conflictDup 0 3 8 11)
theorem t171331_ok : checkTreeNode 12 85 13 [1,3,12,11,8,10,0,6,9,5,2] [] [] t171331 = true := by
  decide +kernel
def t171330 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171330_ok : checkTreeNode 12 85 13 [1,3,0,11,8,10,0,6,9,5,2] [12] [] t171330 = true := by
  decide +kernel
def t171329 : CertTree := (.conflictDup 4 6 7 10)
theorem t171329_ok : checkTreeNode 12 85 13 [1,3,0,10,8,12,11,6,9,5,2] [] [] t171329 = true := by
  decide +kernel
def t171328 : CertTree := (.conflictDup 0 3 8 11)
theorem t171328_ok : checkTreeNode 12 85 13 [1,3,12,10,8,0,11,6,9,5,2] [] [] t171328 = true := by
  decide +kernel
def t171327 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171327_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,11,6,9,5,2] [12] [] t171327 = true := by
  decide +kernel
def t171326 : CertTree := (.conflictDup 3 5 6 8)
theorem t171326_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,12,6,9,5,2] [] [] t171326 = true := by
  decide +kernel
def t171325 : CertTree := (.conflictDup 0 3 8 11)
theorem t171325_ok : checkTreeNode 12 85 13 [1,3,12,10,8,11,0,6,9,5,2] [] [] t171325 = true := by
  decide +kernel
def t171324 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171324_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,0,6,9,5,2] [12] [] t171324 = true := by
  decide +kernel
def t171323 : CertTree := (.conflictDup 4 6 8 11)
theorem t171323_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,9,6,12,5,2] [] [] t171323 = true := by
  decide +kernel
def t171322 : CertTree := (.conflictDup 1 3 6 8)
theorem t171322_ok : checkTreeNode 12 85 13 [1,3,12,10,8,11,9,6,0,5,2] [] [] t171322 = true := by
  decide +kernel
def t171321 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171321_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,9,6,0,5,2] [12] [] t171321 = true := by
  decide +kernel
def t171320 : CertTree := (.conflictDup 4 6 8 11)
theorem t171320_ok : checkTreeNode 12 85 13 [1,3,10,0,8,11,9,6,12,5,2] [] [] t171320 = true := by
  decide +kernel
def t171319 : CertTree := (.conflictDup 0 4 5 8)
theorem t171319_ok : checkTreeNode 12 85 13 [1,3,10,12,8,11,9,6,0,5,2] [] [] t171319 = true := by
  decide +kernel
def t171318 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t171318_ok : checkTreeNode 12 85 13 [1,3,10,0,8,11,9,6,0,5,2] [12] [] t171318 = true := by
  decide +kernel
def t171317 : CertTree := (.conflictDup 3 5 8 11)
theorem t171317_ok : checkTreeNode 12 85 13 [1,3,10,11,8,0,9,6,12,5,2] [] [] t171317 = true := by
  decide +kernel
def t171316 : CertTree := (.conflictDup 2 4 5 7)
theorem t171316_ok : checkTreeNode 12 85 13 [1,3,10,11,8,12,9,6,0,5,2] [] [] t171316 = true := by
  decide +kernel
def t171315 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171315_ok : checkTreeNode 12 85 13 [1,3,10,11,8,0,9,6,0,5,2] [12] [] t171315 = true := by
  decide +kernel
def t171314 : CertTree := (.conflictDup 5 7 8 11)
theorem t171314_ok : checkTreeNode 12 85 13 [1,3,11,0,8,9,10,6,12,5,2] [] [] t171314 = true := by
  decide +kernel
def t171313 : CertTree := (.conflictDup 0 4 4 7)
theorem t171313_ok : checkTreeNode 12 85 13 [1,3,11,12,8,9,10,6,0,5,2] [] [] t171313 = true := by
  decide +kernel
def t171312 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t171312_ok : checkTreeNode 12 85 13 [1,3,11,0,8,9,10,6,0,5,2] [12] [] t171312 = true := by
  decide +kernel
def t171311 : CertTree := (.conflictDup 4 6 8 10)
theorem t171311_ok : checkTreeNode 12 85 13 [1,3,11,10,8,9,0,6,12,5,2] [] [] t171311 = true := by
  decide +kernel
def t171310 : CertTree := (.conflictDup 3 5 6 8)
theorem t171310_ok : checkTreeNode 12 85 13 [1,3,11,10,8,9,12,6,0,5,2] [] [] t171310 = true := by
  decide +kernel
def t171309 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171309_ok : checkTreeNode 12 85 13 [1,3,11,10,8,9,0,6,0,5,2] [12] [] t171309 = true := by
  decide +kernel
def t171308 : CertTree := (.conflictDup 3 5 8 11)
theorem t171308_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,0,6,12,5,2] [] [] t171308 = true := by
  decide +kernel
def t171307 : CertTree := (.conflictDup 2 4 5 7)
theorem t171307_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,12,6,0,5,2] [] [] t171307 = true := by
  decide +kernel
def t171306 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171306_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,0,6,0,5,2] [12] [] t171306 = true := by
  decide +kernel
def t171305 : CertTree := (.conflictDup 4 6 8 11)
theorem t171305_ok : checkTreeNode 12 85 13 [1,3,0,9,8,11,10,6,12,5,2] [] [] t171305 = true := by
  decide +kernel
def t171304 : CertTree := (.conflictDup 0 3 6 8)
theorem t171304_ok : checkTreeNode 12 85 13 [1,3,12,9,8,11,10,6,0,5,2] [] [] t171304 = true := by
  decide +kernel
def t171303 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171303_ok : checkTreeNode 12 85 13 [1,3,0,9,8,11,10,6,0,5,2] [12] [] t171303 = true := by
  decide +kernel
def t171302 : CertTree := (.conflictDup 3 5 8 10)
theorem t171302_ok : checkTreeNode 12 85 13 [1,3,11,9,8,0,10,6,12,5,2] [] [] t171302 = true := by
  decide +kernel
def t171301 : CertTree := (.conflictDup 2 5 5 8)
theorem t171301_ok : checkTreeNode 12 85 13 [1,3,11,9,8,12,10,6,0,5,2] [] [] t171301 = true := by
  decide +kernel
def t171300 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171300_ok : checkTreeNode 12 85 13 [1,3,11,9,8,0,10,6,0,5,2] [12] [] t171300 = true := by
  decide +kernel
def t171299 : CertTree := (.conflictDup 3 5 8 10)
theorem t171299_ok : checkTreeNode 12 85 13 [1,3,11,9,8,10,0,6,12,5,2] [] [] t171299 = true := by
  decide +kernel
def t171298 : CertTree := (.conflictDup 4 6 6 8)
theorem t171298_ok : checkTreeNode 12 85 13 [1,3,11,9,8,10,12,6,0,5,2] [] [] t171298 = true := by
  decide +kernel
def t171297 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171297_ok : checkTreeNode 12 85 13 [1,3,11,9,8,10,0,6,0,5,2] [12] [] t171297 = true := by
  decide +kernel
def t171296 : CertTree := (.advance 0 3 t193577)
theorem t171296_ok : checkTreeNode 12 85 13 [1,3,9,0,8,11,10,6,0,5,2] [] [] t171296 = true := by
  dsimp only [t171296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193577_ok]
  decide +kernel
def t171295 : CertTree := (.advance 0 3 t193576)
theorem t171295_ok : checkTreeNode 12 85 13 [1,3,9,11,8,0,10,6,0,5,2] [] [] t171295 = true := by
  dsimp only [t171295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193576_ok]
  decide +kernel
def t171294 : CertTree := (.advance 0 3 t193575)
theorem t171294_ok : checkTreeNode 12 85 13 [1,3,9,0,8,10,11,6,0,5,2] [] [] t171294 = true := by
  dsimp only [t171294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193575_ok]
  decide +kernel
def t171293 : CertTree := (.advance 0 3 t193574)
theorem t171293_ok : checkTreeNode 12 85 13 [1,3,9,11,8,10,0,6,0,5,2] [] [] t171293 = true := by
  dsimp only [t171293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193574_ok]
  decide +kernel
def t171292 : CertTree := (.advance 0 3 t193573)
theorem t171292_ok : checkTreeNode 12 85 13 [1,3,9,10,8,0,11,6,0,5,2] [] [] t171292 = true := by
  dsimp only [t171292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193573_ok]
  decide +kernel
def t171291 : CertTree := (.conflictDup 4 6 7 11)
theorem t171291_ok : checkTreeNode 12 85 13 [1,3,0,8,12,10,11,6,9,5,2] [] [] t171291 = true := by
  decide +kernel
def t171290 : CertTree := (.conflictDup 0 3 8 11)
theorem t171290_ok : checkTreeNode 12 85 13 [1,3,12,8,0,10,11,6,9,5,2] [] [] t171290 = true := by
  decide +kernel
def t171289 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171289_ok : checkTreeNode 12 85 13 [1,3,0,8,0,10,11,6,9,5,2] [12] [] t171289 = true := by
  decide +kernel
def t171288 : CertTree := (.conflictDup 5 7 7 11)
theorem t171288_ok : checkTreeNode 12 85 13 [1,3,0,8,11,10,12,6,9,5,2] [] [] t171288 = true := by
  decide +kernel
def t171287 : CertTree := (.conflictDup 0 3 8 11)
theorem t171287_ok : checkTreeNode 12 85 13 [1,3,12,8,11,10,0,6,9,5,2] [] [] t171287 = true := by
  decide +kernel
def t171286 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171286_ok : checkTreeNode 12 85 13 [1,3,0,8,11,10,0,6,9,5,2] [12] [] t171286 = true := by
  decide +kernel
def t171285 : CertTree := (.conflictDup 4 6 7 11)
theorem t171285_ok : checkTreeNode 12 85 13 [1,3,0,8,10,12,11,6,9,5,2] [] [] t171285 = true := by
  decide +kernel
def t171284 : CertTree := (.conflictDup 0 3 8 11)
theorem t171284_ok : checkTreeNode 12 85 13 [1,3,12,8,10,0,11,6,9,5,2] [] [] t171284 = true := by
  decide +kernel
def t171283 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171283_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,11,6,9,5,2] [12] [] t171283 = true := by
  decide +kernel
def t171282 : CertTree := (.conflictDup 3 5 6 8)
theorem t171282_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,12,6,9,5,2] [] [] t171282 = true := by
  decide +kernel
def t171281 : CertTree := (.conflictDup 0 3 8 11)
theorem t171281_ok : checkTreeNode 12 85 13 [1,3,12,8,10,11,0,6,9,5,2] [] [] t171281 = true := by
  decide +kernel
def t171280 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171280_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,0,6,9,5,2] [12] [] t171280 = true := by
  decide +kernel
def t171279 : CertTree := (.conflictDup 4 6 7 10)
theorem t171279_ok : checkTreeNode 12 85 13 [1,3,0,8,12,10,9,6,11,5,2] [] [] t171279 = true := by
  decide +kernel
def t171278 : CertTree := (.conflictDup 0 3 8 10)
theorem t171278_ok : checkTreeNode 12 85 13 [1,3,12,8,0,10,9,6,11,5,2] [] [] t171278 = true := by
  decide +kernel
def t171277 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171277_ok : checkTreeNode 12 85 13 [1,3,0,8,0,10,9,6,11,5,2] [12] [] t171277 = true := by
  decide +kernel
def t171276 : CertTree := (.conflictDup 3 5 7 9)
theorem t171276_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,9,6,12,5,2] [] [] t171276 = true := by
  decide +kernel
def t171275 : CertTree := (.conflictDup 1 3 6 8)
theorem t171275_ok : checkTreeNode 12 85 13 [1,3,12,8,10,11,9,6,0,5,2] [] [] t171275 = true := by
  decide +kernel
def t171274 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171274_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,9,6,0,5,2] [12] [] t171274 = true := by
  decide +kernel
def t171273 : CertTree := (.conflictDup 2 4 7 9)
theorem t171273_ok : checkTreeNode 12 85 13 [1,3,10,8,0,11,9,6,12,5,2] [] [] t171273 = true := by
  decide +kernel
def t171272 : CertTree := (.conflictDup 3 5 5 7)
theorem t171272_ok : checkTreeNode 12 85 13 [1,3,10,8,12,11,9,6,0,5,2] [] [] t171272 = true := by
  decide +kernel
def t171271 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t171271_ok : checkTreeNode 12 85 13 [1,3,10,8,0,11,9,6,0,5,2] [12] [] t171271 = true := by
  decide +kernel
def t171270 : CertTree := (.conflictDup 3 5 8 11)
theorem t171270_ok : checkTreeNode 12 85 13 [1,3,10,8,11,0,9,6,12,5,2] [] [] t171270 = true := by
  decide +kernel
def t171269 : CertTree := (.conflictDup 1 4 5 7)
theorem t171269_ok : checkTreeNode 12 85 13 [1,3,10,8,11,12,9,6,0,5,2] [] [] t171269 = true := by
  decide +kernel
def t171268 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171268_ok : checkTreeNode 12 85 13 [1,3,10,8,11,0,9,6,0,5,2] [12] [] t171268 = true := by
  decide +kernel
def t171267 : CertTree := (.conflictDup 5 7 7 10)
theorem t171267_ok : checkTreeNode 12 85 13 [1,3,0,8,11,9,12,6,10,5,2] [] [] t171267 = true := by
  decide +kernel
def t171266 : CertTree := (.conflictDup 1 3 8 10)
theorem t171266_ok : checkTreeNode 12 85 13 [1,3,12,8,11,9,0,6,10,5,2] [] [] t171266 = true := by
  decide +kernel
def t171265 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171265_ok : checkTreeNode 12 85 13 [1,3,0,8,11,9,0,6,10,5,2] [12] [] t171265 = true := by
  decide +kernel
def t171264 : CertTree := (.conflictDup 4 6 8 11)
theorem t171264_ok : checkTreeNode 12 85 13 [1,3,0,8,10,9,11,6,12,5,2] [] [] t171264 = true := by
  decide +kernel
def t171263 : CertTree := (.conflictDup 2 4 5 7)
theorem t171263_ok : checkTreeNode 12 85 13 [1,3,12,8,10,9,11,6,0,5,2] [] [] t171263 = true := by
  decide +kernel
def t171262 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171262_ok : checkTreeNode 12 85 13 [1,3,0,8,10,9,11,6,0,5,2] [12] [] t171262 = true := by
  decide +kernel
def t171261 : CertTree := (.conflictDup 6 8 8 10)
theorem t171261_ok : checkTreeNode 12 85 13 [1,3,10,8,0,9,11,6,12,5,2] [] [] t171261 = true := by
  decide +kernel
def t171260 : CertTree := (.conflictDup 3 5 5 7)
theorem t171260_ok : checkTreeNode 12 85 13 [1,3,10,8,12,9,11,6,0,5,2] [] [] t171260 = true := by
  decide +kernel
def t171259 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t171259_ok : checkTreeNode 12 85 13 [1,3,10,8,0,9,11,6,0,5,2] [12] [] t171259 = true := by
  decide +kernel
def t171258 : CertTree := (.conflictDup 3 5 8 11)
theorem t171258_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,0,6,12,5,2] [] [] t171258 = true := by
  decide +kernel
def t171257 : CertTree := (.conflictDup 2 4 6 8)
theorem t171257_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,12,6,0,5,2] [] [] t171257 = true := by
  decide +kernel
def t171256 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171256_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,0,6,0,5,2] [12] [] t171256 = true := by
  decide +kernel
def t171255 : CertTree := (.conflictDup 3 5 8 10)
theorem t171255_ok : checkTreeNode 12 85 13 [1,3,0,8,9,11,10,6,12,5,2] [] [] t171255 = true := by
  decide +kernel
def t171254 : CertTree := (.conflictDup 0 3 6 8)
theorem t171254_ok : checkTreeNode 12 85 13 [1,3,12,8,9,11,10,6,0,5,2] [] [] t171254 = true := by
  decide +kernel
def t171253 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171253_ok : checkTreeNode 12 85 13 [1,3,0,8,9,11,10,6,0,5,2] [12] [] t171253 = true := by
  decide +kernel
def t171252 : CertTree := (.conflictDup 2 4 8 11)
theorem t171252_ok : checkTreeNode 12 85 13 [1,3,11,8,9,0,10,6,12,5,2] [] [] t171252 = true := by
  decide +kernel
def t171251 : CertTree := (.conflictDup 2 5 5 8)
theorem t171251_ok : checkTreeNode 12 85 13 [1,3,11,8,9,12,10,6,0,5,2] [] [] t171251 = true := by
  decide +kernel
def t171250 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171250_ok : checkTreeNode 12 85 13 [1,3,11,8,9,0,10,6,0,5,2] [12] [] t171250 = true := by
  decide +kernel
def t171249 : CertTree := (.conflictDup 3 5 8 10)
theorem t171249_ok : checkTreeNode 12 85 13 [1,3,10,8,9,11,0,6,12,5,2] [] [] t171249 = true := by
  decide +kernel
def t171248 : CertTree := (.conflictDup 2 4 6 8)
theorem t171248_ok : checkTreeNode 12 85 13 [1,3,10,8,9,11,12,6,0,5,2] [] [] t171248 = true := by
  decide +kernel
def t171247 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171247_ok : checkTreeNode 12 85 13 [1,3,10,8,9,11,0,6,0,5,2] [12] [] t171247 = true := by
  decide +kernel
def t171246 : CertTree := (.advance 0 3 t193572)
theorem t171246_ok : checkTreeNode 12 85 13 [1,3,9,8,11,0,10,6,0,5,2] [] [] t171246 = true := by
  dsimp only [t171246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193572_ok]
  decide +kernel
def t171245 : CertTree := (.advance 8 10 t193571)
theorem t171245_ok : checkTreeNode 12 85 13 [1,3,0,12,9,11,6,10,8,5,2] [] [] t171245 = true := by
  dsimp only [t171245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193571_ok]
  decide +kernel
def t171244 : CertTree := (.conflictDup 1 3 8 11)
theorem t171244_ok : checkTreeNode 12 85 13 [1,3,12,0,9,11,6,10,8,5,2] [] [] t171244 = true := by
  decide +kernel
def t171243 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171243_ok : checkTreeNode 12 85 13 [1,3,0,0,9,11,6,10,8,5,2] [12] [] t171243 = true := by
  decide +kernel
def t171242 : CertTree := (.conflictDup 5 7 7 9)
theorem t171242_ok : checkTreeNode 12 85 13 [1,3,0,11,9,12,6,10,8,5,2] [] [] t171242 = true := by
  decide +kernel
def t171241 : CertTree := (.conflictDup 1 3 8 11)
theorem t171241_ok : checkTreeNode 12 85 13 [1,3,12,11,9,0,6,10,8,5,2] [] [] t171241 = true := by
  decide +kernel
def t171240 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171240_ok : checkTreeNode 12 85 13 [1,3,0,11,9,0,6,10,8,5,2] [12] [] t171240 = true := by
  decide +kernel
def t171239 : CertTree := (.conflictDup 4 7 7 10)
theorem t171239_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,6,12,8,5,2] [] [] t171239 = true := by
  decide +kernel
def t171238 : CertTree := (.conflictDup 1 3 8 11)
theorem t171238_ok : checkTreeNode 12 85 13 [1,3,12,11,9,10,6,0,8,5,2] [] [] t171238 = true := by
  decide +kernel
def t171237 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171237_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,6,0,8,5,2] [12] [] t171237 = true := by
  decide +kernel
def t171236 : CertTree := (.conflictDup 4 6 7 9)
theorem t171236_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,6,12,8,5,2] [] [] t171236 = true := by
  decide +kernel
def t171235 : CertTree := (.conflictDup 1 3 8 11)
theorem t171235_ok : checkTreeNode 12 85 13 [1,3,12,10,9,11,6,0,8,5,2] [] [] t171235 = true := by
  decide +kernel
def t171234 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171234_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,6,0,8,5,2] [12] [] t171234 = true := by
  decide +kernel
def t171233 : CertTree := (.conflictDup 4 6 7 10)
theorem t171233_ok : checkTreeNode 12 85 13 [1,3,0,9,12,11,6,10,8,5,2] [] [] t171233 = true := by
  decide +kernel
def t171232 : CertTree := (.conflictDup 1 3 8 11)
theorem t171232_ok : checkTreeNode 12 85 13 [1,3,12,9,0,11,6,10,8,5,2] [] [] t171232 = true := by
  decide +kernel
def t171231 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171231_ok : checkTreeNode 12 85 13 [1,3,0,9,0,11,6,10,8,5,2] [12] [] t171231 = true := by
  decide +kernel
def t171230 : CertTree := (.conflictDup 4 6 7 10)
theorem t171230_ok : checkTreeNode 12 85 13 [1,3,0,9,11,12,6,10,8,5,2] [] [] t171230 = true := by
  decide +kernel
def t171229 : CertTree := (.conflictDup 1 3 8 11)
theorem t171229_ok : checkTreeNode 12 85 13 [1,3,12,9,11,0,6,10,8,5,2] [] [] t171229 = true := by
  decide +kernel
def t171228 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171228_ok : checkTreeNode 12 85 13 [1,3,0,9,11,0,6,10,8,5,2] [12] [] t171228 = true := by
  decide +kernel
def t171227 : CertTree := (.advance 8 10 t193570)
theorem t171227_ok : checkTreeNode 12 85 13 [1,3,0,9,12,10,6,11,8,5,2] [] [] t171227 = true := by
  dsimp only [t171227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193570_ok]
  decide +kernel
def t171226 : CertTree := (.conflictDup 1 3 8 11)
theorem t171226_ok : checkTreeNode 12 85 13 [1,3,12,9,0,10,6,11,8,5,2] [] [] t171226 = true := by
  decide +kernel
def t171225 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171225_ok : checkTreeNode 12 85 13 [1,3,0,9,0,10,6,11,8,5,2] [12] [] t171225 = true := by
  decide +kernel
def t171224 : CertTree := (.conflictDup 4 7 7 11)
theorem t171224_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,6,12,8,5,2] [] [] t171224 = true := by
  decide +kernel
def t171223 : CertTree := (.conflictDup 1 3 8 11)
theorem t171223_ok : checkTreeNode 12 85 13 [1,3,12,9,11,10,6,0,8,5,2] [] [] t171223 = true := by
  decide +kernel
def t171222 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171222_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,6,0,8,5,2] [12] [] t171222 = true := by
  decide +kernel
def t171221 : CertTree := (.conflictDup 4 7 7 11)
theorem t171221_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,6,12,8,5,2] [] [] t171221 = true := by
  decide +kernel
def t171220 : CertTree := (.conflictDup 1 3 8 11)
theorem t171220_ok : checkTreeNode 12 85 13 [1,3,12,9,10,11,6,0,8,5,2] [] [] t171220 = true := by
  decide +kernel
def t171219 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171219_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,6,0,8,5,2] [12] [] t171219 = true := by
  decide +kernel
def t136452 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t136452_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,11,6,9,5,2] [] [] t136452 = true := by
  decide +kernel
def t136451 : CertTree := (.branch false t171330 [(2,t171331),(6,t171332)])
theorem t136451_ok : checkTreeNode 12 85 12 [1,3,0,11,8,10,0,6,9,5,2] [] [] t136451 = true := by
  dsimp only [t136451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171330_ok,t171331_ok,t171332_ok]
  decide +kernel
def t136450 : CertTree := (.conflictDup 1 3 8 10)
theorem t136450_ok : checkTreeNode 12 85 12 [1,3,11,0,8,10,0,6,9,5,2] [] [] t136450 = true := by
  decide +kernel
def t136449 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136449_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,0,6,9,5,2] [11] [] t136449 = true := by
  decide +kernel
def t136448 : CertTree := (.branch false t171327 [(2,t171328),(5,t171329)])
theorem t136448_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,11,6,9,5,2] [] [] t136448 = true := by
  dsimp only [t136448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171327_ok,t171328_ok,t171329_ok]
  decide +kernel
def t136447 : CertTree := (.branch false t171324 [(2,t171325),(6,t171326)])
theorem t136447_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,0,6,9,5,2] [] [] t136447 = true := by
  dsimp only [t136447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171324_ok,t171325_ok,t171326_ok]
  decide +kernel
def t136446 : CertTree := (.conflictDup 1 3 8 10)
theorem t136446_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,0,6,9,5,2] [] [] t136446 = true := by
  decide +kernel
def t136445 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136445_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,0,6,9,5,2] [11] [] t136445 = true := by
  decide +kernel
def t136444 : CertTree := (.conflictDup 4 6 8 11)
theorem t136444_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,9,6,11,5,2] [] [] t136444 = true := by
  decide +kernel
def t136443 : CertTree := (.conflictDup 3 5 5 7)
theorem t136443_ok : checkTreeNode 12 85 12 [1,3,0,11,8,10,9,6,0,5,2] [] [] t136443 = true := by
  decide +kernel
def t136442 : CertTree := (.conflictDup 0 3 6 8)
theorem t136442_ok : checkTreeNode 12 85 12 [1,3,11,0,8,10,9,6,0,5,2] [] [] t136442 = true := by
  decide +kernel
def t136441 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136441_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,9,6,0,5,2] [11] [] t136441 = true := by
  decide +kernel
def t136440 : CertTree := (.conflictDup 3 5 8 11)
theorem t136440_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,9,6,11,5,2] [] [] t136440 = true := by
  decide +kernel
def t136439 : CertTree := (.branch false t171321 [(2,t171322),(8,t171323)])
theorem t136439_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,9,6,0,5,2] [] [] t136439 = true := by
  dsimp only [t136439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171321_ok,t171322_ok,t171323_ok]
  decide +kernel
def t136438 : CertTree := (.conflictDup 0 3 6 8)
theorem t136438_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,9,6,0,5,2] [] [] t136438 = true := by
  decide +kernel
def t136437 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136437_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,9,6,0,5,2] [11] [] t136437 = true := by
  decide +kernel
def t136436 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(2,p 0x63182108)] [])
theorem t136436_ok : checkTreeNode 12 85 12 [1,3,10,0,8,0,9,6,11,5,2] [] [] t136436 = true := by
  decide +kernel
def t136435 : CertTree := (.branch false t171318 [(3,t171319),(8,t171320)])
theorem t136435_ok : checkTreeNode 12 85 12 [1,3,10,0,8,11,9,6,0,5,2] [] [] t136435 = true := by
  dsimp only [t136435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171318_ok,t171319_ok,t171320_ok]
  decide +kernel
def t136434 : CertTree := (.branch false t171315 [(5,t171316),(8,t171317)])
theorem t136434_ok : checkTreeNode 12 85 12 [1,3,10,11,8,0,9,6,0,5,2] [] [] t136434 = true := by
  dsimp only [t136434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171315_ok,t171316_ok,t171317_ok]
  decide +kernel
def t136433 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t136433_ok : checkTreeNode 12 85 12 [1,3,10,0,8,0,9,6,0,5,2] [11] [] t136433 = true := by
  decide +kernel
def t136432 : CertTree := (.conflictDup 6 8 8 10)
theorem t136432_ok : checkTreeNode 12 85 12 [1,3,0,0,8,9,10,6,11,5,2] [] [] t136432 = true := by
  decide +kernel
def t136431 : CertTree := (.conflictDup 3 5 5 7)
theorem t136431_ok : checkTreeNode 12 85 12 [1,3,0,11,8,9,10,6,0,5,2] [] [] t136431 = true := by
  decide +kernel
def t136430 : CertTree := (.branch false t171312 [(3,t171313),(8,t171314)])
theorem t136430_ok : checkTreeNode 12 85 12 [1,3,11,0,8,9,10,6,0,5,2] [] [] t136430 = true := by
  dsimp only [t136430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171312_ok,t171313_ok,t171314_ok]
  decide +kernel
def t136429 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136429_ok : checkTreeNode 12 85 12 [1,3,0,0,8,9,10,6,0,5,2] [11] [] t136429 = true := by
  decide +kernel
def t136428 : CertTree := (.conflictDup 3 5 8 11)
theorem t136428_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,0,6,11,5,2] [] [] t136428 = true := by
  decide +kernel
def t136427 : CertTree := (.conflictDup 4 6 6 8)
theorem t136427_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,11,6,0,5,2] [] [] t136427 = true := by
  decide +kernel
def t136426 : CertTree := (.branch false t171309 [(6,t171310),(8,t171311)])
theorem t136426_ok : checkTreeNode 12 85 12 [1,3,11,10,8,9,0,6,0,5,2] [] [] t136426 = true := by
  dsimp only [t136426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171309_ok,t171310_ok,t171311_ok]
  decide +kernel
def t136425 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136425_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,0,6,0,5,2] [11] [] t136425 = true := by
  decide +kernel
def t136424 : CertTree := (.conflictDup 4 6 7 9)
theorem t136424_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,0,6,11,5,2] [] [] t136424 = true := by
  decide +kernel
def t136423 : CertTree := (.conflictDup 4 6 6 8)
theorem t136423_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,11,6,0,5,2] [] [] t136423 = true := by
  decide +kernel
def t136422 : CertTree := (.branch false t171306 [(6,t171307),(8,t171308)])
theorem t136422_ok : checkTreeNode 12 85 12 [1,3,10,11,8,9,0,6,0,5,2] [] [] t136422 = true := by
  dsimp only [t136422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171306_ok,t171307_ok,t171308_ok]
  decide +kernel
def t136421 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136421_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,0,6,0,5,2] [11] [] t136421 = true := by
  decide +kernel
def t136420 : CertTree := (.conflictDup 6 8 8 10)
theorem t136420_ok : checkTreeNode 12 85 12 [1,3,0,9,8,0,10,6,11,5,2] [] [] t136420 = true := by
  decide +kernel
def t136419 : CertTree := (.branch false t171303 [(2,t171304),(8,t171305)])
theorem t136419_ok : checkTreeNode 12 85 12 [1,3,0,9,8,11,10,6,0,5,2] [] [] t136419 = true := by
  dsimp only [t136419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171303_ok,t171304_ok,t171305_ok]
  decide +kernel
def t136418 : CertTree := (.branch false t171300 [(5,t171301),(8,t171302)])
theorem t136418_ok : checkTreeNode 12 85 12 [1,3,11,9,8,0,10,6,0,5,2] [] [] t136418 = true := by
  dsimp only [t136418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171300_ok,t171301_ok,t171302_ok]
  decide +kernel
def t136417 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136417_ok : checkTreeNode 12 85 12 [1,3,0,9,8,0,10,6,0,5,2] [11] [] t136417 = true := by
  decide +kernel
def t136416 : CertTree := (.conflictDup 4 6 8 11)
theorem t136416_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,0,6,11,5,2] [] [] t136416 = true := by
  decide +kernel
def t136415 : CertTree := (.conflictDup 3 5 6 8)
theorem t136415_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,11,6,0,5,2] [] [] t136415 = true := by
  decide +kernel
def t136414 : CertTree := (.branch false t171297 [(6,t171298),(8,t171299)])
theorem t136414_ok : checkTreeNode 12 85 12 [1,3,11,9,8,10,0,6,0,5,2] [] [] t136414 = true := by
  dsimp only [t136414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171297_ok,t171298_ok,t171299_ok]
  decide +kernel
def t136413 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136413_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,0,6,0,5,2] [11] [] t136413 = true := by
  decide +kernel
def t136412 : CertTree := (.conflictDup 1 4 7 10)
theorem t136412_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,0,6,11,5,2] [] [] t136412 = true := by
  decide +kernel
def t136411 : CertTree := (.conflictDup 3 5 6 8)
theorem t136411_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,11,6,0,5,2] [] [] t136411 = true := by
  decide +kernel
def t136410 : CertTree := (.conflictDup 2 4 4 6)
theorem t136410_ok : checkTreeNode 12 85 12 [1,3,10,9,8,11,0,6,0,5,2] [] [] t136410 = true := by
  decide +kernel
def t136409 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t136409_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,0,6,0,5,2] [11] [] t136409 = true := by
  decide +kernel
def t136408 : CertTree := (.conflictDup 6 8 8 10)
theorem t136408_ok : checkTreeNode 12 85 12 [1,3,9,0,8,0,10,6,11,5,2] [] [] t136408 = true := by
  decide +kernel
def t136407 : CertTree := (.advance 1 3 t171296)
theorem t136407_ok : checkTreeNode 12 85 12 [1,3,9,0,8,11,10,6,0,5,2] [] [] t136407 = true := by
  dsimp only [t136407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171296_ok]
  decide +kernel
def t136406 : CertTree := (.advance 1 3 t171295)
theorem t136406_ok : checkTreeNode 12 85 12 [1,3,9,11,8,0,10,6,0,5,2] [] [] t136406 = true := by
  dsimp only [t136406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171295_ok]
  decide +kernel
def t136405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t136405_ok : checkTreeNode 12 85 12 [1,3,9,0,8,0,10,6,0,5,2] [11] [] t136405 = true := by
  decide +kernel
def t136404 : CertTree := (.conflictDup 4 6 8 11)
theorem t136404_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,0,6,11,5,2] [] [] t136404 = true := by
  decide +kernel
def t136403 : CertTree := (.advance 1 3 t171294)
theorem t136403_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,11,6,0,5,2] [] [] t136403 = true := by
  dsimp only [t136403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171294_ok]
  decide +kernel
def t136402 : CertTree := (.advance 1 3 t171293)
theorem t136402_ok : checkTreeNode 12 85 12 [1,3,9,11,8,10,0,6,0,5,2] [] [] t136402 = true := by
  dsimp only [t136402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171293_ok]
  decide +kernel
def t136401 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136401_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,0,6,0,5,2] [11] [] t136401 = true := by
  decide +kernel
def t136400 : CertTree := (.conflictDup 3 5 8 11)
theorem t136400_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,0,6,11,5,2] [] [] t136400 = true := by
  decide +kernel
def t136399 : CertTree := (.advance 1 3 t171292)
theorem t136399_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,11,6,0,5,2] [] [] t136399 = true := by
  dsimp only [t136399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171292_ok]
  decide +kernel
def t136398 : CertTree := (.conflictDup 2 4 4 6)
theorem t136398_ok : checkTreeNode 12 85 12 [1,3,9,10,8,11,0,6,0,5,2] [] [] t136398 = true := by
  decide +kernel
def t136397 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t136397_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,0,6,0,5,2] [11] [] t136397 = true := by
  decide +kernel
def t136396 : CertTree := (.branch false t171289 [(2,t171290),(4,t171291)])
theorem t136396_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,11,6,9,5,2] [] [] t136396 = true := by
  dsimp only [t136396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171289_ok,t171290_ok,t171291_ok]
  decide +kernel
def t136395 : CertTree := (.branch false t171286 [(2,t171287),(6,t171288)])
theorem t136395_ok : checkTreeNode 12 85 12 [1,3,0,8,11,10,0,6,9,5,2] [] [] t136395 = true := by
  dsimp only [t136395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171286_ok,t171287_ok,t171288_ok]
  decide +kernel
def t136394 : CertTree := (.conflictDup 1 3 8 10)
theorem t136394_ok : checkTreeNode 12 85 12 [1,3,11,8,0,10,0,6,9,5,2] [] [] t136394 = true := by
  decide +kernel
def t136393 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136393_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,0,6,9,5,2] [11] [] t136393 = true := by
  decide +kernel
def t136392 : CertTree := (.branch false t171283 [(2,t171284),(5,t171285)])
theorem t136392_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,11,6,9,5,2] [] [] t136392 = true := by
  dsimp only [t136392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171283_ok,t171284_ok,t171285_ok]
  decide +kernel
def t136391 : CertTree := (.branch false t171280 [(2,t171281),(6,t171282)])
theorem t136391_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,0,6,9,5,2] [] [] t136391 = true := by
  dsimp only [t136391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171280_ok,t171281_ok,t171282_ok]
  decide +kernel
def t136390 : CertTree := (.conflictDup 1 3 8 10)
theorem t136390_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,0,6,9,5,2] [] [] t136390 = true := by
  decide +kernel
def t136389 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136389_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,0,6,9,5,2] [11] [] t136389 = true := by
  decide +kernel
def t136388 : CertTree := (.branch false t171277 [(2,t171278),(4,t171279)])
theorem t136388_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,9,6,11,5,2] [] [] t136388 = true := by
  dsimp only [t136388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171277_ok,t171278_ok,t171279_ok]
  decide +kernel
def t136387 : CertTree := (.conflictDup 3 5 5 7)
theorem t136387_ok : checkTreeNode 12 85 12 [1,3,0,8,11,10,9,6,0,5,2] [] [] t136387 = true := by
  decide +kernel
def t136386 : CertTree := (.conflictDup 0 3 6 8)
theorem t136386_ok : checkTreeNode 12 85 12 [1,3,11,8,0,10,9,6,0,5,2] [] [] t136386 = true := by
  decide +kernel
def t136385 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136385_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,9,6,0,5,2] [11] [] t136385 = true := by
  decide +kernel
def t136384 : CertTree := (.conflictDup 3 5 8 11)
theorem t136384_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,9,6,11,5,2] [] [] t136384 = true := by
  decide +kernel
def t136383 : CertTree := (.branch false t171274 [(2,t171275),(8,t171276)])
theorem t136383_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,9,6,0,5,2] [] [] t136383 = true := by
  dsimp only [t136383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171274_ok,t171275_ok,t171276_ok]
  decide +kernel
def t136382 : CertTree := (.conflictDup 0 3 6 8)
theorem t136382_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,9,6,0,5,2] [] [] t136382 = true := by
  decide +kernel
def t136381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136381_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,9,6,0,5,2] [11] [] t136381 = true := by
  decide +kernel
def t136380 : CertTree := (.conflictDup 2 4 8 11)
theorem t136380_ok : checkTreeNode 12 85 12 [1,3,10,8,0,0,9,6,11,5,2] [] [] t136380 = true := by
  decide +kernel
def t136379 : CertTree := (.branch false t171271 [(4,t171272),(8,t171273)])
theorem t136379_ok : checkTreeNode 12 85 12 [1,3,10,8,0,11,9,6,0,5,2] [] [] t136379 = true := by
  dsimp only [t136379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171271_ok,t171272_ok,t171273_ok]
  decide +kernel
def t136378 : CertTree := (.branch false t171268 [(5,t171269),(8,t171270)])
theorem t136378_ok : checkTreeNode 12 85 12 [1,3,10,8,11,0,9,6,0,5,2] [] [] t136378 = true := by
  dsimp only [t136378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171268_ok,t171269_ok,t171270_ok]
  decide +kernel
def t136377 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t136377_ok : checkTreeNode 12 85 12 [1,3,10,8,0,0,9,6,0,5,2] [11] [] t136377 = true := by
  decide +kernel
def t136376 : CertTree := (.conflictDup 6 8 8 11)
theorem t136376_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,11,6,10,5,2] [] [] t136376 = true := by
  decide +kernel
def t136375 : CertTree := (.branch false t171265 [(2,t171266),(6,t171267)])
theorem t136375_ok : checkTreeNode 12 85 12 [1,3,0,8,11,9,0,6,10,5,2] [] [] t136375 = true := by
  dsimp only [t136375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171265_ok,t171266_ok,t171267_ok]
  decide +kernel
def t136374 : CertTree := (.conflictDup 0 3 8 10)
theorem t136374_ok : checkTreeNode 12 85 12 [1,3,11,8,0,9,0,6,10,5,2] [] [] t136374 = true := by
  decide +kernel
def t136373 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136373_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,0,6,10,5,2] [11] [] t136373 = true := by
  decide +kernel
def t136372 : CertTree := (.conflictDup 6 8 8 10)
theorem t136372_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,10,6,11,5,2] [] [] t136372 = true := by
  decide +kernel
def t136371 : CertTree := (.conflictDup 3 5 5 7)
theorem t136371_ok : checkTreeNode 12 85 12 [1,3,0,8,11,9,10,6,0,5,2] [] [] t136371 = true := by
  decide +kernel
def t136370 : CertTree := (.conflictDup 2 4 5 7)
theorem t136370_ok : checkTreeNode 12 85 12 [1,3,11,8,0,9,10,6,0,5,2] [] [] t136370 = true := by
  decide +kernel
def t136369 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136369_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,10,6,0,5,2] [11] [] t136369 = true := by
  decide +kernel
def t136368 : CertTree := (.conflictDup 3 5 8 11)
theorem t136368_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,0,6,11,5,2] [] [] t136368 = true := by
  decide +kernel
def t136367 : CertTree := (.branch false t171262 [(2,t171263),(8,t171264)])
theorem t136367_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,11,6,0,5,2] [] [] t136367 = true := by
  dsimp only [t136367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171262_ok,t171263_ok,t171264_ok]
  decide +kernel
def t136366 : CertTree := (.conflictDup 2 4 4 6)
theorem t136366_ok : checkTreeNode 12 85 12 [1,3,11,8,10,9,0,6,0,5,2] [] [] t136366 = true := by
  decide +kernel
def t136365 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136365_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,0,6,0,5,2] [11] [] t136365 = true := by
  decide +kernel
def t136364 : CertTree := (.conflictDup 2 4 8 11)
theorem t136364_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,0,6,11,5,2] [] [] t136364 = true := by
  decide +kernel
def t136363 : CertTree := (.branch false t171259 [(4,t171260),(8,t171261)])
theorem t136363_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,11,6,0,5,2] [] [] t136363 = true := by
  dsimp only [t136363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171259_ok,t171260_ok,t171261_ok]
  decide +kernel
def t136362 : CertTree := (.branch false t171256 [(6,t171257),(8,t171258)])
theorem t136362_ok : checkTreeNode 12 85 12 [1,3,10,8,11,9,0,6,0,5,2] [] [] t136362 = true := by
  dsimp only [t136362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171256_ok,t171257_ok,t171258_ok]
  decide +kernel
def t136361 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t136361_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,0,6,0,5,2] [11] [] t136361 = true := by
  decide +kernel
def t136360 : CertTree := (.conflictDup 6 8 8 10)
theorem t136360_ok : checkTreeNode 12 85 12 [1,3,0,8,9,0,10,6,11,5,2] [] [] t136360 = true := by
  decide +kernel
def t136359 : CertTree := (.branch false t171253 [(2,t171254),(8,t171255)])
theorem t136359_ok : checkTreeNode 12 85 12 [1,3,0,8,9,11,10,6,0,5,2] [] [] t136359 = true := by
  dsimp only [t136359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171253_ok,t171254_ok,t171255_ok]
  decide +kernel
def t136358 : CertTree := (.branch false t171250 [(5,t171251),(8,t171252)])
theorem t136358_ok : checkTreeNode 12 85 12 [1,3,11,8,9,0,10,6,0,5,2] [] [] t136358 = true := by
  dsimp only [t136358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171250_ok,t171251_ok,t171252_ok]
  decide +kernel
def t136357 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136357_ok : checkTreeNode 12 85 12 [1,3,0,8,9,0,10,6,0,5,2] [11] [] t136357 = true := by
  decide +kernel
def t136356 : CertTree := (.conflictDup 3 5 7 9)
theorem t136356_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,0,6,11,5,2] [] [] t136356 = true := by
  decide +kernel
def t136355 : CertTree := (.conflictDup 3 5 6 8)
theorem t136355_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,11,6,0,5,2] [] [] t136355 = true := by
  decide +kernel
def t136354 : CertTree := (.conflictDup 2 4 4 6)
theorem t136354_ok : checkTreeNode 12 85 12 [1,3,11,8,9,10,0,6,0,5,2] [] [] t136354 = true := by
  decide +kernel
def t136353 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136353_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,0,6,0,5,2] [11] [] t136353 = true := by
  decide +kernel
def t136352 : CertTree := (.conflictDup 2 4 8 11)
theorem t136352_ok : checkTreeNode 12 85 12 [1,3,10,8,9,0,0,6,11,5,2] [] [] t136352 = true := by
  decide +kernel
def t136351 : CertTree := (.conflictDup 3 5 6 8)
theorem t136351_ok : checkTreeNode 12 85 12 [1,3,10,8,9,0,11,6,0,5,2] [] [] t136351 = true := by
  decide +kernel
def t136350 : CertTree := (.branch false t171247 [(6,t171248),(8,t171249)])
theorem t136350_ok : checkTreeNode 12 85 12 [1,3,10,8,9,11,0,6,0,5,2] [] [] t136350 = true := by
  dsimp only [t136350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171247_ok,t171248_ok,t171249_ok]
  decide +kernel
def t136349 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t136349_ok : checkTreeNode 12 85 12 [1,3,10,8,9,0,0,6,0,5,2] [11] [] t136349 = true := by
  decide +kernel
def t136348 : CertTree := (.conflictDup 6 8 8 10)
theorem t136348_ok : checkTreeNode 12 85 12 [1,3,9,8,0,0,10,6,11,5,2] [] [] t136348 = true := by
  decide +kernel
def t136347 : CertTree := (.conflictDup 0 4 5 7)
theorem t136347_ok : checkTreeNode 12 85 12 [1,3,9,8,0,11,10,6,0,5,2] [] [] t136347 = true := by
  decide +kernel
def t136346 : CertTree := (.advance 1 3 t171246)
theorem t136346_ok : checkTreeNode 12 85 12 [1,3,9,8,11,0,10,6,0,5,2] [] [] t136346 = true := by
  dsimp only [t136346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171246_ok]
  decide +kernel
def t136345 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t136345_ok : checkTreeNode 12 85 12 [1,3,9,8,0,0,10,6,0,5,2] [11] [] t136345 = true := by
  decide +kernel
def t136344 : CertTree := (.conflictDup 2 4 7 9)
theorem t136344_ok : checkTreeNode 12 85 12 [1,3,9,8,0,10,0,6,11,5,2] [] [] t136344 = true := by
  decide +kernel
def t136343 : CertTree := (.conflictDup 2 4 6 8)
theorem t136343_ok : checkTreeNode 12 85 12 [1,3,9,8,0,10,11,6,0,5,2] [] [] t136343 = true := by
  decide +kernel
def t136342 : CertTree := (.conflictDup 0 4 4 6)
theorem t136342_ok : checkTreeNode 12 85 12 [1,3,9,8,11,10,0,6,0,5,2] [] [] t136342 = true := by
  decide +kernel
def t136341 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t136341_ok : checkTreeNode 12 85 12 [1,3,9,8,0,10,0,6,0,5,2] [11] [] t136341 = true := by
  decide +kernel
def t136340 : CertTree := (.conflictDup 3 5 8 11)
theorem t136340_ok : checkTreeNode 12 85 12 [1,3,9,8,10,0,0,6,11,5,2] [] [] t136340 = true := by
  decide +kernel
def t136339 : CertTree := (.conflictDup 2 4 6 8)
theorem t136339_ok : checkTreeNode 12 85 12 [1,3,9,8,10,0,11,6,0,5,2] [] [] t136339 = true := by
  decide +kernel
def t136338 : CertTree := (.conflictDup 0 4 4 6)
theorem t136338_ok : checkTreeNode 12 85 12 [1,3,9,8,10,11,0,6,0,5,2] [] [] t136338 = true := by
  decide +kernel
def t136337 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t136337_ok : checkTreeNode 12 85 12 [1,3,9,8,10,0,0,6,0,5,2] [11] [] t136337 = true := by
  decide +kernel
def t136336 : CertTree := (.branch false t171243 [(2,t171244),(3,t171245)])
theorem t136336_ok : checkTreeNode 12 85 12 [1,3,0,0,9,11,6,10,8,5,2] [] [] t136336 = true := by
  dsimp only [t136336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171243_ok,t171244_ok,t171245_ok]
  decide +kernel
def t136335 : CertTree := (.branch false t171240 [(2,t171241),(5,t171242)])
theorem t136335_ok : checkTreeNode 12 85 12 [1,3,0,11,9,0,6,10,8,5,2] [] [] t136335 = true := by
  dsimp only [t136335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171240_ok,t171241_ok,t171242_ok]
  decide +kernel
def t136334 : CertTree := (.conflictDup 0 3 8 11)
theorem t136334_ok : checkTreeNode 12 85 12 [1,3,11,0,9,0,6,10,8,5,2] [] [] t136334 = true := by
  decide +kernel
def t136333 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136333_ok : checkTreeNode 12 85 12 [1,3,0,0,9,0,6,10,8,5,2] [11] [] t136333 = true := by
  decide +kernel
def t136332 : CertTree := (.conflictDup 4 6 7 9)
theorem t136332_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,6,11,8,5,2] [] [] t136332 = true := by
  decide +kernel
def t136331 : CertTree := (.branch false t171237 [(2,t171238),(7,t171239)])
theorem t136331_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,6,0,8,5,2] [] [] t136331 = true := by
  dsimp only [t136331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171237_ok,t171238_ok,t171239_ok]
  decide +kernel
def t136330 : CertTree := (.conflictDup 0 3 8 11)
theorem t136330_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,6,0,8,5,2] [] [] t136330 = true := by
  decide +kernel
def t136329 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t136329_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,6,0,8,5,2] [11] [] t136329 = true := by
  decide +kernel
def t136328 : CertTree := (.conflictDup 3 5 7 9)
theorem t136328_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,6,11,8,5,2] [] [] t136328 = true := by
  decide +kernel
def t136327 : CertTree := (.branch false t171234 [(2,t171235),(7,t171236)])
theorem t136327_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,6,0,8,5,2] [] [] t136327 = true := by
  dsimp only [t136327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171234_ok,t171235_ok,t171236_ok]
  decide +kernel
def t136326 : CertTree := (.conflictDup 0 3 8 11)
theorem t136326_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,6,0,8,5,2] [] [] t136326 = true := by
  decide +kernel
def t136325 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t136325_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,6,0,8,5,2] [11] [] t136325 = true := by
  decide +kernel
def t136324 : CertTree := (.branch false t171231 [(2,t171232),(4,t171233)])
theorem t136324_ok : checkTreeNode 12 85 12 [1,3,0,9,0,11,6,10,8,5,2] [] [] t136324 = true := by
  dsimp only [t136324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171231_ok,t171232_ok,t171233_ok]
  decide +kernel
def t136323 : CertTree := (.branch false t171228 [(2,t171229),(5,t171230)])
theorem t136323_ok : checkTreeNode 12 85 12 [1,3,0,9,11,0,6,10,8,5,2] [] [] t136323 = true := by
  dsimp only [t136323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171228_ok,t171229_ok,t171230_ok]
  decide +kernel
def t136322 : CertTree := (.conflictDup 0 3 8 11)
theorem t136322_ok : checkTreeNode 12 85 12 [1,3,11,9,0,0,6,10,8,5,2] [] [] t136322 = true := by
  decide +kernel
def t136321 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136321_ok : checkTreeNode 12 85 12 [1,3,0,9,0,0,6,10,8,5,2] [11] [] t136321 = true := by
  decide +kernel
def t136320 : CertTree := (.branch false t171225 [(2,t171226),(4,t171227)])
theorem t136320_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,6,11,8,5,2] [] [] t136320 = true := by
  dsimp only [t136320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171225_ok,t171226_ok,t171227_ok]
  decide +kernel
def t136319 : CertTree := (.branch false t171222 [(2,t171223),(7,t171224)])
theorem t136319_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,6,0,8,5,2] [] [] t136319 = true := by
  dsimp only [t136319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171222_ok,t171223_ok,t171224_ok]
  decide +kernel
def t136318 : CertTree := (.conflictDup 0 3 8 11)
theorem t136318_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,6,0,8,5,2] [] [] t136318 = true := by
  decide +kernel
def t136317 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t136317_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,6,0,8,5,2] [11] [] t136317 = true := by
  decide +kernel
def t136316 : CertTree := (.conflictDup 3 5 7 9)
theorem t136316_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,6,11,8,5,2] [] [] t136316 = true := by
  decide +kernel
def t136315 : CertTree := (.branch false t171219 [(2,t171220),(7,t171221)])
theorem t136315_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,6,0,8,5,2] [] [] t136315 = true := by
  dsimp only [t136315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171219_ok,t171220_ok,t171221_ok]
  decide +kernel
def t136314 : CertTree := (.conflictDup 0 3 8 11)
theorem t136314_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,6,0,8,5,2] [] [] t136314 = true := by
  decide +kernel
def t136313 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t136313_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,6,0,8,5,2] [11] [] t136313 = true := by
  decide +kernel
def t97918 : CertTree := (.conflictDup 6 8 8 11)
theorem t97918_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,10,6,9,5,2] [] [] t97918 = true := by
  decide +kernel
def t97917 : CertTree := (.branch false t136449 [(2,t136450),(3,t136451),(6,t136452)])
theorem t97917_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,0,6,9,5,2] [] [] t97917 = true := by
  dsimp only [t97917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136449_ok,t136450_ok,t136451_ok,t136452_ok]
  decide +kernel
def t97916 : CertTree := (.branch false t136445 [(2,t136446),(5,t136447),(6,t136448)])
theorem t97916_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,0,6,9,5,2] [] [] t97916 = true := by
  dsimp only [t97916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136445_ok,t136446_ok,t136447_ok,t136448_ok]
  decide +kernel
def t97915 : CertTree := (.conflictDup 0 3 8 10)
theorem t97915_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,0,6,9,5,2] [] [] t97915 = true := by
  decide +kernel
def t97914 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t97914_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,0,6,9,5,2] [10] [] t97914 = true := by
  decide +kernel
def t97913 : CertTree := (.conflictDup 6 8 8 10)
theorem t97913_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,9,6,10,5,2] [] [] t97913 = true := by
  decide +kernel
def t97912 : CertTree := (.branch false t136441 [(2,t136442),(3,t136443),(8,t136444)])
theorem t97912_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,9,6,0,5,2] [] [] t97912 = true := by
  dsimp only [t97912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136441_ok,t136442_ok,t136443_ok,t136444_ok]
  decide +kernel
def t97911 : CertTree := (.branch false t136437 [(2,t136438),(5,t136439),(8,t136440)])
theorem t97911_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,9,6,0,5,2] [] [] t97911 = true := by
  dsimp only [t97911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136437_ok,t136438_ok,t136439_ok,t136440_ok]
  decide +kernel
def t97910 : CertTree := (.branch false t136433 [(3,t136434),(5,t136435),(8,t136436)])
theorem t97910_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,9,6,0,5,2] [] [] t97910 = true := by
  dsimp only [t97910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136433_ok,t136434_ok,t136435_ok,t136436_ok]
  decide +kernel
def t97909 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97909_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,9,6,0,5,2] [10] [] t97909 = true := by
  decide +kernel
def t97908 : CertTree := (.conflictDup 4 6 8 11)
theorem t97908_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,0,6,10,5,2] [] [] t97908 = true := by
  decide +kernel
def t97907 : CertTree := (.branch false t136429 [(2,t136430),(3,t136431),(8,t136432)])
theorem t97907_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,10,6,0,5,2] [] [] t97907 = true := by
  dsimp only [t97907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136429_ok,t136430_ok,t136431_ok,t136432_ok]
  decide +kernel
def t97906 : CertTree := (.branch false t136425 [(2,t136426),(6,t136427),(8,t136428)])
theorem t97906_ok : checkTreeNode 12 85 11 [1,3,0,10,8,9,0,6,0,5,2] [] [] t97906 = true := by
  dsimp only [t97906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136425_ok,t136426_ok,t136427_ok,t136428_ok]
  decide +kernel
def t97905 : CertTree := (.branch false t136421 [(3,t136422),(6,t136423),(8,t136424)])
theorem t97905_ok : checkTreeNode 12 85 11 [1,3,10,0,8,9,0,6,0,5,2] [] [] t97905 = true := by
  dsimp only [t97905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136421_ok,t136422_ok,t136423_ok,t136424_ok]
  decide +kernel
def t97904 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97904_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,0,6,0,5,2] [10] [] t97904 = true := by
  decide +kernel
def t97903 : CertTree := (.conflictDup 3 5 8 11)
theorem t97903_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,0,6,10,5,2] [] [] t97903 = true := by
  decide +kernel
def t97902 : CertTree := (.branch false t136417 [(2,t136418),(5,t136419),(8,t136420)])
theorem t97902_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,10,6,0,5,2] [] [] t97902 = true := by
  dsimp only [t97902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136417_ok,t136418_ok,t136419_ok,t136420_ok]
  decide +kernel
def t97901 : CertTree := (.branch false t136413 [(2,t136414),(6,t136415),(8,t136416)])
theorem t97901_ok : checkTreeNode 12 85 11 [1,3,0,9,8,10,0,6,0,5,2] [] [] t97901 = true := by
  dsimp only [t97901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136413_ok,t136414_ok,t136415_ok,t136416_ok]
  decide +kernel
def t97900 : CertTree := (.branch false t136409 [(5,t136410),(6,t136411),(8,t136412)])
theorem t97900_ok : checkTreeNode 12 85 11 [1,3,10,9,8,0,0,6,0,5,2] [] [] t97900 = true := by
  dsimp only [t97900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136409_ok,t136410_ok,t136411_ok,t136412_ok]
  decide +kernel
def t97899 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97899_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,0,6,0,5,2] [10] [] t97899 = true := by
  decide +kernel
def t97898 : CertTree := (.dual 9999 [(714,p 0x113c631458a41842082102),(2143,p 0x113c63142908),(714,p 0x113463142908)] [])
theorem t97898_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,0,6,10,5,2] [] [] t97898 = true := by
  decide +kernel
def t97897 : CertTree := (.branch false t136405 [(3,t136406),(5,t136407),(8,t136408)])
theorem t97897_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,10,6,0,5,2] [] [] t97897 = true := by
  dsimp only [t97897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136405_ok,t136406_ok,t136407_ok,t136408_ok]
  decide +kernel
def t97896 : CertTree := (.branch false t136401 [(3,t136402),(6,t136403),(8,t136404)])
theorem t97896_ok : checkTreeNode 12 85 11 [1,3,9,0,8,10,0,6,0,5,2] [] [] t97896 = true := by
  dsimp only [t97896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136401_ok,t136402_ok,t136403_ok,t136404_ok]
  decide +kernel
def t97895 : CertTree := (.branch false t136397 [(5,t136398),(6,t136399),(8,t136400)])
theorem t97895_ok : checkTreeNode 12 85 11 [1,3,9,10,8,0,0,6,0,5,2] [] [] t97895 = true := by
  dsimp only [t97895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136397_ok,t136398_ok,t136399_ok,t136400_ok]
  decide +kernel
def t97894 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t97894_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,0,6,0,5,2] [10] [] t97894 = true := by
  decide +kernel
def t97893 : CertTree := (.conflictDup 6 8 8 11)
theorem t97893_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,10,6,9,5,2] [] [] t97893 = true := by
  decide +kernel
def t97892 : CertTree := (.branch false t136393 [(2,t136394),(4,t136395),(6,t136396)])
theorem t97892_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,0,6,9,5,2] [] [] t97892 = true := by
  dsimp only [t97892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136393_ok,t136394_ok,t136395_ok,t136396_ok]
  decide +kernel
def t97891 : CertTree := (.branch false t136389 [(2,t136390),(5,t136391),(6,t136392)])
theorem t97891_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,0,6,9,5,2] [] [] t97891 = true := by
  dsimp only [t97891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136389_ok,t136390_ok,t136391_ok,t136392_ok]
  decide +kernel
def t97890 : CertTree := (.conflictDup 0 3 8 10)
theorem t97890_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,0,6,9,5,2] [] [] t97890 = true := by
  decide +kernel
def t97889 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t97889_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,0,6,9,5,2] [10] [] t97889 = true := by
  decide +kernel
def t97888 : CertTree := (.conflictDup 6 8 8 10)
theorem t97888_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,9,6,10,5,2] [] [] t97888 = true := by
  decide +kernel
def t97887 : CertTree := (.branch false t136385 [(2,t136386),(4,t136387),(8,t136388)])
theorem t97887_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,9,6,0,5,2] [] [] t97887 = true := by
  dsimp only [t97887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136385_ok,t136386_ok,t136387_ok,t136388_ok]
  decide +kernel
def t97886 : CertTree := (.branch false t136381 [(2,t136382),(5,t136383),(8,t136384)])
theorem t97886_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,9,6,0,5,2] [] [] t97886 = true := by
  dsimp only [t97886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136381_ok,t136382_ok,t136383_ok,t136384_ok]
  decide +kernel
def t97885 : CertTree := (.branch false t136377 [(4,t136378),(5,t136379),(8,t136380)])
theorem t97885_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,9,6,0,5,2] [] [] t97885 = true := by
  dsimp only [t97885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136377_ok,t136378_ok,t136379_ok,t136380_ok]
  decide +kernel
def t97884 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97884_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,9,6,0,5,2] [10] [] t97884 = true := by
  decide +kernel
def t97883 : CertTree := (.branch false t136373 [(2,t136374),(4,t136375),(6,t136376)])
theorem t97883_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,0,6,10,5,2] [] [] t97883 = true := by
  dsimp only [t97883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136373_ok,t136374_ok,t136375_ok,t136376_ok]
  decide +kernel
def t97882 : CertTree := (.branch false t136369 [(2,t136370),(4,t136371),(8,t136372)])
theorem t97882_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,10,6,0,5,2] [] [] t97882 = true := by
  dsimp only [t97882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136369_ok,t136370_ok,t136371_ok,t136372_ok]
  decide +kernel
def t97881 : CertTree := (.branch false t136365 [(2,t136366),(6,t136367),(8,t136368)])
theorem t97881_ok : checkTreeNode 12 85 11 [1,3,0,8,10,9,0,6,0,5,2] [] [] t97881 = true := by
  dsimp only [t97881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136365_ok,t136366_ok,t136367_ok,t136368_ok]
  decide +kernel
def t97880 : CertTree := (.branch false t136361 [(4,t136362),(6,t136363),(8,t136364)])
theorem t97880_ok : checkTreeNode 12 85 11 [1,3,10,8,0,9,0,6,0,5,2] [] [] t97880 = true := by
  dsimp only [t97880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136361_ok,t136362_ok,t136363_ok,t136364_ok]
  decide +kernel
def t97879 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97879_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,0,6,0,5,2] [10] [] t97879 = true := by
  decide +kernel
def t97878 : CertTree := (.conflictDup 3 5 8 11)
theorem t97878_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,0,6,10,5,2] [] [] t97878 = true := by
  decide +kernel
def t97877 : CertTree := (.branch false t136357 [(2,t136358),(5,t136359),(8,t136360)])
theorem t97877_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,10,6,0,5,2] [] [] t97877 = true := by
  dsimp only [t97877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136357_ok,t136358_ok,t136359_ok,t136360_ok]
  decide +kernel
def t97876 : CertTree := (.branch false t136353 [(2,t136354),(6,t136355),(8,t136356)])
theorem t97876_ok : checkTreeNode 12 85 11 [1,3,0,8,9,10,0,6,0,5,2] [] [] t97876 = true := by
  dsimp only [t97876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136353_ok,t136354_ok,t136355_ok,t136356_ok]
  decide +kernel
def t97875 : CertTree := (.branch false t136349 [(5,t136350),(6,t136351),(8,t136352)])
theorem t97875_ok : checkTreeNode 12 85 11 [1,3,10,8,9,0,0,6,0,5,2] [] [] t97875 = true := by
  dsimp only [t97875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136349_ok,t136350_ok,t136351_ok,t136352_ok]
  decide +kernel
def t97874 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97874_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,0,6,0,5,2] [10] [] t97874 = true := by
  decide +kernel
def t97873 : CertTree := (.conflictDup 2 4 8 11)
theorem t97873_ok : checkTreeNode 12 85 11 [1,3,9,8,0,0,0,6,10,5,2] [] [] t97873 = true := by
  decide +kernel
def t97872 : CertTree := (.branch false t136345 [(4,t136346),(5,t136347),(8,t136348)])
theorem t97872_ok : checkTreeNode 12 85 11 [1,3,9,8,0,0,10,6,0,5,2] [] [] t97872 = true := by
  dsimp only [t97872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136345_ok,t136346_ok,t136347_ok,t136348_ok]
  decide +kernel
def t97871 : CertTree := (.branch false t136341 [(4,t136342),(6,t136343),(8,t136344)])
theorem t97871_ok : checkTreeNode 12 85 11 [1,3,9,8,0,10,0,6,0,5,2] [] [] t97871 = true := by
  dsimp only [t97871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136341_ok,t136342_ok,t136343_ok,t136344_ok]
  decide +kernel
def t97870 : CertTree := (.branch false t136337 [(5,t136338),(6,t136339),(8,t136340)])
theorem t97870_ok : checkTreeNode 12 85 11 [1,3,9,8,10,0,0,6,0,5,2] [] [] t97870 = true := by
  dsimp only [t97870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136337_ok,t136338_ok,t136339_ok,t136340_ok]
  decide +kernel
def t97869 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t97869_ok : checkTreeNode 12 85 11 [1,3,9,8,0,0,0,6,0,5,2] [10] [] t97869 = true := by
  decide +kernel
def t97868 : CertTree := (.branch false t136333 [(2,t136334),(3,t136335),(5,t136336)])
theorem t97868_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,6,10,8,5,2] [] [] t97868 = true := by
  dsimp only [t97868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136333_ok,t136334_ok,t136335_ok,t136336_ok]
  decide +kernel
def t97867 : CertTree := (.branch false t136329 [(2,t136330),(3,t136331),(7,t136332)])
theorem t97867_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,6,0,8,5,2] [] [] t97867 = true := by
  dsimp only [t97867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136329_ok,t136330_ok,t136331_ok,t136332_ok]
  decide +kernel
def t97866 : CertTree := (.branch false t136325 [(2,t136326),(5,t136327),(7,t136328)])
theorem t97866_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,6,0,8,5,2] [] [] t97866 = true := by
  dsimp only [t97866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136325_ok,t136326_ok,t136327_ok,t136328_ok]
  decide +kernel
def t97865 : CertTree := (.conflictDup 1 3 8 10)
theorem t97865_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,6,0,8,5,2] [] [] t97865 = true := by
  decide +kernel
def t97864 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t97864_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,6,0,8,5,2] [10] [] t97864 = true := by
  decide +kernel
def t97863 : CertTree := (.branch false t136321 [(2,t136322),(4,t136323),(5,t136324)])
theorem t97863_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,6,10,8,5,2] [] [] t97863 = true := by
  dsimp only [t97863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136321_ok,t136322_ok,t136323_ok,t136324_ok]
  decide +kernel
def t97862 : CertTree := (.branch false t136317 [(2,t136318),(4,t136319),(7,t136320)])
theorem t97862_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,6,0,8,5,2] [] [] t97862 = true := by
  dsimp only [t97862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136317_ok,t136318_ok,t136319_ok,t136320_ok]
  decide +kernel
def t97861 : CertTree := (.branch false t136313 [(2,t136314),(5,t136315),(7,t136316)])
theorem t97861_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,6,0,8,5,2] [] [] t97861 = true := by
  dsimp only [t97861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136313_ok,t136314_ok,t136315_ok,t136316_ok]
  decide +kernel
def t97860 : CertTree := (.conflictDup 1 3 8 10)
theorem t97860_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,6,0,8,5,2] [] [] t97860 = true := by
  decide +kernel
def t97859 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t97859_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,6,0,8,5,2] [10] [] t97859 = true := by
  decide +kernel
def t60019 : CertTree := (.branch false t97914 [(2,t97915),(3,t97916),(5,t97917),(6,t97918)])
theorem t60019_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,0,6,9,5,2] [] [] t60019 = true := by
  dsimp only [t60019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97914_ok,t97915_ok,t97916_ok,t97917_ok,t97918_ok]
  decide +kernel
def t60018 : CertTree := (.branch false t97909 [(2,t97910),(3,t97911),(5,t97912),(8,t97913)])
theorem t60018_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,9,6,0,5,2] [] [] t60018 = true := by
  dsimp only [t60018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97909_ok,t97910_ok,t97911_ok,t97912_ok,t97913_ok]
  decide +kernel
def t60017 : CertTree := (.branch false t97904 [(2,t97905),(3,t97906),(6,t97907),(8,t97908)])
theorem t60017_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,0,6,0,5,2] [] [] t60017 = true := by
  dsimp only [t60017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97904_ok,t97905_ok,t97906_ok,t97907_ok,t97908_ok]
  decide +kernel
def t60016 : CertTree := (.branch false t97899 [(2,t97900),(5,t97901),(6,t97902),(8,t97903)])
theorem t60016_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,0,6,0,5,2] [] [] t60016 = true := by
  dsimp only [t60016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97899_ok,t97900_ok,t97901_ok,t97902_ok,t97903_ok]
  decide +kernel
def t60015 : CertTree := (.branch false t97894 [(3,t97895),(5,t97896),(6,t97897),(8,t97898)])
theorem t60015_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,0,6,0,5,2] [] [] t60015 = true := by
  dsimp only [t60015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97894_ok,t97895_ok,t97896_ok,t97897_ok,t97898_ok]
  decide +kernel
def t60014 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t60014_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,0,6,0,5,2] [9] [] t60014 = true := by
  decide +kernel
def t60013 : CertTree := (.branch false t97889 [(2,t97890),(4,t97891),(5,t97892),(6,t97893)])
theorem t60013_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,0,6,9,5,2] [] [] t60013 = true := by
  dsimp only [t60013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97889_ok,t97890_ok,t97891_ok,t97892_ok,t97893_ok]
  decide +kernel
def t60012 : CertTree := (.branch false t97884 [(2,t97885),(4,t97886),(5,t97887),(8,t97888)])
theorem t60012_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,9,6,0,5,2] [] [] t60012 = true := by
  dsimp only [t60012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97884_ok,t97885_ok,t97886_ok,t97887_ok,t97888_ok]
  decide +kernel
def t60011 : CertTree := (.branch false t97879 [(2,t97880),(4,t97881),(6,t97882),(8,t97883)])
theorem t60011_ok : checkTreeNode 12 85 10 [1,3,0,8,0,9,0,6,0,5,2] [] [] t60011 = true := by
  dsimp only [t60011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97879_ok,t97880_ok,t97881_ok,t97882_ok,t97883_ok]
  decide +kernel
def t60010 : CertTree := (.branch false t97874 [(2,t97875),(5,t97876),(6,t97877),(8,t97878)])
theorem t60010_ok : checkTreeNode 12 85 10 [1,3,0,8,9,0,0,6,0,5,2] [] [] t60010 = true := by
  dsimp only [t60010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97874_ok,t97875_ok,t97876_ok,t97877_ok,t97878_ok]
  decide +kernel
def t60009 : CertTree := (.branch false t97869 [(4,t97870),(5,t97871),(6,t97872),(8,t97873)])
theorem t60009_ok : checkTreeNode 12 85 10 [1,3,9,8,0,0,0,6,0,5,2] [] [] t60009 = true := by
  dsimp only [t60009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97869_ok,t97870_ok,t97871_ok,t97872_ok,t97873_ok]
  decide +kernel
def t60008 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t60008_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,0,6,0,5,2] [9] [] t60008 = true := by
  decide +kernel
def t60007 : CertTree := (.conflictDup 6 8 8 11)
theorem t60007_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,6,9,8,5,2] [] [] t60007 = true := by
  decide +kernel
def t60006 : CertTree := (.conflictDup 5 7 8 11)
theorem t60006_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,6,0,8,5,2] [] [] t60006 = true := by
  decide +kernel
def t60005 : CertTree := (.branch false t97864 [(2,t97865),(3,t97866),(5,t97867),(7,t97868)])
theorem t60005_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,6,0,8,5,2] [] [] t60005 = true := by
  dsimp only [t60005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97864_ok,t97865_ok,t97866_ok,t97867_ok,t97868_ok]
  decide +kernel
def t60004 : CertTree := (.branch false t97859 [(2,t97860),(4,t97861),(5,t97862),(7,t97863)])
theorem t60004_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,6,0,8,5,2] [] [] t60004 = true := by
  dsimp only [t60004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97859_ok,t97860_ok,t97861_ok,t97862_ok,t97863_ok]
  decide +kernel
def t60003 : CertTree := (.conflictDup 0 3 8 10)
theorem t60003_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,6,0,8,5,2] [] [] t60003 = true := by
  decide +kernel
def t60002 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t60002_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,6,0,8,5,2] [9] [] t60002 = true := by
  decide +kernel
def t31702 : CertTree := (.branch false t60014 [(2,t60015),(3,t60016),(5,t60017),(6,t60018),(8,t60019)])
theorem t31702_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,0,6,0,5,2] [] [] t31702 = true := by
  dsimp only [t31702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60014_ok,t60015_ok,t60016_ok,t60017_ok,t60018_ok,t60019_ok]
  decide +kernel
def t31701 : CertTree := (.branch false t60008 [(2,t60009),(4,t60010),(5,t60011),(6,t60012),(8,t60013)])
theorem t31701_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,0,6,0,5,2] [] [] t31701 = true := by
  dsimp only [t31701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60008_ok,t60009_ok,t60010_ok,t60011_ok,t60012_ok,t60013_ok]
  decide +kernel
def t31700 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t31700_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,0,6,0,5,2] [] [] t31700 = true := by
  decide +kernel
def t31699 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t31699_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,0,6,0,5,2] [8] [] t31699 = true := by
  decide +kernel
def t31698 : CertTree := (.branch false t60002 [(2,t60003),(3,t60004),(4,t60005),(5,t60006),(7,t60007)])
theorem t31698_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,0,8,5,2] [] [] t31698 = true := by
  dsimp only [t31698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60002_ok,t60003_ok,t60004_ok,t60005_ok,t60006_ok,t60007_ok]
  decide +kernel
end Pure12L85
