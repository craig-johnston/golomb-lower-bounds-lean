import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203801 : CertTree := (.conflictDup 5 7 8 10)
theorem t203801_ok : checkTreeNode 12 85 15 [1,8,0,7,6,4,12,11,14,2,3] [] [] t203801 = true := by
  decide +kernel
def t203800 : CertTree := (.conflictDup 0 3 6 8)
theorem t203800_ok : checkTreeNode 12 85 15 [1,8,14,7,6,4,12,11,0,2,3] [] [] t203800 = true := by
  decide +kernel
def t203799 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203799_ok : checkTreeNode 12 85 15 [1,8,0,7,6,4,12,11,0,2,3] [14] [] t203799 = true := by
  decide +kernel
def t203798 : CertTree := (.conflictDup 3 7 7 10)
theorem t203798_ok : checkTreeNode 12 85 15 [1,8,0,7,6,4,11,12,14,2,3] [] [] t203798 = true := by
  decide +kernel
def t203797 : CertTree := (.conflictDup 0 3 6 8)
theorem t203797_ok : checkTreeNode 12 85 15 [1,8,14,7,6,4,11,12,0,2,3] [] [] t203797 = true := by
  decide +kernel
def t203796 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203796_ok : checkTreeNode 12 85 15 [1,8,0,7,6,4,11,12,0,2,3] [14] [] t203796 = true := by
  decide +kernel
def t203795 : CertTree := (.conflictDup 5 7 8 11)
theorem t203795_ok : checkTreeNode 12 85 15 [1,7,12,11,6,4,14,9,13,2,3] [] [] t203795 = true := by
  decide +kernel
def t203794 : CertTree := (.dual 48 [(2,p 0xb92730839439c8),(1,p 0x4c839839ca),(2,p 0x44839839ca),(3,p 0x2239cc),(1,p 0x39ce)] [])
theorem t203794_ok : checkTreeNode 12 85 15 [1,7,12,11,6,4,0,9,13,2,3] [14] [] t203794 = true := by
  decide +kernel
def t203793 : CertTree := (.conflictDup 4 7 8 11)
theorem t203793_ok : checkTreeNode 12 85 15 [1,7,0,12,6,4,9,11,14,2,3] [] [] t203793 = true := by
  decide +kernel
def t203792 : CertTree := (.conflictDup 0 3 3 6)
theorem t203792_ok : checkTreeNode 12 85 15 [1,7,14,12,6,4,9,11,0,2,3] [] [] t203792 = true := by
  decide +kernel
def t203791 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203791_ok : checkTreeNode 12 85 15 [1,7,0,12,6,4,9,11,0,2,3] [14] [] t203791 = true := by
  decide +kernel
def t191587 : CertTree := (.conflictDup 4 7 7 10)
theorem t191587_ok : checkTreeNode 12 85 14 [1,8,0,11,6,4,12,7,13,2,3] [] [] t191587 = true := by
  decide +kernel
def t191586 : CertTree := (.conflictDup 0 3 4 7)
theorem t191586_ok : checkTreeNode 12 85 14 [1,8,13,11,6,4,12,7,0,2,3] [] [] t191586 = true := by
  decide +kernel
def t191585 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191585_ok : checkTreeNode 12 85 14 [1,8,0,11,6,4,12,7,0,2,3] [13] [] t191585 = true := by
  decide +kernel
def t191584 : CertTree := (.conflictDup 3 5 8 11)
theorem t191584_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,0,7,13,2,3] [] [] t191584 = true := by
  decide +kernel
def t191583 : CertTree := (.conflictDup 0 3 6 8)
theorem t191583_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,13,7,0,2,3] [] [] t191583 = true := by
  decide +kernel
def t191582 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191582_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,0,7,0,2,3] [13] [] t191582 = true := by
  decide +kernel
def t191581 : CertTree := (.branch false t203799 [(2,t203800),(8,t203801)])
theorem t191581_ok : checkTreeNode 12 85 14 [1,8,0,7,6,4,12,11,0,2,3] [] [] t191581 = true := by
  dsimp only [t191581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203799_ok,t203800_ok,t203801_ok]
  decide +kernel
def t191580 : CertTree := (.branch false t203796 [(2,t203797),(8,t203798)])
theorem t191580_ok : checkTreeNode 12 85 14 [1,8,0,7,6,4,11,12,0,2,3] [] [] t191580 = true := by
  dsimp only [t191580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203796_ok,t203797_ok,t203798_ok]
  decide +kernel
def t191579 : CertTree := (.conflictDup 3 5 8 11)
theorem t191579_ok : checkTreeNode 12 85 14 [1,8,7,12,6,4,0,11,13,2,3] [] [] t191579 = true := by
  decide +kernel
def t191578 : CertTree := (.conflictDup 0 4 5 8)
theorem t191578_ok : checkTreeNode 12 85 14 [1,8,7,12,6,4,13,11,0,2,3] [] [] t191578 = true := by
  decide +kernel
def t191577 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191577_ok : checkTreeNode 12 85 14 [1,8,7,12,6,4,0,11,0,2,3] [13] [] t191577 = true := by
  decide +kernel
def t191576 : CertTree := (.conflictDup 3 5 8 11)
theorem t191576_ok : checkTreeNode 12 85 14 [1,7,0,12,6,4,11,9,13,2,3] [] [] t191576 = true := by
  decide +kernel
def t191575 : CertTree := (.conflictDup 1 3 6 8)
theorem t191575_ok : checkTreeNode 12 85 14 [1,7,13,12,6,4,11,9,0,2,3] [] [] t191575 = true := by
  decide +kernel
def t191574 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191574_ok : checkTreeNode 12 85 14 [1,7,0,12,6,4,11,9,0,2,3] [13] [] t191574 = true := by
  decide +kernel
def t191573 : CertTree := (.branch false t203794 [(6,t203795)])
theorem t191573_ok : checkTreeNode 12 85 14 [1,7,12,11,6,4,0,9,13,2,3] [] [] t191573 = true := by
  dsimp only [t191573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203794_ok,t203795_ok]
  decide +kernel
def t191572 : CertTree := (.conflictDup 3 5 5 7)
theorem t191572_ok : checkTreeNode 12 85 14 [1,7,12,11,6,4,13,9,0,2,3] [] [] t191572 = true := by
  decide +kernel
def t191571 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191571_ok : checkTreeNode 12 85 14 [1,7,12,11,6,4,0,9,0,2,3] [13] [] t191571 = true := by
  decide +kernel
def t191570 : CertTree := (.conflictDup 5 7 8 11)
theorem t191570_ok : checkTreeNode 12 85 14 [1,7,11,0,6,4,13,9,12,2,3] [] [] t191570 = true := by
  decide +kernel
def t191569 : CertTree := (.conflictDup 3 6 7 10)
theorem t191569_ok : checkTreeNode 12 85 14 [1,7,11,13,6,4,0,9,12,2,3] [] [] t191569 = true := by
  decide +kernel
def t191568 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t191568_ok : checkTreeNode 12 85 14 [1,7,11,0,6,4,0,9,12,2,3] [13] [] t191568 = true := by
  decide +kernel
def t191567 : CertTree := (.conflictDup 1 3 8 11)
theorem t191567_ok : checkTreeNode 12 85 14 [1,7,11,0,6,4,12,9,13,2,3] [] [] t191567 = true := by
  decide +kernel
def t191566 : CertTree := (.conflictDup 1 4 4 8)
theorem t191566_ok : checkTreeNode 12 85 14 [1,7,11,13,6,4,12,9,0,2,3] [] [] t191566 = true := by
  decide +kernel
def t191565 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191565_ok : checkTreeNode 12 85 14 [1,7,11,0,6,4,12,9,0,2,3] [13] [] t191565 = true := by
  decide +kernel
def t191564 : CertTree := (.branch false t203791 [(2,t203792),(8,t203793)])
theorem t191564_ok : checkTreeNode 12 85 14 [1,7,0,12,6,4,9,11,0,2,3] [] [] t191564 = true := by
  dsimp only [t191564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203791_ok,t203792_ok,t203793_ok]
  decide +kernel
def t191563 : CertTree := (.conflictDup 5 7 8 11)
theorem t191563_ok : checkTreeNode 12 85 14 [1,7,0,9,6,4,13,11,12,2,3] [] [] t191563 = true := by
  decide +kernel
def t191562 : CertTree := (.conflictDup 2 5 7 11)
theorem t191562_ok : checkTreeNode 12 85 14 [1,7,13,9,6,4,0,11,12,2,3] [] [] t191562 = true := by
  decide +kernel
def t191561 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t191561_ok : checkTreeNode 12 85 14 [1,7,0,9,6,4,0,11,12,2,3] [13] [] t191561 = true := by
  decide +kernel
def t191560 : CertTree := (.conflictDup 3 5 8 10)
theorem t191560_ok : checkTreeNode 12 85 14 [1,7,0,9,6,4,12,11,13,2,3] [] [] t191560 = true := by
  decide +kernel
def t191559 : CertTree := (.conflictDup 2 4 4 7)
theorem t191559_ok : checkTreeNode 12 85 14 [1,7,13,9,6,4,12,11,0,2,3] [] [] t191559 = true := by
  decide +kernel
def t191558 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191558_ok : checkTreeNode 12 85 14 [1,7,0,9,6,4,12,11,0,2,3] [13] [] t191558 = true := by
  decide +kernel
def t191557 : CertTree := (.conflictDup 3 5 8 11)
theorem t191557_ok : checkTreeNode 12 85 14 [1,7,9,12,6,4,0,11,13,2,3] [] [] t191557 = true := by
  decide +kernel
def t191556 : CertTree := (.conflictDup 1 4 5 8)
theorem t191556_ok : checkTreeNode 12 85 14 [1,7,9,12,6,4,13,11,0,2,3] [] [] t191556 = true := by
  decide +kernel
def t191555 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191555_ok : checkTreeNode 12 85 14 [1,7,9,12,6,4,0,11,0,2,3] [13] [] t191555 = true := by
  decide +kernel
def t191554 : CertTree := (.conflictDup 5 7 8 10)
theorem t191554_ok : checkTreeNode 12 85 14 [1,7,9,0,6,4,11,12,13,2,3] [] [] t191554 = true := by
  decide +kernel
def t191553 : CertTree := (.conflictDup 3 6 6 8)
theorem t191553_ok : checkTreeNode 12 85 14 [1,7,9,13,6,4,11,12,0,2,3] [] [] t191553 = true := by
  decide +kernel
def t191552 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191552_ok : checkTreeNode 12 85 14 [1,7,9,0,6,4,11,12,0,2,3] [13] [] t191552 = true := by
  decide +kernel
def t167200 : CertTree := (.conflictDup 4 7 7 10)
theorem t167200_ok : checkTreeNode 12 85 13 [1,8,0,0,6,4,11,7,12,2,3] [] [] t167200 = true := by
  decide +kernel
def t167199 : CertTree := (.conflictDup 3 5 6 8)
theorem t167199_ok : checkTreeNode 12 85 13 [1,8,0,12,6,4,11,7,0,2,3] [] [] t167199 = true := by
  decide +kernel
def t167198 : CertTree := (.conflictDup 0 3 4 7)
theorem t167198_ok : checkTreeNode 12 85 13 [1,8,12,0,6,4,11,7,0,2,3] [] [] t167198 = true := by
  decide +kernel
def t167197 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167197_ok : checkTreeNode 12 85 13 [1,8,0,0,6,4,11,7,0,2,3] [12] [] t167197 = true := by
  decide +kernel
def t167196 : CertTree := (.conflictDup 3 5 8 11)
theorem t167196_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,0,7,12,2,3] [] [] t167196 = true := by
  decide +kernel
def t167195 : CertTree := (.branch false t191585 [(2,t191586),(8,t191587)])
theorem t167195_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,12,7,0,2,3] [] [] t167195 = true := by
  dsimp only [t167195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191585_ok,t191586_ok,t191587_ok]
  decide +kernel
def t167194 : CertTree := (.conflictDup 0 3 3 6)
theorem t167194_ok : checkTreeNode 12 85 13 [1,8,12,11,6,4,0,7,0,2,3] [] [] t167194 = true := by
  decide +kernel
def t167193 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167193_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,0,7,0,2,3] [12] [] t167193 = true := by
  decide +kernel
def t167192 : CertTree := (.conflictDup 1 3 7 9)
theorem t167192_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,0,7,12,2,3] [] [] t167192 = true := by
  decide +kernel
def t167191 : CertTree := (.conflictDup 1 3 6 8)
theorem t167191_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,12,7,0,2,3] [] [] t167191 = true := by
  decide +kernel
def t167190 : CertTree := (.branch false t191582 [(6,t191583),(8,t191584)])
theorem t167190_ok : checkTreeNode 12 85 13 [1,8,11,12,6,4,0,7,0,2,3] [] [] t167190 = true := by
  dsimp only [t167190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191582_ok,t191583_ok,t191584_ok]
  decide +kernel
def t167189 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t167189_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,0,7,0,2,3] [12] [] t167189 = true := by
  decide +kernel
def t167188 : CertTree := (.conflictDup 3 6 8 11)
theorem t167188_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,0,11,12,2,3] [] [] t167188 = true := by
  decide +kernel
def t167187 : CertTree := (.advance 3 5 t191581)
theorem t167187_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,12,11,0,2,3] [] [] t167187 = true := by
  dsimp only [t167187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191581_ok]
  decide +kernel
def t167186 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t167186_ok : checkTreeNode 12 85 13 [1,8,12,7,6,4,0,11,0,2,3] [] [] t167186 = true := by
  decide +kernel
def t167185 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167185_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,0,11,0,2,3] [12] [] t167185 = true := by
  decide +kernel
def t167184 : CertTree := (.conflictDup 3 6 8 11)
theorem t167184_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,11,0,12,2,3] [] [] t167184 = true := by
  decide +kernel
def t167183 : CertTree := (.advance 3 5 t191580)
theorem t167183_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,11,12,0,2,3] [] [] t167183 = true := by
  dsimp only [t167183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191580_ok]
  decide +kernel
def t167182 : CertTree := (.conflictDup 0 3 4 7)
theorem t167182_ok : checkTreeNode 12 85 13 [1,8,12,7,6,4,11,0,0,2,3] [] [] t167182 = true := by
  decide +kernel
def t167181 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167181_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,11,0,0,2,3] [12] [] t167181 = true := by
  decide +kernel
def t167180 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t167180_ok : checkTreeNode 12 85 13 [1,8,7,0,6,4,0,11,12,2,3] [] [] t167180 = true := by
  decide +kernel
def t167179 : CertTree := (.conflictDup 0 3 5 7)
theorem t167179_ok : checkTreeNode 12 85 13 [1,8,7,0,6,4,12,11,0,2,3] [] [] t167179 = true := by
  decide +kernel
def t167178 : CertTree := (.branch false t191577 [(6,t191578),(8,t191579)])
theorem t167178_ok : checkTreeNode 12 85 13 [1,8,7,12,6,4,0,11,0,2,3] [] [] t167178 = true := by
  dsimp only [t167178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191577_ok,t191578_ok,t191579_ok]
  decide +kernel
def t167177 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t167177_ok : checkTreeNode 12 85 13 [1,8,7,0,6,4,0,11,0,2,3] [12] [] t167177 = true := by
  decide +kernel
def t167176 : CertTree := (.conflictDup 5 7 8 11)
theorem t167176_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,12,9,11,2,3] [] [] t167176 = true := by
  decide +kernel
def t167175 : CertTree := (.conflictDup 3 6 7 10)
theorem t167175_ok : checkTreeNode 12 85 13 [1,7,0,12,6,4,0,9,11,2,3] [] [] t167175 = true := by
  decide +kernel
def t167174 : CertTree := (.conflictDup 0 3 7 9)
theorem t167174_ok : checkTreeNode 12 85 13 [1,7,12,0,6,4,0,9,11,2,3] [] [] t167174 = true := by
  decide +kernel
def t167173 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t167173_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,0,9,11,2,3] [12] [] t167173 = true := by
  decide +kernel
def t167172 : CertTree := (.conflictDup 4 7 7 9)
theorem t167172_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,11,9,12,2,3] [] [] t167172 = true := by
  decide +kernel
def t167171 : CertTree := (.branch false t191574 [(2,t191575),(8,t191576)])
theorem t167171_ok : checkTreeNode 12 85 13 [1,7,0,12,6,4,11,9,0,2,3] [] [] t167171 = true := by
  dsimp only [t167171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191574_ok,t191575_ok,t191576_ok]
  decide +kernel
def t167170 : CertTree := (.conflictDup 0 3 6 8)
theorem t167170_ok : checkTreeNode 12 85 13 [1,7,12,0,6,4,11,9,0,2,3] [] [] t167170 = true := by
  decide +kernel
def t167169 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167169_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,11,9,0,2,3] [12] [] t167169 = true := by
  decide +kernel
def t167168 : CertTree := (.conflictDup 3 5 8 11)
theorem t167168_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,0,9,12,2,3] [] [] t167168 = true := by
  decide +kernel
def t167167 : CertTree := (.conflictDup 3 6 6 8)
theorem t167167_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,12,9,0,2,3] [] [] t167167 = true := by
  decide +kernel
def t167166 : CertTree := (.branch false t191571 [(6,t191572),(8,t191573)])
theorem t167166_ok : checkTreeNode 12 85 13 [1,7,12,11,6,4,0,9,0,2,3] [] [] t167166 = true := by
  dsimp only [t167166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191571_ok,t191572_ok,t191573_ok]
  decide +kernel
def t167165 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167165_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,0,9,0,2,3] [12] [] t167165 = true := by
  decide +kernel
def t167164 : CertTree := (.branch false t191568 [(3,t191569),(6,t191570)])
theorem t167164_ok : checkTreeNode 12 85 13 [1,7,11,0,6,4,0,9,12,2,3] [] [] t167164 = true := by
  dsimp only [t167164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191568_ok,t191569_ok,t191570_ok]
  decide +kernel
def t167163 : CertTree := (.branch false t191565 [(3,t191566),(8,t191567)])
theorem t167163_ok : checkTreeNode 12 85 13 [1,7,11,0,6,4,12,9,0,2,3] [] [] t167163 = true := by
  dsimp only [t167163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191565_ok,t191566_ok,t191567_ok]
  decide +kernel
def t167162 : CertTree := (.conflictDup 1 3 3 5)
theorem t167162_ok : checkTreeNode 12 85 13 [1,7,11,12,6,4,0,9,0,2,3] [] [] t167162 = true := by
  decide +kernel
def t167161 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t167161_ok : checkTreeNode 12 85 13 [1,7,11,0,6,4,0,9,0,2,3] [12] [] t167161 = true := by
  decide +kernel
def t167160 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(2,p 0x1218c6)] [])
theorem t167160_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,9,11,12,2,3] [] [] t167160 = true := by
  decide +kernel
def t167159 : CertTree := (.advance 5 7 t191564)
theorem t167159_ok : checkTreeNode 12 85 13 [1,7,0,12,6,4,9,11,0,2,3] [] [] t167159 = true := by
  dsimp only [t167159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191564_ok]
  decide +kernel
def t167158 : CertTree := (.conflictDup 0 3 6 8)
theorem t167158_ok : checkTreeNode 12 85 13 [1,7,12,0,6,4,9,11,0,2,3] [] [] t167158 = true := by
  decide +kernel
def t167157 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167157_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,9,11,0,2,3] [12] [] t167157 = true := by
  decide +kernel
def t167156 : CertTree := (.conflictDup 3 5 8 11)
theorem t167156_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,9,0,12,2,3] [] [] t167156 = true := by
  decide +kernel
def t167155 : CertTree := (.conflictDup 3 6 6 8)
theorem t167155_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,9,12,0,2,3] [] [] t167155 = true := by
  decide +kernel
def t167154 : CertTree := (.conflictDup 1 3 4 7)
theorem t167154_ok : checkTreeNode 12 85 13 [1,7,12,11,6,4,9,0,0,2,3] [] [] t167154 = true := by
  decide +kernel
def t167153 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167153_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,9,0,0,2,3] [12] [] t167153 = true := by
  decide +kernel
def t167152 : CertTree := (.branch false t191561 [(2,t191562),(6,t191563)])
theorem t167152_ok : checkTreeNode 12 85 13 [1,7,0,9,6,4,0,11,12,2,3] [] [] t167152 = true := by
  dsimp only [t167152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191561_ok,t191562_ok,t191563_ok]
  decide +kernel
def t167151 : CertTree := (.branch false t191558 [(2,t191559),(8,t191560)])
theorem t167151_ok : checkTreeNode 12 85 13 [1,7,0,9,6,4,12,11,0,2,3] [] [] t167151 = true := by
  dsimp only [t167151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191558_ok,t191559_ok,t191560_ok]
  decide +kernel
def t167150 : CertTree := (.conflictDup 1 3 3 6)
theorem t167150_ok : checkTreeNode 12 85 13 [1,7,12,9,6,4,0,11,0,2,3] [] [] t167150 = true := by
  decide +kernel
def t167149 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167149_ok : checkTreeNode 12 85 13 [1,7,0,9,6,4,0,11,0,2,3] [12] [] t167149 = true := by
  decide +kernel
def t167148 : CertTree := (.conflictDup 0 3 8 11)
theorem t167148_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,0,11,12,2,3] [] [] t167148 = true := by
  decide +kernel
def t167147 : CertTree := (.conflictDup 1 3 5 7)
theorem t167147_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,12,11,0,2,3] [] [] t167147 = true := by
  decide +kernel
def t167146 : CertTree := (.branch false t191555 [(6,t191556),(8,t191557)])
theorem t167146_ok : checkTreeNode 12 85 13 [1,7,9,12,6,4,0,11,0,2,3] [] [] t167146 = true := by
  dsimp only [t167146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191555_ok,t191556_ok,t191557_ok]
  decide +kernel
def t167145 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t167145_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,0,11,0,2,3] [12] [] t167145 = true := by
  decide +kernel
def t167144 : CertTree := (.conflictDup 0 3 8 11)
theorem t167144_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,11,0,12,2,3] [] [] t167144 = true := by
  decide +kernel
def t167143 : CertTree := (.branch false t191552 [(3,t191553),(8,t191554)])
theorem t167143_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,11,12,0,2,3] [] [] t167143 = true := by
  dsimp only [t167143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191552_ok,t191553_ok,t191554_ok]
  decide +kernel
def t167142 : CertTree := (.conflictDup 2 4 4 7)
theorem t167142_ok : checkTreeNode 12 85 13 [1,7,9,12,6,4,11,0,0,2,3] [] [] t167142 = true := by
  decide +kernel
def t167141 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t167141_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,11,0,0,2,3] [12] [] t167141 = true := by
  decide +kernel
def t131457 : CertTree := (.conflictDup 6 8 8 11)
theorem t131457_ok : checkTreeNode 12 85 12 [1,0,8,0,6,4,9,7,11,2,3] [] [] t131457 = true := by
  decide +kernel
def t131456 : CertTree := (.conflictDup 2 4 4 7)
theorem t131456_ok : checkTreeNode 12 85 12 [1,0,8,11,6,4,9,7,0,2,3] [] [] t131456 = true := by
  decide +kernel
def t131455 : CertTree := (.conflictDup 0 3 5 8)
theorem t131455_ok : checkTreeNode 12 85 12 [1,11,8,0,6,4,9,7,0,2,3] [] [] t131455 = true := by
  decide +kernel
def t131454 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t131454_ok : checkTreeNode 12 85 12 [1,0,8,0,6,4,9,7,0,2,3] [11] [] t131454 = true := by
  decide +kernel
def t131453 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t131453_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,0,7,11,2,3] [] [] t131453 = true := by
  decide +kernel
def t131452 : CertTree := (.branch false t167197 [(2,t167198),(3,t167199),(8,t167200)])
theorem t131452_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,11,7,0,2,3] [] [] t131452 = true := by
  dsimp only [t131452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167197_ok,t167198_ok,t167199_ok,t167200_ok]
  decide +kernel
def t131451 : CertTree := (.branch false t167193 [(2,t167194),(6,t167195),(8,t167196)])
theorem t131451_ok : checkTreeNode 12 85 12 [1,8,0,11,6,4,0,7,0,2,3] [] [] t131451 = true := by
  dsimp only [t131451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167193_ok,t167194_ok,t167195_ok,t167196_ok]
  decide +kernel
def t131450 : CertTree := (.branch false t167189 [(3,t167190),(6,t167191),(8,t167192)])
theorem t131450_ok : checkTreeNode 12 85 12 [1,8,11,0,6,4,0,7,0,2,3] [] [] t131450 = true := by
  dsimp only [t131450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167189_ok,t167190_ok,t167191_ok,t167192_ok]
  decide +kernel
def t131449 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t131449_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,0,7,0,2,3] [11] [] t131449 = true := by
  decide +kernel
def t131448 : CertTree := (.conflictDup 3 5 8 10)
theorem t131448_ok : checkTreeNode 12 85 12 [1,8,0,7,6,4,0,0,11,2,3] [] [] t131448 = true := by
  decide +kernel
def t131447 : CertTree := (.branch false t167185 [(2,t167186),(6,t167187),(8,t167188)])
theorem t131447_ok : checkTreeNode 12 85 12 [1,8,0,7,6,4,0,11,0,2,3] [] [] t131447 = true := by
  dsimp only [t131447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167185_ok,t167186_ok,t167187_ok,t167188_ok]
  decide +kernel
def t131446 : CertTree := (.branch false t167181 [(2,t167182),(7,t167183),(8,t167184)])
theorem t131446_ok : checkTreeNode 12 85 12 [1,8,0,7,6,4,11,0,0,2,3] [] [] t131446 = true := by
  dsimp only [t131446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167181_ok,t167182_ok,t167183_ok,t167184_ok]
  decide +kernel
def t131445 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t131445_ok : checkTreeNode 12 85 12 [1,8,11,7,6,4,0,0,0,2,3] [] [] t131445 = true := by
  decide +kernel
def t131444 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t131444_ok : checkTreeNode 12 85 12 [1,8,0,7,6,4,0,0,0,2,3] [11] [] t131444 = true := by
  decide +kernel
def t131443 : CertTree := (.conflictDup 5 7 8 10)
theorem t131443_ok : checkTreeNode 12 85 12 [1,0,7,0,6,4,9,8,11,2,3] [] [] t131443 = true := by
  decide +kernel
def t131442 : CertTree := (.conflictDup 3 5 6 8)
theorem t131442_ok : checkTreeNode 12 85 12 [1,0,7,11,6,4,9,8,0,2,3] [] [] t131442 = true := by
  decide +kernel
def t131441 : CertTree := (.conflictDup 0 3 4 7)
theorem t131441_ok : checkTreeNode 12 85 12 [1,11,7,0,6,4,9,8,0,2,3] [] [] t131441 = true := by
  decide +kernel
def t131440 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t131440_ok : checkTreeNode 12 85 12 [1,0,7,0,6,4,9,8,0,2,3] [11] [] t131440 = true := by
  decide +kernel
def t131439 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t131439_ok : checkTreeNode 12 85 12 [1,0,7,0,6,4,8,9,11,2,3] [] [] t131439 = true := by
  decide +kernel
def t131438 : CertTree := (.conflictDup 3 5 6 8)
theorem t131438_ok : checkTreeNode 12 85 12 [1,0,7,11,6,4,8,9,0,2,3] [] [] t131438 = true := by
  decide +kernel
def t131437 : CertTree := (.conflictDup 0 2 5 7)
theorem t131437_ok : checkTreeNode 12 85 12 [1,11,7,0,6,4,8,9,0,2,3] [] [] t131437 = true := by
  decide +kernel
def t131436 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t131436_ok : checkTreeNode 12 85 12 [1,0,7,0,6,4,8,9,0,2,3] [11] [] t131436 = true := by
  decide +kernel
def t131435 : CertTree := (.conflictDup 0 3 8 11)
theorem t131435_ok : checkTreeNode 12 85 12 [1,8,7,0,6,4,0,0,11,2,3] [] [] t131435 = true := by
  decide +kernel
def t131434 : CertTree := (.branch false t167177 [(3,t167178),(6,t167179),(8,t167180)])
theorem t131434_ok : checkTreeNode 12 85 12 [1,8,7,0,6,4,0,11,0,2,3] [] [] t131434 = true := by
  dsimp only [t131434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167177_ok,t167178_ok,t167179_ok,t167180_ok]
  decide +kernel
def t131433 : CertTree := (.conflictDup 1 3 5 7)
theorem t131433_ok : checkTreeNode 12 85 12 [1,8,7,0,6,4,11,0,0,2,3] [] [] t131433 = true := by
  decide +kernel
def t131432 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t131432_ok : checkTreeNode 12 85 12 [1,8,7,11,6,4,0,0,0,2,3] [] [] t131432 = true := by
  decide +kernel
def t131431 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t131431_ok : checkTreeNode 12 85 12 [1,8,7,0,6,4,0,0,0,2,3] [11] [] t131431 = true := by
  decide +kernel
def t131430 : CertTree := (.branch false t167173 [(2,t167174),(3,t167175),(6,t167176)])
theorem t131430_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,0,9,11,2,3] [] [] t131430 = true := by
  dsimp only [t131430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167173_ok,t167174_ok,t167175_ok,t167176_ok]
  decide +kernel
def t131429 : CertTree := (.branch false t167169 [(2,t167170),(3,t167171),(8,t167172)])
theorem t131429_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,11,9,0,2,3] [] [] t131429 = true := by
  dsimp only [t131429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167169_ok,t167170_ok,t167171_ok,t167172_ok]
  decide +kernel
def t131428 : CertTree := (.branch false t167165 [(2,t167166),(6,t167167),(8,t167168)])
theorem t131428_ok : checkTreeNode 12 85 12 [1,7,0,11,6,4,0,9,0,2,3] [] [] t131428 = true := by
  dsimp only [t131428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167165_ok,t167166_ok,t167167_ok,t167168_ok]
  decide +kernel
def t131427 : CertTree := (.branch false t167161 [(3,t167162),(6,t167163),(8,t167164)])
theorem t131427_ok : checkTreeNode 12 85 12 [1,7,11,0,6,4,0,9,0,2,3] [] [] t131427 = true := by
  dsimp only [t131427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167161_ok,t167162_ok,t167163_ok,t167164_ok]
  decide +kernel
def t131426 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t131426_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,0,9,0,2,3] [11] [] t131426 = true := by
  decide +kernel
def t131425 : CertTree := (.conflictDup 5 7 8 10)
theorem t131425_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,9,0,11,2,3] [] [] t131425 = true := by
  decide +kernel
def t131424 : CertTree := (.branch false t167157 [(2,t167158),(3,t167159),(8,t167160)])
theorem t131424_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,9,11,0,2,3] [] [] t131424 = true := by
  dsimp only [t131424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167157_ok,t167158_ok,t167159_ok,t167160_ok]
  decide +kernel
def t131423 : CertTree := (.branch false t167153 [(2,t167154),(7,t167155),(8,t167156)])
theorem t131423_ok : checkTreeNode 12 85 12 [1,7,0,11,6,4,9,0,0,2,3] [] [] t131423 = true := by
  dsimp only [t131423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167153_ok,t167154_ok,t167155_ok,t167156_ok]
  decide +kernel
def t131422 : CertTree := (.conflictDup 0 3 4 7)
theorem t131422_ok : checkTreeNode 12 85 12 [1,7,11,0,6,4,9,0,0,2,3] [] [] t131422 = true := by
  decide +kernel
def t131421 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t131421_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,9,0,0,2,3] [11] [] t131421 = true := by
  decide +kernel
def t131420 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t131420_ok : checkTreeNode 12 85 12 [1,7,0,9,6,4,0,0,11,2,3] [] [] t131420 = true := by
  decide +kernel
def t131419 : CertTree := (.branch false t167149 [(2,t167150),(6,t167151),(8,t167152)])
theorem t131419_ok : checkTreeNode 12 85 12 [1,7,0,9,6,4,0,11,0,2,3] [] [] t131419 = true := by
  dsimp only [t131419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167149_ok,t167150_ok,t167151_ok,t167152_ok]
  decide +kernel
def t131418 : CertTree := (.conflictDup 3 5 5 7)
theorem t131418_ok : checkTreeNode 12 85 12 [1,7,0,9,6,4,11,0,0,2,3] [] [] t131418 = true := by
  decide +kernel
def t131417 : CertTree := (.conflictDup 0 3 3 6)
theorem t131417_ok : checkTreeNode 12 85 12 [1,7,11,9,6,4,0,0,0,2,3] [] [] t131417 = true := by
  decide +kernel
def t131416 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t131416_ok : checkTreeNode 12 85 12 [1,7,0,9,6,4,0,0,0,2,3] [11] [] t131416 = true := by
  decide +kernel
def t131415 : CertTree := (.conflictDup 1 3 8 11)
theorem t131415_ok : checkTreeNode 12 85 12 [1,7,9,0,6,4,0,0,11,2,3] [] [] t131415 = true := by
  decide +kernel
def t131414 : CertTree := (.branch false t167145 [(3,t167146),(6,t167147),(8,t167148)])
theorem t131414_ok : checkTreeNode 12 85 12 [1,7,9,0,6,4,0,11,0,2,3] [] [] t131414 = true := by
  dsimp only [t131414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167145_ok,t167146_ok,t167147_ok,t167148_ok]
  decide +kernel
def t131413 : CertTree := (.branch false t167141 [(3,t167142),(7,t167143),(8,t167144)])
theorem t131413_ok : checkTreeNode 12 85 12 [1,7,9,0,6,4,11,0,0,2,3] [] [] t131413 = true := by
  dsimp only [t131413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167141_ok,t167142_ok,t167143_ok,t167144_ok]
  decide +kernel
def t131412 : CertTree := (.conflictDup 0 3 3 5)
theorem t131412_ok : checkTreeNode 12 85 12 [1,7,9,11,6,4,0,0,0,2,3] [] [] t131412 = true := by
  decide +kernel
def t131411 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t131411_ok : checkTreeNode 12 85 12 [1,7,9,0,6,4,0,0,0,2,3] [11] [] t131411 = true := by
  decide +kernel
def t93378 : CertTree := (.branch false t131454 [(1,t131455),(3,t131456),(8,t131457)])
theorem t93378_ok : checkTreeNode 12 85 11 [1,0,8,0,6,4,9,7,0,2,3] [] [] t93378 = true := by
  dsimp only [t93378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131454_ok,t131455_ok,t131456_ok,t131457_ok]
  decide +kernel
def t93377 : CertTree := (.branch false t131449 [(2,t131450),(3,t131451),(6,t131452),(8,t131453)])
theorem t93377_ok : checkTreeNode 12 85 11 [1,8,0,0,6,4,0,7,0,2,3] [] [] t93377 = true := by
  dsimp only [t93377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131449_ok,t131450_ok,t131451_ok,t131452_ok,t131453_ok]
  decide +kernel
def t93376 : CertTree := (.branch false t131444 [(2,t131445),(6,t131446),(7,t131447),(8,t131448)])
theorem t93376_ok : checkTreeNode 12 85 11 [1,8,0,7,6,4,0,0,0,2,3] [] [] t93376 = true := by
  dsimp only [t93376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131444_ok,t131445_ok,t131446_ok,t131447_ok,t131448_ok]
  decide +kernel
def t93375 : CertTree := (.branch false t131440 [(1,t131441),(3,t131442),(8,t131443)])
theorem t93375_ok : checkTreeNode 12 85 11 [1,0,7,0,6,4,9,8,0,2,3] [] [] t93375 = true := by
  dsimp only [t93375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131440_ok,t131441_ok,t131442_ok,t131443_ok]
  decide +kernel
def t93374 : CertTree := (.branch false t131436 [(1,t131437),(3,t131438),(8,t131439)])
theorem t93374_ok : checkTreeNode 12 85 11 [1,0,7,0,6,4,8,9,0,2,3] [] [] t93374 = true := by
  dsimp only [t93374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131436_ok,t131437_ok,t131438_ok,t131439_ok]
  decide +kernel
def t93373 : CertTree := (.branch false t131431 [(3,t131432),(6,t131433),(7,t131434),(8,t131435)])
theorem t93373_ok : checkTreeNode 12 85 11 [1,8,7,0,6,4,0,0,0,2,3] [] [] t93373 = true := by
  dsimp only [t93373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131431_ok,t131432_ok,t131433_ok,t131434_ok,t131435_ok]
  decide +kernel
def t93372 : CertTree := (.branch false t131426 [(2,t131427),(3,t131428),(6,t131429),(8,t131430)])
theorem t93372_ok : checkTreeNode 12 85 11 [1,7,0,0,6,4,0,9,0,2,3] [] [] t93372 = true := by
  dsimp only [t93372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131426_ok,t131427_ok,t131428_ok,t131429_ok,t131430_ok]
  decide +kernel
def t93371 : CertTree := (.branch false t131421 [(2,t131422),(3,t131423),(7,t131424),(8,t131425)])
theorem t93371_ok : checkTreeNode 12 85 11 [1,7,0,0,6,4,9,0,0,2,3] [] [] t93371 = true := by
  dsimp only [t93371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131421_ok,t131422_ok,t131423_ok,t131424_ok,t131425_ok]
  decide +kernel
def t93370 : CertTree := (.branch false t131416 [(2,t131417),(6,t131418),(7,t131419),(8,t131420)])
theorem t93370_ok : checkTreeNode 12 85 11 [1,7,0,9,6,4,0,0,0,2,3] [] [] t93370 = true := by
  dsimp only [t93370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131416_ok,t131417_ok,t131418_ok,t131419_ok,t131420_ok]
  decide +kernel
def t93369 : CertTree := (.branch false t131411 [(3,t131412),(6,t131413),(7,t131414),(8,t131415)])
theorem t93369_ok : checkTreeNode 12 85 11 [1,7,9,0,6,4,0,0,0,2,3] [] [] t93369 = true := by
  dsimp only [t93369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131411_ok,t131412_ok,t131413_ok,t131414_ok,t131415_ok]
  decide +kernel
def t56701 : CertTree := (.conflictDup 3 5 8 11)
theorem t56701_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,0,7,9,2,3] [] [] t56701 = true := by
  decide +kernel
def t56700 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56700_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,9,7,0,2,3] [] [] t56700 = true := by
  decide +kernel
def t56699 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56699_ok : checkTreeNode 12 85 10 [1,0,9,8,6,4,0,7,0,2,3] [] [] t56699 = true := by
  decide +kernel
def t56698 : CertTree := (.conflictDup 0 2 4 6)
theorem t56698_ok : checkTreeNode 12 85 10 [1,9,0,8,6,4,0,7,0,2,3] [] [] t56698 = true := by
  decide +kernel
def t56697 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56697_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,0,7,0,2,3] [9] [] t56697 = true := by
  decide +kernel
def t56696 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56696_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,0,7,9,2,3] [] [] t56696 = true := by
  decide +kernel
def t56695 : CertTree := (.advance 4 6 t93378)
theorem t56695_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,9,7,0,2,3] [] [] t56695 = true := by
  dsimp only [t56695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93378_ok]
  decide +kernel
def t56694 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56694_ok : checkTreeNode 12 85 10 [1,0,8,9,6,4,0,7,0,2,3] [] [] t56694 = true := by
  decide +kernel
def t56693 : CertTree := (.conflictDup 0 2 4 6)
theorem t56693_ok : checkTreeNode 12 85 10 [1,9,8,0,6,4,0,7,0,2,3] [] [] t56693 = true := by
  decide +kernel
def t56692 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56692_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,0,7,0,2,3] [9] [] t56692 = true := by
  decide +kernel
def t56691 : CertTree := (.advance 4 6 t93377)
theorem t56691_ok : checkTreeNode 12 85 10 [1,8,0,0,6,4,0,7,0,2,3] [] [] t56691 = true := by
  dsimp only [t56691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93377_ok]
  decide +kernel
def t56690 : CertTree := (.conflictDup 5 7 8 10)
theorem t56690_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,7,0,9,2,3] [] [] t56690 = true := by
  decide +kernel
def t56689 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t56689_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,7,9,0,2,3] [] [] t56689 = true := by
  decide +kernel
def t56688 : CertTree := (.conflictDup 2 4 4 7)
theorem t56688_ok : checkTreeNode 12 85 10 [1,0,8,9,6,4,7,0,0,2,3] [] [] t56688 = true := by
  decide +kernel
def t56687 : CertTree := (.conflictDup 1 3 4 7)
theorem t56687_ok : checkTreeNode 12 85 10 [1,9,8,0,6,4,7,0,0,2,3] [] [] t56687 = true := by
  decide +kernel
def t56686 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56686_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,7,0,0,2,3] [9] [] t56686 = true := by
  decide +kernel
def t56685 : CertTree := (.conflictDup 3 6 7 9)
theorem t56685_ok : checkTreeNode 12 85 10 [1,0,0,7,6,4,0,8,9,2,3] [] [] t56685 = true := by
  decide +kernel
def t56684 : CertTree := (.conflictDup 3 6 6 8)
theorem t56684_ok : checkTreeNode 12 85 10 [1,0,0,7,6,4,9,8,0,2,3] [] [] t56684 = true := by
  decide +kernel
def t56683 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56683_ok : checkTreeNode 12 85 10 [1,0,9,7,6,4,0,8,0,2,3] [] [] t56683 = true := by
  decide +kernel
def t56682 : CertTree := (.conflictDup 0 2 4 6)
theorem t56682_ok : checkTreeNode 12 85 10 [1,9,0,7,6,4,0,8,0,2,3] [] [] t56682 = true := by
  decide +kernel
def t56681 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56681_ok : checkTreeNode 12 85 10 [1,0,0,7,6,4,0,8,0,2,3] [9] [] t56681 = true := by
  decide +kernel
def t56680 : CertTree := (.advance 4 6 t93376)
theorem t56680_ok : checkTreeNode 12 85 10 [1,8,0,7,6,4,0,0,0,2,3] [] [] t56680 = true := by
  dsimp only [t56680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93376_ok]
  decide +kernel
def t56679 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56679_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,0,8,9,2,3] [] [] t56679 = true := by
  decide +kernel
def t56678 : CertTree := (.advance 4 6 t93375)
theorem t56678_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,9,8,0,2,3] [] [] t56678 = true := by
  dsimp only [t56678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93375_ok]
  decide +kernel
def t56677 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56677_ok : checkTreeNode 12 85 10 [1,0,7,9,6,4,0,8,0,2,3] [] [] t56677 = true := by
  decide +kernel
def t56676 : CertTree := (.conflictDup 0 2 4 6)
theorem t56676_ok : checkTreeNode 12 85 10 [1,9,7,0,6,4,0,8,0,2,3] [] [] t56676 = true := by
  decide +kernel
def t56675 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56675_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,0,8,0,2,3] [9] [] t56675 = true := by
  decide +kernel
def t56674 : CertTree := (.dual 10005 [(417,p 0x2e5a0e2d061682911c831a3082),(277,p 0x10840d10830a1082),(2639,p 0x421010840a1082)] [])
theorem t56674_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,8,0,9,2,3] [] [] t56674 = true := by
  decide +kernel
def t56673 : CertTree := (.advance 4 6 t93374)
theorem t56673_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,8,9,0,2,3] [] [] t56673 = true := by
  dsimp only [t56673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93374_ok]
  decide +kernel
def t56672 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56672_ok : checkTreeNode 12 85 10 [1,0,7,9,6,4,8,0,0,2,3] [] [] t56672 = true := by
  decide +kernel
def t56671 : CertTree := (.conflictDup 0 2 4 6)
theorem t56671_ok : checkTreeNode 12 85 10 [1,9,7,0,6,4,8,0,0,2,3] [] [] t56671 = true := by
  decide +kernel
def t56670 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56670_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,8,0,0,2,3] [9] [] t56670 = true := by
  decide +kernel
def t56669 : CertTree := (.advance 4 6 t93373)
theorem t56669_ok : checkTreeNode 12 85 10 [1,8,7,0,6,4,0,0,0,2,3] [] [] t56669 = true := by
  dsimp only [t56669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93373_ok]
  decide +kernel
def t56668 : CertTree := (.dual 4 [(1,p 0x88e738b1c318818c2),(1,p 0x111ce71218c6),(1,p 0x44739c2108),(1,p 0x2239ce)] [])
theorem t56668_ok : checkTreeNode 12 85 10 [1,7,0,0,6,4,0,0,9,2,3] [] [] t56668 = true := by
  decide +kernel
def t56667 : CertTree := (.advance 4 6 t93372)
theorem t56667_ok : checkTreeNode 12 85 10 [1,7,0,0,6,4,0,9,0,2,3] [] [] t56667 = true := by
  dsimp only [t56667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93372_ok]
  decide +kernel
def t56666 : CertTree := (.advance 4 6 t93371)
theorem t56666_ok : checkTreeNode 12 85 10 [1,7,0,0,6,4,9,0,0,2,3] [] [] t56666 = true := by
  dsimp only [t56666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93371_ok]
  decide +kernel
def t56665 : CertTree := (.advance 4 6 t93370)
theorem t56665_ok : checkTreeNode 12 85 10 [1,7,0,9,6,4,0,0,0,2,3] [] [] t56665 = true := by
  dsimp only [t56665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93370_ok]
  decide +kernel
def t56664 : CertTree := (.advance 4 6 t93369)
theorem t56664_ok : checkTreeNode 12 85 10 [1,7,9,0,6,4,0,0,0,2,3] [] [] t56664 = true := by
  dsimp only [t56664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93369_ok]
  decide +kernel
def t56663 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t56663_ok : checkTreeNode 12 85 10 [1,7,0,0,6,4,0,0,0,2,3] [9] [] t56663 = true := by
  decide +kernel
def t30319 : CertTree := (.conflictDup 4 6 8 10)
theorem t30319_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,0,7,8,2,3] [] [] t30319 = true := by
  decide +kernel
def t30318 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30318_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,8,7,0,2,3] [] [] t30318 = true := by
  decide +kernel
def t30317 : CertTree := (.branch false t56697 [(1,t56698),(2,t56699),(6,t56700),(8,t56701)])
theorem t30317_ok : checkTreeNode 12 85 9 [1,0,0,8,6,4,0,7,0,2,3] [] [] t30317 = true := by
  dsimp only [t30317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56697_ok,t56698_ok,t56699_ok,t56700_ok,t56701_ok]
  decide +kernel
def t30316 : CertTree := (.branch false t56692 [(1,t56693),(3,t56694),(6,t56695),(8,t56696)])
theorem t30316_ok : checkTreeNode 12 85 9 [1,0,8,0,6,4,0,7,0,2,3] [] [] t30316 = true := by
  dsimp only [t30316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56692_ok,t56693_ok,t56694_ok,t56695_ok,t56696_ok]
  decide +kernel
def t30315 : CertTree := (.advance 0 2 t56691)
theorem t30315_ok : checkTreeNode 12 85 9 [1,8,0,0,6,4,0,7,0,2,3] [] [] t30315 = true := by
  dsimp only [t30315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56691_ok]
  decide +kernel
def t30314 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t30314_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,0,7,0,2,3] [8] [] t30314 = true := by
  decide +kernel
def t30313 : CertTree := (.conflictDup 4 6 8 10)
theorem t30313_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,7,0,8,2,3] [] [] t30313 = true := by
  decide +kernel
def t30312 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30312_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,7,8,0,2,3] [] [] t30312 = true := by
  decide +kernel
def t30311 : CertTree := (.dual 10001 [(625,p 0xbae5a0e290610828841079a3082),(1042,p 0x5c842038a1082),(833,p 0x842038a1082)] [])
theorem t30311_ok : checkTreeNode 12 85 9 [1,0,0,8,6,4,7,0,0,2,3] [] [] t30311 = true := by
  decide +kernel
def t30310 : CertTree := (.branch false t56686 [(1,t56687),(3,t56688),(7,t56689),(8,t56690)])
theorem t30310_ok : checkTreeNode 12 85 9 [1,0,8,0,6,4,7,0,0,2,3] [] [] t30310 = true := by
  dsimp only [t30310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56686_ok,t56687_ok,t56688_ok,t56689_ok,t56690_ok]
  decide +kernel
def t30309 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t30309_ok : checkTreeNode 12 85 9 [1,8,0,0,6,4,7,0,0,2,3] [] [] t30309 = true := by
  decide +kernel
def t30308 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t30308_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,7,0,0,2,3] [8] [] t30308 = true := by
  decide +kernel
def t30307 : CertTree := (.conflictDup 3 5 8 11)
theorem t30307_ok : checkTreeNode 12 85 9 [1,0,0,7,6,4,0,0,8,2,3] [] [] t30307 = true := by
  decide +kernel
def t30306 : CertTree := (.branch false t56681 [(1,t56682),(2,t56683),(6,t56684),(8,t56685)])
theorem t30306_ok : checkTreeNode 12 85 9 [1,0,0,7,6,4,0,8,0,2,3] [] [] t30306 = true := by
  dsimp only [t30306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56681_ok,t56682_ok,t56683_ok,t56684_ok,t56685_ok]
  decide +kernel
def t30305 : CertTree := (.dual 10001 [(625,p 0xbae5a0e290610828841079a3082),(1042,p 0x5c842038a1082),(833,p 0x842038a1082)] [])
theorem t30305_ok : checkTreeNode 12 85 9 [1,0,0,7,6,4,8,0,0,2,3] [] [] t30305 = true := by
  decide +kernel
def t30304 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t30304_ok : checkTreeNode 12 85 9 [1,0,8,7,6,4,0,0,0,2,3] [] [] t30304 = true := by
  decide +kernel
def t30303 : CertTree := (.advance 0 2 t56680)
theorem t30303_ok : checkTreeNode 12 85 9 [1,8,0,7,6,4,0,0,0,2,3] [] [] t30303 = true := by
  dsimp only [t30303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56680_ok]
  decide +kernel
def t30302 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t30302_ok : checkTreeNode 12 85 9 [1,0,0,7,6,4,0,0,0,2,3] [8] [] t30302 = true := by
  decide +kernel
def t30301 : CertTree := (.conflictDup 4 6 8 10)
theorem t30301_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,0,0,8,2,3] [] [] t30301 = true := by
  decide +kernel
def t30300 : CertTree := (.branch false t56675 [(1,t56676),(3,t56677),(6,t56678),(8,t56679)])
theorem t30300_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,0,8,0,2,3] [] [] t30300 = true := by
  dsimp only [t30300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56675_ok,t56676_ok,t56677_ok,t56678_ok,t56679_ok]
  decide +kernel
def t30299 : CertTree := (.branch false t56670 [(1,t56671),(3,t56672),(7,t56673),(8,t56674)])
theorem t30299_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,8,0,0,2,3] [] [] t30299 = true := by
  dsimp only [t30299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56670_ok,t56671_ok,t56672_ok,t56673_ok,t56674_ok]
  decide +kernel
def t30298 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t30298_ok : checkTreeNode 12 85 9 [1,0,7,8,6,4,0,0,0,2,3] [] [] t30298 = true := by
  decide +kernel
def t30297 : CertTree := (.advance 0 2 t56669)
theorem t30297_ok : checkTreeNode 12 85 9 [1,8,7,0,6,4,0,0,0,2,3] [] [] t30297 = true := by
  dsimp only [t30297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56669_ok]
  decide +kernel
def t30296 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t30296_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,0,0,0,2,3] [8] [] t30296 = true := by
  decide +kernel
def t30295 : CertTree := (.branch false t56663 [(2,t56664),(3,t56665),(6,t56666),(7,t56667),(8,t56668)])
theorem t30295_ok : checkTreeNode 12 85 9 [1,7,0,0,6,4,0,0,0,2,3] [] [] t30295 = true := by
  dsimp only [t30295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56663_ok,t56664_ok,t56665_ok,t56666_ok,t56667_ok,t56668_ok]
  decide +kernel
def t15313 : CertTree := (.dual 10007 [(132,p 0xbae59cc2ce52279a3082),(789,p 0xba239cc1ce51a48e1882),(1053,p 0xa9e39cc1ce51a48e1882),(658,p 0x44f1ce61238a1082)] [])
theorem t15313_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,0,7,2,3] [] [] t15313 = true := by
  decide +kernel
def t15312 : CertTree := (.branch false t30314 [(1,t30315),(2,t30316),(3,t30317),(6,t30318),(8,t30319)])
theorem t15312_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,7,0,2,3] [] [] t15312 = true := by
  dsimp only [t15312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30314_ok,t30315_ok,t30316_ok,t30317_ok,t30318_ok,t30319_ok]
  decide +kernel
def t15311 : CertTree := (.branch false t30308 [(1,t30309),(2,t30310),(3,t30311),(7,t30312),(8,t30313)])
theorem t15311_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,7,0,0,2,3] [] [] t15311 = true := by
  dsimp only [t15311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30308_ok,t30309_ok,t30310_ok,t30311_ok,t30312_ok,t30313_ok]
  decide +kernel
def t15310 : CertTree := (.branch false t30302 [(1,t30303),(2,t30304),(6,t30305),(7,t30306),(8,t30307)])
theorem t15310_ok : checkTreeNode 12 85 8 [1,0,0,7,6,4,0,0,0,2,3] [] [] t15310 = true := by
  dsimp only [t15310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30302_ok,t30303_ok,t30304_ok,t30305_ok,t30306_ok,t30307_ok]
  decide +kernel
def t15309 : CertTree := (.branch false t30296 [(1,t30297),(3,t30298),(6,t30299),(7,t30300),(8,t30301)])
theorem t15309_ok : checkTreeNode 12 85 8 [1,0,7,0,6,4,0,0,0,2,3] [] [] t15309 = true := by
  dsimp only [t15309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30296_ok,t30297_ok,t30298_ok,t30299_ok,t30300_ok,t30301_ok]
  decide +kernel
def t15308 : CertTree := (.advance 0 2 t30295)
theorem t15308_ok : checkTreeNode 12 85 8 [1,7,0,0,6,4,0,0,0,2,3] [] [] t15308 = true := by
  dsimp only [t15308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30295_ok]
  decide +kernel
def t15307 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t15307_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,0,0,2,3] [7] [] t15307 = true := by
  decide +kernel
def t7173 : CertTree := (.branch false t15307 [(1,t15308),(2,t15309),(3,t15310),(6,t15311),(7,t15312),(8,t15313)])
theorem t7173_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,0,0,2,3] [] [] t7173 = true := by
  dsimp only [t7173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15307_ok,t15308_ok,t15309_ok,t15310_ok,t15311_ok,t15312_ok,t15313_ok]
  decide +kernel
end Pure12L85
