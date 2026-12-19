import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220310 : CertTree := (.conflictDup 4 7 8 10)
theorem t220310_ok : checkTreeNode 11 72 15 [1,2,8,0,4,9,7,5,14,6] [] [] t220310 = true := by
  decide +kernel
def t220309 : CertTree := (.conflictDup 0 4 4 8)
theorem t220309_ok : checkTreeNode 11 72 15 [1,2,8,14,4,9,7,5,0,6] [] [] t220309 = true := by
  decide +kernel
def t220308 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220308_ok : checkTreeNode 11 72 15 [1,2,8,0,4,9,7,5,0,6] [14] [] t220308 = true := by
  decide +kernel
def t220307 : CertTree := (.conflictDup 1 6 6 10)
theorem t220307_ok : checkTreeNode 11 72 15 [1,2,7,14,4,8,13,5,11,6] [] [] t220307 = true := by
  decide +kernel
def t220306 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220306_ok : checkTreeNode 11 72 15 [1,2,7,0,4,8,13,5,11,6] [14] [] t220306 = true := by
  decide +kernel
def t220305 : CertTree := (.conflictDup 2 4 6 9)
theorem t220305_ok : checkTreeNode 11 72 15 [1,2,14,9,4,6,11,5,7,8] [] [] t220305 = true := by
  decide +kernel
def t220304 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220304_ok : checkTreeNode 11 72 15 [1,2,0,9,4,6,11,5,7,8] [14] [] t220304 = true := by
  decide +kernel
def t207637 : CertTree := (.conflictDup 5 7 7 10)
theorem t207637_ok : checkTreeNode 11 72 14 [1,2,8,0,4,13,7,5,9,6] [] [] t207637 = true := by
  decide +kernel
def t207636 : CertTree := (.conflictDup 1 5 6 10)
theorem t207636_ok : checkTreeNode 11 72 14 [1,2,8,13,4,0,7,5,9,6] [] [] t207636 = true := by
  decide +kernel
def t207635 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207635_ok : checkTreeNode 11 72 14 [1,2,8,0,4,0,7,5,9,6] [13] [] t207635 = true := by
  decide +kernel
def t207634 : CertTree := (.branch false t220308 [(3,t220309),(8,t220310)])
theorem t207634_ok : checkTreeNode 11 72 14 [1,2,8,0,4,9,7,5,0,6] [] [] t207634 = true := by
  dsimp only [t207634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220308_ok,t220309_ok,t220310_ok]
  decide +kernel
def t207633 : CertTree := (.branch false t220306 [(3,t220307)])
theorem t207633_ok : checkTreeNode 11 72 14 [1,2,7,0,4,8,13,5,11,6] [] [] t207633 = true := by
  dsimp only [t207633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220306_ok,t220307_ok]
  decide +kernel
def t207632 : CertTree := (.conflictDup 3 5 8 10)
theorem t207632_ok : checkTreeNode 11 72 14 [1,2,7,13,4,8,0,5,11,6] [] [] t207632 = true := by
  decide +kernel
def t207631 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207631_ok : checkTreeNode 11 72 14 [1,2,7,0,4,8,0,5,11,6] [13] [] t207631 = true := by
  decide +kernel
def t207630 : CertTree := (.conflictDup 5 7 8 10)
theorem t207630_ok : checkTreeNode 11 72 14 [1,2,7,0,4,8,11,5,13,6] [] [] t207630 = true := by
  decide +kernel
def t207629 : CertTree := (.conflictDup 2 5 5 8)
theorem t207629_ok : checkTreeNode 11 72 14 [1,2,7,13,4,8,11,5,0,6] [] [] t207629 = true := by
  decide +kernel
def t207628 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207628_ok : checkTreeNode 11 72 14 [1,2,7,0,4,8,11,5,0,6] [13] [] t207628 = true := by
  decide +kernel
def t207627 : CertTree := (.branch false t220304 [(2,t220305)])
theorem t207627_ok : checkTreeNode 11 72 14 [1,2,0,9,4,6,11,5,7,8] [] [] t207627 = true := by
  dsimp only [t207627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220304_ok,t220305_ok]
  decide +kernel
def t183306 : CertTree := (.branch false t207635 [(3,t207636),(5,t207637)])
theorem t183306_ok : checkTreeNode 11 72 13 [1,2,8,0,4,0,7,5,9,6] [] [] t183306 = true := by
  dsimp only [t183306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207635_ok,t207636_ok,t207637_ok]
  decide +kernel
def t183305 : CertTree := (.advance 4 6 t207634)
theorem t183305_ok : checkTreeNode 11 72 13 [1,2,8,0,4,9,7,5,0,6] [] [] t183305 = true := by
  dsimp only [t183305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207634_ok]
  decide +kernel
def t183304 : CertTree := (.conflictDup 4 6 6 8)
theorem t183304_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,11,5,8,6] [] [] t183304 = true := by
  decide +kernel
def t183303 : CertTree := (.conflictDup 2 4 7 10)
theorem t183303_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,11,5,8,6] [] [] t183303 = true := by
  decide +kernel
def t183302 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183302_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,11,5,8,6] [12] [] t183302 = true := by
  decide +kernel
def t183301 : CertTree := (.conflictDup 4 6 7 9)
theorem t183301_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,8,5,11,6] [] [] t183301 = true := by
  decide +kernel
def t183300 : CertTree := (.conflictDup 0 4 7 10)
theorem t183300_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,8,5,11,6] [] [] t183300 = true := by
  decide +kernel
def t183299 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183299_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,8,5,11,6] [12] [] t183299 = true := by
  decide +kernel
def t183298 : CertTree := (.conflictDup 4 7 7 10)
theorem t183298_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,8,5,12,6] [] [] t183298 = true := by
  decide +kernel
def t183297 : CertTree := (.conflictDup 2 4 5 7)
theorem t183297_ok : checkTreeNode 11 72 13 [1,2,7,12,4,11,8,5,0,6] [] [] t183297 = true := by
  decide +kernel
def t183296 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183296_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,8,5,0,6] [12] [] t183296 = true := by
  decide +kernel
def t183295 : CertTree := (.branch false t207631 [(3,t207632),(6,t207633)])
theorem t183295_ok : checkTreeNode 11 72 13 [1,2,7,0,4,8,0,5,11,6] [] [] t183295 = true := by
  dsimp only [t183295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207631_ok,t207632_ok,t207633_ok]
  decide +kernel
def t183294 : CertTree := (.branch false t207628 [(3,t207629),(8,t207630)])
theorem t183294_ok : checkTreeNode 11 72 13 [1,2,7,0,4,8,11,5,0,6] [] [] t183294 = true := by
  dsimp only [t183294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207628_ok,t207629_ok,t207630_ok]
  decide +kernel
def t183293 : CertTree := (.advance 3 5 t207627)
theorem t183293_ok : checkTreeNode 11 72 13 [1,2,0,9,4,6,11,5,7,8] [] [] t183293 = true := by
  dsimp only [t183293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207627_ok]
  decide +kernel
def t150660 : CertTree := (.advance 6 8 t183306)
theorem t150660_ok : checkTreeNode 11 72 12 [1,2,8,0,4,0,7,5,9,6] [] [] t150660 = true := by
  dsimp only [t150660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183306_ok]
  decide +kernel
def t150659 : CertTree := (.advance 6 8 t183305)
theorem t150659_ok : checkTreeNode 11 72 12 [1,2,8,0,4,9,7,5,0,6] [] [] t150659 = true := by
  dsimp only [t150659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183305_ok]
  decide +kernel
def t150658 : CertTree := (.branch false t183302 [(3,t183303),(5,t183304)])
theorem t150658_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,11,5,8,6] [] [] t150658 = true := by
  dsimp only [t150658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183302_ok,t183303_ok,t183304_ok]
  decide +kernel
def t150657 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t150657_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,0,5,8,6] [] [] t150657 = true := by
  decide +kernel
def t150656 : CertTree := (.dual 4 [(4,p 0x1e318c)] [])
theorem t150656_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,0,5,8,6] [] [] t150656 = true := by
  decide +kernel
def t150655 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t150655_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,0,5,8,6] [11] [] t150655 = true := by
  decide +kernel
def t150654 : CertTree := (.branch false t183299 [(3,t183300),(5,t183301)])
theorem t150654_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,8,5,11,6] [] [] t150654 = true := by
  dsimp only [t150654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183299_ok,t183300_ok,t183301_ok]
  decide +kernel
def t150653 : CertTree := (.branch false t183296 [(3,t183297),(8,t183298)])
theorem t150653_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,8,5,0,6] [] [] t150653 = true := by
  dsimp only [t150653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183296_ok,t183297_ok,t183298_ok]
  decide +kernel
def t150652 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t150652_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,8,5,0,6] [] [] t150652 = true := by
  decide +kernel
def t150651 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t150651_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,8,5,0,6] [11] [] t150651 = true := by
  decide +kernel
def t150650 : CertTree := (.advance 4 6 t183295)
theorem t150650_ok : checkTreeNode 11 72 12 [1,2,7,0,4,8,0,5,11,6] [] [] t150650 = true := by
  dsimp only [t150650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183295_ok]
  decide +kernel
def t150649 : CertTree := (.advance 4 6 t183294)
theorem t150649_ok : checkTreeNode 11 72 12 [1,2,7,0,4,8,11,5,0,6] [] [] t150649 = true := by
  dsimp only [t150649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183294_ok]
  decide +kernel
def t150648 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(3333,p 0x4a52)] [])
theorem t150648_ok : checkTreeNode 11 72 12 [1,2,7,11,4,8,0,5,0,6] [] [] t150648 = true := by
  decide +kernel
def t150647 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150647_ok : checkTreeNode 11 72 12 [1,2,7,0,4,8,0,5,0,6] [11] [] t150647 = true := by
  decide +kernel
def t150646 : CertTree := (.conflictDup 6 8 8 10)
theorem t150646_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,11,5,9,7] [] [] t150646 = true := by
  decide +kernel
def t150645 : CertTree := (.conflictDup 1 4 7 10)
theorem t150645_ok : checkTreeNode 11 72 12 [1,2,11,8,4,6,0,5,9,7] [] [] t150645 = true := by
  decide +kernel
def t150644 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150644_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,0,5,9,7] [11] [] t150644 = true := by
  decide +kernel
def t150643 : CertTree := (.advance 7 9 t183293)
theorem t150643_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,11,5,7,8] [] [] t150643 = true := by
  dsimp only [t150643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183293_ok]
  decide +kernel
def t150642 : CertTree := (.conflictDup 2 4 7 10)
theorem t150642_ok : checkTreeNode 11 72 12 [1,2,11,9,4,6,0,5,7,8] [] [] t150642 = true := by
  decide +kernel
def t150641 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150641_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,0,5,7,8] [11] [] t150641 = true := by
  decide +kernel
def t150640 : CertTree := (.conflictDup 4 6 8 10)
theorem t150640_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,9,5,8,7] [] [] t150640 = true := by
  decide +kernel
def t150639 : CertTree := (.conflictDup 0 4 7 10)
theorem t150639_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,9,5,8,7] [] [] t150639 = true := by
  decide +kernel
def t150638 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150638_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,9,5,8,7] [11] [] t150638 = true := by
  decide +kernel
def t150637 : CertTree := (.conflictDup 3 6 7 10)
theorem t150637_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,8,5,9,7] [] [] t150637 = true := by
  decide +kernel
def t150636 : CertTree := (.conflictDup 2 5 7 10)
theorem t150636_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,8,5,9,7] [] [] t150636 = true := by
  decide +kernel
def t150635 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150635_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,8,5,9,7] [11] [] t150635 = true := by
  decide +kernel
def t150634 : CertTree := (.conflictDup 6 8 8 10)
theorem t150634_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,11,5,9,7] [] [] t150634 = true := by
  decide +kernel
def t150633 : CertTree := (.conflictDup 2 5 7 10)
theorem t150633_ok : checkTreeNode 11 72 12 [1,2,11,6,4,8,0,5,9,7] [] [] t150633 = true := by
  decide +kernel
def t150632 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150632_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,0,5,9,7] [11] [] t150632 = true := by
  decide +kernel
def t150631 : CertTree := (.conflictDup 4 6 8 10)
theorem t150631_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,9,5,7,8] [] [] t150631 = true := by
  decide +kernel
def t150630 : CertTree := (.conflictDup 0 4 7 10)
theorem t150630_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,9,5,7,8] [] [] t150630 = true := by
  decide +kernel
def t150629 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150629_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,9,5,7,8] [11] [] t150629 = true := by
  decide +kernel
def t150628 : CertTree := (.conflictDup 5 7 7 10)
theorem t150628_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,11,5,7,8] [] [] t150628 = true := by
  decide +kernel
def t150627 : CertTree := (.conflictDup 0 4 7 10)
theorem t150627_ok : checkTreeNode 11 72 12 [1,2,11,6,4,9,0,5,7,8] [] [] t150627 = true := by
  decide +kernel
def t150626 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150626_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,0,5,7,8] [11] [] t150626 = true := by
  decide +kernel
def t111822 : CertTree := (.advance 0 3 t150660)
theorem t111822_ok : checkTreeNode 11 72 11 [1,2,8,0,4,0,7,5,9,6] [] [] t111822 = true := by
  dsimp only [t111822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150660_ok]
  decide +kernel
def t111821 : CertTree := (.advance 0 3 t150659)
theorem t111821_ok : checkTreeNode 11 72 11 [1,2,8,0,4,9,7,5,0,6] [] [] t111821 = true := by
  dsimp only [t111821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150659_ok]
  decide +kernel
def t111820 : CertTree := (.conflictDup 6 8 8 10)
theorem t111820_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,10,5,9,6] [] [] t111820 = true := by
  decide +kernel
def t111819 : CertTree := (.conflictDup 1 4 7 10)
theorem t111819_ok : checkTreeNode 11 72 11 [1,2,10,8,4,7,0,5,9,6] [] [] t111819 = true := by
  decide +kernel
def t111818 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111818_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,0,5,9,6] [10] [] t111818 = true := by
  decide +kernel
def t111817 : CertTree := (.conflictDup 5 7 8 10)
theorem t111817_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,9,5,10,6] [] [] t111817 = true := by
  decide +kernel
def t111816 : CertTree := (.conflictDup 0 4 5 8)
theorem t111816_ok : checkTreeNode 11 72 11 [1,2,10,8,4,7,9,5,0,6] [] [] t111816 = true := by
  decide +kernel
def t111815 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111815_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,9,5,0,6] [10] [] t111815 = true := by
  decide +kernel
def t111814 : CertTree := (.conflictDup 4 6 7 9)
theorem t111814_ok : checkTreeNode 11 72 11 [1,2,0,7,4,10,8,5,9,6] [] [] t111814 = true := by
  decide +kernel
def t111813 : CertTree := (.conflictDup 0 4 7 10)
theorem t111813_ok : checkTreeNode 11 72 11 [1,2,10,7,4,0,8,5,9,6] [] [] t111813 = true := by
  decide +kernel
def t111812 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111812_ok : checkTreeNode 11 72 11 [1,2,0,7,4,0,8,5,9,6] [10] [] t111812 = true := by
  decide +kernel
def t111811 : CertTree := (.conflictDup 6 8 8 10)
theorem t111811_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,10,5,9,6] [] [] t111811 = true := by
  decide +kernel
def t111810 : CertTree := (.conflictDup 0 4 7 10)
theorem t111810_ok : checkTreeNode 11 72 11 [1,2,10,7,4,8,0,5,9,6] [] [] t111810 = true := by
  decide +kernel
def t111809 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111809_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,0,5,9,6] [10] [] t111809 = true := by
  decide +kernel
def t111808 : CertTree := (.conflictDup 4 7 7 10)
theorem t111808_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,9,5,10,6] [] [] t111808 = true := by
  decide +kernel
def t111807 : CertTree := (.conflictDup 2 4 5 7)
theorem t111807_ok : checkTreeNode 11 72 11 [1,2,10,7,4,8,9,5,0,6] [] [] t111807 = true := by
  decide +kernel
def t111806 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111806_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,9,5,0,6] [10] [] t111806 = true := by
  decide +kernel
def t111805 : CertTree := (.branch false t150655 [(3,t150656),(5,t150657),(6,t150658)])
theorem t111805_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,0,5,8,6] [] [] t111805 = true := by
  dsimp only [t111805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150655_ok,t150656_ok,t150657_ok,t150658_ok]
  decide +kernel
def t111804 : CertTree := (.branch false t150651 [(3,t150652),(5,t150653),(8,t150654)])
theorem t111804_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,8,5,0,6] [] [] t111804 = true := by
  dsimp only [t111804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150651_ok,t150652_ok,t150653_ok,t150654_ok]
  decide +kernel
def t111803 : CertTree := (.branch false t150647 [(3,t150648),(6,t150649),(8,t150650)])
theorem t111803_ok : checkTreeNode 11 72 11 [1,2,7,0,4,8,0,5,0,6] [] [] t111803 = true := by
  dsimp only [t111803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150647_ok,t150648_ok,t150649_ok,t150650_ok]
  decide +kernel
def t111802 : CertTree := (.conflictDup 3 5 6 8)
theorem t111802_ok : checkTreeNode 11 72 11 [1,2,0,10,4,8,9,5,6,7] [] [] t111802 = true := by
  decide +kernel
def t111801 : CertTree := (.conflictDup 0 3 8 10)
theorem t111801_ok : checkTreeNode 11 72 11 [1,2,10,0,4,8,9,5,6,7] [] [] t111801 = true := by
  decide +kernel
def t111800 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t111800_ok : checkTreeNode 11 72 11 [1,2,0,0,4,8,9,5,6,7] [10] [] t111800 = true := by
  decide +kernel
def t111799 : CertTree := (.conflictDup 4 6 6 8)
theorem t111799_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,9,5,6,7] [] [] t111799 = true := by
  decide +kernel
def t111798 : CertTree := (.conflictDup 0 3 8 10)
theorem t111798_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,9,5,6,7] [] [] t111798 = true := by
  decide +kernel
def t111797 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111797_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,9,5,6,7] [10] [] t111797 = true := by
  decide +kernel
def t111796 : CertTree := (.conflictDup 4 6 8 10)
theorem t111796_ok : checkTreeNode 11 72 11 [1,2,0,9,4,10,7,5,6,8] [] [] t111796 = true := by
  decide +kernel
def t111795 : CertTree := (.conflictDup 2 4 7 10)
theorem t111795_ok : checkTreeNode 11 72 11 [1,2,10,9,4,0,7,5,6,8] [] [] t111795 = true := by
  decide +kernel
def t111794 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111794_ok : checkTreeNode 11 72 11 [1,2,0,9,4,0,7,5,6,8] [10] [] t111794 = true := by
  decide +kernel
def t111793 : CertTree := (.conflictDup 5 7 8 10)
theorem t111793_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,6,5,9,7] [] [] t111793 = true := by
  decide +kernel
def t111792 : CertTree := (.conflictDup 0 4 7 10)
theorem t111792_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,6,5,9,7] [] [] t111792 = true := by
  decide +kernel
def t111791 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111791_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,6,5,9,7] [10] [] t111791 = true := by
  decide +kernel
def t111790 : CertTree := (.conflictDup 4 7 7 10)
theorem t111790_ok : checkTreeNode 11 72 11 [1,2,0,9,4,10,6,5,7,8] [] [] t111790 = true := by
  decide +kernel
def t111789 : CertTree := (.conflictDup 1 3 7 9)
theorem t111789_ok : checkTreeNode 11 72 11 [1,2,10,9,4,0,6,5,7,8] [] [] t111789 = true := by
  decide +kernel
def t111788 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111788_ok : checkTreeNode 11 72 11 [1,2,0,9,4,0,6,5,7,8] [10] [] t111788 = true := by
  decide +kernel
def t111787 : CertTree := (.branch false t150644 [(2,t150645),(6,t150646)])
theorem t111787_ok : checkTreeNode 11 72 11 [1,2,0,8,4,6,0,5,9,7] [] [] t111787 = true := by
  dsimp only [t111787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150644_ok,t150645_ok,t150646_ok]
  decide +kernel
def t111786 : CertTree := (.branch false t150641 [(2,t150642),(6,t150643)])
theorem t111786_ok : checkTreeNode 11 72 11 [1,2,0,9,4,6,0,5,7,8] [] [] t111786 = true := by
  dsimp only [t111786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150641_ok,t150642_ok,t150643_ok]
  decide +kernel
def t111785 : CertTree := (.branch false t150638 [(2,t150639),(5,t150640)])
theorem t111785_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,9,5,8,7] [] [] t111785 = true := by
  dsimp only [t111785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150638_ok,t150639_ok,t150640_ok]
  decide +kernel
def t111784 : CertTree := (.branch false t150635 [(2,t150636),(5,t150637)])
theorem t111784_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,8,5,9,7] [] [] t111784 = true := by
  dsimp only [t111784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150635_ok,t150636_ok,t150637_ok]
  decide +kernel
def t111783 : CertTree := (.branch false t150632 [(2,t150633),(6,t150634)])
theorem t111783_ok : checkTreeNode 11 72 11 [1,2,0,6,4,8,0,5,9,7] [] [] t111783 = true := by
  dsimp only [t111783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150632_ok,t150633_ok,t150634_ok]
  decide +kernel
def t111782 : CertTree := (.branch false t150629 [(2,t150630),(5,t150631)])
theorem t111782_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,9,5,7,8] [] [] t111782 = true := by
  dsimp only [t111782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150629_ok,t150630_ok,t150631_ok]
  decide +kernel
def t111781 : CertTree := (.branch false t150626 [(2,t150627),(6,t150628)])
theorem t111781_ok : checkTreeNode 11 72 11 [1,2,0,6,4,9,0,5,7,8] [] [] t111781 = true := by
  dsimp only [t111781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150626_ok,t150627_ok,t150628_ok]
  decide +kernel
def t72232 : CertTree := (.conflictDup 4 6 7 9)
theorem t72232_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,7,5,8,6] [] [] t72232 = true := by
  decide +kernel
def t72231 : CertTree := (.conflictDup 3 5 7 9)
theorem t72231_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,7,5,8,6] [] [] t72231 = true := by
  decide +kernel
def t72230 : CertTree := (.conflictDup 0 3 6 8)
theorem t72230_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,7,5,8,6] [] [] t72230 = true := by
  decide +kernel
def t72229 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72229_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,7,5,8,6] [9] [] t72229 = true := by
  decide +kernel
def t72228 : CertTree := (.advance 1 3 t111822)
theorem t72228_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,7,5,9,6] [] [] t72228 = true := by
  dsimp only [t72228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111822_ok]
  decide +kernel
def t72227 : CertTree := (.advance 1 3 t111821)
theorem t72227_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,7,5,0,6] [] [] t72227 = true := by
  dsimp only [t72227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111821_ok]
  decide +kernel
def t72226 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t72226_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,7,5,0,6] [] [] t72226 = true := by
  decide +kernel
def t72225 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t72225_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,7,5,0,6] [9] [] t72225 = true := by
  decide +kernel
def t72224 : CertTree := (.conflictDup 6 8 8 10)
theorem t72224_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,9,5,8,6] [] [] t72224 = true := by
  decide +kernel
def t72223 : CertTree := (.conflictDup 3 5 7 9)
theorem t72223_ok : checkTreeNode 11 72 10 [1,2,0,9,4,7,0,5,8,6] [] [] t72223 = true := by
  decide +kernel
def t72222 : CertTree := (.conflictDup 1 3 4 6)
theorem t72222_ok : checkTreeNode 11 72 10 [1,2,9,0,4,7,0,5,8,6] [] [] t72222 = true := by
  decide +kernel
def t72221 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72221_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,0,5,8,6] [9] [] t72221 = true := by
  decide +kernel
def t72220 : CertTree := (.conflictDup 5 7 8 10)
theorem t72220_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,8,5,9,6] [] [] t72220 = true := by
  decide +kernel
def t72219 : CertTree := (.conflictDup 3 5 6 8)
theorem t72219_ok : checkTreeNode 11 72 10 [1,2,0,9,4,7,8,5,0,6] [] [] t72219 = true := by
  decide +kernel
def t72218 : CertTree := (.conflictDup 1 3 4 6)
theorem t72218_ok : checkTreeNode 11 72 10 [1,2,9,0,4,7,8,5,0,6] [] [] t72218 = true := by
  decide +kernel
def t72217 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72217_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,8,5,0,6] [9] [] t72217 = true := by
  decide +kernel
def t72216 : CertTree := (.branch false t111818 [(2,t111819),(6,t111820)])
theorem t72216_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,0,5,9,6] [] [] t72216 = true := by
  dsimp only [t72216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111818_ok,t111819_ok,t111820_ok]
  decide +kernel
def t72215 : CertTree := (.branch false t111815 [(2,t111816),(8,t111817)])
theorem t72215_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,9,5,0,6] [] [] t72215 = true := by
  dsimp only [t72215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111815_ok,t111816_ok,t111817_ok]
  decide +kernel
def t72214 : CertTree := (.conflictDup 1 3 4 6)
theorem t72214_ok : checkTreeNode 11 72 10 [1,2,9,8,4,7,0,5,0,6] [] [] t72214 = true := by
  decide +kernel
def t72213 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72213_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,0,5,0,6] [9] [] t72213 = true := by
  decide +kernel
def t72212 : CertTree := (.conflictDup 6 8 8 10)
theorem t72212_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,9,5,8,6] [] [] t72212 = true := by
  decide +kernel
def t72211 : CertTree := (.conflictDup 4 6 7 9)
theorem t72211_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,0,5,8,6] [] [] t72211 = true := by
  decide +kernel
def t72210 : CertTree := (.conflictDup 0 4 7 10)
theorem t72210_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,0,5,8,6] [] [] t72210 = true := by
  decide +kernel
def t72209 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t72209_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,0,5,8,6] [9] [] t72209 = true := by
  decide +kernel
def t72208 : CertTree := (.branch false t111812 [(2,t111813),(5,t111814)])
theorem t72208_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,8,5,9,6] [] [] t72208 = true := by
  dsimp only [t72208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111812_ok,t111813_ok,t111814_ok]
  decide +kernel
def t72207 : CertTree := (.conflictDup 4 6 6 8)
theorem t72207_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,8,5,0,6] [] [] t72207 = true := by
  decide +kernel
def t72206 : CertTree := (.conflictDup 1 3 3 5)
theorem t72206_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,8,5,0,6] [] [] t72206 = true := by
  decide +kernel
def t72205 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72205_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,8,5,0,6] [9] [] t72205 = true := by
  decide +kernel
def t72204 : CertTree := (.branch false t111809 [(2,t111810),(6,t111811)])
theorem t72204_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,0,5,9,6] [] [] t72204 = true := by
  dsimp only [t72204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111809_ok,t111810_ok,t111811_ok]
  decide +kernel
def t72203 : CertTree := (.branch false t111806 [(2,t111807),(8,t111808)])
theorem t72203_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,9,5,0,6] [] [] t72203 = true := by
  dsimp only [t72203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111806_ok,t111807_ok,t111808_ok]
  decide +kernel
def t72202 : CertTree := (.conflictDup 0 3 4 6)
theorem t72202_ok : checkTreeNode 11 72 10 [1,2,9,7,4,8,0,5,0,6] [] [] t72202 = true := by
  decide +kernel
def t72201 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72201_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,0,5,0,6] [9] [] t72201 = true := by
  decide +kernel
def t72200 : CertTree := (.advance 0 3 t111805)
theorem t72200_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,0,5,8,6] [] [] t72200 = true := by
  dsimp only [t72200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111805_ok]
  decide +kernel
def t72199 : CertTree := (.advance 0 3 t111804)
theorem t72199_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,8,5,0,6] [] [] t72199 = true := by
  dsimp only [t72199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111804_ok]
  decide +kernel
def t72198 : CertTree := (.advance 0 3 t111803)
theorem t72198_ok : checkTreeNode 11 72 10 [1,2,7,0,4,8,0,5,0,6] [] [] t72198 = true := by
  dsimp only [t72198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111803_ok]
  decide +kernel
def t72197 : CertTree := (.branch false t111800 [(2,t111801),(3,t111802)])
theorem t72197_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,9,5,6,7] [] [] t72197 = true := by
  dsimp only [t72197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111800_ok,t111801_ok,t111802_ok]
  decide +kernel
def t72196 : CertTree := (.conflictDup 3 5 8 10)
theorem t72196_ok : checkTreeNode 11 72 10 [1,2,0,9,4,8,0,5,6,7] [] [] t72196 = true := by
  decide +kernel
def t72195 : CertTree := (.conflictDup 1 3 7 9)
theorem t72195_ok : checkTreeNode 11 72 10 [1,2,9,0,4,8,0,5,6,7] [] [] t72195 = true := by
  decide +kernel
def t72194 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72194_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,0,5,6,7] [9] [] t72194 = true := by
  decide +kernel
def t72193 : CertTree := (.branch false t111797 [(2,t111798),(5,t111799)])
theorem t72193_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,9,5,6,7] [] [] t72193 = true := by
  dsimp only [t72193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111797_ok,t111798_ok,t111799_ok]
  decide +kernel
def t72192 : CertTree := (.conflictDup 4 6 8 10)
theorem t72192_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,0,5,6,7] [] [] t72192 = true := by
  decide +kernel
def t72191 : CertTree := (.conflictDup 1 3 7 9)
theorem t72191_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,0,5,6,7] [] [] t72191 = true := by
  decide +kernel
def t72190 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t72190_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,0,5,6,7] [9] [] t72190 = true := by
  decide +kernel
def t72189 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(1667,p 0x2908)] [])
theorem t72189_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,7,5,6,8] [] [] t72189 = true := by
  decide +kernel
def t72188 : CertTree := (.branch false t111794 [(2,t111795),(5,t111796)])
theorem t72188_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,7,5,6,8] [] [] t72188 = true := by
  dsimp only [t72188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111794_ok,t111795_ok,t111796_ok]
  decide +kernel
def t72187 : CertTree := (.conflictDup 1 3 7 9)
theorem t72187_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,7,5,6,8] [] [] t72187 = true := by
  decide +kernel
def t72186 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72186_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,7,5,6,8] [9] [] t72186 = true := by
  decide +kernel
def t72185 : CertTree := (.conflictDup 5 7 8 10)
theorem t72185_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,6,5,8,7] [] [] t72185 = true := by
  decide +kernel
def t72184 : CertTree := (.conflictDup 3 5 7 9)
theorem t72184_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,6,5,8,7] [] [] t72184 = true := by
  decide +kernel
def t72183 : CertTree := (.conflictDup 1 3 6 8)
theorem t72183_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,6,5,8,7] [] [] t72183 = true := by
  decide +kernel
def t72182 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72182_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,6,5,8,7] [9] [] t72182 = true := by
  decide +kernel
def t72181 : CertTree := (.conflictDup 5 7 7 9)
theorem t72181_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,6,5,9,7] [] [] t72181 = true := by
  decide +kernel
def t72180 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t72180_ok : checkTreeNode 11 72 10 [1,2,0,9,4,8,6,5,0,7] [] [] t72180 = true := by
  decide +kernel
def t72179 : CertTree := (.conflictDup 1 3 6 8)
theorem t72179_ok : checkTreeNode 11 72 10 [1,2,9,0,4,8,6,5,0,7] [] [] t72179 = true := by
  decide +kernel
def t72178 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72178_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,6,5,0,7] [9] [] t72178 = true := by
  decide +kernel
def t72177 : CertTree := (.branch false t111791 [(2,t111792),(5,t111793)])
theorem t72177_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,6,5,9,7] [] [] t72177 = true := by
  dsimp only [t72177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111791_ok,t111792_ok,t111793_ok]
  decide +kernel
def t72176 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t72176_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,6,5,0,7] [] [] t72176 = true := by
  decide +kernel
def t72175 : CertTree := (.conflictDup 1 3 6 8)
theorem t72175_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,6,5,0,7] [] [] t72175 = true := by
  decide +kernel
def t72174 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72174_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,6,5,0,7] [9] [] t72174 = true := by
  decide +kernel
def t72173 : CertTree := (.conflictDup 5 7 8 10)
theorem t72173_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,6,5,7,8] [] [] t72173 = true := by
  decide +kernel
def t72172 : CertTree := (.branch false t111788 [(2,t111789),(5,t111790)])
theorem t72172_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,6,5,7,8] [] [] t72172 = true := by
  dsimp only [t72172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111788_ok,t111789_ok,t111790_ok]
  decide +kernel
def t72171 : CertTree := (.conflictDup 0 3 7 9)
theorem t72171_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,6,5,7,8] [] [] t72171 = true := by
  decide +kernel
def t72170 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72170_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,6,5,7,8] [9] [] t72170 = true := by
  decide +kernel
def t72169 : CertTree := (.conflictDup 5 7 8 10)
theorem t72169_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,9,5,8,7] [] [] t72169 = true := by
  decide +kernel
def t72168 : CertTree := (.conflictDup 3 5 7 9)
theorem t72168_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,0,5,8,7] [] [] t72168 = true := by
  decide +kernel
def t72167 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t72167_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,0,5,8,7] [] [] t72167 = true := by
  decide +kernel
def t72166 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72166_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,0,5,8,7] [9] [] t72166 = true := by
  decide +kernel
def t72165 : CertTree := (.conflictDup 5 7 7 9)
theorem t72165_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,8,5,9,7] [] [] t72165 = true := by
  decide +kernel
def t72164 : CertTree := (.conflictDup 3 5 6 8)
theorem t72164_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,8,5,0,7] [] [] t72164 = true := by
  decide +kernel
def t72163 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t72163_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,8,5,0,7] [] [] t72163 = true := by
  decide +kernel
def t72162 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72162_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,8,5,0,7] [9] [] t72162 = true := by
  decide +kernel
def t72161 : CertTree := (.advance 4 6 t111787)
theorem t72161_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,0,5,9,7] [] [] t72161 = true := by
  dsimp only [t72161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111787_ok]
  decide +kernel
def t72160 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t72160_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,9,5,0,7] [] [] t72160 = true := by
  decide +kernel
def t72159 : CertTree := (.conflictDup 0 3 3 5)
theorem t72159_ok : checkTreeNode 11 72 10 [1,2,9,8,4,6,0,5,0,7] [] [] t72159 = true := by
  decide +kernel
def t72158 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72158_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,0,5,0,7] [9] [] t72158 = true := by
  decide +kernel
def t72157 : CertTree := (.conflictDup 5 7 8 10)
theorem t72157_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,9,5,7,8] [] [] t72157 = true := by
  decide +kernel
def t72156 : CertTree := (.advance 4 6 t111786)
theorem t72156_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,0,5,7,8] [] [] t72156 = true := by
  dsimp only [t72156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111786_ok]
  decide +kernel
def t72155 : CertTree := (.conflictDup 0 3 7 9)
theorem t72155_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,0,5,7,8] [] [] t72155 = true := by
  decide +kernel
def t72154 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72154_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,0,5,7,8] [9] [] t72154 = true := by
  decide +kernel
def t72153 : CertTree := (.advance 3 5 t111785)
theorem t72153_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,9,5,8,7] [] [] t72153 = true := by
  dsimp only [t72153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111785_ok]
  decide +kernel
def t72152 : CertTree := (.conflictDup 4 6 7 9)
theorem t72152_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,0,5,8,7] [] [] t72152 = true := by
  decide +kernel
def t72151 : CertTree := (.conflictDup 2 4 8 10)
theorem t72151_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,0,5,8,7] [] [] t72151 = true := by
  decide +kernel
def t72150 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t72150_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,0,5,8,7] [9] [] t72150 = true := by
  decide +kernel
def t72149 : CertTree := (.advance 3 5 t111784)
theorem t72149_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,5,9,7] [] [] t72149 = true := by
  dsimp only [t72149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111784_ok]
  decide +kernel
def t72148 : CertTree := (.conflictDup 4 6 6 8)
theorem t72148_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,8,5,0,7] [] [] t72148 = true := by
  decide +kernel
def t72147 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t72147_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,8,5,0,7] [] [] t72147 = true := by
  decide +kernel
def t72146 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72146_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,5,0,7] [9] [] t72146 = true := by
  decide +kernel
def t72145 : CertTree := (.advance 3 5 t111783)
theorem t72145_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,0,5,9,7] [] [] t72145 = true := by
  dsimp only [t72145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111783_ok]
  decide +kernel
def t72144 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t72144_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,9,5,0,7] [] [] t72144 = true := by
  decide +kernel
def t72143 : CertTree := (.conflictDup 0 3 4 6)
theorem t72143_ok : checkTreeNode 11 72 10 [1,2,9,6,4,8,0,5,0,7] [] [] t72143 = true := by
  decide +kernel
def t72142 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72142_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,0,5,0,7] [9] [] t72142 = true := by
  decide +kernel
def t72141 : CertTree := (.advance 3 5 t111782)
theorem t72141_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,9,5,7,8] [] [] t72141 = true := by
  dsimp only [t72141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111782_ok]
  decide +kernel
def t72140 : CertTree := (.advance 3 5 t111781)
theorem t72140_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,0,5,7,8] [] [] t72140 = true := by
  dsimp only [t72140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111781_ok]
  decide +kernel
def t72139 : CertTree := (.conflictDup 2 4 8 10)
theorem t72139_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,0,5,7,8] [] [] t72139 = true := by
  decide +kernel
def t72138 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t72138_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,0,5,7,8] [9] [] t72138 = true := by
  decide +kernel
def t40043 : CertTree := (.conflictDup 6 8 8 10)
theorem t40043_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,8,5,7,6] [] [] t40043 = true := by
  decide +kernel
def t40042 : CertTree := (.conflictDup 4 6 7 9)
theorem t40042_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,0,5,7,6] [] [] t40042 = true := by
  decide +kernel
def t40041 : CertTree := (.conflictDup 3 5 7 9)
theorem t40041_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,0,5,7,6] [] [] t40041 = true := by
  decide +kernel
def t40040 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t40040_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,0,5,7,6] [] [] t40040 = true := by
  decide +kernel
def t40039 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40039_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,0,5,7,6] [8] [] t40039 = true := by
  decide +kernel
def t40038 : CertTree := (.branch false t72229 [(2,t72230),(3,t72231),(5,t72232)])
theorem t40038_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,5,8,6] [] [] t40038 = true := by
  dsimp only [t40038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72229_ok,t72230_ok,t72231_ok,t72232_ok]
  decide +kernel
def t40037 : CertTree := (.conflictDup 4 6 6 8)
theorem t40037_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,7,5,0,6] [] [] t40037 = true := by
  decide +kernel
def t40036 : CertTree := (.conflictDup 3 5 6 8)
theorem t40036_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,7,5,0,6] [] [] t40036 = true := by
  decide +kernel
def t40035 : CertTree := (.branch false t72225 [(3,t72226),(5,t72227),(8,t72228)])
theorem t40035_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,7,5,0,6] [] [] t40035 = true := by
  dsimp only [t40035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72225_ok,t72226_ok,t72227_ok,t72228_ok]
  decide +kernel
def t40034 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t40034_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,5,0,6] [8] [] t40034 = true := by
  decide +kernel
def t40033 : CertTree := (.branch false t72221 [(2,t72222),(3,t72223),(6,t72224)])
theorem t40033_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,0,5,8,6] [] [] t40033 = true := by
  dsimp only [t40033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72221_ok,t72222_ok,t72223_ok,t72224_ok]
  decide +kernel
def t40032 : CertTree := (.branch false t72217 [(2,t72218),(3,t72219),(8,t72220)])
theorem t40032_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,8,5,0,6] [] [] t40032 = true := by
  dsimp only [t40032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72217_ok,t72218_ok,t72219_ok,t72220_ok]
  decide +kernel
def t40031 : CertTree := (.branch false t72213 [(2,t72214),(6,t72215),(8,t72216)])
theorem t40031_ok : checkTreeNode 11 72 9 [1,2,0,8,4,7,0,5,0,6] [] [] t40031 = true := by
  dsimp only [t40031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72213_ok,t72214_ok,t72215_ok,t72216_ok]
  decide +kernel
def t40030 : CertTree := (.conflictDup 0 3 4 6)
theorem t40030_ok : checkTreeNode 11 72 9 [1,2,8,0,4,7,0,5,0,6] [] [] t40030 = true := by
  decide +kernel
def t40029 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40029_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,0,5,0,6] [8] [] t40029 = true := by
  decide +kernel
def t40028 : CertTree := (.branch false t72209 [(2,t72210),(5,t72211),(6,t72212)])
theorem t40028_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,0,5,8,6] [] [] t40028 = true := by
  dsimp only [t40028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72209_ok,t72210_ok,t72211_ok,t72212_ok]
  decide +kernel
def t40027 : CertTree := (.branch false t72205 [(2,t72206),(5,t72207),(8,t72208)])
theorem t40027_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,8,5,0,6] [] [] t40027 = true := by
  dsimp only [t40027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72205_ok,t72206_ok,t72207_ok,t72208_ok]
  decide +kernel
def t40026 : CertTree := (.branch false t72201 [(2,t72202),(6,t72203),(8,t72204)])
theorem t40026_ok : checkTreeNode 11 72 9 [1,2,0,7,4,8,0,5,0,6] [] [] t40026 = true := by
  dsimp only [t40026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72201_ok,t72202_ok,t72203_ok,t72204_ok]
  decide +kernel
def t40025 : CertTree := (.conflictDup 0 3 3 5)
theorem t40025_ok : checkTreeNode 11 72 9 [1,2,8,7,4,0,0,5,0,6] [] [] t40025 = true := by
  decide +kernel
def t40024 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t40024_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,0,5,0,6] [8] [] t40024 = true := by
  decide +kernel
def t40023 : CertTree := (.advance 1 3 t72200)
theorem t40023_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,0,5,8,6] [] [] t40023 = true := by
  dsimp only [t40023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72200_ok]
  decide +kernel
def t40022 : CertTree := (.advance 1 3 t72199)
theorem t40022_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,8,5,0,6] [] [] t40022 = true := by
  dsimp only [t40022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72199_ok]
  decide +kernel
def t40021 : CertTree := (.advance 1 3 t72198)
theorem t40021_ok : checkTreeNode 11 72 9 [1,2,7,0,4,8,0,5,0,6] [] [] t40021 = true := by
  dsimp only [t40021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72198_ok]
  decide +kernel
def t40020 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t40020_ok : checkTreeNode 11 72 9 [1,2,7,8,4,0,0,5,0,6] [] [] t40020 = true := by
  decide +kernel
def t40019 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t40019_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,0,5,0,6] [8] [] t40019 = true := by
  decide +kernel
def t40018 : CertTree := (.conflictDup 6 8 8 10)
theorem t40018_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,8,5,6,7] [] [] t40018 = true := by
  decide +kernel
def t40017 : CertTree := (.branch false t72194 [(2,t72195),(3,t72196),(6,t72197)])
theorem t40017_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,0,5,6,7] [] [] t40017 = true := by
  dsimp only [t40017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72194_ok,t72195_ok,t72196_ok,t72197_ok]
  decide +kernel
def t40016 : CertTree := (.branch false t72190 [(2,t72191),(5,t72192),(6,t72193)])
theorem t40016_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,0,5,6,7] [] [] t40016 = true := by
  dsimp only [t40016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72190_ok,t72191_ok,t72192_ok,t72193_ok]
  decide +kernel
def t40015 : CertTree := (.conflictDup 0 3 7 9)
theorem t40015_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,0,5,6,7] [] [] t40015 = true := by
  decide +kernel
def t40014 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40014_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,0,5,6,7] [8] [] t40014 = true := by
  decide +kernel
def t40013 : CertTree := (.branch false t72186 [(2,t72187),(3,t72188),(5,t72189)])
theorem t40013_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,5,6,8] [] [] t40013 = true := by
  dsimp only [t40013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72186_ok,t72187_ok,t72188_ok,t72189_ok]
  decide +kernel
def t40012 : CertTree := (.conflictDup 4 6 6 8)
theorem t40012_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,7,5,6,0] [] [] t40012 = true := by
  decide +kernel
def t40011 : CertTree := (.conflictDup 3 5 6 8)
theorem t40011_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,7,5,6,0] [] [] t40011 = true := by
  decide +kernel
def t40010 : CertTree := (.conflictDup 0 3 7 9)
theorem t40010_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,7,5,6,0] [] [] t40010 = true := by
  decide +kernel
def t40009 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40009_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,5,6,0] [8] [] t40009 = true := by
  decide +kernel
def t40008 : CertTree := (.branch false t72182 [(2,t72183),(3,t72184),(5,t72185)])
theorem t40008_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,5,8,7] [] [] t40008 = true := by
  dsimp only [t40008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72182_ok,t72183_ok,t72184_ok,t72185_ok]
  decide +kernel
def t40007 : CertTree := (.branch false t72178 [(2,t72179),(3,t72180),(8,t72181)])
theorem t40007_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,6,5,0,7] [] [] t40007 = true := by
  dsimp only [t40007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72178_ok,t72179_ok,t72180_ok,t72181_ok]
  decide +kernel
def t40006 : CertTree := (.branch false t72174 [(2,t72175),(5,t72176),(8,t72177)])
theorem t40006_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,6,5,0,7] [] [] t40006 = true := by
  dsimp only [t40006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72174_ok,t72175_ok,t72176_ok,t72177_ok]
  decide +kernel
def t40005 : CertTree := (.conflictDup 0 3 6 8)
theorem t40005_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,6,5,0,7] [] [] t40005 = true := by
  decide +kernel
def t40004 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t40004_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,5,0,7] [8] [] t40004 = true := by
  decide +kernel
def t40003 : CertTree := (.branch false t72170 [(2,t72171),(3,t72172),(5,t72173)])
theorem t40003_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,5,7,8] [] [] t40003 = true := by
  dsimp only [t40003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72170_ok,t72171_ok,t72172_ok,t72173_ok]
  decide +kernel
def t40002 : CertTree := (.conflictDup 4 6 7 9)
theorem t40002_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,6,5,7,0] [] [] t40002 = true := by
  decide +kernel
def t40001 : CertTree := (.conflictDup 3 5 7 9)
theorem t40001_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,6,5,7,0] [] [] t40001 = true := by
  decide +kernel
def t40000 : CertTree := (.conflictDup 0 3 6 8)
theorem t40000_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,6,5,7,0] [] [] t40000 = true := by
  decide +kernel
def t39999 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t39999_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,5,7,0] [8] [] t39999 = true := by
  decide +kernel
def t39998 : CertTree := (.branch false t72166 [(2,t72167),(3,t72168),(6,t72169)])
theorem t39998_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,5,8,7] [] [] t39998 = true := by
  dsimp only [t39998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72166_ok,t72167_ok,t72168_ok,t72169_ok]
  decide +kernel
def t39997 : CertTree := (.branch false t72162 [(2,t72163),(3,t72164),(8,t72165)])
theorem t39997_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,8,5,0,7] [] [] t39997 = true := by
  dsimp only [t39997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72162_ok,t72163_ok,t72164_ok,t72165_ok]
  decide +kernel
def t39996 : CertTree := (.branch false t72158 [(2,t72159),(6,t72160),(8,t72161)])
theorem t39996_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,0,5,0,7] [] [] t39996 = true := by
  dsimp only [t39996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72158_ok,t72159_ok,t72160_ok,t72161_ok]
  decide +kernel
def t39995 : CertTree := (.conflictDup 1 3 4 6)
theorem t39995_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,0,5,0,7] [] [] t39995 = true := by
  decide +kernel
def t39994 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t39994_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,5,0,7] [8] [] t39994 = true := by
  decide +kernel
def t39993 : CertTree := (.branch false t72154 [(2,t72155),(3,t72156),(6,t72157)])
theorem t39993_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,5,7,8] [] [] t39993 = true := by
  dsimp only [t39993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72154_ok,t72155_ok,t72156_ok,t72157_ok]
  decide +kernel
def t39992 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t39992_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,8,5,7,0] [] [] t39992 = true := by
  decide +kernel
def t39991 : CertTree := (.conflictDup 3 5 7 9)
theorem t39991_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,0,5,7,0] [] [] t39991 = true := by
  decide +kernel
def t39990 : CertTree := (.conflictDup 1 3 4 6)
theorem t39990_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,0,5,7,0] [] [] t39990 = true := by
  decide +kernel
def t39989 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t39989_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,5,7,0] [8] [] t39989 = true := by
  decide +kernel
def t39988 : CertTree := (.branch false t72150 [(2,t72151),(5,t72152),(6,t72153)])
theorem t39988_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,5,8,7] [] [] t39988 = true := by
  dsimp only [t39988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72150_ok,t72151_ok,t72152_ok,t72153_ok]
  decide +kernel
def t39987 : CertTree := (.branch false t72146 [(2,t72147),(5,t72148),(8,t72149)])
theorem t39987_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,8,5,0,7] [] [] t39987 = true := by
  dsimp only [t39987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72146_ok,t72147_ok,t72148_ok,t72149_ok]
  decide +kernel
def t39986 : CertTree := (.branch false t72142 [(2,t72143),(6,t72144),(8,t72145)])
theorem t39986_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,0,5,0,7] [] [] t39986 = true := by
  dsimp only [t39986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72142_ok,t72143_ok,t72144_ok,t72145_ok]
  decide +kernel
def t39985 : CertTree := (.conflictDup 1 3 3 5)
theorem t39985_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,0,5,0,7] [] [] t39985 = true := by
  decide +kernel
def t39984 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39984_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,5,0,7] [8] [] t39984 = true := by
  decide +kernel
def t39983 : CertTree := (.branch false t72138 [(2,t72139),(5,t72140),(6,t72141)])
theorem t39983_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,5,7,8] [] [] t39983 = true := by
  dsimp only [t39983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72138_ok,t72139_ok,t72140_ok,t72141_ok]
  decide +kernel
def t39982 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t39982_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,8,5,7,0] [] [] t39982 = true := by
  decide +kernel
def t39981 : CertTree := (.conflictDup 4 6 7 9)
theorem t39981_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,0,5,7,0] [] [] t39981 = true := by
  decide +kernel
def t39980 : CertTree := (.conflictDup 1 3 3 5)
theorem t39980_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,0,5,7,0] [] [] t39980 = true := by
  decide +kernel
def t39979 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39979_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,5,7,0] [8] [] t39979 = true := by
  decide +kernel
def t19271 : CertTree := (.branch false t40039 [(2,t40040),(3,t40041),(5,t40042),(6,t40043)])
theorem t19271_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,5,7,6] [] [] t19271 = true := by
  dsimp only [t19271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40039_ok,t40040_ok,t40041_ok,t40042_ok,t40043_ok]
  decide +kernel
def t19270 : CertTree := (.branch false t40034 [(2,t40035),(3,t40036),(5,t40037),(8,t40038)])
theorem t19270_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,7,5,0,6] [] [] t19270 = true := by
  dsimp only [t19270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40034_ok,t40035_ok,t40036_ok,t40037_ok,t40038_ok]
  decide +kernel
def t19269 : CertTree := (.branch false t40029 [(2,t40030),(3,t40031),(6,t40032),(8,t40033)])
theorem t19269_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,0,5,0,6] [] [] t19269 = true := by
  dsimp only [t19269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40029_ok,t40030_ok,t40031_ok,t40032_ok,t40033_ok]
  decide +kernel
def t19268 : CertTree := (.branch false t40024 [(2,t40025),(5,t40026),(6,t40027),(8,t40028)])
theorem t19268_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,0,5,0,6] [] [] t19268 = true := by
  dsimp only [t19268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40024_ok,t40025_ok,t40026_ok,t40027_ok,t40028_ok]
  decide +kernel
def t19267 : CertTree := (.branch false t40019 [(3,t40020),(5,t40021),(6,t40022),(8,t40023)])
theorem t19267_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,0,5,0,6] [] [] t19267 = true := by
  dsimp only [t19267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40019_ok,t40020_ok,t40021_ok,t40022_ok,t40023_ok]
  decide +kernel
def t19266 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t19266_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,5,0,6] [7] [] t19266 = true := by
  decide +kernel
def t19265 : CertTree := (.branch false t40014 [(2,t40015),(3,t40016),(5,t40017),(6,t40018)])
theorem t19265_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,5,6,7] [] [] t19265 = true := by
  dsimp only [t19265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40014_ok,t40015_ok,t40016_ok,t40017_ok,t40018_ok]
  decide +kernel
def t19264 : CertTree := (.branch false t40009 [(2,t40010),(3,t40011),(5,t40012),(9,t40013)])
theorem t19264_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,7,5,6,0] [] [] t19264 = true := by
  dsimp only [t19264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40009_ok,t40010_ok,t40011_ok,t40012_ok,t40013_ok]
  decide +kernel
def t19263 : CertTree := (.conflictDup 4 6 7 9)
theorem t19263_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,0,5,6,0] [] [] t19263 = true := by
  decide +kernel
def t19262 : CertTree := (.conflictDup 3 5 7 9)
theorem t19262_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,0,5,6,0] [] [] t19262 = true := by
  decide +kernel
def t19261 : CertTree := (.dual 2 [(1,p 0xa94a4913463142908)] [])
theorem t19261_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,0,5,6,0] [] [] t19261 = true := by
  decide +kernel
def t19260 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t19260_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,5,6,0] [7] [] t19260 = true := by
  decide +kernel
def t19259 : CertTree := (.branch false t40004 [(2,t40005),(3,t40006),(5,t40007),(8,t40008)])
theorem t19259_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,5,0,7] [] [] t19259 = true := by
  dsimp only [t19259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40004_ok,t40005_ok,t40006_ok,t40007_ok,t40008_ok]
  decide +kernel
def t19258 : CertTree := (.branch false t39999 [(2,t40000),(3,t40001),(5,t40002),(9,t40003)])
theorem t19258_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,5,7,0] [] [] t19258 = true := by
  dsimp only [t19258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39999_ok,t40000_ok,t40001_ok,t40002_ok,t40003_ok]
  decide +kernel
def t19257 : CertTree := (.conflictDup 4 6 6 8)
theorem t19257_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,6,5,0,0] [] [] t19257 = true := by
  decide +kernel
def t19256 : CertTree := (.conflictDup 3 5 6 8)
theorem t19256_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,6,5,0,0] [] [] t19256 = true := by
  decide +kernel
def t19255 : CertTree := (.dual 11 [(1,p 0x1554a4a0524e44831468a41852082902),(1,p 0xaaa4a503c73142908),(2,p 0x2a4a52)] [])
theorem t19255_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,6,5,0,0] [] [] t19255 = true := by
  decide +kernel
def t19254 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t19254_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,5,0,0] [7] [] t19254 = true := by
  decide +kernel
def t19253 : CertTree := (.branch false t39994 [(2,t39995),(3,t39996),(6,t39997),(8,t39998)])
theorem t19253_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,5,0,7] [] [] t19253 = true := by
  dsimp only [t19253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39994_ok,t39995_ok,t39996_ok,t39997_ok,t39998_ok]
  decide +kernel
def t19252 : CertTree := (.branch false t39989 [(2,t39990),(3,t39991),(6,t39992),(9,t39993)])
theorem t19252_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,5,7,0] [] [] t19252 = true := by
  dsimp only [t19252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39989_ok,t39990_ok,t39991_ok,t39992_ok,t39993_ok]
  decide +kernel
def t19251 : CertTree := (.dual 10005 [(556,p 0x1554a4a0524e292614928f34618830c2),(555,p 0x2aa94940d1c318818c2),(556,p 0x2aa94940b1c318818c2),(3333,p 0x5294)] [])
theorem t19251_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,7,5,0,0] [] [] t19251 = true := by
  decide +kernel
def t19250 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19250_ok : checkTreeNode 11 72 8 [1,2,0,7,4,6,0,5,0,0] [] [] t19250 = true := by
  decide +kernel
def t19249 : CertTree := (.conflictDup 0 3 4 6)
theorem t19249_ok : checkTreeNode 11 72 8 [1,2,7,0,4,6,0,5,0,0] [] [] t19249 = true := by
  decide +kernel
def t19248 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t19248_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,5,0,0] [7] [] t19248 = true := by
  decide +kernel
def t19247 : CertTree := (.branch false t39984 [(2,t39985),(5,t39986),(6,t39987),(8,t39988)])
theorem t19247_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,5,0,7] [] [] t19247 = true := by
  dsimp only [t19247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39984_ok,t39985_ok,t39986_ok,t39987_ok,t39988_ok]
  decide +kernel
def t19246 : CertTree := (.branch false t39979 [(2,t39980),(5,t39981),(6,t39982),(9,t39983)])
theorem t19246_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,5,7,0] [] [] t19246 = true := by
  dsimp only [t19246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39979_ok,t39980_ok,t39981_ok,t39982_ok,t39983_ok]
  decide +kernel
def t19245 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19245_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,7,5,0,0] [] [] t19245 = true := by
  decide +kernel
def t19244 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19244_ok : checkTreeNode 11 72 8 [1,2,0,6,4,7,0,5,0,0] [] [] t19244 = true := by
  decide +kernel
def t19243 : CertTree := (.conflictDup 0 3 3 5)
theorem t19243_ok : checkTreeNode 11 72 8 [1,2,7,6,4,0,0,5,0,0] [] [] t19243 = true := by
  decide +kernel
def t19242 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t19242_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,5,0,0] [7] [] t19242 = true := by
  decide +kernel
def t6988 : CertTree := (.branch false t19266 [(2,t19267),(3,t19268),(5,t19269),(6,t19270),(8,t19271)])
theorem t6988_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,5,0,6] [] [] t6988 = true := by
  dsimp only [t6988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19266_ok,t19267_ok,t19268_ok,t19269_ok,t19270_ok,t19271_ok]
  decide +kernel
def t6987 : CertTree := (.branch false t19260 [(2,t19261),(3,t19262),(5,t19263),(6,t19264),(9,t19265)])
theorem t6987_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,5,6,0] [] [] t6987 = true := by
  dsimp only [t6987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19260_ok,t19261_ok,t19262_ok,t19263_ok,t19264_ok,t19265_ok]
  decide +kernel
def t6986 : CertTree := (.branch false t19254 [(2,t19255),(3,t19256),(5,t19257),(8,t19258),(9,t19259)])
theorem t6986_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,6,5,0,0] [] [] t6986 = true := by
  dsimp only [t6986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19254_ok,t19255_ok,t19256_ok,t19257_ok,t19258_ok,t19259_ok]
  decide +kernel
def t6985 : CertTree := (.branch false t19248 [(2,t19249),(3,t19250),(6,t19251),(8,t19252),(9,t19253)])
theorem t6985_ok : checkTreeNode 11 72 7 [1,2,0,0,4,6,0,5,0,0] [] [] t6985 = true := by
  dsimp only [t6985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19248_ok,t19249_ok,t19250_ok,t19251_ok,t19252_ok,t19253_ok]
  decide +kernel
def t6984 : CertTree := (.branch false t19242 [(2,t19243),(5,t19244),(6,t19245),(8,t19246),(9,t19247)])
theorem t6984_ok : checkTreeNode 11 72 7 [1,2,0,6,4,0,0,5,0,0] [] [] t6984 = true := by
  dsimp only [t6984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19242_ok,t19243_ok,t19244_ok,t19245_ok,t19246_ok,t19247_ok]
  decide +kernel
def t6983 : CertTree := (.dual 10 [(1,p 0x2aa94941344731468a41852082902),(1,p 0xaa64a503c63182108),(3,p 0x1525291e318c)] [])
theorem t6983_ok : checkTreeNode 11 72 7 [1,2,6,0,4,0,0,5,0,0] [] [] t6983 = true := by
  decide +kernel
def t6982 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t6982_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,5,0,0] [6] [] t6982 = true := by
  decide +kernel
def t1988 : CertTree := (.branch false t6982 [(2,t6983),(3,t6984),(5,t6985),(6,t6986),(8,t6987),(9,t6988)])
theorem t1988_ok : checkTreeNode 11 72 6 [1,2,0,0,4,0,0,5,0,0] [] [] t1988 = true := by
  dsimp only [t1988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6982_ok,t6983_ok,t6984_ok,t6985_ok,t6986_ok,t6987_ok,t6988_ok]
  decide +kernel
end Pure11L72
