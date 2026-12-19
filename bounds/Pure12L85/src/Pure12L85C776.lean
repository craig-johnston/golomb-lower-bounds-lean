import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203828 : CertTree := (.conflictDup 5 8 8 11)
theorem t203828_ok : checkTreeNode 12 85 15 [1,10,7,0,8,4,9,6,14,2,3] [] [] t203828 = true := by
  decide +kernel
def t203827 : CertTree := (.conflictDup 2 4 4 7)
theorem t203827_ok : checkTreeNode 12 85 15 [1,10,7,14,8,4,9,6,0,2,3] [] [] t203827 = true := by
  decide +kernel
def t203826 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203826_ok : checkTreeNode 12 85 15 [1,10,7,0,8,4,9,6,0,2,3] [14] [] t203826 = true := by
  decide +kernel
def t203825 : CertTree := (.conflictDup 5 8 8 11)
theorem t203825_ok : checkTreeNode 12 85 15 [1,7,10,11,12,4,9,6,14,2,3] [] [] t203825 = true := by
  decide +kernel
def t203824 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203824_ok : checkTreeNode 12 85 15 [1,7,10,11,12,4,9,6,0,2,3] [14] [] t203824 = true := by
  decide +kernel
def t191638 : CertTree := (.conflictDup 5 8 8 11)
theorem t191638_ok : checkTreeNode 12 85 14 [1,9,7,0,11,4,8,6,13,2,3] [] [] t191638 = true := by
  decide +kernel
def t191637 : CertTree := (.conflictDup 1 4 4 8)
theorem t191637_ok : checkTreeNode 12 85 14 [1,9,7,13,11,4,8,6,0,2,3] [] [] t191637 = true := by
  decide +kernel
def t191636 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191636_ok : checkTreeNode 12 85 14 [1,9,7,0,11,4,8,6,0,2,3] [13] [] t191636 = true := by
  decide +kernel
def t191635 : CertTree := (.branch false t203826 [(3,t203827),(8,t203828)])
theorem t191635_ok : checkTreeNode 12 85 14 [1,10,7,0,8,4,9,6,0,2,3] [] [] t191635 = true := by
  dsimp only [t191635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203826_ok,t203827_ok,t203828_ok]
  decide +kernel
def t191634 : CertTree := (.conflictDup 2 4 8 11)
theorem t191634_ok : checkTreeNode 12 85 14 [1,9,7,11,8,4,0,6,13,2,3] [] [] t191634 = true := by
  decide +kernel
def t191633 : CertTree := (.conflictDup 3 5 6 8)
theorem t191633_ok : checkTreeNode 12 85 14 [1,9,7,11,8,4,13,6,0,2,3] [] [] t191633 = true := by
  decide +kernel
def t191632 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191632_ok : checkTreeNode 12 85 14 [1,9,7,11,8,4,0,6,0,2,3] [13] [] t191632 = true := by
  decide +kernel
def t191631 : CertTree := (.branch false t203824 [(8,t203825)])
theorem t191631_ok : checkTreeNode 12 85 14 [1,7,10,11,12,4,9,6,0,2,3] [] [] t191631 = true := by
  dsimp only [t191631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203824_ok,t203825_ok]
  decide +kernel
def t191551 : CertTree := (.conflictDup 6 8 8 10)
theorem t191551_ok : checkTreeNode 12 85 14 [1,9,11,6,0,4,8,7,13,2,3] [] [] t191551 = true := by
  decide +kernel
def t191550 : CertTree := (.conflictDup 3 5 5 8)
theorem t191550_ok : checkTreeNode 12 85 14 [1,9,11,6,13,4,8,7,0,2,3] [] [] t191550 = true := by
  decide +kernel
def t191549 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191549_ok : checkTreeNode 12 85 14 [1,9,11,6,0,4,8,7,0,2,3] [13] [] t191549 = true := by
  decide +kernel
def t167306 : CertTree := (.branch false t191636 [(3,t191637),(8,t191638)])
theorem t167306_ok : checkTreeNode 12 85 13 [1,9,7,0,11,4,8,6,0,2,3] [] [] t167306 = true := by
  dsimp only [t167306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191636_ok,t191637_ok,t191638_ok]
  decide +kernel
def t167305 : CertTree := (.advance 5 7 t191635)
theorem t167305_ok : checkTreeNode 12 85 13 [1,10,7,0,8,4,9,6,0,2,3] [] [] t167305 = true := by
  dsimp only [t167305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191635_ok]
  decide +kernel
def t167304 : CertTree := (.branch false t191632 [(6,t191633),(8,t191634)])
theorem t167304_ok : checkTreeNode 12 85 13 [1,9,7,11,8,4,0,6,0,2,3] [] [] t167304 = true := by
  dsimp only [t167304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191632_ok,t191633_ok,t191634_ok]
  decide +kernel
def t167303 : CertTree := (.conflictDup 4 6 8 10)
theorem t167303_ok : checkTreeNode 12 85 13 [1,8,7,11,10,4,0,6,12,2,3] [] [] t167303 = true := by
  decide +kernel
def t167302 : CertTree := (.conflictDup 2 4 6 8)
theorem t167302_ok : checkTreeNode 12 85 13 [1,8,7,11,10,4,12,6,0,2,3] [] [] t167302 = true := by
  decide +kernel
def t167301 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167301_ok : checkTreeNode 12 85 13 [1,8,7,11,10,4,0,6,0,2,3] [12] [] t167301 = true := by
  decide +kernel
def t167300 : CertTree := (.conflictDup 4 6 8 10)
theorem t167300_ok : checkTreeNode 12 85 13 [1,7,0,11,10,4,9,6,12,2,3] [] [] t167300 = true := by
  decide +kernel
def t167299 : CertTree := (.conflictDup 1 3 5 8)
theorem t167299_ok : checkTreeNode 12 85 13 [1,7,12,11,10,4,9,6,0,2,3] [] [] t167299 = true := by
  decide +kernel
def t167298 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167298_ok : checkTreeNode 12 85 13 [1,7,0,11,10,4,9,6,0,2,3] [12] [] t167298 = true := by
  decide +kernel
def t167297 : CertTree := (.conflictDup 1 3 8 11)
theorem t167297_ok : checkTreeNode 12 85 13 [1,7,10,11,0,4,9,6,12,2,3] [] [] t167297 = true := by
  decide +kernel
def t167296 : CertTree := (.advance 5 7 t191631)
theorem t167296_ok : checkTreeNode 12 85 13 [1,7,10,11,12,4,9,6,0,2,3] [] [] t167296 = true := by
  dsimp only [t167296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191631_ok]
  decide +kernel
def t167295 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167295_ok : checkTreeNode 12 85 13 [1,7,10,11,0,4,9,6,0,2,3] [12] [] t167295 = true := by
  decide +kernel
def t167294 : CertTree := (.conflictDup 5 7 8 10)
theorem t167294_ok : checkTreeNode 12 85 13 [1,7,11,0,9,4,10,6,12,2,3] [] [] t167294 = true := by
  decide +kernel
def t167293 : CertTree := (.conflictDup 2 4 4 7)
theorem t167293_ok : checkTreeNode 12 85 13 [1,7,11,12,9,4,10,6,0,2,3] [] [] t167293 = true := by
  decide +kernel
def t167292 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167292_ok : checkTreeNode 12 85 13 [1,7,11,0,9,4,10,6,0,2,3] [12] [] t167292 = true := by
  decide +kernel
def t167291 : CertTree := (.conflictDup 6 8 8 11)
theorem t167291_ok : checkTreeNode 12 85 13 [1,7,0,10,9,4,11,6,12,2,3] [] [] t167291 = true := by
  decide +kernel
def t167290 : CertTree := (.conflictDup 0 4 4 8)
theorem t167290_ok : checkTreeNode 12 85 13 [1,7,12,10,9,4,11,6,0,2,3] [] [] t167290 = true := by
  decide +kernel
def t167289 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167289_ok : checkTreeNode 12 85 13 [1,7,0,10,9,4,11,6,0,2,3] [12] [] t167289 = true := by
  decide +kernel
def t167288 : CertTree := (.conflictDup 1 3 8 11)
theorem t167288_ok : checkTreeNode 12 85 13 [1,7,10,11,9,4,0,6,12,2,3] [] [] t167288 = true := by
  decide +kernel
def t167287 : CertTree := (.conflictDup 0 3 6 8)
theorem t167287_ok : checkTreeNode 12 85 13 [1,7,10,11,9,4,12,6,0,2,3] [] [] t167287 = true := by
  decide +kernel
def t167286 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167286_ok : checkTreeNode 12 85 13 [1,7,10,11,9,4,0,6,0,2,3] [12] [] t167286 = true := by
  decide +kernel
def t167285 : CertTree := (.conflictDup 6 8 8 11)
theorem t167285_ok : checkTreeNode 12 85 13 [1,7,0,9,10,4,11,6,12,2,3] [] [] t167285 = true := by
  decide +kernel
def t167284 : CertTree := (.conflictDup 2 4 5 8)
theorem t167284_ok : checkTreeNode 12 85 13 [1,7,12,9,10,4,11,6,0,2,3] [] [] t167284 = true := by
  decide +kernel
def t167283 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167283_ok : checkTreeNode 12 85 13 [1,7,0,9,10,4,11,6,0,2,3] [12] [] t167283 = true := by
  decide +kernel
def t167282 : CertTree := (.conflictDup 1 3 8 11)
theorem t167282_ok : checkTreeNode 12 85 13 [1,7,10,9,11,4,0,6,12,2,3] [] [] t167282 = true := by
  decide +kernel
def t167281 : CertTree := (.conflictDup 0 3 6 8)
theorem t167281_ok : checkTreeNode 12 85 13 [1,7,10,9,11,4,12,6,0,2,3] [] [] t167281 = true := by
  decide +kernel
def t167280 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167280_ok : checkTreeNode 12 85 13 [1,7,10,9,11,4,0,6,0,2,3] [12] [] t167280 = true := by
  decide +kernel
def t167279 : CertTree := (.conflictDup 0 3 8 11)
theorem t167279_ok : checkTreeNode 12 85 13 [1,7,9,11,10,4,0,6,12,2,3] [] [] t167279 = true := by
  decide +kernel
def t167278 : CertTree := (.conflictDup 1 3 5 7)
theorem t167278_ok : checkTreeNode 12 85 13 [1,7,9,11,10,4,12,6,0,2,3] [] [] t167278 = true := by
  decide +kernel
def t167277 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167277_ok : checkTreeNode 12 85 13 [1,7,9,11,10,4,0,6,0,2,3] [12] [] t167277 = true := by
  decide +kernel
def t167276 : CertTree := (.conflictDup 0 3 8 11)
theorem t167276_ok : checkTreeNode 12 85 13 [1,7,9,10,11,4,0,6,12,2,3] [] [] t167276 = true := by
  decide +kernel
def t167275 : CertTree := (.conflictDup 1 3 5 7)
theorem t167275_ok : checkTreeNode 12 85 13 [1,7,9,10,11,4,12,6,0,2,3] [] [] t167275 = true := by
  decide +kernel
def t167274 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167274_ok : checkTreeNode 12 85 13 [1,7,9,10,11,4,0,6,0,2,3] [12] [] t167274 = true := by
  decide +kernel
def t167140 : CertTree := (.branch false t191549 [(4,t191550),(8,t191551)])
theorem t167140_ok : checkTreeNode 12 85 13 [1,9,11,6,0,4,8,7,0,2,3] [] [] t167140 = true := by
  dsimp only [t167140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191549_ok,t191550_ok,t191551_ok]
  decide +kernel
def t167139 : CertTree := (.conflictDup 2 4 8 10)
theorem t167139_ok : checkTreeNode 12 85 13 [1,10,8,6,0,4,9,7,12,2,3] [] [] t167139 = true := by
  decide +kernel
def t167138 : CertTree := (.conflictDup 4 6 6 8)
theorem t167138_ok : checkTreeNode 12 85 13 [1,10,8,6,12,4,9,7,0,2,3] [] [] t167138 = true := by
  decide +kernel
def t167137 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167137_ok : checkTreeNode 12 85 13 [1,10,8,6,0,4,9,7,0,2,3] [12] [] t167137 = true := by
  decide +kernel
def t167136 : CertTree := (.conflictDup 4 6 8 10)
theorem t167136_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,11,7,12,2,3] [] [] t167136 = true := by
  decide +kernel
def t167135 : CertTree := (.conflictDup 2 4 6 8)
theorem t167135_ok : checkTreeNode 12 85 13 [1,8,12,6,10,4,11,7,0,2,3] [] [] t167135 = true := by
  decide +kernel
def t167134 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167134_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,11,7,0,2,3] [12] [] t167134 = true := by
  decide +kernel
def t167133 : CertTree := (.conflictDup 3 5 8 11)
theorem t167133_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,0,7,12,2,3] [] [] t167133 = true := by
  decide +kernel
def t167132 : CertTree := (.conflictDup 0 3 6 8)
theorem t167132_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,12,7,0,2,3] [] [] t167132 = true := by
  decide +kernel
def t167131 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167131_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,0,7,0,2,3] [12] [] t167131 = true := by
  decide +kernel
def t131575 : CertTree := (.conflictDup 1 3 8 11)
theorem t131575_ok : checkTreeNode 12 85 12 [1,9,7,0,0,4,8,6,11,2,3] [] [] t131575 = true := by
  decide +kernel
def t131574 : CertTree := (.advance 5 7 t167306)
theorem t131574_ok : checkTreeNode 12 85 12 [1,9,7,0,11,4,8,6,0,2,3] [] [] t131574 = true := by
  dsimp only [t131574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167306_ok]
  decide +kernel
def t131573 : CertTree := (.conflictDup 2 4 5 8)
theorem t131573_ok : checkTreeNode 12 85 12 [1,9,7,11,0,4,8,6,0,2,3] [] [] t131573 = true := by
  decide +kernel
def t131572 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131572_ok : checkTreeNode 12 85 12 [1,9,7,0,0,4,8,6,0,2,3] [11] [] t131572 = true := by
  decide +kernel
def t131571 : CertTree := (.advance 4 6 t167305)
theorem t131571_ok : checkTreeNode 12 85 12 [1,10,7,0,8,4,9,6,0,2,3] [] [] t131571 = true := by
  dsimp only [t131571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167305_ok]
  decide +kernel
def t131570 : CertTree := (.conflictDup 1 3 8 11)
theorem t131570_ok : checkTreeNode 12 85 12 [1,9,7,0,8,4,0,6,11,2,3] [] [] t131570 = true := by
  decide +kernel
def t131569 : CertTree := (.conflictDup 0 3 6 8)
theorem t131569_ok : checkTreeNode 12 85 12 [1,9,7,0,8,4,11,6,0,2,3] [] [] t131569 = true := by
  decide +kernel
def t131568 : CertTree := (.advance 4 6 t167304)
theorem t131568_ok : checkTreeNode 12 85 12 [1,9,7,11,8,4,0,6,0,2,3] [] [] t131568 = true := by
  dsimp only [t131568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167304_ok]
  decide +kernel
def t131567 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131567_ok : checkTreeNode 12 85 12 [1,9,7,0,8,4,0,6,0,2,3] [11] [] t131567 = true := by
  decide +kernel
def t131566 : CertTree := (.conflictDup 1 3 8 11)
theorem t131566_ok : checkTreeNode 12 85 12 [1,9,7,8,0,4,0,6,11,2,3] [] [] t131566 = true := by
  decide +kernel
def t131565 : CertTree := (.conflictDup 0 3 6 8)
theorem t131565_ok : checkTreeNode 12 85 12 [1,9,7,8,0,4,11,6,0,2,3] [] [] t131565 = true := by
  decide +kernel
def t131564 : CertTree := (.conflictDup 2 4 4 6)
theorem t131564_ok : checkTreeNode 12 85 12 [1,9,7,8,11,4,0,6,0,2,3] [] [] t131564 = true := by
  decide +kernel
def t131563 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131563_ok : checkTreeNode 12 85 12 [1,9,7,8,0,4,0,6,0,2,3] [11] [] t131563 = true := by
  decide +kernel
def t131562 : CertTree := (.conflictDup 0 3 8 11)
theorem t131562_ok : checkTreeNode 12 85 12 [1,8,7,0,10,4,0,6,11,2,3] [] [] t131562 = true := by
  decide +kernel
def t131561 : CertTree := (.conflictDup 1 3 5 7)
theorem t131561_ok : checkTreeNode 12 85 12 [1,8,7,0,10,4,11,6,0,2,3] [] [] t131561 = true := by
  decide +kernel
def t131560 : CertTree := (.branch false t167301 [(6,t167302),(8,t167303)])
theorem t131560_ok : checkTreeNode 12 85 12 [1,8,7,11,10,4,0,6,0,2,3] [] [] t131560 = true := by
  dsimp only [t131560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167301_ok,t167302_ok,t167303_ok]
  decide +kernel
def t131559 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131559_ok : checkTreeNode 12 85 12 [1,8,7,0,10,4,0,6,0,2,3] [11] [] t131559 = true := by
  decide +kernel
def t131558 : CertTree := (.conflictDup 0 3 8 11)
theorem t131558_ok : checkTreeNode 12 85 12 [1,8,7,10,0,4,0,6,11,2,3] [] [] t131558 = true := by
  decide +kernel
def t131557 : CertTree := (.conflictDup 2 4 6 8)
theorem t131557_ok : checkTreeNode 12 85 12 [1,8,7,10,0,4,11,6,0,2,3] [] [] t131557 = true := by
  decide +kernel
def t131556 : CertTree := (.conflictDup 1 3 4 6)
theorem t131556_ok : checkTreeNode 12 85 12 [1,8,7,10,11,4,0,6,0,2,3] [] [] t131556 = true := by
  decide +kernel
def t131555 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131555_ok : checkTreeNode 12 85 12 [1,8,7,10,0,4,0,6,0,2,3] [11] [] t131555 = true := by
  decide +kernel
def t131554 : CertTree := (.conflictDup 5 7 8 10)
theorem t131554_ok : checkTreeNode 12 85 12 [1,7,0,0,10,4,9,6,11,2,3] [] [] t131554 = true := by
  decide +kernel
def t131553 : CertTree := (.branch false t167298 [(2,t167299),(8,t167300)])
theorem t131553_ok : checkTreeNode 12 85 12 [1,7,0,11,10,4,9,6,0,2,3] [] [] t131553 = true := by
  dsimp only [t131553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167298_ok,t167299_ok,t167300_ok]
  decide +kernel
def t131552 : CertTree := (.conflictDup 0 3 5 8)
theorem t131552_ok : checkTreeNode 12 85 12 [1,7,11,0,10,4,9,6,0,2,3] [] [] t131552 = true := by
  decide +kernel
def t131551 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131551_ok : checkTreeNode 12 85 12 [1,7,0,0,10,4,9,6,0,2,3] [11] [] t131551 = true := by
  decide +kernel
def t131550 : CertTree := (.conflictDup 5 7 8 10)
theorem t131550_ok : checkTreeNode 12 85 12 [1,7,0,10,0,4,9,6,11,2,3] [] [] t131550 = true := by
  decide +kernel
def t131549 : CertTree := (.conflictDup 4 6 6 8)
theorem t131549_ok : checkTreeNode 12 85 12 [1,7,0,10,11,4,9,6,0,2,3] [] [] t131549 = true := by
  decide +kernel
def t131548 : CertTree := (.conflictDup 0 3 5 8)
theorem t131548_ok : checkTreeNode 12 85 12 [1,7,11,10,0,4,9,6,0,2,3] [] [] t131548 = true := by
  decide +kernel
def t131547 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131547_ok : checkTreeNode 12 85 12 [1,7,0,10,0,4,9,6,0,2,3] [11] [] t131547 = true := by
  decide +kernel
def t131546 : CertTree := (.conflictDup 5 7 8 10)
theorem t131546_ok : checkTreeNode 12 85 12 [1,7,10,0,0,4,9,6,11,2,3] [] [] t131546 = true := by
  decide +kernel
def t131545 : CertTree := (.conflictDup 4 6 6 8)
theorem t131545_ok : checkTreeNode 12 85 12 [1,7,10,0,11,4,9,6,0,2,3] [] [] t131545 = true := by
  decide +kernel
def t131544 : CertTree := (.branch false t167295 [(4,t167296),(8,t167297)])
theorem t131544_ok : checkTreeNode 12 85 12 [1,7,10,11,0,4,9,6,0,2,3] [] [] t131544 = true := by
  dsimp only [t131544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167295_ok,t167296_ok,t167297_ok]
  decide +kernel
def t131543 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131543_ok : checkTreeNode 12 85 12 [1,7,10,0,0,4,9,6,0,2,3] [11] [] t131543 = true := by
  decide +kernel
def t131542 : CertTree := (.conflictDup 6 8 8 11)
theorem t131542_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,10,6,11,2,3] [] [] t131542 = true := by
  decide +kernel
def t131541 : CertTree := (.conflictDup 3 5 5 8)
theorem t131541_ok : checkTreeNode 12 85 12 [1,7,0,11,9,4,10,6,0,2,3] [] [] t131541 = true := by
  decide +kernel
def t131540 : CertTree := (.branch false t167292 [(3,t167293),(8,t167294)])
theorem t131540_ok : checkTreeNode 12 85 12 [1,7,11,0,9,4,10,6,0,2,3] [] [] t131540 = true := by
  dsimp only [t131540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167292_ok,t167293_ok,t167294_ok]
  decide +kernel
def t131539 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131539_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,10,6,0,2,3] [11] [] t131539 = true := by
  decide +kernel
def t131538 : CertTree := (.conflictDup 4 6 8 10)
theorem t131538_ok : checkTreeNode 12 85 12 [1,7,0,10,9,4,0,6,11,2,3] [] [] t131538 = true := by
  decide +kernel
def t131537 : CertTree := (.branch false t167289 [(2,t167290),(8,t167291)])
theorem t131537_ok : checkTreeNode 12 85 12 [1,7,0,10,9,4,11,6,0,2,3] [] [] t131537 = true := by
  dsimp only [t131537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167289_ok,t167290_ok,t167291_ok]
  decide +kernel
def t131536 : CertTree := (.conflictDup 0 3 3 5)
theorem t131536_ok : checkTreeNode 12 85 12 [1,7,11,10,9,4,0,6,0,2,3] [] [] t131536 = true := by
  decide +kernel
def t131535 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131535_ok : checkTreeNode 12 85 12 [1,7,0,10,9,4,0,6,0,2,3] [11] [] t131535 = true := by
  decide +kernel
def t131534 : CertTree := (.conflictDup 4 6 8 10)
theorem t131534_ok : checkTreeNode 12 85 12 [1,7,10,0,9,4,0,6,11,2,3] [] [] t131534 = true := by
  decide +kernel
def t131533 : CertTree := (.conflictDup 1 3 6 8)
theorem t131533_ok : checkTreeNode 12 85 12 [1,7,10,0,9,4,11,6,0,2,3] [] [] t131533 = true := by
  decide +kernel
def t131532 : CertTree := (.branch false t167286 [(6,t167287),(8,t167288)])
theorem t131532_ok : checkTreeNode 12 85 12 [1,7,10,11,9,4,0,6,0,2,3] [] [] t131532 = true := by
  dsimp only [t131532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167286_ok,t167287_ok,t167288_ok]
  decide +kernel
def t131531 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131531_ok : checkTreeNode 12 85 12 [1,7,10,0,9,4,0,6,0,2,3] [11] [] t131531 = true := by
  decide +kernel
def t131530 : CertTree := (.conflictDup 6 8 8 11)
theorem t131530_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,10,6,11,2,3] [] [] t131530 = true := by
  decide +kernel
def t131529 : CertTree := (.conflictDup 3 5 5 8)
theorem t131529_ok : checkTreeNode 12 85 12 [1,7,0,9,11,4,10,6,0,2,3] [] [] t131529 = true := by
  decide +kernel
def t131528 : CertTree := (.conflictDup 2 4 5 8)
theorem t131528_ok : checkTreeNode 12 85 12 [1,7,11,9,0,4,10,6,0,2,3] [] [] t131528 = true := by
  decide +kernel
def t131527 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131527_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,10,6,0,2,3] [11] [] t131527 = true := by
  decide +kernel
def t131526 : CertTree := (.conflictDup 3 5 7 10)
theorem t131526_ok : checkTreeNode 12 85 12 [1,7,0,9,10,4,0,6,11,2,3] [] [] t131526 = true := by
  decide +kernel
def t131525 : CertTree := (.branch false t167283 [(2,t167284),(8,t167285)])
theorem t131525_ok : checkTreeNode 12 85 12 [1,7,0,9,10,4,11,6,0,2,3] [] [] t131525 = true := by
  dsimp only [t131525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167283_ok,t167284_ok,t167285_ok]
  decide +kernel
def t131524 : CertTree := (.conflictDup 0 3 3 5)
theorem t131524_ok : checkTreeNode 12 85 12 [1,7,11,9,10,4,0,6,0,2,3] [] [] t131524 = true := by
  decide +kernel
def t131523 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131523_ok : checkTreeNode 12 85 12 [1,7,0,9,10,4,0,6,0,2,3] [11] [] t131523 = true := by
  decide +kernel
def t131522 : CertTree := (.conflictDup 2 4 7 10)
theorem t131522_ok : checkTreeNode 12 85 12 [1,7,10,9,0,4,0,6,11,2,3] [] [] t131522 = true := by
  decide +kernel
def t131521 : CertTree := (.conflictDup 1 3 6 8)
theorem t131521_ok : checkTreeNode 12 85 12 [1,7,10,9,0,4,11,6,0,2,3] [] [] t131521 = true := by
  decide +kernel
def t131520 : CertTree := (.branch false t167280 [(6,t167281),(8,t167282)])
theorem t131520_ok : checkTreeNode 12 85 12 [1,7,10,9,11,4,0,6,0,2,3] [] [] t131520 = true := by
  dsimp only [t131520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167280_ok,t167281_ok,t167282_ok]
  decide +kernel
def t131519 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131519_ok : checkTreeNode 12 85 12 [1,7,10,9,0,4,0,6,0,2,3] [11] [] t131519 = true := by
  decide +kernel
def t131518 : CertTree := (.conflictDup 1 3 8 11)
theorem t131518_ok : checkTreeNode 12 85 12 [1,7,9,0,10,4,0,6,11,2,3] [] [] t131518 = true := by
  decide +kernel
def t131517 : CertTree := (.conflictDup 0 3 6 8)
theorem t131517_ok : checkTreeNode 12 85 12 [1,7,9,0,10,4,11,6,0,2,3] [] [] t131517 = true := by
  decide +kernel
def t131516 : CertTree := (.branch false t167277 [(6,t167278),(8,t167279)])
theorem t131516_ok : checkTreeNode 12 85 12 [1,7,9,11,10,4,0,6,0,2,3] [] [] t131516 = true := by
  dsimp only [t131516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167277_ok,t167278_ok,t167279_ok]
  decide +kernel
def t131515 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131515_ok : checkTreeNode 12 85 12 [1,7,9,0,10,4,0,6,0,2,3] [11] [] t131515 = true := by
  decide +kernel
def t131514 : CertTree := (.conflictDup 1 3 8 11)
theorem t131514_ok : checkTreeNode 12 85 12 [1,7,9,10,0,4,0,6,11,2,3] [] [] t131514 = true := by
  decide +kernel
def t131513 : CertTree := (.conflictDup 0 3 6 8)
theorem t131513_ok : checkTreeNode 12 85 12 [1,7,9,10,0,4,11,6,0,2,3] [] [] t131513 = true := by
  decide +kernel
def t131512 : CertTree := (.branch false t167274 [(6,t167275),(8,t167276)])
theorem t131512_ok : checkTreeNode 12 85 12 [1,7,9,10,11,4,0,6,0,2,3] [] [] t131512 = true := by
  dsimp only [t131512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167274_ok,t167275_ok,t167276_ok]
  decide +kernel
def t131511 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131511_ok : checkTreeNode 12 85 12 [1,7,9,10,0,4,0,6,0,2,3] [11] [] t131511 = true := by
  decide +kernel
def t131410 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t131410_ok : checkTreeNode 12 85 12 [1,9,0,6,0,4,8,7,11,2,3] [] [] t131410 = true := by
  decide +kernel
def t131409 : CertTree := (.conflictDup 4 6 6 8)
theorem t131409_ok : checkTreeNode 12 85 12 [1,9,0,6,11,4,8,7,0,2,3] [] [] t131409 = true := by
  decide +kernel
def t131408 : CertTree := (.advance 5 7 t167140)
theorem t131408_ok : checkTreeNode 12 85 12 [1,9,11,6,0,4,8,7,0,2,3] [] [] t131408 = true := by
  dsimp only [t131408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167140_ok]
  decide +kernel
def t131407 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131407_ok : checkTreeNode 12 85 12 [1,9,0,6,0,4,8,7,0,2,3] [11] [] t131407 = true := by
  decide +kernel
def t131406 : CertTree := (.conflictDup 3 6 7 9)
theorem t131406_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,0,7,11,2,3] [] [] t131406 = true := by
  decide +kernel
def t131405 : CertTree := (.conflictDup 3 6 6 8)
theorem t131405_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,11,7,0,2,3] [] [] t131405 = true := by
  decide +kernel
def t131404 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t131404_ok : checkTreeNode 12 85 12 [1,9,11,6,8,4,0,7,0,2,3] [] [] t131404 = true := by
  decide +kernel
def t131403 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131403_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,0,7,0,2,3] [11] [] t131403 = true := by
  decide +kernel
def t131402 : CertTree := (.branch false t167137 [(4,t167138),(8,t167139)])
theorem t131402_ok : checkTreeNode 12 85 12 [1,10,8,6,0,4,9,7,0,2,3] [] [] t131402 = true := by
  dsimp only [t131402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167137_ok,t167138_ok,t167139_ok]
  decide +kernel
def t131401 : CertTree := (.conflictDup 1 4 7 11)
theorem t131401_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,0,7,11,2,3] [] [] t131401 = true := by
  decide +kernel
def t131400 : CertTree := (.conflictDup 0 3 6 8)
theorem t131400_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,11,7,0,2,3] [] [] t131400 = true := by
  decide +kernel
def t131399 : CertTree := (.conflictDup 1 3 3 5)
theorem t131399_ok : checkTreeNode 12 85 12 [1,9,8,6,11,4,0,7,0,2,3] [] [] t131399 = true := by
  decide +kernel
def t131398 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131398_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,0,7,0,2,3] [11] [] t131398 = true := by
  decide +kernel
def t131397 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t131397_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,10,7,11,2,3] [] [] t131397 = true := by
  decide +kernel
def t131396 : CertTree := (.conflictDup 3 5 6 8)
theorem t131396_ok : checkTreeNode 12 85 12 [1,8,0,6,11,4,10,7,0,2,3] [] [] t131396 = true := by
  decide +kernel
def t131395 : CertTree := (.conflictDup 2 4 6 8)
theorem t131395_ok : checkTreeNode 12 85 12 [1,8,11,6,0,4,10,7,0,2,3] [] [] t131395 = true := by
  decide +kernel
def t131394 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131394_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,10,7,0,2,3] [11] [] t131394 = true := by
  decide +kernel
def t131393 : CertTree := (.conflictDup 3 5 8 11)
theorem t131393_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,0,7,11,2,3] [] [] t131393 = true := by
  decide +kernel
def t131392 : CertTree := (.branch false t167134 [(2,t167135),(8,t167136)])
theorem t131392_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,11,7,0,2,3] [] [] t131392 = true := by
  dsimp only [t131392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167134_ok,t167135_ok,t167136_ok]
  decide +kernel
def t131391 : CertTree := (.conflictDup 0 3 3 6)
theorem t131391_ok : checkTreeNode 12 85 12 [1,8,11,6,10,4,0,7,0,2,3] [] [] t131391 = true := by
  decide +kernel
def t131390 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131390_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,0,7,0,2,3] [11] [] t131390 = true := by
  decide +kernel
def t131389 : CertTree := (.conflictDup 2 4 8 11)
theorem t131389_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,0,7,11,2,3] [] [] t131389 = true := by
  decide +kernel
def t131388 : CertTree := (.conflictDup 1 3 6 8)
theorem t131388_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,11,7,0,2,3] [] [] t131388 = true := by
  decide +kernel
def t131387 : CertTree := (.branch false t167131 [(6,t167132),(8,t167133)])
theorem t131387_ok : checkTreeNode 12 85 12 [1,8,10,6,11,4,0,7,0,2,3] [] [] t131387 = true := by
  dsimp only [t131387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167131_ok,t167132_ok,t167133_ok]
  decide +kernel
def t131386 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131386_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,0,7,0,2,3] [11] [] t131386 = true := by
  decide +kernel
def t93431 : CertTree := (.conflictDup 5 7 8 10)
theorem t93431_ok : checkTreeNode 12 85 11 [1,0,7,0,9,4,8,6,10,2,3] [] [] t93431 = true := by
  decide +kernel
def t93430 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t93430_ok : checkTreeNode 12 85 11 [1,0,7,10,9,4,8,6,0,2,3] [] [] t93430 = true := by
  decide +kernel
def t93429 : CertTree := (.conflictDup 0 3 5 8)
theorem t93429_ok : checkTreeNode 12 85 11 [1,10,7,0,9,4,8,6,0,2,3] [] [] t93429 = true := by
  decide +kernel
def t93428 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93428_ok : checkTreeNode 12 85 11 [1,0,7,0,9,4,8,6,0,2,3] [10] [] t93428 = true := by
  decide +kernel
def t93427 : CertTree := (.conflictDup 5 7 8 10)
theorem t93427_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,8,6,10,2,3] [] [] t93427 = true := by
  decide +kernel
def t93426 : CertTree := (.conflictDup 4 6 6 8)
theorem t93426_ok : checkTreeNode 12 85 11 [1,0,7,9,10,4,8,6,0,2,3] [] [] t93426 = true := by
  decide +kernel
def t93425 : CertTree := (.conflictDup 0 3 5 8)
theorem t93425_ok : checkTreeNode 12 85 11 [1,10,7,9,0,4,8,6,0,2,3] [] [] t93425 = true := by
  decide +kernel
def t93424 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93424_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,8,6,0,2,3] [10] [] t93424 = true := by
  decide +kernel
def t93423 : CertTree := (.branch false t131572 [(3,t131573),(4,t131574),(8,t131575)])
theorem t93423_ok : checkTreeNode 12 85 11 [1,9,7,0,0,4,8,6,0,2,3] [] [] t93423 = true := by
  dsimp only [t93423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131572_ok,t131573_ok,t131574_ok,t131575_ok]
  decide +kernel
def t93422 : CertTree := (.conflictDup 6 8 8 11)
theorem t93422_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,9,6,10,2,3] [] [] t93422 = true := by
  decide +kernel
def t93421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93421_ok : checkTreeNode 12 85 11 [1,0,7,10,8,4,9,6,0,2,3] [] [] t93421 = true := by
  decide +kernel
def t93420 : CertTree := (.advance 0 2 t131571)
theorem t93420_ok : checkTreeNode 12 85 11 [1,10,7,0,8,4,9,6,0,2,3] [] [] t93420 = true := by
  dsimp only [t93420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131571_ok]
  decide +kernel
def t93419 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93419_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,9,6,0,2,3] [10] [] t93419 = true := by
  decide +kernel
def t93418 : CertTree := (.branch false t131567 [(3,t131568),(6,t131569),(8,t131570)])
theorem t93418_ok : checkTreeNode 12 85 11 [1,9,7,0,8,4,0,6,0,2,3] [] [] t93418 = true := by
  dsimp only [t93418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131567_ok,t131568_ok,t131569_ok,t131570_ok]
  decide +kernel
def t93417 : CertTree := (.branch false t131563 [(4,t131564),(6,t131565),(8,t131566)])
theorem t93417_ok : checkTreeNode 12 85 11 [1,9,7,8,0,4,0,6,0,2,3] [] [] t93417 = true := by
  dsimp only [t93417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131563_ok,t131564_ok,t131565_ok,t131566_ok]
  decide +kernel
def t93416 : CertTree := (.conflictDup 1 3 8 11)
theorem t93416_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,0,6,10,2,3] [] [] t93416 = true := by
  decide +kernel
def t93415 : CertTree := (.conflictDup 0 3 6 8)
theorem t93415_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,10,6,0,2,3] [] [] t93415 = true := by
  decide +kernel
def t93414 : CertTree := (.branch false t131559 [(3,t131560),(6,t131561),(8,t131562)])
theorem t93414_ok : checkTreeNode 12 85 11 [1,8,7,0,10,4,0,6,0,2,3] [] [] t93414 = true := by
  dsimp only [t93414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131559_ok,t131560_ok,t131561_ok,t131562_ok]
  decide +kernel
def t93413 : CertTree := (.branch false t131555 [(4,t131556),(6,t131557),(8,t131558)])
theorem t93413_ok : checkTreeNode 12 85 11 [1,8,7,10,0,4,0,6,0,2,3] [] [] t93413 = true := by
  dsimp only [t93413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131555_ok,t131556_ok,t131557_ok,t131558_ok]
  decide +kernel
def t93412 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93412_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,0,6,0,2,3] [10] [] t93412 = true := by
  decide +kernel
def t93411 : CertTree := (.conflictDup 6 8 8 11)
theorem t93411_ok : checkTreeNode 12 85 11 [1,7,0,0,0,4,9,6,10,2,3] [] [] t93411 = true := by
  decide +kernel
def t93410 : CertTree := (.branch false t131551 [(2,t131552),(3,t131553),(8,t131554)])
theorem t93410_ok : checkTreeNode 12 85 11 [1,7,0,0,10,4,9,6,0,2,3] [] [] t93410 = true := by
  dsimp only [t93410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131551_ok,t131552_ok,t131553_ok,t131554_ok]
  decide +kernel
def t93409 : CertTree := (.branch false t131547 [(2,t131548),(4,t131549),(8,t131550)])
theorem t93409_ok : checkTreeNode 12 85 11 [1,7,0,10,0,4,9,6,0,2,3] [] [] t93409 = true := by
  dsimp only [t93409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131547_ok,t131548_ok,t131549_ok,t131550_ok]
  decide +kernel
def t93408 : CertTree := (.branch false t131543 [(3,t131544),(4,t131545),(8,t131546)])
theorem t93408_ok : checkTreeNode 12 85 11 [1,7,10,0,0,4,9,6,0,2,3] [] [] t93408 = true := by
  dsimp only [t93408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131543_ok,t131544_ok,t131545_ok,t131546_ok]
  decide +kernel
def t93407 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t93407_ok : checkTreeNode 12 85 11 [1,7,0,0,0,4,9,6,0,2,3] [10] [] t93407 = true := by
  decide +kernel
def t93406 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t93406_ok : checkTreeNode 12 85 11 [1,7,0,0,9,4,0,6,10,2,3] [] [] t93406 = true := by
  decide +kernel
def t93405 : CertTree := (.branch false t131539 [(2,t131540),(3,t131541),(8,t131542)])
theorem t93405_ok : checkTreeNode 12 85 11 [1,7,0,0,9,4,10,6,0,2,3] [] [] t93405 = true := by
  dsimp only [t93405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131539_ok,t131540_ok,t131541_ok,t131542_ok]
  decide +kernel
def t93404 : CertTree := (.branch false t131535 [(2,t131536),(6,t131537),(8,t131538)])
theorem t93404_ok : checkTreeNode 12 85 11 [1,7,0,10,9,4,0,6,0,2,3] [] [] t93404 = true := by
  dsimp only [t93404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131535_ok,t131536_ok,t131537_ok,t131538_ok]
  decide +kernel
def t93403 : CertTree := (.branch false t131531 [(3,t131532),(6,t131533),(8,t131534)])
theorem t93403_ok : checkTreeNode 12 85 11 [1,7,10,0,9,4,0,6,0,2,3] [] [] t93403 = true := by
  dsimp only [t93403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131531_ok,t131532_ok,t131533_ok,t131534_ok]
  decide +kernel
def t93402 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93402_ok : checkTreeNode 12 85 11 [1,7,0,0,9,4,0,6,0,2,3] [10] [] t93402 = true := by
  decide +kernel
def t93401 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t93401_ok : checkTreeNode 12 85 11 [1,7,0,9,0,4,0,6,10,2,3] [] [] t93401 = true := by
  decide +kernel
def t93400 : CertTree := (.branch false t131527 [(2,t131528),(4,t131529),(8,t131530)])
theorem t93400_ok : checkTreeNode 12 85 11 [1,7,0,9,0,4,10,6,0,2,3] [] [] t93400 = true := by
  dsimp only [t93400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131527_ok,t131528_ok,t131529_ok,t131530_ok]
  decide +kernel
def t93399 : CertTree := (.branch false t131523 [(2,t131524),(6,t131525),(8,t131526)])
theorem t93399_ok : checkTreeNode 12 85 11 [1,7,0,9,10,4,0,6,0,2,3] [] [] t93399 = true := by
  dsimp only [t93399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131523_ok,t131524_ok,t131525_ok,t131526_ok]
  decide +kernel
def t93398 : CertTree := (.branch false t131519 [(4,t131520),(6,t131521),(8,t131522)])
theorem t93398_ok : checkTreeNode 12 85 11 [1,7,10,9,0,4,0,6,0,2,3] [] [] t93398 = true := by
  dsimp only [t93398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131519_ok,t131520_ok,t131521_ok,t131522_ok]
  decide +kernel
def t93397 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93397_ok : checkTreeNode 12 85 11 [1,7,0,9,0,4,0,6,0,2,3] [10] [] t93397 = true := by
  decide +kernel
def t93396 : CertTree := (.conflictDup 1 3 7 9)
theorem t93396_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,0,6,10,2,3] [] [] t93396 = true := by
  decide +kernel
def t93395 : CertTree := (.conflictDup 1 3 6 8)
theorem t93395_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,10,6,0,2,3] [] [] t93395 = true := by
  decide +kernel
def t93394 : CertTree := (.branch false t131515 [(3,t131516),(6,t131517),(8,t131518)])
theorem t93394_ok : checkTreeNode 12 85 11 [1,7,9,0,10,4,0,6,0,2,3] [] [] t93394 = true := by
  dsimp only [t93394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131515_ok,t131516_ok,t131517_ok,t131518_ok]
  decide +kernel
def t93393 : CertTree := (.branch false t131511 [(4,t131512),(6,t131513),(8,t131514)])
theorem t93393_ok : checkTreeNode 12 85 11 [1,7,9,10,0,4,0,6,0,2,3] [] [] t93393 = true := by
  dsimp only [t93393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131511_ok,t131512_ok,t131513_ok,t131514_ok]
  decide +kernel
def t93392 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93392_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,0,6,0,2,3] [10] [] t93392 = true := by
  decide +kernel
def t93368 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t93368_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,0,10,7,2,3] [] [] t93368 = true := by
  decide +kernel
def t93367 : CertTree := (.conflictDup 2 4 5 7)
theorem t93367_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,10,0,7,2,3] [] [] t93367 = true := by
  decide +kernel
def t93366 : CertTree := (.conflictDup 2 4 4 6)
theorem t93366_ok : checkTreeNode 12 85 11 [1,0,8,6,10,4,0,0,7,2,3] [] [] t93366 = true := by
  decide +kernel
def t93365 : CertTree := (.dual 10002 [(1429,p 0x5d11ce61a3148),(1428,p 0x113c7398314a),(1429,p 0x113c7398294a)] [])
theorem t93365_ok : checkTreeNode 12 85 11 [1,10,8,6,0,4,0,0,7,2,3] [] [] t93365 = true := by
  decide +kernel
def t93364 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t93364_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,0,0,7,2,3] [10] [] t93364 = true := by
  decide +kernel
def t93363 : CertTree := (.branch false t131407 [(2,t131408),(4,t131409),(8,t131410)])
theorem t93363_ok : checkTreeNode 12 85 11 [1,9,0,6,0,4,8,7,0,2,3] [] [] t93363 = true := by
  dsimp only [t93363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131407_ok,t131408_ok,t131409_ok,t131410_ok]
  decide +kernel
def t93362 : CertTree := (.branch false t131403 [(2,t131404),(6,t131405),(8,t131406)])
theorem t93362_ok : checkTreeNode 12 85 11 [1,9,0,6,8,4,0,7,0,2,3] [] [] t93362 = true := by
  dsimp only [t93362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131403_ok,t131404_ok,t131405_ok,t131406_ok]
  decide +kernel
def t93361 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93361_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,9,7,10,2,3] [] [] t93361 = true := by
  decide +kernel
def t93360 : CertTree := (.conflictDup 3 5 6 8)
theorem t93360_ok : checkTreeNode 12 85 11 [1,0,8,6,10,4,9,7,0,2,3] [] [] t93360 = true := by
  decide +kernel
def t93359 : CertTree := (.advance 0 2 t131402)
theorem t93359_ok : checkTreeNode 12 85 11 [1,10,8,6,0,4,9,7,0,2,3] [] [] t93359 = true := by
  dsimp only [t93359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131402_ok]
  decide +kernel
def t93358 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93358_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,9,7,0,2,3] [10] [] t93358 = true := by
  decide +kernel
def t93357 : CertTree := (.branch false t131398 [(4,t131399),(6,t131400),(8,t131401)])
theorem t93357_ok : checkTreeNode 12 85 11 [1,9,8,6,0,4,0,7,0,2,3] [] [] t93357 = true := by
  dsimp only [t93357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131398_ok,t131399_ok,t131400_ok,t131401_ok]
  decide +kernel
def t93356 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t93356_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,7,10,2,3] [] [] t93356 = true := by
  decide +kernel
def t93355 : CertTree := (.branch false t131394 [(2,t131395),(4,t131396),(8,t131397)])
theorem t93355_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,10,7,0,2,3] [] [] t93355 = true := by
  dsimp only [t93355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131394_ok,t131395_ok,t131396_ok,t131397_ok]
  decide +kernel
def t93354 : CertTree := (.branch false t131390 [(2,t131391),(6,t131392),(8,t131393)])
theorem t93354_ok : checkTreeNode 12 85 11 [1,8,0,6,10,4,0,7,0,2,3] [] [] t93354 = true := by
  dsimp only [t93354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131390_ok,t131391_ok,t131392_ok,t131393_ok]
  decide +kernel
def t93353 : CertTree := (.branch false t131386 [(4,t131387),(6,t131388),(8,t131389)])
theorem t93353_ok : checkTreeNode 12 85 11 [1,8,10,6,0,4,0,7,0,2,3] [] [] t93353 = true := by
  dsimp only [t93353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131386_ok,t131387_ok,t131388_ok,t131389_ok]
  decide +kernel
def t93352 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93352_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,7,0,2,3] [10] [] t93352 = true := by
  decide +kernel
def t56767 : CertTree := (.conflictDup 6 8 8 11)
theorem t56767_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,8,6,9,2,3] [] [] t56767 = true := by
  decide +kernel
def t56766 : CertTree := (.branch false t93428 [(1,t93429),(3,t93430),(8,t93431)])
theorem t56766_ok : checkTreeNode 12 85 10 [1,0,7,0,9,4,8,6,0,2,3] [] [] t56766 = true := by
  dsimp only [t56766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93428_ok,t93429_ok,t93430_ok,t93431_ok]
  decide +kernel
def t56765 : CertTree := (.branch false t93424 [(1,t93425),(4,t93426),(8,t93427)])
theorem t56765_ok : checkTreeNode 12 85 10 [1,0,7,9,0,4,8,6,0,2,3] [] [] t56765 = true := by
  dsimp only [t56765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93424_ok,t93425_ok,t93426_ok,t93427_ok]
  decide +kernel
def t56764 : CertTree := (.advance 0 2 t93423)
theorem t56764_ok : checkTreeNode 12 85 10 [1,9,7,0,0,4,8,6,0,2,3] [] [] t56764 = true := by
  dsimp only [t56764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93423_ok]
  decide +kernel
def t56763 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t56763_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,8,6,0,2,3] [9] [] t56763 = true := by
  decide +kernel
def t56762 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56762_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,0,6,9,2,3] [] [] t56762 = true := by
  decide +kernel
def t56761 : CertTree := (.branch false t93419 [(1,t93420),(3,t93421),(8,t93422)])
theorem t56761_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,9,6,0,2,3] [] [] t56761 = true := by
  dsimp only [t56761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93419_ok,t93420_ok,t93421_ok,t93422_ok]
  decide +kernel
def t56760 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56760_ok : checkTreeNode 12 85 10 [1,0,7,9,8,4,0,6,0,2,3] [] [] t56760 = true := by
  decide +kernel
def t56759 : CertTree := (.advance 0 2 t93418)
theorem t56759_ok : checkTreeNode 12 85 10 [1,9,7,0,8,4,0,6,0,2,3] [] [] t56759 = true := by
  dsimp only [t56759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93418_ok]
  decide +kernel
def t56758 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56758_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,0,6,0,2,3] [9] [] t56758 = true := by
  decide +kernel
def t56757 : CertTree := (.conflictDup 2 4 7 9)
theorem t56757_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,0,6,9,2,3] [] [] t56757 = true := by
  decide +kernel
def t56756 : CertTree := (.conflictDup 2 4 6 8)
theorem t56756_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,9,6,0,2,3] [] [] t56756 = true := by
  decide +kernel
def t56755 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56755_ok : checkTreeNode 12 85 10 [1,0,7,8,9,4,0,6,0,2,3] [] [] t56755 = true := by
  decide +kernel
def t56754 : CertTree := (.advance 0 2 t93417)
theorem t56754_ok : checkTreeNode 12 85 10 [1,9,7,8,0,4,0,6,0,2,3] [] [] t56754 = true := by
  dsimp only [t56754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93417_ok]
  decide +kernel
def t56753 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56753_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,0,6,0,2,3] [9] [] t56753 = true := by
  decide +kernel
def t56752 : CertTree := (.branch false t93412 [(3,t93413),(4,t93414),(6,t93415),(8,t93416)])
theorem t56752_ok : checkTreeNode 12 85 10 [1,8,7,0,0,4,0,6,0,2,3] [] [] t56752 = true := by
  dsimp only [t56752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93412_ok,t93413_ok,t93414_ok,t93415_ok,t93416_ok]
  decide +kernel
def t56751 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t56751_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,0,6,9,2,3] [] [] t56751 = true := by
  decide +kernel
def t56750 : CertTree := (.branch false t93407 [(2,t93408),(3,t93409),(4,t93410),(8,t93411)])
theorem t56750_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,9,6,0,2,3] [] [] t56750 = true := by
  dsimp only [t56750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93407_ok,t93408_ok,t93409_ok,t93410_ok,t93411_ok]
  decide +kernel
def t56749 : CertTree := (.branch false t93402 [(2,t93403),(3,t93404),(6,t93405),(8,t93406)])
theorem t56749_ok : checkTreeNode 12 85 10 [1,7,0,0,9,4,0,6,0,2,3] [] [] t56749 = true := by
  dsimp only [t56749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93402_ok,t93403_ok,t93404_ok,t93405_ok,t93406_ok]
  decide +kernel
def t56748 : CertTree := (.branch false t93397 [(2,t93398),(4,t93399),(6,t93400),(8,t93401)])
theorem t56748_ok : checkTreeNode 12 85 10 [1,7,0,9,0,4,0,6,0,2,3] [] [] t56748 = true := by
  dsimp only [t56748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93397_ok,t93398_ok,t93399_ok,t93400_ok,t93401_ok]
  decide +kernel
def t56747 : CertTree := (.branch false t93392 [(3,t93393),(4,t93394),(6,t93395),(8,t93396)])
theorem t56747_ok : checkTreeNode 12 85 10 [1,7,9,0,0,4,0,6,0,2,3] [] [] t56747 = true := by
  dsimp only [t56747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93392_ok,t93393_ok,t93394_ok,t93395_ok,t93396_ok]
  decide +kernel
def t56746 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t56746_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,0,6,0,2,3] [9] [] t56746 = true := by
  decide +kernel
def t56662 : CertTree := (.branch false t93364 [(1,t93365),(4,t93366),(6,t93367),(7,t93368)])
theorem t56662_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,0,7,2,3] [] [] t56662 = true := by
  dsimp only [t56662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93364_ok,t93365_ok,t93366_ok,t93367_ok,t93368_ok]
  decide +kernel
def t56661 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t56661_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,8,7,9,2,3] [] [] t56661 = true := by
  decide +kernel
def t56660 : CertTree := (.conflictDup 3 5 6 8)
theorem t56660_ok : checkTreeNode 12 85 10 [1,0,0,6,9,4,8,7,0,2,3] [] [] t56660 = true := by
  decide +kernel
def t56659 : CertTree := (.conflictDup 2 4 6 8)
theorem t56659_ok : checkTreeNode 12 85 10 [1,0,9,6,0,4,8,7,0,2,3] [] [] t56659 = true := by
  decide +kernel
def t56658 : CertTree := (.advance 0 2 t93363)
theorem t56658_ok : checkTreeNode 12 85 10 [1,9,0,6,0,4,8,7,0,2,3] [] [] t56658 = true := by
  dsimp only [t56658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93363_ok]
  decide +kernel
def t56657 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56657_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,8,7,0,2,3] [9] [] t56657 = true := by
  decide +kernel
def t56656 : CertTree := (.conflictDup 3 5 8 11)
theorem t56656_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,0,7,9,2,3] [] [] t56656 = true := by
  decide +kernel
def t56655 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56655_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,9,7,0,2,3] [] [] t56655 = true := by
  decide +kernel
def t56654 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56654_ok : checkTreeNode 12 85 10 [1,0,9,6,8,4,0,7,0,2,3] [] [] t56654 = true := by
  decide +kernel
def t56653 : CertTree := (.advance 0 2 t93362)
theorem t56653_ok : checkTreeNode 12 85 10 [1,9,0,6,8,4,0,7,0,2,3] [] [] t56653 = true := by
  dsimp only [t56653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93362_ok]
  decide +kernel
def t56652 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56652_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,0,7,0,2,3] [9] [] t56652 = true := by
  decide +kernel
def t56651 : CertTree := (.conflictDup 2 4 8 11)
theorem t56651_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,7,9,2,3] [] [] t56651 = true := by
  decide +kernel
def t56650 : CertTree := (.branch false t93358 [(1,t93359),(4,t93360),(8,t93361)])
theorem t56650_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,9,7,0,2,3] [] [] t56650 = true := by
  dsimp only [t56650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93358_ok,t93359_ok,t93360_ok,t93361_ok]
  decide +kernel
def t56649 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56649_ok : checkTreeNode 12 85 10 [1,0,8,6,9,4,0,7,0,2,3] [] [] t56649 = true := by
  decide +kernel
def t56648 : CertTree := (.advance 0 2 t93357)
theorem t56648_ok : checkTreeNode 12 85 10 [1,9,8,6,0,4,0,7,0,2,3] [] [] t56648 = true := by
  dsimp only [t56648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93357_ok]
  decide +kernel
def t56647 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56647_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,7,0,2,3] [9] [] t56647 = true := by
  decide +kernel
def t56646 : CertTree := (.branch false t93352 [(2,t93353),(4,t93354),(6,t93355),(8,t93356)])
theorem t56646_ok : checkTreeNode 12 85 10 [1,8,0,6,0,4,0,7,0,2,3] [] [] t56646 = true := by
  dsimp only [t56646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93352_ok,t93353_ok,t93354_ok,t93355_ok,t93356_ok]
  decide +kernel
def t30351 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t30351_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,0,6,8,2,3] [] [] t30351 = true := by
  decide +kernel
def t30350 : CertTree := (.branch false t56763 [(1,t56764),(3,t56765),(4,t56766),(8,t56767)])
theorem t30350_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,8,6,0,2,3] [] [] t30350 = true := by
  dsimp only [t30350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56763_ok,t56764_ok,t56765_ok,t56766_ok,t56767_ok]
  decide +kernel
def t30349 : CertTree := (.branch false t56758 [(1,t56759),(3,t56760),(6,t56761),(8,t56762)])
theorem t30349_ok : checkTreeNode 12 85 9 [1,0,7,0,8,4,0,6,0,2,3] [] [] t30349 = true := by
  dsimp only [t30349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56758_ok,t56759_ok,t56760_ok,t56761_ok,t56762_ok]
  decide +kernel
def t30348 : CertTree := (.branch false t56753 [(1,t56754),(4,t56755),(6,t56756),(8,t56757)])
theorem t30348_ok : checkTreeNode 12 85 9 [1,0,7,8,0,4,0,6,0,2,3] [] [] t30348 = true := by
  dsimp only [t30348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56753_ok,t56754_ok,t56755_ok,t56756_ok,t56757_ok]
  decide +kernel
def t30347 : CertTree := (.advance 0 2 t56752)
theorem t30347_ok : checkTreeNode 12 85 9 [1,8,7,0,0,4,0,6,0,2,3] [] [] t30347 = true := by
  dsimp only [t30347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56752_ok]
  decide +kernel
def t30346 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t30346_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,0,6,0,2,3] [8] [] t30346 = true := by
  decide +kernel
def t30345 : CertTree := (.branch false t56746 [(2,t56747),(3,t56748),(4,t56749),(6,t56750),(8,t56751)])
theorem t30345_ok : checkTreeNode 12 85 9 [1,7,0,0,0,4,0,6,0,2,3] [] [] t30345 = true := by
  dsimp only [t30345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56746_ok,t56747_ok,t56748_ok,t56749_ok,t56750_ok,t56751_ok]
  decide +kernel
def t30294 : CertTree := (.dual 10000 [(556,p 0x2641cc3c62904922082),(555,p 0x2241cc3c62904922082),(556,p 0x2241cc34629048e1882),(555,p 0x2239cc34629048a1082)] [])
theorem t30294_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,8,7,2,3] [] [] t30294 = true := by
  decide +kernel
def t30293 : CertTree := (.conflictDup 5 7 8 11)
theorem t30293_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,8,0,7,2,3] [] [] t30293 = true := by
  decide +kernel
def t30292 : CertTree := (.conflictDup 4 6 8 11)
theorem t30292_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,0,0,7,2,3] [] [] t30292 = true := by
  decide +kernel
def t30291 : CertTree := (.advance 8 10 t56662)
theorem t30291_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,0,0,7,2,3] [] [] t30291 = true := by
  dsimp only [t30291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56662_ok]
  decide +kernel
def t30290 : CertTree := (.conflictDup 0 2 8 10)
theorem t30290_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,0,0,7,2,3] [] [] t30290 = true := by
  decide +kernel
def t30289 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t30289_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,0,7,2,3] [8] [] t30289 = true := by
  decide +kernel
def t30288 : CertTree := (.dual 10000 [(556,p 0x2641cc3c62904922082),(555,p 0x2241cc3c62904922082),(556,p 0x2241cc34629048e1882),(555,p 0x2239cc34629048a1082)] [])
theorem t30288_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,7,8,2,3] [] [] t30288 = true := by
  decide +kernel
def t30287 : CertTree := (.branch false t56657 [(1,t56658),(2,t56659),(4,t56660),(8,t56661)])
theorem t30287_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,8,7,0,2,3] [] [] t30287 = true := by
  dsimp only [t30287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56657_ok,t56658_ok,t56659_ok,t56660_ok,t56661_ok]
  decide +kernel
def t30286 : CertTree := (.branch false t56652 [(1,t56653),(2,t56654),(6,t56655),(8,t56656)])
theorem t30286_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,0,7,0,2,3] [] [] t30286 = true := by
  dsimp only [t30286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56652_ok,t56653_ok,t56654_ok,t56655_ok,t56656_ok]
  decide +kernel
def t30285 : CertTree := (.branch false t56647 [(1,t56648),(4,t56649),(6,t56650),(8,t56651)])
theorem t30285_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,0,7,0,2,3] [] [] t30285 = true := by
  dsimp only [t30285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56647_ok,t56648_ok,t56649_ok,t56650_ok,t56651_ok]
  decide +kernel
def t30284 : CertTree := (.advance 0 2 t56646)
theorem t30284_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,0,7,0,2,3] [] [] t30284 = true := by
  dsimp only [t30284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56646_ok]
  decide +kernel
def t30283 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t30283_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,7,0,2,3] [8] [] t30283 = true := by
  decide +kernel
def t15323 : CertTree := (.branch false t30346 [(1,t30347),(3,t30348),(4,t30349),(6,t30350),(8,t30351)])
theorem t15323_ok : checkTreeNode 12 85 8 [1,0,7,0,0,4,0,6,0,2,3] [] [] t15323 = true := by
  dsimp only [t15323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30346_ok,t30347_ok,t30348_ok,t30349_ok,t30350_ok,t30351_ok]
  decide +kernel
def t15322 : CertTree := (.advance 0 2 t30345)
theorem t15322_ok : checkTreeNode 12 85 8 [1,7,0,0,0,4,0,6,0,2,3] [] [] t15322 = true := by
  dsimp only [t15322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30345_ok]
  decide +kernel
def t15321 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t15321_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,0,6,0,2,3] [7] [] t15321 = true := by
  decide +kernel
def t15306 : CertTree := (.branch false t30289 [(1,t30290),(2,t30291),(4,t30292),(6,t30293),(7,t30294)])
theorem t15306_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,0,7,2,3] [] [] t15306 = true := by
  dsimp only [t15306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30289_ok,t30290_ok,t30291_ok,t30292_ok,t30293_ok,t30294_ok]
  decide +kernel
def t15305 : CertTree := (.branch false t30283 [(1,t30284),(2,t30285),(4,t30286),(6,t30287),(8,t30288)])
theorem t15305_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,7,0,2,3] [] [] t15305 = true := by
  dsimp only [t15305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30283_ok,t30284_ok,t30285_ok,t30286_ok,t30287_ok,t30288_ok]
  decide +kernel
end Pure12L85
