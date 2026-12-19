import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t194304 : CertTree := (.conflictDup 4 7 7 11)
theorem t194304_ok : checkTreeNode 12 85 14 [1,4,0,6,3,13,12,11,7,8,2] [] [] t194304 = true := by
  decide +kernel
def t194303 : CertTree := (.conflictDup 1 3 8 11)
theorem t194303_ok : checkTreeNode 12 85 14 [1,4,13,6,3,0,12,11,7,8,2] [] [] t194303 = true := by
  decide +kernel
def t194302 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194302_ok : checkTreeNode 12 85 14 [1,4,0,6,3,0,12,11,7,8,2] [13] [] t194302 = true := by
  decide +kernel
def t194301 : CertTree := (.conflictDup 4 7 7 10)
theorem t194301_ok : checkTreeNode 12 85 14 [1,4,0,6,3,13,11,12,7,8,2] [] [] t194301 = true := by
  decide +kernel
def t194300 : CertTree := (.conflictDup 1 3 8 11)
theorem t194300_ok : checkTreeNode 12 85 14 [1,4,13,6,3,0,11,12,7,8,2] [] [] t194300 = true := by
  decide +kernel
def t194299 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194299_ok : checkTreeNode 12 85 14 [1,4,0,6,3,0,11,12,7,8,2] [13] [] t194299 = true := by
  decide +kernel
def t194298 : CertTree := (.conflictDup 4 7 7 10)
theorem t194298_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,13,12,7,8,2] [] [] t194298 = true := by
  decide +kernel
def t194297 : CertTree := (.conflictDup 1 3 8 11)
theorem t194297_ok : checkTreeNode 12 85 14 [1,4,13,6,3,11,0,12,7,8,2] [] [] t194297 = true := by
  decide +kernel
def t194296 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194296_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,0,12,7,8,2] [13] [] t194296 = true := by
  decide +kernel
def t194295 : CertTree := (.conflictDup 3 6 7 9)
theorem t194295_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,12,13,7,8,2] [] [] t194295 = true := by
  decide +kernel
def t194294 : CertTree := (.conflictDup 1 3 8 11)
theorem t194294_ok : checkTreeNode 12 85 14 [1,4,13,6,3,11,12,0,7,8,2] [] [] t194294 = true := by
  decide +kernel
def t194293 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194293_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,12,0,7,8,2] [13] [] t194293 = true := by
  decide +kernel
def t194292 : CertTree := (.conflictDup 4 7 7 11)
theorem t194292_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,13,8,7,10,2] [] [] t194292 = true := by
  decide +kernel
def t194291 : CertTree := (.conflictDup 2 4 8 11)
theorem t194291_ok : checkTreeNode 12 85 14 [1,4,13,6,3,11,0,8,7,10,2] [] [] t194291 = true := by
  decide +kernel
def t194290 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194290_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,0,8,7,10,2] [13] [] t194290 = true := by
  decide +kernel
def t194289 : CertTree := (.conflictDup 3 6 8 11)
theorem t194289_ok : checkTreeNode 12 85 14 [1,4,0,6,3,13,11,7,12,8,2] [] [] t194289 = true := by
  decide +kernel
def t194288 : CertTree := (.conflictDup 2 5 8 11)
theorem t194288_ok : checkTreeNode 12 85 14 [1,4,13,6,3,0,11,7,12,8,2] [] [] t194288 = true := by
  decide +kernel
def t194287 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194287_ok : checkTreeNode 12 85 14 [1,4,0,6,3,0,11,7,12,8,2] [13] [] t194287 = true := by
  decide +kernel
def t194286 : CertTree := (.conflictDup 5 7 8 11)
theorem t194286_ok : checkTreeNode 12 85 14 [1,4,0,6,3,12,11,7,13,8,2] [] [] t194286 = true := by
  decide +kernel
def t194285 : CertTree := (.conflictDup 0 3 6 8)
theorem t194285_ok : checkTreeNode 12 85 14 [1,4,13,6,3,12,11,7,0,8,2] [] [] t194285 = true := by
  decide +kernel
def t194284 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194284_ok : checkTreeNode 12 85 14 [1,4,0,6,3,12,11,7,0,8,2] [13] [] t194284 = true := by
  decide +kernel
def t194283 : CertTree := (.conflictDup 5 7 8 11)
theorem t194283_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,12,7,13,8,2] [] [] t194283 = true := by
  decide +kernel
def t194282 : CertTree := (.conflictDup 2 4 6 8)
theorem t194282_ok : checkTreeNode 12 85 14 [1,4,13,6,3,11,12,7,0,8,2] [] [] t194282 = true := by
  decide +kernel
def t194281 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194281_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,12,7,0,8,2] [13] [] t194281 = true := by
  decide +kernel
def t194280 : CertTree := (.conflictDup 3 6 8 11)
theorem t194280_ok : checkTreeNode 12 85 14 [1,4,0,6,3,13,7,11,12,8,2] [] [] t194280 = true := by
  decide +kernel
def t194279 : CertTree := (.conflictDup 2 5 8 11)
theorem t194279_ok : checkTreeNode 12 85 14 [1,4,13,6,3,0,7,11,12,8,2] [] [] t194279 = true := by
  decide +kernel
def t194278 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194278_ok : checkTreeNode 12 85 14 [1,4,0,6,3,0,7,11,12,8,2] [13] [] t194278 = true := by
  decide +kernel
def t194277 : CertTree := (.conflictDup 3 6 8 10)
theorem t194277_ok : checkTreeNode 12 85 14 [1,4,0,6,3,12,7,11,13,8,2] [] [] t194277 = true := by
  decide +kernel
def t194276 : CertTree := (.conflictDup 0 3 6 8)
theorem t194276_ok : checkTreeNode 12 85 14 [1,4,13,6,3,12,7,11,0,8,2] [] [] t194276 = true := by
  decide +kernel
def t194275 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194275_ok : checkTreeNode 12 85 14 [1,4,0,6,3,12,7,11,0,8,2] [13] [] t194275 = true := by
  decide +kernel
def t194274 : CertTree := (.conflictDup 4 7 8 10)
theorem t194274_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,7,12,13,8,2] [] [] t194274 = true := by
  decide +kernel
def t194273 : CertTree := (.conflictDup 2 4 6 8)
theorem t194273_ok : checkTreeNode 12 85 14 [1,4,13,6,3,11,7,12,0,8,2] [] [] t194273 = true := by
  decide +kernel
def t194272 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194272_ok : checkTreeNode 12 85 14 [1,4,0,6,3,11,7,12,0,8,2] [13] [] t194272 = true := by
  decide +kernel
def t172663 : CertTree := (.branch false t194302 [(2,t194303),(5,t194304)])
theorem t172663_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,12,11,7,8,2] [] [] t172663 = true := by
  dsimp only [t172663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194302_ok,t194303_ok,t194304_ok]
  decide +kernel
def t172662 : CertTree := (.conflictDup 4 6 8 10)
theorem t172662_ok : checkTreeNode 12 85 13 [1,4,0,6,3,12,0,11,7,8,2] [] [] t172662 = true := by
  decide +kernel
def t172661 : CertTree := (.conflictDup 0 3 8 11)
theorem t172661_ok : checkTreeNode 12 85 13 [1,4,12,6,3,0,0,11,7,8,2] [] [] t172661 = true := by
  decide +kernel
def t172660 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172660_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,0,11,7,8,2] [12] [] t172660 = true := by
  decide +kernel
def t172659 : CertTree := (.branch false t194299 [(2,t194300),(5,t194301)])
theorem t172659_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,11,12,7,8,2] [] [] t172659 = true := by
  dsimp only [t172659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194299_ok,t194300_ok,t194301_ok]
  decide +kernel
def t172658 : CertTree := (.conflictDup 4 6 8 10)
theorem t172658_ok : checkTreeNode 12 85 13 [1,4,0,6,3,12,11,0,7,8,2] [] [] t172658 = true := by
  decide +kernel
def t172657 : CertTree := (.conflictDup 0 3 8 11)
theorem t172657_ok : checkTreeNode 12 85 13 [1,4,12,6,3,0,11,0,7,8,2] [] [] t172657 = true := by
  decide +kernel
def t172656 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172656_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,11,0,7,8,2] [12] [] t172656 = true := by
  decide +kernel
def t172655 : CertTree := (.branch false t194296 [(2,t194297),(6,t194298)])
theorem t172655_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,0,12,7,8,2] [] [] t172655 = true := by
  dsimp only [t172655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194296_ok,t194297_ok,t194298_ok]
  decide +kernel
def t172654 : CertTree := (.branch false t194293 [(2,t194294),(7,t194295)])
theorem t172654_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,12,0,7,8,2] [] [] t172654 = true := by
  dsimp only [t172654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194293_ok,t194294_ok,t194295_ok]
  decide +kernel
def t172653 : CertTree := (.conflictDup 0 3 8 11)
theorem t172653_ok : checkTreeNode 12 85 13 [1,4,12,6,3,11,0,0,7,8,2] [] [] t172653 = true := by
  decide +kernel
def t172652 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t172652_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,0,0,7,8,2] [12] [] t172652 = true := by
  decide +kernel
def t172651 : CertTree := (.branch false t194290 [(2,t194291),(6,t194292)])
theorem t172651_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,0,8,7,10,2] [] [] t172651 = true := by
  dsimp only [t172651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194290_ok,t194291_ok,t194292_ok]
  decide +kernel
def t172650 : CertTree := (.conflictDup 6 8 8 10)
theorem t172650_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,12,7,11,8,2] [] [] t172650 = true := by
  decide +kernel
def t172649 : CertTree := (.conflictDup 3 6 8 11)
theorem t172649_ok : checkTreeNode 12 85 13 [1,4,0,6,3,12,0,7,11,8,2] [] [] t172649 = true := by
  decide +kernel
def t172648 : CertTree := (.conflictDup 2 5 8 11)
theorem t172648_ok : checkTreeNode 12 85 13 [1,4,12,6,3,0,0,7,11,8,2] [] [] t172648 = true := by
  decide +kernel
def t172647 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172647_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,0,7,11,8,2] [12] [] t172647 = true := by
  decide +kernel
def t172646 : CertTree := (.branch false t194287 [(2,t194288),(5,t194289)])
theorem t172646_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,11,7,12,8,2] [] [] t172646 = true := by
  dsimp only [t172646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194287_ok,t194288_ok,t194289_ok]
  decide +kernel
def t172645 : CertTree := (.branch false t194284 [(2,t194285),(8,t194286)])
theorem t172645_ok : checkTreeNode 12 85 13 [1,4,0,6,3,12,11,7,0,8,2] [] [] t172645 = true := by
  dsimp only [t172645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194284_ok,t194285_ok,t194286_ok]
  decide +kernel
def t172644 : CertTree := (.conflictDup 2 4 6 8)
theorem t172644_ok : checkTreeNode 12 85 13 [1,4,12,6,3,0,11,7,0,8,2] [] [] t172644 = true := by
  decide +kernel
def t172643 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172643_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,11,7,0,8,2] [12] [] t172643 = true := by
  decide +kernel
def t172642 : CertTree := (.conflictDup 3 6 8 10)
theorem t172642_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,0,7,12,8,2] [] [] t172642 = true := by
  decide +kernel
def t172641 : CertTree := (.branch false t194281 [(2,t194282),(8,t194283)])
theorem t172641_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,12,7,0,8,2] [] [] t172641 = true := by
  dsimp only [t172641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194281_ok,t194282_ok,t194283_ok]
  decide +kernel
def t172640 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t172640_ok : checkTreeNode 12 85 13 [1,4,12,6,3,11,0,7,0,8,2] [] [] t172640 = true := by
  decide +kernel
def t172639 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172639_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,0,7,0,8,2] [12] [] t172639 = true := by
  decide +kernel
def t172638 : CertTree := (.conflictDup 3 6 8 11)
theorem t172638_ok : checkTreeNode 12 85 13 [1,4,0,6,3,12,10,7,8,11,2] [] [] t172638 = true := by
  decide +kernel
def t172637 : CertTree := (.conflictDup 2 5 8 11)
theorem t172637_ok : checkTreeNode 12 85 13 [1,4,12,6,3,0,10,7,8,11,2] [] [] t172637 = true := by
  decide +kernel
def t172636 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172636_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,10,7,8,11,2] [12] [] t172636 = true := by
  decide +kernel
def t172635 : CertTree := (.conflictDup 6 8 8 10)
theorem t172635_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,7,12,11,8,2] [] [] t172635 = true := by
  decide +kernel
def t172634 : CertTree := (.conflictDup 3 6 8 11)
theorem t172634_ok : checkTreeNode 12 85 13 [1,4,0,6,3,12,7,0,11,8,2] [] [] t172634 = true := by
  decide +kernel
def t172633 : CertTree := (.conflictDup 2 5 8 11)
theorem t172633_ok : checkTreeNode 12 85 13 [1,4,12,6,3,0,7,0,11,8,2] [] [] t172633 = true := by
  decide +kernel
def t172632 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172632_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,7,0,11,8,2] [12] [] t172632 = true := by
  decide +kernel
def t172631 : CertTree := (.branch false t194278 [(2,t194279),(5,t194280)])
theorem t172631_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,7,11,12,8,2] [] [] t172631 = true := by
  dsimp only [t172631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194278_ok,t194279_ok,t194280_ok]
  decide +kernel
def t172630 : CertTree := (.branch false t194275 [(2,t194276),(8,t194277)])
theorem t172630_ok : checkTreeNode 12 85 13 [1,4,0,6,3,12,7,11,0,8,2] [] [] t172630 = true := by
  dsimp only [t172630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194275_ok,t194276_ok,t194277_ok]
  decide +kernel
def t172629 : CertTree := (.conflictDup 2 4 6 8)
theorem t172629_ok : checkTreeNode 12 85 13 [1,4,12,6,3,0,7,11,0,8,2] [] [] t172629 = true := by
  decide +kernel
def t172628 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172628_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,7,11,0,8,2] [12] [] t172628 = true := by
  decide +kernel
def t172627 : CertTree := (.conflictDup 3 6 8 10)
theorem t172627_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,7,0,12,8,2] [] [] t172627 = true := by
  decide +kernel
def t172626 : CertTree := (.branch false t194272 [(2,t194273),(8,t194274)])
theorem t172626_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,7,12,0,8,2] [] [] t172626 = true := by
  dsimp only [t172626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194272_ok,t194273_ok,t194274_ok]
  decide +kernel
def t172625 : CertTree := (.conflictDup 2 4 5 7)
theorem t172625_ok : checkTreeNode 12 85 13 [1,4,12,6,3,11,7,0,0,8,2] [] [] t172625 = true := by
  decide +kernel
def t172624 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172624_ok : checkTreeNode 12 85 13 [1,4,0,6,3,11,7,0,0,8,2] [12] [] t172624 = true := by
  decide +kernel
def t172623 : CertTree := (.conflictDup 3 6 8 11)
theorem t172623_ok : checkTreeNode 12 85 13 [1,4,0,6,3,12,7,10,8,11,2] [] [] t172623 = true := by
  decide +kernel
def t172622 : CertTree := (.conflictDup 2 5 8 11)
theorem t172622_ok : checkTreeNode 12 85 13 [1,4,12,6,3,0,7,10,8,11,2] [] [] t172622 = true := by
  decide +kernel
def t172621 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172621_ok : checkTreeNode 12 85 13 [1,4,0,6,3,0,7,10,8,11,2] [12] [] t172621 = true := by
  decide +kernel
def t138338 : CertTree := (.branch false t172660 [(2,t172661),(5,t172662),(6,t172663)])
theorem t138338_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,0,11,7,8,2] [] [] t138338 = true := by
  dsimp only [t138338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172660_ok,t172661_ok,t172662_ok,t172663_ok]
  decide +kernel
def t138337 : CertTree := (.branch false t172656 [(2,t172657),(5,t172658),(7,t172659)])
theorem t138337_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,11,0,7,8,2] [] [] t138337 = true := by
  dsimp only [t138337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172656_ok,t172657_ok,t172658_ok,t172659_ok]
  decide +kernel
def t138336 : CertTree := (.branch false t172652 [(2,t172653),(6,t172654),(7,t172655)])
theorem t138336_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,0,0,7,8,2] [] [] t138336 = true := by
  dsimp only [t138336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172652_ok,t172653_ok,t172654_ok,t172655_ok]
  decide +kernel
def t138335 : CertTree := (.conflictDup 2 4 8 11)
theorem t138335_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,0,0,7,8,2] [] [] t138335 = true := by
  decide +kernel
def t138334 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t138334_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,0,0,7,8,2] [11] [] t138334 = true := by
  decide +kernel
def t138333 : CertTree := (.conflictDup 6 8 8 11)
theorem t138333_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,11,8,7,10,2] [] [] t138333 = true := by
  decide +kernel
def t138332 : CertTree := (.advance 9 11 t172651)
theorem t138332_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,0,8,7,10,2] [] [] t138332 = true := by
  dsimp only [t138332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172651_ok]
  decide +kernel
def t138331 : CertTree := (.conflictDup 2 4 8 10)
theorem t138331_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,0,8,7,10,2] [] [] t138331 = true := by
  decide +kernel
def t138330 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138330_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,0,8,7,10,2] [11] [] t138330 = true := by
  decide +kernel
def t138329 : CertTree := (.conflictDup 6 8 8 10)
theorem t138329_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,10,8,7,11,2] [] [] t138329 = true := by
  decide +kernel
def t138328 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t138328_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,10,8,7,0,2] [] [] t138328 = true := by
  decide +kernel
def t138327 : CertTree := (.conflictDup 1 3 7 9)
theorem t138327_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,10,8,7,0,2] [] [] t138327 = true := by
  decide +kernel
def t138326 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t138326_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,10,8,7,0,2] [11] [] t138326 = true := by
  decide +kernel
def t138325 : CertTree := (.conflictDup 4 6 9 11)
theorem t138325_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,0,8,7,11,2] [] [] t138325 = true := by
  decide +kernel
def t138324 : CertTree := (.conflictDup 3 6 6 8)
theorem t138324_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,11,8,7,0,2] [] [] t138324 = true := by
  decide +kernel
def t138323 : CertTree := (.conflictDup 1 3 7 9)
theorem t138323_ok : checkTreeNode 12 85 12 [1,4,11,6,3,10,0,8,7,0,2] [] [] t138323 = true := by
  decide +kernel
def t138322 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t138322_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,0,8,7,0,2] [11] [] t138322 = true := by
  decide +kernel
def t138321 : CertTree := (.conflictDup 6 8 8 11)
theorem t138321_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,8,11,7,10,2] [] [] t138321 = true := by
  decide +kernel
def t138320 : CertTree := (.conflictDup 5 7 8 11)
theorem t138320_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,8,0,7,10,2] [] [] t138320 = true := by
  decide +kernel
def t138319 : CertTree := (.conflictDup 2 4 8 10)
theorem t138319_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,8,0,7,10,2] [] [] t138319 = true := by
  decide +kernel
def t138318 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138318_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,8,0,7,10,2] [11] [] t138318 = true := by
  decide +kernel
def t138317 : CertTree := (.conflictDup 6 8 8 10)
theorem t138317_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,8,10,7,11,2] [] [] t138317 = true := by
  decide +kernel
def t138316 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t138316_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,8,10,7,0,2] [] [] t138316 = true := by
  decide +kernel
def t138315 : CertTree := (.conflictDup 2 4 7 9)
theorem t138315_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,8,10,7,0,2] [] [] t138315 = true := by
  decide +kernel
def t138314 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t138314_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,8,10,7,0,2] [11] [] t138314 = true := by
  decide +kernel
def t138313 : CertTree := (.conflictDup 4 6 9 11)
theorem t138313_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,8,0,7,11,2] [] [] t138313 = true := by
  decide +kernel
def t138312 : CertTree := (.conflictDup 5 7 7 9)
theorem t138312_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,8,11,7,0,2] [] [] t138312 = true := by
  decide +kernel
def t138311 : CertTree := (.conflictDup 1 4 4 7)
theorem t138311_ok : checkTreeNode 12 85 12 [1,4,11,6,3,10,8,0,7,0,2] [] [] t138311 = true := by
  decide +kernel
def t138310 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t138310_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,8,0,7,0,2] [11] [] t138310 = true := by
  decide +kernel
def t138309 : CertTree := (.branch false t172647 [(2,t172648),(5,t172649),(6,t172650)])
theorem t138309_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,0,7,11,8,2] [] [] t138309 = true := by
  dsimp only [t138309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172647_ok,t172648_ok,t172649_ok,t172650_ok]
  decide +kernel
def t138308 : CertTree := (.branch false t172643 [(2,t172644),(5,t172645),(8,t172646)])
theorem t138308_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,11,7,0,8,2] [] [] t138308 = true := by
  dsimp only [t138308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172643_ok,t172644_ok,t172645_ok,t172646_ok]
  decide +kernel
def t138307 : CertTree := (.branch false t172639 [(2,t172640),(6,t172641),(8,t172642)])
theorem t138307_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,0,7,0,8,2] [] [] t138307 = true := by
  dsimp only [t138307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172639_ok,t172640_ok,t172641_ok,t172642_ok]
  decide +kernel
def t138306 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t138306_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,0,7,0,8,2] [] [] t138306 = true := by
  decide +kernel
def t138305 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138305_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,0,7,0,8,2] [11] [] t138305 = true := by
  decide +kernel
def t138304 : CertTree := (.conflictDup 6 8 8 10)
theorem t138304_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,11,7,8,10,2] [] [] t138304 = true := by
  decide +kernel
def t138303 : CertTree := (.conflictDup 3 6 8 11)
theorem t138303_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,0,7,8,10,2] [] [] t138303 = true := by
  decide +kernel
def t138302 : CertTree := (.conflictDup 2 5 8 11)
theorem t138302_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,0,7,8,10,2] [] [] t138302 = true := by
  decide +kernel
def t138301 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138301_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,0,7,8,10,2] [11] [] t138301 = true := by
  decide +kernel
def t138300 : CertTree := (.branch false t172636 [(2,t172637),(5,t172638)])
theorem t138300_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,10,7,8,11,2] [] [] t138300 = true := by
  dsimp only [t138300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172636_ok,t172637_ok,t172638_ok]
  decide +kernel
def t138299 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t138299_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,10,7,8,0,2] [] [] t138299 = true := by
  decide +kernel
def t138298 : CertTree := (.conflictDup 1 3 7 9)
theorem t138298_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,10,7,8,0,2] [] [] t138298 = true := by
  decide +kernel
def t138297 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t138297_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,10,7,8,0,2] [11] [] t138297 = true := by
  decide +kernel
def t138296 : CertTree := (.conflictDup 4 6 9 11)
theorem t138296_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,0,7,8,11,2] [] [] t138296 = true := by
  decide +kernel
def t138295 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t138295_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,11,7,8,0,2] [] [] t138295 = true := by
  decide +kernel
def t138294 : CertTree := (.conflictDup 1 3 7 9)
theorem t138294_ok : checkTreeNode 12 85 12 [1,4,11,6,3,10,0,7,8,0,2] [] [] t138294 = true := by
  decide +kernel
def t138293 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t138293_ok : checkTreeNode 12 85 12 [1,4,0,6,3,10,0,7,8,0,2] [11] [] t138293 = true := by
  decide +kernel
def t138292 : CertTree := (.branch false t172632 [(2,t172633),(5,t172634),(7,t172635)])
theorem t138292_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,7,0,11,8,2] [] [] t138292 = true := by
  dsimp only [t138292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172632_ok,t172633_ok,t172634_ok,t172635_ok]
  decide +kernel
def t138291 : CertTree := (.branch false t172628 [(2,t172629),(5,t172630),(8,t172631)])
theorem t138291_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,7,11,0,8,2] [] [] t138291 = true := by
  dsimp only [t138291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172628_ok,t172629_ok,t172630_ok,t172631_ok]
  decide +kernel
def t138290 : CertTree := (.branch false t172624 [(2,t172625),(7,t172626),(8,t172627)])
theorem t138290_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,7,0,0,8,2] [] [] t138290 = true := by
  dsimp only [t138290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172624_ok,t172625_ok,t172626_ok,t172627_ok]
  decide +kernel
def t138289 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t138289_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,7,0,0,8,2] [] [] t138289 = true := by
  decide +kernel
def t138288 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138288_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,7,0,0,8,2] [11] [] t138288 = true := by
  decide +kernel
def t138287 : CertTree := (.conflictDup 6 8 8 10)
theorem t138287_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,7,11,8,10,2] [] [] t138287 = true := by
  decide +kernel
def t138286 : CertTree := (.conflictDup 3 6 8 11)
theorem t138286_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,7,0,8,10,2] [] [] t138286 = true := by
  decide +kernel
def t138285 : CertTree := (.conflictDup 2 5 8 11)
theorem t138285_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,7,0,8,10,2] [] [] t138285 = true := by
  decide +kernel
def t138284 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138284_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,7,0,8,10,2] [11] [] t138284 = true := by
  decide +kernel
def t138283 : CertTree := (.branch false t172621 [(2,t172622),(5,t172623)])
theorem t138283_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,7,10,8,11,2] [] [] t138283 = true := by
  dsimp only [t138283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172621_ok,t172622_ok,t172623_ok]
  decide +kernel
def t138282 : CertTree := (.conflictDup 5 7 7 9)
theorem t138282_ok : checkTreeNode 12 85 12 [1,4,0,6,3,11,7,10,8,0,2] [] [] t138282 = true := by
  decide +kernel
def t138281 : CertTree := (.conflictDup 0 5 6 9)
theorem t138281_ok : checkTreeNode 12 85 12 [1,4,11,6,3,0,7,10,8,0,2] [] [] t138281 = true := by
  decide +kernel
def t138280 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t138280_ok : checkTreeNode 12 85 12 [1,4,0,6,3,0,7,10,8,0,2] [11] [] t138280 = true := by
  decide +kernel
def t99668 : CertTree := (.branch false t138334 [(2,t138335),(5,t138336),(6,t138337),(7,t138338)])
theorem t99668_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,0,0,7,8,2] [] [] t99668 = true := by
  dsimp only [t99668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138334_ok,t138335_ok,t138336_ok,t138337_ok,t138338_ok]
  decide +kernel
def t99667 : CertTree := (.branch false t138330 [(2,t138331),(5,t138332),(6,t138333)])
theorem t99667_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,0,8,7,10,2] [] [] t99667 = true := by
  dsimp only [t99667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138330_ok,t138331_ok,t138332_ok,t138333_ok]
  decide +kernel
def t99666 : CertTree := (.branch false t138326 [(2,t138327),(5,t138328),(9,t138329)])
theorem t99666_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,10,8,7,0,2] [] [] t99666 = true := by
  dsimp only [t99666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138326_ok,t138327_ok,t138328_ok,t138329_ok]
  decide +kernel
def t99665 : CertTree := (.branch false t138322 [(2,t138323),(6,t138324),(9,t138325)])
theorem t99665_ok : checkTreeNode 12 85 11 [1,4,0,6,3,10,0,8,7,0,2] [] [] t99665 = true := by
  dsimp only [t99665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138322_ok,t138323_ok,t138324_ok,t138325_ok]
  decide +kernel
def t99664 : CertTree := (.conflictDup 0 3 7 9)
theorem t99664_ok : checkTreeNode 12 85 11 [1,4,10,6,3,0,0,8,7,0,2] [] [] t99664 = true := by
  decide +kernel
def t99663 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t99663_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,0,8,7,0,2] [10] [] t99663 = true := by
  decide +kernel
def t99662 : CertTree := (.branch false t138318 [(2,t138319),(5,t138320),(7,t138321)])
theorem t99662_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,8,0,7,10,2] [] [] t99662 = true := by
  dsimp only [t99662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138318_ok,t138319_ok,t138320_ok,t138321_ok]
  decide +kernel
def t99661 : CertTree := (.branch false t138314 [(2,t138315),(5,t138316),(9,t138317)])
theorem t99661_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,8,10,7,0,2] [] [] t99661 = true := by
  dsimp only [t99661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138314_ok,t138315_ok,t138316_ok,t138317_ok]
  decide +kernel
def t99660 : CertTree := (.branch false t138310 [(2,t138311),(7,t138312),(9,t138313)])
theorem t99660_ok : checkTreeNode 12 85 11 [1,4,0,6,3,10,8,0,7,0,2] [] [] t99660 = true := by
  dsimp only [t99660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138310_ok,t138311_ok,t138312_ok,t138313_ok]
  decide +kernel
def t99659 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t99659_ok : checkTreeNode 12 85 11 [1,4,10,6,3,0,8,0,7,0,2] [] [] t99659 = true := by
  decide +kernel
def t99658 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t99658_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,8,0,7,0,2] [10] [] t99658 = true := by
  decide +kernel
def t99657 : CertTree := (.branch false t138305 [(2,t138306),(5,t138307),(6,t138308),(8,t138309)])
theorem t99657_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,0,7,0,8,2] [] [] t99657 = true := by
  dsimp only [t99657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138305_ok,t138306_ok,t138307_ok,t138308_ok,t138309_ok]
  decide +kernel
def t99656 : CertTree := (.branch false t138301 [(2,t138302),(5,t138303),(6,t138304)])
theorem t99656_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,0,7,8,10,2] [] [] t99656 = true := by
  dsimp only [t99656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138301_ok,t138302_ok,t138303_ok,t138304_ok]
  decide +kernel
def t99655 : CertTree := (.branch false t138297 [(2,t138298),(5,t138299),(9,t138300)])
theorem t99655_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,10,7,8,0,2] [] [] t99655 = true := by
  dsimp only [t99655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138297_ok,t138298_ok,t138299_ok,t138300_ok]
  decide +kernel
def t99654 : CertTree := (.branch false t138293 [(2,t138294),(6,t138295),(9,t138296)])
theorem t99654_ok : checkTreeNode 12 85 11 [1,4,0,6,3,10,0,7,8,0,2] [] [] t99654 = true := by
  dsimp only [t99654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138293_ok,t138294_ok,t138295_ok,t138296_ok]
  decide +kernel
def t99653 : CertTree := (.conflictDup 0 3 7 9)
theorem t99653_ok : checkTreeNode 12 85 11 [1,4,10,6,3,0,0,7,8,0,2] [] [] t99653 = true := by
  decide +kernel
def t99652 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t99652_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,0,7,8,0,2] [10] [] t99652 = true := by
  decide +kernel
def t99651 : CertTree := (.branch false t138288 [(2,t138289),(5,t138290),(7,t138291),(8,t138292)])
theorem t99651_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,7,0,0,8,2] [] [] t99651 = true := by
  dsimp only [t99651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138288_ok,t138289_ok,t138290_ok,t138291_ok,t138292_ok]
  decide +kernel
def t99650 : CertTree := (.branch false t138284 [(2,t138285),(5,t138286),(7,t138287)])
theorem t99650_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,7,0,8,10,2] [] [] t99650 = true := by
  dsimp only [t99650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138284_ok,t138285_ok,t138286_ok,t138287_ok]
  decide +kernel
def t99649 : CertTree := (.branch false t138280 [(2,t138281),(5,t138282),(9,t138283)])
theorem t99649_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,7,10,8,0,2] [] [] t99649 = true := by
  dsimp only [t99649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138280_ok,t138281_ok,t138282_ok,t138283_ok]
  decide +kernel
def t99648 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t99648_ok : checkTreeNode 12 85 11 [1,4,0,6,3,10,7,0,8,0,2] [] [] t99648 = true := by
  decide +kernel
def t99647 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t99647_ok : checkTreeNode 12 85 11 [1,4,10,6,3,0,7,0,8,0,2] [] [] t99647 = true := by
  decide +kernel
def t99646 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t99646_ok : checkTreeNode 12 85 11 [1,4,0,6,3,0,7,0,8,0,2] [10] [] t99646 = true := by
  decide +kernel
def t61750 : CertTree := (.advance 9 11 t99668)
theorem t61750_ok : checkTreeNode 12 85 10 [1,4,0,6,3,0,0,0,7,8,2] [] [] t61750 = true := by
  dsimp only [t61750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99668_ok]
  decide +kernel
def t61749 : CertTree := (.branch false t99663 [(2,t99664),(5,t99665),(6,t99666),(9,t99667)])
theorem t61749_ok : checkTreeNode 12 85 10 [1,4,0,6,3,0,0,8,7,0,2] [] [] t61749 = true := by
  dsimp only [t61749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99663_ok,t99664_ok,t99665_ok,t99666_ok,t99667_ok]
  decide +kernel
def t61748 : CertTree := (.branch false t99658 [(2,t99659),(5,t99660),(7,t99661),(9,t99662)])
theorem t61748_ok : checkTreeNode 12 85 10 [1,4,0,6,3,0,8,0,7,0,2] [] [] t61748 = true := by
  dsimp only [t61748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99658_ok,t99659_ok,t99660_ok,t99661_ok,t99662_ok]
  decide +kernel
def t61747 : CertTree := (.advance 9 11 t99657)
theorem t61747_ok : checkTreeNode 12 85 10 [1,4,0,6,3,0,0,7,0,8,2] [] [] t61747 = true := by
  dsimp only [t61747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99657_ok]
  decide +kernel
def t61746 : CertTree := (.branch false t99652 [(2,t99653),(5,t99654),(6,t99655),(9,t99656)])
theorem t61746_ok : checkTreeNode 12 85 10 [1,4,0,6,3,0,0,7,8,0,2] [] [] t61746 = true := by
  dsimp only [t61746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99652_ok,t99653_ok,t99654_ok,t99655_ok,t99656_ok]
  decide +kernel
def t61745 : CertTree := (.advance 9 11 t99651)
theorem t61745_ok : checkTreeNode 12 85 10 [1,4,0,6,3,0,7,0,0,8,2] [] [] t61745 = true := by
  dsimp only [t61745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99651_ok]
  decide +kernel
def t61744 : CertTree := (.branch false t99646 [(2,t99647),(5,t99648),(7,t99649),(9,t99650)])
theorem t61744_ok : checkTreeNode 12 85 10 [1,4,0,6,3,0,7,0,8,0,2] [] [] t61744 = true := by
  dsimp only [t61744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99646_ok,t99647_ok,t99648_ok,t99649_ok,t99650_ok]
  decide +kernel
def t32813 : CertTree := (.advance 3 5 t61750)
theorem t32813_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,0,0,7,8,2] [] [] t32813 = true := by
  dsimp only [t32813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61750_ok]
  decide +kernel
def t32812 : CertTree := (.advance 3 5 t61749)
theorem t32812_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,0,8,7,0,2] [] [] t32812 = true := by
  dsimp only [t32812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61749_ok]
  decide +kernel
def t32811 : CertTree := (.advance 3 5 t61748)
theorem t32811_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,8,0,7,0,2] [] [] t32811 = true := by
  dsimp only [t32811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61748_ok]
  decide +kernel
def t32810 : CertTree := (.dual 10 [(1,p 0x172d492e990730839439c834518828c2),(2,p 0x2d4a2239ce)] [])
theorem t32810_ok : checkTreeNode 12 85 9 [1,4,0,6,3,8,0,0,7,0,2] [] [] t32810 = true := by
  decide +kernel
def t32809 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t32809_ok : checkTreeNode 12 85 9 [1,4,8,6,3,0,0,0,7,0,2] [] [] t32809 = true := by
  decide +kernel
def t32808 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t32808_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,0,0,7,0,2] [8] [] t32808 = true := by
  decide +kernel
def t32807 : CertTree := (.advance 3 5 t61747)
theorem t32807_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,0,7,0,8,2] [] [] t32807 = true := by
  dsimp only [t32807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61747_ok]
  decide +kernel
def t32806 : CertTree := (.advance 3 5 t61746)
theorem t32806_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,0,7,8,0,2] [] [] t32806 = true := by
  dsimp only [t32806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61746_ok]
  decide +kernel
def t32805 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32805_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,8,7,0,0,2] [] [] t32805 = true := by
  decide +kernel
def t32804 : CertTree := (.dual 9998 [(833,p 0x175cb4a0b92730839441c834618830c2),(1667,p 0x2e4a52)] [])
theorem t32804_ok : checkTreeNode 12 85 9 [1,4,0,6,3,8,0,7,0,0,2] [] [] t32804 = true := by
  decide +kernel
def t32803 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t32803_ok : checkTreeNode 12 85 9 [1,4,8,6,3,0,0,7,0,0,2] [] [] t32803 = true := by
  decide +kernel
def t32802 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t32802_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,0,7,0,0,2] [8] [] t32802 = true := by
  decide +kernel
def t32801 : CertTree := (.advance 3 5 t61745)
theorem t32801_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,7,0,0,8,2] [] [] t32801 = true := by
  dsimp only [t32801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61745_ok]
  decide +kernel
def t32800 : CertTree := (.advance 3 5 t61744)
theorem t32800_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,7,0,8,0,2] [] [] t32800 = true := by
  dsimp only [t32800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61744_ok]
  decide +kernel
def t32799 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32799_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,7,8,0,0,2] [] [] t32799 = true := by
  decide +kernel
def t32798 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32798_ok : checkTreeNode 12 85 9 [1,4,0,6,3,8,7,0,0,0,2] [] [] t32798 = true := by
  decide +kernel
def t32797 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t32797_ok : checkTreeNode 12 85 9 [1,4,8,6,3,0,7,0,0,0,2] [] [] t32797 = true := by
  decide +kernel
def t32796 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t32796_ok : checkTreeNode 12 85 9 [1,4,0,6,3,0,7,0,0,0,2] [8] [] t32796 = true := by
  decide +kernel
def t16451 : CertTree := (.conflictDup 3 5 9 11)
theorem t16451_ok : checkTreeNode 12 85 8 [1,4,0,6,3,0,0,0,0,7,2] [] [] t16451 = true := by
  decide +kernel
def t16450 : CertTree := (.branch false t32808 [(2,t32809),(5,t32810),(6,t32811),(7,t32812),(9,t32813)])
theorem t16450_ok : checkTreeNode 12 85 8 [1,4,0,6,3,0,0,0,7,0,2] [] [] t16450 = true := by
  dsimp only [t16450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32808_ok,t32809_ok,t32810_ok,t32811_ok,t32812_ok,t32813_ok]
  decide +kernel
def t16449 : CertTree := (.branch false t32802 [(2,t32803),(5,t32804),(6,t32805),(8,t32806),(9,t32807)])
theorem t16449_ok : checkTreeNode 12 85 8 [1,4,0,6,3,0,0,7,0,0,2] [] [] t16449 = true := by
  dsimp only [t16449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32802_ok,t32803_ok,t32804_ok,t32805_ok,t32806_ok,t32807_ok]
  decide +kernel
def t16448 : CertTree := (.branch false t32796 [(2,t32797),(5,t32798),(7,t32799),(8,t32800),(9,t32801)])
theorem t16448_ok : checkTreeNode 12 85 8 [1,4,0,6,3,0,7,0,0,0,2] [] [] t16448 = true := by
  dsimp only [t16448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32796_ok,t32797_ok,t32798_ok,t32799_ok,t32800_ok,t32801_ok]
  decide +kernel
def t16447 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t16447_ok : checkTreeNode 12 85 8 [1,4,0,6,3,7,0,0,0,0,2] [] [] t16447 = true := by
  decide +kernel
def t16446 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t16446_ok : checkTreeNode 12 85 8 [1,4,7,6,3,0,0,0,0,0,2] [] [] t16446 = true := by
  decide +kernel
def t16445 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t16445_ok : checkTreeNode 12 85 8 [1,4,0,6,3,0,0,0,0,0,2] [7] [] t16445 = true := by
  decide +kernel
def t7620 : CertTree := (.branch false t16445 [(2,t16446),(5,t16447),(6,t16448),(7,t16449),(8,t16450),(9,t16451)])
theorem t7620_ok : checkTreeNode 12 85 7 [1,4,0,6,3,0,0,0,0,0,2] [] [] t7620 = true := by
  dsimp only [t7620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16445_ok,t16446_ok,t16447_ok,t16448_ok,t16449_ok,t16450_ok,t16451_ok]
  decide +kernel
end Pure12L85
