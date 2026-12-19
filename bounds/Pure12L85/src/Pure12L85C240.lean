import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190569 : CertTree := (.conflictDup 6 8 8 10)
theorem t190569_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,10,5,13,2,4] [] [] t190569 = true := by
  decide +kernel
def t190568 : CertTree := (.conflictDup 0 3 5 7)
theorem t190568_ok : checkTreeNode 12 85 14 [1,7,13,3,9,11,10,5,0,2,4] [] [] t190568 = true := by
  decide +kernel
def t190567 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190567_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,10,5,0,2,4] [13] [] t190567 = true := by
  decide +kernel
def t190566 : CertTree := (.conflictDup 4 6 8 11)
theorem t190566_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,11,5,13,2,4] [] [] t190566 = true := by
  decide +kernel
def t190565 : CertTree := (.conflictDup 2 4 6 8)
theorem t190565_ok : checkTreeNode 12 85 14 [1,7,13,3,9,10,11,5,0,2,4] [] [] t190565 = true := by
  decide +kernel
def t190564 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190564_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,11,5,0,2,4] [13] [] t190564 = true := by
  decide +kernel
def t165306 : CertTree := (.conflictDup 3 6 8 11)
theorem t165306_ok : checkTreeNode 12 85 13 [1,9,0,3,8,7,0,5,12,2,4] [] [] t165306 = true := by
  decide +kernel
def t165305 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t165305_ok : checkTreeNode 12 85 13 [1,9,0,3,8,7,12,5,0,2,4] [] [] t165305 = true := by
  decide +kernel
def t165304 : CertTree := (.conflictDup 2 4 4 6)
theorem t165304_ok : checkTreeNode 12 85 13 [1,9,12,3,8,7,0,5,0,2,4] [] [] t165304 = true := by
  decide +kernel
def t165303 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165303_ok : checkTreeNode 12 85 13 [1,9,0,3,8,7,0,5,0,2,4] [12] [] t165303 = true := by
  decide +kernel
def t165302 : CertTree := (.conflictDup 6 8 8 11)
theorem t165302_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,12,5,11,2,4] [] [] t165302 = true := by
  decide +kernel
def t165301 : CertTree := (.conflictDup 3 6 7 11)
theorem t165301_ok : checkTreeNode 12 85 13 [1,8,0,3,7,12,0,5,11,2,4] [] [] t165301 = true := by
  decide +kernel
def t165300 : CertTree := (.conflictDup 2 5 7 11)
theorem t165300_ok : checkTreeNode 12 85 13 [1,8,12,3,7,0,0,5,11,2,4] [] [] t165300 = true := by
  decide +kernel
def t165299 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t165299_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,0,5,11,2,4] [12] [] t165299 = true := by
  decide +kernel
def t165298 : CertTree := (.conflictDup 4 6 8 11)
theorem t165298_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,0,5,12,2,4] [] [] t165298 = true := by
  decide +kernel
def t165297 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t165297_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,12,5,0,2,4] [] [] t165297 = true := by
  decide +kernel
def t165296 : CertTree := (.conflictDup 0 3 3 6)
theorem t165296_ok : checkTreeNode 12 85 13 [1,8,12,3,7,11,0,5,0,2,4] [] [] t165296 = true := by
  decide +kernel
def t165295 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165295_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,0,5,0,2,4] [12] [] t165295 = true := by
  decide +kernel
def t165294 : CertTree := (.conflictDup 6 8 8 10)
theorem t165294_ok : checkTreeNode 12 85 13 [1,7,0,3,10,11,9,5,12,2,4] [] [] t165294 = true := by
  decide +kernel
def t165293 : CertTree := (.conflictDup 2 5 5 8)
theorem t165293_ok : checkTreeNode 12 85 13 [1,7,12,3,10,11,9,5,0,2,4] [] [] t165293 = true := by
  decide +kernel
def t165292 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165292_ok : checkTreeNode 12 85 13 [1,7,0,3,10,11,9,5,0,2,4] [12] [] t165292 = true := by
  decide +kernel
def t165291 : CertTree := (.conflictDup 3 5 8 10)
theorem t165291_ok : checkTreeNode 12 85 13 [1,7,0,3,11,9,10,5,12,2,4] [] [] t165291 = true := by
  decide +kernel
def t165290 : CertTree := (.conflictDup 2 4 6 8)
theorem t165290_ok : checkTreeNode 12 85 13 [1,7,12,3,11,9,10,5,0,2,4] [] [] t165290 = true := by
  decide +kernel
def t165289 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165289_ok : checkTreeNode 12 85 13 [1,7,0,3,11,9,10,5,0,2,4] [12] [] t165289 = true := by
  decide +kernel
def t165288 : CertTree := (.conflictDup 4 6 7 10)
theorem t165288_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,11,5,12,2,4] [] [] t165288 = true := by
  decide +kernel
def t165287 : CertTree := (.conflictDup 2 5 5 8)
theorem t165287_ok : checkTreeNode 12 85 13 [1,7,12,3,10,9,11,5,0,2,4] [] [] t165287 = true := by
  decide +kernel
def t165286 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165286_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,11,5,0,2,4] [12] [] t165286 = true := by
  decide +kernel
def t165285 : CertTree := (.branch false t190567 [(2,t190568),(8,t190569)])
theorem t165285_ok : checkTreeNode 12 85 13 [1,7,0,3,9,11,10,5,0,2,4] [] [] t165285 = true := by
  dsimp only [t165285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190567_ok,t190568_ok,t190569_ok]
  decide +kernel
def t165284 : CertTree := (.branch false t190564 [(2,t190565),(8,t190566)])
theorem t165284_ok : checkTreeNode 12 85 13 [1,7,0,3,9,10,11,5,0,2,4] [] [] t165284 = true := by
  dsimp only [t165284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190564_ok,t190565_ok,t190566_ok]
  decide +kernel
def t128685 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t128685_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,7,5,11,2,4] [] [] t128685 = true := by
  decide +kernel
def t128684 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128684_ok : checkTreeNode 12 85 12 [1,9,0,3,11,8,7,5,0,2,4] [] [] t128684 = true := by
  decide +kernel
def t128683 : CertTree := (.conflictDup 1 3 5 8)
theorem t128683_ok : checkTreeNode 12 85 12 [1,9,11,3,0,8,7,5,0,2,4] [] [] t128683 = true := by
  decide +kernel
def t128682 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128682_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,7,5,0,2,4] [11] [] t128682 = true := by
  decide +kernel
def t128681 : CertTree := (.conflictDup 5 7 8 11)
theorem t128681_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,7,5,11,2,4] [] [] t128681 = true := by
  decide +kernel
def t128680 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t128680_ok : checkTreeNode 12 85 12 [1,8,0,3,11,10,7,5,0,2,4] [] [] t128680 = true := by
  decide +kernel
def t128679 : CertTree := (.conflictDup 1 4 5 8)
theorem t128679_ok : checkTreeNode 12 85 12 [1,8,11,3,0,10,7,5,0,2,4] [] [] t128679 = true := by
  decide +kernel
def t128678 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128678_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,7,5,0,2,4] [11] [] t128678 = true := by
  decide +kernel
def t128677 : CertTree := (.conflictDup 2 4 8 10)
theorem t128677_ok : checkTreeNode 12 85 12 [1,8,10,3,0,0,7,5,11,2,4] [] [] t128677 = true := by
  decide +kernel
def t128676 : CertTree := (.conflictDup 1 3 5 7)
theorem t128676_ok : checkTreeNode 12 85 12 [1,8,10,3,0,11,7,5,0,2,4] [] [] t128676 = true := by
  decide +kernel
def t128675 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e4473143188),(2,p 0x318c)] [])
theorem t128675_ok : checkTreeNode 12 85 12 [1,8,10,3,11,0,7,5,0,2,4] [] [] t128675 = true := by
  decide +kernel
def t128674 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t128674_ok : checkTreeNode 12 85 12 [1,8,10,3,0,0,7,5,0,2,4] [11] [] t128674 = true := by
  decide +kernel
def t128673 : CertTree := (.conflictDup 6 8 8 10)
theorem t128673_ok : checkTreeNode 12 85 12 [1,9,0,3,0,7,8,5,11,2,4] [] [] t128673 = true := by
  decide +kernel
def t128672 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128672_ok : checkTreeNode 12 85 12 [1,9,0,3,11,7,8,5,0,2,4] [] [] t128672 = true := by
  decide +kernel
def t128671 : CertTree := (.conflictDup 1 3 5 8)
theorem t128671_ok : checkTreeNode 12 85 12 [1,9,11,3,0,7,8,5,0,2,4] [] [] t128671 = true := by
  decide +kernel
def t128670 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128670_ok : checkTreeNode 12 85 12 [1,9,0,3,0,7,8,5,0,2,4] [11] [] t128670 = true := by
  decide +kernel
def t128669 : CertTree := (.branch false t165303 [(2,t165304),(6,t165305),(8,t165306)])
theorem t128669_ok : checkTreeNode 12 85 12 [1,9,0,3,8,7,0,5,0,2,4] [] [] t128669 = true := by
  dsimp only [t128669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165303_ok,t165304_ok,t165305_ok,t165306_ok]
  decide +kernel
def t128668 : CertTree := (.conflictDup 5 7 8 11)
theorem t128668_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,10,5,11,2,4] [] [] t128668 = true := by
  decide +kernel
def t128667 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t128667_ok : checkTreeNode 12 85 12 [1,8,0,3,11,7,10,5,0,2,4] [] [] t128667 = true := by
  decide +kernel
def t128666 : CertTree := (.conflictDup 1 4 5 8)
theorem t128666_ok : checkTreeNode 12 85 12 [1,8,11,3,0,7,10,5,0,2,4] [] [] t128666 = true := by
  decide +kernel
def t128665 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128665_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,10,5,0,2,4] [11] [] t128665 = true := by
  decide +kernel
def t128664 : CertTree := (.conflictDup 4 6 8 11)
theorem t128664_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,0,5,11,2,4] [] [] t128664 = true := by
  decide +kernel
def t128663 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t128663_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,11,5,0,2,4] [] [] t128663 = true := by
  decide +kernel
def t128662 : CertTree := (.conflictDup 0 3 3 6)
theorem t128662_ok : checkTreeNode 12 85 12 [1,8,11,3,10,7,0,5,0,2,4] [] [] t128662 = true := by
  decide +kernel
def t128661 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128661_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,0,5,0,2,4] [11] [] t128661 = true := by
  decide +kernel
def t128660 : CertTree := (.branch false t165299 [(2,t165300),(5,t165301),(6,t165302)])
theorem t128660_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,0,5,11,2,4] [] [] t128660 = true := by
  dsimp only [t128660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165299_ok,t165300_ok,t165301_ok,t165302_ok]
  decide +kernel
def t128659 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t128659_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,11,5,0,2,4] [] [] t128659 = true := by
  decide +kernel
def t128658 : CertTree := (.branch false t165295 [(2,t165296),(6,t165297),(8,t165298)])
theorem t128658_ok : checkTreeNode 12 85 12 [1,8,0,3,7,11,0,5,0,2,4] [] [] t128658 = true := by
  dsimp only [t128658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165295_ok,t165296_ok,t165297_ok,t165298_ok]
  decide +kernel
def t128657 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t128657_ok : checkTreeNode 12 85 12 [1,8,11,3,7,0,0,5,0,2,4] [] [] t128657 = true := by
  decide +kernel
def t128656 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t128656_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,0,5,0,2,4] [11] [] t128656 = true := by
  decide +kernel
def t128655 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t128655_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,9,5,11,2,4] [] [] t128655 = true := by
  decide +kernel
def t128654 : CertTree := (.conflictDup 3 5 6 8)
theorem t128654_ok : checkTreeNode 12 85 12 [1,7,0,3,11,10,9,5,0,2,4] [] [] t128654 = true := by
  decide +kernel
def t128653 : CertTree := (.conflictDup 2 4 6 8)
theorem t128653_ok : checkTreeNode 12 85 12 [1,7,11,3,0,10,9,5,0,2,4] [] [] t128653 = true := by
  decide +kernel
def t128652 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128652_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,9,5,0,2,4] [11] [] t128652 = true := by
  decide +kernel
def t128651 : CertTree := (.conflictDup 3 5 8 10)
theorem t128651_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,9,5,11,2,4] [] [] t128651 = true := by
  decide +kernel
def t128650 : CertTree := (.branch false t165292 [(2,t165293),(8,t165294)])
theorem t128650_ok : checkTreeNode 12 85 12 [1,7,0,3,10,11,9,5,0,2,4] [] [] t128650 = true := by
  dsimp only [t128650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165292_ok,t165293_ok,t165294_ok]
  decide +kernel
def t128649 : CertTree := (.conflictDup 2 4 6 8)
theorem t128649_ok : checkTreeNode 12 85 12 [1,7,11,3,10,0,9,5,0,2,4] [] [] t128649 = true := by
  decide +kernel
def t128648 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128648_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,9,5,0,2,4] [11] [] t128648 = true := by
  decide +kernel
def t128647 : CertTree := (.conflictDup 1 3 8 11)
theorem t128647_ok : checkTreeNode 12 85 12 [1,7,10,3,0,0,9,5,11,2,4] [] [] t128647 = true := by
  decide +kernel
def t128646 : CertTree := (.conflictDup 1 4 5 7)
theorem t128646_ok : checkTreeNode 12 85 12 [1,7,10,3,0,11,9,5,0,2,4] [] [] t128646 = true := by
  decide +kernel
def t128645 : CertTree := (.conflictDup 3 5 6 8)
theorem t128645_ok : checkTreeNode 12 85 12 [1,7,10,3,11,0,9,5,0,2,4] [] [] t128645 = true := by
  decide +kernel
def t128644 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t128644_ok : checkTreeNode 12 85 12 [1,7,10,3,0,0,9,5,0,2,4] [11] [] t128644 = true := by
  decide +kernel
def t128643 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t128643_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,10,5,11,2,4] [] [] t128643 = true := by
  decide +kernel
def t128642 : CertTree := (.branch false t165289 [(2,t165290),(8,t165291)])
theorem t128642_ok : checkTreeNode 12 85 12 [1,7,0,3,11,9,10,5,0,2,4] [] [] t128642 = true := by
  dsimp only [t128642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165289_ok,t165290_ok,t165291_ok]
  decide +kernel
def t128641 : CertTree := (.conflictDup 0 3 5 7)
theorem t128641_ok : checkTreeNode 12 85 12 [1,7,11,3,0,9,10,5,0,2,4] [] [] t128641 = true := by
  decide +kernel
def t128640 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128640_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,10,5,0,2,4] [11] [] t128640 = true := by
  decide +kernel
def t128639 : CertTree := (.conflictDup 3 5 8 10)
theorem t128639_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,0,5,11,2,4] [] [] t128639 = true := by
  decide +kernel
def t128638 : CertTree := (.branch false t165286 [(2,t165287),(8,t165288)])
theorem t128638_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,11,5,0,2,4] [] [] t128638 = true := by
  dsimp only [t128638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165286_ok,t165287_ok,t165288_ok]
  decide +kernel
def t128637 : CertTree := (.conflictDup 0 3 4 6)
theorem t128637_ok : checkTreeNode 12 85 12 [1,7,11,3,10,9,0,5,0,2,4] [] [] t128637 = true := by
  decide +kernel
def t128636 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128636_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,0,5,0,2,4] [11] [] t128636 = true := by
  decide +kernel
def t128635 : CertTree := (.dual 7 [(1,p 0x44831431882c418820c2)] [])
theorem t128635_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,10,5,11,2,4] [] [] t128635 = true := by
  decide +kernel
def t128634 : CertTree := (.advance 3 5 t165285)
theorem t128634_ok : checkTreeNode 12 85 12 [1,7,0,3,9,11,10,5,0,2,4] [] [] t128634 = true := by
  dsimp only [t128634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165285_ok]
  decide +kernel
def t128633 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e4473143188),(2,p 0x318c)] [])
theorem t128633_ok : checkTreeNode 12 85 12 [1,7,11,3,9,0,10,5,0,2,4] [] [] t128633 = true := by
  decide +kernel
def t128632 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128632_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,10,5,0,2,4] [11] [] t128632 = true := by
  decide +kernel
def t128631 : CertTree := (.conflictDup 3 6 7 11)
theorem t128631_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,0,5,11,2,4] [] [] t128631 = true := by
  decide +kernel
def t128630 : CertTree := (.advance 3 5 t165284)
theorem t128630_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,11,5,0,2,4] [] [] t128630 = true := by
  dsimp only [t128630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165284_ok]
  decide +kernel
def t128629 : CertTree := (.conflictDup 0 3 4 6)
theorem t128629_ok : checkTreeNode 12 85 12 [1,7,11,3,9,10,0,5,0,2,4] [] [] t128629 = true := by
  decide +kernel
def t128628 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128628_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,0,5,0,2,4] [11] [] t128628 = true := by
  decide +kernel
def t91287 : CertTree := (.branch false t128682 [(2,t128683),(4,t128684),(8,t128685)])
theorem t91287_ok : checkTreeNode 12 85 11 [1,9,0,3,0,8,7,5,0,2,4] [] [] t91287 = true := by
  dsimp only [t91287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128682_ok,t128683_ok,t128684_ok,t128685_ok]
  decide +kernel
def t91286 : CertTree := (.conflictDup 6 8 8 10)
theorem t91286_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,7,5,10,2,4] [] [] t91286 = true := by
  decide +kernel
def t91285 : CertTree := (.branch false t128678 [(2,t128679),(4,t128680),(8,t128681)])
theorem t91285_ok : checkTreeNode 12 85 11 [1,8,0,3,0,10,7,5,0,2,4] [] [] t91285 = true := by
  dsimp only [t91285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128678_ok,t128679_ok,t128680_ok,t128681_ok]
  decide +kernel
def t91284 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91284_ok : checkTreeNode 12 85 11 [1,8,0,3,10,0,7,5,0,2,4] [] [] t91284 = true := by
  decide +kernel
def t91283 : CertTree := (.branch false t128674 [(4,t128675),(5,t128676),(8,t128677)])
theorem t91283_ok : checkTreeNode 12 85 11 [1,8,10,3,0,0,7,5,0,2,4] [] [] t91283 = true := by
  dsimp only [t91283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128674_ok,t128675_ok,t128676_ok,t128677_ok]
  decide +kernel
def t91282 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91282_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,7,5,0,2,4] [10] [] t91282 = true := by
  decide +kernel
def t91281 : CertTree := (.conflictDup 2 4 8 10)
theorem t91281_ok : checkTreeNode 12 85 11 [1,0,9,3,0,7,8,5,10,2,4] [] [] t91281 = true := by
  decide +kernel
def t91280 : CertTree := (.conflictDup 3 5 6 8)
theorem t91280_ok : checkTreeNode 12 85 11 [1,0,9,3,10,7,8,5,0,2,4] [] [] t91280 = true := by
  decide +kernel
def t91279 : CertTree := (.conflictDup 0 3 5 8)
theorem t91279_ok : checkTreeNode 12 85 11 [1,10,9,3,0,7,8,5,0,2,4] [] [] t91279 = true := by
  decide +kernel
def t91278 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91278_ok : checkTreeNode 12 85 11 [1,0,9,3,0,7,8,5,0,2,4] [10] [] t91278 = true := by
  decide +kernel
def t91277 : CertTree := (.branch false t128670 [(2,t128671),(4,t128672),(8,t128673)])
theorem t91277_ok : checkTreeNode 12 85 11 [1,9,0,3,0,7,8,5,0,2,4] [] [] t91277 = true := by
  dsimp only [t91277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128670_ok,t128671_ok,t128672_ok,t128673_ok]
  decide +kernel
def t91276 : CertTree := (.advance 3 5 t128669)
theorem t91276_ok : checkTreeNode 12 85 11 [1,9,0,3,8,7,0,5,0,2,4] [] [] t91276 = true := by
  dsimp only [t91276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128669_ok]
  decide +kernel
def t91275 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t91275_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,0,5,10,2,4] [] [] t91275 = true := by
  decide +kernel
def t91274 : CertTree := (.branch false t128665 [(2,t128666),(4,t128667),(8,t128668)])
theorem t91274_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,10,5,0,2,4] [] [] t91274 = true := by
  dsimp only [t91274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128665_ok,t128666_ok,t128667_ok,t128668_ok]
  decide +kernel
def t91273 : CertTree := (.branch false t128661 [(2,t128662),(6,t128663),(8,t128664)])
theorem t91273_ok : checkTreeNode 12 85 11 [1,8,0,3,10,7,0,5,0,2,4] [] [] t91273 = true := by
  dsimp only [t91273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128661_ok,t128662_ok,t128663_ok,t128664_ok]
  decide +kernel
def t91272 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t91272_ok : checkTreeNode 12 85 11 [1,8,10,3,0,7,0,5,0,2,4] [] [] t91272 = true := by
  decide +kernel
def t91271 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91271_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,0,5,0,2,4] [10] [] t91271 = true := by
  decide +kernel
def t91270 : CertTree := (.branch false t128656 [(2,t128657),(5,t128658),(6,t128659),(8,t128660)])
theorem t91270_ok : checkTreeNode 12 85 11 [1,8,0,3,7,0,0,5,0,2,4] [] [] t91270 = true := by
  dsimp only [t91270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128656_ok,t128657_ok,t128658_ok,t128659_ok,t128660_ok]
  decide +kernel
def t91269 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t91269_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,9,5,10,2,4] [] [] t91269 = true := by
  decide +kernel
def t91268 : CertTree := (.branch false t128652 [(2,t128653),(4,t128654),(8,t128655)])
theorem t91268_ok : checkTreeNode 12 85 11 [1,7,0,3,0,10,9,5,0,2,4] [] [] t91268 = true := by
  dsimp only [t91268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128652_ok,t128653_ok,t128654_ok,t128655_ok]
  decide +kernel
def t91267 : CertTree := (.branch false t128648 [(2,t128649),(5,t128650),(8,t128651)])
theorem t91267_ok : checkTreeNode 12 85 11 [1,7,0,3,10,0,9,5,0,2,4] [] [] t91267 = true := by
  dsimp only [t91267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128648_ok,t128649_ok,t128650_ok,t128651_ok]
  decide +kernel
def t91266 : CertTree := (.branch false t128644 [(4,t128645),(5,t128646),(8,t128647)])
theorem t91266_ok : checkTreeNode 12 85 11 [1,7,10,3,0,0,9,5,0,2,4] [] [] t91266 = true := by
  dsimp only [t91266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128644_ok,t128645_ok,t128646_ok,t128647_ok]
  decide +kernel
def t91265 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91265_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,9,5,0,2,4] [10] [] t91265 = true := by
  decide +kernel
def t91264 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t91264_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,0,5,10,2,4] [] [] t91264 = true := by
  decide +kernel
def t91263 : CertTree := (.branch false t128640 [(2,t128641),(4,t128642),(8,t128643)])
theorem t91263_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,10,5,0,2,4] [] [] t91263 = true := by
  dsimp only [t91263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128640_ok,t128641_ok,t128642_ok,t128643_ok]
  decide +kernel
def t91262 : CertTree := (.branch false t128636 [(2,t128637),(6,t128638),(8,t128639)])
theorem t91262_ok : checkTreeNode 12 85 11 [1,7,0,3,10,9,0,5,0,2,4] [] [] t91262 = true := by
  dsimp only [t91262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128636_ok,t128637_ok,t128638_ok,t128639_ok]
  decide +kernel
def t91261 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t91261_ok : checkTreeNode 12 85 11 [1,7,10,3,0,9,0,5,0,2,4] [] [] t91261 = true := by
  decide +kernel
def t91260 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91260_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,0,5,0,2,4] [10] [] t91260 = true := by
  decide +kernel
def t91259 : CertTree := (.conflictDup 3 5 8 10)
theorem t91259_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,0,5,10,2,4] [] [] t91259 = true := by
  decide +kernel
def t91258 : CertTree := (.branch false t128632 [(2,t128633),(5,t128634),(8,t128635)])
theorem t91258_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,10,5,0,2,4] [] [] t91258 = true := by
  dsimp only [t91258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128632_ok,t128633_ok,t128634_ok,t128635_ok]
  decide +kernel
def t91257 : CertTree := (.branch false t128628 [(2,t128629),(6,t128630),(8,t128631)])
theorem t91257_ok : checkTreeNode 12 85 11 [1,7,0,3,9,10,0,5,0,2,4] [] [] t91257 = true := by
  dsimp only [t91257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128628_ok,t128629_ok,t128630_ok,t128631_ok]
  decide +kernel
def t91256 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t91256_ok : checkTreeNode 12 85 11 [1,7,10,3,9,0,0,5,0,2,4] [] [] t91256 = true := by
  decide +kernel
def t91255 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t91255_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,0,5,0,2,4] [10] [] t91255 = true := by
  decide +kernel
def t54955 : CertTree := (.conflictDup 5 7 8 11)
theorem t54955_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,7,5,9,2,4] [] [] t54955 = true := by
  decide +kernel
def t54954 : CertTree := (.conflictDup 3 5 6 8)
theorem t54954_ok : checkTreeNode 12 85 10 [1,0,0,3,9,8,7,5,0,2,4] [] [] t54954 = true := by
  decide +kernel
def t54953 : CertTree := (.conflictDup 2 4 6 8)
theorem t54953_ok : checkTreeNode 12 85 10 [1,0,9,3,0,8,7,5,0,2,4] [] [] t54953 = true := by
  decide +kernel
def t54952 : CertTree := (.advance 0 2 t91287)
theorem t54952_ok : checkTreeNode 12 85 10 [1,9,0,3,0,8,7,5,0,2,4] [] [] t54952 = true := by
  dsimp only [t54952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91287_ok]
  decide +kernel
def t54951 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t54951_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,7,5,0,2,4] [9] [] t54951 = true := by
  decide +kernel
def t54950 : CertTree := (.branch false t91282 [(2,t91283),(4,t91284),(5,t91285),(8,t91286)])
theorem t54950_ok : checkTreeNode 12 85 10 [1,8,0,3,0,0,7,5,0,2,4] [] [] t54950 = true := by
  dsimp only [t54950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91282_ok,t91283_ok,t91284_ok,t91285_ok,t91286_ok]
  decide +kernel
def t54949 : CertTree := (.conflictDup 5 7 8 11)
theorem t54949_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,8,5,9,2,4] [] [] t54949 = true := by
  decide +kernel
def t54948 : CertTree := (.dual 9998 [(526,p 0x172d281693894986962882),(181,p 0x172d281693894985962882),(115,p 0x172d281693894985922082),(181,p 0xb96940b49c5922082),(148,p 0x94a448e1882),(148,p 0x38e1882),(691,p 0xa1082)] [])
theorem t54948_ok : checkTreeNode 12 85 10 [1,0,0,3,9,7,8,5,0,2,4] [] [] t54948 = true := by
  decide +kernel
def t54947 : CertTree := (.branch false t91278 [(1,t91279),(4,t91280),(8,t91281)])
theorem t54947_ok : checkTreeNode 12 85 10 [1,0,9,3,0,7,8,5,0,2,4] [] [] t54947 = true := by
  dsimp only [t54947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91278_ok,t91279_ok,t91280_ok,t91281_ok]
  decide +kernel
def t54946 : CertTree := (.advance 0 2 t91277)
theorem t54946_ok : checkTreeNode 12 85 10 [1,9,0,3,0,7,8,5,0,2,4] [] [] t54946 = true := by
  dsimp only [t54946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91277_ok]
  decide +kernel
def t54945 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t54945_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,8,5,0,2,4] [9] [] t54945 = true := by
  decide +kernel
def t54944 : CertTree := (.conflictDup 4 6 8 11)
theorem t54944_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,0,5,9,2,4] [] [] t54944 = true := by
  decide +kernel
def t54943 : CertTree := (.dual 9998 [(526,p 0x172d281693894986962882),(181,p 0x172d281693894985962882),(115,p 0x172d281693894985922082),(181,p 0xb96940b49c5922082),(148,p 0x94a448e1882),(148,p 0x38e1882),(691,p 0xa1082)] [])
theorem t54943_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,9,5,0,2,4] [] [] t54943 = true := by
  decide +kernel
def t54942 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54942_ok : checkTreeNode 12 85 10 [1,0,9,3,8,7,0,5,0,2,4] [] [] t54942 = true := by
  decide +kernel
def t54941 : CertTree := (.advance 0 2 t91276)
theorem t54941_ok : checkTreeNode 12 85 10 [1,9,0,3,8,7,0,5,0,2,4] [] [] t54941 = true := by
  dsimp only [t54941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91276_ok]
  decide +kernel
def t54940 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t54940_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,0,5,0,2,4] [9] [] t54940 = true := by
  decide +kernel
def t54939 : CertTree := (.branch false t91271 [(2,t91272),(4,t91273),(6,t91274),(8,t91275)])
theorem t54939_ok : checkTreeNode 12 85 10 [1,8,0,3,0,7,0,5,0,2,4] [] [] t54939 = true := by
  dsimp only [t54939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91271_ok,t91272_ok,t91273_ok,t91274_ok,t91275_ok]
  decide +kernel
def t54938 : CertTree := (.conflictDup 4 6 8 11)
theorem t54938_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,0,5,9,2,4] [] [] t54938 = true := by
  decide +kernel
def t54937 : CertTree := (.dual 9998 [(526,p 0x172d281693894986962882),(181,p 0x172d281693894985962882),(115,p 0x172d281693894985922082),(181,p 0xb96940b49c5922082),(148,p 0x94a448e1882),(148,p 0x38e1882),(691,p 0xa1082)] [])
theorem t54937_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,9,5,0,2,4] [] [] t54937 = true := by
  decide +kernel
def t54936 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54936_ok : checkTreeNode 12 85 10 [1,0,9,3,7,8,0,5,0,2,4] [] [] t54936 = true := by
  decide +kernel
def t54935 : CertTree := (.conflictDup 0 2 3 5)
theorem t54935_ok : checkTreeNode 12 85 10 [1,9,0,3,7,8,0,5,0,2,4] [] [] t54935 = true := by
  decide +kernel
def t54934 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t54934_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,0,5,0,2,4] [9] [] t54934 = true := by
  decide +kernel
def t54933 : CertTree := (.advance 3 5 t91270)
theorem t54933_ok : checkTreeNode 12 85 10 [1,8,0,3,7,0,0,5,0,2,4] [] [] t54933 = true := by
  dsimp only [t54933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91270_ok]
  decide +kernel
def t54932 : CertTree := (.dual 7 [(1,p 0x2e89a31482c418820c2)] [])
theorem t54932_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,0,5,9,2,4] [] [] t54932 = true := by
  decide +kernel
def t54931 : CertTree := (.branch false t91265 [(2,t91266),(4,t91267),(5,t91268),(8,t91269)])
theorem t54931_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,9,5,0,2,4] [] [] t54931 = true := by
  dsimp only [t54931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91265_ok,t91266_ok,t91267_ok,t91268_ok,t91269_ok]
  decide +kernel
def t54930 : CertTree := (.branch false t91260 [(2,t91261),(4,t91262),(6,t91263),(8,t91264)])
theorem t54930_ok : checkTreeNode 12 85 10 [1,7,0,3,0,9,0,5,0,2,4] [] [] t54930 = true := by
  dsimp only [t54930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91260_ok,t91261_ok,t91262_ok,t91263_ok,t91264_ok]
  decide +kernel
def t54929 : CertTree := (.branch false t91255 [(2,t91256),(5,t91257),(6,t91258),(8,t91259)])
theorem t54929_ok : checkTreeNode 12 85 10 [1,7,0,3,9,0,0,5,0,2,4] [] [] t54929 = true := by
  dsimp only [t54929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91255_ok,t91256_ok,t91257_ok,t91258_ok,t91259_ok]
  decide +kernel
def t54928 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x79a294a)] [])
theorem t54928_ok : checkTreeNode 12 85 10 [1,7,9,3,0,0,0,5,0,2,4] [] [] t54928 = true := by
  decide +kernel
def t54927 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t54927_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,0,5,0,2,4] [9] [] t54927 = true := by
  decide +kernel
def t29322 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t29322_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,7,5,8,2,4] [] [] t29322 = true := by
  decide +kernel
def t29321 : CertTree := (.branch false t54951 [(1,t54952),(2,t54953),(4,t54954),(8,t54955)])
theorem t29321_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,7,5,0,2,4] [] [] t29321 = true := by
  dsimp only [t29321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54951_ok,t54952_ok,t54953_ok,t54954_ok,t54955_ok]
  decide +kernel
def t29320 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29320_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,7,5,0,2,4] [] [] t29320 = true := by
  decide +kernel
def t29319 : CertTree := (.dual 10001 [(96,p 0xb96940b49caa241481ca3162882),(481,p 0xb96940b49c8a2394818a3162882),(577,p 0xb96940a49c89e314814a3122082),(961,p 0x18c60a1082)] [])
theorem t29319_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,7,5,0,2,4] [] [] t29319 = true := by
  decide +kernel
def t29318 : CertTree := (.advance 0 2 t54950)
theorem t29318_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,7,5,0,2,4] [] [] t29318 = true := by
  dsimp only [t29318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54950_ok]
  decide +kernel
def t29317 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t29317_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,7,5,0,2,4] [8] [] t29317 = true := by
  decide +kernel
def t29316 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29316_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,0,5,8,2,4] [] [] t29316 = true := by
  decide +kernel
def t29315 : CertTree := (.branch false t54945 [(1,t54946),(2,t54947),(4,t54948),(8,t54949)])
theorem t29315_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,8,5,0,2,4] [] [] t29315 = true := by
  dsimp only [t29315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54945_ok,t54946_ok,t54947_ok,t54948_ok,t54949_ok]
  decide +kernel
def t29314 : CertTree := (.branch false t54940 [(1,t54941),(2,t54942),(6,t54943),(8,t54944)])
theorem t29314_ok : checkTreeNode 12 85 9 [1,0,0,3,8,7,0,5,0,2,4] [] [] t29314 = true := by
  dsimp only [t29314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54940_ok,t54941_ok,t54942_ok,t54943_ok,t54944_ok]
  decide +kernel
def t29313 : CertTree := (.dual 10000 [(263,p 0xb96941728e62241481ca3162882),(526,p 0xb96941120e61a314814a3122082),(790,p 0xb94941120e61a314814a3122082)] [])
theorem t29313_ok : checkTreeNode 12 85 9 [1,0,8,3,0,7,0,5,0,2,4] [] [] t29313 = true := by
  decide +kernel
def t29312 : CertTree := (.advance 0 2 t54939)
theorem t29312_ok : checkTreeNode 12 85 9 [1,8,0,3,0,7,0,5,0,2,4] [] [] t29312 = true := by
  dsimp only [t29312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54939_ok]
  decide +kernel
def t29311 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29311_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,0,5,0,2,4] [8] [] t29311 = true := by
  decide +kernel
def t29310 : CertTree := (.conflictDup 3 5 8 10)
theorem t29310_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,0,5,8,2,4] [] [] t29310 = true := by
  decide +kernel
def t29309 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29309_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,8,5,0,2,4] [] [] t29309 = true := by
  decide +kernel
def t29308 : CertTree := (.branch false t54934 [(1,t54935),(2,t54936),(6,t54937),(8,t54938)])
theorem t29308_ok : checkTreeNode 12 85 9 [1,0,0,3,7,8,0,5,0,2,4] [] [] t29308 = true := by
  dsimp only [t29308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54934_ok,t54935_ok,t54936_ok,t54937_ok,t54938_ok]
  decide +kernel
def t29307 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29307_ok : checkTreeNode 12 85 9 [1,0,8,3,7,0,0,5,0,2,4] [] [] t29307 = true := by
  decide +kernel
def t29306 : CertTree := (.advance 0 2 t54933)
theorem t29306_ok : checkTreeNode 12 85 9 [1,8,0,3,7,0,0,5,0,2,4] [] [] t29306 = true := by
  dsimp only [t29306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54933_ok]
  decide +kernel
def t29305 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t29305_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,0,5,0,2,4] [8] [] t29305 = true := by
  decide +kernel
def t29304 : CertTree := (.branch false t54927 [(2,t54928),(4,t54929),(5,t54930),(6,t54931),(8,t54932)])
theorem t29304_ok : checkTreeNode 12 85 9 [1,7,0,3,0,0,0,5,0,2,4] [] [] t29304 = true := by
  dsimp only [t29304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54927_ok,t54928_ok,t54929_ok,t54930_ok,t54931_ok,t54932_ok]
  decide +kernel
def t14892 : CertTree := (.dual 10001 [(234,p 0x5d73c72906922082),(351,p 0x54f3c62905922082),(351,p 0x4cf3c629058e1882),(204,p 0x4cf3c629048e1882),(410,p 0x3cf34529048e1882),(146,p 0x3cf34529048a1082),(29,p 0x3cf34529038a1082),(1140,p 0xf34529438a1082)] [])
theorem t14892_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,0,5,7,2,4] [] [] t14892 = true := by
  decide +kernel
def t14891 : CertTree := (.branch false t29317 [(1,t29318),(2,t29319),(4,t29320),(5,t29321),(8,t29322)])
theorem t14891_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,7,5,0,2,4] [] [] t14891 = true := by
  dsimp only [t14891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29317_ok,t29318_ok,t29319_ok,t29320_ok,t29321_ok,t29322_ok]
  decide +kernel
def t14890 : CertTree := (.branch false t29311 [(1,t29312),(2,t29313),(4,t29314),(6,t29315),(8,t29316)])
theorem t14890_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,0,5,0,2,4] [] [] t14890 = true := by
  dsimp only [t14890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29311_ok,t29312_ok,t29313_ok,t29314_ok,t29315_ok,t29316_ok]
  decide +kernel
def t14889 : CertTree := (.branch false t29305 [(1,t29306),(2,t29307),(5,t29308),(6,t29309),(8,t29310)])
theorem t14889_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,0,5,0,2,4] [] [] t14889 = true := by
  dsimp only [t14889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29305_ok,t29306_ok,t29307_ok,t29308_ok,t29309_ok,t29310_ok]
  decide +kernel
def t14888 : CertTree := (.dual 10005 [(313,p 0x172d282e9a2394818a3162882),(312,p 0x172d282689e314814a3122082),(938,p 0x1729282289a314814a3122082)] [])
theorem t14888_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,0,5,0,2,4] [] [] t14888 = true := by
  decide +kernel
def t14887 : CertTree := (.advance 0 2 t29304)
theorem t14887_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,0,5,0,2,4] [] [] t14887 = true := by
  dsimp only [t14887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29304_ok]
  decide +kernel
def t14886 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t14886_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,0,5,0,2,4] [7] [] t14886 = true := by
  decide +kernel
def t6969 : CertTree := (.branch false t14886 [(1,t14887),(2,t14888),(4,t14889),(5,t14890),(6,t14891),(8,t14892)])
theorem t6969_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,5,0,2,4] [] [] t6969 = true := by
  dsimp only [t6969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14886_ok,t14887_ok,t14888_ok,t14889_ok,t14890_ok,t14891_ok,t14892_ok]
  decide +kernel
def t2687 : CertTree := (.conflictDup 0 2 9 11)
theorem t2687_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,0,0,0,2,4] [] [] t2687 = true := by
  decide +kernel
def t2686 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t2686_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,0,0,2,4] [5] [] t2686 = true := by
  decide +kernel
def t2652 : CertTree := (.dual 2 [(1,p 0x133cf2c529048a1082)] [])
theorem t2652_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,0,5,2,4] [] [] t2652 = true := by
  decide +kernel
def t2651 : CertTree := (.advance 9 11 t6969)
theorem t2651_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,5,0,2,4] [] [] t2651 = true := by
  dsimp only [t2651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6969_ok]
  decide +kernel
end Pure12L85
