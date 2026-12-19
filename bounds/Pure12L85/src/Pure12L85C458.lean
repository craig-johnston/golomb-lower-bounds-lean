import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t158656 : CertTree := (.conflictDup 5 8 8 11)
theorem t158656_ok : checkTreeNode 12 85 13 [1,2,0,5,10,9,8,6,12,7,4] [] [] t158656 = true := by
  decide +kernel
def t158655 : CertTree := (.conflictDup 1 3 6 8)
theorem t158655_ok : checkTreeNode 12 85 13 [1,2,12,5,10,9,8,6,0,7,4] [] [] t158655 = true := by
  decide +kernel
def t158654 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158654_ok : checkTreeNode 12 85 13 [1,2,0,5,10,9,8,6,0,7,4] [12] [] t158654 = true := by
  decide +kernel
def t158653 : CertTree := (.conflictDup 5 7 7 9)
theorem t158653_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,10,6,12,7,4] [] [] t158653 = true := by
  decide +kernel
def t158652 : CertTree := (.conflictDup 2 4 4 6)
theorem t158652_ok : checkTreeNode 12 85 13 [1,2,12,5,9,8,10,6,0,7,4] [] [] t158652 = true := by
  decide +kernel
def t158651 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158651_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,10,6,0,7,4] [12] [] t158651 = true := by
  decide +kernel
def t158650 : CertTree := (.conflictDup 5 7 7 10)
theorem t158650_ok : checkTreeNode 12 85 13 [1,2,0,5,8,10,12,6,9,7,4] [] [] t158650 = true := by
  decide +kernel
def t158649 : CertTree := (.conflictDup 0 4 8 11)
theorem t158649_ok : checkTreeNode 12 85 13 [1,2,12,5,8,10,0,6,9,7,4] [] [] t158649 = true := by
  decide +kernel
def t158648 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158648_ok : checkTreeNode 12 85 13 [1,2,0,5,8,10,0,6,9,7,4] [12] [] t158648 = true := by
  decide +kernel
def t158647 : CertTree := (.conflictDup 5 7 8 11)
theorem t158647_ok : checkTreeNode 12 85 13 [1,2,0,5,8,12,9,6,10,7,4] [] [] t158647 = true := by
  decide +kernel
def t158646 : CertTree := (.conflictDup 2 4 8 10)
theorem t158646_ok : checkTreeNode 12 85 13 [1,2,12,5,8,0,9,6,10,7,4] [] [] t158646 = true := by
  decide +kernel
def t158645 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158645_ok : checkTreeNode 12 85 13 [1,2,0,5,8,0,9,6,10,7,4] [12] [] t158645 = true := by
  decide +kernel
def t158644 : CertTree := (.conflictDup 3 6 8 11)
theorem t158644_ok : checkTreeNode 12 85 13 [1,2,0,5,8,10,9,6,12,7,4] [] [] t158644 = true := by
  decide +kernel
def t158643 : CertTree := (.conflictDup 0 3 6 8)
theorem t158643_ok : checkTreeNode 12 85 13 [1,2,12,5,8,10,9,6,0,7,4] [] [] t158643 = true := by
  decide +kernel
def t158642 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158642_ok : checkTreeNode 12 85 13 [1,2,0,5,8,10,9,6,0,7,4] [12] [] t158642 = true := by
  decide +kernel
def t158641 : CertTree := (.conflictDup 5 7 8 10)
theorem t158641_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,10,6,12,7,4] [] [] t158641 = true := by
  decide +kernel
def t158640 : CertTree := (.conflictDup 2 5 5 8)
theorem t158640_ok : checkTreeNode 12 85 13 [1,2,12,5,8,9,10,6,0,7,4] [] [] t158640 = true := by
  decide +kernel
def t158639 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158639_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,10,6,0,7,4] [12] [] t158639 = true := by
  decide +kernel
def t119369 : CertTree := (.branch false t158654 [(2,t158655),(8,t158656)])
theorem t119369_ok : checkTreeNode 12 85 12 [1,2,0,5,10,9,8,6,0,7,4] [] [] t119369 = true := by
  dsimp only [t119369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158654_ok,t158655_ok,t158656_ok]
  decide +kernel
def t119368 : CertTree := (.branch false t158651 [(2,t158652),(8,t158653)])
theorem t119368_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,10,6,0,7,4] [] [] t119368 = true := by
  dsimp only [t119368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158651_ok,t158652_ok,t158653_ok]
  decide +kernel
def t119367 : CertTree := (.branch false t158648 [(2,t158649),(6,t158650)])
theorem t119367_ok : checkTreeNode 12 85 12 [1,2,0,5,8,10,0,6,9,7,4] [] [] t119367 = true := by
  dsimp only [t119367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158648_ok,t158649_ok,t158650_ok]
  decide +kernel
def t119366 : CertTree := (.branch false t158645 [(2,t158646),(5,t158647)])
theorem t119366_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,9,6,10,7,4] [] [] t119366 = true := by
  dsimp only [t119366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158645_ok,t158646_ok,t158647_ok]
  decide +kernel
def t119365 : CertTree := (.branch false t158642 [(2,t158643),(8,t158644)])
theorem t119365_ok : checkTreeNode 12 85 12 [1,2,0,5,8,10,9,6,0,7,4] [] [] t119365 = true := by
  dsimp only [t119365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158642_ok,t158643_ok,t158644_ok]
  decide +kernel
def t119364 : CertTree := (.branch false t158639 [(2,t158640),(8,t158641)])
theorem t119364_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,10,6,0,7,4] [] [] t119364 = true := by
  dsimp only [t119364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158639_ok,t158640_ok,t158641_ok]
  decide +kernel
def t119363 : CertTree := (.conflictDup 5 7 8 10)
theorem t119363_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,11,6,10,9,4] [] [] t119363 = true := by
  decide +kernel
def t119362 : CertTree := (.conflictDup 1 3 9 11)
theorem t119362_ok : checkTreeNode 12 85 12 [1,2,11,5,7,8,0,6,10,9,4] [] [] t119362 = true := by
  decide +kernel
def t119361 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119361_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,0,6,10,9,4] [11] [] t119361 = true := by
  decide +kernel
def t81592 : CertTree := (.conflictDup 5 7 8 11)
theorem t81592_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,10,6,8,7,4] [] [] t81592 = true := by
  decide +kernel
def t81591 : CertTree := (.conflictDup 4 6 8 11)
theorem t81591_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,0,6,8,7,4] [] [] t81591 = true := by
  decide +kernel
def t81590 : CertTree := (.conflictDup 2 4 8 10)
theorem t81590_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,0,6,8,7,4] [] [] t81590 = true := by
  decide +kernel
def t81589 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81589_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,0,6,8,7,4] [10] [] t81589 = true := by
  decide +kernel
def t81588 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t81588_ok : checkTreeNode 12 85 11 [1,2,0,5,0,10,8,6,9,7,4] [] [] t81588 = true := by
  decide +kernel
def t81587 : CertTree := (.conflictDup 3 5 7 9)
theorem t81587_ok : checkTreeNode 12 85 11 [1,2,0,5,10,0,8,6,9,7,4] [] [] t81587 = true := by
  decide +kernel
def t81586 : CertTree := (.conflictDup 2 4 7 9)
theorem t81586_ok : checkTreeNode 12 85 11 [1,2,10,5,0,0,8,6,9,7,4] [] [] t81586 = true := by
  decide +kernel
def t81585 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81585_ok : checkTreeNode 12 85 11 [1,2,0,5,0,0,8,6,9,7,4] [10] [] t81585 = true := by
  decide +kernel
def t81584 : CertTree := (.conflictDup 5 7 8 10)
theorem t81584_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,8,6,10,7,4] [] [] t81584 = true := by
  decide +kernel
def t81583 : CertTree := (.advance 9 11 t119369)
theorem t81583_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,8,6,0,7,4] [] [] t81583 = true := by
  dsimp only [t81583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119369_ok]
  decide +kernel
def t81582 : CertTree := (.conflictDup 1 4 5 7)
theorem t81582_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,8,6,0,7,4] [] [] t81582 = true := by
  decide +kernel
def t81581 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81581_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,8,6,0,7,4] [10] [] t81581 = true := by
  decide +kernel
def t81580 : CertTree := (.conflictDup 6 8 8 10)
theorem t81580_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,10,6,9,7,4] [] [] t81580 = true := by
  decide +kernel
def t81579 : CertTree := (.conflictDup 3 5 7 9)
theorem t81579_ok : checkTreeNode 12 85 11 [1,2,0,5,10,8,0,6,9,7,4] [] [] t81579 = true := by
  decide +kernel
def t81578 : CertTree := (.conflictDup 2 4 7 9)
theorem t81578_ok : checkTreeNode 12 85 11 [1,2,10,5,0,8,0,6,9,7,4] [] [] t81578 = true := by
  decide +kernel
def t81577 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81577_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,0,6,9,7,4] [10] [] t81577 = true := by
  decide +kernel
def t81576 : CertTree := (.conflictDup 5 7 8 10)
theorem t81576_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,9,6,10,7,4] [] [] t81576 = true := by
  decide +kernel
def t81575 : CertTree := (.conflictDup 3 5 6 8)
theorem t81575_ok : checkTreeNode 12 85 11 [1,2,0,5,10,8,9,6,0,7,4] [] [] t81575 = true := by
  decide +kernel
def t81574 : CertTree := (.conflictDup 2 4 6 8)
theorem t81574_ok : checkTreeNode 12 85 11 [1,2,10,5,0,8,9,6,0,7,4] [] [] t81574 = true := by
  decide +kernel
def t81573 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81573_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,9,6,0,7,4] [10] [] t81573 = true := by
  decide +kernel
def t81572 : CertTree := (.conflictDup 4 6 8 10)
theorem t81572_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,0,6,10,7,4] [] [] t81572 = true := by
  decide +kernel
def t81571 : CertTree := (.advance 9 11 t119368)
theorem t81571_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,10,6,0,7,4] [] [] t81571 = true := by
  dsimp only [t81571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119368_ok]
  decide +kernel
def t81570 : CertTree := (.conflictDup 1 4 4 6)
theorem t81570_ok : checkTreeNode 12 85 11 [1,2,10,5,9,8,0,6,0,7,4] [] [] t81570 = true := by
  decide +kernel
def t81569 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81569_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,0,6,0,7,4] [10] [] t81569 = true := by
  decide +kernel
def t81568 : CertTree := (.conflictDup 6 8 8 10)
theorem t81568_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,10,6,9,7,4] [] [] t81568 = true := by
  decide +kernel
def t81567 : CertTree := (.advance 9 11 t119367)
theorem t81567_ok : checkTreeNode 12 85 11 [1,2,0,5,8,10,0,6,9,7,4] [] [] t81567 = true := by
  dsimp only [t81567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119367_ok]
  decide +kernel
def t81566 : CertTree := (.conflictDup 0 5 7 11)
theorem t81566_ok : checkTreeNode 12 85 11 [1,2,10,5,8,0,0,6,9,7,4] [] [] t81566 = true := by
  decide +kernel
def t81565 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81565_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,0,6,9,7,4] [10] [] t81565 = true := by
  decide +kernel
def t81564 : CertTree := (.advance 9 11 t119366)
theorem t81564_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,9,6,10,7,4] [] [] t81564 = true := by
  dsimp only [t81564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119366_ok]
  decide +kernel
def t81563 : CertTree := (.advance 9 11 t119365)
theorem t81563_ok : checkTreeNode 12 85 11 [1,2,0,5,8,10,9,6,0,7,4] [] [] t81563 = true := by
  dsimp only [t81563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119365_ok]
  decide +kernel
def t81562 : CertTree := (.conflictDup 2 4 6 8)
theorem t81562_ok : checkTreeNode 12 85 11 [1,2,10,5,8,0,9,6,0,7,4] [] [] t81562 = true := by
  decide +kernel
def t81561 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t81561_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,9,6,0,7,4] [10] [] t81561 = true := by
  decide +kernel
def t81560 : CertTree := (.conflictDup 4 6 8 10)
theorem t81560_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,0,6,10,7,4] [] [] t81560 = true := by
  decide +kernel
def t81559 : CertTree := (.advance 9 11 t119364)
theorem t81559_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,10,6,0,7,4] [] [] t81559 = true := by
  dsimp only [t81559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119364_ok]
  decide +kernel
def t81558 : CertTree := (.conflictDup 1 4 4 6)
theorem t81558_ok : checkTreeNode 12 85 11 [1,2,10,5,8,9,0,6,0,7,4] [] [] t81558 = true := by
  decide +kernel
def t81557 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81557_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,0,6,0,7,4] [10] [] t81557 = true := by
  decide +kernel
def t81556 : CertTree := (.conflictDup 5 7 8 11)
theorem t81556_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,10,6,7,8,4] [] [] t81556 = true := by
  decide +kernel
def t81555 : CertTree := (.conflictDup 4 6 8 11)
theorem t81555_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,0,6,7,8,4] [] [] t81555 = true := by
  decide +kernel
def t81554 : CertTree := (.conflictDup 1 3 9 11)
theorem t81554_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,0,6,7,8,4] [] [] t81554 = true := by
  decide +kernel
def t81553 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81553_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,0,6,7,8,4] [10] [] t81553 = true := by
  decide +kernel
def t81552 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81552_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,10,6,7,8,4] [] [] t81552 = true := by
  decide +kernel
def t81551 : CertTree := (.conflictDup 4 6 8 11)
theorem t81551_ok : checkTreeNode 12 85 11 [1,2,0,5,9,10,0,6,7,8,4] [] [] t81551 = true := by
  decide +kernel
def t81550 : CertTree := (.conflictDup 1 3 9 11)
theorem t81550_ok : checkTreeNode 12 85 11 [1,2,10,5,9,0,0,6,7,8,4] [] [] t81550 = true := by
  decide +kernel
def t81549 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81549_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,0,6,7,8,4] [10] [] t81549 = true := by
  decide +kernel
def t81548 : CertTree := (.conflictDup 3 5 9 11)
theorem t81548_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,0,6,7,10,4] [] [] t81548 = true := by
  decide +kernel
def t81547 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t81547_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,10,6,7,0,4] [] [] t81547 = true := by
  decide +kernel
def t81546 : CertTree := (.conflictDup 0 3 7 9)
theorem t81546_ok : checkTreeNode 12 85 11 [1,2,10,5,9,8,0,6,7,0,4] [] [] t81546 = true := by
  decide +kernel
def t81545 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81545_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,0,6,7,0,4] [10] [] t81545 = true := by
  decide +kernel
def t81544 : CertTree := (.conflictDup 5 8 8 11)
theorem t81544_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,7,6,10,8,4] [] [] t81544 = true := by
  decide +kernel
def t81543 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t81543_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,7,6,0,8,4] [] [] t81543 = true := by
  decide +kernel
def t81542 : CertTree := (.conflictDup 1 3 9 11)
theorem t81542_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,7,6,0,8,4] [] [] t81542 = true := by
  decide +kernel
def t81541 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81541_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,7,6,0,8,4] [10] [] t81541 = true := by
  decide +kernel
def t81540 : CertTree := (.conflictDup 5 7 8 10)
theorem t81540_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,10,6,9,8,4] [] [] t81540 = true := by
  decide +kernel
def t81539 : CertTree := (.conflictDup 4 6 8 10)
theorem t81539_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,0,6,9,8,4] [] [] t81539 = true := by
  decide +kernel
def t81538 : CertTree := (.conflictDup 1 3 9 11)
theorem t81538_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,0,6,9,8,4] [] [] t81538 = true := by
  decide +kernel
def t81537 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81537_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,0,6,9,8,4] [10] [] t81537 = true := by
  decide +kernel
def t81536 : CertTree := (.conflictDup 5 8 8 11)
theorem t81536_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,9,6,10,8,4] [] [] t81536 = true := by
  decide +kernel
def t81535 : CertTree := (.conflictDup 3 5 6 8)
theorem t81535_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,9,6,0,8,4] [] [] t81535 = true := by
  decide +kernel
def t81534 : CertTree := (.conflictDup 1 3 9 11)
theorem t81534_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,9,6,0,8,4] [] [] t81534 = true := by
  decide +kernel
def t81533 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81533_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,9,6,0,8,4] [10] [] t81533 = true := by
  decide +kernel
def t81532 : CertTree := (.conflictDup 4 6 7 9)
theorem t81532_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,0,6,10,8,4] [] [] t81532 = true := by
  decide +kernel
def t81531 : CertTree := (.conflictDup 4 6 6 8)
theorem t81531_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,10,6,0,8,4] [] [] t81531 = true := by
  decide +kernel
def t81530 : CertTree := (.conflictDup 1 3 9 11)
theorem t81530_ok : checkTreeNode 12 85 11 [1,2,10,5,9,7,0,6,0,8,4] [] [] t81530 = true := by
  decide +kernel
def t81529 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81529_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,0,6,0,8,4] [10] [] t81529 = true := by
  decide +kernel
def t81528 : CertTree := (.conflictDup 5 7 8 10)
theorem t81528_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,10,6,8,9,4] [] [] t81528 = true := by
  decide +kernel
def t81527 : CertTree := (.conflictDup 4 6 8 10)
theorem t81527_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,0,6,8,9,4] [] [] t81527 = true := by
  decide +kernel
def t81526 : CertTree := (.conflictDup 0 3 9 11)
theorem t81526_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,0,6,8,9,4] [] [] t81526 = true := by
  decide +kernel
def t81525 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81525_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,0,6,8,9,4] [10] [] t81525 = true := by
  decide +kernel
def t81524 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t81524_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,8,6,10,9,4] [] [] t81524 = true := by
  decide +kernel
def t81523 : CertTree := (.conflictDup 3 5 5 7)
theorem t81523_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,8,6,0,9,4] [] [] t81523 = true := by
  decide +kernel
def t81522 : CertTree := (.conflictDup 0 3 9 11)
theorem t81522_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,8,6,0,9,4] [] [] t81522 = true := by
  decide +kernel
def t81521 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81521_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,8,6,0,9,4] [10] [] t81521 = true := by
  decide +kernel
def t81520 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81520_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,10,6,8,9,4] [] [] t81520 = true := by
  decide +kernel
def t81519 : CertTree := (.conflictDup 4 6 8 10)
theorem t81519_ok : checkTreeNode 12 85 11 [1,2,0,5,7,10,0,6,8,9,4] [] [] t81519 = true := by
  decide +kernel
def t81518 : CertTree := (.conflictDup 0 3 9 11)
theorem t81518_ok : checkTreeNode 12 85 11 [1,2,10,5,7,0,0,6,8,9,4] [] [] t81518 = true := by
  decide +kernel
def t81517 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81517_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,0,6,8,9,4] [10] [] t81517 = true := by
  decide +kernel
def t81516 : CertTree := (.conflictDup 7 9 9 11)
theorem t81516_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,0,6,8,10,4] [] [] t81516 = true := by
  decide +kernel
def t81515 : CertTree := (.conflictDup 4 6 6 8)
theorem t81515_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,10,6,8,0,4] [] [] t81515 = true := by
  decide +kernel
def t81514 : CertTree := (.conflictDup 1 3 3 5)
theorem t81514_ok : checkTreeNode 12 85 11 [1,2,10,5,7,9,0,6,8,0,4] [] [] t81514 = true := by
  decide +kernel
def t81513 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81513_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,0,6,8,0,4] [10] [] t81513 = true := by
  decide +kernel
def t81512 : CertTree := (.branch false t119361 [(2,t119362),(6,t119363)])
theorem t81512_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,0,6,10,9,4] [] [] t81512 = true := by
  dsimp only [t81512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119361_ok,t119362_ok,t119363_ok]
  decide +kernel
def t81511 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t81511_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,10,6,0,9,4] [] [] t81511 = true := by
  decide +kernel
def t81510 : CertTree := (.conflictDup 0 3 9 11)
theorem t81510_ok : checkTreeNode 12 85 11 [1,2,10,5,7,8,0,6,0,9,4] [] [] t81510 = true := by
  decide +kernel
def t81509 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81509_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,0,6,0,9,4] [10] [] t81509 = true := by
  decide +kernel
def t45728 : CertTree := (.conflictDup 6 8 8 10)
theorem t45728_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,9,6,8,7,4] [] [] t45728 = true := by
  decide +kernel
def t45727 : CertTree := (.branch false t81589 [(2,t81590),(4,t81591),(6,t81592)])
theorem t45727_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,0,6,8,7,4] [] [] t45727 = true := by
  dsimp only [t45727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81589_ok,t81590_ok,t81591_ok,t81592_ok]
  decide +kernel
def t45726 : CertTree := (.conflictDup 3 5 7 9)
theorem t45726_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,0,6,8,7,4] [] [] t45726 = true := by
  decide +kernel
def t45725 : CertTree := (.conflictDup 1 3 9 11)
theorem t45725_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,0,6,8,7,4] [] [] t45725 = true := by
  decide +kernel
def t45724 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t45724_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,0,6,8,7,4] [9] [] t45724 = true := by
  decide +kernel
def t45723 : CertTree := (.branch false t81585 [(2,t81586),(4,t81587),(5,t81588)])
theorem t45723_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,6,9,7,4] [] [] t45723 = true := by
  dsimp only [t45723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81585_ok,t81586_ok,t81587_ok,t81588_ok]
  decide +kernel
def t45722 : CertTree := (.branch false t81581 [(2,t81582),(4,t81583),(8,t81584)])
theorem t45722_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,8,6,0,7,4] [] [] t45722 = true := by
  dsimp only [t45722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81581_ok,t81582_ok,t81583_ok,t81584_ok]
  decide +kernel
def t45721 : CertTree := (.conflictDup 3 5 6 8)
theorem t45721_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,8,6,0,7,4] [] [] t45721 = true := by
  decide +kernel
def t45720 : CertTree := (.conflictDup 1 3 9 11)
theorem t45720_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,8,6,0,7,4] [] [] t45720 = true := by
  decide +kernel
def t45719 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45719_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,6,0,7,4] [9] [] t45719 = true := by
  decide +kernel
def t45718 : CertTree := (.branch false t81577 [(2,t81578),(4,t81579),(6,t81580)])
theorem t45718_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,6,9,7,4] [] [] t45718 = true := by
  dsimp only [t45718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81577_ok,t81578_ok,t81579_ok,t81580_ok]
  decide +kernel
def t45717 : CertTree := (.branch false t81573 [(2,t81574),(4,t81575),(8,t81576)])
theorem t45717_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,6,0,7,4] [] [] t45717 = true := by
  dsimp only [t45717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81573_ok,t81574_ok,t81575_ok,t81576_ok]
  decide +kernel
def t45716 : CertTree := (.branch false t81569 [(2,t81570),(6,t81571),(8,t81572)])
theorem t45716_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,6,0,7,4] [] [] t45716 = true := by
  dsimp only [t45716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81569_ok,t81570_ok,t81571_ok,t81572_ok]
  decide +kernel
def t45715 : CertTree := (.conflictDup 1 3 9 11)
theorem t45715_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,6,0,7,4] [] [] t45715 = true := by
  decide +kernel
def t45714 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45714_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,6,0,7,4] [9] [] t45714 = true := by
  decide +kernel
def t45713 : CertTree := (.branch false t81565 [(2,t81566),(5,t81567),(6,t81568)])
theorem t45713_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,0,6,9,7,4] [] [] t45713 = true := by
  dsimp only [t45713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81565_ok,t81566_ok,t81567_ok,t81568_ok]
  decide +kernel
def t45712 : CertTree := (.branch false t81561 [(2,t81562),(5,t81563),(8,t81564)])
theorem t45712_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,9,6,0,7,4] [] [] t45712 = true := by
  dsimp only [t45712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81561_ok,t81562_ok,t81563_ok,t81564_ok]
  decide +kernel
def t45711 : CertTree := (.branch false t81557 [(2,t81558),(6,t81559),(8,t81560)])
theorem t45711_ok : checkTreeNode 12 85 10 [1,2,0,5,8,9,0,6,0,7,4] [] [] t45711 = true := by
  dsimp only [t45711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81557_ok,t81558_ok,t81559_ok,t81560_ok]
  decide +kernel
def t45710 : CertTree := (.conflictDup 1 3 9 11)
theorem t45710_ok : checkTreeNode 12 85 10 [1,2,9,5,8,0,0,6,0,7,4] [] [] t45710 = true := by
  decide +kernel
def t45709 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45709_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,0,6,0,7,4] [9] [] t45709 = true := by
  decide +kernel
def t45708 : CertTree := (.conflictDup 6 8 8 10)
theorem t45708_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,9,6,7,8,4] [] [] t45708 = true := by
  decide +kernel
def t45707 : CertTree := (.branch false t81553 [(2,t81554),(4,t81555),(6,t81556)])
theorem t45707_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,0,6,7,8,4] [] [] t45707 = true := by
  dsimp only [t45707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81553_ok,t81554_ok,t81555_ok,t81556_ok]
  decide +kernel
def t45706 : CertTree := (.branch false t81549 [(2,t81550),(5,t81551),(6,t81552)])
theorem t45706_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,0,6,7,8,4] [] [] t45706 = true := by
  dsimp only [t45706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81549_ok,t81550_ok,t81551_ok,t81552_ok]
  decide +kernel
def t45705 : CertTree := (.conflictDup 0 3 9 11)
theorem t45705_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,0,6,7,8,4] [] [] t45705 = true := by
  decide +kernel
def t45704 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t45704_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,0,6,7,8,4] [9] [] t45704 = true := by
  decide +kernel
def t45703 : CertTree := (.conflictDup 7 9 9 11)
theorem t45703_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,6,7,9,4] [] [] t45703 = true := by
  decide +kernel
def t45702 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45702_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,6,7,0,4] [] [] t45702 = true := by
  decide +kernel
def t45701 : CertTree := (.branch false t81545 [(2,t81546),(6,t81547),(9,t81548)])
theorem t45701_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,6,7,0,4] [] [] t45701 = true := by
  dsimp only [t45701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81545_ok,t81546_ok,t81547_ok,t81548_ok]
  decide +kernel
def t45700 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t45700_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,6,7,0,4] [] [] t45700 = true := by
  decide +kernel
def t45699 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t45699_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,6,7,0,4] [9] [] t45699 = true := by
  decide +kernel
def t45698 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t45698_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,6,9,8,4] [] [] t45698 = true := by
  decide +kernel
def t45697 : CertTree := (.branch false t81541 [(2,t81542),(4,t81543),(8,t81544)])
theorem t45697_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,7,6,0,8,4] [] [] t45697 = true := by
  dsimp only [t45697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81541_ok,t81542_ok,t81543_ok,t81544_ok]
  decide +kernel
def t45696 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45696_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,7,6,0,8,4] [] [] t45696 = true := by
  decide +kernel
def t45695 : CertTree := (.conflictDup 0 3 9 11)
theorem t45695_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,7,6,0,8,4] [] [] t45695 = true := by
  decide +kernel
def t45694 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45694_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,6,0,8,4] [9] [] t45694 = true := by
  decide +kernel
def t45693 : CertTree := (.conflictDup 6 8 9 11)
theorem t45693_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,6,0,9,4] [] [] t45693 = true := by
  decide +kernel
def t45692 : CertTree := (.conflictDup 5 7 7 9)
theorem t45692_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,6,9,0,4] [] [] t45692 = true := by
  decide +kernel
def t45691 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t45691_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,7,6,0,0,4] [] [] t45691 = true := by
  decide +kernel
def t45690 : CertTree := (.dual 10002 [(93,p 0x175cb4a04a4e2526223148),(1388,p 0x5d725281e3148),(834,p 0x175c94a0394a),(278,p 0x2e4a52)] [])
theorem t45690_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,7,6,0,0,4] [] [] t45690 = true := by
  decide +kernel
def t45689 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t45689_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,6,0,0,4] [9] [] t45689 = true := by
  decide +kernel
def t45688 : CertTree := (.branch false t81537 [(2,t81538),(4,t81539),(6,t81540)])
theorem t45688_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,6,9,8,4] [] [] t45688 = true := by
  dsimp only [t45688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81537_ok,t81538_ok,t81539_ok,t81540_ok]
  decide +kernel
def t45687 : CertTree := (.branch false t81533 [(2,t81534),(4,t81535),(8,t81536)])
theorem t45687_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,9,6,0,8,4] [] [] t45687 = true := by
  dsimp only [t45687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81533_ok,t81534_ok,t81535_ok,t81536_ok]
  decide +kernel
def t45686 : CertTree := (.branch false t81529 [(2,t81530),(6,t81531),(8,t81532)])
theorem t45686_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,0,6,0,8,4] [] [] t45686 = true := by
  dsimp only [t45686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81529_ok,t81530_ok,t81531_ok,t81532_ok]
  decide +kernel
def t45685 : CertTree := (.conflictDup 0 3 9 11)
theorem t45685_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,0,6,0,8,4] [] [] t45685 = true := by
  decide +kernel
def t45684 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45684_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,6,0,8,4] [9] [] t45684 = true := by
  decide +kernel
def t45683 : CertTree := (.branch false t81525 [(2,t81526),(4,t81527),(6,t81528)])
theorem t45683_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,6,8,9,4] [] [] t45683 = true := by
  dsimp only [t45683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81525_ok,t81526_ok,t81527_ok,t81528_ok]
  decide +kernel
def t45682 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45682_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,9,6,8,0,4] [] [] t45682 = true := by
  decide +kernel
def t45681 : CertTree := (.conflictDup 3 5 7 9)
theorem t45681_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,0,6,8,0,4] [] [] t45681 = true := by
  decide +kernel
def t45680 : CertTree := (.conflictDup 2 4 7 9)
theorem t45680_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,0,6,8,0,4] [] [] t45680 = true := by
  decide +kernel
def t45679 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t45679_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,6,8,0,4] [9] [] t45679 = true := by
  decide +kernel
def t45678 : CertTree := (.branch false t81521 [(2,t81522),(4,t81523),(8,t81524)])
theorem t45678_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,6,0,9,4] [] [] t45678 = true := by
  dsimp only [t45678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81521_ok,t81522_ok,t81523_ok,t81524_ok]
  decide +kernel
def t45677 : CertTree := (.conflictDup 5 7 7 9)
theorem t45677_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,6,9,0,4] [] [] t45677 = true := by
  decide +kernel
def t45676 : CertTree := (.conflictDup 3 5 6 8)
theorem t45676_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,8,6,0,0,4] [] [] t45676 = true := by
  decide +kernel
def t45675 : CertTree := (.conflictDup 2 4 6 8)
theorem t45675_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,8,6,0,0,4] [] [] t45675 = true := by
  decide +kernel
def t45674 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t45674_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,6,0,0,4] [9] [] t45674 = true := by
  decide +kernel
def t45673 : CertTree := (.conflictDup 3 5 9 11)
theorem t45673_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,6,0,9,4] [] [] t45673 = true := by
  decide +kernel
def t45672 : CertTree := (.conflictDup 4 6 7 9)
theorem t45672_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,6,9,0,4] [] [] t45672 = true := by
  decide +kernel
def t45671 : CertTree := (.conflictDup 4 6 6 8)
theorem t45671_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,9,6,0,0,4] [] [] t45671 = true := by
  decide +kernel
def t45670 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t45670_ok : checkTreeNode 12 85 10 [1,2,9,5,8,7,0,6,0,0,4] [] [] t45670 = true := by
  decide +kernel
def t45669 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t45669_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,6,0,0,4] [9] [] t45669 = true := by
  decide +kernel
def t45668 : CertTree := (.branch false t81517 [(2,t81518),(5,t81519),(6,t81520)])
theorem t45668_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,6,8,9,4] [] [] t45668 = true := by
  dsimp only [t45668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81517_ok,t81518_ok,t81519_ok,t81520_ok]
  decide +kernel
def t45667 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t45667_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,9,6,8,0,4] [] [] t45667 = true := by
  decide +kernel
def t45666 : CertTree := (.branch false t81513 [(2,t81514),(6,t81515),(9,t81516)])
theorem t45666_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,0,6,8,0,4] [] [] t45666 = true := by
  dsimp only [t45666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81513_ok,t81514_ok,t81515_ok,t81516_ok]
  decide +kernel
def t45665 : CertTree := (.conflictDup 2 4 7 9)
theorem t45665_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,0,6,8,0,4] [] [] t45665 = true := by
  decide +kernel
def t45664 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t45664_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,6,8,0,4] [9] [] t45664 = true := by
  decide +kernel
def t45663 : CertTree := (.branch false t81509 [(2,t81510),(6,t81511),(8,t81512)])
theorem t45663_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,6,0,9,4] [] [] t45663 = true := by
  dsimp only [t45663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81509_ok,t81510_ok,t81511_ok,t81512_ok]
  decide +kernel
def t45662 : CertTree := (.conflictDup 4 6 7 9)
theorem t45662_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,6,9,0,4] [] [] t45662 = true := by
  decide +kernel
def t45661 : CertTree := (.conflictDup 4 6 6 8)
theorem t45661_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,9,6,0,0,4] [] [] t45661 = true := by
  decide +kernel
def t45660 : CertTree := (.conflictDup 0 3 3 5)
theorem t45660_ok : checkTreeNode 12 85 10 [1,2,9,5,7,8,0,6,0,0,4] [] [] t45660 = true := by
  decide +kernel
def t45659 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t45659_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,6,0,0,4] [9] [] t45659 = true := by
  decide +kernel
def t23282 : CertTree := (.branch false t45724 [(2,t45725),(4,t45726),(5,t45727),(6,t45728)])
theorem t23282_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,6,8,7,4] [] [] t23282 = true := by
  dsimp only [t23282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45724_ok,t45725_ok,t45726_ok,t45727_ok,t45728_ok]
  decide +kernel
def t23281 : CertTree := (.branch false t45719 [(2,t45720),(4,t45721),(5,t45722),(8,t45723)])
theorem t23281_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,6,0,7,4] [] [] t23281 = true := by
  dsimp only [t23281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45719_ok,t45720_ok,t45721_ok,t45722_ok,t45723_ok]
  decide +kernel
def t23280 : CertTree := (.branch false t45714 [(2,t45715),(4,t45716),(6,t45717),(8,t45718)])
theorem t23280_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,6,0,7,4] [] [] t23280 = true := by
  dsimp only [t23280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45714_ok,t45715_ok,t45716_ok,t45717_ok,t45718_ok]
  decide +kernel
def t23279 : CertTree := (.branch false t45709 [(2,t45710),(5,t45711),(6,t45712),(8,t45713)])
theorem t23279_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,6,0,7,4] [] [] t23279 = true := by
  dsimp only [t23279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45709_ok,t45710_ok,t45711_ok,t45712_ok,t45713_ok]
  decide +kernel
def t23278 : CertTree := (.conflictDup 0 3 9 11)
theorem t23278_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,6,0,7,4] [] [] t23278 = true := by
  decide +kernel
def t23277 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t23277_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,6,0,7,4] [8] [] t23277 = true := by
  decide +kernel
def t23276 : CertTree := (.branch false t45704 [(2,t45705),(4,t45706),(5,t45707),(6,t45708)])
theorem t23276_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,6,7,8,4] [] [] t23276 = true := by
  dsimp only [t23276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45704_ok,t45705_ok,t45706_ok,t45707_ok,t45708_ok]
  decide +kernel
def t23275 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23275_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,6,7,0,4] [] [] t23275 = true := by
  decide +kernel
def t23274 : CertTree := (.branch false t45699 [(2,t45700),(4,t45701),(6,t45702),(9,t45703)])
theorem t23274_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,6,7,0,4] [] [] t23274 = true := by
  dsimp only [t23274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45699_ok,t45700_ok,t45701_ok,t45702_ok,t45703_ok]
  decide +kernel
def t23273 : CertTree := (.conflictDup 3 5 7 9)
theorem t23273_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,6,7,0,4] [] [] t23273 = true := by
  decide +kernel
def t23272 : CertTree := (.conflictDup 2 4 7 9)
theorem t23272_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,6,7,0,4] [] [] t23272 = true := by
  decide +kernel
def t23271 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t23271_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,6,7,0,4] [8] [] t23271 = true := by
  decide +kernel
def t23270 : CertTree := (.branch false t45694 [(2,t45695),(4,t45696),(5,t45697),(8,t45698)])
theorem t23270_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,6,0,8,4] [] [] t23270 = true := by
  dsimp only [t23270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45694_ok,t45695_ok,t45696_ok,t45697_ok,t45698_ok]
  decide +kernel
def t23269 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23269_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,6,8,0,4] [] [] t23269 = true := by
  decide +kernel
def t23268 : CertTree := (.branch false t45689 [(2,t45690),(4,t45691),(8,t45692),(9,t45693)])
theorem t23268_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,7,6,0,0,4] [] [] t23268 = true := by
  dsimp only [t23268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45689_ok,t45690_ok,t45691_ok,t45692_ok,t45693_ok]
  decide +kernel
def t23267 : CertTree := (.conflictDup 3 5 6 8)
theorem t23267_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,7,6,0,0,4] [] [] t23267 = true := by
  decide +kernel
def t23266 : CertTree := (.conflictDup 2 4 6 8)
theorem t23266_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,7,6,0,0,4] [] [] t23266 = true := by
  decide +kernel
def t23265 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t23265_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,6,0,0,4] [8] [] t23265 = true := by
  decide +kernel
def t23264 : CertTree := (.branch false t45684 [(2,t45685),(4,t45686),(6,t45687),(8,t45688)])
theorem t23264_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,6,0,8,4] [] [] t23264 = true := by
  dsimp only [t23264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45684_ok,t45685_ok,t45686_ok,t45687_ok,t45688_ok]
  decide +kernel
def t23263 : CertTree := (.branch false t45679 [(2,t45680),(4,t45681),(6,t45682),(9,t45683)])
theorem t23263_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,6,8,0,4] [] [] t23263 = true := by
  dsimp only [t23263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45679_ok,t45680_ok,t45681_ok,t45682_ok,t45683_ok]
  decide +kernel
def t23262 : CertTree := (.branch false t45674 [(2,t45675),(4,t45676),(8,t45677),(9,t45678)])
theorem t23262_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,8,6,0,0,4] [] [] t23262 = true := by
  dsimp only [t23262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45674_ok,t45675_ok,t45676_ok,t45677_ok,t45678_ok]
  decide +kernel
def t23261 : CertTree := (.branch false t45669 [(2,t45670),(6,t45671),(8,t45672),(9,t45673)])
theorem t23261_ok : checkTreeNode 12 85 9 [1,2,0,5,8,7,0,6,0,0,4] [] [] t23261 = true := by
  dsimp only [t23261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45669_ok,t45670_ok,t45671_ok,t45672_ok,t45673_ok]
  decide +kernel
def t23260 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t23260_ok : checkTreeNode 12 85 9 [1,2,8,5,0,7,0,6,0,0,4] [] [] t23260 = true := by
  decide +kernel
def t23259 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t23259_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,6,0,0,4] [8] [] t23259 = true := by
  decide +kernel
def t23258 : CertTree := (.conflictDup 3 5 9 11)
theorem t23258_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,6,0,8,4] [] [] t23258 = true := by
  decide +kernel
def t23257 : CertTree := (.branch false t45664 [(2,t45665),(5,t45666),(6,t45667),(9,t45668)])
theorem t23257_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,6,8,0,4] [] [] t23257 = true := by
  dsimp only [t23257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45664_ok,t45665_ok,t45666_ok,t45667_ok,t45668_ok]
  decide +kernel
def t23256 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23256_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,8,6,0,0,4] [] [] t23256 = true := by
  decide +kernel
def t23255 : CertTree := (.branch false t45659 [(2,t45660),(6,t45661),(8,t45662),(9,t45663)])
theorem t23255_ok : checkTreeNode 12 85 9 [1,2,0,5,7,8,0,6,0,0,4] [] [] t23255 = true := by
  dsimp only [t23255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45659_ok,t45660_ok,t45661_ok,t45662_ok,t45663_ok]
  decide +kernel
def t23254 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t23254_ok : checkTreeNode 12 85 9 [1,2,8,5,7,0,0,6,0,0,4] [] [] t23254 = true := by
  decide +kernel
def t23253 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t23253_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,6,0,0,4] [8] [] t23253 = true := by
  decide +kernel
def t11238 : CertTree := (.branch false t23277 [(2,t23278),(4,t23279),(5,t23280),(6,t23281),(8,t23282)])
theorem t11238_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,6,0,7,4] [] [] t11238 = true := by
  dsimp only [t11238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23277_ok,t23278_ok,t23279_ok,t23280_ok,t23281_ok,t23282_ok]
  decide +kernel
def t11237 : CertTree := (.branch false t23271 [(2,t23272),(4,t23273),(5,t23274),(6,t23275),(9,t23276)])
theorem t11237_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,6,7,0,4] [] [] t11237 = true := by
  dsimp only [t11237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23271_ok,t23272_ok,t23273_ok,t23274_ok,t23275_ok,t23276_ok]
  decide +kernel
def t11236 : CertTree := (.branch false t23265 [(2,t23266),(4,t23267),(5,t23268),(8,t23269),(9,t23270)])
theorem t11236_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,7,6,0,0,4] [] [] t11236 = true := by
  dsimp only [t11236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23265_ok,t23266_ok,t23267_ok,t23268_ok,t23269_ok,t23270_ok]
  decide +kernel
def t11235 : CertTree := (.branch false t23259 [(2,t23260),(4,t23261),(6,t23262),(8,t23263),(9,t23264)])
theorem t11235_ok : checkTreeNode 12 85 8 [1,2,0,5,0,7,0,6,0,0,4] [] [] t11235 = true := by
  dsimp only [t11235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23259_ok,t23260_ok,t23261_ok,t23262_ok,t23263_ok,t23264_ok]
  decide +kernel
def t11234 : CertTree := (.branch false t23253 [(2,t23254),(5,t23255),(6,t23256),(8,t23257),(9,t23258)])
theorem t11234_ok : checkTreeNode 12 85 8 [1,2,0,5,7,0,0,6,0,0,4] [] [] t11234 = true := by
  dsimp only [t11234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23253_ok,t23254_ok,t23255_ok,t23256_ok,t23257_ok,t23258_ok]
  decide +kernel
def t11233 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t11233_ok : checkTreeNode 12 85 8 [1,2,7,5,0,0,0,6,0,0,4] [] [] t11233 = true := by
  decide +kernel
def t11232 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t11232_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,6,0,0,4] [7] [] t11232 = true := by
  decide +kernel
def t4553 : CertTree := (.branch false t11232 [(2,t11233),(4,t11234),(5,t11235),(6,t11236),(8,t11237),(9,t11238)])
theorem t4553_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,6,0,0,4] [] [] t4553 = true := by
  dsimp only [t4553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11232_ok,t11233_ok,t11234_ok,t11235_ok,t11236_ok,t11237_ok,t11238_ok]
  decide +kernel
end Pure12L85
