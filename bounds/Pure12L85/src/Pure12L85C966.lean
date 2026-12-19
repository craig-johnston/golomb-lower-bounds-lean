import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207463 : CertTree := (.conflictDup 1 3 8 11)
theorem t207463_ok : checkTreeNode 12 85 15 [3,1,14,11,12,6,10,9,8,5,2] [] [] t207463 = true := by
  decide +kernel
def t207462 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207462_ok : checkTreeNode 12 85 15 [3,1,0,11,12,6,10,9,8,5,2] [14] [] t207462 = true := by
  decide +kernel
def t200349 : CertTree := (.branch false t207462 [(2,t207463)])
theorem t200349_ok : checkTreeNode 12 85 14 [3,1,0,11,12,6,10,9,8,5,2] [] [] t200349 = true := by
  dsimp only [t200349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207462_ok,t207463_ok]
  decide +kernel
def t200348 : CertTree := (.conflictDup 2 4 8 11)
theorem t200348_ok : checkTreeNode 12 85 14 [3,1,11,9,10,6,0,8,13,5,2] [] [] t200348 = true := by
  decide +kernel
def t200347 : CertTree := (.conflictDup 1 4 6 8)
theorem t200347_ok : checkTreeNode 12 85 14 [3,1,11,9,10,6,13,8,0,5,2] [] [] t200347 = true := by
  decide +kernel
def t200346 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200346_ok : checkTreeNode 12 85 14 [3,1,11,9,10,6,0,8,0,5,2] [13] [] t200346 = true := by
  decide +kernel
def t200345 : CertTree := (.conflictDup 1 4 8 11)
theorem t200345_ok : checkTreeNode 12 85 14 [3,1,10,9,12,6,0,8,13,5,2] [] [] t200345 = true := by
  decide +kernel
def t200344 : CertTree := (.conflictDup 3 5 6 8)
theorem t200344_ok : checkTreeNode 12 85 14 [3,1,10,9,12,6,13,8,0,5,2] [] [] t200344 = true := by
  decide +kernel
def t200343 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200343_ok : checkTreeNode 12 85 14 [3,1,10,9,12,6,0,8,0,5,2] [13] [] t200343 = true := by
  decide +kernel
def t200342 : CertTree := (.conflictDup 1 4 7 9)
theorem t200342_ok : checkTreeNode 12 85 14 [3,1,11,10,0,6,8,9,13,5,2] [] [] t200342 = true := by
  decide +kernel
def t200341 : CertTree := (.conflictDup 3 5 5 8)
theorem t200341_ok : checkTreeNode 12 85 14 [3,1,11,10,13,6,8,9,0,5,2] [] [] t200341 = true := by
  decide +kernel
def t200340 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t200340_ok : checkTreeNode 12 85 14 [3,1,11,10,0,6,8,9,0,5,2] [13] [] t200340 = true := by
  decide +kernel
def t200339 : CertTree := (.conflictDup 0 3 8 10)
theorem t200339_ok : checkTreeNode 12 85 14 [3,1,13,11,9,6,8,10,12,5,2] [] [] t200339 = true := by
  decide +kernel
def t200338 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200338_ok : checkTreeNode 12 85 14 [3,1,0,11,9,6,8,10,12,5,2] [13] [] t200338 = true := by
  decide +kernel
def t200337 : CertTree := (.conflictDup 3 5 8 10)
theorem t200337_ok : checkTreeNode 12 85 14 [3,1,11,10,8,6,0,9,13,5,2] [] [] t200337 = true := by
  decide +kernel
def t200336 : CertTree := (.conflictDup 1 4 6 8)
theorem t200336_ok : checkTreeNode 12 85 14 [3,1,11,10,8,6,13,9,0,5,2] [] [] t200336 = true := by
  decide +kernel
def t200335 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200335_ok : checkTreeNode 12 85 14 [3,1,11,10,8,6,0,9,0,5,2] [13] [] t200335 = true := by
  decide +kernel
def t200334 : CertTree := (.conflictDup 2 4 8 11)
theorem t200334_ok : checkTreeNode 12 85 14 [3,1,11,9,8,6,0,10,13,5,2] [] [] t200334 = true := by
  decide +kernel
def t200333 : CertTree := (.conflictDup 3 6 6 8)
theorem t200333_ok : checkTreeNode 12 85 14 [3,1,11,9,8,6,13,10,0,5,2] [] [] t200333 = true := by
  decide +kernel
def t200332 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200332_ok : checkTreeNode 12 85 14 [3,1,11,9,8,6,0,10,0,5,2] [13] [] t200332 = true := by
  decide +kernel
def t183735 : CertTree := (.advance 8 10 t200349)
theorem t183735_ok : checkTreeNode 12 85 13 [3,1,0,11,12,6,10,9,8,5,2] [] [] t183735 = true := by
  dsimp only [t183735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200349_ok]
  decide +kernel
def t183734 : CertTree := (.conflictDup 1 3 8 10)
theorem t183734_ok : checkTreeNode 12 85 13 [3,1,12,11,0,6,10,9,8,5,2] [] [] t183734 = true := by
  decide +kernel
def t183733 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183733_ok : checkTreeNode 12 85 13 [3,1,0,11,0,6,10,9,8,5,2] [12] [] t183733 = true := by
  decide +kernel
def t183732 : CertTree := (.conflictDup 3 5 6 8)
theorem t183732_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,12,9,8,5,2] [] [] t183732 = true := by
  decide +kernel
def t183731 : CertTree := (.conflictDup 1 3 8 10)
theorem t183731_ok : checkTreeNode 12 85 13 [3,1,12,11,10,6,0,9,8,5,2] [] [] t183731 = true := by
  decide +kernel
def t183730 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183730_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,0,9,8,5,2] [12] [] t183730 = true := by
  decide +kernel
def t183729 : CertTree := (.conflictDup 4 6 7 9)
theorem t183729_ok : checkTreeNode 12 85 13 [3,1,0,9,12,6,11,10,8,5,2] [] [] t183729 = true := by
  decide +kernel
def t183728 : CertTree := (.conflictDup 1 3 8 10)
theorem t183728_ok : checkTreeNode 12 85 13 [3,1,12,9,0,6,11,10,8,5,2] [] [] t183728 = true := by
  decide +kernel
def t183727 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183727_ok : checkTreeNode 12 85 13 [3,1,0,9,0,6,11,10,8,5,2] [12] [] t183727 = true := by
  decide +kernel
def t183726 : CertTree := (.conflictDup 5 7 7 9)
theorem t183726_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,12,10,8,5,2] [] [] t183726 = true := by
  decide +kernel
def t183725 : CertTree := (.conflictDup 1 3 8 10)
theorem t183725_ok : checkTreeNode 12 85 13 [3,1,12,9,11,6,0,10,8,5,2] [] [] t183725 = true := by
  decide +kernel
def t183724 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183724_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,0,10,8,5,2] [12] [] t183724 = true := by
  decide +kernel
def t183723 : CertTree := (.conflictDup 3 5 6 8)
theorem t183723_ok : checkTreeNode 12 85 13 [3,1,0,9,12,6,10,11,8,5,2] [] [] t183723 = true := by
  decide +kernel
def t183722 : CertTree := (.conflictDup 1 3 8 10)
theorem t183722_ok : checkTreeNode 12 85 13 [3,1,12,9,0,6,10,11,8,5,2] [] [] t183722 = true := by
  decide +kernel
def t183721 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183721_ok : checkTreeNode 12 85 13 [3,1,0,9,0,6,10,11,8,5,2] [12] [] t183721 = true := by
  decide +kernel
def t183720 : CertTree := (.conflictDup 4 7 7 11)
theorem t183720_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,10,12,8,5,2] [] [] t183720 = true := by
  decide +kernel
def t183719 : CertTree := (.conflictDup 1 3 8 10)
theorem t183719_ok : checkTreeNode 12 85 13 [3,1,12,9,11,6,10,0,8,5,2] [] [] t183719 = true := by
  decide +kernel
def t183718 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183718_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,10,0,8,5,2] [12] [] t183718 = true := by
  decide +kernel
def t183717 : CertTree := (.conflictDup 4 7 7 11)
theorem t183717_ok : checkTreeNode 12 85 13 [3,1,0,9,10,6,11,12,8,5,2] [] [] t183717 = true := by
  decide +kernel
def t183716 : CertTree := (.conflictDup 1 3 8 10)
theorem t183716_ok : checkTreeNode 12 85 13 [3,1,12,9,10,6,11,0,8,5,2] [] [] t183716 = true := by
  decide +kernel
def t183715 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183715_ok : checkTreeNode 12 85 13 [3,1,0,9,10,6,11,0,8,5,2] [12] [] t183715 = true := by
  decide +kernel
def t183714 : CertTree := (.conflictDup 6 8 8 10)
theorem t183714_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,9,8,12,5,2] [] [] t183714 = true := by
  decide +kernel
def t183713 : CertTree := (.conflictDup 2 4 5 8)
theorem t183713_ok : checkTreeNode 12 85 13 [3,1,12,11,10,6,9,8,0,5,2] [] [] t183713 = true := by
  decide +kernel
def t183712 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183712_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,9,8,0,5,2] [12] [] t183712 = true := by
  decide +kernel
def t183711 : CertTree := (.conflictDup 4 6 8 11)
theorem t183711_ok : checkTreeNode 12 85 13 [3,1,0,10,12,6,9,8,11,5,2] [] [] t183711 = true := by
  decide +kernel
def t183710 : CertTree := (.conflictDup 0 3 8 10)
theorem t183710_ok : checkTreeNode 12 85 13 [3,1,12,10,0,6,9,8,11,5,2] [] [] t183710 = true := by
  decide +kernel
def t183709 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183709_ok : checkTreeNode 12 85 13 [3,1,0,10,0,6,9,8,11,5,2] [12] [] t183709 = true := by
  decide +kernel
def t183708 : CertTree := (.conflictDup 4 7 7 10)
theorem t183708_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,10,8,12,5,2] [] [] t183708 = true := by
  decide +kernel
def t183707 : CertTree := (.conflictDup 1 4 5 8)
theorem t183707_ok : checkTreeNode 12 85 13 [3,1,12,11,9,6,10,8,0,5,2] [] [] t183707 = true := by
  decide +kernel
def t183706 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183706_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,10,8,0,5,2] [12] [] t183706 = true := by
  decide +kernel
def t183705 : CertTree := (.conflictDup 4 6 8 10)
theorem t183705_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,10,8,12,5,2] [] [] t183705 = true := by
  decide +kernel
def t183704 : CertTree := (.conflictDup 0 3 5 7)
theorem t183704_ok : checkTreeNode 12 85 13 [3,1,12,9,11,6,10,8,0,5,2] [] [] t183704 = true := by
  decide +kernel
def t183703 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183703_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,10,8,0,5,2] [12] [] t183703 = true := by
  decide +kernel
def t183702 : CertTree := (.branch false t200346 [(6,t200347),(8,t200348)])
theorem t183702_ok : checkTreeNode 12 85 13 [3,1,11,9,10,6,0,8,0,5,2] [] [] t183702 = true := by
  dsimp only [t183702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200346_ok,t200347_ok,t200348_ok]
  decide +kernel
def t183701 : CertTree := (.conflictDup 2 4 8 11)
theorem t183701_ok : checkTreeNode 12 85 13 [3,1,10,9,0,6,0,8,12,5,2] [] [] t183701 = true := by
  decide +kernel
def t183700 : CertTree := (.conflictDup 1 4 6 8)
theorem t183700_ok : checkTreeNode 12 85 13 [3,1,10,9,0,6,12,8,0,5,2] [] [] t183700 = true := by
  decide +kernel
def t183699 : CertTree := (.branch false t200343 [(6,t200344),(8,t200345)])
theorem t183699_ok : checkTreeNode 12 85 13 [3,1,10,9,12,6,0,8,0,5,2] [] [] t183699 = true := by
  dsimp only [t183699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200343_ok,t200344_ok,t200345_ok]
  decide +kernel
def t183698 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t183698_ok : checkTreeNode 12 85 13 [3,1,10,9,0,6,0,8,0,5,2] [12] [] t183698 = true := by
  decide +kernel
def t183697 : CertTree := (.conflictDup 6 8 8 10)
theorem t183697_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,8,9,12,5,2] [] [] t183697 = true := by
  decide +kernel
def t183696 : CertTree := (.conflictDup 2 4 5 8)
theorem t183696_ok : checkTreeNode 12 85 13 [3,1,12,11,10,6,8,9,0,5,2] [] [] t183696 = true := by
  decide +kernel
def t183695 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183695_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,8,9,0,5,2] [12] [] t183695 = true := by
  decide +kernel
def t183694 : CertTree := (.conflictDup 4 6 8 11)
theorem t183694_ok : checkTreeNode 12 85 13 [3,1,0,10,12,6,8,9,11,5,2] [] [] t183694 = true := by
  decide +kernel
def t183693 : CertTree := (.conflictDup 0 3 8 10)
theorem t183693_ok : checkTreeNode 12 85 13 [3,1,12,10,0,6,8,9,11,5,2] [] [] t183693 = true := by
  decide +kernel
def t183692 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183692_ok : checkTreeNode 12 85 13 [3,1,0,10,0,6,8,9,11,5,2] [12] [] t183692 = true := by
  decide +kernel
def t183691 : CertTree := (.branch false t200340 [(4,t200341),(8,t200342)])
theorem t183691_ok : checkTreeNode 12 85 13 [3,1,11,10,0,6,8,9,0,5,2] [] [] t183691 = true := by
  dsimp only [t183691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200340_ok,t200341_ok,t200342_ok]
  decide +kernel
def t183690 : CertTree := (.branch false t200338 [(2,t200339)])
theorem t183690_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,8,10,12,5,2] [] [] t183690 = true := by
  dsimp only [t183690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200338_ok,t200339_ok]
  decide +kernel
def t183689 : CertTree := (.conflictDup 1 4 5 8)
theorem t183689_ok : checkTreeNode 12 85 13 [3,1,12,11,9,6,8,10,0,5,2] [] [] t183689 = true := by
  decide +kernel
def t183688 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183688_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,8,10,0,5,2] [12] [] t183688 = true := by
  decide +kernel
def t183687 : CertTree := (.conflictDup 4 7 7 9)
theorem t183687_ok : checkTreeNode 12 85 13 [3,1,0,10,9,6,8,12,11,5,2] [] [] t183687 = true := by
  decide +kernel
def t183686 : CertTree := (.conflictDup 0 3 8 10)
theorem t183686_ok : checkTreeNode 12 85 13 [3,1,12,10,9,6,8,0,11,5,2] [] [] t183686 = true := by
  decide +kernel
def t183685 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183685_ok : checkTreeNode 12 85 13 [3,1,0,10,9,6,8,0,11,5,2] [12] [] t183685 = true := by
  decide +kernel
def t183684 : CertTree := (.conflictDup 4 7 7 10)
theorem t183684_ok : checkTreeNode 12 85 13 [3,1,0,9,12,6,8,11,10,5,2] [] [] t183684 = true := by
  decide +kernel
def t183683 : CertTree := (.conflictDup 2 4 7 9)
theorem t183683_ok : checkTreeNode 12 85 13 [3,1,12,9,0,6,8,11,10,5,2] [] [] t183683 = true := by
  decide +kernel
def t183682 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183682_ok : checkTreeNode 12 85 13 [3,1,0,9,0,6,8,11,10,5,2] [12] [] t183682 = true := by
  decide +kernel
def t183681 : CertTree := (.conflictDup 4 6 8 10)
theorem t183681_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,8,10,12,5,2] [] [] t183681 = true := by
  decide +kernel
def t183680 : CertTree := (.conflictDup 0 4 4 7)
theorem t183680_ok : checkTreeNode 12 85 13 [3,1,12,9,11,6,8,10,0,5,2] [] [] t183680 = true := by
  decide +kernel
def t183679 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183679_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,8,10,0,5,2] [12] [] t183679 = true := by
  decide +kernel
def t183678 : CertTree := (.conflictDup 5 7 8 10)
theorem t183678_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,11,9,12,5,2] [] [] t183678 = true := by
  decide +kernel
def t183677 : CertTree := (.conflictDup 0 4 5 8)
theorem t183677_ok : checkTreeNode 12 85 13 [3,1,12,10,8,6,11,9,0,5,2] [] [] t183677 = true := by
  decide +kernel
def t183676 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183676_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,11,9,0,5,2] [12] [] t183676 = true := by
  decide +kernel
def t183675 : CertTree := (.branch false t200335 [(6,t200336),(8,t200337)])
theorem t183675_ok : checkTreeNode 12 85 13 [3,1,11,10,8,6,0,9,0,5,2] [] [] t183675 = true := by
  dsimp only [t183675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200335_ok,t200336_ok,t200337_ok]
  decide +kernel
def t183674 : CertTree := (.conflictDup 3 6 7 10)
theorem t183674_ok : checkTreeNode 12 85 13 [3,1,0,12,8,6,9,10,11,5,2] [] [] t183674 = true := by
  decide +kernel
def t183673 : CertTree := (.conflictDup 0 3 8 10)
theorem t183673_ok : checkTreeNode 12 85 13 [3,1,12,0,8,6,9,10,11,5,2] [] [] t183673 = true := by
  decide +kernel
def t183672 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183672_ok : checkTreeNode 12 85 13 [3,1,0,0,8,6,9,10,11,5,2] [12] [] t183672 = true := by
  decide +kernel
def t183671 : CertTree := (.conflictDup 4 7 7 9)
theorem t183671_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,9,11,12,5,2] [] [] t183671 = true := by
  decide +kernel
def t183670 : CertTree := (.conflictDup 0 4 5 8)
theorem t183670_ok : checkTreeNode 12 85 13 [3,1,12,10,8,6,9,11,0,5,2] [] [] t183670 = true := by
  decide +kernel
def t183669 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183669_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,9,11,0,5,2] [12] [] t183669 = true := by
  decide +kernel
def t183668 : CertTree := (.conflictDup 5 7 8 11)
theorem t183668_ok : checkTreeNode 12 85 13 [3,1,0,9,8,6,12,10,11,5,2] [] [] t183668 = true := by
  decide +kernel
def t183667 : CertTree := (.conflictDup 0 3 8 10)
theorem t183667_ok : checkTreeNode 12 85 13 [3,1,12,9,8,6,0,10,11,5,2] [] [] t183667 = true := by
  decide +kernel
def t183666 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183666_ok : checkTreeNode 12 85 13 [3,1,0,9,8,6,0,10,11,5,2] [12] [] t183666 = true := by
  decide +kernel
def t183665 : CertTree := (.branch false t200332 [(6,t200333),(8,t200334)])
theorem t183665_ok : checkTreeNode 12 85 13 [3,1,11,9,8,6,0,10,0,5,2] [] [] t183665 = true := by
  dsimp only [t183665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200332_ok,t200333_ok,t200334_ok]
  decide +kernel
def t183664 : CertTree := (.conflictDup 3 5 8 10)
theorem t183664_ok : checkTreeNode 12 85 13 [3,1,0,9,8,6,10,11,12,5,2] [] [] t183664 = true := by
  decide +kernel
def t183663 : CertTree := (.conflictDup 2 4 6 8)
theorem t183663_ok : checkTreeNode 12 85 13 [3,1,12,9,8,6,10,11,0,5,2] [] [] t183663 = true := by
  decide +kernel
def t183662 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183662_ok : checkTreeNode 12 85 13 [3,1,0,9,8,6,10,11,0,5,2] [12] [] t183662 = true := by
  decide +kernel
def t153910 : CertTree := (.conflictDup 4 6 7 9)
theorem t153910_ok : checkTreeNode 12 85 12 [3,1,0,0,11,6,10,9,8,5,2] [] [] t153910 = true := by
  decide +kernel
def t153909 : CertTree := (.branch false t183733 [(2,t183734),(4,t183735)])
theorem t153909_ok : checkTreeNode 12 85 12 [3,1,0,11,0,6,10,9,8,5,2] [] [] t153909 = true := by
  dsimp only [t153909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183733_ok,t183734_ok,t183735_ok]
  decide +kernel
def t153908 : CertTree := (.conflictDup 0 3 8 11)
theorem t153908_ok : checkTreeNode 12 85 12 [3,1,11,0,0,6,10,9,8,5,2] [] [] t153908 = true := by
  decide +kernel
def t153907 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t153907_ok : checkTreeNode 12 85 12 [3,1,0,0,0,6,10,9,8,5,2] [11] [] t153907 = true := by
  decide +kernel
def t153906 : CertTree := (.conflictDup 5 7 7 9)
theorem t153906_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,11,9,8,5,2] [] [] t153906 = true := by
  decide +kernel
def t153905 : CertTree := (.branch false t183730 [(2,t183731),(6,t183732)])
theorem t153905_ok : checkTreeNode 12 85 12 [3,1,0,11,10,6,0,9,8,5,2] [] [] t153905 = true := by
  dsimp only [t153905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183730_ok,t183731_ok,t183732_ok]
  decide +kernel
def t153904 : CertTree := (.conflictDup 0 3 8 11)
theorem t153904_ok : checkTreeNode 12 85 12 [3,1,11,0,10,6,0,9,8,5,2] [] [] t153904 = true := by
  decide +kernel
def t153903 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t153903_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,0,9,8,5,2] [11] [] t153903 = true := by
  decide +kernel
def t153902 : CertTree := (.conflictDup 5 7 7 9)
theorem t153902_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,11,9,8,5,2] [] [] t153902 = true := by
  decide +kernel
def t153901 : CertTree := (.conflictDup 4 6 7 9)
theorem t153901_ok : checkTreeNode 12 85 12 [3,1,0,10,11,6,0,9,8,5,2] [] [] t153901 = true := by
  decide +kernel
def t153900 : CertTree := (.conflictDup 0 3 8 11)
theorem t153900_ok : checkTreeNode 12 85 12 [3,1,11,10,0,6,0,9,8,5,2] [] [] t153900 = true := by
  decide +kernel
def t153899 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153899_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,0,9,8,5,2] [11] [] t153899 = true := by
  decide +kernel
def t153898 : CertTree := (.branch false t183727 [(2,t183728),(4,t183729)])
theorem t153898_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,11,10,8,5,2] [] [] t153898 = true := by
  dsimp only [t153898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183727_ok,t183728_ok,t183729_ok]
  decide +kernel
def t153897 : CertTree := (.branch false t183724 [(2,t183725),(6,t183726)])
theorem t153897_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,0,10,8,5,2] [] [] t153897 = true := by
  dsimp only [t153897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183724_ok,t183725_ok,t183726_ok]
  decide +kernel
def t153896 : CertTree := (.conflictDup 0 3 8 11)
theorem t153896_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,0,10,8,5,2] [] [] t153896 = true := by
  decide +kernel
def t153895 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153895_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,0,10,8,5,2] [11] [] t153895 = true := by
  decide +kernel
def t153894 : CertTree := (.branch false t183721 [(2,t183722),(4,t183723)])
theorem t153894_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,10,11,8,5,2] [] [] t153894 = true := by
  dsimp only [t153894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183721_ok,t183722_ok,t183723_ok]
  decide +kernel
def t153893 : CertTree := (.branch false t183718 [(2,t183719),(7,t183720)])
theorem t153893_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,10,0,8,5,2] [] [] t153893 = true := by
  dsimp only [t153893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183718_ok,t183719_ok,t183720_ok]
  decide +kernel
def t153892 : CertTree := (.conflictDup 0 3 8 11)
theorem t153892_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,10,0,8,5,2] [] [] t153892 = true := by
  decide +kernel
def t153891 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153891_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,10,0,8,5,2] [11] [] t153891 = true := by
  decide +kernel
def t153890 : CertTree := (.conflictDup 3 5 7 9)
theorem t153890_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,0,11,8,5,2] [] [] t153890 = true := by
  decide +kernel
def t153889 : CertTree := (.branch false t183715 [(2,t183716),(7,t183717)])
theorem t153889_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,11,0,8,5,2] [] [] t153889 = true := by
  dsimp only [t153889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183715_ok,t183716_ok,t183717_ok]
  decide +kernel
def t153888 : CertTree := (.conflictDup 0 3 8 11)
theorem t153888_ok : checkTreeNode 12 85 12 [3,1,11,9,10,6,0,0,8,5,2] [] [] t153888 = true := by
  decide +kernel
def t153887 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t153887_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,0,0,8,5,2] [11] [] t153887 = true := by
  decide +kernel
def t153886 : CertTree := (.conflictDup 5 7 7 9)
theorem t153886_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,11,8,9,5,2] [] [] t153886 = true := by
  decide +kernel
def t153885 : CertTree := (.conflictDup 4 6 7 9)
theorem t153885_ok : checkTreeNode 12 85 12 [3,1,0,10,11,6,0,8,9,5,2] [] [] t153885 = true := by
  decide +kernel
def t153884 : CertTree := (.conflictDup 1 4 7 10)
theorem t153884_ok : checkTreeNode 12 85 12 [3,1,11,10,0,6,0,8,9,5,2] [] [] t153884 = true := by
  decide +kernel
def t153883 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153883_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,0,8,9,5,2] [11] [] t153883 = true := by
  decide +kernel
def t153882 : CertTree := (.conflictDup 4 6 8 10)
theorem t153882_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,9,8,11,5,2] [] [] t153882 = true := by
  decide +kernel
def t153881 : CertTree := (.branch false t183712 [(2,t183713),(8,t183714)])
theorem t153881_ok : checkTreeNode 12 85 12 [3,1,0,11,10,6,9,8,0,5,2] [] [] t153881 = true := by
  dsimp only [t153881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183712_ok,t183713_ok,t183714_ok]
  decide +kernel
def t153880 : CertTree := (.conflictDup 0 3 5 7)
theorem t153880_ok : checkTreeNode 12 85 12 [3,1,11,0,10,6,9,8,0,5,2] [] [] t153880 = true := by
  decide +kernel
def t153879 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153879_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,9,8,0,5,2] [11] [] t153879 = true := by
  decide +kernel
def t153878 : CertTree := (.branch false t183709 [(2,t183710),(4,t183711)])
theorem t153878_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,9,8,11,5,2] [] [] t153878 = true := by
  dsimp only [t153878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183709_ok,t183710_ok,t183711_ok]
  decide +kernel
def t153877 : CertTree := (.conflictDup 4 6 6 8)
theorem t153877_ok : checkTreeNode 12 85 12 [3,1,0,10,11,6,9,8,0,5,2] [] [] t153877 = true := by
  decide +kernel
def t153876 : CertTree := (.conflictDup 0 3 5 7)
theorem t153876_ok : checkTreeNode 12 85 12 [3,1,11,10,0,6,9,8,0,5,2] [] [] t153876 = true := by
  decide +kernel
def t153875 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153875_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,9,8,0,5,2] [11] [] t153875 = true := by
  decide +kernel
def t153874 : CertTree := (.conflictDup 6 8 8 11)
theorem t153874_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,10,8,11,5,2] [] [] t153874 = true := by
  decide +kernel
def t153873 : CertTree := (.branch false t183706 [(2,t183707),(8,t183708)])
theorem t153873_ok : checkTreeNode 12 85 12 [3,1,0,11,9,6,10,8,0,5,2] [] [] t153873 = true := by
  dsimp only [t153873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183706_ok,t183707_ok,t183708_ok]
  decide +kernel
def t153872 : CertTree := (.conflictDup 0 3 4 6)
theorem t153872_ok : checkTreeNode 12 85 12 [3,1,11,0,9,6,10,8,0,5,2] [] [] t153872 = true := by
  decide +kernel
def t153871 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153871_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,10,8,0,5,2] [11] [] t153871 = true := by
  decide +kernel
def t153870 : CertTree := (.conflictDup 3 5 7 9)
theorem t153870_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,0,8,11,5,2] [] [] t153870 = true := by
  decide +kernel
def t153869 : CertTree := (.conflictDup 3 5 6 8)
theorem t153869_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,11,8,0,5,2] [] [] t153869 = true := by
  decide +kernel
def t153868 : CertTree := (.conflictDup 0 3 4 6)
theorem t153868_ok : checkTreeNode 12 85 12 [3,1,11,10,9,6,0,8,0,5,2] [] [] t153868 = true := by
  decide +kernel
def t153867 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153867_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,0,8,0,5,2] [11] [] t153867 = true := by
  decide +kernel
def t153866 : CertTree := (.conflictDup 5 7 8 11)
theorem t153866_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,11,8,10,5,2] [] [] t153866 = true := by
  decide +kernel
def t153865 : CertTree := (.conflictDup 4 6 8 11)
theorem t153865_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,0,8,10,5,2] [] [] t153865 = true := by
  decide +kernel
def t153864 : CertTree := (.conflictDup 0 3 8 10)
theorem t153864_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,0,8,10,5,2] [] [] t153864 = true := by
  decide +kernel
def t153863 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153863_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,0,8,10,5,2] [11] [] t153863 = true := by
  decide +kernel
def t153862 : CertTree := (.conflictDup 6 8 8 11)
theorem t153862_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,10,8,11,5,2] [] [] t153862 = true := by
  decide +kernel
def t153861 : CertTree := (.branch false t183703 [(2,t183704),(8,t183705)])
theorem t153861_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,10,8,0,5,2] [] [] t153861 = true := by
  dsimp only [t153861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183703_ok,t183704_ok,t183705_ok]
  decide +kernel
def t153860 : CertTree := (.conflictDup 0 4 5 8)
theorem t153860_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,10,8,0,5,2] [] [] t153860 = true := by
  decide +kernel
def t153859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153859_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,10,8,0,5,2] [11] [] t153859 = true := by
  decide +kernel
def t153858 : CertTree := (.conflictDup 4 6 8 10)
theorem t153858_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,0,8,11,5,2] [] [] t153858 = true := by
  decide +kernel
def t153857 : CertTree := (.conflictDup 3 5 6 8)
theorem t153857_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,11,8,0,5,2] [] [] t153857 = true := by
  decide +kernel
def t153856 : CertTree := (.advance 1 3 t183702)
theorem t153856_ok : checkTreeNode 12 85 12 [3,1,11,9,10,6,0,8,0,5,2] [] [] t153856 = true := by
  dsimp only [t153856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183702_ok]
  decide +kernel
def t153855 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153855_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,0,8,0,5,2] [11] [] t153855 = true := by
  decide +kernel
def t153854 : CertTree := (.branch false t183698 [(4,t183699),(6,t183700),(8,t183701)])
theorem t153854_ok : checkTreeNode 12 85 12 [3,1,10,9,0,6,0,8,0,5,2] [] [] t153854 = true := by
  dsimp only [t153854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183698_ok,t183699_ok,t183700_ok,t183701_ok]
  decide +kernel
def t153853 : CertTree := (.conflictDup 4 6 8 10)
theorem t153853_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,8,9,11,5,2] [] [] t153853 = true := by
  decide +kernel
def t153852 : CertTree := (.branch false t183695 [(2,t183696),(8,t183697)])
theorem t153852_ok : checkTreeNode 12 85 12 [3,1,0,11,10,6,8,9,0,5,2] [] [] t153852 = true := by
  dsimp only [t153852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183695_ok,t183696_ok,t183697_ok]
  decide +kernel
def t153851 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t153851_ok : checkTreeNode 12 85 12 [3,1,11,0,10,6,8,9,0,5,2] [] [] t153851 = true := by
  decide +kernel
def t153850 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153850_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,8,9,0,5,2] [11] [] t153850 = true := by
  decide +kernel
def t153849 : CertTree := (.branch false t183692 [(2,t183693),(4,t183694)])
theorem t153849_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,8,9,11,5,2] [] [] t153849 = true := by
  dsimp only [t153849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183692_ok,t183693_ok,t183694_ok]
  decide +kernel
def t153848 : CertTree := (.conflictDup 4 6 6 8)
theorem t153848_ok : checkTreeNode 12 85 12 [3,1,0,10,11,6,8,9,0,5,2] [] [] t153848 = true := by
  decide +kernel
def t153847 : CertTree := (.advance 1 3 t183691)
theorem t153847_ok : checkTreeNode 12 85 12 [3,1,11,10,0,6,8,9,0,5,2] [] [] t153847 = true := by
  dsimp only [t153847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183691_ok]
  decide +kernel
def t153846 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153846_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,8,9,0,5,2] [11] [] t153846 = true := by
  decide +kernel
def t153845 : CertTree := (.conflictDup 6 8 8 11)
theorem t153845_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,8,10,11,5,2] [] [] t153845 = true := by
  decide +kernel
def t153844 : CertTree := (.branch false t183688 [(2,t183689),(8,t183690)])
theorem t153844_ok : checkTreeNode 12 85 12 [3,1,0,11,9,6,8,10,0,5,2] [] [] t153844 = true := by
  dsimp only [t153844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183688_ok,t183689_ok,t183690_ok]
  decide +kernel
def t153843 : CertTree := (.conflictDup 0 3 4 6)
theorem t153843_ok : checkTreeNode 12 85 12 [3,1,11,0,9,6,8,10,0,5,2] [] [] t153843 = true := by
  decide +kernel
def t153842 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153842_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,8,10,0,5,2] [11] [] t153842 = true := by
  decide +kernel
def t153841 : CertTree := (.branch false t183685 [(2,t183686),(7,t183687)])
theorem t153841_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,8,0,11,5,2] [] [] t153841 = true := by
  dsimp only [t153841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183685_ok,t183686_ok,t183687_ok]
  decide +kernel
def t153840 : CertTree := (.conflictDup 3 5 6 8)
theorem t153840_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,8,11,0,5,2] [] [] t153840 = true := by
  decide +kernel
def t153839 : CertTree := (.conflictDup 0 3 4 6)
theorem t153839_ok : checkTreeNode 12 85 12 [3,1,11,10,9,6,8,0,0,5,2] [] [] t153839 = true := by
  decide +kernel
def t153838 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153838_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,8,0,0,5,2] [11] [] t153838 = true := by
  decide +kernel
def t153837 : CertTree := (.branch false t183682 [(2,t183683),(4,t183684)])
theorem t153837_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,8,11,10,5,2] [] [] t153837 = true := by
  dsimp only [t153837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183682_ok,t183683_ok,t183684_ok]
  decide +kernel
def t153836 : CertTree := (.conflictDup 4 6 8 11)
theorem t153836_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,8,0,10,5,2] [] [] t153836 = true := by
  decide +kernel
def t153835 : CertTree := (.conflictDup 0 3 8 10)
theorem t153835_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,8,0,10,5,2] [] [] t153835 = true := by
  decide +kernel
def t153834 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153834_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,8,0,10,5,2] [11] [] t153834 = true := by
  decide +kernel
def t153833 : CertTree := (.conflictDup 6 8 8 11)
theorem t153833_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,8,10,11,5,2] [] [] t153833 = true := by
  decide +kernel
def t153832 : CertTree := (.branch false t183679 [(2,t183680),(8,t183681)])
theorem t153832_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,8,10,0,5,2] [] [] t153832 = true := by
  dsimp only [t153832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183679_ok,t183680_ok,t183681_ok]
  decide +kernel
def t153831 : CertTree := (.conflictDup 0 4 5 8)
theorem t153831_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,8,10,0,5,2] [] [] t153831 = true := by
  decide +kernel
def t153830 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153830_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,8,10,0,5,2] [11] [] t153830 = true := by
  decide +kernel
def t153829 : CertTree := (.conflictDup 4 6 8 10)
theorem t153829_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,8,0,11,5,2] [] [] t153829 = true := by
  decide +kernel
def t153828 : CertTree := (.conflictDup 3 5 6 8)
theorem t153828_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,8,11,0,5,2] [] [] t153828 = true := by
  decide +kernel
def t153827 : CertTree := (.conflictDup 0 4 4 7)
theorem t153827_ok : checkTreeNode 12 85 12 [3,1,11,9,10,6,8,0,0,5,2] [] [] t153827 = true := by
  decide +kernel
def t153826 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153826_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,8,0,0,5,2] [11] [] t153826 = true := by
  decide +kernel
def t153825 : CertTree := (.conflictDup 5 7 8 11)
theorem t153825_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,11,9,10,5,2] [] [] t153825 = true := by
  decide +kernel
def t153824 : CertTree := (.conflictDup 3 5 7 9)
theorem t153824_ok : checkTreeNode 12 85 12 [3,1,0,11,8,6,0,9,10,5,2] [] [] t153824 = true := by
  decide +kernel
def t153823 : CertTree := (.conflictDup 0 3 8 10)
theorem t153823_ok : checkTreeNode 12 85 12 [3,1,11,0,8,6,0,9,10,5,2] [] [] t153823 = true := by
  decide +kernel
def t153822 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t153822_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,0,9,10,5,2] [11] [] t153822 = true := by
  decide +kernel
def t153821 : CertTree := (.conflictDup 5 7 8 10)
theorem t153821_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,10,9,11,5,2] [] [] t153821 = true := by
  decide +kernel
def t153820 : CertTree := (.conflictDup 3 5 6 8)
theorem t153820_ok : checkTreeNode 12 85 12 [3,1,0,11,8,6,10,9,0,5,2] [] [] t153820 = true := by
  decide +kernel
def t153819 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t153819_ok : checkTreeNode 12 85 12 [3,1,11,0,8,6,10,9,0,5,2] [] [] t153819 = true := by
  decide +kernel
def t153818 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153818_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,10,9,0,5,2] [11] [] t153818 = true := by
  decide +kernel
def t153817 : CertTree := (.conflictDup 3 5 8 11)
theorem t153817_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,0,9,11,5,2] [] [] t153817 = true := by
  decide +kernel
def t153816 : CertTree := (.branch false t183676 [(2,t183677),(8,t183678)])
theorem t153816_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,11,9,0,5,2] [] [] t153816 = true := by
  dsimp only [t153816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183676_ok,t183677_ok,t183678_ok]
  decide +kernel
def t153815 : CertTree := (.advance 1 3 t183675)
theorem t153815_ok : checkTreeNode 12 85 12 [3,1,11,10,8,6,0,9,0,5,2] [] [] t153815 = true := by
  dsimp only [t153815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183675_ok]
  decide +kernel
def t153814 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153814_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,0,9,0,5,2] [11] [] t153814 = true := by
  decide +kernel
def t153813 : CertTree := (.branch false t183672 [(2,t183673),(3,t183674)])
theorem t153813_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,9,10,11,5,2] [] [] t153813 = true := by
  dsimp only [t153813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183672_ok,t183673_ok,t183674_ok]
  decide +kernel
def t153812 : CertTree := (.conflictDup 3 5 6 8)
theorem t153812_ok : checkTreeNode 12 85 12 [3,1,0,11,8,6,9,10,0,5,2] [] [] t153812 = true := by
  decide +kernel
def t153811 : CertTree := (.conflictDup 0 3 5 7)
theorem t153811_ok : checkTreeNode 12 85 12 [3,1,11,0,8,6,9,10,0,5,2] [] [] t153811 = true := by
  decide +kernel
def t153810 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153810_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,9,10,0,5,2] [11] [] t153810 = true := by
  decide +kernel
def t153809 : CertTree := (.conflictDup 3 5 8 11)
theorem t153809_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,9,0,11,5,2] [] [] t153809 = true := by
  decide +kernel
def t153808 : CertTree := (.branch false t183669 [(2,t183670),(8,t183671)])
theorem t153808_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,9,11,0,5,2] [] [] t153808 = true := by
  dsimp only [t153808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183669_ok,t183670_ok,t183671_ok]
  decide +kernel
def t153807 : CertTree := (.conflictDup 0 3 5 7)
theorem t153807_ok : checkTreeNode 12 85 12 [3,1,11,10,8,6,9,0,0,5,2] [] [] t153807 = true := by
  decide +kernel
def t153806 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153806_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,9,0,0,5,2] [11] [] t153806 = true := by
  decide +kernel
def t153805 : CertTree := (.branch false t183666 [(2,t183667),(6,t183668)])
theorem t153805_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,0,10,11,5,2] [] [] t153805 = true := by
  dsimp only [t153805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183666_ok,t183667_ok,t183668_ok]
  decide +kernel
def t153804 : CertTree := (.conflictDup 3 5 5 7)
theorem t153804_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,11,10,0,5,2] [] [] t153804 = true := by
  decide +kernel
def t153803 : CertTree := (.advance 1 3 t183665)
theorem t153803_ok : checkTreeNode 12 85 12 [3,1,11,9,8,6,0,10,0,5,2] [] [] t153803 = true := by
  dsimp only [t153803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183665_ok]
  decide +kernel
def t153802 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153802_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,0,10,0,5,2] [11] [] t153802 = true := by
  decide +kernel
def t153801 : CertTree := (.conflictDup 5 7 8 10)
theorem t153801_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,10,0,11,5,2] [] [] t153801 = true := by
  decide +kernel
def t153800 : CertTree := (.branch false t183662 [(2,t183663),(8,t183664)])
theorem t153800_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,10,11,0,5,2] [] [] t153800 = true := by
  dsimp only [t153800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183662_ok,t183663_ok,t183664_ok]
  decide +kernel
def t153799 : CertTree := (.conflictDup 0 4 4 7)
theorem t153799_ok : checkTreeNode 12 85 12 [3,1,11,9,8,6,10,0,0,5,2] [] [] t153799 = true := by
  decide +kernel
def t153798 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153798_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,10,0,0,5,2] [11] [] t153798 = true := by
  decide +kernel
def t114179 : CertTree := (.branch false t153907 [(2,t153908),(3,t153909),(4,t153910)])
theorem t114179_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,10,9,8,5,2] [] [] t114179 = true := by
  dsimp only [t114179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153907_ok,t153908_ok,t153909_ok,t153910_ok]
  decide +kernel
def t114178 : CertTree := (.branch false t153903 [(2,t153904),(3,t153905),(6,t153906)])
theorem t114178_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,0,9,8,5,2] [] [] t114178 = true := by
  dsimp only [t114178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153903_ok,t153904_ok,t153905_ok,t153906_ok]
  decide +kernel
def t114177 : CertTree := (.branch false t153899 [(2,t153900),(4,t153901),(6,t153902)])
theorem t114177_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,0,9,8,5,2] [] [] t114177 = true := by
  dsimp only [t114177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153899_ok,t153900_ok,t153901_ok,t153902_ok]
  decide +kernel
def t114176 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t114176_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,0,9,8,5,2] [] [] t114176 = true := by
  decide +kernel
def t114175 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t114175_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,0,9,8,5,2] [10] [] t114175 = true := by
  decide +kernel
def t114174 : CertTree := (.branch false t153895 [(2,t153896),(4,t153897),(6,t153898)])
theorem t114174_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,0,10,8,5,2] [] [] t114174 = true := by
  dsimp only [t114174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153895_ok,t153896_ok,t153897_ok,t153898_ok]
  decide +kernel
def t114173 : CertTree := (.branch false t153891 [(2,t153892),(4,t153893),(7,t153894)])
theorem t114173_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,10,0,8,5,2] [] [] t114173 = true := by
  dsimp only [t114173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153891_ok,t153892_ok,t153893_ok,t153894_ok]
  decide +kernel
def t114172 : CertTree := (.branch false t153887 [(2,t153888),(6,t153889),(7,t153890)])
theorem t114172_ok : checkTreeNode 12 85 11 [3,1,0,9,10,6,0,0,8,5,2] [] [] t114172 = true := by
  dsimp only [t114172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153887_ok,t153888_ok,t153889_ok,t153890_ok]
  decide +kernel
def t114171 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t114171_ok : checkTreeNode 12 85 11 [3,1,10,9,0,6,0,0,8,5,2] [] [] t114171 = true := by
  decide +kernel
def t114170 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114170_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,0,0,8,5,2] [10] [] t114170 = true := by
  decide +kernel
def t114169 : CertTree := (.conflictDup 5 7 8 11)
theorem t114169_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,10,8,9,5,2] [] [] t114169 = true := by
  decide +kernel
def t114168 : CertTree := (.conflictDup 4 6 8 11)
theorem t114168_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,0,8,9,5,2] [] [] t114168 = true := by
  decide +kernel
def t114167 : CertTree := (.branch false t153883 [(2,t153884),(4,t153885),(6,t153886)])
theorem t114167_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,0,8,9,5,2] [] [] t114167 = true := by
  dsimp only [t114167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153883_ok,t153884_ok,t153885_ok,t153886_ok]
  decide +kernel
def t114166 : CertTree := (.conflictDup 0 3 8 10)
theorem t114166_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,0,8,9,5,2] [] [] t114166 = true := by
  decide +kernel
def t114165 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t114165_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,0,8,9,5,2] [10] [] t114165 = true := by
  decide +kernel
def t114164 : CertTree := (.conflictDup 6 8 8 11)
theorem t114164_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,9,8,10,5,2] [] [] t114164 = true := by
  decide +kernel
def t114163 : CertTree := (.branch false t153879 [(2,t153880),(3,t153881),(8,t153882)])
theorem t114163_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,9,8,0,5,2] [] [] t114163 = true := by
  dsimp only [t114163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153879_ok,t153880_ok,t153881_ok,t153882_ok]
  decide +kernel
def t114162 : CertTree := (.branch false t153875 [(2,t153876),(4,t153877),(8,t153878)])
theorem t114162_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,9,8,0,5,2] [] [] t114162 = true := by
  dsimp only [t114162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153875_ok,t153876_ok,t153877_ok,t153878_ok]
  decide +kernel
def t114161 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t114161_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,9,8,0,5,2] [] [] t114161 = true := by
  decide +kernel
def t114160 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t114160_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,9,8,0,5,2] [10] [] t114160 = true := by
  decide +kernel
def t114159 : CertTree := (.conflictDup 4 6 8 10)
theorem t114159_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,0,8,10,5,2] [] [] t114159 = true := by
  decide +kernel
def t114158 : CertTree := (.branch false t153871 [(2,t153872),(3,t153873),(8,t153874)])
theorem t114158_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,10,8,0,5,2] [] [] t114158 = true := by
  dsimp only [t114158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153871_ok,t153872_ok,t153873_ok,t153874_ok]
  decide +kernel
def t114157 : CertTree := (.branch false t153867 [(2,t153868),(6,t153869),(8,t153870)])
theorem t114157_ok : checkTreeNode 12 85 11 [3,1,0,10,9,6,0,8,0,5,2] [] [] t114157 = true := by
  dsimp only [t114157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153867_ok,t153868_ok,t153869_ok,t153870_ok]
  decide +kernel
def t114156 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t114156_ok : checkTreeNode 12 85 11 [3,1,10,0,9,6,0,8,0,5,2] [] [] t114156 = true := by
  decide +kernel
def t114155 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114155_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,0,8,0,5,2] [10] [] t114155 = true := by
  decide +kernel
def t114154 : CertTree := (.branch false t153863 [(2,t153864),(4,t153865),(6,t153866)])
theorem t114154_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,0,8,10,5,2] [] [] t114154 = true := by
  dsimp only [t114154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153863_ok,t153864_ok,t153865_ok,t153866_ok]
  decide +kernel
def t114153 : CertTree := (.branch false t153859 [(2,t153860),(4,t153861),(8,t153862)])
theorem t114153_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,10,8,0,5,2] [] [] t114153 = true := by
  dsimp only [t114153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153859_ok,t153860_ok,t153861_ok,t153862_ok]
  decide +kernel
def t114152 : CertTree := (.branch false t153855 [(2,t153856),(6,t153857),(8,t153858)])
theorem t114152_ok : checkTreeNode 12 85 11 [3,1,0,9,10,6,0,8,0,5,2] [] [] t114152 = true := by
  dsimp only [t114152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153855_ok,t153856_ok,t153857_ok,t153858_ok]
  decide +kernel
def t114151 : CertTree := (.advance 1 3 t153854)
theorem t114151_ok : checkTreeNode 12 85 11 [3,1,10,9,0,6,0,8,0,5,2] [] [] t114151 = true := by
  dsimp only [t114151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153854_ok]
  decide +kernel
def t114150 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114150_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,0,8,0,5,2] [10] [] t114150 = true := by
  decide +kernel
def t114149 : CertTree := (.conflictDup 6 8 8 11)
theorem t114149_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,8,9,10,5,2] [] [] t114149 = true := by
  decide +kernel
def t114148 : CertTree := (.branch false t153850 [(2,t153851),(3,t153852),(8,t153853)])
theorem t114148_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,8,9,0,5,2] [] [] t114148 = true := by
  dsimp only [t114148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153850_ok,t153851_ok,t153852_ok,t153853_ok]
  decide +kernel
def t114147 : CertTree := (.branch false t153846 [(2,t153847),(4,t153848),(8,t153849)])
theorem t114147_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,8,9,0,5,2] [] [] t114147 = true := by
  dsimp only [t114147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153846_ok,t153847_ok,t153848_ok,t153849_ok]
  decide +kernel
def t114146 : CertTree := (.conflictDup 0 3 5 7)
theorem t114146_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,8,9,0,5,2] [] [] t114146 = true := by
  decide +kernel
def t114145 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t114145_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,8,9,0,5,2] [10] [] t114145 = true := by
  decide +kernel
def t114144 : CertTree := (.conflictDup 4 6 8 10)
theorem t114144_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,8,0,10,5,2] [] [] t114144 = true := by
  decide +kernel
def t114143 : CertTree := (.branch false t153842 [(2,t153843),(3,t153844),(8,t153845)])
theorem t114143_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,8,10,0,5,2] [] [] t114143 = true := by
  dsimp only [t114143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153842_ok,t153843_ok,t153844_ok,t153845_ok]
  decide +kernel
def t114142 : CertTree := (.branch false t153838 [(2,t153839),(7,t153840),(8,t153841)])
theorem t114142_ok : checkTreeNode 12 85 11 [3,1,0,10,9,6,8,0,0,5,2] [] [] t114142 = true := by
  dsimp only [t114142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153838_ok,t153839_ok,t153840_ok,t153841_ok]
  decide +kernel
def t114141 : CertTree := (.conflictDup 0 3 5 7)
theorem t114141_ok : checkTreeNode 12 85 11 [3,1,10,0,9,6,8,0,0,5,2] [] [] t114141 = true := by
  decide +kernel
def t114140 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114140_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,8,0,0,5,2] [10] [] t114140 = true := by
  decide +kernel
def t114139 : CertTree := (.branch false t153834 [(2,t153835),(4,t153836),(7,t153837)])
theorem t114139_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,8,0,10,5,2] [] [] t114139 = true := by
  dsimp only [t114139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153834_ok,t153835_ok,t153836_ok,t153837_ok]
  decide +kernel
def t114138 : CertTree := (.branch false t153830 [(2,t153831),(4,t153832),(8,t153833)])
theorem t114138_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,8,10,0,5,2] [] [] t114138 = true := by
  dsimp only [t114138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153830_ok,t153831_ok,t153832_ok,t153833_ok]
  decide +kernel
def t114137 : CertTree := (.branch false t153826 [(2,t153827),(7,t153828),(8,t153829)])
theorem t114137_ok : checkTreeNode 12 85 11 [3,1,0,9,10,6,8,0,0,5,2] [] [] t114137 = true := by
  dsimp only [t114137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153826_ok,t153827_ok,t153828_ok,t153829_ok]
  decide +kernel
def t114136 : CertTree := (.conflictDup 0 3 5 7)
theorem t114136_ok : checkTreeNode 12 85 11 [3,1,10,9,0,6,8,0,0,5,2] [] [] t114136 = true := by
  decide +kernel
def t114135 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114135_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,8,0,0,5,2] [10] [] t114135 = true := by
  decide +kernel
def t114134 : CertTree := (.branch false t153822 [(2,t153823),(3,t153824),(6,t153825)])
theorem t114134_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,0,9,10,5,2] [] [] t114134 = true := by
  dsimp only [t114134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153822_ok,t153823_ok,t153824_ok,t153825_ok]
  decide +kernel
def t114133 : CertTree := (.branch false t153818 [(2,t153819),(3,t153820),(8,t153821)])
theorem t114133_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,10,9,0,5,2] [] [] t114133 = true := by
  dsimp only [t114133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153818_ok,t153819_ok,t153820_ok,t153821_ok]
  decide +kernel
def t114132 : CertTree := (.branch false t153814 [(2,t153815),(6,t153816),(8,t153817)])
theorem t114132_ok : checkTreeNode 12 85 11 [3,1,0,10,8,6,0,9,0,5,2] [] [] t114132 = true := by
  dsimp only [t114132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153814_ok,t153815_ok,t153816_ok,t153817_ok]
  decide +kernel
def t114131 : CertTree := (.conflictDup 0 3 4 6)
theorem t114131_ok : checkTreeNode 12 85 11 [3,1,10,0,8,6,0,9,0,5,2] [] [] t114131 = true := by
  decide +kernel
def t114130 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114130_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,0,9,0,5,2] [10] [] t114130 = true := by
  decide +kernel
def t114129 : CertTree := (.conflictDup 5 7 8 10)
theorem t114129_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,9,0,10,5,2] [] [] t114129 = true := by
  decide +kernel
def t114128 : CertTree := (.branch false t153810 [(2,t153811),(3,t153812),(8,t153813)])
theorem t114128_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,9,10,0,5,2] [] [] t114128 = true := by
  dsimp only [t114128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153810_ok,t153811_ok,t153812_ok,t153813_ok]
  decide +kernel
def t114127 : CertTree := (.branch false t153806 [(2,t153807),(7,t153808),(8,t153809)])
theorem t114127_ok : checkTreeNode 12 85 11 [3,1,0,10,8,6,9,0,0,5,2] [] [] t114127 = true := by
  dsimp only [t114127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153806_ok,t153807_ok,t153808_ok,t153809_ok]
  decide +kernel
def t114126 : CertTree := (.conflictDup 0 3 4 6)
theorem t114126_ok : checkTreeNode 12 85 11 [3,1,10,0,8,6,9,0,0,5,2] [] [] t114126 = true := by
  decide +kernel
def t114125 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114125_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,9,0,0,5,2] [10] [] t114125 = true := by
  decide +kernel
def t114124 : CertTree := (.conflictDup 3 5 8 11)
theorem t114124_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,0,10,5,2] [] [] t114124 = true := by
  decide +kernel
def t114123 : CertTree := (.branch false t153802 [(2,t153803),(6,t153804),(8,t153805)])
theorem t114123_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,10,0,5,2] [] [] t114123 = true := by
  dsimp only [t114123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153802_ok,t153803_ok,t153804_ok,t153805_ok]
  decide +kernel
def t114122 : CertTree := (.branch false t153798 [(2,t153799),(7,t153800),(8,t153801)])
theorem t114122_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,10,0,0,5,2] [] [] t114122 = true := by
  dsimp only [t114122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153798_ok,t153799_ok,t153800_ok,t153801_ok]
  decide +kernel
def t114121 : CertTree := (.conflictDup 0 3 4 6)
theorem t114121_ok : checkTreeNode 12 85 11 [3,1,10,9,8,6,0,0,0,5,2] [] [] t114121 = true := by
  decide +kernel
def t114120 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t114120_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,0,0,5,2] [10] [] t114120 = true := by
  decide +kernel
def t75133 : CertTree := (.branch false t114175 [(2,t114176),(3,t114177),(4,t114178),(6,t114179)])
theorem t75133_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,0,9,8,5,2] [] [] t75133 = true := by
  dsimp only [t75133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114175_ok,t114176_ok,t114177_ok,t114178_ok,t114179_ok]
  decide +kernel
def t75132 : CertTree := (.conflictDup 5 7 8 11)
theorem t75132_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,9,0,8,5,2] [] [] t75132 = true := by
  decide +kernel
def t75131 : CertTree := (.conflictDup 4 6 8 11)
theorem t75131_ok : checkTreeNode 12 85 10 [3,1,0,0,9,6,0,0,8,5,2] [] [] t75131 = true := by
  decide +kernel
def t75130 : CertTree := (.branch false t114170 [(2,t114171),(4,t114172),(6,t114173),(7,t114174)])
theorem t75130_ok : checkTreeNode 12 85 10 [3,1,0,9,0,6,0,0,8,5,2] [] [] t75130 = true := by
  dsimp only [t75130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114170_ok,t114171_ok,t114172_ok,t114173_ok,t114174_ok]
  decide +kernel
def t75129 : CertTree := (.conflictDup 0 3 8 10)
theorem t75129_ok : checkTreeNode 12 85 10 [3,1,9,0,0,6,0,0,8,5,2] [] [] t75129 = true := by
  decide +kernel
def t75128 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t75128_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,0,0,8,5,2] [9] [] t75128 = true := by
  decide +kernel
def t75127 : CertTree := (.branch false t114165 [(2,t114166),(3,t114167),(4,t114168),(6,t114169)])
theorem t75127_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,0,8,9,5,2] [] [] t75127 = true := by
  dsimp only [t75127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114165_ok,t114166_ok,t114167_ok,t114168_ok,t114169_ok]
  decide +kernel
def t75126 : CertTree := (.branch false t114160 [(2,t114161),(3,t114162),(4,t114163),(8,t114164)])
theorem t75126_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,9,8,0,5,2] [] [] t75126 = true := by
  dsimp only [t75126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114160_ok,t114161_ok,t114162_ok,t114163_ok,t114164_ok]
  decide +kernel
def t75125 : CertTree := (.branch false t114155 [(2,t114156),(3,t114157),(6,t114158),(8,t114159)])
theorem t75125_ok : checkTreeNode 12 85 10 [3,1,0,0,9,6,0,8,0,5,2] [] [] t75125 = true := by
  dsimp only [t75125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114155_ok,t114156_ok,t114157_ok,t114158_ok,t114159_ok]
  decide +kernel
def t75124 : CertTree := (.branch false t114150 [(2,t114151),(4,t114152),(6,t114153),(8,t114154)])
theorem t75124_ok : checkTreeNode 12 85 10 [3,1,0,9,0,6,0,8,0,5,2] [] [] t75124 = true := by
  dsimp only [t75124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114150_ok,t114151_ok,t114152_ok,t114153_ok,t114154_ok]
  decide +kernel
def t75123 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t75123_ok : checkTreeNode 12 85 10 [3,1,9,0,0,6,0,8,0,5,2] [] [] t75123 = true := by
  decide +kernel
def t75122 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t75122_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,0,8,0,5,2] [9] [] t75122 = true := by
  decide +kernel
def t75121 : CertTree := (.conflictDup 5 7 8 10)
theorem t75121_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,8,0,9,5,2] [] [] t75121 = true := by
  decide +kernel
def t75120 : CertTree := (.branch false t114145 [(2,t114146),(3,t114147),(4,t114148),(8,t114149)])
theorem t75120_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,8,9,0,5,2] [] [] t75120 = true := by
  dsimp only [t75120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114145_ok,t114146_ok,t114147_ok,t114148_ok,t114149_ok]
  decide +kernel
def t75119 : CertTree := (.branch false t114140 [(2,t114141),(3,t114142),(7,t114143),(8,t114144)])
theorem t75119_ok : checkTreeNode 12 85 10 [3,1,0,0,9,6,8,0,0,5,2] [] [] t75119 = true := by
  dsimp only [t75119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114140_ok,t114141_ok,t114142_ok,t114143_ok,t114144_ok]
  decide +kernel
def t75118 : CertTree := (.branch false t114135 [(2,t114136),(4,t114137),(7,t114138),(8,t114139)])
theorem t75118_ok : checkTreeNode 12 85 10 [3,1,0,9,0,6,8,0,0,5,2] [] [] t75118 = true := by
  dsimp only [t75118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114135_ok,t114136_ok,t114137_ok,t114138_ok,t114139_ok]
  decide +kernel
def t75117 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t75117_ok : checkTreeNode 12 85 10 [3,1,9,0,0,6,8,0,0,5,2] [] [] t75117 = true := by
  decide +kernel
def t75116 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t75116_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,8,0,0,5,2] [9] [] t75116 = true := by
  decide +kernel
def t75115 : CertTree := (.conflictDup 4 6 8 10)
theorem t75115_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,0,9,5,2] [] [] t75115 = true := by
  decide +kernel
def t75114 : CertTree := (.branch false t114130 [(2,t114131),(3,t114132),(6,t114133),(8,t114134)])
theorem t75114_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,9,0,5,2] [] [] t75114 = true := by
  dsimp only [t75114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114130_ok,t114131_ok,t114132_ok,t114133_ok,t114134_ok]
  decide +kernel
def t75113 : CertTree := (.branch false t114125 [(2,t114126),(3,t114127),(7,t114128),(8,t114129)])
theorem t75113_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,9,0,0,5,2] [] [] t75113 = true := by
  dsimp only [t75113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114125_ok,t114126_ok,t114127_ok,t114128_ok,t114129_ok]
  decide +kernel
def t75112 : CertTree := (.branch false t114120 [(2,t114121),(6,t114122),(7,t114123),(8,t114124)])
theorem t75112_ok : checkTreeNode 12 85 10 [3,1,0,9,8,6,0,0,0,5,2] [] [] t75112 = true := by
  dsimp only [t75112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114120_ok,t114121_ok,t114122_ok,t114123_ok,t114124_ok]
  decide +kernel
def t75111 : CertTree := (.dual 10000 [(3333,p 0x1744739c2108),(6667,p 0x44739c2108)] [])
theorem t75111_ok : checkTreeNode 12 85 10 [3,1,9,0,8,6,0,0,0,5,2] [] [] t75111 = true := by
  decide +kernel
def t75110 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t75110_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,0,0,5,2] [9] [] t75110 = true := by
  decide +kernel
def t40399 : CertTree := (.dual 5 [(1,p 0xba2420e3cb24420c2104),(1,p 0x1544841c7962108),(1,p 0x84206962108)] [])
theorem t40399_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,6,0,0,5,2] [] [] t40399 = true := by
  decide +kernel
def t40398 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t40398_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,0,0,5,2] [8] [] t40398 = true := by
  decide +kernel
def t40397 : CertTree := (.branch false t75128 [(2,t75129),(3,t75130),(4,t75131),(6,t75132),(7,t75133)])
theorem t40397_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,0,8,5,2] [] [] t40397 = true := by
  dsimp only [t40397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75128_ok,t75129_ok,t75130_ok,t75131_ok,t75132_ok,t75133_ok]
  decide +kernel
def t40396 : CertTree := (.branch false t75122 [(2,t75123),(3,t75124),(4,t75125),(6,t75126),(8,t75127)])
theorem t40396_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,8,0,5,2] [] [] t40396 = true := by
  dsimp only [t40396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75122_ok,t75123_ok,t75124_ok,t75125_ok,t75126_ok,t75127_ok]
  decide +kernel
def t40395 : CertTree := (.branch false t75116 [(2,t75117),(3,t75118),(4,t75119),(7,t75120),(8,t75121)])
theorem t40395_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,8,0,0,5,2] [] [] t40395 = true := by
  dsimp only [t40395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75116_ok,t75117_ok,t75118_ok,t75119_ok,t75120_ok,t75121_ok]
  decide +kernel
def t40394 : CertTree := (.branch false t75110 [(2,t75111),(3,t75112),(6,t75113),(7,t75114),(8,t75115)])
theorem t40394_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,0,0,0,5,2] [] [] t40394 = true := by
  dsimp only [t40394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75110_ok,t75111_ok,t75112_ok,t75113_ok,t75114_ok,t75115_ok]
  decide +kernel
end Pure12L85
