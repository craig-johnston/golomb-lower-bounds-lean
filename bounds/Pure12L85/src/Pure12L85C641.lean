import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180102 : CertTree := (.conflictDup 5 7 7 9)
theorem t180102_ok : checkTreeNode 12 85 13 [2,1,0,5,9,6,12,8,10,7,4] [] [] t180102 = true := by
  decide +kernel
def t180101 : CertTree := (.conflictDup 2 4 8 10)
theorem t180101_ok : checkTreeNode 12 85 13 [2,1,12,5,9,6,0,8,10,7,4] [] [] t180101 = true := by
  decide +kernel
def t180100 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180100_ok : checkTreeNode 12 85 13 [2,1,0,5,9,6,0,8,10,7,4] [12] [] t180100 = true := by
  decide +kernel
def t180099 : CertTree := (.conflictDup 3 6 7 9)
theorem t180099_ok : checkTreeNode 12 85 13 [2,1,0,5,9,6,10,8,12,7,4] [] [] t180099 = true := by
  decide +kernel
def t180098 : CertTree := (.conflictDup 1 4 6 8)
theorem t180098_ok : checkTreeNode 12 85 13 [2,1,12,5,9,6,10,8,0,7,4] [] [] t180098 = true := by
  decide +kernel
def t180097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180097_ok : checkTreeNode 12 85 13 [2,1,0,5,9,6,10,8,0,7,4] [12] [] t180097 = true := by
  decide +kernel
def t180096 : CertTree := (.conflictDup 4 7 7 10)
theorem t180096_ok : checkTreeNode 12 85 13 [2,1,0,5,12,6,8,10,9,7,4] [] [] t180096 = true := by
  decide +kernel
def t180095 : CertTree := (.conflictDup 0 4 8 11)
theorem t180095_ok : checkTreeNode 12 85 13 [2,1,12,5,0,6,8,10,9,7,4] [] [] t180095 = true := by
  decide +kernel
def t180094 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180094_ok : checkTreeNode 12 85 13 [2,1,0,5,0,6,8,10,9,7,4] [12] [] t180094 = true := by
  decide +kernel
def t180093 : CertTree := (.conflictDup 5 8 8 11)
theorem t180093_ok : checkTreeNode 12 85 13 [2,1,0,5,10,6,8,9,12,7,4] [] [] t180093 = true := by
  decide +kernel
def t180092 : CertTree := (.conflictDup 2 4 6 8)
theorem t180092_ok : checkTreeNode 12 85 13 [2,1,12,5,10,6,8,9,0,7,4] [] [] t180092 = true := by
  decide +kernel
def t180091 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180091_ok : checkTreeNode 12 85 13 [2,1,0,5,10,6,8,9,0,7,4] [12] [] t180091 = true := by
  decide +kernel
def t180090 : CertTree := (.conflictDup 6 8 8 11)
theorem t180090_ok : checkTreeNode 12 85 13 [2,1,0,5,8,6,9,12,10,7,4] [] [] t180090 = true := by
  decide +kernel
def t180089 : CertTree := (.conflictDup 2 4 8 10)
theorem t180089_ok : checkTreeNode 12 85 13 [2,1,12,5,8,6,9,0,10,7,4] [] [] t180089 = true := by
  decide +kernel
def t180088 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180088_ok : checkTreeNode 12 85 13 [2,1,0,5,8,6,9,0,10,7,4] [12] [] t180088 = true := by
  decide +kernel
def t148341 : CertTree := (.branch false t180100 [(2,t180101),(6,t180102)])
theorem t148341_ok : checkTreeNode 12 85 12 [2,1,0,5,9,6,0,8,10,7,4] [] [] t148341 = true := by
  dsimp only [t148341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180100_ok,t180101_ok,t180102_ok]
  decide +kernel
def t148340 : CertTree := (.branch false t180097 [(2,t180098),(8,t180099)])
theorem t148340_ok : checkTreeNode 12 85 12 [2,1,0,5,9,6,10,8,0,7,4] [] [] t148340 = true := by
  dsimp only [t148340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180097_ok,t180098_ok,t180099_ok]
  decide +kernel
def t148339 : CertTree := (.branch false t180094 [(2,t180095),(4,t180096)])
theorem t148339_ok : checkTreeNode 12 85 12 [2,1,0,5,0,6,8,10,9,7,4] [] [] t148339 = true := by
  dsimp only [t148339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180094_ok,t180095_ok,t180096_ok]
  decide +kernel
def t148338 : CertTree := (.branch false t180091 [(2,t180092),(8,t180093)])
theorem t148338_ok : checkTreeNode 12 85 12 [2,1,0,5,10,6,8,9,0,7,4] [] [] t148338 = true := by
  dsimp only [t148338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180091_ok,t180092_ok,t180093_ok]
  decide +kernel
def t148337 : CertTree := (.branch false t180088 [(2,t180089),(7,t180090)])
theorem t148337_ok : checkTreeNode 12 85 12 [2,1,0,5,8,6,9,0,10,7,4] [] [] t148337 = true := by
  dsimp only [t148337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180088_ok,t180089_ok,t180090_ok]
  decide +kernel
def t148336 : CertTree := (.conflictDup 6 8 8 10)
theorem t148336_ok : checkTreeNode 12 85 12 [2,1,0,5,9,6,11,7,10,8,4] [] [] t148336 = true := by
  decide +kernel
def t148335 : CertTree := (.conflictDup 1 3 9 11)
theorem t148335_ok : checkTreeNode 12 85 12 [2,1,11,5,9,6,0,7,10,8,4] [] [] t148335 = true := by
  decide +kernel
def t148334 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148334_ok : checkTreeNode 12 85 12 [2,1,0,5,9,6,0,7,10,8,4] [11] [] t148334 = true := by
  decide +kernel
def t108681 : CertTree := (.conflictDup 6 8 8 11)
theorem t108681_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,10,9,8,7,4] [] [] t108681 = true := by
  decide +kernel
def t108680 : CertTree := (.conflictDup 3 5 8 10)
theorem t108680_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,0,9,8,7,4] [] [] t108680 = true := by
  decide +kernel
def t108679 : CertTree := (.conflictDup 1 3 9 11)
theorem t108679_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,0,9,8,7,4] [] [] t108679 = true := by
  decide +kernel
def t108678 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108678_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,0,9,8,7,4] [10] [] t108678 = true := by
  decide +kernel
def t108677 : CertTree := (.conflictDup 5 7 8 10)
theorem t108677_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,10,8,9,7,4] [] [] t108677 = true := by
  decide +kernel
def t108676 : CertTree := (.conflictDup 4 6 8 10)
theorem t108676_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,0,8,9,7,4] [] [] t108676 = true := by
  decide +kernel
def t108675 : CertTree := (.conflictDup 1 3 9 11)
theorem t108675_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,0,8,9,7,4] [] [] t108675 = true := by
  decide +kernel
def t108674 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108674_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,0,8,9,7,4] [10] [] t108674 = true := by
  decide +kernel
def t108673 : CertTree := (.conflictDup 6 8 8 10)
theorem t108673_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,9,8,10,7,4] [] [] t108673 = true := by
  decide +kernel
def t108672 : CertTree := (.conflictDup 3 5 5 7)
theorem t108672_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,9,8,0,7,4] [] [] t108672 = true := by
  decide +kernel
def t108671 : CertTree := (.conflictDup 1 3 9 11)
theorem t108671_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,9,8,0,7,4] [] [] t108671 = true := by
  decide +kernel
def t108670 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108670_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,9,8,0,7,4] [10] [] t108670 = true := by
  decide +kernel
def t108669 : CertTree := (.advance 9 11 t148341)
theorem t108669_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,0,8,10,7,4] [] [] t108669 = true := by
  dsimp only [t108669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148341_ok]
  decide +kernel
def t108668 : CertTree := (.advance 9 11 t148340)
theorem t108668_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,10,8,0,7,4] [] [] t108668 = true := by
  dsimp only [t108668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148340_ok]
  decide +kernel
def t108667 : CertTree := (.conflictDup 1 3 9 11)
theorem t108667_ok : checkTreeNode 12 85 11 [2,1,10,5,9,6,0,8,0,7,4] [] [] t108667 = true := by
  decide +kernel
def t108666 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t108666_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,0,8,0,7,4] [10] [] t108666 = true := by
  decide +kernel
def t108665 : CertTree := (.advance 9 11 t148339)
theorem t108665_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,8,10,9,7,4] [] [] t108665 = true := by
  dsimp only [t108665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148339_ok]
  decide +kernel
def t108664 : CertTree := (.conflictDup 4 6 8 10)
theorem t108664_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,8,0,9,7,4] [] [] t108664 = true := by
  decide +kernel
def t108663 : CertTree := (.conflictDup 1 3 9 11)
theorem t108663_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,8,0,9,7,4] [] [] t108663 = true := by
  decide +kernel
def t108662 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108662_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,8,0,9,7,4] [10] [] t108662 = true := by
  decide +kernel
def t108661 : CertTree := (.conflictDup 6 8 8 10)
theorem t108661_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,8,9,10,7,4] [] [] t108661 = true := by
  decide +kernel
def t108660 : CertTree := (.advance 9 11 t148338)
theorem t108660_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,8,9,0,7,4] [] [] t108660 = true := by
  dsimp only [t108660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148338_ok]
  decide +kernel
def t108659 : CertTree := (.conflictDup 1 3 9 11)
theorem t108659_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,8,9,0,7,4] [] [] t108659 = true := by
  decide +kernel
def t108658 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108658_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,8,9,0,7,4] [10] [] t108658 = true := by
  decide +kernel
def t108657 : CertTree := (.conflictDup 3 6 7 9)
theorem t108657_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,0,10,9,7,4] [] [] t108657 = true := by
  decide +kernel
def t108656 : CertTree := (.conflictDup 5 7 8 10)
theorem t108656_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,10,0,9,7,4] [] [] t108656 = true := by
  decide +kernel
def t108655 : CertTree := (.conflictDup 1 3 9 11)
theorem t108655_ok : checkTreeNode 12 85 11 [2,1,10,5,8,6,0,0,9,7,4] [] [] t108655 = true := by
  decide +kernel
def t108654 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108654_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,0,0,9,7,4] [10] [] t108654 = true := by
  decide +kernel
def t108653 : CertTree := (.conflictDup 3 6 7 9)
theorem t108653_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,0,9,10,7,4] [] [] t108653 = true := by
  decide +kernel
def t108652 : CertTree := (.conflictDup 3 6 6 8)
theorem t108652_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,10,9,0,7,4] [] [] t108652 = true := by
  decide +kernel
def t108651 : CertTree := (.conflictDup 1 3 9 11)
theorem t108651_ok : checkTreeNode 12 85 11 [2,1,10,5,8,6,0,9,0,7,4] [] [] t108651 = true := by
  decide +kernel
def t108650 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t108650_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,0,9,0,7,4] [10] [] t108650 = true := by
  decide +kernel
def t108649 : CertTree := (.advance 9 11 t148337)
theorem t108649_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,9,0,10,7,4] [] [] t108649 = true := by
  dsimp only [t108649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148337_ok]
  decide +kernel
def t108648 : CertTree := (.conflictDup 3 6 6 8)
theorem t108648_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,9,10,0,7,4] [] [] t108648 = true := by
  decide +kernel
def t108647 : CertTree := (.conflictDup 1 3 9 11)
theorem t108647_ok : checkTreeNode 12 85 11 [2,1,10,5,8,6,9,0,0,7,4] [] [] t108647 = true := by
  decide +kernel
def t108646 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t108646_ok : checkTreeNode 12 85 11 [2,1,0,5,8,6,9,0,0,7,4] [10] [] t108646 = true := by
  decide +kernel
def t108645 : CertTree := (.conflictDup 6 8 8 11)
theorem t108645_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,10,9,7,8,4] [] [] t108645 = true := by
  decide +kernel
def t108644 : CertTree := (.conflictDup 3 5 8 10)
theorem t108644_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,0,9,7,8,4] [] [] t108644 = true := by
  decide +kernel
def t108643 : CertTree := (.conflictDup 2 4 8 10)
theorem t108643_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,0,9,7,8,4] [] [] t108643 = true := by
  decide +kernel
def t108642 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108642_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,0,9,7,8,4] [10] [] t108642 = true := by
  decide +kernel
def t108641 : CertTree := (.conflictDup 5 7 8 10)
theorem t108641_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,10,8,7,9,4] [] [] t108641 = true := by
  decide +kernel
def t108640 : CertTree := (.conflictDup 4 6 8 10)
theorem t108640_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,0,8,7,9,4] [] [] t108640 = true := by
  decide +kernel
def t108639 : CertTree := (.conflictDup 0 3 9 11)
theorem t108639_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,0,8,7,9,4] [] [] t108639 = true := by
  decide +kernel
def t108638 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108638_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,0,8,7,9,4] [10] [] t108638 = true := by
  decide +kernel
def t108637 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t108637_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,8,10,7,9,4] [] [] t108637 = true := by
  decide +kernel
def t108636 : CertTree := (.conflictDup 4 6 8 10)
theorem t108636_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,8,0,7,9,4] [] [] t108636 = true := by
  decide +kernel
def t108635 : CertTree := (.conflictDup 0 3 9 11)
theorem t108635_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,8,0,7,9,4] [] [] t108635 = true := by
  decide +kernel
def t108634 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108634_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,8,0,7,9,4] [10] [] t108634 = true := by
  decide +kernel
def t108633 : CertTree := (.conflictDup 6 8 8 10)
theorem t108633_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,10,7,9,8,4] [] [] t108633 = true := by
  decide +kernel
def t108632 : CertTree := (.conflictDup 3 6 8 11)
theorem t108632_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,0,7,9,8,4] [] [] t108632 = true := by
  decide +kernel
def t108631 : CertTree := (.conflictDup 1 4 7 9)
theorem t108631_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,0,7,9,8,4] [] [] t108631 = true := by
  decide +kernel
def t108630 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108630_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,0,7,9,8,4] [10] [] t108630 = true := by
  decide +kernel
def t108629 : CertTree := (.conflictDup 5 8 8 11)
theorem t108629_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,9,7,10,8,4] [] [] t108629 = true := by
  decide +kernel
def t108628 : CertTree := (.conflictDup 4 6 6 8)
theorem t108628_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,9,7,0,8,4] [] [] t108628 = true := by
  decide +kernel
def t108627 : CertTree := (.conflictDup 1 4 6 8)
theorem t108627_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,9,7,0,8,4] [] [] t108627 = true := by
  decide +kernel
def t108626 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108626_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,9,7,0,8,4] [10] [] t108626 = true := by
  decide +kernel
def t108625 : CertTree := (.branch false t148334 [(2,t148335),(6,t148336)])
theorem t108625_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,0,7,10,8,4] [] [] t108625 = true := by
  dsimp only [t108625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148334_ok,t148335_ok,t148336_ok]
  decide +kernel
def t108624 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t108624_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,10,7,0,8,4] [] [] t108624 = true := by
  decide +kernel
def t108623 : CertTree := (.conflictDup 2 4 4 6)
theorem t108623_ok : checkTreeNode 12 85 11 [2,1,10,5,9,6,0,7,0,8,4] [] [] t108623 = true := by
  decide +kernel
def t108622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t108622_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,0,7,0,8,4] [10] [] t108622 = true := by
  decide +kernel
def t108621 : CertTree := (.conflictDup 6 8 8 10)
theorem t108621_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,10,7,8,9,4] [] [] t108621 = true := by
  decide +kernel
def t108620 : CertTree := (.conflictDup 3 6 8 11)
theorem t108620_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,0,7,8,9,4] [] [] t108620 = true := by
  decide +kernel
def t108619 : CertTree := (.conflictDup 0 3 9 11)
theorem t108619_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,0,7,8,9,4] [] [] t108619 = true := by
  decide +kernel
def t108618 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108618_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,0,7,8,9,4] [10] [] t108618 = true := by
  decide +kernel
def t108617 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t108617_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,8,7,10,9,4] [] [] t108617 = true := by
  decide +kernel
def t108616 : CertTree := (.conflictDup 3 5 6 8)
theorem t108616_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,8,7,0,9,4] [] [] t108616 = true := by
  decide +kernel
def t108615 : CertTree := (.conflictDup 0 3 9 11)
theorem t108615_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,8,7,0,9,4] [] [] t108615 = true := by
  decide +kernel
def t108614 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108614_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,8,7,0,9,4] [10] [] t108614 = true := by
  decide +kernel
def t108613 : CertTree := (.conflictDup 6 8 8 10)
theorem t108613_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,7,10,9,8,4] [] [] t108613 = true := by
  decide +kernel
def t108612 : CertTree := (.conflictDup 3 6 8 11)
theorem t108612_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,7,0,9,8,4] [] [] t108612 = true := by
  decide +kernel
def t108611 : CertTree := (.conflictDup 0 3 5 7)
theorem t108611_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,7,0,9,8,4] [] [] t108611 = true := by
  decide +kernel
def t108610 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108610_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,7,0,9,8,4] [10] [] t108610 = true := by
  decide +kernel
def t108609 : CertTree := (.conflictDup 5 8 8 11)
theorem t108609_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,7,9,10,8,4] [] [] t108609 = true := by
  decide +kernel
def t108608 : CertTree := (.conflictDup 4 6 6 8)
theorem t108608_ok : checkTreeNode 12 85 11 [2,1,0,5,10,6,7,9,0,8,4] [] [] t108608 = true := by
  decide +kernel
def t108607 : CertTree := (.conflictDup 1 4 6 8)
theorem t108607_ok : checkTreeNode 12 85 11 [2,1,10,5,0,6,7,9,0,8,4] [] [] t108607 = true := by
  decide +kernel
def t108606 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108606_ok : checkTreeNode 12 85 11 [2,1,0,5,0,6,7,9,0,8,4] [10] [] t108606 = true := by
  decide +kernel
def t108605 : CertTree := (.conflictDup 4 7 8 11)
theorem t108605_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,7,0,10,8,4] [] [] t108605 = true := by
  decide +kernel
def t108604 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t108604_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,7,10,0,8,4] [] [] t108604 = true := by
  decide +kernel
def t108603 : CertTree := (.conflictDup 0 3 5 7)
theorem t108603_ok : checkTreeNode 12 85 11 [2,1,10,5,9,6,7,0,0,8,4] [] [] t108603 = true := by
  decide +kernel
def t108602 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t108602_ok : checkTreeNode 12 85 11 [2,1,0,5,9,6,7,0,0,8,4] [10] [] t108602 = true := by
  decide +kernel
def t70606 : CertTree := (.branch false t108678 [(2,t108679),(4,t108680),(6,t108681)])
theorem t70606_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,9,8,7,4] [] [] t70606 = true := by
  dsimp only [t70606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108678_ok,t108679_ok,t108680_ok,t108681_ok]
  decide +kernel
def t70605 : CertTree := (.conflictDup 5 7 8 10)
theorem t70605_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,9,0,8,7,4] [] [] t70605 = true := by
  decide +kernel
def t70604 : CertTree := (.conflictDup 4 6 8 10)
theorem t70604_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,0,0,8,7,4] [] [] t70604 = true := by
  decide +kernel
def t70603 : CertTree := (.conflictDup 1 4 8 10)
theorem t70603_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,0,0,8,7,4] [] [] t70603 = true := by
  decide +kernel
def t70602 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70602_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,0,8,7,4] [9] [] t70602 = true := by
  decide +kernel
def t70601 : CertTree := (.branch false t108674 [(2,t108675),(4,t108676),(6,t108677)])
theorem t70601_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,8,9,7,4] [] [] t70601 = true := by
  dsimp only [t70601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108674_ok,t108675_ok,t108676_ok,t108677_ok]
  decide +kernel
def t70600 : CertTree := (.branch false t108670 [(2,t108671),(4,t108672),(8,t108673)])
theorem t70600_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,9,8,0,7,4] [] [] t70600 = true := by
  dsimp only [t70600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108670_ok,t108671_ok,t108672_ok,t108673_ok]
  decide +kernel
def t70599 : CertTree := (.branch false t108666 [(2,t108667),(6,t108668),(8,t108669)])
theorem t70599_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,0,8,0,7,4] [] [] t70599 = true := by
  dsimp only [t70599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108666_ok,t108667_ok,t108668_ok,t108669_ok]
  decide +kernel
def t70598 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t70598_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,0,8,0,7,4] [] [] t70598 = true := by
  decide +kernel
def t70597 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70597_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,8,0,7,4] [9] [] t70597 = true := by
  decide +kernel
def t70596 : CertTree := (.branch false t108662 [(2,t108663),(4,t108664),(7,t108665)])
theorem t70596_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,0,9,7,4] [] [] t70596 = true := by
  dsimp only [t70596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108662_ok,t108663_ok,t108664_ok,t108665_ok]
  decide +kernel
def t70595 : CertTree := (.branch false t108658 [(2,t108659),(4,t108660),(8,t108661)])
theorem t70595_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,9,0,7,4] [] [] t70595 = true := by
  dsimp only [t70595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108658_ok,t108659_ok,t108660_ok,t108661_ok]
  decide +kernel
def t70594 : CertTree := (.conflictDup 3 5 5 7)
theorem t70594_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,8,0,0,7,4] [] [] t70594 = true := by
  decide +kernel
def t70593 : CertTree := (.conflictDup 2 4 5 7)
theorem t70593_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,8,0,0,7,4] [] [] t70593 = true := by
  decide +kernel
def t70592 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70592_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,0,0,7,4] [9] [] t70592 = true := by
  decide +kernel
def t70591 : CertTree := (.branch false t108654 [(2,t108655),(6,t108656),(7,t108657)])
theorem t70591_ok : checkTreeNode 12 85 10 [2,1,0,5,8,6,0,0,9,7,4] [] [] t70591 = true := by
  dsimp only [t70591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108654_ok,t108655_ok,t108656_ok,t108657_ok]
  decide +kernel
def t70590 : CertTree := (.branch false t108650 [(2,t108651),(6,t108652),(8,t108653)])
theorem t70590_ok : checkTreeNode 12 85 10 [2,1,0,5,8,6,0,9,0,7,4] [] [] t70590 = true := by
  dsimp only [t70590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108650_ok,t108651_ok,t108652_ok,t108653_ok]
  decide +kernel
def t70589 : CertTree := (.branch false t108646 [(2,t108647),(7,t108648),(8,t108649)])
theorem t70589_ok : checkTreeNode 12 85 10 [2,1,0,5,8,6,9,0,0,7,4] [] [] t70589 = true := by
  dsimp only [t70589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108646_ok,t108647_ok,t108648_ok,t108649_ok]
  decide +kernel
def t70588 : CertTree := (.conflictDup 2 4 4 6)
theorem t70588_ok : checkTreeNode 12 85 10 [2,1,9,5,8,6,0,0,0,7,4] [] [] t70588 = true := by
  decide +kernel
def t70587 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t70587_ok : checkTreeNode 12 85 10 [2,1,0,5,8,6,0,0,0,7,4] [9] [] t70587 = true := by
  decide +kernel
def t70586 : CertTree := (.branch false t108642 [(2,t108643),(4,t108644),(6,t108645)])
theorem t70586_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,9,7,8,4] [] [] t70586 = true := by
  dsimp only [t70586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108642_ok,t108643_ok,t108644_ok,t108645_ok]
  decide +kernel
def t70585 : CertTree := (.conflictDup 5 7 8 10)
theorem t70585_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,9,0,7,8,4] [] [] t70585 = true := by
  decide +kernel
def t70584 : CertTree := (.conflictDup 4 6 8 10)
theorem t70584_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,0,0,7,8,4] [] [] t70584 = true := by
  decide +kernel
def t70583 : CertTree := (.conflictDup 0 3 9 11)
theorem t70583_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,0,0,7,8,4] [] [] t70583 = true := by
  decide +kernel
def t70582 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70582_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,0,7,8,4] [9] [] t70582 = true := by
  decide +kernel
def t70581 : CertTree := (.branch false t108638 [(2,t108639),(4,t108640),(6,t108641)])
theorem t70581_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,8,7,9,4] [] [] t70581 = true := by
  dsimp only [t70581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108638_ok,t108639_ok,t108640_ok,t108641_ok]
  decide +kernel
def t70580 : CertTree := (.conflictDup 5 7 7 9)
theorem t70580_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,9,8,7,0,4] [] [] t70580 = true := by
  decide +kernel
def t70579 : CertTree := (.conflictDup 4 6 7 9)
theorem t70579_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,0,8,7,0,4] [] [] t70579 = true := by
  decide +kernel
def t70578 : CertTree := (.conflictDup 1 4 7 9)
theorem t70578_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,0,8,7,0,4] [] [] t70578 = true := by
  decide +kernel
def t70577 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t70577_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,8,7,0,4] [9] [] t70577 = true := by
  decide +kernel
def t70576 : CertTree := (.branch false t108634 [(2,t108635),(4,t108636),(7,t108637)])
theorem t70576_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,0,7,9,4] [] [] t70576 = true := by
  dsimp only [t70576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108634_ok,t108635_ok,t108636_ok,t108637_ok]
  decide +kernel
def t70575 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t70575_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,9,7,0,4] [] [] t70575 = true := by
  decide +kernel
def t70574 : CertTree := (.conflictDup 3 5 5 7)
theorem t70574_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,8,0,7,0,4] [] [] t70574 = true := by
  decide +kernel
def t70573 : CertTree := (.conflictDup 2 4 5 7)
theorem t70573_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,8,0,7,0,4] [] [] t70573 = true := by
  decide +kernel
def t70572 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70572_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,0,7,0,4] [9] [] t70572 = true := by
  decide +kernel
def t70571 : CertTree := (.conflictDup 3 5 9 11)
theorem t70571_ok : checkTreeNode 12 85 10 [2,1,0,5,8,6,0,0,7,9,4] [] [] t70571 = true := by
  decide +kernel
def t70570 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t70570_ok : checkTreeNode 12 85 10 [2,1,0,5,8,6,0,9,7,0,4] [] [] t70570 = true := by
  decide +kernel
def t70569 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t70569_ok : checkTreeNode 12 85 10 [2,1,0,5,8,6,9,0,7,0,4] [] [] t70569 = true := by
  decide +kernel
def t70568 : CertTree := (.conflictDup 2 4 4 6)
theorem t70568_ok : checkTreeNode 12 85 10 [2,1,9,5,8,6,0,0,7,0,4] [] [] t70568 = true := by
  decide +kernel
def t70567 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t70567_ok : checkTreeNode 12 85 10 [2,1,0,5,8,6,0,0,7,0,4] [9] [] t70567 = true := by
  decide +kernel
def t70566 : CertTree := (.branch false t108630 [(2,t108631),(4,t108632),(6,t108633)])
theorem t70566_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,7,9,8,4] [] [] t70566 = true := by
  dsimp only [t70566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108630_ok,t108631_ok,t108632_ok,t108633_ok]
  decide +kernel
def t70565 : CertTree := (.branch false t108626 [(2,t108627),(4,t108628),(8,t108629)])
theorem t70565_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,9,7,0,8,4] [] [] t70565 = true := by
  dsimp only [t70565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108626_ok,t108627_ok,t108628_ok,t108629_ok]
  decide +kernel
def t70564 : CertTree := (.branch false t108622 [(2,t108623),(6,t108624),(8,t108625)])
theorem t70564_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,0,7,0,8,4] [] [] t70564 = true := by
  dsimp only [t70564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108622_ok,t108623_ok,t108624_ok,t108625_ok]
  decide +kernel
def t70563 : CertTree := (.conflictDup 0 3 9 11)
theorem t70563_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,0,7,0,8,4] [] [] t70563 = true := by
  decide +kernel
def t70562 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70562_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,7,0,8,4] [9] [] t70562 = true := by
  decide +kernel
def t70561 : CertTree := (.branch false t108618 [(2,t108619),(4,t108620),(6,t108621)])
theorem t70561_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,7,8,9,4] [] [] t70561 = true := by
  dsimp only [t70561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108618_ok,t108619_ok,t108620_ok,t108621_ok]
  decide +kernel
def t70560 : CertTree := (.conflictDup 5 7 7 9)
theorem t70560_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,9,7,8,0,4] [] [] t70560 = true := by
  decide +kernel
def t70559 : CertTree := (.conflictDup 4 6 7 9)
theorem t70559_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,0,7,8,0,4] [] [] t70559 = true := by
  decide +kernel
def t70558 : CertTree := (.conflictDup 1 4 7 9)
theorem t70558_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,0,7,8,0,4] [] [] t70558 = true := by
  decide +kernel
def t70557 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t70557_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,0,7,8,0,4] [9] [] t70557 = true := by
  decide +kernel
def t70556 : CertTree := (.branch false t108614 [(2,t108615),(4,t108616),(8,t108617)])
theorem t70556_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,7,0,9,4] [] [] t70556 = true := by
  dsimp only [t70556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108614_ok,t108615_ok,t108616_ok,t108617_ok]
  decide +kernel
def t70555 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70555_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,7,9,0,4] [] [] t70555 = true := by
  decide +kernel
def t70554 : CertTree := (.conflictDup 4 6 6 8)
theorem t70554_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,8,7,0,0,4] [] [] t70554 = true := by
  decide +kernel
def t70553 : CertTree := (.conflictDup 1 4 6 8)
theorem t70553_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,8,7,0,0,4] [] [] t70553 = true := by
  decide +kernel
def t70552 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t70552_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,8,7,0,0,4] [9] [] t70552 = true := by
  decide +kernel
def t70551 : CertTree := (.branch false t108610 [(2,t108611),(4,t108612),(7,t108613)])
theorem t70551_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,0,9,8,4] [] [] t70551 = true := by
  dsimp only [t70551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108610_ok,t108611_ok,t108612_ok,t108613_ok]
  decide +kernel
def t70550 : CertTree := (.branch false t108606 [(2,t108607),(4,t108608),(8,t108609)])
theorem t70550_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,9,0,8,4] [] [] t70550 = true := by
  dsimp only [t70550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108606_ok,t108607_ok,t108608_ok,t108609_ok]
  decide +kernel
def t70549 : CertTree := (.branch false t108602 [(2,t108603),(7,t108604),(8,t108605)])
theorem t70549_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,7,0,0,8,4] [] [] t70549 = true := by
  dsimp only [t70549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108602_ok,t108603_ok,t108604_ok,t108605_ok]
  decide +kernel
def t70548 : CertTree := (.conflictDup 0 3 9 11)
theorem t70548_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,7,0,0,8,4] [] [] t70548 = true := by
  decide +kernel
def t70547 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70547_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,0,0,8,4] [9] [] t70547 = true := by
  decide +kernel
def t70546 : CertTree := (.conflictDup 5 7 9 11)
theorem t70546_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,0,8,9,4] [] [] t70546 = true := by
  decide +kernel
def t70545 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t70545_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,9,8,0,4] [] [] t70545 = true := by
  decide +kernel
def t70544 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2),(3462,p 0x5294)] [])
theorem t70544_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,7,0,8,0,4] [] [] t70544 = true := by
  decide +kernel
def t70543 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t70543_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,7,0,8,0,4] [] [] t70543 = true := by
  decide +kernel
def t70542 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70542_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,0,8,0,4] [9] [] t70542 = true := by
  decide +kernel
def t70541 : CertTree := (.conflictDup 5 7 9 11)
theorem t70541_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,8,0,9,4] [] [] t70541 = true := by
  decide +kernel
def t70540 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70540_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,8,9,0,4] [] [] t70540 = true := by
  decide +kernel
def t70539 : CertTree := (.conflictDup 4 6 6 8)
theorem t70539_ok : checkTreeNode 12 85 10 [2,1,0,5,9,6,7,8,0,0,4] [] [] t70539 = true := by
  decide +kernel
def t70538 : CertTree := (.conflictDup 1 4 6 8)
theorem t70538_ok : checkTreeNode 12 85 10 [2,1,9,5,0,6,7,8,0,0,4] [] [] t70538 = true := by
  decide +kernel
def t70537 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t70537_ok : checkTreeNode 12 85 10 [2,1,0,5,0,6,7,8,0,0,4] [9] [] t70537 = true := by
  decide +kernel
def t37965 : CertTree := (.branch false t70602 [(2,t70603),(4,t70604),(6,t70605),(7,t70606)])
theorem t37965_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,0,8,7,4] [] [] t37965 = true := by
  dsimp only [t37965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70602_ok,t70603_ok,t70604_ok,t70605_ok,t70606_ok]
  decide +kernel
def t37964 : CertTree := (.branch false t70597 [(2,t70598),(4,t70599),(6,t70600),(8,t70601)])
theorem t37964_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,8,0,7,4] [] [] t37964 = true := by
  dsimp only [t37964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70597_ok,t70598_ok,t70599_ok,t70600_ok,t70601_ok]
  decide +kernel
def t37963 : CertTree := (.branch false t70592 [(2,t70593),(4,t70594),(7,t70595),(8,t70596)])
theorem t37963_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,8,0,0,7,4] [] [] t37963 = true := by
  dsimp only [t37963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70592_ok,t70593_ok,t70594_ok,t70595_ok,t70596_ok]
  decide +kernel
def t37962 : CertTree := (.branch false t70587 [(2,t70588),(6,t70589),(7,t70590),(8,t70591)])
theorem t37962_ok : checkTreeNode 12 85 9 [2,1,0,5,8,6,0,0,0,7,4] [] [] t37962 = true := by
  dsimp only [t37962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70587_ok,t70588_ok,t70589_ok,t70590_ok,t70591_ok]
  decide +kernel
def t37961 : CertTree := (.conflictDup 0 3 9 11)
theorem t37961_ok : checkTreeNode 12 85 9 [2,1,8,5,0,6,0,0,0,7,4] [] [] t37961 = true := by
  decide +kernel
def t37960 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37960_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,0,0,7,4] [8] [] t37960 = true := by
  decide +kernel
def t37959 : CertTree := (.branch false t70582 [(2,t70583),(4,t70584),(6,t70585),(7,t70586)])
theorem t37959_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,0,7,8,4] [] [] t37959 = true := by
  dsimp only [t37959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70582_ok,t70583_ok,t70584_ok,t70585_ok,t70586_ok]
  decide +kernel
def t37958 : CertTree := (.branch false t70577 [(2,t70578),(4,t70579),(6,t70580),(9,t70581)])
theorem t37958_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,8,7,0,4] [] [] t37958 = true := by
  dsimp only [t37958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70577_ok,t70578_ok,t70579_ok,t70580_ok,t70581_ok]
  decide +kernel
def t37957 : CertTree := (.branch false t70572 [(2,t70573),(4,t70574),(7,t70575),(9,t70576)])
theorem t37957_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,8,0,7,0,4] [] [] t37957 = true := by
  dsimp only [t37957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70572_ok,t70573_ok,t70574_ok,t70575_ok,t70576_ok]
  decide +kernel
def t37956 : CertTree := (.branch false t70567 [(2,t70568),(6,t70569),(7,t70570),(9,t70571)])
theorem t37956_ok : checkTreeNode 12 85 9 [2,1,0,5,8,6,0,0,7,0,4] [] [] t37956 = true := by
  dsimp only [t37956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70567_ok,t70568_ok,t70569_ok,t70570_ok,t70571_ok]
  decide +kernel
def t37955 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t37955_ok : checkTreeNode 12 85 9 [2,1,8,5,0,6,0,0,7,0,4] [] [] t37955 = true := by
  decide +kernel
def t37954 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t37954_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,0,7,0,4] [8] [] t37954 = true := by
  decide +kernel
def t37953 : CertTree := (.branch false t70562 [(2,t70563),(4,t70564),(6,t70565),(8,t70566)])
theorem t37953_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,7,0,8,4] [] [] t37953 = true := by
  dsimp only [t37953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70562_ok,t70563_ok,t70564_ok,t70565_ok,t70566_ok]
  decide +kernel
def t37952 : CertTree := (.branch false t70557 [(2,t70558),(4,t70559),(6,t70560),(9,t70561)])
theorem t37952_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,7,8,0,4] [] [] t37952 = true := by
  dsimp only [t37952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70557_ok,t70558_ok,t70559_ok,t70560_ok,t70561_ok]
  decide +kernel
def t37951 : CertTree := (.branch false t70552 [(2,t70553),(4,t70554),(8,t70555),(9,t70556)])
theorem t37951_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,8,7,0,0,4] [] [] t37951 = true := by
  dsimp only [t37951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70552_ok,t70553_ok,t70554_ok,t70555_ok,t70556_ok]
  decide +kernel
def t37950 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t37950_ok : checkTreeNode 12 85 9 [2,1,0,5,8,6,0,7,0,0,4] [] [] t37950 = true := by
  decide +kernel
def t37949 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t37949_ok : checkTreeNode 12 85 9 [2,1,8,5,0,6,0,7,0,0,4] [] [] t37949 = true := by
  decide +kernel
def t37948 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t37948_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,0,7,0,0,4] [8] [] t37948 = true := by
  decide +kernel
def t37947 : CertTree := (.branch false t70547 [(2,t70548),(4,t70549),(7,t70550),(8,t70551)])
theorem t37947_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,7,0,0,8,4] [] [] t37947 = true := by
  dsimp only [t37947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70547_ok,t70548_ok,t70549_ok,t70550_ok,t70551_ok]
  decide +kernel
def t37946 : CertTree := (.branch false t70542 [(2,t70543),(4,t70544),(7,t70545),(9,t70546)])
theorem t37946_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,7,0,8,0,4] [] [] t37946 = true := by
  dsimp only [t37946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70542_ok,t70543_ok,t70544_ok,t70545_ok,t70546_ok]
  decide +kernel
def t37945 : CertTree := (.branch false t70537 [(2,t70538),(4,t70539),(8,t70540),(9,t70541)])
theorem t37945_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,7,8,0,0,4] [] [] t37945 = true := by
  dsimp only [t37945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70537_ok,t70538_ok,t70539_ok,t70540_ok,t70541_ok]
  decide +kernel
def t37944 : CertTree := (.conflictDup 3 5 5 7)
theorem t37944_ok : checkTreeNode 12 85 9 [2,1,0,5,8,6,7,0,0,0,4] [] [] t37944 = true := by
  decide +kernel
def t37943 : CertTree := (.conflictDup 2 4 5 7)
theorem t37943_ok : checkTreeNode 12 85 9 [2,1,8,5,0,6,7,0,0,0,4] [] [] t37943 = true := by
  decide +kernel
def t37942 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t37942_ok : checkTreeNode 12 85 9 [2,1,0,5,0,6,7,0,0,0,4] [8] [] t37942 = true := by
  decide +kernel
def t19056 : CertTree := (.branch false t37960 [(2,t37961),(4,t37962),(6,t37963),(7,t37964),(8,t37965)])
theorem t19056_ok : checkTreeNode 12 85 8 [2,1,0,5,0,6,0,0,0,7,4] [] [] t19056 = true := by
  dsimp only [t19056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37960_ok,t37961_ok,t37962_ok,t37963_ok,t37964_ok,t37965_ok]
  decide +kernel
def t19055 : CertTree := (.branch false t37954 [(2,t37955),(4,t37956),(6,t37957),(7,t37958),(9,t37959)])
theorem t19055_ok : checkTreeNode 12 85 8 [2,1,0,5,0,6,0,0,7,0,4] [] [] t19055 = true := by
  dsimp only [t19055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37954_ok,t37955_ok,t37956_ok,t37957_ok,t37958_ok,t37959_ok]
  decide +kernel
def t19054 : CertTree := (.branch false t37948 [(2,t37949),(4,t37950),(6,t37951),(8,t37952),(9,t37953)])
theorem t19054_ok : checkTreeNode 12 85 8 [2,1,0,5,0,6,0,7,0,0,4] [] [] t19054 = true := by
  dsimp only [t19054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37948_ok,t37949_ok,t37950_ok,t37951_ok,t37952_ok,t37953_ok]
  decide +kernel
def t19053 : CertTree := (.branch false t37942 [(2,t37943),(4,t37944),(7,t37945),(8,t37946),(9,t37947)])
theorem t19053_ok : checkTreeNode 12 85 8 [2,1,0,5,0,6,7,0,0,0,4] [] [] t19053 = true := by
  dsimp only [t19053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37942_ok,t37943_ok,t37944_ok,t37945_ok,t37946_ok,t37947_ok]
  decide +kernel
def t19052 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0x2e9a239ce),(1666,p 0x2a4a52)] [])
theorem t19052_ok : checkTreeNode 12 85 8 [2,1,0,5,7,6,0,0,0,0,4] [] [] t19052 = true := by
  decide +kernel
def t19051 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t19051_ok : checkTreeNode 12 85 8 [2,1,7,5,0,6,0,0,0,0,4] [] [] t19051 = true := by
  decide +kernel
def t19050 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19050_ok : checkTreeNode 12 85 8 [2,1,0,5,0,6,0,0,0,0,4] [7] [] t19050 = true := by
  decide +kernel
def t8847 : CertTree := (.branch false t19050 [(2,t19051),(4,t19052),(6,t19053),(7,t19054),(8,t19055),(9,t19056)])
theorem t8847_ok : checkTreeNode 12 85 7 [2,1,0,5,0,6,0,0,0,0,4] [] [] t8847 = true := by
  dsimp only [t8847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19050_ok,t19051_ok,t19052_ok,t19053_ok,t19054_ok,t19055_ok,t19056_ok]
  decide +kernel
end Pure12L85
