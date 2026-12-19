import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t179752 : CertTree := (.conflictDup 5 7 8 10)
theorem t179752_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,9,5,12,4,6] [] [] t179752 = true := by
  decide +kernel
def t179751 : CertTree := (.conflictDup 1 4 4 7)
theorem t179751_ok : checkTreeNode 12 85 13 [2,1,12,11,8,7,9,5,0,4,6] [] [] t179751 = true := by
  decide +kernel
def t179750 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179750_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,9,5,0,4,6] [12] [] t179750 = true := by
  decide +kernel
def t179749 : CertTree := (.conflictDup 6 8 8 10)
theorem t179749_ok : checkTreeNode 12 85 13 [2,1,0,9,8,7,11,5,12,4,6] [] [] t179749 = true := by
  decide +kernel
def t179748 : CertTree := (.conflictDup 0 3 4 6)
theorem t179748_ok : checkTreeNode 12 85 13 [2,1,12,9,8,7,11,5,0,4,6] [] [] t179748 = true := by
  decide +kernel
def t179747 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179747_ok : checkTreeNode 12 85 13 [2,1,0,9,8,7,11,5,0,4,6] [12] [] t179747 = true := by
  decide +kernel
def t179746 : CertTree := (.conflictDup 5 7 8 10)
theorem t179746_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,9,5,12,4,6] [] [] t179746 = true := by
  decide +kernel
def t179745 : CertTree := (.conflictDup 1 4 5 8)
theorem t179745_ok : checkTreeNode 12 85 13 [2,1,12,8,11,7,9,5,0,4,6] [] [] t179745 = true := by
  decide +kernel
def t179744 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179744_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,9,5,0,4,6] [12] [] t179744 = true := by
  decide +kernel
def t179743 : CertTree := (.conflictDup 5 8 8 11)
theorem t179743_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,9,5,12,4,6] [] [] t179743 = true := by
  decide +kernel
def t179742 : CertTree := (.conflictDup 1 4 4 7)
theorem t179742_ok : checkTreeNode 12 85 13 [2,1,12,11,7,8,9,5,0,4,6] [] [] t179742 = true := by
  decide +kernel
def t179741 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179741_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,9,5,0,4,6] [12] [] t179741 = true := by
  decide +kernel
def t179740 : CertTree := (.conflictDup 5 8 8 11)
theorem t179740_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,9,5,12,4,6] [] [] t179740 = true := by
  decide +kernel
def t179739 : CertTree := (.conflictDup 0 4 5 8)
theorem t179739_ok : checkTreeNode 12 85 13 [2,1,12,7,11,8,9,5,0,4,6] [] [] t179739 = true := by
  decide +kernel
def t179738 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179738_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,9,5,0,4,6] [12] [] t179738 = true := by
  decide +kernel
def t147684 : CertTree := (.conflictDup 5 7 8 10)
theorem t147684_ok : checkTreeNode 12 85 12 [2,1,0,0,9,8,7,5,11,4,6] [] [] t147684 = true := by
  decide +kernel
def t147683 : CertTree := (.conflictDup 3 5 5 8)
theorem t147683_ok : checkTreeNode 12 85 12 [2,1,0,11,9,8,7,5,0,4,6] [] [] t147683 = true := by
  decide +kernel
def t147682 : CertTree := (.conflictDup 1 3 6 8)
theorem t147682_ok : checkTreeNode 12 85 12 [2,1,11,0,9,8,7,5,0,4,6] [] [] t147682 = true := by
  decide +kernel
def t147681 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147681_ok : checkTreeNode 12 85 12 [2,1,0,0,9,8,7,5,0,4,6] [11] [] t147681 = true := by
  decide +kernel
def t147680 : CertTree := (.conflictDup 5 7 8 10)
theorem t147680_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,7,5,11,4,6] [] [] t147680 = true := by
  decide +kernel
def t147679 : CertTree := (.conflictDup 3 5 5 8)
theorem t147679_ok : checkTreeNode 12 85 12 [2,1,0,9,11,8,7,5,0,4,6] [] [] t147679 = true := by
  decide +kernel
def t147678 : CertTree := (.conflictDup 1 3 6 8)
theorem t147678_ok : checkTreeNode 12 85 12 [2,1,11,9,0,8,7,5,0,4,6] [] [] t147678 = true := by
  decide +kernel
def t147677 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147677_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,7,5,0,4,6] [11] [] t147677 = true := by
  decide +kernel
def t147676 : CertTree := (.conflictDup 5 8 8 11)
theorem t147676_ok : checkTreeNode 12 85 12 [2,1,0,0,8,9,7,5,11,4,6] [] [] t147676 = true := by
  decide +kernel
def t147675 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147675_ok : checkTreeNode 12 85 12 [2,1,0,11,8,9,7,5,0,4,6] [] [] t147675 = true := by
  decide +kernel
def t147674 : CertTree := (.conflictDup 1 3 6 8)
theorem t147674_ok : checkTreeNode 12 85 12 [2,1,11,0,8,9,7,5,0,4,6] [] [] t147674 = true := by
  decide +kernel
def t147673 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147673_ok : checkTreeNode 12 85 12 [2,1,0,0,8,9,7,5,0,4,6] [11] [] t147673 = true := by
  decide +kernel
def t147672 : CertTree := (.conflictDup 5 8 8 11)
theorem t147672_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,7,5,11,4,6] [] [] t147672 = true := by
  decide +kernel
def t147671 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147671_ok : checkTreeNode 12 85 12 [2,1,0,8,11,9,7,5,0,4,6] [] [] t147671 = true := by
  decide +kernel
def t147670 : CertTree := (.conflictDup 1 3 6 8)
theorem t147670_ok : checkTreeNode 12 85 12 [2,1,11,8,0,9,7,5,0,4,6] [] [] t147670 = true := by
  decide +kernel
def t147669 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147669_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,7,5,0,4,6] [11] [] t147669 = true := by
  decide +kernel
def t147668 : CertTree := (.conflictDup 5 7 8 10)
theorem t147668_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,8,5,11,4,6] [] [] t147668 = true := by
  decide +kernel
def t147667 : CertTree := (.conflictDup 3 5 5 8)
theorem t147667_ok : checkTreeNode 12 85 12 [2,1,0,11,9,7,8,5,0,4,6] [] [] t147667 = true := by
  decide +kernel
def t147666 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t147666_ok : checkTreeNode 12 85 12 [2,1,11,0,9,7,8,5,0,4,6] [] [] t147666 = true := by
  decide +kernel
def t147665 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147665_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,8,5,0,4,6] [11] [] t147665 = true := by
  decide +kernel
def t147664 : CertTree := (.conflictDup 5 7 8 10)
theorem t147664_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,8,5,11,4,6] [] [] t147664 = true := by
  decide +kernel
def t147663 : CertTree := (.conflictDup 3 5 5 8)
theorem t147663_ok : checkTreeNode 12 85 12 [2,1,0,9,11,7,8,5,0,4,6] [] [] t147663 = true := by
  decide +kernel
def t147662 : CertTree := (.conflictDup 2 4 5 8)
theorem t147662_ok : checkTreeNode 12 85 12 [2,1,11,9,0,7,8,5,0,4,6] [] [] t147662 = true := by
  decide +kernel
def t147661 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147661_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,8,5,0,4,6] [11] [] t147661 = true := by
  decide +kernel
def t147660 : CertTree := (.conflictDup 5 8 8 11)
theorem t147660_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,9,5,11,4,6] [] [] t147660 = true := by
  decide +kernel
def t147659 : CertTree := (.branch false t179750 [(2,t179751),(8,t179752)])
theorem t147659_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,9,5,0,4,6] [] [] t147659 = true := by
  dsimp only [t147659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179750_ok,t179751_ok,t179752_ok]
  decide +kernel
def t147658 : CertTree := (.conflictDup 0 3 6 8)
theorem t147658_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,9,5,0,4,6] [] [] t147658 = true := by
  decide +kernel
def t147657 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147657_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,9,5,0,4,6] [11] [] t147657 = true := by
  decide +kernel
def t147656 : CertTree := (.conflictDup 4 6 8 10)
theorem t147656_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,0,5,11,4,6] [] [] t147656 = true := by
  decide +kernel
def t147655 : CertTree := (.branch false t179747 [(2,t179748),(8,t179749)])
theorem t147655_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,11,5,0,4,6] [] [] t147655 = true := by
  dsimp only [t147655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179747_ok,t179748_ok,t179749_ok]
  decide +kernel
def t147654 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147654_ok : checkTreeNode 12 85 12 [2,1,11,9,8,7,0,5,0,4,6] [] [] t147654 = true := by
  decide +kernel
def t147653 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147653_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,0,5,0,4,6] [11] [] t147653 = true := by
  decide +kernel
def t147652 : CertTree := (.conflictDup 5 8 8 11)
theorem t147652_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,9,5,11,4,6] [] [] t147652 = true := by
  decide +kernel
def t147651 : CertTree := (.branch false t179744 [(2,t179745),(8,t179746)])
theorem t147651_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,9,5,0,4,6] [] [] t147651 = true := by
  dsimp only [t147651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179744_ok,t179745_ok,t179746_ok]
  decide +kernel
def t147650 : CertTree := (.conflictDup 0 3 6 8)
theorem t147650_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,9,5,0,4,6] [] [] t147650 = true := by
  decide +kernel
def t147649 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147649_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,9,5,0,4,6] [11] [] t147649 = true := by
  decide +kernel
def t147648 : CertTree := (.conflictDup 4 6 7 9)
theorem t147648_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,0,5,11,4,6] [] [] t147648 = true := by
  decide +kernel
def t147647 : CertTree := (.conflictDup 4 6 6 8)
theorem t147647_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,11,5,0,4,6] [] [] t147647 = true := by
  decide +kernel
def t147646 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147646_ok : checkTreeNode 12 85 12 [2,1,11,8,9,7,0,5,0,4,6] [] [] t147646 = true := by
  decide +kernel
def t147645 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147645_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,0,5,0,4,6] [11] [] t147645 = true := by
  decide +kernel
def t147644 : CertTree := (.conflictDup 4 6 7 9)
theorem t147644_ok : checkTreeNode 12 85 12 [2,1,0,0,7,9,8,5,11,4,6] [] [] t147644 = true := by
  decide +kernel
def t147643 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147643_ok : checkTreeNode 12 85 12 [2,1,0,11,7,9,8,5,0,4,6] [] [] t147643 = true := by
  decide +kernel
def t147642 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t147642_ok : checkTreeNode 12 85 12 [2,1,11,0,7,9,8,5,0,4,6] [] [] t147642 = true := by
  decide +kernel
def t147641 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147641_ok : checkTreeNode 12 85 12 [2,1,0,0,7,9,8,5,0,4,6] [11] [] t147641 = true := by
  decide +kernel
def t147640 : CertTree := (.conflictDup 4 6 8 10)
theorem t147640_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,9,5,11,4,6] [] [] t147640 = true := by
  decide +kernel
def t147639 : CertTree := (.branch false t179741 [(2,t179742),(8,t179743)])
theorem t147639_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,9,5,0,4,6] [] [] t147639 = true := by
  dsimp only [t147639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179741_ok,t179742_ok,t179743_ok]
  decide +kernel
def t147638 : CertTree := (.conflictDup 0 3 6 8)
theorem t147638_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,9,5,0,4,6] [] [] t147638 = true := by
  decide +kernel
def t147637 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147637_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,9,5,0,4,6] [11] [] t147637 = true := by
  decide +kernel
def t147636 : CertTree := (.conflictDup 4 6 8 10)
theorem t147636_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,0,5,11,4,6] [] [] t147636 = true := by
  decide +kernel
def t147635 : CertTree := (.conflictDup 3 5 6 8)
theorem t147635_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,11,5,0,4,6] [] [] t147635 = true := by
  decide +kernel
def t147634 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147634_ok : checkTreeNode 12 85 12 [2,1,11,9,7,8,0,5,0,4,6] [] [] t147634 = true := by
  decide +kernel
def t147633 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147633_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,0,5,0,4,6] [11] [] t147633 = true := by
  decide +kernel
def t147632 : CertTree := (.conflictDup 3 5 8 10)
theorem t147632_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,0,5,11,4,6] [] [] t147632 = true := by
  decide +kernel
def t147631 : CertTree := (.conflictDup 4 6 6 8)
theorem t147631_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,11,5,0,4,6] [] [] t147631 = true := by
  decide +kernel
def t147630 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147630_ok : checkTreeNode 12 85 12 [2,1,11,8,7,9,0,5,0,4,6] [] [] t147630 = true := by
  decide +kernel
def t147629 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147629_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,0,5,0,4,6] [11] [] t147629 = true := by
  decide +kernel
def t147628 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t147628_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,8,5,11,4,6] [] [] t147628 = true := by
  decide +kernel
def t147627 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147627_ok : checkTreeNode 12 85 12 [2,1,0,7,11,9,8,5,0,4,6] [] [] t147627 = true := by
  decide +kernel
def t147626 : CertTree := (.dual 4 [(1,p 0x1725281a3148)] [])
theorem t147626_ok : checkTreeNode 12 85 12 [2,1,11,7,0,9,8,5,0,4,6] [] [] t147626 = true := by
  decide +kernel
def t147625 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147625_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,8,5,0,4,6] [11] [] t147625 = true := by
  decide +kernel
def t147624 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t147624_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,9,5,11,4,6] [] [] t147624 = true := by
  decide +kernel
def t147623 : CertTree := (.branch false t179738 [(2,t179739),(8,t179740)])
theorem t147623_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,9,5,0,4,6] [] [] t147623 = true := by
  dsimp only [t147623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179738_ok,t179739_ok,t179740_ok]
  decide +kernel
def t147622 : CertTree := (.conflictDup 0 3 6 8)
theorem t147622_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,9,5,0,4,6] [] [] t147622 = true := by
  decide +kernel
def t147621 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147621_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,9,5,0,4,6] [11] [] t147621 = true := by
  decide +kernel
def t147620 : CertTree := (.conflictDup 3 5 7 9)
theorem t147620_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,0,5,11,4,6] [] [] t147620 = true := by
  decide +kernel
def t147619 : CertTree := (.conflictDup 3 5 6 8)
theorem t147619_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,11,5,0,4,6] [] [] t147619 = true := by
  decide +kernel
def t147618 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147618_ok : checkTreeNode 12 85 12 [2,1,11,7,9,8,0,5,0,4,6] [] [] t147618 = true := by
  decide +kernel
def t147617 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147617_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,0,5,0,4,6] [11] [] t147617 = true := by
  decide +kernel
def t147616 : CertTree := (.conflictDup 3 5 8 10)
theorem t147616_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,0,5,11,4,6] [] [] t147616 = true := by
  decide +kernel
def t147615 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147615_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,11,5,0,4,6] [] [] t147615 = true := by
  decide +kernel
def t147614 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147614_ok : checkTreeNode 12 85 12 [2,1,11,7,8,9,0,5,0,4,6] [] [] t147614 = true := by
  decide +kernel
def t147613 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147613_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,0,5,0,4,6] [11] [] t147613 = true := by
  decide +kernel
def t108184 : CertTree := (.branch false t147681 [(2,t147682),(3,t147683),(8,t147684)])
theorem t108184_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,7,5,0,4,6] [] [] t108184 = true := by
  dsimp only [t108184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147681_ok,t147682_ok,t147683_ok,t147684_ok]
  decide +kernel
def t108183 : CertTree := (.branch false t147677 [(2,t147678),(4,t147679),(8,t147680)])
theorem t108183_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,7,5,0,4,6] [] [] t108183 = true := by
  dsimp only [t108183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147677_ok,t147678_ok,t147679_ok,t147680_ok]
  decide +kernel
def t108182 : CertTree := (.branch false t147673 [(2,t147674),(3,t147675),(8,t147676)])
theorem t108182_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,7,5,0,4,6] [] [] t108182 = true := by
  dsimp only [t108182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147673_ok,t147674_ok,t147675_ok,t147676_ok]
  decide +kernel
def t108181 : CertTree := (.branch false t147669 [(2,t147670),(4,t147671),(8,t147672)])
theorem t108181_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,7,5,0,4,6] [] [] t108181 = true := by
  dsimp only [t108181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147669_ok,t147670_ok,t147671_ok,t147672_ok]
  decide +kernel
def t108180 : CertTree := (.branch false t147665 [(2,t147666),(3,t147667),(8,t147668)])
theorem t108180_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,8,5,0,4,6] [] [] t108180 = true := by
  dsimp only [t108180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147665_ok,t147666_ok,t147667_ok,t147668_ok]
  decide +kernel
def t108179 : CertTree := (.branch false t147661 [(2,t147662),(4,t147663),(8,t147664)])
theorem t108179_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,8,5,0,4,6] [] [] t108179 = true := by
  dsimp only [t108179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147661_ok,t147662_ok,t147663_ok,t147664_ok]
  decide +kernel
def t108178 : CertTree := (.branch false t147657 [(2,t147658),(3,t147659),(8,t147660)])
theorem t108178_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,9,5,0,4,6] [] [] t108178 = true := by
  dsimp only [t108178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147657_ok,t147658_ok,t147659_ok,t147660_ok]
  decide +kernel
def t108177 : CertTree := (.branch false t147653 [(2,t147654),(6,t147655),(8,t147656)])
theorem t108177_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,0,5,0,4,6] [] [] t108177 = true := by
  dsimp only [t108177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147653_ok,t147654_ok,t147655_ok,t147656_ok]
  decide +kernel
def t108176 : CertTree := (.branch false t147649 [(2,t147650),(4,t147651),(8,t147652)])
theorem t108176_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,9,5,0,4,6] [] [] t108176 = true := by
  dsimp only [t108176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147649_ok,t147650_ok,t147651_ok,t147652_ok]
  decide +kernel
def t108175 : CertTree := (.branch false t147645 [(2,t147646),(6,t147647),(8,t147648)])
theorem t108175_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,0,5,0,4,6] [] [] t108175 = true := by
  dsimp only [t108175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147645_ok,t147646_ok,t147647_ok,t147648_ok]
  decide +kernel
def t108174 : CertTree := (.branch false t147641 [(2,t147642),(3,t147643),(8,t147644)])
theorem t108174_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,8,5,0,4,6] [] [] t108174 = true := by
  dsimp only [t108174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147641_ok,t147642_ok,t147643_ok,t147644_ok]
  decide +kernel
def t108173 : CertTree := (.branch false t147637 [(2,t147638),(3,t147639),(8,t147640)])
theorem t108173_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,9,5,0,4,6] [] [] t108173 = true := by
  dsimp only [t108173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147637_ok,t147638_ok,t147639_ok,t147640_ok]
  decide +kernel
def t108172 : CertTree := (.branch false t147633 [(2,t147634),(6,t147635),(8,t147636)])
theorem t108172_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,5,0,4,6] [] [] t108172 = true := by
  dsimp only [t108172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147633_ok,t147634_ok,t147635_ok,t147636_ok]
  decide +kernel
def t108171 : CertTree := (.branch false t147629 [(2,t147630),(6,t147631),(8,t147632)])
theorem t108171_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,0,5,0,4,6] [] [] t108171 = true := by
  dsimp only [t108171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147629_ok,t147630_ok,t147631_ok,t147632_ok]
  decide +kernel
def t108170 : CertTree := (.branch false t147625 [(2,t147626),(4,t147627),(8,t147628)])
theorem t108170_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,8,5,0,4,6] [] [] t108170 = true := by
  dsimp only [t108170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147625_ok,t147626_ok,t147627_ok,t147628_ok]
  decide +kernel
def t108169 : CertTree := (.branch false t147621 [(2,t147622),(4,t147623),(8,t147624)])
theorem t108169_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,9,5,0,4,6] [] [] t108169 = true := by
  dsimp only [t108169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147621_ok,t147622_ok,t147623_ok,t147624_ok]
  decide +kernel
def t108168 : CertTree := (.branch false t147617 [(2,t147618),(6,t147619),(8,t147620)])
theorem t108168_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,0,5,0,4,6] [] [] t108168 = true := by
  dsimp only [t108168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147617_ok,t147618_ok,t147619_ok,t147620_ok]
  decide +kernel
def t108167 : CertTree := (.branch false t147613 [(2,t147614),(6,t147615),(8,t147616)])
theorem t108167_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,0,5,0,4,6] [] [] t108167 = true := by
  dsimp only [t108167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147613_ok,t147614_ok,t147615_ok,t147616_ok]
  decide +kernel
def t70440 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t70440_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,7,5,9,4,6] [] [] t70440 = true := by
  decide +kernel
def t70439 : CertTree := (.advance 9 11 t108184)
theorem t70439_ok : checkTreeNode 12 85 10 [2,1,0,0,9,8,7,5,0,4,6] [] [] t70439 = true := by
  dsimp only [t70439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108184_ok]
  decide +kernel
def t70438 : CertTree := (.advance 9 11 t108183)
theorem t70438_ok : checkTreeNode 12 85 10 [2,1,0,9,0,8,7,5,0,4,6] [] [] t70438 = true := by
  dsimp only [t70438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108183_ok]
  decide +kernel
def t70437 : CertTree := (.conflictDup 1 3 9 11)
theorem t70437_ok : checkTreeNode 12 85 10 [2,1,9,0,0,8,7,5,0,4,6] [] [] t70437 = true := by
  decide +kernel
def t70436 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t70436_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,7,5,0,4,6] [9] [] t70436 = true := by
  decide +kernel
def t70435 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70435_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,5,9,4,6] [] [] t70435 = true := by
  decide +kernel
def t70434 : CertTree := (.advance 9 11 t108182)
theorem t70434_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,7,5,0,4,6] [] [] t70434 = true := by
  dsimp only [t70434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108182_ok]
  decide +kernel
def t70433 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t70433_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,7,5,0,4,6] [] [] t70433 = true := by
  decide +kernel
def t70432 : CertTree := (.conflictDup 1 3 9 11)
theorem t70432_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,7,5,0,4,6] [] [] t70432 = true := by
  decide +kernel
def t70431 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70431_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,5,0,4,6] [9] [] t70431 = true := by
  decide +kernel
def t70430 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70430_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,5,9,4,6] [] [] t70430 = true := by
  decide +kernel
def t70429 : CertTree := (.advance 9 11 t108181)
theorem t70429_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,7,5,0,4,6] [] [] t70429 = true := by
  dsimp only [t70429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108181_ok]
  decide +kernel
def t70428 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t70428_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,7,5,0,4,6] [] [] t70428 = true := by
  decide +kernel
def t70427 : CertTree := (.conflictDup 1 3 9 11)
theorem t70427_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,7,5,0,4,6] [] [] t70427 = true := by
  decide +kernel
def t70426 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70426_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,5,0,4,6] [9] [] t70426 = true := by
  decide +kernel
def t70425 : CertTree := (.conflictDup 6 8 8 10)
theorem t70425_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,5,9,4,6] [] [] t70425 = true := by
  decide +kernel
def t70424 : CertTree := (.advance 9 11 t108180)
theorem t70424_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,8,5,0,4,6] [] [] t70424 = true := by
  dsimp only [t70424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108180_ok]
  decide +kernel
def t70423 : CertTree := (.advance 9 11 t108179)
theorem t70423_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,8,5,0,4,6] [] [] t70423 = true := by
  dsimp only [t70423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108179_ok]
  decide +kernel
def t70422 : CertTree := (.conflictDup 1 3 9 11)
theorem t70422_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,8,5,0,4,6] [] [] t70422 = true := by
  decide +kernel
def t70421 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t70421_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,5,0,4,6] [9] [] t70421 = true := by
  decide +kernel
def t70420 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t70420_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,5,9,4,6] [] [] t70420 = true := by
  decide +kernel
def t70419 : CertTree := (.advance 9 11 t108178)
theorem t70419_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,9,5,0,4,6] [] [] t70419 = true := by
  dsimp only [t70419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108178_ok]
  decide +kernel
def t70418 : CertTree := (.advance 9 11 t108177)
theorem t70418_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,0,5,0,4,6] [] [] t70418 = true := by
  dsimp only [t70418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108177_ok]
  decide +kernel
def t70417 : CertTree := (.conflictDup 1 3 9 11)
theorem t70417_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,0,5,0,4,6] [] [] t70417 = true := by
  decide +kernel
def t70416 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70416_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,5,0,4,6] [9] [] t70416 = true := by
  decide +kernel
def t70415 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t70415_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,5,9,4,6] [] [] t70415 = true := by
  decide +kernel
def t70414 : CertTree := (.advance 9 11 t108176)
theorem t70414_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,9,5,0,4,6] [] [] t70414 = true := by
  dsimp only [t70414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108176_ok]
  decide +kernel
def t70413 : CertTree := (.advance 9 11 t108175)
theorem t70413_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,0,5,0,4,6] [] [] t70413 = true := by
  dsimp only [t70413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108175_ok]
  decide +kernel
def t70412 : CertTree := (.conflictDup 1 3 9 11)
theorem t70412_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,0,5,0,4,6] [] [] t70412 = true := by
  decide +kernel
def t70411 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70411_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,5,0,4,6] [9] [] t70411 = true := by
  decide +kernel
def t70410 : CertTree := (.conflictDup 6 8 8 10)
theorem t70410_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,5,9,4,6] [] [] t70410 = true := by
  decide +kernel
def t70409 : CertTree := (.advance 9 11 t108174)
theorem t70409_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,8,5,0,4,6] [] [] t70409 = true := by
  dsimp only [t70409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108174_ok]
  decide +kernel
def t70408 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t70408_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,8,5,0,4,6] [] [] t70408 = true := by
  decide +kernel
def t70407 : CertTree := (.conflictDup 1 3 9 11)
theorem t70407_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,8,5,0,4,6] [] [] t70407 = true := by
  decide +kernel
def t70406 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70406_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,5,0,4,6] [9] [] t70406 = true := by
  decide +kernel
def t70405 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t70405_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,5,9,4,6] [] [] t70405 = true := by
  decide +kernel
def t70404 : CertTree := (.advance 9 11 t108173)
theorem t70404_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,9,5,0,4,6] [] [] t70404 = true := by
  dsimp only [t70404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108173_ok]
  decide +kernel
def t70403 : CertTree := (.advance 9 11 t108172)
theorem t70403_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,0,5,0,4,6] [] [] t70403 = true := by
  dsimp only [t70403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108172_ok]
  decide +kernel
def t70402 : CertTree := (.conflictDup 1 3 9 11)
theorem t70402_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,0,5,0,4,6] [] [] t70402 = true := by
  decide +kernel
def t70401 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70401_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,5,0,4,6] [9] [] t70401 = true := by
  decide +kernel
def t70400 : CertTree := (.dual 10000 [(833,p 0x1544831431882c518828c2),(417,p 0x15448314318824418820c2),(1250,p 0x318c)] [])
theorem t70400_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,5,9,4,6] [] [] t70400 = true := by
  decide +kernel
def t70399 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t70399_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,9,5,0,4,6] [] [] t70399 = true := by
  decide +kernel
def t70398 : CertTree := (.advance 9 11 t108171)
theorem t70398_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,0,5,0,4,6] [] [] t70398 = true := by
  dsimp only [t70398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108171_ok]
  decide +kernel
def t70397 : CertTree := (.conflictDup 1 3 9 11)
theorem t70397_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,0,5,0,4,6] [] [] t70397 = true := by
  decide +kernel
def t70396 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t70396_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,5,0,4,6] [9] [] t70396 = true := by
  decide +kernel
def t70395 : CertTree := (.conflictDup 6 8 8 10)
theorem t70395_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,5,9,4,6] [] [] t70395 = true := by
  decide +kernel
def t70394 : CertTree := (.advance 9 11 t108170)
theorem t70394_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,8,5,0,4,6] [] [] t70394 = true := by
  dsimp only [t70394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108170_ok]
  decide +kernel
def t70393 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t70393_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,8,5,0,4,6] [] [] t70393 = true := by
  decide +kernel
def t70392 : CertTree := (.conflictDup 1 3 9 11)
theorem t70392_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,8,5,0,4,6] [] [] t70392 = true := by
  decide +kernel
def t70391 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70391_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,5,0,4,6] [9] [] t70391 = true := by
  decide +kernel
def t70390 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t70390_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,5,9,4,6] [] [] t70390 = true := by
  decide +kernel
def t70389 : CertTree := (.advance 9 11 t108169)
theorem t70389_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,9,5,0,4,6] [] [] t70389 = true := by
  dsimp only [t70389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108169_ok]
  decide +kernel
def t70388 : CertTree := (.advance 9 11 t108168)
theorem t70388_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,0,5,0,4,6] [] [] t70388 = true := by
  dsimp only [t70388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108168_ok]
  decide +kernel
def t70387 : CertTree := (.conflictDup 1 3 9 11)
theorem t70387_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,0,5,0,4,6] [] [] t70387 = true := by
  decide +kernel
def t70386 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70386_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,5,0,4,6] [9] [] t70386 = true := by
  decide +kernel
def t70385 : CertTree := (.dual 10000 [(833,p 0x1544831431882c518828c2),(417,p 0x15448314318824418820c2),(1250,p 0x318c)] [])
theorem t70385_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,0,5,9,4,6] [] [] t70385 = true := by
  decide +kernel
def t70384 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t70384_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,9,5,0,4,6] [] [] t70384 = true := by
  decide +kernel
def t70383 : CertTree := (.advance 9 11 t108167)
theorem t70383_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,0,5,0,4,6] [] [] t70383 = true := by
  dsimp only [t70383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108167_ok]
  decide +kernel
def t70382 : CertTree := (.conflictDup 1 3 9 11)
theorem t70382_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,0,5,0,4,6] [] [] t70382 = true := by
  decide +kernel
def t70381 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t70381_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,0,5,0,4,6] [9] [] t70381 = true := by
  decide +kernel
def t70380 : CertTree := (.conflictDup 4 6 7 9)
theorem t70380_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,5,9,4,7] [] [] t70380 = true := by
  decide +kernel
def t70379 : CertTree := (.conflictDup 4 6 6 8)
theorem t70379_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,9,5,0,4,7] [] [] t70379 = true := by
  decide +kernel
def t70378 : CertTree := (.dual 9999 [(108,p 0x5cb4a0b94730939441c834618830c2),(215,p 0x5cb4a0b94730939441c834618828c2),(107,p 0x5cb4a0a92730839441c834618828c2),(860,p 0x2e5a5044839839ca24418820c2)] [])
theorem t70378_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,0,5,0,4,7] [] [] t70378 = true := by
  decide +kernel
def t70377 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t70377_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,0,5,0,4,7] [] [] t70377 = true := by
  decide +kernel
def t70376 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70376_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,5,0,4,7] [9] [] t70376 = true := by
  decide +kernel
def t37761 : CertTree := (.conflictDup 6 8 8 10)
theorem t37761_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,5,8,4,6] [] [] t37761 = true := by
  decide +kernel
def t37760 : CertTree := (.branch false t70436 [(2,t70437),(3,t70438),(4,t70439),(8,t70440)])
theorem t37760_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,7,5,0,4,6] [] [] t37760 = true := by
  dsimp only [t37760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70436_ok,t70437_ok,t70438_ok,t70439_ok,t70440_ok]
  decide +kernel
def t37759 : CertTree := (.branch false t70431 [(2,t70432),(3,t70433),(5,t70434),(8,t70435)])
theorem t37759_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,7,5,0,4,6] [] [] t37759 = true := by
  dsimp only [t37759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70431_ok,t70432_ok,t70433_ok,t70434_ok,t70435_ok]
  decide +kernel
def t37758 : CertTree := (.branch false t70426 [(2,t70427),(4,t70428),(5,t70429),(8,t70430)])
theorem t37758_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,7,5,0,4,6] [] [] t37758 = true := by
  dsimp only [t37758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70426_ok,t70427_ok,t70428_ok,t70429_ok,t70430_ok]
  decide +kernel
def t37757 : CertTree := (.dual 10002 [(667,p 0xb96940b49c89e58a41842082102),(333,p 0xb96940a49c89e2108),(667,p 0x4c94a06962108),(4333,p 0x6962108),(667,p 0x162108)] [])
theorem t37757_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,7,5,0,4,6] [] [] t37757 = true := by
  decide +kernel
def t37756 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t37756_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,5,0,4,6] [8] [] t37756 = true := by
  decide +kernel
def t37755 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37755_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,5,8,4,6] [] [] t37755 = true := by
  decide +kernel
def t37754 : CertTree := (.branch false t70421 [(2,t70422),(3,t70423),(4,t70424),(8,t70425)])
theorem t37754_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,5,0,4,6] [] [] t37754 = true := by
  dsimp only [t37754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70421_ok,t70422_ok,t70423_ok,t70424_ok,t70425_ok]
  decide +kernel
def t37753 : CertTree := (.branch false t70416 [(2,t70417),(3,t70418),(6,t70419),(8,t70420)])
theorem t37753_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,5,0,4,6] [] [] t37753 = true := by
  dsimp only [t37753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70416_ok,t70417_ok,t70418_ok,t70419_ok,t70420_ok]
  decide +kernel
def t37752 : CertTree := (.branch false t70411 [(2,t70412),(4,t70413),(6,t70414),(8,t70415)])
theorem t37752_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,5,0,4,6] [] [] t37752 = true := by
  dsimp only [t37752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70411_ok,t70412_ok,t70413_ok,t70414_ok,t70415_ok]
  decide +kernel
def t37751 : CertTree := (.dual 8 [(1,p 0xb94941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x4a521ce71a2108),(1,p 0x1ce7162108)] [])
theorem t37751_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,5,0,4,6] [] [] t37751 = true := by
  decide +kernel
def t37750 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37750_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,5,0,4,6] [8] [] t37750 = true := by
  decide +kernel
def t37749 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37749_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,5,8,4,6] [] [] t37749 = true := by
  decide +kernel
def t37748 : CertTree := (.branch false t70406 [(2,t70407),(3,t70408),(5,t70409),(8,t70410)])
theorem t37748_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,5,0,4,6] [] [] t37748 = true := by
  dsimp only [t37748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70406_ok,t70407_ok,t70408_ok,t70409_ok,t70410_ok]
  decide +kernel
def t37747 : CertTree := (.branch false t70401 [(2,t70402),(3,t70403),(6,t70404),(8,t70405)])
theorem t37747_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,5,0,4,6] [] [] t37747 = true := by
  dsimp only [t37747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70401_ok,t70402_ok,t70403_ok,t70404_ok,t70405_ok]
  decide +kernel
def t37746 : CertTree := (.branch false t70396 [(2,t70397),(5,t70398),(6,t70399),(8,t70400)])
theorem t37746_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,5,0,4,6] [] [] t37746 = true := by
  dsimp only [t37746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70396_ok,t70397_ok,t70398_ok,t70399_ok,t70400_ok]
  decide +kernel
def t37745 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x25291e318c)] [])
theorem t37745_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,5,0,4,6] [] [] t37745 = true := by
  decide +kernel
def t37744 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37744_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,5,0,4,6] [8] [] t37744 = true := by
  decide +kernel
def t37743 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t37743_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,5,8,4,6] [] [] t37743 = true := by
  decide +kernel
def t37742 : CertTree := (.branch false t70391 [(2,t70392),(4,t70393),(5,t70394),(8,t70395)])
theorem t37742_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,8,5,0,4,6] [] [] t37742 = true := by
  dsimp only [t37742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70391_ok,t70392_ok,t70393_ok,t70394_ok,t70395_ok]
  decide +kernel
def t37741 : CertTree := (.branch false t70386 [(2,t70387),(4,t70388),(6,t70389),(8,t70390)])
theorem t37741_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,0,5,0,4,6] [] [] t37741 = true := by
  dsimp only [t37741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70386_ok,t70387_ok,t70388_ok,t70389_ok,t70390_ok]
  decide +kernel
def t37740 : CertTree := (.branch false t70381 [(2,t70382),(5,t70383),(6,t70384),(8,t70385)])
theorem t37740_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,0,5,0,4,6] [] [] t37740 = true := by
  dsimp only [t37740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70381_ok,t70382_ok,t70383_ok,t70384_ok,t70385_ok]
  decide +kernel
def t37739 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t37739_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,0,5,0,4,6] [] [] t37739 = true := by
  decide +kernel
def t37738 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t37738_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,5,0,4,6] [8] [] t37738 = true := by
  decide +kernel
def t37737 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37737_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,5,8,4,7] [] [] t37737 = true := by
  decide +kernel
def t37736 : CertTree := (.dual 10000 [(645,p 0xb96940b49c524c44f34618828c2),(323,p 0x2e5a503cd24418820c2),(322,p 0x2a4a503491c318818c2)] [])
theorem t37736_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,5,0,4,7] [] [] t37736 = true := by
  decide +kernel
def t37735 : CertTree := (.branch false t70376 [(2,t70377),(3,t70378),(6,t70379),(8,t70380)])
theorem t37735_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,5,0,4,7] [] [] t37735 = true := by
  dsimp only [t37735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70376_ok,t70377_ok,t70378_ok,t70379_ok,t70380_ok]
  decide +kernel
def t37734 : CertTree := (.dual 10003 [(278,p 0xb9694172ce62a414834618830c2),(555,p 0xb96941120e61e314824418820c2),(556,p 0xb94941120e61e314824418820c2)] [])
theorem t37734_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,5,0,4,7] [] [] t37734 = true := by
  decide +kernel
def t37733 : CertTree := (.conflictDup 0 3 9 11)
theorem t37733_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,5,0,4,7] [] [] t37733 = true := by
  decide +kernel
def t37732 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37732_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,5,0,4,7] [8] [] t37732 = true := by
  decide +kernel
def t19000 : CertTree := (.dual 48 [(2,p 0x5d344f34518828c2),(1,p 0x4d13cd2c418820c2),(2,p 0x4513cd24418820c2),(3,p 0x44f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19000_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,5,7,4,6] [] [] t19000 = true := by
  decide +kernel
def t18999 : CertTree := (.branch false t37756 [(2,t37757),(3,t37758),(4,t37759),(5,t37760),(8,t37761)])
theorem t18999_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,5,0,4,6] [] [] t18999 = true := by
  dsimp only [t18999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37756_ok,t37757_ok,t37758_ok,t37759_ok,t37760_ok,t37761_ok]
  decide +kernel
def t18998 : CertTree := (.branch false t37750 [(2,t37751),(3,t37752),(4,t37753),(6,t37754),(8,t37755)])
theorem t18998_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,5,0,4,6] [] [] t18998 = true := by
  dsimp only [t18998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37750_ok,t37751_ok,t37752_ok,t37753_ok,t37754_ok,t37755_ok]
  decide +kernel
def t18997 : CertTree := (.branch false t37744 [(2,t37745),(3,t37746),(5,t37747),(6,t37748),(8,t37749)])
theorem t18997_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,5,0,4,6] [] [] t18997 = true := by
  dsimp only [t18997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37744_ok,t37745_ok,t37746_ok,t37747_ok,t37748_ok,t37749_ok]
  decide +kernel
def t18996 : CertTree := (.branch false t37738 [(2,t37739),(4,t37740),(5,t37741),(6,t37742),(8,t37743)])
theorem t18996_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,5,0,4,6] [] [] t18996 = true := by
  dsimp only [t18996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37738_ok,t37739_ok,t37740_ok,t37741_ok,t37742_ok,t37743_ok]
  decide +kernel
def t18995 : CertTree := (.conflictDup 0 3 9 11)
theorem t18995_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,5,0,4,6] [] [] t18995 = true := by
  decide +kernel
def t18994 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t18994_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,5,0,4,6] [7] [] t18994 = true := by
  decide +kernel
def t18993 : CertTree := (.branch false t37732 [(2,t37733),(3,t37734),(4,t37735),(6,t37736),(8,t37737)])
theorem t18993_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,5,0,4,7] [] [] t18993 = true := by
  dsimp only [t18993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37732_ok,t37733_ok,t37734_ok,t37735_ok,t37736_ok,t37737_ok]
  decide +kernel
def t18992 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t18992_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,5,7,4,0] [] [] t18992 = true := by
  decide +kernel
def t18991 : CertTree := (.dual 10003 [(455,p 0x2e5ad45cb4a0524e44d2c518820c2),(454,p 0x2e5ad45cb4a04a4e44d2c518820c2),(455,p 0x2e5ad45cb4a04a4e44d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t18991_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,7,5,0,4,0] [] [] t18991 = true := by
  decide +kernel
def t18990 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941520e610728d2c518820c2),(454,p 0x5cb5a8b96941320e610728d2c518820c2),(455,p 0x5cb5a8b96941320e610728d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t18990_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,0,5,0,4,0] [] [] t18990 = true := by
  decide +kernel
def t18989 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941520e62231482c518820c2),(454,p 0x5cb5a8b96941320e62231482c518820c2),(455,p 0x5cb5a8b96941320e622314824418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t18989_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,0,5,0,4,0] [] [] t18989 = true := by
  decide +kernel
def t18988 : CertTree := (.dual 48 [(2,p 0x5cb5a8b96941724e62278c41852082902),(1,p 0x5cb5a8b96941320e61e68a41842082102),(2,p 0x5cb5a8b96941120e61e68841842082102),(3,p 0x172d6a1694911ce61a2908),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t18988_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,0,5,0,4,0] [] [] t18988 = true := by
  decide +kernel
def t18987 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t18987_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,5,0,4,0] [7] [] t18987 = true := by
  decide +kernel
def t8835 : CertTree := (.branch false t18994 [(2,t18995),(3,t18996),(4,t18997),(5,t18998),(6,t18999),(8,t19000)])
theorem t8835_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,5,0,4,6] [] [] t8835 = true := by
  dsimp only [t8835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18994_ok,t18995_ok,t18996_ok,t18997_ok,t18998_ok,t18999_ok,t19000_ok]
  decide +kernel
def t8834 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t8834_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,5,6,4,0] [] [] t8834 = true := by
  decide +kernel
def t8833 : CertTree := (.dual 8 [(1,p 0xb96b5172d2814939144d2c418820c2),(1,p 0x172d6a1a59218c6)] [])
theorem t8833_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,6,5,0,4,0] [] [] t8833 = true := by
  decide +kernel
def t8832 : CertTree := (.branch false t18987 [(2,t18988),(3,t18989),(4,t18990),(6,t18991),(8,t18992),(10,t18993)])
theorem t8832_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,0,5,0,4,0] [] [] t8832 = true := by
  dsimp only [t8832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18987_ok,t18988_ok,t18989_ok,t18990_ok,t18991_ok,t18992_ok,t18993_ok]
  decide +kernel
def t8831 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a890628d2c518828c2),(1,p 0xb96b5172d282a890628d2c418820c2),(2,p 0xb5ac318c)] [])
theorem t8831_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,0,5,0,4,0] [] [] t8831 = true := by
  decide +kernel
def t8830 : CertTree := (.dual 50 [(1,p 0xb96b5172d282eaa2414834618830c2),(1,p 0xb96b5172d282eaa2414834518828c2),(4,p 0xb96b5172d282689e31482c418820c2)] [])
theorem t8830_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,0,5,0,4,0] [] [] t8830 = true := by
  decide +kernel
def t8829 : CertTree := (.dual 10002 [(208,p 0xb96b5172d282a8a268a41842082102),(834,p 0xb96b5172d282689e68a41842082102),(625,p 0xb96b51529282269a2108),(2083,p 0x172d6a1e6962108),(208,p 0x172d6a1a294a)] [])
theorem t8829_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,0,5,0,4,0] [] [] t8829 = true := by
  decide +kernel
def t8828 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t8828_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,5,0,4,0] [6] [] t8828 = true := by
  decide +kernel
def t3308 : CertTree := (.dual 48 [(2,p 0x175d75d344f34518828c2),(1,p 0x175d74d13cd2c418820c2),(2,p 0x175d74513cd24418820c2),(3,p 0x175d144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t3308_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,0,0,0,4] [5] [] t3308 = true := by
  decide +kernel
def t3306 : CertTree := (.dual 10000 [(98,p 0x172d6a16b4975d33cf2c518828c2),(98,p 0x172d6a16b4975513cd24418820c2),(882,p 0x172d6a16b4974cf3cd24418820c2),(393,p 0x172d6a16b49544f34b1c318818c2),(686,p 0x172d6a16b4933cf34b1c318818c2),(980,p 0x172d6a1e6962108),(392,p 0xb5ac39ce)] [])
theorem t3306_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,0,5,4,0] [] [] t3306 = true := by
  decide +kernel
def t3305 : CertTree := (.branch false t8828 [(2,t8829),(3,t8830),(4,t8831),(5,t8832),(6,t8833),(8,t8834),(10,t8835)])
theorem t3305_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,5,0,4,0] [] [] t3305 = true := by
  dsimp only [t3305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8828_ok,t8829_ok,t8830_ok,t8831_ok,t8832_ok,t8833_ok,t8834_ok,t8835_ok]
  decide +kernel
end Pure12L85
