import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210087 : CertTree := (.conflictDup 2 4 7 9)
theorem t210087_ok : checkTreeNode 12 85 16 [6,1,15,10,8,4,9,11,14,3,2] [] [] t210087 = true := by
  decide +kernel
def t210086 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210086_ok : checkTreeNode 12 85 16 [6,1,0,10,8,4,9,11,14,3,2] [15] [] t210086 = true := by
  decide +kernel
def t207653 : CertTree := (.conflictDup 0 3 8 10)
theorem t207653_ok : checkTreeNode 12 85 15 [6,1,10,0,9,4,12,8,14,3,2] [] [] t207653 = true := by
  decide +kernel
def t207652 : CertTree := (.conflictDup 2 4 5 8)
theorem t207652_ok : checkTreeNode 12 85 15 [6,1,10,14,9,4,12,8,0,3,2] [] [] t207652 = true := by
  decide +kernel
def t207651 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207651_ok : checkTreeNode 12 85 15 [6,1,10,0,9,4,12,8,0,3,2] [14] [] t207651 = true := by
  decide +kernel
def t207650 : CertTree := (.conflictDup 0 3 8 10)
theorem t207650_ok : checkTreeNode 12 85 15 [6,1,10,12,9,4,0,8,14,3,2] [] [] t207650 = true := by
  decide +kernel
def t207649 : CertTree := (.conflictDup 2 4 6 8)
theorem t207649_ok : checkTreeNode 12 85 15 [6,1,10,12,9,4,14,8,0,3,2] [] [] t207649 = true := by
  decide +kernel
def t207648 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t207648_ok : checkTreeNode 12 85 15 [6,1,10,12,9,4,0,8,0,3,2] [14] [] t207648 = true := by
  decide +kernel
def t207647 : CertTree := (.conflictDup 3 6 7 9)
theorem t207647_ok : checkTreeNode 12 85 15 [6,1,0,11,9,4,8,10,14,3,2] [] [] t207647 = true := by
  decide +kernel
def t207646 : CertTree := (.conflictDup 0 3 4 7)
theorem t207646_ok : checkTreeNode 12 85 15 [6,1,14,11,9,4,8,10,0,3,2] [] [] t207646 = true := by
  decide +kernel
def t207645 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207645_ok : checkTreeNode 12 85 15 [6,1,0,11,9,4,8,10,0,3,2] [14] [] t207645 = true := by
  decide +kernel
def t207644 : CertTree := (.branch false t210086 [(2,t210087)])
theorem t207644_ok : checkTreeNode 12 85 15 [6,1,0,10,8,4,9,11,14,3,2] [] [] t207644 = true := by
  dsimp only [t207644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210086_ok,t210087_ok]
  decide +kernel
def t207643 : CertTree := (.conflictDup 2 4 5 8)
theorem t207643_ok : checkTreeNode 12 85 15 [6,1,14,10,8,4,9,11,0,3,2] [] [] t207643 = true := by
  decide +kernel
def t207642 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207642_ok : checkTreeNode 12 85 15 [6,1,0,10,8,4,9,11,0,3,2] [14] [] t207642 = true := by
  decide +kernel
def t200822 : CertTree := (.branch false t207651 [(3,t207652),(8,t207653)])
theorem t200822_ok : checkTreeNode 12 85 14 [6,1,10,0,9,4,12,8,0,3,2] [] [] t200822 = true := by
  dsimp only [t200822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207651_ok,t207652_ok,t207653_ok]
  decide +kernel
def t200821 : CertTree := (.branch false t207648 [(6,t207649),(8,t207650)])
theorem t200821_ok : checkTreeNode 12 85 14 [6,1,10,12,9,4,0,8,0,3,2] [] [] t200821 = true := by
  dsimp only [t200821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207648_ok,t207649_ok,t207650_ok]
  decide +kernel
def t200820 : CertTree := (.branch false t207645 [(2,t207646),(8,t207647)])
theorem t200820_ok : checkTreeNode 12 85 14 [6,1,0,11,9,4,8,10,0,3,2] [] [] t200820 = true := by
  dsimp only [t200820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207645_ok,t207646_ok,t207647_ok]
  decide +kernel
def t200819 : CertTree := (.conflictDup 6 8 8 11)
theorem t200819_ok : checkTreeNode 12 85 14 [6,1,0,9,11,4,8,10,13,3,2] [] [] t200819 = true := by
  decide +kernel
def t200818 : CertTree := (.conflictDup 2 4 5 8)
theorem t200818_ok : checkTreeNode 12 85 14 [6,1,13,9,11,4,8,10,0,3,2] [] [] t200818 = true := by
  decide +kernel
def t200817 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200817_ok : checkTreeNode 12 85 14 [6,1,0,9,11,4,8,10,0,3,2] [13] [] t200817 = true := by
  decide +kernel
def t200816 : CertTree := (.conflictDup 3 5 8 11)
theorem t200816_ok : checkTreeNode 12 85 14 [6,1,0,10,8,4,11,9,13,3,2] [] [] t200816 = true := by
  decide +kernel
def t200815 : CertTree := (.conflictDup 0 3 6 8)
theorem t200815_ok : checkTreeNode 12 85 14 [6,1,13,10,8,4,11,9,0,3,2] [] [] t200815 = true := by
  decide +kernel
def t200814 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200814_ok : checkTreeNode 12 85 14 [6,1,0,10,8,4,11,9,0,3,2] [13] [] t200814 = true := by
  decide +kernel
def t200813 : CertTree := (.branch false t207642 [(2,t207643),(8,t207644)])
theorem t200813_ok : checkTreeNode 12 85 14 [6,1,0,10,8,4,9,11,0,3,2] [] [] t200813 = true := by
  dsimp only [t200813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207642_ok,t207643_ok,t207644_ok]
  decide +kernel
def t184888 : CertTree := (.conflictDup 4 7 7 10)
theorem t184888_ok : checkTreeNode 12 85 13 [6,1,0,11,9,4,10,8,12,3,2] [] [] t184888 = true := by
  decide +kernel
def t184887 : CertTree := (.conflictDup 2 4 4 7)
theorem t184887_ok : checkTreeNode 12 85 13 [6,1,12,11,9,4,10,8,0,3,2] [] [] t184887 = true := by
  decide +kernel
def t184886 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184886_ok : checkTreeNode 12 85 13 [6,1,0,11,9,4,10,8,0,3,2] [12] [] t184886 = true := by
  decide +kernel
def t184885 : CertTree := (.conflictDup 0 3 8 11)
theorem t184885_ok : checkTreeNode 12 85 13 [6,1,10,0,9,4,0,8,12,3,2] [] [] t184885 = true := by
  decide +kernel
def t184884 : CertTree := (.advance 4 6 t200822)
theorem t184884_ok : checkTreeNode 12 85 13 [6,1,10,0,9,4,12,8,0,3,2] [] [] t184884 = true := by
  dsimp only [t184884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200822_ok]
  decide +kernel
def t184883 : CertTree := (.advance 4 6 t200821)
theorem t184883_ok : checkTreeNode 12 85 13 [6,1,10,12,9,4,0,8,0,3,2] [] [] t184883 = true := by
  dsimp only [t184883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200821_ok]
  decide +kernel
def t184882 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184882_ok : checkTreeNode 12 85 13 [6,1,10,0,9,4,0,8,0,3,2] [12] [] t184882 = true := by
  decide +kernel
def t184881 : CertTree := (.conflictDup 4 6 8 10)
theorem t184881_ok : checkTreeNode 12 85 13 [6,1,0,9,11,4,10,8,12,3,2] [] [] t184881 = true := by
  decide +kernel
def t184880 : CertTree := (.conflictDup 1 4 5 8)
theorem t184880_ok : checkTreeNode 12 85 13 [6,1,12,9,11,4,10,8,0,3,2] [] [] t184880 = true := by
  decide +kernel
def t184879 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184879_ok : checkTreeNode 12 85 13 [6,1,0,9,11,4,10,8,0,3,2] [12] [] t184879 = true := by
  decide +kernel
def t184878 : CertTree := (.conflictDup 5 7 8 10)
theorem t184878_ok : checkTreeNode 12 85 13 [6,1,9,0,0,4,11,8,12,3,2] [] [] t184878 = true := by
  decide +kernel
def t184877 : CertTree := (.conflictDup 0 3 4 6)
theorem t184877_ok : checkTreeNode 12 85 13 [6,1,9,0,12,4,11,8,0,3,2] [] [] t184877 = true := by
  decide +kernel
def t184876 : CertTree := (.dual 6 [(1,p 0x172d281e3148)] [])
theorem t184876_ok : checkTreeNode 12 85 13 [6,1,9,12,0,4,11,8,0,3,2] [] [] t184876 = true := by
  decide +kernel
def t184875 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t184875_ok : checkTreeNode 12 85 13 [6,1,9,0,0,4,11,8,0,3,2] [12] [] t184875 = true := by
  decide +kernel
def t184874 : CertTree := (.conflictDup 4 6 8 10)
theorem t184874_ok : checkTreeNode 12 85 13 [6,1,9,0,11,4,0,8,12,3,2] [] [] t184874 = true := by
  decide +kernel
def t184873 : CertTree := (.conflictDup 0 3 5 7)
theorem t184873_ok : checkTreeNode 12 85 13 [6,1,9,0,11,4,12,8,0,3,2] [] [] t184873 = true := by
  decide +kernel
def t184872 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t184872_ok : checkTreeNode 12 85 13 [6,1,9,12,11,4,0,8,0,3,2] [] [] t184872 = true := by
  decide +kernel
def t184871 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184871_ok : checkTreeNode 12 85 13 [6,1,9,0,11,4,0,8,0,3,2] [12] [] t184871 = true := by
  decide +kernel
def t184870 : CertTree := (.advance 4 6 t200820)
theorem t184870_ok : checkTreeNode 12 85 13 [6,1,0,11,9,4,8,10,0,3,2] [] [] t184870 = true := by
  dsimp only [t184870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200820_ok]
  decide +kernel
def t184869 : CertTree := (.branch false t200817 [(2,t200818),(8,t200819)])
theorem t184869_ok : checkTreeNode 12 85 13 [6,1,0,9,11,4,8,10,0,3,2] [] [] t184869 = true := by
  dsimp only [t184869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200817_ok,t200818_ok,t200819_ok]
  decide +kernel
def t184868 : CertTree := (.branch false t200814 [(2,t200815),(8,t200816)])
theorem t184868_ok : checkTreeNode 12 85 13 [6,1,0,10,8,4,11,9,0,3,2] [] [] t184868 = true := by
  dsimp only [t184868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200814_ok,t200815_ok,t200816_ok]
  decide +kernel
def t184867 : CertTree := (.advance 5 7 t200813)
theorem t184867_ok : checkTreeNode 12 85 13 [6,1,0,10,8,4,9,11,0,3,2] [] [] t184867 = true := by
  dsimp only [t184867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200813_ok]
  decide +kernel
def t184866 : CertTree := (.conflictDup 5 7 8 10)
theorem t184866_ok : checkTreeNode 12 85 13 [6,1,0,8,10,4,11,9,12,3,2] [] [] t184866 = true := by
  decide +kernel
def t184865 : CertTree := (.conflictDup 2 4 6 8)
theorem t184865_ok : checkTreeNode 12 85 13 [6,1,12,8,10,4,11,9,0,3,2] [] [] t184865 = true := by
  decide +kernel
def t184864 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184864_ok : checkTreeNode 12 85 13 [6,1,0,8,10,4,11,9,0,3,2] [12] [] t184864 = true := by
  decide +kernel
def t184863 : CertTree := (.conflictDup 4 7 7 9)
theorem t184863_ok : checkTreeNode 12 85 13 [6,1,0,8,10,4,9,11,12,3,2] [] [] t184863 = true := by
  decide +kernel
def t184862 : CertTree := (.conflictDup 2 4 6 8)
theorem t184862_ok : checkTreeNode 12 85 13 [6,1,12,8,10,4,9,11,0,3,2] [] [] t184862 = true := by
  decide +kernel
def t184861 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184861_ok : checkTreeNode 12 85 13 [6,1,0,8,10,4,9,11,0,3,2] [12] [] t184861 = true := by
  decide +kernel
def t155646 : CertTree := (.conflictDup 4 6 8 10)
theorem t155646_ok : checkTreeNode 12 85 12 [6,1,0,0,10,4,9,8,11,3,2] [] [] t155646 = true := by
  decide +kernel
def t155645 : CertTree := (.conflictDup 3 5 5 8)
theorem t155645_ok : checkTreeNode 12 85 12 [6,1,0,11,10,4,9,8,0,3,2] [] [] t155645 = true := by
  decide +kernel
def t155644 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t155644_ok : checkTreeNode 12 85 12 [6,1,11,0,10,4,9,8,0,3,2] [] [] t155644 = true := by
  decide +kernel
def t155643 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155643_ok : checkTreeNode 12 85 12 [6,1,0,0,10,4,9,8,0,3,2] [11] [] t155643 = true := by
  decide +kernel
def t155642 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155642_ok : checkTreeNode 12 85 12 [6,1,0,10,0,4,9,8,11,3,2] [] [] t155642 = true := by
  decide +kernel
def t155641 : CertTree := (.conflictDup 3 5 5 8)
theorem t155641_ok : checkTreeNode 12 85 12 [6,1,0,10,11,4,9,8,0,3,2] [] [] t155641 = true := by
  decide +kernel
def t155640 : CertTree := (.conflictDup 2 4 5 8)
theorem t155640_ok : checkTreeNode 12 85 12 [6,1,11,10,0,4,9,8,0,3,2] [] [] t155640 = true := by
  decide +kernel
def t155639 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155639_ok : checkTreeNode 12 85 12 [6,1,0,10,0,4,9,8,0,3,2] [11] [] t155639 = true := by
  decide +kernel
def t155638 : CertTree := (.conflictDup 5 7 8 10)
theorem t155638_ok : checkTreeNode 12 85 12 [6,1,0,0,9,4,10,8,11,3,2] [] [] t155638 = true := by
  decide +kernel
def t155637 : CertTree := (.branch false t184886 [(2,t184887),(8,t184888)])
theorem t155637_ok : checkTreeNode 12 85 12 [6,1,0,11,9,4,10,8,0,3,2] [] [] t155637 = true := by
  dsimp only [t155637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184886_ok,t184887_ok,t184888_ok]
  decide +kernel
def t155636 : CertTree := (.conflictDup 0 3 6 8)
theorem t155636_ok : checkTreeNode 12 85 12 [6,1,11,0,9,4,10,8,0,3,2] [] [] t155636 = true := by
  decide +kernel
def t155635 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155635_ok : checkTreeNode 12 85 12 [6,1,0,0,9,4,10,8,0,3,2] [11] [] t155635 = true := by
  decide +kernel
def t155634 : CertTree := (.conflictDup 3 5 7 9)
theorem t155634_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,0,8,11,3,2] [] [] t155634 = true := by
  decide +kernel
def t155633 : CertTree := (.conflictDup 3 5 6 8)
theorem t155633_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,11,8,0,3,2] [] [] t155633 = true := by
  decide +kernel
def t155632 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t155632_ok : checkTreeNode 12 85 12 [6,1,11,10,9,4,0,8,0,3,2] [] [] t155632 = true := by
  decide +kernel
def t155631 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155631_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,0,8,0,3,2] [11] [] t155631 = true := by
  decide +kernel
def t155630 : CertTree := (.branch false t184882 [(3,t184883),(6,t184884),(8,t184885)])
theorem t155630_ok : checkTreeNode 12 85 12 [6,1,10,0,9,4,0,8,0,3,2] [] [] t155630 = true := by
  dsimp only [t155630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184882_ok,t184883_ok,t184884_ok,t184885_ok]
  decide +kernel
def t155629 : CertTree := (.conflictDup 5 7 8 10)
theorem t155629_ok : checkTreeNode 12 85 12 [6,1,0,9,0,4,10,8,11,3,2] [] [] t155629 = true := by
  decide +kernel
def t155628 : CertTree := (.branch false t184879 [(2,t184880),(8,t184881)])
theorem t155628_ok : checkTreeNode 12 85 12 [6,1,0,9,11,4,10,8,0,3,2] [] [] t155628 = true := by
  dsimp only [t155628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184879_ok,t184880_ok,t184881_ok]
  decide +kernel
def t155627 : CertTree := (.conflictDup 0 3 6 8)
theorem t155627_ok : checkTreeNode 12 85 12 [6,1,11,9,0,4,10,8,0,3,2] [] [] t155627 = true := by
  decide +kernel
def t155626 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155626_ok : checkTreeNode 12 85 12 [6,1,0,9,0,4,10,8,0,3,2] [11] [] t155626 = true := by
  decide +kernel
def t155625 : CertTree := (.conflictDup 4 6 8 10)
theorem t155625_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,0,8,11,3,2] [] [] t155625 = true := by
  decide +kernel
def t155624 : CertTree := (.conflictDup 3 5 6 8)
theorem t155624_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,11,8,0,3,2] [] [] t155624 = true := by
  decide +kernel
def t155623 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t155623_ok : checkTreeNode 12 85 12 [6,1,11,9,10,4,0,8,0,3,2] [] [] t155623 = true := by
  decide +kernel
def t155622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155622_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,0,8,0,3,2] [11] [] t155622 = true := by
  decide +kernel
def t155621 : CertTree := (.conflictDup 0 3 8 11)
theorem t155621_ok : checkTreeNode 12 85 12 [6,1,9,0,0,4,0,8,11,3,2] [] [] t155621 = true := by
  decide +kernel
def t155620 : CertTree := (.branch false t184875 [(3,t184876),(4,t184877),(8,t184878)])
theorem t155620_ok : checkTreeNode 12 85 12 [6,1,9,0,0,4,11,8,0,3,2] [] [] t155620 = true := by
  dsimp only [t155620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184875_ok,t184876_ok,t184877_ok,t184878_ok]
  decide +kernel
def t155619 : CertTree := (.branch false t184871 [(3,t184872),(6,t184873),(8,t184874)])
theorem t155619_ok : checkTreeNode 12 85 12 [6,1,9,0,11,4,0,8,0,3,2] [] [] t155619 = true := by
  dsimp only [t155619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184871_ok,t184872_ok,t184873_ok,t184874_ok]
  decide +kernel
def t155618 : CertTree := (.dual 10002 [(1667,p 0xb96941120e61e3148),(1666,p 0x739c294a)] [])
theorem t155618_ok : checkTreeNode 12 85 12 [6,1,9,11,0,4,0,8,0,3,2] [] [] t155618 = true := by
  decide +kernel
def t155617 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t155617_ok : checkTreeNode 12 85 12 [6,1,9,0,0,4,0,8,0,3,2] [11] [] t155617 = true := by
  decide +kernel
def t155616 : CertTree := (.conflictDup 4 6 8 10)
theorem t155616_ok : checkTreeNode 12 85 12 [6,1,0,0,10,4,8,9,11,3,2] [] [] t155616 = true := by
  decide +kernel
def t155615 : CertTree := (.conflictDup 3 5 5 8)
theorem t155615_ok : checkTreeNode 12 85 12 [6,1,0,11,10,4,8,9,0,3,2] [] [] t155615 = true := by
  decide +kernel
def t155614 : CertTree := (.conflictDup 1 3 5 7)
theorem t155614_ok : checkTreeNode 12 85 12 [6,1,11,0,10,4,8,9,0,3,2] [] [] t155614 = true := by
  decide +kernel
def t155613 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155613_ok : checkTreeNode 12 85 12 [6,1,0,0,10,4,8,9,0,3,2] [11] [] t155613 = true := by
  decide +kernel
def t155612 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155612_ok : checkTreeNode 12 85 12 [6,1,0,10,0,4,8,9,11,3,2] [] [] t155612 = true := by
  decide +kernel
def t155611 : CertTree := (.conflictDup 3 5 5 8)
theorem t155611_ok : checkTreeNode 12 85 12 [6,1,0,10,11,4,8,9,0,3,2] [] [] t155611 = true := by
  decide +kernel
def t155610 : CertTree := (.conflictDup 2 4 5 8)
theorem t155610_ok : checkTreeNode 12 85 12 [6,1,11,10,0,4,8,9,0,3,2] [] [] t155610 = true := by
  decide +kernel
def t155609 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155609_ok : checkTreeNode 12 85 12 [6,1,0,10,0,4,8,9,0,3,2] [11] [] t155609 = true := by
  decide +kernel
def t155608 : CertTree := (.conflictDup 4 7 7 9)
theorem t155608_ok : checkTreeNode 12 85 12 [6,1,0,0,9,4,8,10,11,3,2] [] [] t155608 = true := by
  decide +kernel
def t155607 : CertTree := (.advance 5 7 t184870)
theorem t155607_ok : checkTreeNode 12 85 12 [6,1,0,11,9,4,8,10,0,3,2] [] [] t155607 = true := by
  dsimp only [t155607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184870_ok]
  decide +kernel
def t155606 : CertTree := (.conflictDup 0 3 6 8)
theorem t155606_ok : checkTreeNode 12 85 12 [6,1,11,0,9,4,8,10,0,3,2] [] [] t155606 = true := by
  decide +kernel
def t155605 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155605_ok : checkTreeNode 12 85 12 [6,1,0,0,9,4,8,10,0,3,2] [11] [] t155605 = true := by
  decide +kernel
def t155604 : CertTree := (.dual 5 [(1,p 0x4c841c420c1c318818c2),(1,p 0x21080e18c4)] [])
theorem t155604_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,8,0,11,3,2] [] [] t155604 = true := by
  decide +kernel
def t155603 : CertTree := (.conflictDup 3 5 6 8)
theorem t155603_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,8,11,0,3,2] [] [] t155603 = true := by
  decide +kernel
def t155602 : CertTree := (.conflictDup 1 3 5 7)
theorem t155602_ok : checkTreeNode 12 85 12 [6,1,11,10,9,4,8,0,0,3,2] [] [] t155602 = true := by
  decide +kernel
def t155601 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155601_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,8,0,0,3,2] [11] [] t155601 = true := by
  decide +kernel
def t155600 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t155600_ok : checkTreeNode 12 85 12 [6,1,0,9,0,4,8,10,11,3,2] [] [] t155600 = true := by
  decide +kernel
def t155599 : CertTree := (.advance 5 7 t184869)
theorem t155599_ok : checkTreeNode 12 85 12 [6,1,0,9,11,4,8,10,0,3,2] [] [] t155599 = true := by
  dsimp only [t155599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184869_ok]
  decide +kernel
def t155598 : CertTree := (.conflictDup 0 3 6 8)
theorem t155598_ok : checkTreeNode 12 85 12 [6,1,11,9,0,4,8,10,0,3,2] [] [] t155598 = true := by
  decide +kernel
def t155597 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155597_ok : checkTreeNode 12 85 12 [6,1,0,9,0,4,8,10,0,3,2] [11] [] t155597 = true := by
  decide +kernel
def t155596 : CertTree := (.conflictDup 4 6 8 10)
theorem t155596_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,8,0,11,3,2] [] [] t155596 = true := by
  decide +kernel
def t155595 : CertTree := (.conflictDup 3 5 6 8)
theorem t155595_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,8,11,0,3,2] [] [] t155595 = true := by
  decide +kernel
def t155594 : CertTree := (.conflictDup 1 3 5 7)
theorem t155594_ok : checkTreeNode 12 85 12 [6,1,11,9,10,4,8,0,0,3,2] [] [] t155594 = true := by
  decide +kernel
def t155593 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155593_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,8,0,0,3,2] [11] [] t155593 = true := by
  decide +kernel
def t155592 : CertTree := (.conflictDup 5 7 8 10)
theorem t155592_ok : checkTreeNode 12 85 12 [6,1,0,0,8,4,10,9,11,3,2] [] [] t155592 = true := by
  decide +kernel
def t155591 : CertTree := (.conflictDup 3 5 6 8)
theorem t155591_ok : checkTreeNode 12 85 12 [6,1,0,11,8,4,10,9,0,3,2] [] [] t155591 = true := by
  decide +kernel
def t155590 : CertTree := (.conflictDup 1 3 4 6)
theorem t155590_ok : checkTreeNode 12 85 12 [6,1,11,0,8,4,10,9,0,3,2] [] [] t155590 = true := by
  decide +kernel
def t155589 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155589_ok : checkTreeNode 12 85 12 [6,1,0,0,8,4,10,9,0,3,2] [11] [] t155589 = true := by
  decide +kernel
def t155588 : CertTree := (.dual 5 [(1,p 0x44839839ca24418818c2)] [])
theorem t155588_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,0,9,11,3,2] [] [] t155588 = true := by
  decide +kernel
def t155587 : CertTree := (.advance 4 6 t184868)
theorem t155587_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,11,9,0,3,2] [] [] t155587 = true := by
  dsimp only [t155587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184868_ok]
  decide +kernel
def t155586 : CertTree := (.conflictDup 1 3 4 6)
theorem t155586_ok : checkTreeNode 12 85 12 [6,1,11,10,8,4,0,9,0,3,2] [] [] t155586 = true := by
  decide +kernel
def t155585 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155585_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,0,9,0,3,2] [11] [] t155585 = true := by
  decide +kernel
def t155584 : CertTree := (.conflictDup 4 7 7 9)
theorem t155584_ok : checkTreeNode 12 85 12 [6,1,0,0,8,4,9,10,11,3,2] [] [] t155584 = true := by
  decide +kernel
def t155583 : CertTree := (.conflictDup 3 5 6 8)
theorem t155583_ok : checkTreeNode 12 85 12 [6,1,0,11,8,4,9,10,0,3,2] [] [] t155583 = true := by
  decide +kernel
def t155582 : CertTree := (.conflictDup 1 3 4 6)
theorem t155582_ok : checkTreeNode 12 85 12 [6,1,11,0,8,4,9,10,0,3,2] [] [] t155582 = true := by
  decide +kernel
def t155581 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155581_ok : checkTreeNode 12 85 12 [6,1,0,0,8,4,9,10,0,3,2] [11] [] t155581 = true := by
  decide +kernel
def t155580 : CertTree := (.dual 5 [(1,p 0x4c841c420c1c318818c2),(1,p 0x21080e18c4)] [])
theorem t155580_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,9,0,11,3,2] [] [] t155580 = true := by
  decide +kernel
def t155579 : CertTree := (.advance 4 6 t184867)
theorem t155579_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,9,11,0,3,2] [] [] t155579 = true := by
  dsimp only [t155579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184867_ok]
  decide +kernel
def t155578 : CertTree := (.conflictDup 2 4 4 7)
theorem t155578_ok : checkTreeNode 12 85 12 [6,1,11,10,8,4,9,0,0,3,2] [] [] t155578 = true := by
  decide +kernel
def t155577 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155577_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,9,0,0,3,2] [11] [] t155577 = true := by
  decide +kernel
def t155576 : CertTree := (.conflictDup 3 6 7 9)
theorem t155576_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,0,10,11,3,2] [] [] t155576 = true := by
  decide +kernel
def t155575 : CertTree := (.conflictDup 3 6 6 8)
theorem t155575_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,11,10,0,3,2] [] [] t155575 = true := by
  decide +kernel
def t155574 : CertTree := (.conflictDup 1 3 4 6)
theorem t155574_ok : checkTreeNode 12 85 12 [6,1,11,9,8,4,0,10,0,3,2] [] [] t155574 = true := by
  decide +kernel
def t155573 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155573_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,0,10,0,3,2] [11] [] t155573 = true := by
  decide +kernel
def t155572 : CertTree := (.conflictDup 5 7 8 10)
theorem t155572_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,10,0,11,3,2] [] [] t155572 = true := by
  decide +kernel
def t155571 : CertTree := (.conflictDup 3 6 6 8)
theorem t155571_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,10,11,0,3,2] [] [] t155571 = true := by
  decide +kernel
def t155570 : CertTree := (.conflictDup 1 3 4 6)
theorem t155570_ok : checkTreeNode 12 85 12 [6,1,11,9,8,4,10,0,0,3,2] [] [] t155570 = true := by
  decide +kernel
def t155569 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155569_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,10,0,0,3,2] [11] [] t155569 = true := by
  decide +kernel
def t155568 : CertTree := (.conflictDup 5 7 8 10)
theorem t155568_ok : checkTreeNode 12 85 12 [6,1,0,8,0,4,10,9,11,3,2] [] [] t155568 = true := by
  decide +kernel
def t155567 : CertTree := (.conflictDup 3 5 6 8)
theorem t155567_ok : checkTreeNode 12 85 12 [6,1,0,8,11,4,10,9,0,3,2] [] [] t155567 = true := by
  decide +kernel
def t155566 : CertTree := (.conflictDup 2 4 6 8)
theorem t155566_ok : checkTreeNode 12 85 12 [6,1,11,8,0,4,10,9,0,3,2] [] [] t155566 = true := by
  decide +kernel
def t155565 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155565_ok : checkTreeNode 12 85 12 [6,1,0,8,0,4,10,9,0,3,2] [11] [] t155565 = true := by
  decide +kernel
def t155564 : CertTree := (.conflictDup 4 6 8 10)
theorem t155564_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,0,9,11,3,2] [] [] t155564 = true := by
  decide +kernel
def t155563 : CertTree := (.branch false t184864 [(2,t184865),(8,t184866)])
theorem t155563_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,11,9,0,3,2] [] [] t155563 = true := by
  dsimp only [t155563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184864_ok,t184865_ok,t184866_ok]
  decide +kernel
def t155562 : CertTree := (.conflictDup 0 3 3 5)
theorem t155562_ok : checkTreeNode 12 85 12 [6,1,11,8,10,4,0,9,0,3,2] [] [] t155562 = true := by
  decide +kernel
def t155561 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155561_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,0,9,0,3,2] [11] [] t155561 = true := by
  decide +kernel
def t155560 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t155560_ok : checkTreeNode 12 85 12 [6,1,0,8,0,4,9,10,11,3,2] [] [] t155560 = true := by
  decide +kernel
def t155559 : CertTree := (.conflictDup 3 5 6 8)
theorem t155559_ok : checkTreeNode 12 85 12 [6,1,0,8,11,4,9,10,0,3,2] [] [] t155559 = true := by
  decide +kernel
def t155558 : CertTree := (.conflictDup 2 4 6 8)
theorem t155558_ok : checkTreeNode 12 85 12 [6,1,11,8,0,4,9,10,0,3,2] [] [] t155558 = true := by
  decide +kernel
def t155557 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155557_ok : checkTreeNode 12 85 12 [6,1,0,8,0,4,9,10,0,3,2] [11] [] t155557 = true := by
  decide +kernel
def t155556 : CertTree := (.conflictDup 4 6 8 10)
theorem t155556_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,9,0,11,3,2] [] [] t155556 = true := by
  decide +kernel
def t155555 : CertTree := (.branch false t184861 [(2,t184862),(8,t184863)])
theorem t155555_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,9,11,0,3,2] [] [] t155555 = true := by
  dsimp only [t155555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184861_ok,t184862_ok,t184863_ok]
  decide +kernel
def t155554 : CertTree := (.conflictDup 0 3 3 5)
theorem t155554_ok : checkTreeNode 12 85 12 [6,1,11,8,10,4,9,0,0,3,2] [] [] t155554 = true := by
  decide +kernel
def t155553 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155553_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,9,0,0,3,2] [11] [] t155553 = true := by
  decide +kernel
def t155552 : CertTree := (.conflictDup 3 6 7 9)
theorem t155552_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,0,10,11,3,2] [] [] t155552 = true := by
  decide +kernel
def t155551 : CertTree := (.conflictDup 3 6 6 8)
theorem t155551_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,11,10,0,3,2] [] [] t155551 = true := by
  decide +kernel
def t155550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155550_ok : checkTreeNode 12 85 12 [6,1,11,8,9,4,0,10,0,3,2] [] [] t155550 = true := by
  decide +kernel
def t155549 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155549_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,0,10,0,3,2] [11] [] t155549 = true := by
  decide +kernel
def t155548 : CertTree := (.conflictDup 5 7 8 10)
theorem t155548_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,10,0,11,3,2] [] [] t155548 = true := by
  decide +kernel
def t155547 : CertTree := (.conflictDup 3 6 6 8)
theorem t155547_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,10,11,0,3,2] [] [] t155547 = true := by
  decide +kernel
def t155546 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t155546_ok : checkTreeNode 12 85 12 [6,1,11,8,9,4,10,0,0,3,2] [] [] t155546 = true := by
  decide +kernel
def t155545 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155545_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,10,0,0,3,2] [11] [] t155545 = true := by
  decide +kernel
def t115580 : CertTree := (.conflictDup 5 7 8 10)
theorem t115580_ok : checkTreeNode 12 85 11 [6,1,0,0,0,4,9,8,10,3,2] [] [] t115580 = true := by
  decide +kernel
def t115579 : CertTree := (.branch false t155643 [(2,t155644),(3,t155645),(8,t155646)])
theorem t115579_ok : checkTreeNode 12 85 11 [6,1,0,0,10,4,9,8,0,3,2] [] [] t115579 = true := by
  dsimp only [t115579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155643_ok,t155644_ok,t155645_ok,t155646_ok]
  decide +kernel
def t115578 : CertTree := (.branch false t155639 [(2,t155640),(4,t155641),(8,t155642)])
theorem t115578_ok : checkTreeNode 12 85 11 [6,1,0,10,0,4,9,8,0,3,2] [] [] t115578 = true := by
  dsimp only [t115578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155639_ok,t155640_ok,t155641_ok,t155642_ok]
  decide +kernel
def t115577 : CertTree := (.conflictDup 0 3 6 8)
theorem t115577_ok : checkTreeNode 12 85 11 [6,1,10,0,0,4,9,8,0,3,2] [] [] t115577 = true := by
  decide +kernel
def t115576 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t115576_ok : checkTreeNode 12 85 11 [6,1,0,0,0,4,9,8,0,3,2] [10] [] t115576 = true := by
  decide +kernel
def t115575 : CertTree := (.conflictDup 4 6 8 10)
theorem t115575_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,0,8,10,3,2] [] [] t115575 = true := by
  decide +kernel
def t115574 : CertTree := (.branch false t155635 [(2,t155636),(3,t155637),(8,t155638)])
theorem t115574_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,10,8,0,3,2] [] [] t115574 = true := by
  dsimp only [t115574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155635_ok,t155636_ok,t155637_ok,t155638_ok]
  decide +kernel
def t115573 : CertTree := (.branch false t155631 [(2,t155632),(6,t155633),(8,t155634)])
theorem t115573_ok : checkTreeNode 12 85 11 [6,1,0,10,9,4,0,8,0,3,2] [] [] t115573 = true := by
  dsimp only [t115573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155631_ok,t155632_ok,t155633_ok,t155634_ok]
  decide +kernel
def t115572 : CertTree := (.advance 1 3 t155630)
theorem t115572_ok : checkTreeNode 12 85 11 [6,1,10,0,9,4,0,8,0,3,2] [] [] t115572 = true := by
  dsimp only [t115572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155630_ok]
  decide +kernel
def t115571 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115571_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,0,8,0,3,2] [10] [] t115571 = true := by
  decide +kernel
def t115570 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2)] [])
theorem t115570_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,0,8,10,3,2] [] [] t115570 = true := by
  decide +kernel
def t115569 : CertTree := (.branch false t155626 [(2,t155627),(4,t155628),(8,t155629)])
theorem t115569_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,10,8,0,3,2] [] [] t115569 = true := by
  dsimp only [t115569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155626_ok,t155627_ok,t155628_ok,t155629_ok]
  decide +kernel
def t115568 : CertTree := (.branch false t155622 [(2,t155623),(6,t155624),(8,t155625)])
theorem t115568_ok : checkTreeNode 12 85 11 [6,1,0,9,10,4,0,8,0,3,2] [] [] t115568 = true := by
  dsimp only [t115568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155622_ok,t155623_ok,t155624_ok,t155625_ok]
  decide +kernel
def t115567 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t115567_ok : checkTreeNode 12 85 11 [6,1,10,9,0,4,0,8,0,3,2] [] [] t115567 = true := by
  decide +kernel
def t115566 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115566_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,0,8,0,3,2] [10] [] t115566 = true := by
  decide +kernel
def t115565 : CertTree := (.branch false t155617 [(3,t155618),(4,t155619),(6,t155620),(8,t155621)])
theorem t115565_ok : checkTreeNode 12 85 11 [6,1,9,0,0,4,0,8,0,3,2] [] [] t115565 = true := by
  dsimp only [t115565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155617_ok,t155618_ok,t155619_ok,t155620_ok,t155621_ok]
  decide +kernel
def t115564 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t115564_ok : checkTreeNode 12 85 11 [6,1,0,0,0,4,8,9,10,3,2] [] [] t115564 = true := by
  decide +kernel
def t115563 : CertTree := (.branch false t155613 [(2,t155614),(3,t155615),(8,t155616)])
theorem t115563_ok : checkTreeNode 12 85 11 [6,1,0,0,10,4,8,9,0,3,2] [] [] t115563 = true := by
  dsimp only [t115563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155613_ok,t155614_ok,t155615_ok,t155616_ok]
  decide +kernel
def t115562 : CertTree := (.branch false t155609 [(2,t155610),(4,t155611),(8,t155612)])
theorem t115562_ok : checkTreeNode 12 85 11 [6,1,0,10,0,4,8,9,0,3,2] [] [] t115562 = true := by
  dsimp only [t115562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155609_ok,t155610_ok,t155611_ok,t155612_ok]
  decide +kernel
def t115561 : CertTree := (.conflictDup 0 3 6 8)
theorem t115561_ok : checkTreeNode 12 85 11 [6,1,10,0,0,4,8,9,0,3,2] [] [] t115561 = true := by
  decide +kernel
def t115560 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t115560_ok : checkTreeNode 12 85 11 [6,1,0,0,0,4,8,9,0,3,2] [10] [] t115560 = true := by
  decide +kernel
def t115559 : CertTree := (.conflictDup 4 6 8 10)
theorem t115559_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,8,0,10,3,2] [] [] t115559 = true := by
  decide +kernel
def t115558 : CertTree := (.branch false t155605 [(2,t155606),(3,t155607),(8,t155608)])
theorem t115558_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,8,10,0,3,2] [] [] t115558 = true := by
  dsimp only [t115558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155605_ok,t155606_ok,t155607_ok,t155608_ok]
  decide +kernel
def t115557 : CertTree := (.branch false t155601 [(2,t155602),(7,t155603),(8,t155604)])
theorem t115557_ok : checkTreeNode 12 85 11 [6,1,0,10,9,4,8,0,0,3,2] [] [] t115557 = true := by
  dsimp only [t115557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155601_ok,t155602_ok,t155603_ok,t155604_ok]
  decide +kernel
def t115556 : CertTree := (.dual 3 [(1,p 0xba2420e2106162106)] [])
theorem t115556_ok : checkTreeNode 12 85 11 [6,1,10,0,9,4,8,0,0,3,2] [] [] t115556 = true := by
  decide +kernel
def t115555 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t115555_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,8,0,0,3,2] [10] [] t115555 = true := by
  decide +kernel
def t115554 : CertTree := (.dual 10002 [(1429,p 0x2e420e21061e314824418818c2),(1428,p 0x421018a50e18c4)] [])
theorem t115554_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,8,0,10,3,2] [] [] t115554 = true := by
  decide +kernel
def t115553 : CertTree := (.branch false t155597 [(2,t155598),(4,t155599),(8,t155600)])
theorem t115553_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,8,10,0,3,2] [] [] t115553 = true := by
  dsimp only [t115553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155597_ok,t155598_ok,t155599_ok,t155600_ok]
  decide +kernel
def t115552 : CertTree := (.branch false t155593 [(2,t155594),(7,t155595),(8,t155596)])
theorem t115552_ok : checkTreeNode 12 85 11 [6,1,0,9,10,4,8,0,0,3,2] [] [] t115552 = true := by
  dsimp only [t115552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155593_ok,t155594_ok,t155595_ok,t155596_ok]
  decide +kernel
def t115551 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t115551_ok : checkTreeNode 12 85 11 [6,1,10,9,0,4,8,0,0,3,2] [] [] t115551 = true := by
  decide +kernel
def t115550 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115550_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,8,0,0,3,2] [10] [] t115550 = true := by
  decide +kernel
def t115549 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t115549_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,0,9,10,3,2] [] [] t115549 = true := by
  decide +kernel
def t115548 : CertTree := (.branch false t155589 [(2,t155590),(3,t155591),(8,t155592)])
theorem t115548_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,10,9,0,3,2] [] [] t115548 = true := by
  dsimp only [t115548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155589_ok,t155590_ok,t155591_ok,t155592_ok]
  decide +kernel
def t115547 : CertTree := (.branch false t155585 [(2,t155586),(6,t155587),(8,t155588)])
theorem t115547_ok : checkTreeNode 12 85 11 [6,1,0,10,8,4,0,9,0,3,2] [] [] t115547 = true := by
  dsimp only [t115547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155585_ok,t155586_ok,t155587_ok,t155588_ok]
  decide +kernel
def t115546 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t115546_ok : checkTreeNode 12 85 11 [6,1,10,0,8,4,0,9,0,3,2] [] [] t115546 = true := by
  decide +kernel
def t115545 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115545_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,0,9,0,3,2] [10] [] t115545 = true := by
  decide +kernel
def t115544 : CertTree := (.conflictDup 5 7 8 10)
theorem t115544_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,9,0,10,3,2] [] [] t115544 = true := by
  decide +kernel
def t115543 : CertTree := (.branch false t155581 [(2,t155582),(3,t155583),(8,t155584)])
theorem t115543_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,9,10,0,3,2] [] [] t115543 = true := by
  dsimp only [t115543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155581_ok,t155582_ok,t155583_ok,t155584_ok]
  decide +kernel
def t115542 : CertTree := (.branch false t155577 [(2,t155578),(7,t155579),(8,t155580)])
theorem t115542_ok : checkTreeNode 12 85 11 [6,1,0,10,8,4,9,0,0,3,2] [] [] t115542 = true := by
  dsimp only [t115542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155577_ok,t155578_ok,t155579_ok,t155580_ok]
  decide +kernel
def t115541 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t115541_ok : checkTreeNode 12 85 11 [6,1,10,0,8,4,9,0,0,3,2] [] [] t115541 = true := by
  decide +kernel
def t115540 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t115540_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,9,0,0,3,2] [10] [] t115540 = true := by
  decide +kernel
def t115539 : CertTree := (.dual 2 [(1,p 0x111ce70e18c4),(1,p 0x2239ce)] [])
theorem t115539_ok : checkTreeNode 12 85 11 [6,1,0,9,8,4,0,0,10,3,2] [] [] t115539 = true := by
  decide +kernel
def t115538 : CertTree := (.branch false t155573 [(2,t155574),(6,t155575),(8,t155576)])
theorem t115538_ok : checkTreeNode 12 85 11 [6,1,0,9,8,4,0,10,0,3,2] [] [] t115538 = true := by
  dsimp only [t115538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155573_ok,t155574_ok,t155575_ok,t155576_ok]
  decide +kernel
def t115537 : CertTree := (.branch false t155569 [(2,t155570),(7,t155571),(8,t155572)])
theorem t115537_ok : checkTreeNode 12 85 11 [6,1,0,9,8,4,10,0,0,3,2] [] [] t115537 = true := by
  dsimp only [t115537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155569_ok,t155570_ok,t155571_ok,t155572_ok]
  decide +kernel
def t115536 : CertTree := (.conflictDup 0 3 3 5)
theorem t115536_ok : checkTreeNode 12 85 11 [6,1,10,9,8,4,0,0,0,3,2] [] [] t115536 = true := by
  decide +kernel
def t115535 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t115535_ok : checkTreeNode 12 85 11 [6,1,0,9,8,4,0,0,0,3,2] [10] [] t115535 = true := by
  decide +kernel
def t115534 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t115534_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,0,9,10,3,2] [] [] t115534 = true := by
  decide +kernel
def t115533 : CertTree := (.branch false t155565 [(2,t155566),(4,t155567),(8,t155568)])
theorem t115533_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,10,9,0,3,2] [] [] t115533 = true := by
  dsimp only [t115533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155565_ok,t155566_ok,t155567_ok,t155568_ok]
  decide +kernel
def t115532 : CertTree := (.branch false t155561 [(2,t155562),(6,t155563),(8,t155564)])
theorem t115532_ok : checkTreeNode 12 85 11 [6,1,0,8,10,4,0,9,0,3,2] [] [] t115532 = true := by
  dsimp only [t115532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155561_ok,t155562_ok,t155563_ok,t155564_ok]
  decide +kernel
def t115531 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t115531_ok : checkTreeNode 12 85 11 [6,1,10,8,0,4,0,9,0,3,2] [] [] t115531 = true := by
  decide +kernel
def t115530 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115530_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,0,9,0,3,2] [10] [] t115530 = true := by
  decide +kernel
def t115529 : CertTree := (.conflictDup 5 7 8 10)
theorem t115529_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,9,0,10,3,2] [] [] t115529 = true := by
  decide +kernel
def t115528 : CertTree := (.branch false t155557 [(2,t155558),(4,t155559),(8,t155560)])
theorem t115528_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,9,10,0,3,2] [] [] t115528 = true := by
  dsimp only [t115528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155557_ok,t155558_ok,t155559_ok,t155560_ok]
  decide +kernel
def t115527 : CertTree := (.branch false t155553 [(2,t155554),(7,t155555),(8,t155556)])
theorem t115527_ok : checkTreeNode 12 85 11 [6,1,0,8,10,4,9,0,0,3,2] [] [] t115527 = true := by
  dsimp only [t115527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155553_ok,t155554_ok,t155555_ok,t155556_ok]
  decide +kernel
def t115526 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t115526_ok : checkTreeNode 12 85 11 [6,1,10,8,0,4,9,0,0,3,2] [] [] t115526 = true := by
  decide +kernel
def t115525 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115525_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,9,0,0,3,2] [10] [] t115525 = true := by
  decide +kernel
def t115524 : CertTree := (.conflictDup 4 6 8 10)
theorem t115524_ok : checkTreeNode 12 85 11 [6,1,0,8,9,4,0,0,10,3,2] [] [] t115524 = true := by
  decide +kernel
def t115523 : CertTree := (.branch false t155549 [(2,t155550),(6,t155551),(8,t155552)])
theorem t115523_ok : checkTreeNode 12 85 11 [6,1,0,8,9,4,0,10,0,3,2] [] [] t115523 = true := by
  dsimp only [t115523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155549_ok,t155550_ok,t155551_ok,t155552_ok]
  decide +kernel
def t115522 : CertTree := (.branch false t155545 [(2,t155546),(7,t155547),(8,t155548)])
theorem t115522_ok : checkTreeNode 12 85 11 [6,1,0,8,9,4,10,0,0,3,2] [] [] t115522 = true := by
  dsimp only [t115522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155545_ok,t155546_ok,t155547_ok,t155548_ok]
  decide +kernel
def t115521 : CertTree := (.conflictDup 0 3 3 5)
theorem t115521_ok : checkTreeNode 12 85 11 [6,1,10,8,9,4,0,0,0,3,2] [] [] t115521 = true := by
  decide +kernel
def t115520 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t115520_ok : checkTreeNode 12 85 11 [6,1,0,8,9,4,0,0,0,3,2] [10] [] t115520 = true := by
  decide +kernel
def t76289 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t76289_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,0,8,9,3,2] [] [] t76289 = true := by
  decide +kernel
def t76288 : CertTree := (.branch false t115576 [(2,t115577),(3,t115578),(4,t115579),(8,t115580)])
theorem t76288_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,9,8,0,3,2] [] [] t76288 = true := by
  dsimp only [t76288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115576_ok,t115577_ok,t115578_ok,t115579_ok,t115580_ok]
  decide +kernel
def t76287 : CertTree := (.branch false t115571 [(2,t115572),(3,t115573),(6,t115574),(8,t115575)])
theorem t76287_ok : checkTreeNode 12 85 10 [6,1,0,0,9,4,0,8,0,3,2] [] [] t76287 = true := by
  dsimp only [t76287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115571_ok,t115572_ok,t115573_ok,t115574_ok,t115575_ok]
  decide +kernel
def t76286 : CertTree := (.branch false t115566 [(2,t115567),(4,t115568),(6,t115569),(8,t115570)])
theorem t76286_ok : checkTreeNode 12 85 10 [6,1,0,9,0,4,0,8,0,3,2] [] [] t76286 = true := by
  dsimp only [t76286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115566_ok,t115567_ok,t115568_ok,t115569_ok,t115570_ok]
  decide +kernel
def t76285 : CertTree := (.advance 1 3 t115565)
theorem t76285_ok : checkTreeNode 12 85 10 [6,1,9,0,0,4,0,8,0,3,2] [] [] t76285 = true := by
  dsimp only [t76285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115565_ok]
  decide +kernel
def t76284 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t76284_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,0,8,0,3,2] [9] [] t76284 = true := by
  decide +kernel
def t76283 : CertTree := (.conflictDup 5 7 8 10)
theorem t76283_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,8,0,9,3,2] [] [] t76283 = true := by
  decide +kernel
def t76282 : CertTree := (.branch false t115560 [(2,t115561),(3,t115562),(4,t115563),(8,t115564)])
theorem t76282_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,8,9,0,3,2] [] [] t76282 = true := by
  dsimp only [t76282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115560_ok,t115561_ok,t115562_ok,t115563_ok,t115564_ok]
  decide +kernel
def t76281 : CertTree := (.branch false t115555 [(2,t115556),(3,t115557),(7,t115558),(8,t115559)])
theorem t76281_ok : checkTreeNode 12 85 10 [6,1,0,0,9,4,8,0,0,3,2] [] [] t76281 = true := by
  dsimp only [t76281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115555_ok,t115556_ok,t115557_ok,t115558_ok,t115559_ok]
  decide +kernel
def t76280 : CertTree := (.branch false t115550 [(2,t115551),(4,t115552),(7,t115553),(8,t115554)])
theorem t76280_ok : checkTreeNode 12 85 10 [6,1,0,9,0,4,8,0,0,3,2] [] [] t76280 = true := by
  dsimp only [t76280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115550_ok,t115551_ok,t115552_ok,t115553_ok,t115554_ok]
  decide +kernel
def t76279 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t76279_ok : checkTreeNode 12 85 10 [6,1,9,0,0,4,8,0,0,3,2] [] [] t76279 = true := by
  decide +kernel
def t76278 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t76278_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,8,0,0,3,2] [9] [] t76278 = true := by
  decide +kernel
def t76277 : CertTree := (.conflictDup 4 6 8 10)
theorem t76277_ok : checkTreeNode 12 85 10 [6,1,0,0,8,4,0,0,9,3,2] [] [] t76277 = true := by
  decide +kernel
def t76276 : CertTree := (.branch false t115545 [(2,t115546),(3,t115547),(6,t115548),(8,t115549)])
theorem t76276_ok : checkTreeNode 12 85 10 [6,1,0,0,8,4,0,9,0,3,2] [] [] t76276 = true := by
  dsimp only [t76276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115545_ok,t115546_ok,t115547_ok,t115548_ok,t115549_ok]
  decide +kernel
def t76275 : CertTree := (.branch false t115540 [(2,t115541),(3,t115542),(7,t115543),(8,t115544)])
theorem t76275_ok : checkTreeNode 12 85 10 [6,1,0,0,8,4,9,0,0,3,2] [] [] t76275 = true := by
  dsimp only [t76275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115540_ok,t115541_ok,t115542_ok,t115543_ok,t115544_ok]
  decide +kernel
def t76274 : CertTree := (.branch false t115535 [(2,t115536),(6,t115537),(7,t115538),(8,t115539)])
theorem t76274_ok : checkTreeNode 12 85 10 [6,1,0,9,8,4,0,0,0,3,2] [] [] t76274 = true := by
  dsimp only [t76274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115535_ok,t115536_ok,t115537_ok,t115538_ok,t115539_ok]
  decide +kernel
def t76273 : CertTree := (.dual 10000 [(3333,p 0x1744739c2108),(6667,p 0x44739c2108)] [])
theorem t76273_ok : checkTreeNode 12 85 10 [6,1,9,0,8,4,0,0,0,3,2] [] [] t76273 = true := by
  decide +kernel
def t76272 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t76272_ok : checkTreeNode 12 85 10 [6,1,0,0,8,4,0,0,0,3,2] [9] [] t76272 = true := by
  decide +kernel
def t76271 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e314824418818c2),(1428,p 0x89e39cc18a50e18c4)] [])
theorem t76271_ok : checkTreeNode 12 85 10 [6,1,0,8,0,4,0,0,9,3,2] [] [] t76271 = true := by
  decide +kernel
def t76270 : CertTree := (.branch false t115530 [(2,t115531),(4,t115532),(6,t115533),(8,t115534)])
theorem t76270_ok : checkTreeNode 12 85 10 [6,1,0,8,0,4,0,9,0,3,2] [] [] t76270 = true := by
  dsimp only [t76270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115530_ok,t115531_ok,t115532_ok,t115533_ok,t115534_ok]
  decide +kernel
def t76269 : CertTree := (.branch false t115525 [(2,t115526),(4,t115527),(7,t115528),(8,t115529)])
theorem t76269_ok : checkTreeNode 12 85 10 [6,1,0,8,0,4,9,0,0,3,2] [] [] t76269 = true := by
  dsimp only [t76269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115525_ok,t115526_ok,t115527_ok,t115528_ok,t115529_ok]
  decide +kernel
def t76268 : CertTree := (.branch false t115520 [(2,t115521),(6,t115522),(7,t115523),(8,t115524)])
theorem t76268_ok : checkTreeNode 12 85 10 [6,1,0,8,9,4,0,0,0,3,2] [] [] t76268 = true := by
  dsimp only [t76268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115520_ok,t115521_ok,t115522_ok,t115523_ok,t115524_ok]
  decide +kernel
def t76267 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t76267_ok : checkTreeNode 12 85 10 [6,1,9,8,0,4,0,0,0,3,2] [] [] t76267 = true := by
  decide +kernel
def t76266 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76266_ok : checkTreeNode 12 85 10 [6,1,0,8,0,4,0,0,0,3,2] [9] [] t76266 = true := by
  decide +kernel
def t41145 : CertTree := (.dual 10002 [(1429,p 0xba241cc3cd24418820c2),(714,p 0x44f1ce61a48e18c4),(714,p 0x44f1ce61a2108)] [])
theorem t41145_ok : checkTreeNode 12 85 9 [6,1,0,0,0,4,0,0,8,3,2] [] [] t41145 = true := by
  decide +kernel
def t41144 : CertTree := (.branch false t76284 [(2,t76285),(3,t76286),(4,t76287),(6,t76288),(8,t76289)])
theorem t41144_ok : checkTreeNode 12 85 9 [6,1,0,0,0,4,0,8,0,3,2] [] [] t41144 = true := by
  dsimp only [t41144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76284_ok,t76285_ok,t76286_ok,t76287_ok,t76288_ok,t76289_ok]
  decide +kernel
def t41143 : CertTree := (.branch false t76278 [(2,t76279),(3,t76280),(4,t76281),(7,t76282),(8,t76283)])
theorem t41143_ok : checkTreeNode 12 85 9 [6,1,0,0,0,4,8,0,0,3,2] [] [] t41143 = true := by
  dsimp only [t41143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76278_ok,t76279_ok,t76280_ok,t76281_ok,t76282_ok,t76283_ok]
  decide +kernel
def t41142 : CertTree := (.branch false t76272 [(2,t76273),(3,t76274),(6,t76275),(7,t76276),(8,t76277)])
theorem t41142_ok : checkTreeNode 12 85 9 [6,1,0,0,8,4,0,0,0,3,2] [] [] t41142 = true := by
  dsimp only [t41142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76272_ok,t76273_ok,t76274_ok,t76275_ok,t76276_ok,t76277_ok]
  decide +kernel
def t41141 : CertTree := (.branch false t76266 [(2,t76267),(4,t76268),(6,t76269),(7,t76270),(8,t76271)])
theorem t41141_ok : checkTreeNode 12 85 9 [6,1,0,8,0,4,0,0,0,3,2] [] [] t41141 = true := by
  dsimp only [t41141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76266_ok,t76267_ok,t76268_ok,t76269_ok,t76270_ok,t76271_ok]
  decide +kernel
def t41140 : CertTree := (.dual 9 [(1,p 0x175d120e61e68841842082102),(1,p 0x1744f1ce61a2108),(2,p 0x111ce7162108)] [])
theorem t41140_ok : checkTreeNode 12 85 9 [6,1,8,0,0,4,0,0,0,3,2] [] [] t41140 = true := by
  decide +kernel
def t41139 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t41139_ok : checkTreeNode 12 85 9 [6,1,0,0,0,4,0,0,0,3,2] [8] [] t41139 = true := by
  decide +kernel
def t20211 : CertTree := (.branch false t41139 [(2,t41140),(3,t41141),(4,t41142),(6,t41143),(7,t41144),(8,t41145)])
theorem t20211_ok : checkTreeNode 12 85 8 [6,1,0,0,0,4,0,0,0,3,2] [] [] t20211 = true := by
  dsimp only [t20211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41139_ok,t41140_ok,t41141_ok,t41142_ok,t41143_ok,t41144_ok,t41145_ok]
  decide +kernel
def t9189 : CertTree := (.dual 5 [(1,p 0x2eaa241cc3cd1083084107),(2,p 0x3)] [])
theorem t9189_ok : checkTreeNode 12 85 7 [0,1,6,0,0,4,0,0,0,3,2] [] [] t9189 = true := by
  decide +kernel
def t9188 : CertTree := (.advance 0 2 t20211)
theorem t9188_ok : checkTreeNode 12 85 7 [6,1,0,0,0,4,0,0,0,3,2] [] [] t9188 = true := by
  dsimp only [t9188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20211_ok]
  decide +kernel
end Pure12L85
