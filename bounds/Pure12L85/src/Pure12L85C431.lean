import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t117904 : CertTree := (.conflictDup 5 7 8 10)
theorem t117904_ok : checkTreeNode 12 85 12 [1,2,0,10,9,4,11,6,8,7,5] [] [] t117904 = true := by
  decide +kernel
def t117903 : CertTree := (.conflictDup 2 4 7 10)
theorem t117903_ok : checkTreeNode 12 85 12 [1,2,11,10,9,4,0,6,8,7,5] [] [] t117903 = true := by
  decide +kernel
def t117902 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t117902_ok : checkTreeNode 12 85 12 [1,2,0,10,9,4,0,6,8,7,5] [11] [] t117902 = true := by
  decide +kernel
def t117901 : CertTree := (.conflictDup 4 7 7 9)
theorem t117901_ok : checkTreeNode 12 85 12 [1,2,0,0,9,4,6,11,8,7,5] [] [] t117901 = true := by
  decide +kernel
def t117900 : CertTree := (.conflictDup 3 5 8 11)
theorem t117900_ok : checkTreeNode 12 85 12 [1,2,0,11,9,4,6,0,8,7,5] [] [] t117900 = true := by
  decide +kernel
def t117899 : CertTree := (.conflictDup 1 3 4 6)
theorem t117899_ok : checkTreeNode 12 85 12 [1,2,11,0,9,4,6,0,8,7,5] [] [] t117899 = true := by
  decide +kernel
def t117898 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t117898_ok : checkTreeNode 12 85 12 [1,2,0,0,9,4,6,0,8,7,5] [11] [] t117898 = true := by
  decide +kernel
def t117897 : CertTree := (.dual 9999 [(145,p 0x2641483c718838c2),(869,p 0x1e394824418820c2),(435,p 0x1e314824418820c2)] [])
theorem t117897_ok : checkTreeNode 12 85 12 [1,2,0,9,0,4,6,11,8,7,5] [] [] t117897 = true := by
  decide +kernel
def t117896 : CertTree := (.conflictDup 3 5 8 11)
theorem t117896_ok : checkTreeNode 12 85 12 [1,2,0,9,11,4,6,0,8,7,5] [] [] t117896 = true := by
  decide +kernel
def t117895 : CertTree := (.conflictDup 2 4 8 11)
theorem t117895_ok : checkTreeNode 12 85 12 [1,2,11,9,0,4,6,0,8,7,5] [] [] t117895 = true := by
  decide +kernel
def t117894 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117894_ok : checkTreeNode 12 85 12 [1,2,0,9,0,4,6,0,8,7,5] [11] [] t117894 = true := by
  decide +kernel
def t117893 : CertTree := (.conflictDup 5 8 8 10)
theorem t117893_ok : checkTreeNode 12 85 12 [1,2,0,9,0,4,6,8,11,7,5] [] [] t117893 = true := by
  decide +kernel
def t117892 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t117892_ok : checkTreeNode 12 85 12 [1,2,0,9,11,4,6,8,0,7,5] [] [] t117892 = true := by
  decide +kernel
def t117891 : CertTree := (.conflictDup 0 3 6 8)
theorem t117891_ok : checkTreeNode 12 85 12 [1,2,11,9,0,4,6,8,0,7,5] [] [] t117891 = true := by
  decide +kernel
def t117890 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t117890_ok : checkTreeNode 12 85 12 [1,2,0,9,0,4,6,8,0,7,5] [11] [] t117890 = true := by
  decide +kernel
def t117889 : CertTree := (.conflictDup 5 8 8 11)
theorem t117889_ok : checkTreeNode 12 85 12 [1,2,0,8,0,4,6,11,9,7,5] [] [] t117889 = true := by
  decide +kernel
def t117888 : CertTree := (.conflictDup 4 7 8 11)
theorem t117888_ok : checkTreeNode 12 85 12 [1,2,0,8,11,4,6,0,9,7,5] [] [] t117888 = true := by
  decide +kernel
def t117887 : CertTree := (.conflictDup 1 4 8 11)
theorem t117887_ok : checkTreeNode 12 85 12 [1,2,11,8,0,4,6,0,9,7,5] [] [] t117887 = true := by
  decide +kernel
def t117886 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117886_ok : checkTreeNode 12 85 12 [1,2,0,8,0,4,6,0,9,7,5] [11] [] t117886 = true := by
  decide +kernel
def t117885 : CertTree := (.dual 9999 [(145,p 0x2641483c718838c2),(869,p 0x1e394824418820c2),(435,p 0x1e314824418820c2)] [])
theorem t117885_ok : checkTreeNode 12 85 12 [1,2,0,8,0,4,6,9,11,7,5] [] [] t117885 = true := by
  decide +kernel
def t117884 : CertTree := (.conflictDup 4 6 6 8)
theorem t117884_ok : checkTreeNode 12 85 12 [1,2,0,8,11,4,6,9,0,7,5] [] [] t117884 = true := by
  decide +kernel
def t117883 : CertTree := (.conflictDup 2 4 5 8)
theorem t117883_ok : checkTreeNode 12 85 12 [1,2,11,8,0,4,6,9,0,7,5] [] [] t117883 = true := by
  decide +kernel
def t117882 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t117882_ok : checkTreeNode 12 85 12 [1,2,0,8,0,4,6,9,0,7,5] [11] [] t117882 = true := by
  decide +kernel
def t117881 : CertTree := (.dual 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(333,p 0x1a3148)] [])
theorem t117881_ok : checkTreeNode 12 85 12 [1,2,0,9,0,4,6,11,7,8,5] [] [] t117881 = true := by
  decide +kernel
def t117880 : CertTree := (.conflictDup 3 5 8 11)
theorem t117880_ok : checkTreeNode 12 85 12 [1,2,0,9,11,4,6,0,7,8,5] [] [] t117880 = true := by
  decide +kernel
def t117879 : CertTree := (.conflictDup 1 3 9 11)
theorem t117879_ok : checkTreeNode 12 85 12 [1,2,11,9,0,4,6,0,7,8,5] [] [] t117879 = true := by
  decide +kernel
def t117878 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117878_ok : checkTreeNode 12 85 12 [1,2,0,9,0,4,6,0,7,8,5] [11] [] t117878 = true := by
  decide +kernel
def t117877 : CertTree := (.conflictDup 5 8 8 11)
theorem t117877_ok : checkTreeNode 12 85 12 [1,2,0,8,0,4,6,11,7,9,5] [] [] t117877 = true := by
  decide +kernel
def t117876 : CertTree := (.conflictDup 4 7 8 11)
theorem t117876_ok : checkTreeNode 12 85 12 [1,2,0,8,11,4,6,0,7,9,5] [] [] t117876 = true := by
  decide +kernel
def t117875 : CertTree := (.conflictDup 0 3 9 11)
theorem t117875_ok : checkTreeNode 12 85 12 [1,2,11,8,0,4,6,0,7,9,5] [] [] t117875 = true := by
  decide +kernel
def t117874 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117874_ok : checkTreeNode 12 85 12 [1,2,0,8,0,4,6,0,7,9,5] [11] [] t117874 = true := by
  decide +kernel
def t117873 : CertTree := (.conflictDup 6 8 8 10)
theorem t117873_ok : checkTreeNode 12 85 12 [1,2,0,7,0,4,6,11,9,8,5] [] [] t117873 = true := by
  decide +kernel
def t117872 : CertTree := (.conflictDup 3 6 8 11)
theorem t117872_ok : checkTreeNode 12 85 12 [1,2,0,7,11,4,6,0,9,8,5] [] [] t117872 = true := by
  decide +kernel
def t117871 : CertTree := (.conflictDup 1 3 9 11)
theorem t117871_ok : checkTreeNode 12 85 12 [1,2,11,7,0,4,6,0,9,8,5] [] [] t117871 = true := by
  decide +kernel
def t117870 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117870_ok : checkTreeNode 12 85 12 [1,2,0,7,0,4,6,0,9,8,5] [11] [] t117870 = true := by
  decide +kernel
def t117869 : CertTree := (.conflictDup 5 8 8 10)
theorem t117869_ok : checkTreeNode 12 85 12 [1,2,0,7,0,4,6,9,11,8,5] [] [] t117869 = true := by
  decide +kernel
def t117868 : CertTree := (.conflictDup 4 6 6 8)
theorem t117868_ok : checkTreeNode 12 85 12 [1,2,0,7,11,4,6,9,0,8,5] [] [] t117868 = true := by
  decide +kernel
def t117867 : CertTree := (.conflictDup 1 3 9 11)
theorem t117867_ok : checkTreeNode 12 85 12 [1,2,11,7,0,4,6,9,0,8,5] [] [] t117867 = true := by
  decide +kernel
def t117866 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t117866_ok : checkTreeNode 12 85 12 [1,2,0,7,0,4,6,9,0,8,5] [11] [] t117866 = true := by
  decide +kernel
def t79705 : CertTree := (.conflictDup 5 8 8 11)
theorem t79705_ok : checkTreeNode 12 85 11 [1,2,0,0,9,4,10,6,8,7,5] [] [] t79705 = true := by
  decide +kernel
def t79704 : CertTree := (.branch false t117902 [(2,t117903),(6,t117904)])
theorem t79704_ok : checkTreeNode 12 85 11 [1,2,0,10,9,4,0,6,8,7,5] [] [] t79704 = true := by
  dsimp only [t79704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117902_ok,t117903_ok,t117904_ok]
  decide +kernel
def t79703 : CertTree := (.conflictDup 1 3 9 11)
theorem t79703_ok : checkTreeNode 12 85 11 [1,2,10,0,9,4,0,6,8,7,5] [] [] t79703 = true := by
  decide +kernel
def t79702 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79702_ok : checkTreeNode 12 85 11 [1,2,0,0,9,4,0,6,8,7,5] [10] [] t79702 = true := by
  decide +kernel
def t79701 : CertTree := (.conflictDup 5 8 8 11)
theorem t79701_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,10,6,8,7,5] [] [] t79701 = true := by
  decide +kernel
def t79700 : CertTree := (.conflictDup 4 6 7 9)
theorem t79700_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,0,6,8,7,5] [] [] t79700 = true := by
  decide +kernel
def t79699 : CertTree := (.conflictDup 1 3 9 11)
theorem t79699_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,0,6,8,7,5] [] [] t79699 = true := by
  decide +kernel
def t79698 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79698_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,0,6,8,7,5] [10] [] t79698 = true := by
  decide +kernel
def t79697 : CertTree := (.conflictDup 6 8 8 10)
theorem t79697_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,10,6,9,7,5] [] [] t79697 = true := by
  decide +kernel
def t79696 : CertTree := (.conflictDup 3 6 7 10)
theorem t79696_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,0,6,9,7,5] [] [] t79696 = true := by
  decide +kernel
def t79695 : CertTree := (.conflictDup 1 3 9 11)
theorem t79695_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,0,6,9,7,5] [] [] t79695 = true := by
  decide +kernel
def t79694 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79694_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,0,6,9,7,5] [10] [] t79694 = true := by
  decide +kernel
def t79693 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79693_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,6,10,7,5] [] [] t79693 = true := by
  decide +kernel
def t79692 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79692_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,9,6,0,7,5] [] [] t79692 = true := by
  decide +kernel
def t79691 : CertTree := (.conflictDup 1 3 9 11)
theorem t79691_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,9,6,0,7,5] [] [] t79691 = true := by
  decide +kernel
def t79690 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79690_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,6,0,7,5] [10] [] t79690 = true := by
  decide +kernel
def t79689 : CertTree := (.conflictDup 3 5 8 10)
theorem t79689_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,6,10,7,5] [] [] t79689 = true := by
  decide +kernel
def t79688 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79688_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,10,6,0,7,5] [] [] t79688 = true := by
  decide +kernel
def t79687 : CertTree := (.conflictDup 1 3 9 11)
theorem t79687_ok : checkTreeNode 12 85 11 [1,2,10,8,9,4,0,6,0,7,5] [] [] t79687 = true := by
  decide +kernel
def t79686 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79686_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,6,0,7,5] [10] [] t79686 = true := by
  decide +kernel
def t79685 : CertTree := (.conflictDup 5 7 9 11)
theorem t79685_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,10,6,7,9,5] [] [] t79685 = true := by
  decide +kernel
def t79684 : CertTree := (.conflictDup 3 6 7 10)
theorem t79684_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,0,6,7,9,5] [] [] t79684 = true := by
  decide +kernel
def t79683 : CertTree := (.conflictDup 0 3 7 9)
theorem t79683_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,0,6,7,9,5] [] [] t79683 = true := by
  decide +kernel
def t79682 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79682_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,0,6,7,9,5] [10] [] t79682 = true := by
  decide +kernel
def t79681 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t79681_ok : checkTreeNode 12 85 11 [1,2,0,0,7,4,10,6,9,8,5] [] [] t79681 = true := by
  decide +kernel
def t79680 : CertTree := (.conflictDup 3 5 8 10)
theorem t79680_ok : checkTreeNode 12 85 11 [1,2,0,10,7,4,0,6,9,8,5] [] [] t79680 = true := by
  decide +kernel
def t79679 : CertTree := (.conflictDup 0 3 9 11)
theorem t79679_ok : checkTreeNode 12 85 11 [1,2,10,0,7,4,0,6,9,8,5] [] [] t79679 = true := by
  decide +kernel
def t79678 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79678_ok : checkTreeNode 12 85 11 [1,2,0,0,7,4,0,6,9,8,5] [10] [] t79678 = true := by
  decide +kernel
def t79677 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79677_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,10,6,9,8,5] [] [] t79677 = true := by
  decide +kernel
def t79676 : CertTree := (.conflictDup 3 5 8 10)
theorem t79676_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,0,6,9,8,5] [] [] t79676 = true := by
  decide +kernel
def t79675 : CertTree := (.conflictDup 0 3 9 11)
theorem t79675_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,0,6,9,8,5] [] [] t79675 = true := by
  decide +kernel
def t79674 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79674_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,0,6,9,8,5] [10] [] t79674 = true := by
  decide +kernel
def t79673 : CertTree := (.branch false t117898 [(2,t117899),(3,t117900),(7,t117901)])
theorem t79673_ok : checkTreeNode 12 85 11 [1,2,0,0,9,4,6,0,8,7,5] [] [] t79673 = true := by
  dsimp only [t79673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117898_ok,t117899_ok,t117900_ok,t117901_ok]
  decide +kernel
def t79672 : CertTree := (.branch false t117894 [(2,t117895),(4,t117896),(7,t117897)])
theorem t79672_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,6,0,8,7,5] [] [] t79672 = true := by
  dsimp only [t79672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117894_ok,t117895_ok,t117896_ok,t117897_ok]
  decide +kernel
def t79671 : CertTree := (.branch false t117890 [(2,t117891),(4,t117892),(8,t117893)])
theorem t79671_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,6,8,0,7,5] [] [] t79671 = true := by
  dsimp only [t79671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117890_ok,t117891_ok,t117892_ok,t117893_ok]
  decide +kernel
def t79670 : CertTree := (.branch false t117886 [(2,t117887),(4,t117888),(7,t117889)])
theorem t79670_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,6,0,9,7,5] [] [] t79670 = true := by
  dsimp only [t79670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117886_ok,t117887_ok,t117888_ok,t117889_ok]
  decide +kernel
def t79669 : CertTree := (.branch false t117882 [(2,t117883),(4,t117884),(8,t117885)])
theorem t79669_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,6,9,0,7,5] [] [] t79669 = true := by
  dsimp only [t79669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117882_ok,t117883_ok,t117884_ok,t117885_ok]
  decide +kernel
def t79668 : CertTree := (.branch false t117878 [(2,t117879),(4,t117880),(7,t117881)])
theorem t79668_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,6,0,7,8,5] [] [] t79668 = true := by
  dsimp only [t79668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117878_ok,t117879_ok,t117880_ok,t117881_ok]
  decide +kernel
def t79667 : CertTree := (.branch false t117874 [(2,t117875),(4,t117876),(7,t117877)])
theorem t79667_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,6,0,7,9,5] [] [] t79667 = true := by
  dsimp only [t79667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117874_ok,t117875_ok,t117876_ok,t117877_ok]
  decide +kernel
def t79666 : CertTree := (.branch false t117870 [(2,t117871),(4,t117872),(7,t117873)])
theorem t79666_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,6,0,9,8,5] [] [] t79666 = true := by
  dsimp only [t79666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117870_ok,t117871_ok,t117872_ok,t117873_ok]
  decide +kernel
def t79665 : CertTree := (.branch false t117866 [(2,t117867),(4,t117868),(8,t117869)])
theorem t79665_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,6,9,0,8,5] [] [] t79665 = true := by
  dsimp only [t79665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117866_ok,t117867_ok,t117868_ok,t117869_ok]
  decide +kernel
def t43839 : CertTree := (.conflictDup 6 8 8 10)
theorem t43839_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,9,6,8,7,5] [] [] t43839 = true := by
  decide +kernel
def t43838 : CertTree := (.branch false t79702 [(2,t79703),(3,t79704),(6,t79705)])
theorem t43838_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,0,6,8,7,5] [] [] t43838 = true := by
  dsimp only [t43838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79702_ok,t79703_ok,t79704_ok,t79705_ok]
  decide +kernel
def t43837 : CertTree := (.branch false t79698 [(2,t79699),(4,t79700),(6,t79701)])
theorem t43837_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,0,6,8,7,5] [] [] t43837 = true := by
  dsimp only [t43837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79698_ok,t79699_ok,t79700_ok,t79701_ok]
  decide +kernel
def t43836 : CertTree := (.conflictDup 0 3 9 11)
theorem t43836_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,0,6,8,7,5] [] [] t43836 = true := by
  decide +kernel
def t43835 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t43835_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,0,6,8,7,5] [9] [] t43835 = true := by
  decide +kernel
def t43834 : CertTree := (.branch false t79694 [(2,t79695),(4,t79696),(6,t79697)])
theorem t43834_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,6,9,7,5] [] [] t43834 = true := by
  dsimp only [t43834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79694_ok,t79695_ok,t79696_ok,t79697_ok]
  decide +kernel
def t43833 : CertTree := (.branch false t79690 [(2,t79691),(4,t79692),(8,t79693)])
theorem t43833_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,6,0,7,5] [] [] t43833 = true := by
  dsimp only [t43833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79690_ok,t79691_ok,t79692_ok,t79693_ok]
  decide +kernel
def t43832 : CertTree := (.branch false t79686 [(2,t79687),(6,t79688),(8,t79689)])
theorem t43832_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,6,0,7,5] [] [] t43832 = true := by
  dsimp only [t43832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79686_ok,t79687_ok,t79688_ok,t79689_ok]
  decide +kernel
def t43831 : CertTree := (.conflictDup 0 3 9 11)
theorem t43831_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,6,0,7,5] [] [] t43831 = true := by
  decide +kernel
def t43830 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43830_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,6,0,7,5] [9] [] t43830 = true := by
  decide +kernel
def t43829 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t43829_ok : checkTreeNode 12 85 10 [1,2,8,0,0,4,0,6,9,7,5] [] [] t43829 = true := by
  decide +kernel
def t43828 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t43828_ok : checkTreeNode 12 85 10 [1,2,8,0,0,4,9,6,0,7,5] [] [] t43828 = true := by
  decide +kernel
def t43827 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t43827_ok : checkTreeNode 12 85 10 [1,2,8,0,9,4,0,6,0,7,5] [] [] t43827 = true := by
  decide +kernel
def t43826 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e3148),(714,p 0x992941120e61a3148)] [])
theorem t43826_ok : checkTreeNode 12 85 10 [1,2,8,9,0,4,0,6,0,7,5] [] [] t43826 = true := by
  decide +kernel
def t43825 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t43825_ok : checkTreeNode 12 85 10 [1,2,8,0,0,4,0,6,0,7,5] [9] [] t43825 = true := by
  decide +kernel
def t43824 : CertTree := (.branch false t79682 [(2,t79683),(3,t79684),(6,t79685)])
theorem t43824_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,6,7,9,5] [] [] t43824 = true := by
  dsimp only [t43824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79682_ok,t79683_ok,t79684_ok,t79685_ok]
  decide +kernel
def t43823 : CertTree := (.conflictDup 5 7 7 9)
theorem t43823_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,9,6,7,0,5] [] [] t43823 = true := by
  decide +kernel
def t43822 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b94730939441c834618830c2),(416,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t43822_ok : checkTreeNode 12 85 10 [1,2,0,9,8,4,0,6,7,0,5] [] [] t43822 = true := by
  decide +kernel
def t43821 : CertTree := (.conflictDup 0 3 4 6)
theorem t43821_ok : checkTreeNode 12 85 10 [1,2,9,0,8,4,0,6,7,0,5] [] [] t43821 = true := by
  decide +kernel
def t43820 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43820_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,6,7,0,5] [9] [] t43820 = true := by
  decide +kernel
def t43819 : CertTree := (.branch false t79678 [(2,t79679),(3,t79680),(6,t79681)])
theorem t43819_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,6,9,8,5] [] [] t43819 = true := by
  dsimp only [t43819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79678_ok,t79679_ok,t79680_ok,t79681_ok]
  decide +kernel
def t43818 : CertTree := (.conflictDup 5 7 9 11)
theorem t43818_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,9,6,0,8,5] [] [] t43818 = true := by
  decide +kernel
def t43817 : CertTree := (.dual 9998 [(278,p 0x5cb4a0b94730939441c834618830c2),(555,p 0x5cb4a0a92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t43817_ok : checkTreeNode 12 85 10 [1,2,0,9,7,4,0,6,0,8,5] [] [] t43817 = true := by
  decide +kernel
def t43816 : CertTree := (.conflictDup 1 3 4 6)
theorem t43816_ok : checkTreeNode 12 85 10 [1,2,9,0,7,4,0,6,0,8,5] [] [] t43816 = true := by
  decide +kernel
def t43815 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43815_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,6,0,8,5] [9] [] t43815 = true := by
  decide +kernel
def t43814 : CertTree := (.conflictDup 7 9 9 11)
theorem t43814_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,6,8,9,5] [] [] t43814 = true := by
  decide +kernel
def t43813 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43813_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,9,6,8,0,5] [] [] t43813 = true := by
  decide +kernel
def t43812 : CertTree := (.dual 10004 [(385,p 0xb96a48b520b94730939441c834618830c2),(769,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t43812_ok : checkTreeNode 12 85 10 [1,2,0,9,7,4,0,6,8,0,5] [] [] t43812 = true := by
  decide +kernel
def t43811 : CertTree := (.conflictDup 1 3 4 6)
theorem t43811_ok : checkTreeNode 12 85 10 [1,2,9,0,7,4,0,6,8,0,5] [] [] t43811 = true := by
  decide +kernel
def t43810 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43810_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,6,8,0,5] [9] [] t43810 = true := by
  decide +kernel
def t43809 : CertTree := (.branch false t79674 [(2,t79675),(4,t79676),(6,t79677)])
theorem t43809_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,6,9,8,5] [] [] t43809 = true := by
  dsimp only [t43809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79674_ok,t79675_ok,t79676_ok,t79677_ok]
  decide +kernel
def t43808 : CertTree := (.conflictDup 5 7 9 11)
theorem t43808_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,6,0,8,5] [] [] t43808 = true := by
  decide +kernel
def t43807 : CertTree := (.conflictDup 4 6 9 11)
theorem t43807_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,6,0,8,5] [] [] t43807 = true := by
  decide +kernel
def t43806 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e3148),(714,p 0x992941120e61a3148)] [])
theorem t43806_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,6,0,8,5] [] [] t43806 = true := by
  decide +kernel
def t43805 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43805_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,6,0,8,5] [9] [] t43805 = true := by
  decide +kernel
def t43804 : CertTree := (.conflictDup 7 9 9 11)
theorem t43804_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,6,8,9,5] [] [] t43804 = true := by
  decide +kernel
def t43803 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43803_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,6,8,0,5] [] [] t43803 = true := by
  decide +kernel
def t43802 : CertTree := (.dual 10004 [(385,p 0xb96a48b520b94730939441c834618830c2),(769,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t43802_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,6,8,0,5] [] [] t43802 = true := by
  decide +kernel
def t43801 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t43801_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,6,8,0,5] [] [] t43801 = true := by
  decide +kernel
def t43800 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t43800_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,6,8,0,5] [9] [] t43800 = true := by
  decide +kernel
def t43799 : CertTree := (.conflictDup 6 8 8 10)
theorem t43799_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,6,9,8,7,5] [] [] t43799 = true := by
  decide +kernel
def t43798 : CertTree := (.advance 5 7 t79673)
theorem t43798_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,6,0,8,7,5] [] [] t43798 = true := by
  dsimp only [t43798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79673_ok]
  decide +kernel
def t43797 : CertTree := (.advance 5 7 t79672)
theorem t43797_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,6,0,8,7,5] [] [] t43797 = true := by
  dsimp only [t43797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79672_ok]
  decide +kernel
def t43796 : CertTree := (.conflictDup 0 3 9 11)
theorem t43796_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,6,0,8,7,5] [] [] t43796 = true := by
  decide +kernel
def t43795 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43795_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,6,0,8,7,5] [9] [] t43795 = true := by
  decide +kernel
def t43794 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t43794_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,6,8,9,7,5] [] [] t43794 = true := by
  decide +kernel
def t43793 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43793_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,6,8,0,7,5] [] [] t43793 = true := by
  decide +kernel
def t43792 : CertTree := (.advance 5 7 t79671)
theorem t43792_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,6,8,0,7,5] [] [] t43792 = true := by
  dsimp only [t43792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79671_ok]
  decide +kernel
def t43791 : CertTree := (.conflictDup 0 3 9 11)
theorem t43791_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,6,8,0,7,5] [] [] t43791 = true := by
  decide +kernel
def t43790 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t43790_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,6,8,0,7,5] [9] [] t43790 = true := by
  decide +kernel
def t43789 : CertTree := (.advance 5 7 t79670)
theorem t43789_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,6,0,9,7,5] [] [] t43789 = true := by
  dsimp only [t43789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79670_ok]
  decide +kernel
def t43788 : CertTree := (.advance 5 7 t79669)
theorem t43788_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,6,9,0,7,5] [] [] t43788 = true := by
  dsimp only [t43788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79669_ok]
  decide +kernel
def t43787 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t43787_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,6,0,0,7,5] [] [] t43787 = true := by
  decide +kernel
def t43786 : CertTree := (.conflictDup 0 3 9 11)
theorem t43786_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,6,0,0,7,5] [] [] t43786 = true := by
  decide +kernel
def t43785 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43785_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,6,0,0,7,5] [9] [] t43785 = true := by
  decide +kernel
def t43784 : CertTree := (.conflictDup 6 8 8 10)
theorem t43784_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,6,9,7,8,5] [] [] t43784 = true := by
  decide +kernel
def t43783 : CertTree := (.conflictDup 4 6 9 11)
theorem t43783_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,6,0,7,8,5] [] [] t43783 = true := by
  decide +kernel
def t43782 : CertTree := (.advance 5 7 t79668)
theorem t43782_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,6,0,7,8,5] [] [] t43782 = true := by
  dsimp only [t43782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79668_ok]
  decide +kernel
def t43781 : CertTree := (.dual 10000 [(909,p 0x2e4a0e25061e68841842082102),(2727,p 0x21081a2108),(1819,p 0x2108)] [])
theorem t43781_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,6,0,7,8,5] [] [] t43781 = true := by
  decide +kernel
def t43780 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43780_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,6,0,7,8,5] [9] [] t43780 = true := by
  decide +kernel
def t43779 : CertTree := (.advance 5 7 t79667)
theorem t43779_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,6,0,7,9,5] [] [] t43779 = true := by
  dsimp only [t43779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79667_ok]
  decide +kernel
def t43778 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43778_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,6,9,7,0,5] [] [] t43778 = true := by
  decide +kernel
def t43777 : CertTree := (.dual 10002 [(1111,p 0x2e5a9254941c4a0c24418820c2),(556,p 0x2e5a924c841c420c24418820c2),(2222,p 0x5294)] [])
theorem t43777_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,6,0,7,0,5] [] [] t43777 = true := by
  decide +kernel
def t43776 : CertTree := (.dual 10005 [(149,p 0xb96a4972d071683131ca40e51872883942),(544,p 0x172d4926420e21061e3148),(1386,p 0x5cb5249908388418394a),(198,p 0xb96a488420394a)] [])
theorem t43776_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,6,0,7,0,5] [] [] t43776 = true := by
  decide +kernel
def t43775 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t43775_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,6,0,7,0,5] [9] [] t43775 = true := by
  decide +kernel
def t43774 : CertTree := (.advance 5 7 t79666)
theorem t43774_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,6,0,9,8,5] [] [] t43774 = true := by
  dsimp only [t43774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79666_ok]
  decide +kernel
def t43773 : CertTree := (.advance 5 7 t79665)
theorem t43773_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,6,9,0,8,5] [] [] t43773 = true := by
  dsimp only [t43773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79665_ok]
  decide +kernel
def t43772 : CertTree := (.conflictDup 4 6 9 11)
theorem t43772_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,6,0,0,8,5] [] [] t43772 = true := by
  decide +kernel
def t43771 : CertTree := (.dual 10003 [(93,p 0xbae4a0e2506223148),(1388,p 0xba6420e21061e3148),(834,p 0x2e9908388418394a),(278,p 0x264210)] [])
theorem t43771_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,6,0,0,8,5] [] [] t43771 = true := by
  decide +kernel
def t43770 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43770_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,6,0,0,8,5] [9] [] t43770 = true := by
  decide +kernel
def t22148 : CertTree := (.branch false t43835 [(2,t43836),(3,t43837),(4,t43838),(6,t43839)])
theorem t22148_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,6,8,7,5] [] [] t22148 = true := by
  dsimp only [t22148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43835_ok,t43836_ok,t43837_ok,t43838_ok,t43839_ok]
  decide +kernel
def t22147 : CertTree := (.conflictDup 5 7 9 11)
theorem t22147_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,6,0,7,5] [] [] t22147 = true := by
  decide +kernel
def t22146 : CertTree := (.conflictDup 4 6 9 11)
theorem t22146_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,6,0,7,5] [] [] t22146 = true := by
  decide +kernel
def t22145 : CertTree := (.branch false t43830 [(2,t43831),(4,t43832),(6,t43833),(8,t43834)])
theorem t22145_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,6,0,7,5] [] [] t22145 = true := by
  dsimp only [t22145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43830_ok,t43831_ok,t43832_ok,t43833_ok,t43834_ok]
  decide +kernel
def t22144 : CertTree := (.branch false t43825 [(3,t43826),(4,t43827),(6,t43828),(8,t43829)])
theorem t22144_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,6,0,7,5] [] [] t22144 = true := by
  dsimp only [t22144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43825_ok,t43826_ok,t43827_ok,t43828_ok,t43829_ok]
  decide +kernel
def t22143 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22143_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,6,0,7,5] [8] [] t22143 = true := by
  decide +kernel
def t22142 : CertTree := (.conflictDup 7 9 9 11)
theorem t22142_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,6,7,8,5] [] [] t22142 = true := by
  decide +kernel
def t22141 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22141_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,6,7,0,5] [] [] t22141 = true := by
  decide +kernel
def t22140 : CertTree := (.branch false t43820 [(2,t43821),(3,t43822),(6,t43823),(9,t43824)])
theorem t22140_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,6,7,0,5] [] [] t22140 = true := by
  dsimp only [t22140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43820_ok,t43821_ok,t43822_ok,t43823_ok,t43824_ok]
  decide +kernel
def t22139 : CertTree := (.dual 4999 [(52,p 0x172d4916a41728e626414834618830c2),(52,p 0x172d4916a41524e622394834618830c2),(625,p 0x172d4916a41320e61e314824418820c2),(417,p 0xa528294a)] [])
theorem t22139_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,6,7,0,5] [] [] t22139 = true := by
  decide +kernel
def t22138 : CertTree := (.dual 9998 [(313,p 0x172d4916a41324e62268a41842082102),(312,p 0x172d4916a41320e61e68a41842082102),(937,p 0x172d4916a41320e61e68841842082102),(625,p 0xa528314a)] [])
theorem t22138_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,6,7,0,5] [] [] t22138 = true := by
  decide +kernel
def t22137 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t22137_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,6,7,0,5] [8] [] t22137 = true := by
  decide +kernel
def t22136 : CertTree := (.conflictDup 6 8 9 11)
theorem t22136_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,6,0,8,5] [] [] t22136 = true := by
  decide +kernel
def t22135 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22135_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,6,8,0,5] [] [] t22135 = true := by
  decide +kernel
def t22134 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t22134_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,7,6,0,0,5] [] [] t22134 = true := by
  decide +kernel
def t22133 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22133_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,7,6,0,0,5] [] [] t22133 = true := by
  decide +kernel
def t22132 : CertTree := (.conflictDup 0 3 5 7)
theorem t22132_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,7,6,0,0,5] [] [] t22132 = true := by
  decide +kernel
def t22131 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22131_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,6,0,0,5] [8] [] t22131 = true := by
  decide +kernel
def t22130 : CertTree := (.branch false t43815 [(2,t43816),(3,t43817),(6,t43818),(8,t43819)])
theorem t22130_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,6,0,8,5] [] [] t22130 = true := by
  dsimp only [t22130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43815_ok,t43816_ok,t43817_ok,t43818_ok,t43819_ok]
  decide +kernel
def t22129 : CertTree := (.branch false t43810 [(2,t43811),(3,t43812),(6,t43813),(9,t43814)])
theorem t22129_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,6,8,0,5] [] [] t22129 = true := by
  dsimp only [t22129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43810_ok,t43811_ok,t43812_ok,t43813_ok,t43814_ok]
  decide +kernel
def t22128 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t22128_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,8,6,0,0,5] [] [] t22128 = true := by
  decide +kernel
def t22127 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t22127_ok : checkTreeNode 12 85 9 [1,2,0,8,7,4,0,6,0,0,5] [] [] t22127 = true := by
  decide +kernel
def t22126 : CertTree := (.conflictDup 0 3 4 6)
theorem t22126_ok : checkTreeNode 12 85 9 [1,2,8,0,7,4,0,6,0,0,5] [] [] t22126 = true := by
  decide +kernel
def t22125 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t22125_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,6,0,0,5] [8] [] t22125 = true := by
  decide +kernel
def t22124 : CertTree := (.branch false t43805 [(2,t43806),(4,t43807),(6,t43808),(8,t43809)])
theorem t22124_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,6,0,8,5] [] [] t22124 = true := by
  dsimp only [t22124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43805_ok,t43806_ok,t43807_ok,t43808_ok,t43809_ok]
  decide +kernel
def t22123 : CertTree := (.branch false t43800 [(2,t43801),(4,t43802),(6,t43803),(9,t43804)])
theorem t22123_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,6,8,0,5] [] [] t22123 = true := by
  dsimp only [t22123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43800_ok,t43801_ok,t43802_ok,t43803_ok,t43804_ok]
  decide +kernel
def t22122 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22122_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,8,6,0,0,5] [] [] t22122 = true := by
  decide +kernel
def t22121 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t22121_ok : checkTreeNode 12 85 9 [1,2,0,7,8,4,0,6,0,0,5] [] [] t22121 = true := by
  decide +kernel
def t22120 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t22120_ok : checkTreeNode 12 85 9 [1,2,8,7,0,4,0,6,0,0,5] [] [] t22120 = true := by
  decide +kernel
def t22119 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t22119_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,6,0,0,5] [8] [] t22119 = true := by
  decide +kernel
def t22118 : CertTree := (.branch false t43795 [(2,t43796),(3,t43797),(4,t43798),(7,t43799)])
theorem t22118_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,0,8,7,5] [] [] t22118 = true := by
  dsimp only [t22118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43795_ok,t43796_ok,t43797_ok,t43798_ok,t43799_ok]
  decide +kernel
def t22117 : CertTree := (.branch false t43790 [(2,t43791),(3,t43792),(4,t43793),(8,t43794)])
theorem t22117_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,8,0,7,5] [] [] t22117 = true := by
  dsimp only [t22117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43790_ok,t43791_ok,t43792_ok,t43793_ok,t43794_ok]
  decide +kernel
def t22116 : CertTree := (.conflictDup 4 6 9 11)
theorem t22116_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,6,0,0,7,5] [] [] t22116 = true := by
  decide +kernel
def t22115 : CertTree := (.branch false t43785 [(2,t43786),(4,t43787),(7,t43788),(8,t43789)])
theorem t22115_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,6,0,0,7,5] [] [] t22115 = true := by
  dsimp only [t22115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43785_ok,t43786_ok,t43787_ok,t43788_ok,t43789_ok]
  decide +kernel
def t22114 : CertTree := (.conflictDup 1 3 5 7)
theorem t22114_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,6,0,0,7,5] [] [] t22114 = true := by
  decide +kernel
def t22113 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t22113_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,0,0,7,5] [8] [] t22113 = true := by
  decide +kernel
def t22112 : CertTree := (.branch false t43780 [(2,t43781),(3,t43782),(4,t43783),(7,t43784)])
theorem t22112_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,0,7,8,5] [] [] t22112 = true := by
  dsimp only [t22112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43780_ok,t43781_ok,t43782_ok,t43783_ok,t43784_ok]
  decide +kernel
def t22111 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22111_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,8,7,0,5] [] [] t22111 = true := by
  decide +kernel
def t22110 : CertTree := (.dual 9999 [(476,p 0x172d492e5a0e2d061482913c718838c2),(476,p 0x5cb524990838b1c318818c2),(477,p 0x5cb524890838b1c318818c2)] [])
theorem t22110_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,6,0,7,0,5] [] [] t22110 = true := by
  decide +kernel
def t22109 : CertTree := (.branch false t43775 [(2,t43776),(4,t43777),(7,t43778),(9,t43779)])
theorem t22109_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,6,0,7,0,5] [] [] t22109 = true := by
  dsimp only [t22109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43775_ok,t43776_ok,t43777_ok,t43778_ok,t43779_ok]
  decide +kernel
def t22108 : CertTree := (.conflictDup 1 3 5 7)
theorem t22108_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,6,0,7,0,5] [] [] t22108 = true := by
  decide +kernel
def t22107 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22107_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,6,0,7,0,5] [8] [] t22107 = true := by
  decide +kernel
def t22106 : CertTree := (.branch false t43770 [(2,t43771),(4,t43772),(7,t43773),(8,t43774)])
theorem t22106_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,6,0,0,8,5] [] [] t22106 = true := by
  dsimp only [t22106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43770_ok,t43771_ok,t43772_ok,t43773_ok,t43774_ok]
  decide +kernel
def t22105 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22105_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,6,0,8,0,5] [] [] t22105 = true := by
  decide +kernel
def t22104 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22104_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,6,8,0,0,5] [] [] t22104 = true := by
  decide +kernel
def t22103 : CertTree := (.dual 10002 [(238,p 0x175d72d0716830941442083c718838c2),(714,p 0x5d754941c4a0c24418820c2),(358,p 0x5d74c841c420c24418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t22103_ok : checkTreeNode 12 85 9 [1,2,0,7,8,4,6,0,0,0,5] [] [] t22103 = true := by
  decide +kernel
def t22102 : CertTree := (.conflictDup 1 3 5 7)
theorem t22102_ok : checkTreeNode 12 85 9 [1,2,8,7,0,4,6,0,0,0,5] [] [] t22102 = true := by
  decide +kernel
def t22101 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t22101_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,6,0,0,0,5] [8] [] t22101 = true := by
  decide +kernel
def t10713 : CertTree := (.branch false t22143 [(2,t22144),(3,t22145),(4,t22146),(6,t22147),(8,t22148)])
theorem t10713_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,6,0,7,5] [] [] t10713 = true := by
  dsimp only [t10713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22143_ok,t22144_ok,t22145_ok,t22146_ok,t22147_ok,t22148_ok]
  decide +kernel
def t10712 : CertTree := (.branch false t22137 [(2,t22138),(3,t22139),(4,t22140),(6,t22141),(9,t22142)])
theorem t10712_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,6,7,0,5] [] [] t10712 = true := by
  dsimp only [t10712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22137_ok,t22138_ok,t22139_ok,t22140_ok,t22141_ok,t22142_ok]
  decide +kernel
def t10711 : CertTree := (.branch false t22131 [(2,t22132),(3,t22133),(4,t22134),(8,t22135),(9,t22136)])
theorem t10711_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,6,0,0,5] [] [] t10711 = true := by
  dsimp only [t10711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22131_ok,t22132_ok,t22133_ok,t22134_ok,t22135_ok,t22136_ok]
  decide +kernel
def t10710 : CertTree := (.branch false t22125 [(2,t22126),(3,t22127),(6,t22128),(8,t22129),(9,t22130)])
theorem t10710_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,6,0,0,5] [] [] t10710 = true := by
  dsimp only [t10710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22125_ok,t22126_ok,t22127_ok,t22128_ok,t22129_ok,t22130_ok]
  decide +kernel
def t10709 : CertTree := (.branch false t22119 [(2,t22120),(4,t22121),(6,t22122),(8,t22123),(9,t22124)])
theorem t10709_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,6,0,0,5] [] [] t10709 = true := by
  dsimp only [t10709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22119_ok,t22120_ok,t22121_ok,t22122_ok,t22123_ok,t22124_ok]
  decide +kernel
def t10708 : CertTree := (.dual 33 [(1,p 0x2eb96941324e62268c41862083102),(3,p 0x2eb94941120e61a58841842082102),(3,p 0x2e99294111ce61a2108),(1,p 0x2e992940f1ce61a2108),(2,p 0x2e4a521ce71a2108)] [])
theorem t10708_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,6,0,0,5] [] [] t10708 = true := by
  decide +kernel
def t10707 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t10707_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,6,0,0,5] [7] [] t10707 = true := by
  decide +kernel
def t10706 : CertTree := (.branch false t22113 [(2,t22114),(3,t22115),(4,t22116),(7,t22117),(8,t22118)])
theorem t10706_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,6,0,0,7,5] [] [] t10706 = true := by
  dsimp only [t10706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22113_ok,t22114_ok,t22115_ok,t22116_ok,t22117_ok,t22118_ok]
  decide +kernel
def t10705 : CertTree := (.branch false t22107 [(2,t22108),(3,t22109),(4,t22110),(7,t22111),(9,t22112)])
theorem t10705_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,6,0,7,0,5] [] [] t10705 = true := by
  dsimp only [t10705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22107_ok,t22108_ok,t22109_ok,t22110_ok,t22111_ok,t22112_ok]
  decide +kernel
def t10704 : CertTree := (.dual 9998 [(172,p 0x2eb96940b49c5a4c4d13c618830c2),(1035,p 0x2eb94940949c4a4c44d24418820c2),(517,p 0x2e4a523491c318818c2),(690,p 0xa5282108)] [])
theorem t10704_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,6,7,0,0,5] [] [] t10704 = true := by
  decide +kernel
def t10703 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10703_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,6,0,0,0,5] [] [] t10703 = true := by
  decide +kernel
def t10702 : CertTree := (.branch false t22101 [(2,t22102),(4,t22103),(7,t22104),(8,t22105),(9,t22106)])
theorem t10702_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,6,0,0,0,5] [] [] t10702 = true := by
  dsimp only [t10702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22101_ok,t22102_ok,t22103_ok,t22104_ok,t22105_ok,t22106_ok]
  decide +kernel
def t10701 : CertTree := (.conflictDup 0 3 5 7)
theorem t10701_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,6,0,0,0,5] [] [] t10701 = true := by
  decide +kernel
def t10700 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t10700_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,6,0,0,0,5] [7] [] t10700 = true := by
  decide +kernel
def t4377 : CertTree := (.branch false t10707 [(2,t10708),(3,t10709),(4,t10710),(6,t10711),(8,t10712),(9,t10713)])
theorem t4377_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,6,0,0,5] [] [] t4377 = true := by
  dsimp only [t4377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10707_ok,t10708_ok,t10709_ok,t10710_ok,t10711_ok,t10712_ok,t10713_ok]
  decide +kernel
def t4376 : CertTree := (.branch false t10700 [(2,t10701),(3,t10702),(4,t10703),(7,t10704),(8,t10705),(9,t10706)])
theorem t4376_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,6,0,0,0,5] [] [] t4376 = true := by
  dsimp only [t4376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10700_ok,t10701_ok,t10702_ok,t10703_ok,t10704_ok,t10705_ok,t10706_ok]
  decide +kernel
end Pure12L85
