import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180514 : CertTree := (.conflictDup 3 6 8 11)
theorem t180514_ok : checkTreeNode 12 85 13 [2,1,0,9,8,6,10,5,12,7,4] [] [] t180514 = true := by
  decide +kernel
def t180513 : CertTree := (.conflictDup 0 3 6 8)
theorem t180513_ok : checkTreeNode 12 85 13 [2,1,12,9,8,6,10,5,0,7,4] [] [] t180513 = true := by
  decide +kernel
def t180512 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180512_ok : checkTreeNode 12 85 13 [2,1,0,9,8,6,10,5,0,7,4] [12] [] t180512 = true := by
  decide +kernel
def t180511 : CertTree := (.conflictDup 3 6 7 10)
theorem t180511_ok : checkTreeNode 12 85 13 [2,1,0,8,10,6,9,5,12,7,4] [] [] t180511 = true := by
  decide +kernel
def t180510 : CertTree := (.conflictDup 2 4 5 8)
theorem t180510_ok : checkTreeNode 12 85 13 [2,1,12,8,10,6,9,5,0,7,4] [] [] t180510 = true := by
  decide +kernel
def t180509 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180509_ok : checkTreeNode 12 85 13 [2,1,0,8,10,6,9,5,0,7,4] [12] [] t180509 = true := by
  decide +kernel
def t149067 : CertTree := (.branch false t180512 [(2,t180513),(8,t180514)])
theorem t149067_ok : checkTreeNode 12 85 12 [2,1,0,9,8,6,10,5,0,7,4] [] [] t149067 = true := by
  dsimp only [t149067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180512_ok,t180513_ok,t180514_ok]
  decide +kernel
def t149066 : CertTree := (.branch false t180509 [(2,t180510),(8,t180511)])
theorem t149066_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,9,5,0,7,4] [] [] t149066 = true := by
  dsimp only [t149066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180509_ok,t180510_ok,t180511_ok]
  decide +kernel
def t149065 : CertTree := (.conflictDup 6 8 8 10)
theorem t149065_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,11,5,7,9,4] [] [] t149065 = true := by
  decide +kernel
def t149064 : CertTree := (.conflictDup 2 4 7 10)
theorem t149064_ok : checkTreeNode 12 85 12 [2,1,11,10,8,6,0,5,7,9,4] [] [] t149064 = true := by
  decide +kernel
def t149063 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149063_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,0,5,7,9,4] [11] [] t149063 = true := by
  decide +kernel
def t109783 : CertTree := (.conflictDup 4 7 8 11)
theorem t109783_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,6,5,10,8,4] [] [] t109783 = true := by
  decide +kernel
def t109782 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t109782_ok : checkTreeNode 12 85 11 [2,1,0,10,9,7,6,5,0,8,4] [] [] t109782 = true := by
  decide +kernel
def t109781 : CertTree := (.conflictDup 1 3 6 8)
theorem t109781_ok : checkTreeNode 12 85 11 [2,1,10,0,9,7,6,5,0,8,4] [] [] t109781 = true := by
  decide +kernel
def t109780 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109780_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,6,5,0,8,4] [10] [] t109780 = true := by
  decide +kernel
def t109779 : CertTree := (.conflictDup 5 8 8 10)
theorem t109779_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,6,5,10,8,4] [] [] t109779 = true := by
  decide +kernel
def t109778 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t109778_ok : checkTreeNode 12 85 11 [2,1,0,9,10,7,6,5,0,8,4] [] [] t109778 = true := by
  decide +kernel
def t109777 : CertTree := (.conflictDup 1 3 6 8)
theorem t109777_ok : checkTreeNode 12 85 11 [2,1,10,9,0,7,6,5,0,8,4] [] [] t109777 = true := by
  decide +kernel
def t109776 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109776_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,6,5,0,8,4] [10] [] t109776 = true := by
  decide +kernel
def t109775 : CertTree := (.conflictDup 4 7 8 11)
theorem t109775_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,6,5,10,8,4] [] [] t109775 = true := by
  decide +kernel
def t109774 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t109774_ok : checkTreeNode 12 85 11 [2,1,0,10,7,9,6,5,0,8,4] [] [] t109774 = true := by
  decide +kernel
def t109773 : CertTree := (.conflictDup 1 3 6 8)
theorem t109773_ok : checkTreeNode 12 85 11 [2,1,10,0,7,9,6,5,0,8,4] [] [] t109773 = true := by
  decide +kernel
def t109772 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109772_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,6,5,0,8,4] [10] [] t109772 = true := by
  decide +kernel
def t109771 : CertTree := (.conflictDup 5 7 7 9)
theorem t109771_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,6,5,10,8,4] [] [] t109771 = true := by
  decide +kernel
def t109770 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t109770_ok : checkTreeNode 12 85 11 [2,1,0,7,10,9,6,5,0,8,4] [] [] t109770 = true := by
  decide +kernel
def t109769 : CertTree := (.conflictDup 1 3 6 8)
theorem t109769_ok : checkTreeNode 12 85 11 [2,1,10,7,0,9,6,5,0,8,4] [] [] t109769 = true := by
  decide +kernel
def t109768 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109768_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,6,5,0,8,4] [10] [] t109768 = true := by
  decide +kernel
def t109767 : CertTree := (.conflictDup 5 8 8 10)
theorem t109767_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,6,5,10,9,4] [] [] t109767 = true := by
  decide +kernel
def t109766 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t109766_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,6,5,0,9,4] [] [] t109766 = true := by
  decide +kernel
def t109765 : CertTree := (.conflictDup 0 3 9 11)
theorem t109765_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,6,5,0,9,4] [] [] t109765 = true := by
  decide +kernel
def t109764 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109764_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,6,5,0,9,4] [10] [] t109764 = true := by
  decide +kernel
def t109763 : CertTree := (.conflictDup 4 6 7 9)
theorem t109763_ok : checkTreeNode 12 85 11 [2,1,0,0,9,6,8,5,10,7,4] [] [] t109763 = true := by
  decide +kernel
def t109762 : CertTree := (.conflictDup 3 5 5 8)
theorem t109762_ok : checkTreeNode 12 85 11 [2,1,0,10,9,6,8,5,0,7,4] [] [] t109762 = true := by
  decide +kernel
def t109761 : CertTree := (.conflictDup 1 3 9 11)
theorem t109761_ok : checkTreeNode 12 85 11 [2,1,10,0,9,6,8,5,0,7,4] [] [] t109761 = true := by
  decide +kernel
def t109760 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109760_ok : checkTreeNode 12 85 11 [2,1,0,0,9,6,8,5,0,7,4] [10] [] t109760 = true := by
  decide +kernel
def t109759 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t109759_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,8,5,10,7,4] [] [] t109759 = true := by
  decide +kernel
def t109758 : CertTree := (.conflictDup 3 5 5 8)
theorem t109758_ok : checkTreeNode 12 85 11 [2,1,0,9,10,6,8,5,0,7,4] [] [] t109758 = true := by
  decide +kernel
def t109757 : CertTree := (.conflictDup 1 3 9 11)
theorem t109757_ok : checkTreeNode 12 85 11 [2,1,10,9,0,6,8,5,0,7,4] [] [] t109757 = true := by
  decide +kernel
def t109756 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109756_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,8,5,0,7,4] [10] [] t109756 = true := by
  decide +kernel
def t109755 : CertTree := (.conflictDup 3 5 8 10)
theorem t109755_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,5,10,7,4] [] [] t109755 = true := by
  decide +kernel
def t109754 : CertTree := (.advance 9 11 t149067)
theorem t109754_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,10,5,0,7,4] [] [] t109754 = true := by
  dsimp only [t109754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149067_ok]
  decide +kernel
def t109753 : CertTree := (.conflictDup 1 3 9 11)
theorem t109753_ok : checkTreeNode 12 85 11 [2,1,10,9,8,6,0,5,0,7,4] [] [] t109753 = true := by
  decide +kernel
def t109752 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109752_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,5,0,7,4] [10] [] t109752 = true := by
  decide +kernel
def t109751 : CertTree := (.conflictDup 5 7 8 10)
theorem t109751_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,10,5,9,7,4] [] [] t109751 = true := by
  decide +kernel
def t109750 : CertTree := (.conflictDup 4 6 8 10)
theorem t109750_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,0,5,9,7,4] [] [] t109750 = true := by
  decide +kernel
def t109749 : CertTree := (.conflictDup 1 3 9 11)
theorem t109749_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,0,5,9,7,4] [] [] t109749 = true := by
  decide +kernel
def t109748 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109748_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,5,9,7,4] [10] [] t109748 = true := by
  decide +kernel
def t109747 : CertTree := (.conflictDup 5 7 7 9)
theorem t109747_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,9,5,10,7,4] [] [] t109747 = true := by
  decide +kernel
def t109746 : CertTree := (.advance 9 11 t149066)
theorem t109746_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,9,5,0,7,4] [] [] t109746 = true := by
  dsimp only [t109746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149066_ok]
  decide +kernel
def t109745 : CertTree := (.conflictDup 1 3 9 11)
theorem t109745_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,9,5,0,7,4] [] [] t109745 = true := by
  decide +kernel
def t109744 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109744_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,9,5,0,7,4] [10] [] t109744 = true := by
  decide +kernel
def t109743 : CertTree := (.conflictDup 3 5 8 10)
theorem t109743_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,0,5,10,7,4] [] [] t109743 = true := by
  decide +kernel
def t109742 : CertTree := (.conflictDup 4 6 6 8)
theorem t109742_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,10,5,0,7,4] [] [] t109742 = true := by
  decide +kernel
def t109741 : CertTree := (.conflictDup 1 3 9 11)
theorem t109741_ok : checkTreeNode 12 85 11 [2,1,10,8,9,6,0,5,0,7,4] [] [] t109741 = true := by
  decide +kernel
def t109740 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109740_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,0,5,0,7,4] [10] [] t109740 = true := by
  decide +kernel
def t109739 : CertTree := (.conflictDup 5 7 8 10)
theorem t109739_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,10,5,7,9,4] [] [] t109739 = true := by
  decide +kernel
def t109738 : CertTree := (.branch false t149063 [(2,t149064),(6,t149065)])
theorem t109738_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,0,5,7,9,4] [] [] t109738 = true := by
  dsimp only [t109738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149063_ok,t149064_ok,t149065_ok]
  decide +kernel
def t109737 : CertTree := (.conflictDup 0 3 9 11)
theorem t109737_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,0,5,7,9,4] [] [] t109737 = true := by
  decide +kernel
def t109736 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109736_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,0,5,7,9,4] [10] [] t109736 = true := by
  decide +kernel
def t109735 : CertTree := (.conflictDup 4 6 9 11)
theorem t109735_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,5,7,10,4] [] [] t109735 = true := by
  decide +kernel
def t109734 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109734_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,10,5,7,0,4] [] [] t109734 = true := by
  decide +kernel
def t109733 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t109733_ok : checkTreeNode 12 85 11 [2,1,10,9,8,6,0,5,7,0,4] [] [] t109733 = true := by
  decide +kernel
def t109732 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109732_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,5,7,0,4] [10] [] t109732 = true := by
  decide +kernel
def t109731 : CertTree := (.conflictDup 5 8 8 11)
theorem t109731_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,10,5,9,8,4] [] [] t109731 = true := by
  decide +kernel
def t109730 : CertTree := (.conflictDup 3 5 8 10)
theorem t109730_ok : checkTreeNode 12 85 11 [2,1,0,10,7,6,0,5,9,8,4] [] [] t109730 = true := by
  decide +kernel
def t109729 : CertTree := (.conflictDup 0 3 4 6)
theorem t109729_ok : checkTreeNode 12 85 11 [2,1,10,0,7,6,0,5,9,8,4] [] [] t109729 = true := by
  decide +kernel
def t109728 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109728_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,0,5,9,8,4] [10] [] t109728 = true := by
  decide +kernel
def t109727 : CertTree := (.conflictDup 4 7 8 11)
theorem t109727_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,9,5,10,8,4] [] [] t109727 = true := by
  decide +kernel
def t109726 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t109726_ok : checkTreeNode 12 85 11 [2,1,0,10,7,6,9,5,0,8,4] [] [] t109726 = true := by
  decide +kernel
def t109725 : CertTree := (.conflictDup 0 3 4 6)
theorem t109725_ok : checkTreeNode 12 85 11 [2,1,10,0,7,6,9,5,0,8,4] [] [] t109725 = true := by
  decide +kernel
def t109724 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109724_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,9,5,0,8,4] [10] [] t109724 = true := by
  decide +kernel
def t109723 : CertTree := (.conflictDup 3 6 8 11)
theorem t109723_ok : checkTreeNode 12 85 11 [2,1,0,9,7,6,0,5,10,8,4] [] [] t109723 = true := by
  decide +kernel
def t109722 : CertTree := (.conflictDup 3 5 5 7)
theorem t109722_ok : checkTreeNode 12 85 11 [2,1,0,9,7,6,10,5,0,8,4] [] [] t109722 = true := by
  decide +kernel
def t109721 : CertTree := (.conflictDup 0 3 4 6)
theorem t109721_ok : checkTreeNode 12 85 11 [2,1,10,9,7,6,0,5,0,8,4] [] [] t109721 = true := by
  decide +kernel
def t109720 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109720_ok : checkTreeNode 12 85 11 [2,1,0,9,7,6,0,5,0,8,4] [10] [] t109720 = true := by
  decide +kernel
def t109719 : CertTree := (.conflictDup 5 8 8 11)
theorem t109719_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,10,5,9,8,4] [] [] t109719 = true := by
  decide +kernel
def t109718 : CertTree := (.conflictDup 3 5 8 10)
theorem t109718_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,0,5,9,8,4] [] [] t109718 = true := by
  decide +kernel
def t109717 : CertTree := (.conflictDup 2 4 8 10)
theorem t109717_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,0,5,9,8,4] [] [] t109717 = true := by
  decide +kernel
def t109716 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109716_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,5,9,8,4] [10] [] t109716 = true := by
  decide +kernel
def t109715 : CertTree := (.conflictDup 5 7 7 9)
theorem t109715_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,9,5,10,8,4] [] [] t109715 = true := by
  decide +kernel
def t109714 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t109714_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,9,5,0,8,4] [] [] t109714 = true := by
  decide +kernel
def t109713 : CertTree := (.conflictDup 0 4 5 8)
theorem t109713_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,9,5,0,8,4] [] [] t109713 = true := by
  decide +kernel
def t109712 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109712_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,9,5,0,8,4] [10] [] t109712 = true := by
  decide +kernel
def t109711 : CertTree := (.conflictDup 3 6 8 11)
theorem t109711_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,5,10,8,4] [] [] t109711 = true := by
  decide +kernel
def t109710 : CertTree := (.conflictDup 4 6 6 8)
theorem t109710_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,10,5,0,8,4] [] [] t109710 = true := by
  decide +kernel
def t109709 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t109709_ok : checkTreeNode 12 85 11 [2,1,10,7,9,6,0,5,0,8,4] [] [] t109709 = true := by
  decide +kernel
def t109708 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109708_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,5,0,8,4] [10] [] t109708 = true := by
  decide +kernel
def t109707 : CertTree := (.conflictDup 3 6 8 11)
theorem t109707_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,5,8,10,4] [] [] t109707 = true := by
  decide +kernel
def t109706 : CertTree := (.conflictDup 4 6 6 8)
theorem t109706_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,10,5,8,0,4] [] [] t109706 = true := by
  decide +kernel
def t109705 : CertTree := (.conflictDup 0 3 7 9)
theorem t109705_ok : checkTreeNode 12 85 11 [2,1,10,7,9,6,0,5,8,0,4] [] [] t109705 = true := by
  decide +kernel
def t109704 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109704_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,5,8,0,4] [10] [] t109704 = true := by
  decide +kernel
def t109703 : CertTree := (.conflictDup 3 5 7 9)
theorem t109703_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,0,5,10,9,4] [] [] t109703 = true := by
  decide +kernel
def t109702 : CertTree := (.conflictDup 3 5 6 8)
theorem t109702_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,10,5,0,9,4] [] [] t109702 = true := by
  decide +kernel
def t109701 : CertTree := (.conflictDup 0 3 9 11)
theorem t109701_ok : checkTreeNode 12 85 11 [2,1,10,7,8,6,0,5,0,9,4] [] [] t109701 = true := by
  decide +kernel
def t109700 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109700_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,0,5,0,9,4] [10] [] t109700 = true := by
  decide +kernel
def t72024 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t72024_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,6,5,9,8,4] [] [] t72024 = true := by
  decide +kernel
def t72023 : CertTree := (.branch false t109780 [(2,t109781),(3,t109782),(8,t109783)])
theorem t72023_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,6,5,0,8,4] [] [] t72023 = true := by
  dsimp only [t72023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109780_ok,t109781_ok,t109782_ok,t109783_ok]
  decide +kernel
def t72022 : CertTree := (.branch false t109776 [(2,t109777),(4,t109778),(8,t109779)])
theorem t72022_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,6,5,0,8,4] [] [] t72022 = true := by
  dsimp only [t72022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109776_ok,t109777_ok,t109778_ok,t109779_ok]
  decide +kernel
def t72021 : CertTree := (.conflictDup 0 3 9 11)
theorem t72021_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,6,5,0,8,4] [] [] t72021 = true := by
  decide +kernel
def t72020 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t72020_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,6,5,0,8,4] [9] [] t72020 = true := by
  decide +kernel
def t72019 : CertTree := (.conflictDup 5 7 9 11)
theorem t72019_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,5,0,9,4] [] [] t72019 = true := by
  decide +kernel
def t72018 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72018_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,5,9,0,4] [] [] t72018 = true := by
  decide +kernel
def t72017 : CertTree := (.dual 9998 [(714,p 0x2eb96940b49c4a4c2c518828c2),(238,p 0x2eb96940b49c4a4c2c418820c2),(238,p 0xba64a5024318818c2),(953,p 0xb52818c6)] [])
theorem t72017_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,6,5,0,0,4] [] [] t72017 = true := by
  decide +kernel
def t72016 : CertTree := (.conflictDup 1 4 5 8)
theorem t72016_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,6,5,0,0,4] [] [] t72016 = true := by
  decide +kernel
def t72015 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72015_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,5,0,0,4] [9] [] t72015 = true := by
  decide +kernel
def t72014 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t72014_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,5,9,8,4] [] [] t72014 = true := by
  decide +kernel
def t72013 : CertTree := (.branch false t109772 [(2,t109773),(3,t109774),(8,t109775)])
theorem t72013_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,6,5,0,8,4] [] [] t72013 = true := by
  dsimp only [t72013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109772_ok,t109773_ok,t109774_ok,t109775_ok]
  decide +kernel
def t72012 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t72012_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,6,5,0,8,4] [] [] t72012 = true := by
  decide +kernel
def t72011 : CertTree := (.conflictDup 0 3 9 11)
theorem t72011_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,6,5,0,8,4] [] [] t72011 = true := by
  decide +kernel
def t72010 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72010_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,5,0,8,4] [9] [] t72010 = true := by
  decide +kernel
def t72009 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t72009_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,5,9,8,4] [] [] t72009 = true := by
  decide +kernel
def t72008 : CertTree := (.branch false t109768 [(2,t109769),(4,t109770),(8,t109771)])
theorem t72008_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,6,5,0,8,4] [] [] t72008 = true := by
  dsimp only [t72008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109768_ok,t109769_ok,t109770_ok,t109771_ok]
  decide +kernel
def t72007 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t72007_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,6,5,0,8,4] [] [] t72007 = true := by
  decide +kernel
def t72006 : CertTree := (.conflictDup 0 3 9 11)
theorem t72006_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,6,5,0,8,4] [] [] t72006 = true := by
  decide +kernel
def t72005 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72005_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,5,0,8,4] [9] [] t72005 = true := by
  decide +kernel
def t72004 : CertTree := (.branch false t109764 [(2,t109765),(4,t109766),(8,t109767)])
theorem t72004_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,5,0,9,4] [] [] t72004 = true := by
  dsimp only [t72004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109764_ok,t109765_ok,t109766_ok,t109767_ok]
  decide +kernel
def t72003 : CertTree := (.conflictDup 5 7 7 9)
theorem t72003_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,5,9,0,4] [] [] t72003 = true := by
  decide +kernel
def t72002 : CertTree := (.dual 9998 [(714,p 0x2eb96940b49c4a4c2c518828c2),(238,p 0x2eb96940b49c4a4c2c418820c2),(238,p 0xba64a5024318818c2),(953,p 0xb52818c6)] [])
theorem t72002_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,6,5,0,0,4] [] [] t72002 = true := by
  decide +kernel
def t72001 : CertTree := (.conflictDup 0 4 5 8)
theorem t72001_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,6,5,0,0,4] [] [] t72001 = true := by
  decide +kernel
def t72000 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72000_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,5,0,0,4] [9] [] t72000 = true := by
  decide +kernel
def t71999 : CertTree := (.conflictDup 5 7 8 10)
theorem t71999_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,9,5,8,7,4] [] [] t71999 = true := by
  decide +kernel
def t71998 : CertTree := (.conflictDup 4 6 8 10)
theorem t71998_ok : checkTreeNode 12 85 10 [2,1,0,0,9,6,0,5,8,7,4] [] [] t71998 = true := by
  decide +kernel
def t71997 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t71997_ok : checkTreeNode 12 85 10 [2,1,0,9,0,6,0,5,8,7,4] [] [] t71997 = true := by
  decide +kernel
def t71996 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t71996_ok : checkTreeNode 12 85 10 [2,1,9,0,0,6,0,5,8,7,4] [] [] t71996 = true := by
  decide +kernel
def t71995 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t71995_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,0,5,8,7,4] [9] [] t71995 = true := by
  decide +kernel
def t71994 : CertTree := (.conflictDup 5 7 7 9)
theorem t71994_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,5,9,7,4] [] [] t71994 = true := by
  decide +kernel
def t71993 : CertTree := (.branch false t109760 [(2,t109761),(3,t109762),(8,t109763)])
theorem t71993_ok : checkTreeNode 12 85 10 [2,1,0,0,9,6,8,5,0,7,4] [] [] t71993 = true := by
  dsimp only [t71993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109760_ok,t109761_ok,t109762_ok,t109763_ok]
  decide +kernel
def t71992 : CertTree := (.branch false t109756 [(2,t109757),(4,t109758),(8,t109759)])
theorem t71992_ok : checkTreeNode 12 85 10 [2,1,0,9,0,6,8,5,0,7,4] [] [] t71992 = true := by
  dsimp only [t71992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109756_ok,t109757_ok,t109758_ok,t109759_ok]
  decide +kernel
def t71991 : CertTree := (.dual 2 [(1,p 0x132528162108),(1,p 0x162108)] [])
theorem t71991_ok : checkTreeNode 12 85 10 [2,1,9,0,0,6,8,5,0,7,4] [] [] t71991 = true := by
  decide +kernel
def t71990 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t71990_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,5,0,7,4] [9] [] t71990 = true := by
  decide +kernel
def t71989 : CertTree := (.conflictDup 4 6 7 9)
theorem t71989_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,5,9,7,4] [] [] t71989 = true := by
  decide +kernel
def t71988 : CertTree := (.conflictDup 4 6 6 8)
theorem t71988_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,9,5,0,7,4] [] [] t71988 = true := by
  decide +kernel
def t71987 : CertTree := (.branch false t109752 [(2,t109753),(6,t109754),(8,t109755)])
theorem t71987_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,0,5,0,7,4] [] [] t71987 = true := by
  dsimp only [t71987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109752_ok,t109753_ok,t109754_ok,t109755_ok]
  decide +kernel
def t71986 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t71986_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,0,5,0,7,4] [] [] t71986 = true := by
  decide +kernel
def t71985 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71985_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,5,0,7,4] [9] [] t71985 = true := by
  decide +kernel
def t71984 : CertTree := (.branch false t109748 [(2,t109749),(4,t109750),(6,t109751)])
theorem t71984_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,5,9,7,4] [] [] t71984 = true := by
  dsimp only [t71984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109748_ok,t109749_ok,t109750_ok,t109751_ok]
  decide +kernel
def t71983 : CertTree := (.branch false t109744 [(2,t109745),(4,t109746),(8,t109747)])
theorem t71983_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,9,5,0,7,4] [] [] t71983 = true := by
  dsimp only [t71983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109744_ok,t109745_ok,t109746_ok,t109747_ok]
  decide +kernel
def t71982 : CertTree := (.branch false t109740 [(2,t109741),(6,t109742),(8,t109743)])
theorem t71982_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,0,5,0,7,4] [] [] t71982 = true := by
  dsimp only [t71982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109740_ok,t109741_ok,t109742_ok,t109743_ok]
  decide +kernel
def t71981 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t71981_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,0,5,0,7,4] [] [] t71981 = true := by
  decide +kernel
def t71980 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71980_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,5,0,7,4] [9] [] t71980 = true := by
  decide +kernel
def t71979 : CertTree := (.branch false t109736 [(2,t109737),(3,t109738),(6,t109739)])
theorem t71979_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,5,7,9,4] [] [] t71979 = true := by
  dsimp only [t71979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109736_ok,t109737_ok,t109738_ok,t109739_ok]
  decide +kernel
def t71978 : CertTree := (.conflictDup 4 6 6 8)
theorem t71978_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,9,5,7,0,4] [] [] t71978 = true := by
  decide +kernel
def t71977 : CertTree := (.branch false t109732 [(2,t109733),(6,t109734),(9,t109735)])
theorem t71977_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,0,5,7,0,4] [] [] t71977 = true := by
  dsimp only [t71977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109732_ok,t109733_ok,t109734_ok,t109735_ok]
  decide +kernel
def t71976 : CertTree := (.conflictDup 0 3 7 9)
theorem t71976_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,0,5,7,0,4] [] [] t71976 = true := by
  decide +kernel
def t71975 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t71975_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,5,7,0,4] [9] [] t71975 = true := by
  decide +kernel
def t71974 : CertTree := (.conflictDup 5 7 9 11)
theorem t71974_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,5,0,9,4] [] [] t71974 = true := by
  decide +kernel
def t71973 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71973_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,5,9,0,4] [] [] t71973 = true := by
  decide +kernel
def t71972 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t71972_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,7,5,0,0,4] [] [] t71972 = true := by
  decide +kernel
def t71971 : CertTree := (.conflictDup 0 3 6 8)
theorem t71971_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,7,5,0,0,4] [] [] t71971 = true := by
  decide +kernel
def t71970 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71970_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,5,0,0,4] [9] [] t71970 = true := by
  decide +kernel
def t71969 : CertTree := (.branch false t109728 [(2,t109729),(3,t109730),(6,t109731)])
theorem t71969_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,0,5,9,8,4] [] [] t71969 = true := by
  dsimp only [t71969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109728_ok,t109729_ok,t109730_ok,t109731_ok]
  decide +kernel
def t71968 : CertTree := (.branch false t109724 [(2,t109725),(3,t109726),(8,t109727)])
theorem t71968_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,9,5,0,8,4] [] [] t71968 = true := by
  dsimp only [t71968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109724_ok,t109725_ok,t109726_ok,t109727_ok]
  decide +kernel
def t71967 : CertTree := (.branch false t109720 [(2,t109721),(6,t109722),(8,t109723)])
theorem t71967_ok : checkTreeNode 12 85 10 [2,1,0,9,7,6,0,5,0,8,4] [] [] t71967 = true := by
  dsimp only [t71967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109720_ok,t109721_ok,t109722_ok,t109723_ok]
  decide +kernel
def t71966 : CertTree := (.conflictDup 0 3 9 11)
theorem t71966_ok : checkTreeNode 12 85 10 [2,1,9,0,7,6,0,5,0,8,4] [] [] t71966 = true := by
  decide +kernel
def t71965 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71965_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,0,5,0,8,4] [9] [] t71965 = true := by
  decide +kernel
def t71964 : CertTree := (.branch false t109716 [(2,t109717),(4,t109718),(6,t109719)])
theorem t71964_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,5,9,8,4] [] [] t71964 = true := by
  dsimp only [t71964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109716_ok,t109717_ok,t109718_ok,t109719_ok]
  decide +kernel
def t71963 : CertTree := (.branch false t109712 [(2,t109713),(4,t109714),(8,t109715)])
theorem t71963_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,9,5,0,8,4] [] [] t71963 = true := by
  dsimp only [t71963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109712_ok,t109713_ok,t109714_ok,t109715_ok]
  decide +kernel
def t71962 : CertTree := (.branch false t109708 [(2,t109709),(6,t109710),(8,t109711)])
theorem t71962_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,0,5,0,8,4] [] [] t71962 = true := by
  dsimp only [t71962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109708_ok,t109709_ok,t109710_ok,t109711_ok]
  decide +kernel
def t71961 : CertTree := (.conflictDup 0 3 9 11)
theorem t71961_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,0,5,0,8,4] [] [] t71961 = true := by
  decide +kernel
def t71960 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71960_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,5,0,8,4] [9] [] t71960 = true := by
  decide +kernel
def t71959 : CertTree := (.conflictDup 7 9 9 11)
theorem t71959_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,5,8,9,4] [] [] t71959 = true := by
  decide +kernel
def t71958 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71958_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,9,5,8,0,4] [] [] t71958 = true := by
  decide +kernel
def t71957 : CertTree := (.branch false t109704 [(2,t109705),(6,t109706),(9,t109707)])
theorem t71957_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,0,5,8,0,4] [] [] t71957 = true := by
  dsimp only [t71957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109704_ok,t109705_ok,t109706_ok,t109707_ok]
  decide +kernel
def t71956 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t71956_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,0,5,8,0,4] [] [] t71956 = true := by
  decide +kernel
def t71955 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t71955_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,5,8,0,4] [9] [] t71955 = true := by
  decide +kernel
def t71954 : CertTree := (.conflictDup 6 8 9 11)
theorem t71954_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,5,0,9,4] [] [] t71954 = true := by
  decide +kernel
def t71953 : CertTree := (.conflictDup 5 7 7 9)
theorem t71953_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,5,9,0,4] [] [] t71953 = true := by
  decide +kernel
def t71952 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t71952_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,8,5,0,0,4] [] [] t71952 = true := by
  decide +kernel
def t71951 : CertTree := (.conflictDup 0 4 5 8)
theorem t71951_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,8,5,0,0,4] [] [] t71951 = true := by
  decide +kernel
def t71950 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71950_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,5,0,0,4] [9] [] t71950 = true := by
  decide +kernel
def t71949 : CertTree := (.branch false t109700 [(2,t109701),(6,t109702),(8,t109703)])
theorem t71949_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,5,0,9,4] [] [] t71949 = true := by
  dsimp only [t71949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109700_ok,t109701_ok,t109702_ok,t109703_ok]
  decide +kernel
def t71948 : CertTree := (.conflictDup 4 6 7 9)
theorem t71948_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,5,9,0,4] [] [] t71948 = true := by
  decide +kernel
def t71947 : CertTree := (.conflictDup 4 6 6 8)
theorem t71947_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,9,5,0,0,4] [] [] t71947 = true := by
  decide +kernel
def t71946 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t71946_ok : checkTreeNode 12 85 10 [2,1,9,7,8,6,0,5,0,0,4] [] [] t71946 = true := by
  decide +kernel
def t71945 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t71945_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,5,0,0,4] [9] [] t71945 = true := by
  decide +kernel
def t38661 : CertTree := (.branch false t72020 [(2,t72021),(3,t72022),(4,t72023),(8,t72024)])
theorem t38661_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,5,0,8,4] [] [] t38661 = true := by
  dsimp only [t38661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72020_ok,t72021_ok,t72022_ok,t72023_ok,t72024_ok]
  decide +kernel
def t38660 : CertTree := (.conflictDup 5 7 7 9)
theorem t38660_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,5,8,0,4] [] [] t38660 = true := by
  decide +kernel
def t38659 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t38659_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,6,5,0,0,4] [] [] t38659 = true := by
  decide +kernel
def t38658 : CertTree := (.branch false t72015 [(2,t72016),(4,t72017),(8,t72018),(9,t72019)])
theorem t38658_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,6,5,0,0,4] [] [] t38658 = true := by
  dsimp only [t38658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72015_ok,t72016_ok,t72017_ok,t72018_ok,t72019_ok]
  decide +kernel
def t38657 : CertTree := (.conflictDup 0 3 6 8)
theorem t38657_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,6,5,0,0,4] [] [] t38657 = true := by
  decide +kernel
def t38656 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38656_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,5,0,0,4] [8] [] t38656 = true := by
  decide +kernel
def t38655 : CertTree := (.branch false t72010 [(2,t72011),(3,t72012),(5,t72013),(8,t72014)])
theorem t38655_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,5,0,8,4] [] [] t38655 = true := by
  dsimp only [t38655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72010_ok,t72011_ok,t72012_ok,t72013_ok,t72014_ok]
  decide +kernel
def t38654 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38654_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,5,8,0,4] [] [] t38654 = true := by
  decide +kernel
def t38653 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t38653_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,6,5,0,0,4] [] [] t38653 = true := by
  decide +kernel
def t38652 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38652_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,6,5,0,0,4] [] [] t38652 = true := by
  decide +kernel
def t38651 : CertTree := (.conflictDup 0 3 6 8)
theorem t38651_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,6,5,0,0,4] [] [] t38651 = true := by
  decide +kernel
def t38650 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t38650_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,5,0,0,4] [8] [] t38650 = true := by
  decide +kernel
def t38649 : CertTree := (.branch false t72005 [(2,t72006),(4,t72007),(5,t72008),(8,t72009)])
theorem t38649_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,5,0,8,4] [] [] t38649 = true := by
  dsimp only [t38649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72005_ok,t72006_ok,t72007_ok,t72008_ok,t72009_ok]
  decide +kernel
def t38648 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38648_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,5,8,0,4] [] [] t38648 = true := by
  decide +kernel
def t38647 : CertTree := (.branch false t72000 [(2,t72001),(4,t72002),(8,t72003),(9,t72004)])
theorem t38647_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,6,5,0,0,4] [] [] t38647 = true := by
  dsimp only [t38647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72000_ok,t72001_ok,t72002_ok,t72003_ok,t72004_ok]
  decide +kernel
def t38646 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38646_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,6,5,0,0,4] [] [] t38646 = true := by
  decide +kernel
def t38645 : CertTree := (.conflictDup 0 3 6 8)
theorem t38645_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,6,5,0,0,4] [] [] t38645 = true := by
  decide +kernel
def t38644 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t38644_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,5,0,0,4] [8] [] t38644 = true := by
  decide +kernel
def t38643 : CertTree := (.branch false t71995 [(2,t71996),(3,t71997),(4,t71998),(6,t71999)])
theorem t38643_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,5,8,7,4] [] [] t38643 = true := by
  dsimp only [t38643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71995_ok,t71996_ok,t71997_ok,t71998_ok,t71999_ok]
  decide +kernel
def t38642 : CertTree := (.branch false t71990 [(2,t71991),(3,t71992),(4,t71993),(8,t71994)])
theorem t38642_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,5,0,7,4] [] [] t38642 = true := by
  dsimp only [t38642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71990_ok,t71991_ok,t71992_ok,t71993_ok,t71994_ok]
  decide +kernel
def t38641 : CertTree := (.branch false t71985 [(2,t71986),(3,t71987),(6,t71988),(8,t71989)])
theorem t38641_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,5,0,7,4] [] [] t38641 = true := by
  dsimp only [t38641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71985_ok,t71986_ok,t71987_ok,t71988_ok,t71989_ok]
  decide +kernel
def t38640 : CertTree := (.branch false t71980 [(2,t71981),(4,t71982),(6,t71983),(8,t71984)])
theorem t38640_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,5,0,7,4] [] [] t38640 = true := by
  dsimp only [t38640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71980_ok,t71981_ok,t71982_ok,t71983_ok,t71984_ok]
  decide +kernel
def t38639 : CertTree := (.conflictDup 0 3 9 11)
theorem t38639_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,5,0,7,4] [] [] t38639 = true := by
  decide +kernel
def t38638 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t38638_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,5,0,7,4] [8] [] t38638 = true := by
  decide +kernel
def t38637 : CertTree := (.conflictDup 7 9 9 11)
theorem t38637_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,5,7,8,4] [] [] t38637 = true := by
  decide +kernel
def t38636 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38636_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,5,7,0,4] [] [] t38636 = true := by
  decide +kernel
def t38635 : CertTree := (.branch false t71975 [(2,t71976),(3,t71977),(6,t71978),(9,t71979)])
theorem t38635_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,5,7,0,4] [] [] t38635 = true := by
  dsimp only [t38635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71975_ok,t71976_ok,t71977_ok,t71978_ok,t71979_ok]
  decide +kernel
def t38634 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t38634_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,5,7,0,4] [] [] t38634 = true := by
  decide +kernel
def t38633 : CertTree := (.dual 10003 [(1053,p 0x172d4916a41324e61e68a41852082102),(526,p 0xb94a4911ce61a2108),(526,p 0x5a941ce71a2108),(527,p 0x5a941ce7162108)] [])
theorem t38633_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,5,7,0,4] [] [] t38633 = true := by
  decide +kernel
def t38632 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t38632_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,5,7,0,4] [8] [] t38632 = true := by
  decide +kernel
def t38631 : CertTree := (.conflictDup 6 8 9 11)
theorem t38631_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,5,0,8,4] [] [] t38631 = true := by
  decide +kernel
def t38630 : CertTree := (.conflictDup 5 7 7 9)
theorem t38630_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,5,8,0,4] [] [] t38630 = true := by
  decide +kernel
def t38629 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t38629_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,7,5,0,0,4] [] [] t38629 = true := by
  decide +kernel
def t38628 : CertTree := (.branch false t71970 [(2,t71971),(4,t71972),(8,t71973),(9,t71974)])
theorem t38628_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,7,5,0,0,4] [] [] t38628 = true := by
  dsimp only [t38628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71970_ok,t71971_ok,t71972_ok,t71973_ok,t71974_ok]
  decide +kernel
def t38627 : CertTree := (.dual 9999 [(1111,p 0x175ca4a04a4e25262278841842082102),(2222,p 0x172529162108)] [])
theorem t38627_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,7,5,0,0,4] [] [] t38627 = true := by
  decide +kernel
def t38626 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38626_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,5,0,0,4] [8] [] t38626 = true := by
  decide +kernel
def t38625 : CertTree := (.branch false t71965 [(2,t71966),(3,t71967),(6,t71968),(8,t71969)])
theorem t38625_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,5,0,8,4] [] [] t38625 = true := by
  dsimp only [t38625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71965_ok,t71966_ok,t71967_ok,t71968_ok,t71969_ok]
  decide +kernel
def t38624 : CertTree := (.conflictDup 4 6 7 9)
theorem t38624_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,5,8,0,4] [] [] t38624 = true := by
  decide +kernel
def t38623 : CertTree := (.conflictDup 4 6 6 8)
theorem t38623_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,8,5,0,0,4] [] [] t38623 = true := by
  decide +kernel
def t38622 : CertTree := (.dual 9998 [(278,p 0x175cb4a0b94730939441c834618830c2),(555,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t38622_ok : checkTreeNode 12 85 9 [2,1,0,8,7,6,0,5,0,0,4] [] [] t38622 = true := by
  decide +kernel
def t38621 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t38621_ok : checkTreeNode 12 85 9 [2,1,8,0,7,6,0,5,0,0,4] [] [] t38621 = true := by
  decide +kernel
def t38620 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t38620_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,5,0,0,4] [8] [] t38620 = true := by
  decide +kernel
def t38619 : CertTree := (.branch false t71960 [(2,t71961),(4,t71962),(6,t71963),(8,t71964)])
theorem t38619_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,5,0,8,4] [] [] t38619 = true := by
  dsimp only [t38619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71960_ok,t71961_ok,t71962_ok,t71963_ok,t71964_ok]
  decide +kernel
def t38618 : CertTree := (.branch false t71955 [(2,t71956),(4,t71957),(6,t71958),(9,t71959)])
theorem t38618_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,5,8,0,4] [] [] t38618 = true := by
  dsimp only [t38618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71955_ok,t71956_ok,t71957_ok,t71958_ok,t71959_ok]
  decide +kernel
def t38617 : CertTree := (.branch false t71950 [(2,t71951),(4,t71952),(8,t71953),(9,t71954)])
theorem t38617_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,8,5,0,0,4] [] [] t38617 = true := by
  dsimp only [t38617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71950_ok,t71951_ok,t71952_ok,t71953_ok,t71954_ok]
  decide +kernel
def t38616 : CertTree := (.branch false t71945 [(2,t71946),(6,t71947),(8,t71948),(9,t71949)])
theorem t38616_ok : checkTreeNode 12 85 9 [2,1,0,7,8,6,0,5,0,0,4] [] [] t38616 = true := by
  dsimp only [t38616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71945_ok,t71946_ok,t71947_ok,t71948_ok,t71949_ok]
  decide +kernel
def t38615 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t38615_ok : checkTreeNode 12 85 9 [2,1,8,7,0,6,0,5,0,0,4] [] [] t38615 = true := by
  decide +kernel
def t38614 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t38614_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,5,0,0,4] [8] [] t38614 = true := by
  decide +kernel
def t19238 : CertTree := (.conflictDup 6 8 9 11)
theorem t19238_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,5,0,7,4] [] [] t19238 = true := by
  decide +kernel
def t19237 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19237_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,5,7,0,4] [] [] t19237 = true := by
  decide +kernel
def t19236 : CertTree := (.branch false t38656 [(2,t38657),(3,t38658),(4,t38659),(8,t38660),(9,t38661)])
theorem t19236_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,6,5,0,0,4] [] [] t19236 = true := by
  dsimp only [t19236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38656_ok,t38657_ok,t38658_ok,t38659_ok,t38660_ok,t38661_ok]
  decide +kernel
def t19235 : CertTree := (.branch false t38650 [(2,t38651),(3,t38652),(5,t38653),(8,t38654),(9,t38655)])
theorem t19235_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,6,5,0,0,4] [] [] t19235 = true := by
  dsimp only [t19235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38650_ok,t38651_ok,t38652_ok,t38653_ok,t38654_ok,t38655_ok]
  decide +kernel
def t19234 : CertTree := (.branch false t38644 [(2,t38645),(4,t38646),(5,t38647),(8,t38648),(9,t38649)])
theorem t19234_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,6,5,0,0,4] [] [] t19234 = true := by
  dsimp only [t19234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38644_ok,t38645_ok,t38646_ok,t38647_ok,t38648_ok,t38649_ok]
  decide +kernel
def t19233 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c9a278a41852082902),(834,p 0x5c94a47962108),(833,p 0x5c94a46962108)] [])
theorem t19233_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,6,5,0,0,4] [] [] t19233 = true := by
  decide +kernel
def t19232 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t19232_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,5,0,0,4] [7] [] t19232 = true := by
  decide +kernel
def t19231 : CertTree := (.branch false t38638 [(2,t38639),(3,t38640),(4,t38641),(6,t38642),(8,t38643)])
theorem t19231_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,5,0,7,4] [] [] t19231 = true := by
  dsimp only [t19231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38638_ok,t38639_ok,t38640_ok,t38641_ok,t38642_ok,t38643_ok]
  decide +kernel
def t19230 : CertTree := (.branch false t38632 [(2,t38633),(3,t38634),(4,t38635),(6,t38636),(9,t38637)])
theorem t19230_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,5,7,0,4] [] [] t19230 = true := by
  dsimp only [t19230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38632_ok,t38633_ok,t38634_ok,t38635_ok,t38636_ok,t38637_ok]
  decide +kernel
def t19229 : CertTree := (.branch false t38626 [(2,t38627),(3,t38628),(4,t38629),(8,t38630),(9,t38631)])
theorem t19229_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,7,5,0,0,4] [] [] t19229 = true := by
  dsimp only [t19229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38626_ok,t38627_ok,t38628_ok,t38629_ok,t38630_ok,t38631_ok]
  decide +kernel
def t19228 : CertTree := (.branch false t38620 [(2,t38621),(3,t38622),(6,t38623),(8,t38624),(9,t38625)])
theorem t19228_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,0,5,0,0,4] [] [] t19228 = true := by
  dsimp only [t19228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38620_ok,t38621_ok,t38622_ok,t38623_ok,t38624_ok,t38625_ok]
  decide +kernel
def t19227 : CertTree := (.branch false t38614 [(2,t38615),(4,t38616),(6,t38617),(8,t38618),(9,t38619)])
theorem t19227_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,0,5,0,0,4] [] [] t19227 = true := by
  dsimp only [t19227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38614_ok,t38615_ok,t38616_ok,t38617_ok,t38618_ok,t38619_ok]
  decide +kernel
def t19226 : CertTree := (.dual 9999 [(588,p 0x2eb96941324e62268a41852082902),(588,p 0x2eb94941120e61a58841842082102),(589,p 0x2e99294111ce61a2108),(588,p 0x2e4a521ce71a2108),(588,p 0x2e4a521ce7162108)] [])
theorem t19226_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,0,5,0,0,4] [] [] t19226 = true := by
  decide +kernel
def t19225 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t19225_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,5,0,0,4] [7] [] t19225 = true := by
  decide +kernel
def t8881 : CertTree := (.branch false t19232 [(2,t19233),(3,t19234),(4,t19235),(5,t19236),(8,t19237),(9,t19238)])
theorem t8881_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,6,5,0,0,4] [] [] t8881 = true := by
  dsimp only [t8881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19232_ok,t19233_ok,t19234_ok,t19235_ok,t19236_ok,t19237_ok,t19238_ok]
  decide +kernel
def t8880 : CertTree := (.branch false t19225 [(2,t19226),(3,t19227),(4,t19228),(6,t19229),(8,t19230),(9,t19231)])
theorem t8880_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,0,5,0,0,4] [] [] t8880 = true := by
  dsimp only [t8880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19225_ok,t19226_ok,t19227_ok,t19228_ok,t19229_ok,t19230_ok,t19231_ok]
  decide +kernel
end Pure12L85
