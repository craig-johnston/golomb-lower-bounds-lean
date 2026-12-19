import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159140 : CertTree := (.conflictDup 4 7 8 11)
theorem t159140_ok : checkTreeNode 12 85 13 [1,2,0,10,6,9,8,5,12,7,4] [] [] t159140 = true := by
  decide +kernel
def t159139 : CertTree := (.conflictDup 2 4 5 8)
theorem t159139_ok : checkTreeNode 12 85 13 [1,2,12,10,6,9,8,5,0,7,4] [] [] t159139 = true := by
  decide +kernel
def t159138 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159138_ok : checkTreeNode 12 85 13 [1,2,0,10,6,9,8,5,0,7,4] [12] [] t159138 = true := by
  decide +kernel
def t159137 : CertTree := (.conflictDup 5 8 8 11)
theorem t159137_ok : checkTreeNode 12 85 13 [1,2,0,9,6,10,8,5,12,7,4] [] [] t159137 = true := by
  decide +kernel
def t159136 : CertTree := (.conflictDup 1 4 5 8)
theorem t159136_ok : checkTreeNode 12 85 13 [1,2,12,9,6,10,8,5,0,7,4] [] [] t159136 = true := by
  decide +kernel
def t159135 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159135_ok : checkTreeNode 12 85 13 [1,2,0,9,6,10,8,5,0,7,4] [12] [] t159135 = true := by
  decide +kernel
def t120144 : CertTree := (.branch false t159138 [(2,t159139),(8,t159140)])
theorem t120144_ok : checkTreeNode 12 85 12 [1,2,0,10,6,9,8,5,0,7,4] [] [] t120144 = true := by
  dsimp only [t120144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159138_ok,t159139_ok,t159140_ok]
  decide +kernel
def t120143 : CertTree := (.branch false t159135 [(2,t159136),(8,t159137)])
theorem t120143_ok : checkTreeNode 12 85 12 [1,2,0,9,6,10,8,5,0,7,4] [] [] t120143 = true := by
  dsimp only [t120143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159135_ok,t159136_ok,t159137_ok]
  decide +kernel
def t120142 : CertTree := (.conflictDup 3 5 6 8)
theorem t120142_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,11,5,9,8,4] [] [] t120142 = true := by
  decide +kernel
def t120141 : CertTree := (.conflictDup 2 4 8 11)
theorem t120141_ok : checkTreeNode 12 85 12 [1,2,11,10,6,7,0,5,9,8,4] [] [] t120141 = true := by
  decide +kernel
def t120140 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120140_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,0,5,9,8,4] [11] [] t120140 = true := by
  decide +kernel
def t120139 : CertTree := (.conflictDup 5 7 8 11)
theorem t120139_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,11,5,9,8,4] [] [] t120139 = true := by
  decide +kernel
def t120138 : CertTree := (.conflictDup 0 4 8 11)
theorem t120138_ok : checkTreeNode 12 85 12 [1,2,11,7,6,10,0,5,9,8,4] [] [] t120138 = true := by
  decide +kernel
def t120137 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120137_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,0,5,9,8,4] [11] [] t120137 = true := by
  decide +kernel
def t82804 : CertTree := (.conflictDup 4 6 8 10)
theorem t82804_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,8,5,9,7,4] [] [] t82804 = true := by
  decide +kernel
def t82803 : CertTree := (.conflictDup 3 5 8 10)
theorem t82803_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,8,5,9,7,4] [] [] t82803 = true := by
  decide +kernel
def t82802 : CertTree := (.conflictDup 0 3 6 8)
theorem t82802_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,8,5,9,7,4] [] [] t82802 = true := by
  decide +kernel
def t82801 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t82801_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,5,9,7,4] [10] [] t82801 = true := by
  decide +kernel
def t82800 : CertTree := (.conflictDup 5 7 8 10)
theorem t82800_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,8,5,10,7,4] [] [] t82800 = true := by
  decide +kernel
def t82799 : CertTree := (.advance 9 11 t120144)
theorem t82799_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,8,5,0,7,4] [] [] t82799 = true := by
  dsimp only [t82799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120144_ok]
  decide +kernel
def t82798 : CertTree := (.conflictDup 0 3 6 8)
theorem t82798_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,8,5,0,7,4] [] [] t82798 = true := by
  decide +kernel
def t82797 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82797_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,8,5,0,7,4] [10] [] t82797 = true := by
  decide +kernel
def t82796 : CertTree := (.conflictDup 3 5 7 9)
theorem t82796_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,8,5,10,7,4] [] [] t82796 = true := by
  decide +kernel
def t82795 : CertTree := (.advance 9 11 t120143)
theorem t82795_ok : checkTreeNode 12 85 11 [1,2,0,9,6,10,8,5,0,7,4] [] [] t82795 = true := by
  dsimp only [t82795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120143_ok]
  decide +kernel
def t82794 : CertTree := (.conflictDup 0 3 6 8)
theorem t82794_ok : checkTreeNode 12 85 11 [1,2,10,9,6,0,8,5,0,7,4] [] [] t82794 = true := by
  decide +kernel
def t82793 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t82793_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,8,5,0,7,4] [10] [] t82793 = true := by
  decide +kernel
def t82792 : CertTree := (.conflictDup 3 5 7 9)
theorem t82792_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,5,10,7,4] [] [] t82792 = true := by
  decide +kernel
def t82791 : CertTree := (.conflictDup 3 5 6 8)
theorem t82791_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,10,5,0,7,4] [] [] t82791 = true := by
  decide +kernel
def t82790 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t82790_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,0,5,0,7,4] [] [] t82790 = true := by
  decide +kernel
def t82789 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82789_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,5,0,7,4] [10] [] t82789 = true := by
  decide +kernel
def t82788 : CertTree := (.conflictDup 4 6 7 9)
theorem t82788_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,5,10,7,4] [] [] t82788 = true := by
  decide +kernel
def t82787 : CertTree := (.conflictDup 4 6 6 8)
theorem t82787_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,10,5,0,7,4] [] [] t82787 = true := by
  decide +kernel
def t82786 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t82786_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,0,5,0,7,4] [] [] t82786 = true := by
  decide +kernel
def t82785 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82785_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,5,0,7,4] [10] [] t82785 = true := by
  decide +kernel
def t82784 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t82784_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,10,5,7,9,4] [] [] t82784 = true := by
  decide +kernel
def t82783 : CertTree := (.conflictDup 3 5 8 10)
theorem t82783_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,0,5,7,9,4] [] [] t82783 = true := by
  decide +kernel
def t82782 : CertTree := (.conflictDup 0 3 9 11)
theorem t82782_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,0,5,7,9,4] [] [] t82782 = true := by
  decide +kernel
def t82781 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82781_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,0,5,7,9,4] [10] [] t82781 = true := by
  decide +kernel
def t82780 : CertTree := (.conflictDup 4 6 9 11)
theorem t82780_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,5,7,10,4] [] [] t82780 = true := by
  decide +kernel
def t82779 : CertTree := (.conflictDup 3 5 6 8)
theorem t82779_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,10,5,7,0,4] [] [] t82779 = true := by
  decide +kernel
def t82778 : CertTree := (.conflictDup 1 3 7 9)
theorem t82778_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,0,5,7,0,4] [] [] t82778 = true := by
  decide +kernel
def t82777 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82777_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,5,7,0,4] [10] [] t82777 = true := by
  decide +kernel
def t82776 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82776_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,10,5,7,9,4] [] [] t82776 = true := by
  decide +kernel
def t82775 : CertTree := (.conflictDup 4 6 8 10)
theorem t82775_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,0,5,7,9,4] [] [] t82775 = true := by
  decide +kernel
def t82774 : CertTree := (.conflictDup 0 3 9 11)
theorem t82774_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,0,5,7,9,4] [] [] t82774 = true := by
  decide +kernel
def t82773 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t82773_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,5,7,9,4] [10] [] t82773 = true := by
  decide +kernel
def t82772 : CertTree := (.conflictDup 3 5 9 11)
theorem t82772_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,5,7,10,4] [] [] t82772 = true := by
  decide +kernel
def t82771 : CertTree := (.conflictDup 4 6 6 8)
theorem t82771_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,10,5,7,0,4] [] [] t82771 = true := by
  decide +kernel
def t82770 : CertTree := (.conflictDup 1 3 7 9)
theorem t82770_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,0,5,7,0,4] [] [] t82770 = true := by
  decide +kernel
def t82769 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82769_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,5,7,0,4] [10] [] t82769 = true := by
  decide +kernel
def t82768 : CertTree := (.conflictDup 5 7 7 9)
theorem t82768_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,7,5,10,9,4] [] [] t82768 = true := by
  decide +kernel
def t82767 : CertTree := (.dual 9997 [(256,p 0x172d2816938b4984a4a3c718838c2),(513,p 0x172d2816938b4984a4a34618830c2)] [])
theorem t82767_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,7,5,0,9,4] [] [] t82767 = true := by
  decide +kernel
def t82766 : CertTree := (.conflictDup 0 3 9 11)
theorem t82766_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,7,5,0,9,4] [] [] t82766 = true := by
  decide +kernel
def t82765 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82765_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,7,5,0,9,4] [10] [] t82765 = true := by
  decide +kernel
def t82764 : CertTree := (.conflictDup 5 7 8 10)
theorem t82764_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,10,5,9,8,4] [] [] t82764 = true := by
  decide +kernel
def t82763 : CertTree := (.branch false t120140 [(2,t120141),(6,t120142)])
theorem t82763_ok : checkTreeNode 12 85 11 [1,2,0,10,6,7,0,5,9,8,4] [] [] t82763 = true := by
  dsimp only [t82763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120140_ok,t120141_ok,t120142_ok]
  decide +kernel
def t82762 : CertTree := (.conflictDup 1 3 9 11)
theorem t82762_ok : checkTreeNode 12 85 11 [1,2,10,0,6,7,0,5,9,8,4] [] [] t82762 = true := by
  decide +kernel
def t82761 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82761_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,0,5,9,8,4] [10] [] t82761 = true := by
  decide +kernel
def t82760 : CertTree := (.conflictDup 4 7 8 11)
theorem t82760_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,9,5,10,8,4] [] [] t82760 = true := by
  decide +kernel
def t82759 : CertTree := (.conflictDup 3 5 5 7)
theorem t82759_ok : checkTreeNode 12 85 11 [1,2,0,10,6,7,9,5,0,8,4] [] [] t82759 = true := by
  decide +kernel
def t82758 : CertTree := (.conflictDup 1 3 9 11)
theorem t82758_ok : checkTreeNode 12 85 11 [1,2,10,0,6,7,9,5,0,8,4] [] [] t82758 = true := by
  decide +kernel
def t82757 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82757_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,9,5,0,8,4] [10] [] t82757 = true := by
  decide +kernel
def t82756 : CertTree := (.conflictDup 3 6 8 11)
theorem t82756_ok : checkTreeNode 12 85 11 [1,2,0,9,6,7,0,5,10,8,4] [] [] t82756 = true := by
  decide +kernel
def t82755 : CertTree := (.conflictDup 3 5 6 8)
theorem t82755_ok : checkTreeNode 12 85 11 [1,2,0,9,6,7,10,5,0,8,4] [] [] t82755 = true := by
  decide +kernel
def t82754 : CertTree := (.conflictDup 1 3 9 11)
theorem t82754_ok : checkTreeNode 12 85 11 [1,2,10,9,6,7,0,5,0,8,4] [] [] t82754 = true := by
  decide +kernel
def t82753 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82753_ok : checkTreeNode 12 85 11 [1,2,0,9,6,7,0,5,0,8,4] [10] [] t82753 = true := by
  decide +kernel
def t82752 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82752_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,10,5,9,8,4] [] [] t82752 = true := by
  decide +kernel
def t82751 : CertTree := (.branch false t120137 [(2,t120138),(6,t120139)])
theorem t82751_ok : checkTreeNode 12 85 11 [1,2,0,7,6,10,0,5,9,8,4] [] [] t82751 = true := by
  dsimp only [t82751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120137_ok,t120138_ok,t120139_ok]
  decide +kernel
def t82750 : CertTree := (.conflictDup 1 3 9 11)
theorem t82750_ok : checkTreeNode 12 85 11 [1,2,10,7,6,0,0,5,9,8,4] [] [] t82750 = true := by
  decide +kernel
def t82749 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t82749_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,0,5,9,8,4] [10] [] t82749 = true := by
  decide +kernel
def t82748 : CertTree := (.conflictDup 3 6 8 11)
theorem t82748_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,0,5,10,8,4] [] [] t82748 = true := by
  decide +kernel
def t82747 : CertTree := (.conflictDup 4 6 6 8)
theorem t82747_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,10,5,0,8,4] [] [] t82747 = true := by
  decide +kernel
def t82746 : CertTree := (.conflictDup 1 3 9 11)
theorem t82746_ok : checkTreeNode 12 85 11 [1,2,10,7,6,9,0,5,0,8,4] [] [] t82746 = true := by
  decide +kernel
def t82745 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82745_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,0,5,0,8,4] [10] [] t82745 = true := by
  decide +kernel
def t47091 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t47091_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,9,5,8,7,4] [] [] t47091 = true := by
  decide +kernel
def t47090 : CertTree := (.conflictDup 4 6 8 10)
theorem t47090_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,0,5,8,7,4] [] [] t47090 = true := by
  decide +kernel
def t47089 : CertTree := (.conflictDup 3 5 8 10)
theorem t47089_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,0,5,8,7,4] [] [] t47089 = true := by
  decide +kernel
def t47088 : CertTree := (.conflictDup 1 3 9 11)
theorem t47088_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,0,5,8,7,4] [] [] t47088 = true := by
  decide +kernel
def t47087 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t47087_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,0,5,8,7,4] [9] [] t47087 = true := by
  decide +kernel
def t47086 : CertTree := (.branch false t82801 [(2,t82802),(3,t82803),(5,t82804)])
theorem t47086_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,5,9,7,4] [] [] t47086 = true := by
  dsimp only [t47086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82801_ok,t82802_ok,t82803_ok,t82804_ok]
  decide +kernel
def t47085 : CertTree := (.branch false t82797 [(2,t82798),(3,t82799),(8,t82800)])
theorem t47085_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,8,5,0,7,4] [] [] t47085 = true := by
  dsimp only [t47085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82797_ok,t82798_ok,t82799_ok,t82800_ok]
  decide +kernel
def t47084 : CertTree := (.branch false t82793 [(2,t82794),(5,t82795),(8,t82796)])
theorem t47084_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,8,5,0,7,4] [] [] t47084 = true := by
  dsimp only [t47084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82793_ok,t82794_ok,t82795_ok,t82796_ok]
  decide +kernel
def t47083 : CertTree := (.conflictDup 1 3 9 11)
theorem t47083_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,8,5,0,7,4] [] [] t47083 = true := by
  decide +kernel
def t47082 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47082_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,5,0,7,4] [9] [] t47082 = true := by
  decide +kernel
def t47081 : CertTree := (.conflictDup 4 6 7 9)
theorem t47081_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,5,9,7,4] [] [] t47081 = true := by
  decide +kernel
def t47080 : CertTree := (.conflictDup 4 6 6 8)
theorem t47080_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,5,0,7,4] [] [] t47080 = true := by
  decide +kernel
def t47079 : CertTree := (.branch false t82789 [(2,t82790),(6,t82791),(8,t82792)])
theorem t47079_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,5,0,7,4] [] [] t47079 = true := by
  dsimp only [t47079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82789_ok,t82790_ok,t82791_ok,t82792_ok]
  decide +kernel
def t47078 : CertTree := (.conflictDup 1 3 9 11)
theorem t47078_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,5,0,7,4] [] [] t47078 = true := by
  decide +kernel
def t47077 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t47077_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,5,0,7,4] [9] [] t47077 = true := by
  decide +kernel
def t47076 : CertTree := (.conflictDup 3 5 7 9)
theorem t47076_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,5,9,7,4] [] [] t47076 = true := by
  decide +kernel
def t47075 : CertTree := (.conflictDup 3 5 6 8)
theorem t47075_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,9,5,0,7,4] [] [] t47075 = true := by
  decide +kernel
def t47074 : CertTree := (.branch false t82785 [(2,t82786),(6,t82787),(8,t82788)])
theorem t47074_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,0,5,0,7,4] [] [] t47074 = true := by
  dsimp only [t47074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82785_ok,t82786_ok,t82787_ok,t82788_ok]
  decide +kernel
def t47073 : CertTree := (.conflictDup 1 3 9 11)
theorem t47073_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,0,5,0,7,4] [] [] t47073 = true := by
  decide +kernel
def t47072 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t47072_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,5,0,7,4] [9] [] t47072 = true := by
  decide +kernel
def t47071 : CertTree := (.branch false t82781 [(2,t82782),(3,t82783),(6,t82784)])
theorem t47071_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,5,7,9,4] [] [] t47071 = true := by
  dsimp only [t47071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82781_ok,t82782_ok,t82783_ok,t82784_ok]
  decide +kernel
def t47070 : CertTree := (.conflictDup 4 6 6 8)
theorem t47070_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,5,7,0,4] [] [] t47070 = true := by
  decide +kernel
def t47069 : CertTree := (.branch false t82777 [(2,t82778),(6,t82779),(9,t82780)])
theorem t47069_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,5,7,0,4] [] [] t47069 = true := by
  dsimp only [t47069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82777_ok,t82778_ok,t82779_ok,t82780_ok]
  decide +kernel
def t47068 : CertTree := (.conflictDup 0 3 7 9)
theorem t47068_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,5,7,0,4] [] [] t47068 = true := by
  decide +kernel
def t47067 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t47067_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,5,7,0,4] [9] [] t47067 = true := by
  decide +kernel
def t47066 : CertTree := (.branch false t82773 [(2,t82774),(5,t82775),(6,t82776)])
theorem t47066_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,5,7,9,4] [] [] t47066 = true := by
  dsimp only [t47066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82773_ok,t82774_ok,t82775_ok,t82776_ok]
  decide +kernel
def t47065 : CertTree := (.conflictDup 3 5 6 8)
theorem t47065_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,9,5,7,0,4] [] [] t47065 = true := by
  decide +kernel
def t47064 : CertTree := (.branch false t82769 [(2,t82770),(6,t82771),(9,t82772)])
theorem t47064_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,0,5,7,0,4] [] [] t47064 = true := by
  dsimp only [t47064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82769_ok,t82770_ok,t82771_ok,t82772_ok]
  decide +kernel
def t47063 : CertTree := (.conflictDup 0 3 7 9)
theorem t47063_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,0,5,7,0,4] [] [] t47063 = true := by
  decide +kernel
def t47062 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t47062_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,5,7,0,4] [9] [] t47062 = true := by
  decide +kernel
def t47061 : CertTree := (.branch false t82765 [(2,t82766),(3,t82767),(8,t82768)])
theorem t47061_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,5,0,9,4] [] [] t47061 = true := by
  dsimp only [t47061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82765_ok,t82766_ok,t82767_ok,t82768_ok]
  decide +kernel
def t47060 : CertTree := (.conflictDup 4 6 7 9)
theorem t47060_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,5,9,0,4] [] [] t47060 = true := by
  decide +kernel
def t47059 : CertTree := (.conflictDup 3 5 5 7)
theorem t47059_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,7,5,0,0,4] [] [] t47059 = true := by
  decide +kernel
def t47058 : CertTree := (.conflictDup 0 3 6 8)
theorem t47058_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,7,5,0,0,4] [] [] t47058 = true := by
  decide +kernel
def t47057 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t47057_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,5,0,0,4] [9] [] t47057 = true := by
  decide +kernel
def t47056 : CertTree := (.branch false t82761 [(2,t82762),(3,t82763),(6,t82764)])
theorem t47056_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,5,9,8,4] [] [] t47056 = true := by
  dsimp only [t47056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82761_ok,t82762_ok,t82763_ok,t82764_ok]
  decide +kernel
def t47055 : CertTree := (.branch false t82757 [(2,t82758),(3,t82759),(8,t82760)])
theorem t47055_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,9,5,0,8,4] [] [] t47055 = true := by
  dsimp only [t47055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82757_ok,t82758_ok,t82759_ok,t82760_ok]
  decide +kernel
def t47054 : CertTree := (.branch false t82753 [(2,t82754),(6,t82755),(8,t82756)])
theorem t47054_ok : checkTreeNode 12 85 10 [1,2,0,9,6,7,0,5,0,8,4] [] [] t47054 = true := by
  dsimp only [t47054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82753_ok,t82754_ok,t82755_ok,t82756_ok]
  decide +kernel
def t47053 : CertTree := (.conflictDup 0 3 9 11)
theorem t47053_ok : checkTreeNode 12 85 10 [1,2,9,0,6,7,0,5,0,8,4] [] [] t47053 = true := by
  decide +kernel
def t47052 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t47052_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,5,0,8,4] [9] [] t47052 = true := by
  decide +kernel
def t47051 : CertTree := (.conflictDup 4 6 9 11)
theorem t47051_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,5,0,9,4] [] [] t47051 = true := by
  decide +kernel
def t47050 : CertTree := (.conflictDup 3 5 7 9)
theorem t47050_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,5,9,0,4] [] [] t47050 = true := by
  decide +kernel
def t47049 : CertTree := (.conflictDup 3 5 6 8)
theorem t47049_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,9,5,0,0,4] [] [] t47049 = true := by
  decide +kernel
def t47048 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t47048_ok : checkTreeNode 12 85 10 [1,2,9,8,6,7,0,5,0,0,4] [] [] t47048 = true := by
  decide +kernel
def t47047 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t47047_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,5,0,0,4] [9] [] t47047 = true := by
  decide +kernel
def t47046 : CertTree := (.branch false t82749 [(2,t82750),(5,t82751),(6,t82752)])
theorem t47046_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,0,5,9,8,4] [] [] t47046 = true := by
  dsimp only [t47046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82749_ok,t82750_ok,t82751_ok,t82752_ok]
  decide +kernel
def t47045 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t47045_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,9,5,0,8,4] [] [] t47045 = true := by
  decide +kernel
def t47044 : CertTree := (.branch false t82745 [(2,t82746),(6,t82747),(8,t82748)])
theorem t47044_ok : checkTreeNode 12 85 10 [1,2,0,7,6,9,0,5,0,8,4] [] [] t47044 = true := by
  dsimp only [t47044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82745_ok,t82746_ok,t82747_ok,t82748_ok]
  decide +kernel
def t47043 : CertTree := (.conflictDup 0 3 9 11)
theorem t47043_ok : checkTreeNode 12 85 10 [1,2,9,7,6,0,0,5,0,8,4] [] [] t47043 = true := by
  decide +kernel
def t47042 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t47042_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,0,5,0,8,4] [9] [] t47042 = true := by
  decide +kernel
def t47041 : CertTree := (.conflictDup 3 5 9 11)
theorem t47041_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,5,0,9,4] [] [] t47041 = true := by
  decide +kernel
def t47040 : CertTree := (.conflictDup 4 6 7 9)
theorem t47040_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,5,9,0,4] [] [] t47040 = true := by
  decide +kernel
def t47039 : CertTree := (.conflictDup 4 6 6 8)
theorem t47039_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,9,5,0,0,4] [] [] t47039 = true := by
  decide +kernel
def t47038 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t47038_ok : checkTreeNode 12 85 10 [1,2,9,7,6,8,0,5,0,0,4] [] [] t47038 = true := by
  decide +kernel
def t47037 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t47037_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,5,0,0,4] [9] [] t47037 = true := by
  decide +kernel
def t23912 : CertTree := (.branch false t47087 [(2,t47088),(3,t47089),(5,t47090),(6,t47091)])
theorem t23912_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,5,8,7,4] [] [] t23912 = true := by
  dsimp only [t23912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47087_ok,t47088_ok,t47089_ok,t47090_ok,t47091_ok]
  decide +kernel
def t23911 : CertTree := (.branch false t47082 [(2,t47083),(3,t47084),(5,t47085),(8,t47086)])
theorem t23911_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,5,0,7,4] [] [] t23911 = true := by
  dsimp only [t23911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47082_ok,t47083_ok,t47084_ok,t47085_ok,t47086_ok]
  decide +kernel
def t23910 : CertTree := (.branch false t47077 [(2,t47078),(3,t47079),(6,t47080),(8,t47081)])
theorem t23910_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,5,0,7,4] [] [] t23910 = true := by
  dsimp only [t23910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47077_ok,t47078_ok,t47079_ok,t47080_ok,t47081_ok]
  decide +kernel
def t23909 : CertTree := (.branch false t47072 [(2,t47073),(5,t47074),(6,t47075),(8,t47076)])
theorem t23909_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,5,0,7,4] [] [] t23909 = true := by
  dsimp only [t23909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47072_ok,t47073_ok,t47074_ok,t47075_ok,t47076_ok]
  decide +kernel
def t23908 : CertTree := (.conflictDup 0 3 9 11)
theorem t23908_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,5,0,7,4] [] [] t23908 = true := by
  decide +kernel
def t23907 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t23907_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,5,0,7,4] [8] [] t23907 = true := by
  decide +kernel
def t23906 : CertTree := (.conflictDup 7 9 9 11)
theorem t23906_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,5,7,8,4] [] [] t23906 = true := by
  decide +kernel
def t23905 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23905_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,5,7,0,4] [] [] t23905 = true := by
  decide +kernel
def t23904 : CertTree := (.branch false t47067 [(2,t47068),(3,t47069),(6,t47070),(9,t47071)])
theorem t23904_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,5,7,0,4] [] [] t23904 = true := by
  dsimp only [t23904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47067_ok,t47068_ok,t47069_ok,t47070_ok,t47071_ok]
  decide +kernel
def t23903 : CertTree := (.branch false t47062 [(2,t47063),(5,t47064),(6,t47065),(9,t47066)])
theorem t23903_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,5,7,0,4] [] [] t23903 = true := by
  dsimp only [t23903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47062_ok,t47063_ok,t47064_ok,t47065_ok,t47066_ok]
  decide +kernel
def t23902 : CertTree := (.dual 9999 [(714,p 0x172d4916a4154c831468a41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb94a4913463142108),(714,p 0x16a50f3463142108)] [])
theorem t23902_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,5,7,0,4] [] [] t23902 = true := by
  decide +kernel
def t23901 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t23901_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,5,7,0,4] [8] [] t23901 = true := by
  decide +kernel
def t23900 : CertTree := (.conflictDup 6 8 9 11)
theorem t23900_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,5,0,8,4] [] [] t23900 = true := by
  decide +kernel
def t23899 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23899_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,5,8,0,4] [] [] t23899 = true := by
  decide +kernel
def t23898 : CertTree := (.branch false t47057 [(2,t47058),(3,t47059),(8,t47060),(9,t47061)])
theorem t23898_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,7,5,0,0,4] [] [] t23898 = true := by
  dsimp only [t23898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47057_ok,t47058_ok,t47059_ok,t47060_ok,t47061_ok]
  decide +kernel
def t23897 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23897_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,7,5,0,0,4] [] [] t23897 = true := by
  decide +kernel
def t23896 : CertTree := (.dual 11 [(1,p 0x175cb4a0524e44831468a41852082902),(1,p 0xba64a503c63142108),(1,p 0xb9294863182108)] [])
theorem t23896_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,7,5,0,0,4] [] [] t23896 = true := by
  decide +kernel
def t23895 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t23895_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,5,0,0,4] [8] [] t23895 = true := by
  decide +kernel
def t23894 : CertTree := (.branch false t47052 [(2,t47053),(3,t47054),(6,t47055),(8,t47056)])
theorem t23894_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,5,0,8,4] [] [] t23894 = true := by
  dsimp only [t23894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47052_ok,t47053_ok,t47054_ok,t47055_ok,t47056_ok]
  decide +kernel
def t23893 : CertTree := (.conflictDup 4 6 7 9)
theorem t23893_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,5,8,0,4] [] [] t23893 = true := by
  decide +kernel
def t23892 : CertTree := (.conflictDup 4 6 6 8)
theorem t23892_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,8,5,0,0,4] [] [] t23892 = true := by
  decide +kernel
def t23891 : CertTree := (.branch false t47047 [(2,t47048),(6,t47049),(8,t47050),(9,t47051)])
theorem t23891_ok : checkTreeNode 12 85 9 [1,2,0,8,6,7,0,5,0,0,4] [] [] t23891 = true := by
  dsimp only [t23891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47047_ok,t47048_ok,t47049_ok,t47050_ok,t47051_ok]
  decide +kernel
def t23890 : CertTree := (.dual 10 [(1,p 0x175cb4a0990730839468a41852082902),(1,p 0x2e992940839c2108),(1,p 0x5c94a439ce)] [])
theorem t23890_ok : checkTreeNode 12 85 9 [1,2,8,0,6,7,0,5,0,0,4] [] [] t23890 = true := by
  decide +kernel
def t23889 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t23889_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,5,0,0,4] [8] [] t23889 = true := by
  decide +kernel
def t23888 : CertTree := (.branch false t47042 [(2,t47043),(5,t47044),(6,t47045),(8,t47046)])
theorem t23888_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,5,0,8,4] [] [] t23888 = true := by
  dsimp only [t23888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47042_ok,t47043_ok,t47044_ok,t47045_ok,t47046_ok]
  decide +kernel
def t23887 : CertTree := (.conflictDup 3 5 7 9)
theorem t23887_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,5,8,0,4] [] [] t23887 = true := by
  decide +kernel
def t23886 : CertTree := (.conflictDup 3 5 6 8)
theorem t23886_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,8,5,0,0,4] [] [] t23886 = true := by
  decide +kernel
def t23885 : CertTree := (.branch false t47037 [(2,t47038),(6,t47039),(8,t47040),(9,t47041)])
theorem t23885_ok : checkTreeNode 12 85 9 [1,2,0,7,6,8,0,5,0,0,4] [] [] t23885 = true := by
  dsimp only [t23885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47037_ok,t47038_ok,t47039_ok,t47040_ok,t47041_ok]
  decide +kernel
def t23884 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t23884_ok : checkTreeNode 12 85 9 [1,2,8,7,6,0,0,5,0,0,4] [] [] t23884 = true := by
  decide +kernel
def t23883 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t23883_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,5,0,0,4] [8] [] t23883 = true := by
  decide +kernel
def t11392 : CertTree := (.branch false t23907 [(2,t23908),(3,t23909),(5,t23910),(6,t23911),(8,t23912)])
theorem t11392_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,5,0,7,4] [] [] t11392 = true := by
  dsimp only [t11392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23907_ok,t23908_ok,t23909_ok,t23910_ok,t23911_ok,t23912_ok]
  decide +kernel
def t11391 : CertTree := (.branch false t23901 [(2,t23902),(3,t23903),(5,t23904),(6,t23905),(9,t23906)])
theorem t11391_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,5,7,0,4] [] [] t11391 = true := by
  dsimp only [t11391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23901_ok,t23902_ok,t23903_ok,t23904_ok,t23905_ok,t23906_ok]
  decide +kernel
def t11390 : CertTree := (.branch false t23895 [(2,t23896),(3,t23897),(5,t23898),(8,t23899),(9,t23900)])
theorem t11390_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,5,0,0,4] [] [] t11390 = true := by
  dsimp only [t11390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23895_ok,t23896_ok,t23897_ok,t23898_ok,t23899_ok,t23900_ok]
  decide +kernel
def t11389 : CertTree := (.branch false t23889 [(2,t23890),(3,t23891),(6,t23892),(8,t23893),(9,t23894)])
theorem t11389_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,5,0,0,4] [] [] t11389 = true := by
  dsimp only [t11389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23889_ok,t23890_ok,t23891_ok,t23892_ok,t23893_ok,t23894_ok]
  decide +kernel
def t11388 : CertTree := (.branch false t23883 [(2,t23884),(5,t23885),(6,t23886),(8,t23887),(9,t23888)])
theorem t11388_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,5,0,0,4] [] [] t11388 = true := by
  dsimp only [t11388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23883_ok,t23884_ok,t23885_ok,t23886_ok,t23887_ok,t23888_ok]
  decide +kernel
def t11387 : CertTree := (.dual 9 [(1,p 0x2eb96941344831468a41852082902),(2,p 0x1525291e318c)] [])
theorem t11387_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,5,0,0,4] [] [] t11387 = true := by
  decide +kernel
def t11386 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t11386_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,5,0,0,4] [7] [] t11386 = true := by
  decide +kernel
def t4583 : CertTree := (.branch false t11386 [(2,t11387),(3,t11388),(5,t11389),(6,t11390),(8,t11391),(9,t11392)])
theorem t4583_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,0,5,0,0,4] [] [] t4583 = true := by
  dsimp only [t4583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11386_ok,t11387_ok,t11388_ok,t11389_ok,t11390_ok,t11391_ok,t11392_ok]
  decide +kernel
end Pure12L85
